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
v n2
v n9
* 2 3
v n3
v n8
* 5 6
+ 4 7
v n1
* 8 9
* 5 3
* 2 6
+ 11 12
v n0
* 13 14
+ 10 15
+ 1 16
+ 0 17
v n6
v n5
* 13 9
* 8 14
+ 21 22
+ 20 23
+ 19 24
= 18 25
bot
imp 26 27
all 28
imp 29 27
imp 30 27
all 31
imp 32 27
* 6 9
* 3 14
+ 34 35
+ 1 36
+ 0 37
* 3 9
* 6 14
+ 39 40
+ 20 41
+ 19 42
= 38 43
imp 44 27
all 45
imp 46 27
imp 47 27
all 48
imp 49 27
imp 33 50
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
* 60 1
* 17 50
= 73 74
all 75
all 76
all 77
v n7
v n4
v n9
* 17 81
v n3
v n8
* 83 84
+ 82 85
* 86 5
* 83 81
* 17 84
+ 88 89
* 90 1
+ 87 91
+ 80 92
+ 79 93
v n6
v n5
* 90 5
* 86 1
+ 97 98
+ 96 99
+ 95 100
= 94 101
bot
imp 102 103
all 104
imp 105 103
imp 106 103
all 107
hyp
* 81 5
v n10
* 111 1
+ 110 112
+ 96 113
+ 84 114
* 111 5
* 81 1
+ 116 117
+ 95 118
+ 79 119
= 115 120
imp 121 103
all 122
imp 123 103
imp 124 103
all 125
imp 126 103
v n11
* 128 1
+ 116 129
+ 95 130
+ 81 131
* 128 5
+ 133 112
+ 79 134
+ 84 135
= 132 136
imp 137 103
all 138
imp 139 103
imp 140 103
all 141
imp 142 103
* 83 5
* 80 17
+ 144 145
* 81 146
+ 147 112
+ 96 148
+ 84 149
* 111 146
+ 151 117
+ 95 152
+ 79 153
= 150 154
imp 155 103
all 156
imp 157 103
+ 61 144
spec 141 159 109
* 84 159
* 83 1
+ 60 162
* 81 163
+ 161 164
+ 80 165
+ 79 166
* 81 159
* 84 163
+ 168 169
+ 96 170
+ 95 171
= 167 172
spec 156 163 109
* 94 45
* 101 0
+ 175 176
* 101 45
* 94 0
+ 178 179
= 177 180
+ 167 180
+ 172 180
= 182 183
* 83 17
* 80 5
+ 185 186
* 111 187
+ 147 188
+ 96 189
+ 84 190
+ 191 1
* 81 187
+ 151 193
+ 95 194
+ 79 195
+ 196 1
= 192 197
= 191 196
imp 198 199
* 96 83
+ 145 201
* 111 202
* 80 83
* 96 17
+ 204 205
* 128 206
+ 203 207
+ 95 208
+ 81 209
+ 210 1
= 211 8
= 210 5
imp 212 213
all 214
spec 40 167 109
spec 215 172 216
spec 200 180 217
mp 184 218 109
intro 219
* 80 111
+ 221 88
* 222 17
* 83 111
* 80 81
+ 224 225
* 226 5
+ 223 227
+ 95 228
+ 79 229
* 230 45
* 226 17
* 222 5
+ 232 233
+ 96 234
+ 84 235
* 236 0
+ 231 237
+ 191 238
= 239 1
+ 172 177
+ 196 238
= 197 242
* 236 45
* 230 0
+ 244 245
= 1 246
refl 177
law 248
subst 247 177 180 109 249
refl 183
law 251
subst 243 180 177 250 252
* 1 89
* 1 82
* 1 85
* 1 88
* 5 89
* 5 82
* 5 85
* 5 88
+ 95 79
+ 96 262
+ 80 263
+ 261 264
+ 260 265
+ 259 266
+ 258 267
+ 257 268
+ 256 269
+ 255 270
+ 254 271
+ 196 246
= 1 273
= 273 1
+ 96 95
+ 261 276
+ 258 277
+ 256 278
+ 255 279
+ 80 79
+ 260 281
+ 259 282
+ 257 283
+ 254 284
+ 280 285
* 5 224
* 5 225
* 17 88
* 17 221
+ 290 262
+ 289 291
+ 288 292
+ 287 293
* 5 221
* 17 224
* 17 225
+ 96 84
+ 297 298
+ 296 299
+ 295 300
+ 261 301
+ 294 302
= 303 1
+ 254 270
+ 255 305
+ 261 1
+ 287 307
+ 287 1
+ 261 309
= 308 310
* 80 128
* 17 312
+ 313 8
+ 313 1
+ 5 315
= 314 316
all 317
spec 34 255 109
spec 318 254 319
spec 311 270 320
+ 279 285
+ 255 322
+ 293 302
+ 287 324
= 325 309
= 324 1
+ 254 269
+ 256 328
+ 288 307
+ 288 1
+ 261 331
= 330 332
* 96 111
* 17 334
+ 335 8
+ 335 1
+ 5 337
= 336 338
all 339
spec 34 256 109
spec 340 254 341
spec 333 269 342
+ 278 285
+ 256 344
+ 292 302
+ 288 346
= 347 331
= 346 1
+ 257 267
+ 254 350
+ 258 351
+ 79 84
+ 95 353
+ 96 354
+ 290 355
+ 297 356
+ 296 357
+ 295 358
+ 261 359
+ 289 360
= 361 1
+ 258 350
+ 254 363
+ 289 359
+ 261 365
= 366 307
+ 295 1
+ 289 368
+ 289 1
+ 295 370
= 369 371
* 83 221
+ 373 8
+ 373 1
+ 5 375
= 374 376
all 377
spec 34 258 109
spec 378 257 379
spec 372 267 380
refl 364
law 382
subst 367 363 269 381 383
+ 289 307
+ 261 370
= 385 386
spec 378 254 379
spec 387 350 388
subst 362 364 328 384 389
+ 277 285
+ 258 391
+ 291 302
+ 289 393
= 394 370
= 393 1
+ 260 264
+ 259 397
+ 257 398
+ 254 399
+ 261 400
+ 297 355
+ 296 402
+ 295 403
+ 261 404
+ 290 405
= 406 1
+ 261 399
+ 254 408
+ 290 404
+ 261 410
= 411 307
= 410 1
+ 261 398
+ 257 414
+ 290 403
+ 295 416
= 417 368
= 416 1
+ 261 397
+ 259 420
+ 290 402
+ 296 422
+ 296 1
= 423 424
+ 297 1
+ 290 426
+ 290 1
+ 297 428
= 427 429
* 96 128
* 83 431
+ 432 8
+ 432 1
+ 5 434
= 433 435
all 436
spec 34 261 109
spec 437 260 438
spec 430 264 439
refl 421
law 441
subst 425 420 266 440 442
+ 290 424
+ 296 428
= 444 445
spec 437 259 438
spec 446 397 447
subst 419 421 267 443 448
refl 415
law 450
subst 418 414 267 449 451
+ 290 368
+ 295 428
= 453 454
spec 437 257 438
spec 455 398 456
subst 413 415 350 452 457
refl 409
law 459
subst 412 408 350 458 460
+ 290 307
+ 261 428
= 462 463
spec 437 254 438
spec 464 399 465
subst 407 409 351 461 466
+ 276 285
+ 261 468
+ 262 302
+ 290 470
= 471 428
= 470 1
+ 80 262
+ 260 474
+ 259 475
+ 257 476
+ 254 477
+ 96 478
+ 96 353
+ 297 480
+ 296 481
+ 295 482
+ 261 483
+ 95 484
= 485 1
+ 96 477
+ 254 487
+ 95 483
+ 261 489
= 490 307
= 489 1
+ 96 476
+ 257 493
+ 95 482
+ 295 495
= 496 368
= 495 1
+ 96 475
+ 259 499
+ 95 481
+ 296 501
= 502 424
= 501 1
+ 96 474
+ 260 505
+ 95 480
+ 297 507
= 508 426
+ 96 1
+ 95 510
+ 95 1
+ 96 512
= 511 513
+ 79 8
+ 79 1
+ 5 516
= 515 517
all 518
spec 34 96 109
spec 519 80 520
spec 514 262 521
refl 506
law 523
subst 509 505 264 522 524
+ 95 426
+ 297 512
= 526 527
spec 519 260 520
spec 528 474 529
subst 504 506 397 525 530
refl 500
law 532
subst 503 499 397 531 533
+ 95 424
+ 296 512
= 535 536
spec 519 259 520
spec 537 475 538
subst 498 500 398 534 539
refl 494
law 541
subst 497 493 398 540 542
+ 95 368
+ 295 512
= 544 545
spec 519 257 520
spec 546 476 547
subst 492 494 399 543 548
refl 488
law 550
subst 491 487 399 549 551
+ 95 307
+ 261 512
= 553 554
spec 519 254 520
spec 555 477 556
subst 486 488 400 552 557
+ 95 285
+ 96 559
+ 79 302
+ 95 561
= 562 512
= 561 1
+ 95 284
+ 254 565
+ 79 301
+ 261 567
= 568 307
= 567 1
+ 95 283
+ 257 571
+ 79 300
+ 295 573
= 574 368
= 573 1
+ 95 282
+ 259 577
+ 79 299
+ 296 579
= 580 424
= 579 1
+ 95 281
+ 260 583
+ 79 298
+ 297 585
= 586 426
+ 79 510
+ 96 516
= 588 589
+ 84 8
+ 84 1
+ 5 592
= 591 593
all 594
spec 34 95 109
spec 595 80 596
spec 590 79 597
refl 584
law 599
subst 587 583 474 598 600
+ 79 426
+ 297 516
= 602 603
spec 595 260 596
spec 604 281 605
subst 582 584 475 601 606
refl 578
law 608
subst 581 577 475 607 609
+ 79 424
+ 296 516
= 611 612
spec 595 259 596
spec 613 282 614
subst 576 578 476 610 615
refl 572
law 617
subst 575 571 476 616 618
+ 79 368
+ 295 516
= 620 621
spec 595 257 596
spec 622 283 623
subst 570 572 477 619 624
refl 566
law 626
subst 569 565 477 625 627
+ 79 307
+ 261 516
= 629 630
spec 595 254 596
spec 631 284 632
subst 564 566 478 628 633
refl 560
law 635
subst 563 559 478 634 636
+ 262 1
+ 95 516
= 638 639
+ 79 5
+ 641 1
= 642 515
all 643
spec 23 96 109
spec 644 95 645
spec 640 285 646
subst 473 560 479 637 647
subst 473 479 400 558 648
refl 469
law 650
subst 472 468 400 649 651
+ 291 1
+ 290 638
= 653 654
+ 432 5
+ 656 1
= 657 433
all 658
spec 23 261 109
spec 659 276 660
spec 655 285 661
subst 396 469 401 652 662
subst 396 401 351 467 663
refl 392
law 665
subst 395 391 351 664 666
+ 292 1
+ 289 653
= 668 669
+ 373 5
+ 671 1
= 672 374
all 673
spec 23 258 109
spec 674 277 675
spec 670 285 676
subst 349 392 352 667 677
subst 349 352 328 390 678
refl 345
law 680
subst 348 344 328 679 681
+ 293 1
+ 288 668
= 683 684
+ 335 5
+ 686 1
= 687 336
all 688
spec 23 256 109
spec 689 278 690
spec 685 285 691
subst 327 345 329 682 692
subst 327 329 305 343 693
refl 323
law 695
subst 326 322 305 694 696
+ 294 1
+ 287 683
= 698 699
+ 313 5
+ 701 1
= 702 314
all 703
spec 23 255 109
spec 704 279 705
spec 700 285 706
subst 304 323 306 697 707
subst 304 306 272 321 708
+ 280 177
+ 294 246
= 711 698
= 246 1
+ 285 0
add0 285
law 715
+ 285 176
+ 302 245
+ 302 1
= 718 719
= 245 1
* 280 0
mul0 280
law 723
* 1 0
= 245 725
= 230 1
+ 261 96
+ 258 728
+ 256 729
+ 255 730
+ 95 731
+ 290 95
+ 289 733
+ 288 734
+ 287 735
+ 79 736
= 737 1
+ 95 730
+ 255 739
+ 79 735
+ 287 741
= 742 309
= 741 1
+ 95 729
+ 256 745
+ 79 734
+ 288 747
= 748 331
= 747 1
+ 95 728
+ 258 751
+ 79 733
+ 289 753
= 754 370
= 753 1
+ 95 96
+ 261 757
+ 79 95
+ 290 759
= 760 428
+ 1 79
= 516 762
spec 15 95 109
spec 763 96 764
refl 758
law 766
subst 761 757 276 765 767
+ 79 428
+ 290 516
= 769 770
spec 595 261 596
spec 771 96 772
subst 756 758 277 768 773
refl 752
law 775
subst 755 751 277 774 776
+ 79 370
+ 289 516
= 778 779
spec 595 258 596
spec 780 728 781
subst 750 752 278 777 782
refl 746
law 784
subst 749 745 278 783 785
+ 79 331
+ 288 516
= 787 788
spec 595 256 596
spec 789 729 790
subst 744 746 279 786 791
refl 740
law 793
subst 743 739 279 792 794
+ 79 309
+ 287 516
= 796 797
spec 595 255 596
spec 798 730 799
subst 738 740 280 795 800
= 230 516
= 229 1
+ 258 261
+ 256 804
+ 255 805
+ 96 806
+ 289 290
+ 288 808
+ 287 809
+ 95 810
= 811 1
+ 96 805
+ 255 813
+ 95 809
+ 287 815
= 816 309
= 815 1
+ 96 804
+ 256 819
+ 95 808
+ 288 821
= 822 331
= 821 1
+ 96 261
+ 258 825
+ 95 290
+ 289 827
= 828 370
+ 1 95
= 512 830
spec 15 96 109
spec 831 261 832
refl 826
law 834
subst 829 825 728 833 835
+ 95 370
+ 289 512
= 837 838
spec 519 258 520
spec 839 261 840
subst 824 826 729 836 841
refl 820
law 843
subst 823 819 729 842 844
+ 95 331
+ 288 512
= 846 847
spec 519 256 520
spec 848 804 849
subst 818 820 730 845 850
refl 814
law 852
subst 817 813 730 851 853
+ 95 309
+ 287 512
= 855 856
spec 519 255 520
spec 857 805 858
subst 812 814 731 854 859
= 229 512
= 228 1
+ 255 256
+ 804 863
+ 287 288
+ 808 865
= 866 1
+ 256 261
+ 255 868
+ 258 869
+ 288 290
+ 287 871
+ 289 872
= 873 1
+ 258 868
+ 255 875
+ 289 871
+ 287 877
= 878 309
+ 289 331
+ 288 370
= 880 881
spec 378 256 379
spec 882 261 883
refl 876
law 885
subst 879 875 805 884 886
+ 289 309
+ 287 370
= 888 889
spec 378 255 379
spec 890 868 891
subst 874 876 806 887 892
+ 261 863
+ 258 894
+ 290 865
+ 289 896
= 897 370
= 896 1
+ 261 256
+ 255 900
+ 290 288
+ 287 902
= 903 309
+ 1 290
= 428 905
spec 15 261 109
spec 906 256 907
refl 901
law 909
subst 904 900 868 908 910
+ 290 309
+ 287 428
= 912 913
spec 437 255 438
spec 914 256 915
subst 899 901 869 911 916
refl 895
law 918
subst 898 894 869 917 919
+ 808 1
+ 289 428
= 921 922
spec 674 261 675
spec 923 863 924
subst 867 895 870 920 925
subst 867 870 806 893 926
+ 804 98
+ 808 227
= 929 921
= 227 1
* 82 1
* 85 1
+ 932 933
* 224 5
* 225 5
+ 935 936
= 937 1
+ 255 933
+ 287 936
= 940 309
= 936 1
* 1 84
* 83 943
* 5 81
* 80 945
= 946 1
* 1 83
* 948 84
* 5 80
* 950 1
* 80 1
* 5 952
= 951 953
spec 77 1 109
spec 76 83 955
spec 954 84 956
* 162 84
* 186 81
* 1 81
= 959 960
* 1 80
= 952 962
spec 57 83 109
spec 963 1 964
refl 958
law 966
subst 961 162 948 965 967
= 1 959
* 186 1
* 80 50
= 970 971
* 96 5
* 973 1
* 96 50
= 974 975
all 976
spec 77 83 109
spec 977 1 978
spec 972 84 979
subst 969 958 944 980 967
subst 947 958 949 968 981
subst 947 949 256 957 982
* 84 1
* 83 984
* 80 110
= 986 952
= 117 960
spec 57 84 109
spec 988 1 989
refl 985
law 991
subst 987 984 943 990 992
* 225 1
* 80 117
= 994 995
spec 977 84 978
spec 996 1 997
subst 942 985 944 993 998
subst 942 944 256 983 999
refl 939
law 1001
subst 941 933 256 1000 1002
+ 1 936
= 937 1004
= 935 1
* 17 960
* 5 111
* 83 1008
= 1009 1
* 1 17
* 1011 81
* 5 83
* 1013 1
* 5 162
= 1014 1015
spec 76 17 955
spec 1016 81 1017
* 61 81
* 144 111
* 1 111
= 1020 1021
= 162 948
spec 57 17 109
spec 1023 1 1024
refl 1019
law 1026
subst 1022 61 1011 1025 1027
= 1 1020
* 144 1
* 83 50
= 1030 1031
all 972
spec 77 17 109
spec 1033 1 1034
spec 1032 81 1035
subst 1029 1019 1007 1036 1027
subst 1010 1019 1012 1028 1037
subst 1010 1012 255 1018 1038
* 17 117
* 83 116
= 1041 162
= 112 1021
spec 57 81 109
spec 1043 1 1044
refl 1040
law 1046
subst 1042 117 960 1045 1047
* 224 1
* 83 112
= 1049 1050
spec 1033 81 1034
spec 1051 1 1052
subst 1006 1040 1007 1048 1053
subst 1006 1007 255 1039 1054
refl 934
law 1056
subst 1005 932 255 1055 1057
subst 938 939 863 1003 1058
* 226 1
+ 1049 994
= 1060 1061
+ 312 5
* 1063 1
* 312 1
+ 1065 50
= 1064 1066
all 1067
spec 71 82 109
spec 1068 85 1069
spec 1062 1 1070
subst 931 934 863 1059 1071
refl 928
law 1073
subst 930 98 863 1072 1074
+ 1 227
= 228 1076
= 223 1
+ 89 88
* 1079 5
+ 88 221
* 1081 17
= 1082 1
* 89 5
* 88 5
+ 1084 1085
* 88 17
* 221 17
+ 1087 1088
= 1089 1
+ 258 1085
+ 289 1088
= 1092 370
= 1088 1
* 83 945
* 17 111
* 80 1096
= 1097 1
* 1013 81
* 17 80
* 1100 1
* 17 952
= 1101 1102
all 1032
spec 77 5 109
spec 1104 83 1105
spec 1103 81 1106
* 144 81
* 145 111
= 1109 1021
spec 963 5 964
refl 1108
law 1112
subst 1110 144 1013 1111 1113
= 1 1109
* 145 1
* 80 61
= 1116 1117
spec 977 5 978
spec 1118 81 1119
subst 1115 1108 1095 1120 1113
subst 1098 1108 1099 1114 1121
subst 1098 1099 261 1107 1122
* 83 110
* 111 17
* 80 1125
= 1126 952
spec 1043 5 1044
refl 1124
law 1129
subst 1127 110 945 1128 1130
* 221 1
* 80 112
= 1132 1133
spec 977 81 978
spec 1134 5 1135
subst 1094 1124 1095 1131 1136
subst 1094 1095 261 1123 1137
refl 1091
law 1139
subst 1093 1085 261 1138 1140
+ 1 1088
= 1089 1142
= 1087 1
* 5 84
* 17 1145
* 83 82
= 1147 1
* 5 17
* 1149 84
* 17 83
* 1151 1
* 17 162
= 1152 1153
spec 1104 17 1105
spec 1154 84 1155
* 60 84
* 185 81
= 1158 960
spec 1023 5 1024
refl 1157
law 1161
subst 1159 60 1149 1160 1162
= 1 1158
* 185 1
* 83 61
= 1165 1166
spec 1033 5 1034
spec 1167 84 1168
subst 1164 1157 1146 1169 1162
subst 1148 1157 1150 1163 1170
subst 1148 1150 258 1156 1171
* 84 5
* 17 1173
* 81 17
* 83 1175
= 1176 162
spec 988 5 989
refl 1174
law 1179
subst 1177 1173 1145 1178 1180
* 88 1
* 83 117
= 1182 1183
spec 1033 84 1034
spec 1184 5 1185
subst 1144 1174 1146 1181 1186
subst 1144 1146 258 1172 1187
refl 1086
law 1189
subst 1143 1084 258 1188 1190
subst 1090 1091 804 1141 1191
* 1081 1
+ 1182 1132
= 1193 1194
+ 221 5
* 1196 1
+ 1132 50
= 1197 1198
all 1199
spec 71 89 109
spec 1200 88 1201
spec 1195 5 1202
subst 1083 1086 804 1192 1203
= 223 1011
+ 221 1
+ 1 221
= 1206 1207
spec 15 88 109
spec 1208 89 1209
refl 97
law 1211
subst 1205 90 1079 1210 1212
subst 1078 1080 804 1204 1213
refl 99
law 1215
subst 1077 97 804 1214 1216
subst 862 928 864 1075 1217
subst 862 864 806 927 1218
refl 100
law 1220
subst 861 99 806 1219 1221
subst 803 807 731 860 1222
refl 101
law 1224
subst 802 100 731 1223 1225
subst 727 732 280 801 1226
refl 176
law 1228
subst 726 101 280 1227 1229
subst 721 722 0 724 1230
refl 717
law 1232
subst 720 176 0 1231 1233
+ 1 245
= 246 1235
= 244 1
* 285 45
* 302 45
= 1239 1
* 254 45
* 284 45
+ 1241 1242
* 261 45
* 301 45
+ 1244 1245
= 1246 1
+ 254 1242
+ 261 1245
= 1249 307
= 1245 1
* 257 45
* 283 45
+ 1252 1253
* 295 45
* 300 45
+ 1255 1256
= 1257 1
+ 257 1253
+ 295 1256
= 1260 368
= 1256 1
* 259 45
* 282 45
+ 1263 1264
* 296 45
* 299 45
+ 1266 1267
= 1268 1
+ 259 1264
+ 296 1267
= 1271 424
= 1267 1
* 260 45
* 281 45
+ 1274 1275
* 297 45
* 298 45
+ 1277 1278
= 1279 1
+ 260 1275
+ 297 1278
= 1282 426
= 1278 1
* 80 45
* 79 45
+ 1285 1286
* 96 45
* 84 45
+ 1288 1289
= 1290 1
+ 80 1286
+ 96 1289
= 1293 510
spec 47 79 109
refl 1292
law 1296
subst 1294 1286 79 1295 1297
+ 1 1289
= 1290 1299
spec 47 80 109
refl 1287
law 1302
subst 1300 1285 80 1301 1303
subst 1291 1292 281 1298 1304
* 298 1
* 96 1
+ 1307 984
= 1306 1308
+ 95 5
* 1310 1
* 95 1
+ 1312 50
= 1311 1313
all 1314
spec 71 80 109
spec 1315 79 1316
spec 1309 45 1317
subst 1284 1287 281 1305 1318
refl 1281
law 1320
subst 1283 1275 281 1319 1321
+ 1 1278
= 1279 1323
spec 47 260 109
refl 1276
law 1326
subst 1324 1274 260 1325 1327
subst 1280 1281 282 1322 1328
* 299 1
* 297 1
+ 1331 1306
= 1330 1332
* 83 334
+ 1334 5
* 1335 1
* 1334 1
+ 1337 50
= 1336 1338
all 1339
spec 71 260 109
spec 1340 281 1341
spec 1333 45 1342
subst 1273 1276 282 1329 1343
refl 1270
law 1345
subst 1272 1264 282 1344 1346
+ 1 1267
= 1268 1348
spec 47 259 109
refl 1265
law 1351
subst 1349 1263 259 1350 1352
subst 1269 1270 283 1347 1353
* 300 1
* 296 1
+ 1356 1330
= 1355 1357
* 83 312
+ 1359 5
* 1360 1
* 1359 1
+ 1362 50
= 1361 1363
all 1364
spec 71 259 109
spec 1365 282 1366
spec 1358 45 1367
subst 1262 1265 283 1354 1368
refl 1259
law 1370
subst 1261 1253 283 1369 1371
+ 1 1256
= 1257 1373
spec 47 257 109
refl 1254
law 1376
subst 1374 1252 257 1375 1377
subst 1258 1259 284 1372 1378
* 301 1
* 295 1
+ 1381 1355
= 1380 1382
* 17 431
+ 1384 5
* 1385 1
* 1384 1
+ 1387 50
= 1386 1388
all 1389
spec 71 257 109
spec 1390 283 1391
spec 1383 45 1392
subst 1251 1254 284 1379 1393
refl 1248
law 1395
subst 1250 1242 284 1394 1396
+ 1 1245
= 1246 1398
spec 47 254 109
refl 1243
law 1401
subst 1399 1241 254 1400 1402
subst 1247 1248 285 1397 1403
* 302 1
* 261 1
+ 1406 1380
= 1405 1407
+ 290 5
* 1409 1
* 290 1
+ 1411 50
= 1410 1412
all 1413
spec 71 254 109
spec 1414 284 1415
spec 1408 45 1416
subst 1240 1243 285 1404 1417
= 244 46
= 236 1
+ 260 80
+ 259 1421
+ 257 1422
+ 254 1423
+ 79 1424
+ 297 96
+ 296 1426
+ 295 1427
+ 261 1428
+ 84 1429
= 1430 1
+ 79 1423
+ 254 1432
+ 84 1428
+ 261 1434
= 1435 307
= 1434 1
+ 79 1422
+ 257 1438
+ 84 1427
+ 295 1440
= 1441 368
= 1440 1
+ 79 1421
+ 259 1444
+ 84 1426
+ 296 1446
= 1447 424
= 1446 1
+ 79 80
+ 260 1450
+ 84 96
+ 297 1452
= 1453 426
+ 1 84
= 592 1455
spec 15 79 109
spec 1456 80 1457
refl 1451
law 1459
subst 1454 1450 281 1458 1460
+ 84 426
+ 297 592
= 1462 1463
+ 81 8
+ 81 1
+ 5 1466
= 1465 1467
all 1468
spec 34 79 109
spec 1469 260 1470
spec 1464 80 1471
subst 1449 1451 282 1461 1472
refl 1445
law 1474
subst 1448 1444 282 1473 1475
+ 84 424
+ 296 592
= 1477 1478
spec 1469 259 1470
spec 1479 1421 1480
subst 1443 1445 283 1476 1481
refl 1439
law 1483
subst 1442 1438 283 1482 1484
+ 84 368
+ 295 592
= 1486 1487
spec 1469 257 1470
spec 1488 1422 1489
subst 1437 1439 284 1485 1490
refl 1433
law 1492
subst 1436 1432 284 1491 1493
+ 84 307
+ 261 592
= 1495 1496
spec 1469 254 1470
spec 1497 1423 1498
subst 1431 1433 285 1494 1499
= 236 592
= 235 1
+ 259 260
+ 257 1503
+ 254 1504
+ 80 1505
+ 296 297
+ 295 1507
+ 261 1508
+ 96 1509
= 1510 1
+ 80 1504
+ 254 1512
+ 96 1508
+ 261 1514
= 1515 307
= 1514 1
+ 80 1503
+ 257 1518
+ 96 1507
+ 295 1520
= 1521 368
= 1520 1
+ 80 260
+ 259 1524
+ 96 297
+ 296 1526
= 1527 424
+ 1 96
= 510 1529
spec 15 80 109
spec 1530 260 1531
refl 1525
law 1533
subst 1528 1524 1421 1532 1534
+ 96 424
+ 296 510
= 1536 1537
+ 95 8
+ 5 512
= 1539 1540
all 1541
spec 34 80 109
spec 1542 259 1543
spec 1538 260 1544
subst 1523 1525 1422 1535 1545
refl 1519
law 1547
subst 1522 1518 1422 1546 1548
+ 96 368
+ 295 510
= 1550 1551
spec 1542 257 1543
spec 1552 1503 1553
subst 1517 1519 1423 1549 1554
refl 1513
law 1556
subst 1516 1512 1423 1555 1557
+ 96 307
+ 261 510
= 1559 1560
spec 1542 254 1543
spec 1561 1504 1562
subst 1511 1513 1424 1558 1563
= 235 510
= 234 1
+ 254 257
+ 1503 1567
+ 261 295
+ 1507 1569
= 1570 1
+ 257 260
+ 254 1572
+ 259 1573
+ 295 297
+ 261 1575
+ 296 1576
= 1577 1
+ 259 1572
+ 254 1579
+ 296 1575
+ 261 1581
= 1582 307
+ 296 368
+ 295 424
= 1584 1585
+ 1359 8
+ 1359 1
+ 5 1588
= 1587 1589
all 1590
spec 34 259 109
spec 1591 257 1592
spec 1586 260 1593
refl 1580
law 1595
subst 1583 1579 1504 1594 1596
+ 296 307
+ 261 424
= 1598 1599
spec 1591 254 1592
spec 1600 1572 1601
subst 1578 1580 1505 1597 1602
+ 260 1567
+ 259 1604
+ 297 1569
+ 296 1606
= 1607 424
= 1606 1
+ 260 257
+ 254 1610
+ 297 295
+ 261 1612
= 1613 307
+ 1 297
= 426 1615
spec 15 260 109
spec 1616 257 1617
refl 1611
law 1619
subst 1614 1610 1572 1618 1620
+ 297 307
+ 261 426
= 1622 1623
+ 1334 8
+ 1334 1
+ 5 1626
= 1625 1627
all 1628
spec 34 260 109
spec 1629 254 1630
spec 1624 257 1631
subst 1609 1611 1573 1621 1632
refl 1605
law 1634
subst 1608 1604 1573 1633 1635
+ 1507 1
+ 296 426
= 1637 1638
+ 1360 1
= 1640 1587
all 1641
spec 23 259 109
spec 1642 260 1643
spec 1639 1567 1644
subst 1571 1605 1574 1636 1645
subst 1571 1574 1505 1603 1646
+ 1503 91
+ 1507 233
= 1649 1637
= 233 1
* 1079 1
* 1081 5
= 1653 1
* 89 1
+ 1655 1182
* 221 5
+ 1085 1657
= 1658 1
+ 254 1182
+ 261 1657
= 1661 307
= 1657 1
* 83 960
* 80 1008
= 1665 1
* 948 81
spec 954 81 956
* 162 81
* 186 111
= 1670 1021
refl 1669
law 1672
subst 1671 162 948 965 1673
= 1 1670
spec 972 81 979
subst 1675 1669 1664 1676 1673
subst 1666 1669 1667 1674 1677
subst 1666 1667 257 1668 1678
* 80 116
= 1680 952
refl 1183
law 1682
subst 1681 117 960 1045 1683
spec 1134 1 1135
subst 1663 1183 1664 1684 1685
subst 1663 1664 257 1679 1686
refl 1660
law 1688
subst 1662 1182 257 1687 1689
+ 1 1657
= 1658 1691
= 1085 1
* 17 943
= 1095 1
* 1011 84
spec 1016 84 1017
* 61 84
= 1108 960
refl 1698
law 1700
subst 1699 61 1011 1025 1701
= 1 1108
spec 1032 84 1035
subst 1703 1698 1694 1704 1701
subst 1695 1698 1696 1702 1705
subst 1695 1696 254 1697 1706
* 17 984
= 1124 162
refl 1708
law 1710
subst 1709 984 943 990 1711
spec 1184 1 1185
subst 1693 1708 1694 1712 1713
subst 1693 1694 254 1707 1714
refl 1656
law 1716
subst 1692 1655 254 1715 1717
subst 1659 1660 1567 1690 1718
spec 1195 1 1202
subst 1654 1656 1567 1719 1720
= 233 55
refl 91
law 1723
subst 1722 90 1079 1210 1724
subst 1651 1652 1567 1721 1725
refl 1648
law 1727
subst 1650 91 1567 1726 1728
+ 1 233
= 234 1730
= 232 1
* 82 5
* 85 5
+ 1733 1734
* 224 17
* 225 17
+ 1736 1737
= 1738 1
+ 259 1734
+ 296 1737
= 1741 424
= 1737 1
* 83 1145
* 80 82
= 1745 1
* 1013 84
spec 1103 84 1106
* 144 84
* 145 81
= 1750 960
refl 1749
law 1752
subst 1751 144 1013 1111 1753
= 1 1750
spec 1118 84 1119
subst 1755 1749 1744 1756 1753
subst 1746 1749 1747 1754 1757
subst 1746 1747 260 1748 1758
* 83 1173
* 80 1175
= 1761 952
refl 1760
law 1763
subst 1762 1173 1145 1178 1764
spec 996 5 997
subst 1743 1760 1744 1765 1766
subst 1743 1744 260 1759 1767
refl 1740
law 1769
subst 1742 1734 260 1768 1770
+ 1 1737
= 1738 1772
= 1736 1
* 17 945
* 83 1096
= 1776 1
* 1149 81
spec 1154 81 1155
* 60 81
* 185 111
= 1781 1021
refl 1780
law 1783
subst 1782 60 1149 1160 1784
= 1 1781
spec 1167 81 1168
subst 1786 1780 1775 1787 1784
subst 1777 1780 1778 1785 1788
subst 1777 1778 259 1779 1789
* 17 110
* 83 1125
= 1792 162
refl 1791
law 1794
subst 1793 110 945 1128 1795
spec 1051 5 1052
subst 1774 1791 1775 1796 1797
subst 1774 1775 259 1790 1798
refl 1735
law 1800
subst 1773 1733 259 1799 1801
subst 1739 1740 1503 1771 1802
spec 1062 5 1070
subst 1732 1735 1503 1803 1804
refl 92
law 1806
subst 1731 87 1503 1805 1807
subst 1566 1648 1568 1729 1808
subst 1566 1568 1505 1647 1809
refl 93
law 1811
subst 1565 92 1505 1810 1812
subst 1502 1506 1424 1564 1813
refl 94
law 1815
subst 1501 93 1424 1814 1816
subst 1420 1425 285 1500 1817
refl 175
law 1819
subst 1419 94 285 1818 1820
subst 1237 1238 285 1418 1821
subst 1236 175 285 1822 249
subst 713 717 714 1234 1823
subst 713 714 285 716 1824
refl 710
law 1826
subst 712 177 285 1825 1827
+ 1 246
= 273 1829
= 196 1
= 196 516
= 195 1
= 195 512
= 194 1
+ 255 261
+ 256 258
+ 1836 1837
+ 287 290
+ 288 289
+ 1839 1840
= 1841 1
+ 261 1837
+ 255 1843
+ 290 1840
+ 287 1845
= 1846 309
= 1845 1
+ 261 258
+ 256 1849
+ 290 289
+ 288 1851
= 1852 331
spec 906 258 907
refl 1850
law 1855
subst 1853 1849 804 1854 1856
+ 290 331
+ 288 428
= 1858 1859
spec 437 256 438
spec 1860 258 1861
subst 1848 1850 805 1857 1862
refl 1844
law 1864
subst 1847 1843 805 1863 1865
+ 1839 1
= 1867 913
spec 704 261 705
spec 1868 1837 1869
subst 1842 1844 806 1866 1870
+ 1836 169
+ 1839 193
= 1873 1867
= 193 1
+ 948 1149
* 84 1876
+ 950 1151
* 81 1878
= 1879 1
* 84 948
* 84 1149
+ 1881 1882
* 81 950
* 81 1151
+ 1884 1885
= 1886 1
+ 256 1882
+ 288 1885
= 1889 331
= 1885 1
* 84 17
* 5 1892
* 81 83
* 17 1894
= 1895 61
spec 988 17 989
refl 1893
law 1898
subst 1896 1892 89 1897 1899
* 1145 17
= 932 1040
spec 1104 84 1105
spec 1902 17 1903
* 1173 17
* 1175 83
= 1906 948
refl 1905
law 1908
subst 1907 1173 1145 1178 1909
= 1 1906
* 1175 1
* 81 61
= 1912 1913
* 116 1
* 111 50
= 1915 1916
all 1917
spec 77 84 109
spec 1918 5 1919
spec 1914 17 1920
subst 1911 1905 1882 1921 1909
subst 1891 1905 1901 1910 1922
subst 1891 1901 1893 1904 1923
subst 1891 1893 258 1900 1924
refl 1888
law 1926
subst 1890 1882 258 1925 1927
+ 1 1885
= 1886 1929
= 1884 1
* 84 83
* 1 1932
* 81 80
* 5 1934
= 1935 50
spec 988 83 989
refl 1933
law 1938
subst 1936 1932 85 1937 1939
* 943 83
* 945 1
* 5 117
= 1942 1943
spec 76 84 955
spec 1944 83 1945
* 984 83
* 110 80
= 1948 962
refl 1947
law 1950
subst 1949 984 943 990 1951
= 1 1948
* 110 1
* 81 50
= 1954 1955
spec 1918 1 1919
spec 1956 83 1957
subst 1953 1947 1881 1958 1951
subst 1931 1947 1941 1952 1959
subst 1931 1941 1933 1946 1960
subst 1931 1933 256 1940 1961
refl 1883
law 1963
subst 1930 1881 256 1962 1964
subst 1887 1888 1837 1928 1965
+ 950 1
* 81 1967
+ 1884 117
= 1968 1969
* 111 8
+ 116 112
= 1971 1972
all 1973
spec 65 84 109
spec 1974 948 1975
spec 1970 1149 1976
subst 1880 1883 1837 1966 1977
= 193 117
= 187 1
+ 1149 948
+ 1151 1
+ 1 1151
= 1982 1983
spec 15 1149 109
spec 1984 948 1985
+ 1149 162
+ 1151 186
= 1988 1982
refl 1987
law 1990
subst 1989 162 948 965 1991
+ 1 186
= 187 1993
refl 163
law 1995
subst 1994 60 1149 1160 1996
subst 1980 1987 1981 1992 1997
subst 1980 1981 1876 1986 1998
refl 169
law 2000
subst 1979 163 1876 1999 2001
subst 1875 1877 1837 1978 2002
refl 1872
law 2004
subst 1874 169 1837 2003 2005
+ 1 193
= 194 2007
= 151 1
+ 1011 1013
* 81 2010
+ 1013 1100
* 111 2012
= 2013 1
* 81 1011
* 81 1013
+ 2015 2016
* 111 1013
* 111 1100
+ 2018 2019
= 2020 1
+ 255 2016
+ 287 2019
= 2023 309
= 2019 1
* 5 1894
* 111 80
* 17 2027
= 2028 61
spec 1043 83 1044
refl 2026
law 2031
subst 2029 1894 88 2030 2032
* 945 83
* 1096 1
* 17 112
= 2035 2036
spec 1104 81 1105
spec 2037 83 2038
* 110 83
* 1125 80
= 2041 962
refl 2040
law 2043
subst 2042 110 945 1128 2044
= 1 2041
* 1125 1
* 111 61
= 2047 2048
* 133 1
* 128 50
= 2050 2051
all 2052
spec 77 81 109
spec 2053 5 2054
spec 2049 83 2055
subst 2046 2040 2016 2056 2044
subst 2025 2040 2034 2045 2057
subst 2025 2034 2026 2039 2058
subst 2025 2026 261 2033 2059
refl 2022
law 2061
subst 2024 2016 261 2060 2062
+ 1 2019
= 2020 2064
= 2018 1
* 1 1175
* 111 83
* 5 2068
= 2069 50
spec 1043 17 1044
refl 2067
law 2072
subst 2070 1175 82 2071 2073
* 960 17
* 1008 1
* 5 112
= 2076 2077
spec 76 81 955
spec 2078 17 2079
* 117 17
* 116 83
= 2082 948
refl 2081
law 2084
subst 2083 117 960 1045 2085
= 1 2082
spec 2053 1 2054
spec 1917 17 2088
subst 2087 2081 2015 2089 2085
subst 2066 2081 2075 2086 2090
subst 2066 2075 2067 2080 2091
subst 2066 2067 255 2074 2092
refl 2017
law 2094
subst 2065 2015 255 2093 2095
subst 2021 2022 1836 2063 2096
+ 1013 1
* 111 2098
+ 2018 112
= 2099 2100
* 128 8
+ 133 129
= 2102 2103
all 2104
spec 65 81 109
spec 2105 1011 2106
spec 2101 1013 2107
subst 2014 2017 1836 2097 2108
= 151 112
= 146 1
+ 1011 144
+ 1013 145
= 2113 2098
refl 2112
law 2115
subst 2114 144 1013 1111 2116
+ 1 145
= 146 2118
refl 159
law 2120
subst 2119 61 1011 1025 2121
subst 2111 2112 2010 2117 2122
refl 168
law 2124
subst 2110 159 2010 2123 2125
subst 2009 2011 1836 2109 2126
refl 170
law 2128
subst 2008 168 1836 2127 2129
subst 1835 1872 1838 2006 2130
subst 1835 1838 806 1871 2131
refl 171
law 2133
subst 1834 170 806 2132 2134
subst 1833 807 731 860 2135
refl 172
law 2137
subst 1832 171 731 2136 2138
subst 1831 732 280 801 2139
refl 241
law 2141
subst 1830 172 280 2140 2142
subst 275 710 286 1828 2143
subst 275 286 272 709 2144
subst 274 241 272 2145 2142
+ 285 280
+ 302 294
= 2148 1
+ 284 280
+ 254 2150
+ 301 294
+ 261 2152
= 2153 307
= 2152 1
+ 256 268
+ 255 2156
+ 257 2157
+ 289 358
+ 288 2159
+ 287 2160
+ 295 2161
= 2162 1
+ 257 2156
+ 255 2164
+ 295 2160
+ 287 2166
= 2167 309
+ 295 331
+ 288 368
= 2169 2170
+ 1384 8
+ 1384 1
+ 5 2173
= 2172 2174
all 2175
spec 34 257 109
spec 2176 256 2177
spec 2171 268 2178
refl 2165
law 2180
subst 2168 2164 270 2179 2181
+ 295 309
+ 287 368
= 2183 2184
spec 2176 255 2177
spec 2185 2156 2186
subst 2163 2165 271 2182 2187
+ 283 280
+ 257 2189
+ 300 294
+ 295 2191
= 2192 368
= 2191 1
+ 258 266
+ 256 2195
+ 255 2196
+ 259 2197
+ 289 357
+ 288 2199
+ 287 2200
+ 296 2201
= 2202 1
+ 259 2196
+ 255 2204
+ 296 2200
+ 287 2206
= 2207 309
= 2206 1
+ 259 2195
+ 256 2210
+ 296 2199
+ 288 2212
= 2213 331
+ 296 370
+ 289 424
= 2215 2216
spec 1591 258 1592
spec 2217 266 2218
refl 2211
law 2220
subst 2214 2210 268 2219 2221
+ 296 331
+ 288 424
= 2223 2224
spec 1591 256 1592
spec 2225 2195 2226
subst 2209 2211 2156 2222 2227
refl 2205
law 2229
subst 2208 2204 2156 2228 2230
+ 296 309
+ 287 424
= 2232 2233
spec 1591 255 1592
spec 2234 2196 2235
subst 2203 2205 2157 2231 2236
+ 282 280
+ 259 2238
+ 299 294
+ 296 2240
= 2241 424
= 2240 1
+ 258 265
+ 256 2244
+ 255 2245
+ 260 2246
+ 289 356
+ 288 2248
+ 287 2249
+ 297 2250
= 2251 1
+ 260 2245
+ 255 2253
+ 297 2249
+ 287 2255
= 2256 309
= 2255 1
+ 260 2244
+ 256 2259
+ 297 2248
+ 288 2261
= 2262 331
+ 297 370
+ 289 426
= 2264 2265
spec 1629 258 1630
spec 2266 265 2267
refl 2260
law 2269
subst 2263 2259 2195 2268 2270
+ 297 331
+ 288 426
= 2272 2273
spec 1629 256 1630
spec 2274 2244 2275
subst 2258 2260 2196 2271 2276
refl 2254
law 2278
subst 2257 2253 2196 2277 2279
+ 297 309
+ 287 426
= 2281 2282
spec 1629 255 1630
spec 2283 2245 2284
subst 2252 2254 2197 2280 2285
+ 281 280
+ 260 2287
+ 298 294
+ 297 2289
= 2290 426
= 2289 1
+ 261 263
+ 258 2293
+ 256 2294
+ 255 2295
+ 80 2296
+ 290 354
+ 289 2298
+ 288 2299
+ 287 2300
+ 96 2301
= 2302 1
+ 80 2295
+ 255 2304
+ 96 2300
+ 287 2306
= 2307 309
= 2306 1
+ 80 2294
+ 256 2310
+ 96 2299
+ 288 2312
= 2313 331
= 2312 1
+ 80 2293
+ 258 2316
+ 96 2298
+ 289 2318
= 2319 370
+ 96 428
+ 290 510
= 2321 2322
spec 1542 261 1543
spec 2323 263 2324
refl 2317
law 2326
subst 2320 2316 265 2325 2327
+ 96 370
+ 289 510
= 2329 2330
spec 1542 258 1543
spec 2331 2293 2332
subst 2315 2317 2244 2328 2333
refl 2311
law 2335
subst 2314 2310 2244 2334 2336
+ 96 331
+ 288 510
= 2338 2339
spec 1542 256 1543
spec 2340 2294 2341
subst 2309 2311 2245 2337 2342
refl 2305
law 2344
subst 2308 2304 2245 2343 2345
+ 96 309
+ 287 510
= 2347 2348
spec 1542 255 1543
spec 2349 2295 2350
subst 2303 2305 2246 2346 2351
+ 79 280
+ 80 2353
+ 84 294
+ 96 2355
= 2356 510
= 2355 1
+ 79 279
+ 255 2359
+ 84 293
+ 287 2361
= 2362 309
= 2361 1
+ 79 278
+ 256 2365
+ 84 292
+ 288 2367
= 2368 331
= 2367 1
+ 79 277
+ 258 2371
+ 84 291
+ 289 2373
= 2374 370
= 2373 1
+ 79 276
+ 261 2377
+ 84 262
+ 290 2379
= 2380 428
= 2379 1
+ 96 759
+ 84 79
+ 95 2384
= 2385 512
spec 1456 95 1457
refl 2383
law 2388
subst 2386 759 262 2387 2389
+ 84 512
+ 95 592
= 2391 2392
spec 1469 96 1470
spec 2393 95 2394
subst 2382 2383 263 2390 2395
refl 2378
law 2397
subst 2381 2377 263 2396 2398
+ 84 428
+ 290 592
= 2400 2401
spec 1469 261 1470
spec 2402 276 2403
subst 2376 2378 2293 2399 2404
refl 2372
law 2406
subst 2375 2371 2293 2405 2407
+ 84 370
+ 289 592
= 2409 2410
spec 1469 258 1470
spec 2411 277 2412
subst 2370 2372 2294 2408 2413
refl 2366
law 2415
subst 2369 2365 2294 2414 2416
+ 84 331
+ 288 592
= 2418 2419
spec 1469 256 1470
spec 2420 278 2421
subst 2364 2366 2295 2417 2422
refl 2360
law 2424
subst 2363 2359 2295 2423 2425
+ 84 309
+ 287 592
= 2427 2428
spec 1469 255 1470
spec 2429 279 2430
subst 2358 2360 2296 2426 2431
refl 2354
law 2433
subst 2357 2353 2296 2432 2434
+ 298 1
+ 96 592
= 2436 2437
+ 1310 1
= 2439 1539
all 2440
spec 23 80 109
spec 2441 79 2442
spec 2438 280 2443
subst 2292 2354 2297 2435 2444
subst 2292 2297 2246 2352 2445
refl 2288
law 2447
subst 2291 2287 2246 2446 2448
+ 299 1
+ 297 2436
= 2450 2451
+ 1335 1
= 2453 1625
all 2454
spec 23 260 109
spec 2455 281 2456
spec 2452 280 2457
subst 2243 2288 2247 2449 2458
subst 2243 2247 2197 2286 2459
refl 2239
law 2461
subst 2242 2238 2197 2460 2462
+ 300 1
+ 296 2450
= 2464 2465
spec 1642 282 1643
spec 2466 280 2467
subst 2194 2239 2198 2463 2468
subst 2194 2198 2157 2237 2469
refl 2190
law 2471
subst 2193 2189 2157 2470 2472
+ 301 1
+ 295 2464
= 2474 2475
+ 1385 1
= 2477 2172
all 2478
spec 23 257 109
spec 2479 283 2480
spec 2476 280 2481
subst 2155 2190 2158 2473 2482
subst 2155 2158 271 2188 2483
refl 2151
law 2485
subst 2154 2150 271 2484 2486
+ 261 2474
= 719 2488
+ 1409 1
+ 290 8
= 2490 2491
all 2492
spec 23 254 109
spec 2493 284 2494
spec 2489 280 2495
subst 2149 2151 272 2487 2496
+ 285 180
+ 302 238
= 2499 719
= 238 1
+ 280 0
add0 280
law 2503
+ 280 179
+ 294 237
= 2506 698
= 237 1
* 285 0
mul0 285
law 2510
= 237 725
refl 179
law 2513
subst 2512 94 285 1818 2514
subst 2508 2509 0 2511 2515
refl 2505
law 2517
subst 2507 179 0 2516 2518
+ 1 237
= 238 2520
= 231 1
* 280 45
* 294 45
= 2524 1
* 255 45
* 279 45
+ 2526 2527
* 287 45
* 293 45
+ 2529 2530
= 2531 1
+ 255 2527
+ 287 2530
= 2534 309
= 2530 1
* 256 45
* 278 45
+ 2537 2538
* 288 45
* 292 45
+ 2540 2541
= 2542 1
+ 256 2538
+ 288 2541
= 2545 331
= 2541 1
* 258 45
* 277 45
+ 2548 2549
* 289 45
* 291 45
+ 2551 2552
= 2553 1
+ 258 2549
+ 289 2552
= 2556 370
= 2552 1
* 276 45
+ 1244 2559
* 290 45
* 262 45
+ 2561 2562
= 2563 1
+ 261 2559
+ 290 2562
= 2566 428
= 2562 1
* 95 45
+ 1288 2569
+ 2569 1286
= 2571 1
+ 96 2569
+ 95 1286
= 2574 512
spec 47 95 109
refl 2573
law 2577
subst 2575 2569 95 2576 2578
+ 1 1286
= 2571 2580
spec 47 96 109
refl 2570
law 2583
subst 2581 1288 96 2582 2584
subst 2572 2573 276 2579 2585
* 262 1
* 79 1
+ 1312 2588
= 2587 2589
* 641 1
+ 2588 50
= 2591 2592
all 2593
spec 71 96 109
spec 2594 95 2595
spec 2590 45 2596
subst 2568 2570 276 2586 2597
refl 2565
law 2599
subst 2567 2559 276 2598 2600
+ 1 2562
= 2563 2602
spec 47 261 109
refl 2560
law 2605
subst 2603 1244 261 2604 2606
subst 2564 2565 277 2601 2607
* 291 1
+ 1411 2587
= 2609 2610
* 656 1
* 432 1
+ 2613 50
= 2612 2614
all 2615
spec 71 261 109
spec 2616 276 2617
spec 2611 45 2618
subst 2558 2560 277 2608 2619
refl 2555
law 2621
subst 2557 2549 277 2620 2622
+ 1 2552
= 2553 2624
spec 47 258 109
refl 2550
law 2627
subst 2625 2548 258 2626 2628
subst 2554 2555 278 2623 2629
* 292 1
* 289 1
+ 2632 2609
= 2631 2633
* 671 1
* 373 1
+ 2636 50
= 2635 2637
all 2638
spec 71 258 109
spec 2639 277 2640
spec 2634 45 2641
subst 2547 2550 278 2630 2642
refl 2544
law 2644
subst 2546 2538 278 2643 2645
+ 1 2541
= 2542 2647
spec 47 256 109
refl 2539
law 2650
subst 2648 2537 256 2649 2651
subst 2543 2544 279 2646 2652
* 293 1
* 288 1
+ 2655 2631
= 2654 2656
* 686 1
* 335 1
+ 2659 50
= 2658 2660
all 2661
spec 71 256 109
spec 2662 278 2663
spec 2657 45 2664
subst 2536 2539 279 2653 2665
refl 2533
law 2667
subst 2535 2527 279 2666 2668
+ 1 2530
= 2531 2670
spec 47 255 109
refl 2528
law 2673
subst 2671 2526 255 2672 2674
subst 2532 2533 280 2669 2675
* 294 1
* 287 1
+ 2678 2654
= 2677 2679
* 701 1
* 313 1
+ 2682 50
= 2681 2683
all 2684
spec 71 255 109
spec 2685 279 2686
spec 2680 45 2687
subst 2525 2528 280 2676 2688
= 231 46
refl 178
law 2691
subst 2690 101 280 1227 2692
subst 2522 2523 280 2689 2693
refl 180
law 2695
subst 2521 178 280 2694 2696
subst 2501 2505 2502 2519 2697
subst 2501 2502 280 2504 2698
refl 2498
law 2700
subst 2500 180 280 2699 2701
+ 1 238
= 239 2703
= 191 1
= 191 592
= 190 1
= 190 510
= 189 1
+ 254 260
+ 257 259
+ 2710 2711
+ 261 297
+ 295 296
+ 2713 2714
= 2715 1
+ 260 2711
+ 254 2717
+ 297 2714
+ 261 2719
= 2720 307
= 2719 1
+ 260 259
+ 257 2723
+ 297 296
+ 295 2725
= 2726 368
spec 1616 259 1617
refl 2724
law 2729
subst 2727 2723 1503 2728 2730
+ 297 368
+ 295 426
= 2732 2733
spec 1629 257 1630
spec 2734 259 2735
subst 2722 2724 1504 2731 2736
refl 2718
law 2738
subst 2721 2717 1504 2737 2739
+ 2713 1
= 2741 1623
spec 2493 260 2494
spec 2742 2711 2743
subst 2716 2718 1505 2740 2744
+ 2710 164
+ 2713 188
= 2747 2741
= 188 1
* 81 1876
* 111 1878
= 2751 1
* 81 948
* 81 1149
+ 2753 2754
* 111 950
* 111 1151
+ 2756 2757
= 2758 1
+ 257 2754
+ 295 2757
= 2761 368
= 2757 1
* 5 1175
* 17 2068
= 2765 61
refl 2764
law 2767
subst 2766 1175 82 2071 2768
* 945 17
spec 2037 17 2038
* 110 17
* 1125 83
= 2773 948
refl 2772
law 2775
subst 2774 110 945 1128 2776
= 1 2773
spec 2049 17 2055
subst 2778 2772 2754 2779 2776
subst 2763 2772 2770 2777 2780
subst 2763 2770 2764 2771 2781
subst 2763 2764 259 2769 2782
refl 2760
law 2784
subst 2762 2754 259 2783 2785
+ 1 2757
= 2758 2787
= 2756 1
* 1 1894
* 5 2027
= 2791 50
refl 2790
law 2793
subst 2792 1894 88 2030 2794
* 960 83
spec 2078 83 2079
* 117 83
* 116 80
= 2799 962
refl 2798
law 2801
subst 2800 117 960 1045 2802
= 1 2799
spec 1917 83 2088
subst 2804 2798 2753 2805 2802
subst 2789 2798 2796 2803 2806
subst 2789 2796 2790 2797 2807
subst 2789 2790 257 2795 2808
refl 2755
law 2810
subst 2788 2753 257 2809 2811
subst 2759 2760 2711 2786 2812
* 111 1967
+ 2756 112
= 2814 2815
spec 2105 948 2106
spec 2816 1149 2817
subst 2752 2755 2711 2813 2818
= 188 112
refl 164
law 2821
subst 2820 163 1876 1999 2822
subst 2749 2750 2711 2819 2823
refl 2746
law 2825
subst 2748 164 2711 2824 2826
+ 1 188
= 189 2828
= 147 1
* 84 2010
* 81 2012
= 2832 1
* 84 1011
* 84 1013
+ 2834 2835
* 81 1100
+ 2016 2837
= 2838 1
+ 254 2835
+ 261 2837
= 2841 307
= 2837 1
* 5 1932
* 17 1934
= 2845 61
refl 2844
law 2847
subst 2846 1932 85 1937 2848
* 1145 83
spec 1902 83 1903
* 1173 83
* 1175 80
= 2853 962
refl 2852
law 2855
subst 2854 1173 1145 1178 2856
= 1 2853
spec 1914 83 1920
subst 2858 2852 2835 2859 2856
subst 2843 2852 2850 2857 2860
subst 2843 2850 2844 2851 2861
subst 2843 2844 260 2849 2862
refl 2840
law 2864
subst 2842 2835 260 2863 2865
+ 1 2837
= 2838 2867
= 2016 1
* 1 1892
= 2026 50
refl 2870
law 2872
subst 2871 1892 89 1897 2873
* 943 17
spec 1944 17 1945
* 984 17
= 2040 948
refl 2877
law 2879
subst 2878 984 943 990 2880
= 1 2040
spec 1956 17 1957
subst 2882 2877 2834 2883 2880
subst 2869 2877 2875 2881 2884
subst 2869 2875 2870 2876 2885
subst 2869 2870 254 2874 2886
refl 2836
law 2888
subst 2868 2834 254 2887 2889
subst 2839 2840 2710 2866 2890
* 81 2098
+ 2016 117
= 2892 2893
spec 1974 1011 1975
spec 2894 1013 2895
subst 2833 2836 2710 2891 2896
= 147 117
refl 161
law 2899
subst 2898 159 2010 2123 2900
subst 2830 2831 2710 2897 2901
refl 165
law 2903
subst 2829 161 2710 2902 2904
subst 2709 2746 2712 2827 2905
subst 2709 2712 1505 2745 2906
refl 166
law 2908
subst 2708 165 1505 2907 2909
subst 2707 1506 1424 1564 2910
refl 167
law 2912
subst 2706 166 1424 2911 2913
subst 2705 1425 285 1500 2914
refl 182
law 2916
subst 2704 167 285 2915 2917
subst 240 2498 2147 2702 2918
subst 240 2147 272 2497 2919
subst 240 272 241 2146 2920
subst 240 241 183 253 2921
mp 184 220 2922
intro 2923
+ 46 245
+ 231 725
= 2925 2926
= 1 236
subst 2928 94 101 109 1816
+ 178 176
refl 2930
law 2931
subst 2927 101 94 2929 2932
mp 181 2924 2933
mp 173 174 2934
intro 2935
mp 158 160 2936
intro 2937
mp 143 109 2938
intro 2939
gen 2940
mp 105 109 2941
intro 2942
dne 2943
mp 127 109 2944
intro 2945
gen 2946
mp 108 109 2947
intro 2948
dne 2949
intro 2950
gen 2951
gen 2952
gen 2953
gen 2954
gen 2955
gen 2956
gen 2957
gen 2958
intro 2959
s 1
* 60 2961
* 5 2961
* 17 2963
= 2962 2964
imp 75 2965
all 2966
* 50 0
* 5 725
= 2968 2969
ind 75
* 60 0
= 2972 1
= 0 1
* 5 0
* 17 0
= 2976 61
= 1 2975
mul0 1
law 2979
refl 725
law 2981
subst 2978 725 0 2980 2982
refl 2975
law 2984
subst 2977 0 725 2983 2985
= 1 2976
mul0 5
law 2988
subst 2987 2975 0 2989 2985
subst 2974 2975 2969 2986 2990
mul0 50
law 2992
subst 2973 0 2969 2991 2993
mp 2970 2971 2994
* 185 6
= 2996 1
+ 73 60
* 185 5
+ 2999 185
= 3000 1
+ 74 60
* 83 60
+ 3003 185
= 3004 1
+ 50 5
* 17 3006
+ 60 17
* 83 3008
= 3009 162
* 17 6
= 1 3011
mulS 5 1
law 3013
refl 2963
law 3015
subst 3012 2963 3006 3014 3016
refl 3007
law 3018
subst 3010 3006 2963 3017 3019
= 1 3009
+ 60 1
* 83 3022
+ 3003 162
= 3023 3024
* 80 8
+ 186 952
= 3026 3027
all 3028
spec 65 17 109
spec 3029 50 3030
spec 3025 5 3031
subst 3021 3007 3002 3032 3019
subst 3005 3007 2964 3020 3033
+ 1 185
= 3000 3035
refl 2998
law 3037
subst 3036 73 74 109 3038
subst 3001 3002 2964 3034 3039
mulS 60 1
law 3041
subst 2997 2998 2964 3040 3042
intro 3043
gen 3044
mp 2967 2995 3045
gen 3046
gen 3047
mp 78 2960 3048
intro 3049
+ 83 17
* 3051 5
= 3052 1
* 1 18
* 5 3051
= 3055 1
+ 1011 55
+ 1013 1149
= 3058 1
+ 61 55
+ 144 1149
+ 144 1
= 3061 3062
spec 57 1 109
spec 56 5 3064
refl 3060
law 3066
subst 3063 55 50 3065 3067
+ 1 1149
= 3058 3069
spec 56 17 3064
refl 3057
law 3072
subst 3070 1011 61 3071 3073
subst 3059 3060 68 3068 3074
+ 83 1
* 5 3076
+ 1013 50
= 3077 3078
spec 65 1 109
spec 64 17 3080
spec 3079 5 3081
subst 3056 3057 68 3075 3082
* 3051 1
* 1 3051
= 3084 3085
spec 57 18 109
spec 3086 1 3087
subst 3053 3054 68 3083 3088
gen 3089
gen 3090
gen 3091
mp 72 3050 3092
intro 3093
+ 5 2961
* 17 3095
* 17 2961
+ 60 3097
= 3096 3098
imp 63 3099
all 3100
+ 1 0
* 5 3102
+ 50 2975
= 3103 3104
ind 63
+ 5 0
* 17 3107
= 3108 1
= 60 1
+ 50 0
+ 60 0
= 3112 3022
refl 3111
law 3114
subst 3113 0 2975 2990 3115
= 1 3112
add0 50
law 3118
subst 3117 3111 50 3119 3115
subst 3110 3111 3104 3116 3120
= 3108 61
add0 1
law 3123
refl 3103
law 3125
subst 3122 3102 1 3124 3126
subst 3109 50 3104 3121 3127
mp 3105 3106 3128
+ 17 6
* 83 3130
= 3131 1
* 17 9
s 18
* 83 3134
= 3135 1
+ 59 17
* 83 18
+ 3138 83
= 3139 1
+ 62 17
+ 185 144
+ 3142 83
= 3143 1
+ 61 17
+ 60 3145
+ 144 83
+ 185 3147
+ 185 1
= 3148 3149
* 83 6
= 1 3151
mulS 17 1
law 3153
refl 3097
law 3155
subst 3152 3097 3145 3154 3156
refl 3146
law 3158
subst 3150 3145 3097 3157 3159
+ 3142 1
+ 185 3062
= 3161 3162
+ 204 5
+ 3164 1
+ 204 8
= 3165 3166
all 3167
spec 23 60 109
spec 3168 61 3169
spec 3163 17 3170
subst 3144 3146 3098 3160 3171
+ 1 83
= 3139 3173
refl 3137
law 3175
subst 3174 59 62 109 3176
subst 3140 3141 3098 3172 3177
mulS 17 8
law 3179
subst 3136 3137 3098 3178 3180
= 3131 162
addS 5 1
law 3183
refl 3096
law 3185
subst 3182 3095 9 3184 3186
subst 3132 3133 3098 3181 3187
intro 3188
gen 3189
mp 3101 3129 3190
gen 3191
gen 3192
mp 66 3094 3193
intro 3194
* 2961 5
= 2963 3196
imp 56 3197
all 3198
= 725 42
ind 56
= 2975 1
* 0 5
= 1 3203
spec 43 1 109
refl 42
law 3206
subst 3204 42 0 3205 3207
subst 3202 0 42 3208 2980
mp 3200 3201 3209
= 3011 1
= 3008 1
+ 55 5
* 6 17
= 1 3214
spec 53 1 109
spec 52 5 3216
refl 3196
law 3218
subst 3215 3196 3213 3217 3219
+ 1 17
= 3008 3221
refl 3006
law 3223
subst 3222 50 55 109 3224
subst 3212 3213 3196 3220 3225
subst 3211 3006 3196 3226 3014
intro 3227
gen 3228
mp 3199 3210 3229
gen 3230
mp 58 3195 3231
intro 3232
* 6 2961
+ 2963 2961
= 3234 3235
imp 52 3236
all 3237
* 2961 0
+ 725 0
= 3239 3240
ind 52
* 6 0
= 3243 1
+ 2975 0
= 1 3245
add0 725
law 3247
refl 3240
law 3249
subst 3246 3240 725 3248 3250
subst 2974 725 3240 3251 2983
mul0 2961
law 3253
subst 3244 0 3240 3252 3254
mp 3241 3242 3255
s 17
* 3257 6
= 3258 1
+ 49 6
* 3257 5
+ 3261 3257
= 3262 1
+ 51 6
+ 60 5
+ 3265 3257
= 3266 1
+ 51 5
s 3268
+ 3265 17
s 3270
= 3271 1
+ 3006 1
s 3273
+ 3008 5
s 3275
= 3276 1
+ 3006 2961
+ 3008 6
+ 1 6
= 3279 3280
refl 3278
law 3282
subst 3281 3006 2963 3017 3283
= 1 3279
addS 3006 1
law 3286
subst 3285 3278 3274 3287 3283
subst 3277 3278 3235 3284 3288
= 3271 2961
+ 3265 1
+ 3022 5
= 3291 3292
+ 185 5
+ 3294 1
+ 3149 5
= 3295 3296
all 3297
spec 29 50 109
spec 3298 1 3299
spec 3293 5 3300
refl 3269
law 3302
subst 3290 3268 3273 3301 3303
subst 3272 3274 3235 3289 3304
addS 51 5
law 3306
subst 3267 3269 3235 3305 3307
+ 1 3257
= 3262 3309
refl 3260
law 3311
subst 3310 49 51 109 3312
subst 3263 3264 3235 3308 3313
mulS 6 1
law 3315
subst 3259 3260 3235 3314 3316
intro 3317
gen 3318
mp 3238 3256 3319
gen 3320
mp 54 3233 3321
intro 3322
* 5 45
= 3324 1
+ 725 1
+ 2975 5
= 3327 1
spec 3 1 109
= 3327 13
refl 3326
law 3331
subst 3330 725 0 2980 3332
subst 3328 2 1 3329 3333
mulS 1 0
law 3335
subst 3325 3326 1 3334 3336
gen 3337
mp 48 3323 3338
intro 3339
* 0 2961
= 3341 0
imp 43 3342
all 3343
* 0 0
= 3345 0
ind 43
mul0 0
law 3348
mp 3346 3347 3349
* 0 6
= 3351 1
+ 42 0
+ 3203 0
= 3354 1
add0 42
law 3356
subst 3355 42 0 109 3357
mulS 0 1
law 3359
subst 3352 3353 0 3358 3360
intro 3361
gen 3362
mp 3344 3350 3363
mp 44 3340 3364
intro 3365
+ 17 2961
= 3367 3095
imp 3368 37
imp 38 3369
all 3370
= 3107 3102
= 5 1
imp 3372 3373
ind 38
= 17 1
+ 17 0
= 3377 1
subst 3378 3102 1 3124 109
= 1 3377
add0 5
law 3381
refl 3107
law 3383
subst 3380 3107 5 3382 3384
subst 3376 3107 1 3379 3385
intro 3386
mp 3374 3375 3387
s 25
= 3389 9
inj 25 8
law 3391
+ 83 5
s 3393
= 3394 1
+ 83 6
= 3396 1
subst 3397 3095 9 3184 109
= 1 3396
addS 17 1
law 3400
refl 3367
law 3402
subst 3399 3367 3389 3401 3403
subst 3395 3367 9 3398 3404
mp 3390 3392 3405
mp 36 109 3406
intro 3407
intro 3408
gen 3409
mp 3371 3388 3410
gen 3411
gen 3412
mp 41 3366 3413
intro 3414
+ 83 18
= 3416 1
+ 3051 5
= 3418 1
+ 5 17
+ 3420 1
+ 17 83
+ 3422 1
+ 17 3076
= 3423 3424
+ 3393 1
+ 83 8
= 3426 3427
all 3428
spec 23 5 109
spec 3429 17 3430
spec 3425 1 3431
= 3418 13
= 3076 3173
spec 15 17 109
spec 3434 5 3435
refl 19
law 3437
subst 3433 18 3420 3436 3438
subst 3419 3421 31 3432 3439
= 1 3418
+ 3051 1
+ 83 25
= 3442 3443
+ 80 5
+ 3445 1
+ 80 8
= 3446 3447
all 3448
spec 23 17 109
spec 3449 5 3450
spec 3444 1 3451
subst 3441 19 20 3452 3438
subst 3417 19 31 3440 3453
gen 3454
gen 3455
gen 3456
mp 35 3415 3457
intro 3458
+ 17 13
+ 3393 17
= 1 3461
spec 3449 1 3450
spec 3428 5 3463
refl 26
law 3465
subst 3462 26 3460 3464 3466
= 3416 3076
= 25 3221
spec 15 5 109
spec 3469 1 3470
refl 20
law 3472
subst 3468 8 13 3471 3473
subst 3417 3460 26 3467 3474
subst 3419 20 26 3475 3452
gen 3476
gen 3477
gen 3478
mp 30 3459 3479
intro 3480
+ 18 2961
+ 17 3095
= 3482 3483
imp 21 3484
all 3485
+ 8 0
+ 5 3102
= 3487 3488
ind 21
+ 18 0
= 3491 1
= 18 25
= 1 3107
refl 3102
law 3495
subst 3494 3102 1 3124 3496
refl 8
law 3498
subst 3493 1 3102 3497 3499
add0 8
law 3501
subst 3492 8 3488 3500 3502
mp 3489 3490 3503
+ 3051 6
= 3505 1
s 19
s 3418
= 3508 1
s 20
s 3416
= 3511 1
+ 17 9
+ 83 3134
= 3514 3076
= 1 3130
refl 3095
law 3517
subst 3516 3095 9 3184 3518
refl 3513
law 3520
subst 3515 9 3095 3519 3521
= 1 3514
addS 17 8
law 3524
subst 3523 3513 3510 3525 3521
subst 3512 3513 3483 3522 3526
= 3508 2961
refl 3507
law 3529
subst 3528 19 20 109 3530
subst 3509 3510 3483 3527 3531
addS 18 1
law 3533
subst 3506 3507 3483 3532 3534
intro 3535
gen 3536
mp 3486 3504 3537
gen 3538
gen 3539
mp 24 3481 3540
intro 3541
+ 2961 5
= 3095 3543
imp 14 3544
all 3545
= 3102 2
ind 14
= 3107 1
+ 0 5
= 1 3550
refl 2
law 3552
subst 3551 2 1 3329 3553
subst 3549 1 2 3554 3124
mp 3547 3548 3555
= 3130 1
= 3134 1
s 13
+ 6 17
= 1 3560
spec 11 1 109
spec 10 5 3562
refl 3543
law 3564
subst 3561 3543 3559 3563 3565
= 3134 2961
refl 9
law 3568
subst 3567 8 13 109 3569
subst 3558 3559 3543 3566 3570
subst 3557 9 3543 3571 3184
intro 3572
gen 3573
mp 3546 3556 3574
gen 3575
mp 16 3542 3576
intro 3577
+ 6 2961
s 3095
= 3579 3580
imp 10 3581
all 3582
+ 2961 0
s 3102
= 3584 3585
ind 10
+ 6 0
= 3588 1
= 6 2961
refl 2961
law 3591
subst 3590 1 3102 3497 3592
add0 2961
law 3594
subst 3589 2961 3585 3593 3595
mp 3586 3587 3596
+ 3257 6
= 3598 1
s 7
+ 3257 5
s 3601
= 3602 1
s 9
s 3134
= 3605 2961
refl 3604
law 3607
subst 3606 9 3095 3519 3608
= 3602 2961
refl 3600
law 3611
subst 3610 7 9 109 3612
subst 3603 3604 3580 3609 3613
addS 6 1
law 3615
subst 3599 3600 3580 3614 3616
intro 3617
gen 3618
mp 3583 3597 3619
gen 3620
mp 12 3578 3621
intro 3622
+ 0 2961
= 3624 2961
imp 3 3625
all 3626
+ 0 0
= 3628 0
ind 3
add0 0
law 3631
mp 3629 3630 3632
+ 0 6
= 3634 1
s 2
s 3550
= 3637 2961
refl 3636
law 3639
subst 3638 2 1 109 3640
addS 0 1
law 3642
subst 3635 3636 2961 3641 3643
intro 3644
gen 3645
mp 3627 3633 3646
mp 4 3623 3647"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((((n7 * n0) + (n6 * n1)) * n8) + (((n6 * n0) + (n7 * n1)) * n9)))) = (n3 + (n4 + ((((n6 * n0) + (n7 * n1)) * n8) + (((n7 * n0) + (n6 * n1)) * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((((n7 * n0) + (n6 * n1)) * n8) + (((n6 * n0) + (n7 * n1)) * n9)))) = (n3 + (n4 + ((((n6 * n0) + (n7 * n1)) * n8) + (((n7 * n0) + (n6 * n1)) * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9)))))))))))))))) :=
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
