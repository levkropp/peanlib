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
  peanis_table% "v n9
v n5
* 0 1
v n8
v n4
* 3 4
+ 2 5
v n7
+ 6 7
v n2
v n1
* 3 10
v n0
* 0 12
+ 11 13
+ 9 14
+ 8 15
* 3 1
* 0 4
+ 17 18
v n6
+ 19 20
v n3
* 0 10
* 3 12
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
+ 7 15
+ 20 26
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
* 76 96
v n4
* 74 98
+ 97 99
+ 100 73
+ 101 79
* 74 96
* 76 98
+ 103 104
+ 105 81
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
* 76 81
* 118 96
+ 219 220
+ 221 73
* 118 17
+ 223 83
+ 98 224
+ 222 225
* 226 45
* 118 81
+ 228 97
+ 229 74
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
* 98 74
* 98 76
* 96 74
* 96 76
+ 81 73
+ 259 260
+ 258 261
+ 257 262
+ 256 263
+ 82 264
+ 17 265
+ 255 266
+ 254 267
+ 253 268
+ 252 269
+ 197 244
= 1 271
= 271 1
+ 258 81
+ 257 274
+ 82 275
+ 255 276
+ 252 277
+ 259 73
+ 256 279
+ 17 280
+ 254 281
+ 253 282
+ 278 283
* 17 118
* 96 118
* 81 76
+ 287 73
+ 286 288
+ 98 289
+ 285 290
+ 255 291
* 5 118
* 17 76
* 81 118
+ 295 74
+ 259 296
+ 82 297
+ 294 298
+ 293 299
+ 292 300
= 301 1
+ 277 283
+ 252 303
+ 291 300
+ 255 305
+ 255 1
= 306 307
= 305 1
+ 254 266
+ 253 310
+ 255 311
+ 73 74
+ 295 313
+ 287 314
+ 286 315
+ 259 316
+ 98 317
+ 82 318
+ 294 319
+ 293 320
+ 285 321
= 322 1
+ 255 310
+ 253 324
+ 285 320
+ 293 326
+ 293 1
= 327 328
+ 294 1
+ 285 330
+ 285 1
+ 294 332
= 331 333
* 82 134
+ 335 8
+ 335 1
+ 5 337
= 336 338
all 339
spec 34 255 117
spec 340 254 341
spec 334 266 342
refl 325
law 344
subst 329 324 268 343 345
+ 285 328
+ 293 332
= 347 348
spec 340 253 341
spec 349 310 350
subst 323 325 269 346 351
+ 276 283
+ 255 353
+ 290 300
+ 285 355
= 356 332
= 355 1
+ 17 264
+ 254 359
+ 253 360
+ 82 361
+ 82 317
+ 294 363
+ 293 364
+ 98 365
= 366 1
+ 82 360
+ 253 368
+ 98 364
+ 293 370
= 371 328
= 370 1
+ 82 359
+ 254 374
+ 98 363
+ 294 376
= 377 330
+ 82 1
+ 98 379
+ 98 1
+ 82 381
= 380 382
+ 96 8
+ 5 166
= 384 385
all 386
spec 34 82 117
spec 387 17 388
spec 383 264 389
refl 375
law 391
subst 378 374 266 390 392
+ 98 330
+ 294 381
= 394 395
spec 387 254 388
spec 396 359 397
subst 373 375 310 393 398
refl 369
law 400
subst 372 368 310 399 401
+ 98 328
+ 293 381
= 403 404
spec 387 253 388
spec 405 360 406
subst 367 369 311 402 407
+ 275 283
+ 82 409
+ 289 300
+ 98 411
= 412 381
= 411 1
+ 256 262
+ 17 415
+ 254 416
+ 253 417
+ 257 418
+ 259 315
+ 82 420
+ 294 421
+ 293 422
+ 286 423
= 424 1
+ 257 417
+ 253 426
+ 286 422
+ 293 428
= 429 328
= 428 1
+ 257 416
+ 254 432
+ 286 421
+ 294 434
= 435 330
= 434 1
+ 257 415
+ 17 438
+ 286 420
+ 82 440
= 441 379
+ 259 1
+ 286 443
+ 286 1
+ 259 445
= 444 446
* 81 134
+ 448 8
+ 448 1
+ 5 450
= 449 451
all 452
spec 34 257 117
spec 453 256 454
spec 447 262 455
refl 439
law 457
subst 442 438 264 456 458
+ 286 379
+ 82 445
= 460 461
spec 453 17 454
spec 462 415 463
subst 437 439 359 459 464
refl 433
law 466
subst 436 432 359 465 467
+ 286 330
+ 294 445
= 469 470
spec 453 254 454
spec 471 416 472
subst 431 433 360 468 473
refl 427
law 475
subst 430 426 360 474 476
+ 286 328
+ 293 445
= 478 479
spec 453 253 454
spec 480 417 481
subst 425 427 361 477 482
+ 274 283
+ 257 484
+ 288 300
+ 286 486
= 487 445
= 486 1
+ 256 261
+ 17 490
+ 254 491
+ 253 492
+ 258 493
+ 259 314
+ 82 495
+ 294 496
+ 293 497
+ 287 498
= 499 1
+ 258 492
+ 253 501
+ 287 497
+ 293 503
= 504 328
= 503 1
+ 258 491
+ 254 507
+ 287 496
+ 294 509
= 510 330
= 509 1
+ 258 490
+ 17 513
+ 287 495
+ 82 515
= 516 379
+ 287 443
+ 287 1
+ 259 519
= 518 520
* 73 118
+ 522 8
+ 522 1
+ 5 524
= 523 525
all 526
spec 34 258 117
spec 527 256 528
spec 521 261 529
refl 514
law 531
subst 517 513 415 530 532
+ 287 379
+ 82 519
= 534 535
spec 527 17 528
spec 536 490 537
subst 512 514 416 533 538
refl 508
law 540
subst 511 507 416 539 541
+ 287 330
+ 294 519
= 543 544
spec 527 254 528
spec 545 491 546
subst 506 508 417 542 547
refl 502
law 549
subst 505 501 417 548 550
+ 287 328
+ 293 519
= 552 553
spec 527 253 528
spec 554 492 555
subst 500 502 418 551 556
+ 81 283
+ 258 558
+ 73 300
+ 287 560
= 561 519
= 560 1
+ 81 282
+ 253 564
+ 73 299
+ 293 566
= 567 328
= 566 1
+ 81 281
+ 254 570
+ 73 298
+ 294 572
= 573 330
= 572 1
+ 81 280
+ 17 576
+ 73 297
+ 82 578
= 579 379
= 578 1
+ 81 279
+ 256 582
+ 73 296
+ 259 584
= 585 443
+ 295 1
+ 73 587
+ 73 1
+ 295 589
= 588 590
+ 74 8
+ 74 1
+ 5 593
= 592 594
all 595
spec 34 81 117
spec 596 259 597
spec 591 73 598
refl 583
law 600
subst 586 582 261 599 601
+ 73 443
+ 259 589
= 603 604
spec 596 256 597
spec 605 279 606
subst 581 583 490 602 607
refl 577
law 609
subst 580 576 490 608 610
+ 73 379
+ 82 589
= 612 613
spec 596 17 597
spec 614 280 615
subst 575 577 491 611 616
refl 571
law 618
subst 574 570 491 617 619
+ 73 330
+ 294 589
= 621 622
spec 596 254 597
spec 623 281 624
subst 569 571 492 620 625
refl 565
law 627
subst 568 564 492 626 628
+ 73 328
+ 293 589
= 630 631
spec 596 253 597
spec 632 282 633
subst 563 565 493 629 634
refl 559
law 636
subst 562 558 493 635 637
+ 288 1
+ 287 589
= 639 640
+ 522 5
+ 642 1
= 643 523
all 644
spec 23 258 117
spec 645 81 646
spec 641 283 647
subst 489 559 494 638 648
subst 489 494 418 557 649
refl 485
law 651
subst 488 484 418 650 652
+ 289 1
+ 286 639
= 654 655
+ 448 5
+ 657 1
= 658 449
all 659
spec 23 257 117
spec 660 274 661
spec 656 283 662
subst 414 485 419 653 663
subst 414 419 361 483 664
refl 410
law 666
subst 413 409 361 665 667
+ 290 1
+ 98 654
= 669 670
+ 96 5
+ 672 1
= 673 384
all 674
spec 23 82 117
spec 675 275 676
spec 671 283 677
subst 358 410 362 668 678
subst 358 362 311 408 679
refl 354
law 681
subst 357 353 311 680 682
+ 291 1
+ 285 669
= 684 685
+ 335 5
+ 687 1
= 688 336
all 689
spec 23 255 117
spec 690 276 691
spec 686 283 692
subst 309 354 312 683 693
subst 309 312 269 352 694
refl 304
law 696
subst 308 303 269 695 697
+ 292 1
+ 255 684
= 699 700
+ 285 5
+ 702 1
+ 285 8
= 703 704
all 705
spec 23 252 117
spec 706 277 707
spec 701 283 708
subst 302 304 270 698 709
+ 278 180
+ 292 244
= 712 699
= 244 1
+ 283 0
add0 283
law 716
+ 283 179
+ 300 243
+ 300 1
= 719 720
= 243 1
* 278 0
mul0 278
law 724
* 1 0
= 243 726
= 226 1
+ 255 82
+ 252 729
+ 275 730
+ 285 98
+ 255 732
+ 289 733
= 734 1
+ 82 274
+ 255 736
+ 252 737
+ 257 738
+ 98 288
+ 285 740
+ 255 741
+ 286 742
= 743 1
+ 257 737
+ 252 745
+ 286 741
+ 255 747
= 748 307
= 747 1
+ 257 736
+ 255 751
+ 286 740
+ 285 753
= 754 332
+ 286 381
+ 98 445
= 756 757
spec 453 82 454
spec 758 274 759
refl 752
law 761
subst 755 751 276 760 762
+ 286 332
+ 285 445
= 764 765
spec 453 255 454
spec 766 736 767
subst 750 752 277 763 768
refl 746
law 770
subst 749 745 277 769 771
+ 286 307
+ 255 445
= 773 774
spec 453 252 454
spec 775 737 776
subst 744 746 278 772 777
+ 274 730
+ 257 779
+ 288 733
+ 286 781
= 782 445
= 781 1
+ 82 81
+ 255 785
+ 252 786
+ 258 787
+ 98 73
+ 285 789
+ 255 790
+ 287 791
= 792 1
+ 258 786
+ 252 794
+ 287 790
+ 255 796
= 797 307
= 796 1
+ 258 785
+ 255 800
+ 287 789
+ 285 802
= 803 332
+ 287 381
+ 98 519
= 805 806
spec 527 82 528
spec 807 81 808
refl 801
law 810
subst 804 800 736 809 811
+ 287 332
+ 285 519
= 813 814
spec 527 255 528
spec 815 785 816
subst 799 801 737 812 817
refl 795
law 819
subst 798 794 737 818 820
+ 287 307
+ 255 519
= 822 823
spec 527 252 528
spec 824 786 825
subst 793 795 738 821 826
+ 81 730
+ 258 828
+ 73 733
+ 287 830
= 831 519
= 830 1
+ 81 729
+ 252 834
+ 73 732
+ 255 836
= 837 307
= 836 1
+ 255 202
+ 73 98
+ 285 841
= 842 332
+ 1 73
= 589 844
spec 15 81 117
spec 845 82 846
refl 840
law 848
subst 843 202 785 847 849
+ 73 332
+ 285 589
= 851 852
spec 596 255 597
spec 853 82 854
subst 839 840 786 850 855
refl 835
law 857
subst 838 834 786 856 858
+ 73 307
+ 255 589
= 860 861
spec 596 252 597
spec 862 729 863
subst 833 835 787 859 864
refl 829
law 866
subst 832 828 787 865 867
spec 641 730 647
subst 784 829 788 868 869
subst 784 788 738 827 870
refl 780
law 872
subst 783 779 738 871 873
spec 656 730 662
subst 735 780 739 874 875
subst 735 739 278 778 876
+ 275 86
+ 289 225
= 879 654
= 225 1
+ 252 255
+ 82 882
+ 255 285
+ 98 884
= 885 1
+ 82 255
+ 252 887
+ 98 285
+ 255 889
= 890 307
+ 1 98
= 381 892
spec 15 82 117
spec 893 255 894
refl 888
law 896
subst 891 887 729 895 897
+ 98 307
+ 255 381
= 899 900
spec 387 252 388
spec 901 255 902
subst 886 888 730 898 903
= 225 381
= 224 1
+ 255 252
+ 1 285
= 332 908
spec 15 255 117
spec 909 252 910
+ 255 84
+ 285 83
= 913 332
= 77 253
spec 57 74 117
spec 915 1 916
refl 912
law 918
subst 914 84 252 917 919
+ 1 83
= 224 921
* 1 118
= 119 923
spec 57 76 117
spec 924 5 925
refl 85
law 927
subst 922 83 255 926 928
subst 906 912 907 920 929
subst 906 907 882 911 930
refl 86
law 932
subst 905 85 882 931 933
subst 881 883 730 904 934
refl 878
law 936
subst 880 86 730 935 937
+ 1 225
= 226 939
= 222 1
+ 257 258
+ 942 81
+ 286 287
+ 944 1
+ 286 519
= 945 946
spec 660 258 661
spec 947 81 948
= 222 844
= 221 1
+ 258 257
+ 1 287
= 519 953
spec 15 258 117
spec 954 257 955
+ 258 104
+ 287 220
= 958 519
spec 924 98 925
refl 957
law 961
subst 959 104 257 960 962
+ 1 220
= 221 964
spec 915 96 916
refl 105
law 967
subst 965 103 258 966 968
subst 951 957 952 963 969
subst 951 952 942 956 970
refl 106
law 972
subst 950 105 942 971 973
subst 941 943 275 949 974
refl 107
law 976
subst 940 106 275 975 977
subst 728 878 731 938 978
subst 728 731 278 877 979
refl 179
law 981
subst 727 107 278 980 982
subst 722 723 0 725 983
refl 718
law 985
subst 721 179 0 984 986
+ 1 243
= 244 988
= 242 1
* 283 45
* 300 45
= 992 1
* 253 45
* 282 45
+ 994 995
* 293 45
* 299 45
+ 997 998
= 999 1
+ 253 995
+ 293 998
= 1002 328
= 998 1
* 254 45
* 281 45
+ 1005 1006
* 294 45
* 298 45
+ 1008 1009
= 1010 1
+ 254 1006
+ 294 1009
= 1013 330
= 1009 1
* 17 45
* 280 45
+ 1016 1017
* 82 45
* 297 45
+ 1019 1020
= 1021 1
+ 17 1017
+ 82 1020
= 1024 379
= 1020 1
* 256 45
* 279 45
+ 1027 1028
* 259 45
* 296 45
+ 1030 1031
= 1032 1
+ 256 1028
+ 259 1031
= 1035 443
= 1031 1
* 73 45
+ 1030 1038
* 295 45
* 74 45
+ 1040 1041
= 1042 1
+ 259 1038
+ 295 1041
= 1045 587
spec 47 73 117
refl 1044
law 1048
subst 1046 1038 73 1047 1049
+ 1 1041
= 1042 1051
spec 47 259 117
refl 1039
law 1054
subst 1052 1030 259 1053 1055
subst 1043 1044 279 1050 1056
* 296 1
* 295 1
+ 1059 84
= 1058 1060
* 73 134
+ 1062 5
* 1063 1
* 1062 1
+ 1065 50
= 1064 1066
all 1067
spec 71 259 117
spec 1068 73 1069
spec 1061 45 1070
subst 1037 1039 279 1057 1071
refl 1034
law 1073
subst 1036 1028 279 1072 1074
+ 1 1031
= 1032 1076
spec 47 256 117
refl 1029
law 1079
subst 1077 1027 256 1078 1080
subst 1033 1034 280 1075 1081
* 297 1
* 259 1
+ 1084 1058
= 1083 1085
+ 295 5
* 1087 1
+ 1059 50
= 1088 1089
all 1090
spec 71 256 117
spec 1091 279 1092
spec 1086 45 1093
subst 1026 1029 280 1082 1094
refl 1023
law 1096
subst 1025 1017 280 1095 1097
+ 1 1020
= 1021 1099
spec 47 17 117
refl 1018
law 1102
subst 1100 1016 17 1101 1103
subst 1022 1023 281 1098 1104
* 298 1
* 82 1
+ 1107 1083
= 1106 1108
* 163 1
* 98 1
+ 1111 50
= 1110 1112
all 1113
spec 71 17 117
spec 1114 280 1115
spec 1109 45 1116
subst 1015 1018 281 1105 1117
refl 1012
law 1119
subst 1014 1006 281 1118 1120
+ 1 1009
= 1010 1122
spec 47 254 117
refl 1007
law 1125
subst 1123 1005 254 1124 1126
subst 1011 1012 282 1121 1127
* 299 1
* 294 1
+ 1130 1106
= 1129 1131
* 82 118
+ 1133 5
* 1134 1
* 1133 1
+ 1136 50
= 1135 1137
all 1138
spec 71 254 117
spec 1139 281 1140
spec 1132 45 1141
subst 1004 1007 282 1128 1142
refl 1001
law 1144
subst 1003 995 282 1143 1145
+ 1 998
= 999 1147
spec 47 253 117
refl 996
law 1150
subst 1148 994 253 1149 1151
subst 1000 1001 283 1146 1152
* 300 1
* 293 1
+ 1155 1129
= 1154 1156
* 17 134
+ 1158 5
* 1159 1
* 1158 1
+ 1161 50
= 1160 1162
all 1163
spec 71 253 117
spec 1164 282 1165
spec 1157 45 1166
subst 993 996 283 1153 1167
= 242 46
= 234 1
+ 254 17
+ 253 1171
+ 280 1172
+ 294 82
+ 293 1174
+ 297 1175
= 1176 1
+ 17 279
+ 254 1178
+ 253 1179
+ 256 1180
+ 82 296
+ 294 1182
+ 293 1183
+ 259 1184
= 1185 1
+ 256 1179
+ 253 1187
+ 259 1183
+ 293 1189
= 1190 328
= 1189 1
+ 256 1178
+ 254 1193
+ 259 1182
+ 294 1195
= 1196 330
+ 259 379
+ 82 443
= 1198 1199
+ 295 8
+ 5 587
= 1201 1202
all 1203
spec 34 256 117
spec 1204 17 1205
spec 1200 279 1206
refl 1194
law 1208
subst 1197 1193 281 1207 1209
+ 259 330
+ 294 443
= 1211 1212
spec 1204 254 1205
spec 1213 1178 1214
subst 1192 1194 282 1210 1215
refl 1188
law 1217
subst 1191 1187 282 1216 1218
+ 259 328
+ 293 443
= 1220 1221
spec 1204 253 1205
spec 1222 1179 1223
subst 1186 1188 283 1219 1224
+ 279 1172
+ 256 1226
+ 296 1175
+ 259 1228
= 1229 443
= 1228 1
+ 17 73
+ 254 1232
+ 253 1233
+ 259 1234
+ 82 74
+ 294 1236
+ 293 1237
+ 295 1238
= 1239 1
+ 259 1233
+ 253 1241
+ 295 1237
+ 293 1243
= 1244 328
= 1243 1
+ 259 1232
+ 254 1247
+ 295 1236
+ 294 1249
= 1250 330
+ 295 379
+ 82 587
= 1252 1253
+ 1062 8
+ 1062 1
+ 5 1256
= 1255 1257
all 1258
spec 34 259 117
spec 1259 17 1260
spec 1254 73 1261
refl 1248
law 1263
subst 1251 1247 1178 1262 1264
+ 295 330
+ 294 587
= 1266 1267
spec 1259 254 1260
spec 1268 1232 1269
subst 1246 1248 1179 1265 1270
refl 1242
law 1272
subst 1245 1241 1179 1271 1273
+ 295 328
+ 293 587
= 1275 1276
spec 1259 253 1260
spec 1277 1233 1278
subst 1240 1242 1180 1274 1279
+ 73 1172
+ 259 1281
+ 74 1175
+ 295 1283
= 1284 587
= 1283 1
+ 73 1171
+ 253 1287
+ 74 1174
+ 293 1289
= 1290 328
= 1289 1
+ 254 204
+ 74 82
+ 294 1294
= 1295 330
+ 1 74
= 593 1297
spec 15 73 117
spec 1298 17 1299
refl 1293
law 1301
subst 1296 204 1232 1300 1302
+ 74 330
+ 294 593
= 1304 1305
+ 76 8
+ 76 1
+ 5 1308
= 1307 1309
all 1310
spec 34 73 117
spec 1311 254 1312
spec 1306 17 1313
subst 1292 1293 1233 1303 1314
refl 1288
law 1316
subst 1291 1287 1233 1315 1317
+ 74 328
+ 293 593
= 1319 1320
spec 1311 253 1312
spec 1321 1171 1322
subst 1286 1288 1234 1318 1323
refl 1282
law 1325
subst 1285 1281 1234 1324 1326
+ 296 1
+ 295 593
= 1328 1329
+ 1063 1
= 1331 1255
all 1332
spec 23 259 117
spec 1333 73 1334
spec 1330 1172 1335
subst 1231 1282 1235 1327 1336
subst 1231 1235 1180 1280 1337
refl 1227
law 1339
subst 1230 1226 1180 1338 1340
+ 297 1
+ 259 1328
= 1342 1343
+ 1087 1
= 1345 1201
all 1346
spec 23 256 117
spec 1347 279 1348
spec 1344 1172 1349
subst 1177 1227 1181 1341 1350
subst 1177 1181 283 1225 1351
+ 280 79
+ 297 233
= 1354 1342
= 233 1
+ 253 254
+ 17 1357
+ 293 294
+ 82 1359
= 1360 1
+ 17 254
+ 253 1362
+ 82 294
+ 293 1364
= 1365 328
+ 1 82
= 379 1367
spec 15 17 117
spec 1368 254 1369
refl 1363
law 1371
subst 1366 1362 1171 1370 1372
+ 82 328
+ 293 379
= 1374 1375
+ 98 8
+ 5 381
= 1377 1378
all 1379
spec 34 17 117
spec 1380 253 1381
spec 1376 254 1382
subst 1361 1363 1172 1373 1383
= 233 379
= 232 1
+ 254 253
+ 1 294
= 330 1388
spec 15 254 117
spec 1389 253 1390
+ 254 77
+ 294 123
= 1393 330
spec 924 1 925
refl 1392
law 1396
subst 1394 77 253 1395 1397
+ 1 123
= 232 1399
spec 915 5 916
refl 78
law 1402
subst 1400 75 254 1401 1403
subst 1386 1392 1387 1398 1404
subst 1386 1387 1357 1391 1405
refl 79
law 1407
subst 1385 78 1357 1406 1408
subst 1356 1358 1172 1384 1409
refl 1353
law 1411
subst 1355 79 1172 1410 1412
+ 1 233
= 234 1414
= 230 1
+ 256 259
+ 1417 73
+ 259 295
+ 1419 1
+ 259 587
= 1420 1421
spec 1347 259 1348
spec 1422 73 1423
= 230 1297
= 229 1
+ 259 256
+ 1 295
= 587 1428
spec 15 259 117
spec 1429 256 1430
+ 259 99
+ 295 97
= 1433 587
spec 915 98 916
refl 1432
law 1436
subst 1434 99 256 1435 1437
+ 1 97
= 229 1439
spec 924 96 925
refl 100
law 1442
subst 1440 97 259 1441 1443
subst 1426 1432 1427 1438 1444
subst 1426 1427 1417 1431 1445
refl 101
law 1447
subst 1425 100 1417 1446 1448
subst 1416 1418 280 1424 1449
refl 102
law 1451
subst 1415 101 280 1450 1452
subst 1170 1353 1173 1413 1453
subst 1170 1173 283 1352 1454
refl 178
law 1456
subst 1169 102 283 1455 1457
subst 990 991 283 1168 1458
subst 989 178 283 1459 247
subst 714 718 715 987 1460
subst 714 715 283 717 1461
refl 711
law 1463
subst 713 180 283 1462 1464
+ 1 244
= 271 1466
= 197 1
+ 82 942
+ 255 1469
+ 252 1470
+ 81 1471
+ 98 944
+ 285 1473
+ 255 1474
+ 73 1475
= 1476 1
+ 81 1470
+ 252 1478
+ 73 1474
+ 255 1480
= 1481 307
= 1480 1
+ 81 1469
+ 255 1484
+ 73 1473
+ 285 1486
= 1487 332
= 1486 1
+ 81 942
+ 82 1490
+ 73 944
+ 98 1492
= 1493 381
= 1492 1
+ 81 258
+ 257 1496
+ 73 287
+ 286 1498
= 1499 445
spec 845 258 846
refl 1497
law 1502
subst 1500 1496 274 1501 1503
+ 73 445
+ 286 589
= 1505 1506
spec 596 257 597
spec 1507 258 1508
subst 1495 1497 275 1504 1509
refl 1491
law 1511
subst 1494 1490 275 1510 1512
+ 73 381
+ 98 589
= 1514 1515
spec 596 82 597
spec 1516 942 1517
subst 1489 1491 276 1513 1518
refl 1485
law 1520
subst 1488 1484 276 1519 1521
spec 853 1469 854
subst 1483 1485 277 1522 1523
refl 1479
law 1525
subst 1482 1478 277 1524 1526
spec 862 1470 863
subst 1477 1479 278 1527 1528
= 197 589
= 196 1
+ 255 942
+ 252 1532
+ 82 1533
+ 285 944
+ 255 1535
+ 98 1536
= 1537 1
+ 82 1532
+ 252 1539
+ 98 1535
+ 255 1541
= 1542 307
+ 98 332
+ 285 381
= 1544 1545
spec 387 255 388
spec 1546 942 1547
refl 1540
law 1549
subst 1543 1539 1470 1548 1550
spec 901 1532 902
subst 1538 1540 1471 1551 1552
= 196 381
= 195 1
+ 255 257
+ 252 258
+ 1556 1557
+ 285 286
+ 255 287
+ 1559 1560
= 1561 1
+ 252 942
+ 255 1563
+ 285 307
+ 255 332
= 1565 1566
spec 340 252 341
spec 1567 942 1568
+ 257 1557
+ 255 1570
+ 286 1560
+ 285 1572
= 1573 332
spec 775 258 776
refl 1571
law 1576
subst 1574 1570 1563 1575 1577
+ 1559 1
= 1579 765
spec 690 257 691
spec 1580 1557 1581
subst 1562 1571 1564 1578 1582
subst 1562 1564 1533 1569 1583
+ 1556 172
+ 1559 194
= 1586 1579
= 194 1
+ 1 96
* 74 1589
+ 5 81
* 76 1591
= 1592 1
+ 84 103
+ 83 219
= 1595 1
+ 252 103
+ 255 219
= 1598 307
refl 1597
law 1600
subst 1599 103 258 966 1601
+ 1 219
= 1595 1603
refl 1594
law 1605
subst 1604 84 252 917 1606
subst 1596 1597 1557 1602 1607
* 76 8
+ 83 77
= 1609 1610
* 118 8
+ 123 119
= 1612 1613
all 1614
spec 65 74 117
spec 1615 1 1616
spec 1611 96 1617
subst 1593 1594 1557 1608 1618
= 194 77
+ 81 1
+ 1 81
= 1621 1622
spec 15 96 117
spec 1623 1 1624
refl 172
law 1626
subst 1620 166 1589 1625 1627
subst 1588 1590 1557 1619 1628
refl 1585
law 1630
subst 1587 172 1557 1629 1631
+ 1 194
= 195 1633
= 155 1
+ 5 98
* 76 1636
+ 17 96
* 118 1638
= 1639 1
+ 83 104
+ 223 220
= 1642 1
+ 255 104
+ 285 220
= 1645 332
refl 1644
law 1647
subst 1646 104 257 960 1648
= 1642 964
refl 1641
law 1651
subst 1650 83 255 926 1652
subst 1643 1644 1556 1649 1653
* 118 25
+ 223 119
= 1655 1656
* 134 8
+ 139 135
= 1658 1659
all 1660
spec 65 76 117
spec 1661 5 1662
spec 1657 98 1663
subst 1640 1641 1556 1654 1664
= 155 119
= 166 1589
spec 15 98 117
spec 1667 5 1668
refl 171
law 1670
subst 1666 163 1636 1669 1671
subst 1635 1637 1556 1665 1672
refl 173
law 1674
subst 1634 171 1556 1673 1675
subst 1555 1585 1558 1632 1676
subst 1555 1558 1533 1584 1677
refl 174
law 1679
subst 1554 173 1533 1678 1680
subst 1531 1534 1471 1553 1681
refl 175
law 1683
subst 1530 174 1471 1682 1684
subst 1468 1472 278 1529 1685
refl 239
law 1687
subst 1467 175 278 1686 1688
subst 273 711 284 1465 1689
subst 273 284 270 710 1690
subst 272 239 270 1691 1688
+ 283 278
+ 300 292
= 1694 1
+ 252 268
+ 253 1696
+ 293 307
+ 255 328
= 1698 1699
+ 1158 8
+ 1158 1
+ 5 1702
= 1701 1703
all 1704
spec 34 253 117
spec 1705 252 1706
spec 1700 268 1707
+ 282 278
+ 253 1709
+ 299 292
+ 293 1711
= 1712 328
= 1711 1
+ 252 267
+ 254 1715
+ 294 307
+ 255 330
= 1717 1718
+ 1133 8
+ 1133 1
+ 5 1721
= 1720 1722
all 1723
spec 34 254 117
spec 1724 252 1725
spec 1719 267 1726
+ 281 278
+ 254 1728
+ 298 292
+ 294 1730
= 1731 330
= 1730 1
+ 255 265
+ 252 1734
+ 17 1735
+ 285 318
+ 255 1737
+ 82 1738
= 1739 1
+ 17 1734
+ 252 1741
+ 82 1737
+ 255 1743
= 1744 307
+ 82 332
+ 285 379
= 1746 1747
spec 1380 255 1381
spec 1748 265 1749
refl 1742
law 1751
subst 1745 1741 267 1750 1752
+ 82 307
+ 255 379
= 1754 1755
spec 1380 252 1381
spec 1756 1734 1757
subst 1740 1742 1715 1753 1758
+ 280 278
+ 17 1760
+ 297 292
+ 82 1762
= 1763 379
= 1762 1
+ 82 263
+ 255 1766
+ 252 1767
+ 256 1768
+ 98 316
+ 285 1770
+ 255 1771
+ 259 1772
= 1773 1
+ 256 1767
+ 252 1775
+ 259 1771
+ 255 1777
= 1778 307
= 1777 1
+ 256 1766
+ 255 1781
+ 259 1770
+ 285 1783
= 1784 332
+ 259 381
+ 98 443
= 1786 1787
spec 1204 82 1205
spec 1788 263 1789
refl 1782
law 1791
subst 1785 1781 265 1790 1792
+ 259 332
+ 285 443
= 1794 1795
spec 1204 255 1205
spec 1796 1766 1797
subst 1780 1782 1734 1793 1798
refl 1776
law 1800
subst 1779 1775 1734 1799 1801
+ 259 307
+ 255 443
= 1803 1804
spec 1204 252 1205
spec 1805 1767 1806
subst 1774 1776 1735 1802 1807
+ 279 278
+ 256 1809
+ 296 292
+ 259 1811
= 1812 443
= 1811 1
+ 258 260
+ 257 1815
+ 82 1816
+ 255 1817
+ 252 1818
+ 259 1819
+ 287 313
+ 286 1821
+ 98 1822
+ 285 1823
+ 255 1824
+ 295 1825
= 1826 1
+ 259 1818
+ 252 1828
+ 295 1824
+ 255 1830
= 1831 307
= 1830 1
+ 259 1817
+ 255 1834
+ 295 1823
+ 285 1836
= 1837 332
= 1836 1
+ 259 1816
+ 82 1840
+ 295 1822
+ 98 1842
= 1843 381
= 1842 1
+ 259 1815
+ 257 1846
+ 295 1821
+ 286 1848
= 1849 445
+ 295 519
+ 287 587
= 1851 1852
spec 1259 258 1260
spec 1853 260 1854
refl 1847
law 1856
subst 1850 1846 262 1855 1857
+ 295 445
+ 286 587
= 1859 1860
spec 1259 257 1260
spec 1861 1815 1862
subst 1845 1847 263 1858 1863
refl 1841
law 1865
subst 1844 1840 263 1864 1866
+ 295 381
+ 98 587
= 1868 1869
spec 1259 82 1260
spec 1870 1816 1871
subst 1839 1841 1766 1867 1872
refl 1835
law 1874
subst 1838 1834 1766 1873 1875
+ 295 332
+ 285 587
= 1877 1878
spec 1259 255 1260
spec 1879 1817 1880
subst 1833 1835 1767 1876 1881
refl 1829
law 1883
subst 1832 1828 1767 1882 1884
+ 295 307
+ 255 587
= 1886 1887
spec 1259 252 1260
spec 1888 1818 1889
subst 1827 1829 1768 1885 1890
+ 73 278
+ 259 1892
+ 74 292
+ 295 1894
= 1895 587
= 1894 1
+ 73 277
+ 252 1898
+ 74 291
+ 255 1900
= 1901 307
= 1900 1
+ 73 276
+ 255 1904
+ 74 290
+ 285 1906
= 1907 332
= 1906 1
+ 73 275
+ 82 1910
+ 74 289
+ 98 1912
= 1913 381
= 1912 1
+ 73 274
+ 257 1916
+ 74 288
+ 286 1918
= 1919 445
= 1918 1
+ 73 81
+ 258 1922
+ 74 73
+ 287 1924
= 1925 519
spec 1298 81 1299
refl 1923
law 1928
subst 1926 1922 260 1927 1929
+ 74 519
+ 287 593
= 1931 1932
spec 1311 258 1312
spec 1933 81 1934
subst 1921 1923 1815 1930 1935
refl 1917
law 1937
subst 1920 1916 1815 1936 1938
+ 74 445
+ 286 593
= 1940 1941
spec 1311 257 1312
spec 1942 274 1943
subst 1915 1917 1816 1939 1944
refl 1911
law 1946
subst 1914 1910 1816 1945 1947
+ 74 381
+ 98 593
= 1949 1950
spec 1311 82 1312
spec 1951 275 1952
subst 1909 1911 1817 1948 1953
refl 1905
law 1955
subst 1908 1904 1817 1954 1956
+ 74 332
+ 285 593
= 1958 1959
spec 1311 255 1312
spec 1960 276 1961
subst 1903 1905 1818 1957 1962
refl 1899
law 1964
subst 1902 1898 1818 1963 1965
+ 74 307
+ 255 593
= 1967 1968
spec 1311 252 1312
spec 1969 277 1970
subst 1897 1899 1819 1966 1971
refl 1893
law 1973
subst 1896 1892 1819 1972 1974
spec 1330 278 1335
subst 1814 1893 1820 1975 1976
subst 1814 1820 1768 1891 1977
refl 1810
law 1979
subst 1813 1809 1768 1978 1980
spec 1344 278 1349
subst 1765 1810 1769 1981 1982
subst 1765 1769 1735 1808 1983
refl 1761
law 1985
subst 1764 1760 1735 1984 1986
+ 298 1
+ 82 1342
= 1988 1989
+ 163 1
= 1991 1377
all 1992
spec 23 17 117
spec 1993 280 1994
spec 1990 278 1995
subst 1733 1761 1736 1987 1996
subst 1733 1736 1715 1759 1997
refl 1729
law 1999
subst 1732 1728 1715 1998 2000
+ 299 1
+ 294 1988
= 2002 2003
+ 1134 1
= 2005 1720
all 2006
spec 23 254 117
spec 2007 281 2008
spec 2004 278 2009
subst 1714 1729 1716 2001 2010
subst 1714 1716 1696 1727 2011
refl 1710
law 2013
subst 1713 1709 1696 2012 2014
+ 293 2002
= 720 2016
+ 1159 1
= 2018 1701
all 2019
spec 23 253 117
spec 2020 282 2021
spec 2017 278 2022
subst 1695 1710 1697 2015 2023
subst 1695 1697 270 1708 2024
+ 283 183
+ 300 236
= 2027 720
= 236 1
+ 278 0
add0 278
law 2031
+ 278 182
+ 292 235
= 2034 699
= 235 1
* 283 0
mul0 283
law 2038
= 235 726
refl 182
law 2041
subst 2040 102 283 1455 2042
subst 2036 2037 0 2039 2043
refl 2033
law 2045
subst 2035 182 0 2044 2046
+ 1 235
= 236 2048
= 227 1
* 278 45
* 292 45
= 2052 1
* 252 45
* 277 45
+ 2054 2055
* 255 45
* 291 45
+ 2057 2058
= 2059 1
+ 252 2055
+ 255 2058
= 2062 307
= 2058 1
* 276 45
+ 2057 2065
* 285 45
* 290 45
+ 2067 2068
= 2069 1
+ 255 2065
+ 285 2068
= 2072 332
= 2068 1
* 275 45
+ 1019 2075
* 98 45
* 289 45
+ 2077 2078
= 2079 1
+ 82 2075
+ 98 2078
= 2082 381
= 2078 1
* 257 45
* 274 45
+ 2085 2086
* 286 45
* 288 45
+ 2088 2089
= 2090 1
+ 257 2086
+ 286 2089
= 2093 445
= 2089 1
* 258 45
* 81 45
+ 2096 2097
* 287 45
+ 2099 1038
= 2100 1
+ 258 2097
+ 287 1038
= 2103 519
spec 47 81 117
refl 2102
law 2106
subst 2104 2097 81 2105 2107
+ 1 1038
= 2100 2109
spec 47 258 117
refl 2098
law 2112
subst 2110 2096 258 2111 2113
subst 2101 2102 274 2108 2114
* 288 1
* 287 1
* 73 1
+ 2117 2118
= 2116 2119
* 642 1
* 522 1
+ 2122 50
= 2121 2123
all 2124
spec 71 258 117
spec 2125 81 2126
spec 2120 45 2127
subst 2095 2098 274 2115 2128
refl 2092
law 2130
subst 2094 2086 274 2129 2131
+ 1 2089
= 2090 2133
spec 47 257 117
refl 2087
law 2136
subst 2134 2085 257 2135 2137
subst 2091 2092 275 2132 2138
* 289 1
* 286 1
+ 2141 2116
= 2140 2142
* 657 1
* 448 1
+ 2145 50
= 2144 2146
all 2147
spec 71 257 117
spec 2148 274 2149
spec 2143 45 2150
subst 2084 2087 275 2139 2151
refl 2081
law 2153
subst 2083 2075 275 2152 2154
+ 1 2078
= 2079 2156
spec 47 82 117
refl 2076
law 2159
subst 2157 1019 82 2158 2160
subst 2080 2081 276 2155 2161
* 290 1
+ 1111 2140
= 2163 2164
* 672 1
* 96 1
+ 2167 50
= 2166 2168
all 2169
spec 71 82 117
spec 2170 275 2171
spec 2165 45 2172
subst 2074 2076 276 2162 2173
refl 2071
law 2175
subst 2073 2065 276 2174 2176
+ 1 2068
= 2069 2178
spec 47 255 117
refl 2066
law 2181
subst 2179 2057 255 2180 2182
subst 2070 2071 277 2177 2183
* 291 1
* 285 1
+ 2186 2163
= 2185 2187
* 687 1
* 335 1
+ 2190 50
= 2189 2191
all 2192
spec 71 255 117
spec 2193 276 2194
spec 2188 45 2195
subst 2064 2066 277 2184 2196
refl 2061
law 2198
subst 2063 2055 277 2197 2199
+ 1 2058
= 2059 2201
spec 47 252 117
refl 2056
law 2204
subst 2202 2054 252 2203 2205
subst 2060 2061 278 2200 2206
* 292 1
* 255 1
+ 2209 2185
= 2208 2210
* 702 1
+ 2186 50
= 2212 2213
all 2214
spec 71 252 117
spec 2215 277 2216
spec 2211 45 2217
subst 2053 2056 278 2207 2218
= 227 46
refl 181
law 2221
subst 2220 107 278 980 2222
subst 2050 2051 278 2219 2223
refl 183
law 2225
subst 2049 181 278 2224 2226
subst 2029 2033 2030 2047 2227
subst 2029 2030 278 2032 2228
refl 2026
law 2230
subst 2028 183 278 2229 2231
+ 1 236
= 237 2233
= 192 1
+ 17 1417
+ 254 2236
+ 253 2237
+ 73 2238
+ 82 1419
+ 294 2240
+ 293 2241
+ 74 2242
= 2243 1
+ 73 2237
+ 253 2245
+ 74 2241
+ 293 2247
= 2248 328
= 2247 1
+ 73 2236
+ 254 2251
+ 74 2240
+ 294 2253
= 2254 330
= 2253 1
+ 73 1417
+ 17 2257
+ 74 1419
+ 82 2259
= 2260 379
= 2259 1
+ 73 259
+ 256 2263
+ 74 295
+ 259 2265
= 2266 443
spec 1298 259 1299
refl 2264
law 2269
subst 2267 2263 279 2268 2270
+ 74 443
+ 259 593
= 2272 2273
spec 1311 256 1312
spec 2274 259 2275
subst 2262 2264 280 2271 2276
refl 2258
law 2278
subst 2261 2257 280 2277 2279
+ 74 379
+ 82 593
= 2281 2282
spec 1311 17 1312
spec 2283 1417 2284
subst 2256 2258 281 2280 2285
refl 2252
law 2287
subst 2255 2251 281 2286 2288
spec 1306 2236 1313
subst 2250 2252 282 2289 2290
refl 2246
law 2292
subst 2249 2245 282 2291 2293
spec 1321 2237 1322
subst 2244 2246 283 2294 2295
= 192 593
= 191 1
+ 254 1417
+ 253 2299
+ 17 2300
+ 294 1419
+ 293 2302
+ 82 2303
= 2304 1
+ 17 2299
+ 253 2306
+ 82 2302
+ 293 2308
= 2309 328
+ 82 330
+ 294 379
= 2311 2312
spec 1380 254 1381
spec 2313 1417 2314
refl 2307
law 2316
subst 2310 2306 2237 2315 2317
spec 1376 2299 1382
subst 2305 2307 2238 2318 2319
= 191 379
= 190 1
+ 254 256
+ 253 259
+ 2323 2324
+ 294 259
+ 293 295
+ 2326 2327
= 2328 1
+ 253 1417
+ 254 2330
+ 294 328
+ 293 330
= 2332 2333
spec 1724 253 1725
spec 2334 1417 2335
+ 256 2324
+ 254 2337
+ 259 2327
+ 294 2339
= 2340 330
spec 1222 259 1223
refl 2338
law 2343
subst 2341 2337 2330 2342 2344
+ 2326 1
= 2346 1212
spec 2007 256 2008
spec 2347 2324 2348
subst 2329 2338 2331 2345 2349
subst 2329 2331 2300 2336 2350
+ 2323 167
+ 2326 189
= 2353 2346
= 189 1
* 76 1589
* 118 1591
= 2357 1
+ 77 97
+ 123 228
= 2360 1
+ 253 97
+ 293 228
= 2363 328
refl 2362
law 2365
subst 2364 97 259 1441 2366
+ 1 228
= 2360 2368
refl 2359
law 2370
subst 2369 77 253 1395 2371
subst 2361 2362 2324 2367 2372
spec 1661 1 1662
spec 1614 96 2374
subst 2358 2359 2324 2373 2375
= 189 119
refl 167
law 2378
subst 2377 166 1589 1625 2379
subst 2355 2356 2324 2376 2380
refl 2352
law 2382
subst 2354 167 2324 2381 2383
+ 1 189
= 190 2385
= 151 1
* 74 1636
* 76 1638
= 2389 1
+ 75 99
+ 231 97
= 2392 1
+ 254 99
+ 294 97
= 2395 330
refl 2394
law 2397
subst 2396 99 256 1435 2398
= 2392 1439
refl 2391
law 2401
subst 2400 75 254 1401 2402
subst 2393 2394 2323 2399 2403
* 76 25
+ 231 77
= 2405 2406
spec 1615 5 1616
spec 2407 98 2408
subst 2390 2391 2323 2404 2409
= 151 77
refl 165
law 2412
subst 2411 163 1636 1669 2413
subst 2387 2388 2323 2410 2414
refl 168
law 2416
subst 2386 165 2323 2415 2417
subst 2322 2352 2325 2384 2418
subst 2322 2325 2300 2351 2419
refl 169
law 2421
subst 2321 168 2300 2420 2422
subst 2298 2301 2238 2320 2423
refl 170
law 2425
subst 2297 169 2238 2424 2426
subst 2235 2239 283 2296 2427
refl 185
law 2429
subst 2234 170 283 2428 2430
subst 238 2026 1693 2232 2431
subst 238 1693 270 2025 2432
subst 238 270 239 1692 2433
subst 238 239 186 251 2434
mp 187 218 2435
intro 2436
+ 46 243
+ 227 726
= 2438 2439
= 1 234
subst 2441 102 107 117 1452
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
+ 230 121
+ 222 125
= 2466 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
* 134 73
+ 2475 228
+ 2476 76
+ 2477 137
* 118 73
* 134 81
+ 2479 2480
+ 2481 74
+ 2482 141
= 2478 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
+ 81 17
* 76 2491
+ 2492 119
+ 82 2493
+ 230 2494
* 118 2491
+ 2496 77
+ 98 2497
+ 222 2498
= 2495 2499
imp 2500 89
all 2501
imp 2502 89
spec 2488 672 117
* 74 672
* 76 381
+ 2505 2506
+ 17 2507
+ 101 2508
* 76 672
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
* 118 672
+ 2492 2527
+ 82 2528
+ 230 2529
+ 2530 1
+ 2496 2510
+ 98 2532
+ 222 2533
+ 2534 1
= 2531 2535
= 2530 2534
imp 2536 2537
+ 73 82
* 118 2539
* 134 2491
+ 2540 2541
+ 98 2542
+ 2477 2543
+ 2544 1
= 2545 8
= 2544 5
imp 2546 2547
all 2548
spec 40 2509 117
spec 2549 2514 2550
spec 2538 2522 2551
mp 2526 2552 117
intro 2553
+ 73 225
* 2555 45
+ 74 233
* 2557 0
+ 2556 2558
+ 2530 2559
= 2560 1
+ 2514 2519
+ 2534 2559
= 2535 2563
* 2557 45
* 2555 0
+ 2565 2566
= 1 2567
refl 2519
law 2569
subst 2568 2519 2522 117 2570
refl 2525
law 2572
subst 2564 2522 2519 2571 2573
+ 2534 2567
= 1 2575
= 2575 1
+ 259 81
+ 258 2578
+ 257 2579
+ 256 2580
+ 82 2581
+ 255 2582
+ 252 2583
+ 2584 1234
+ 295 73
+ 287 2586
+ 286 2587
+ 259 2588
+ 98 2589
+ 285 2590
+ 255 2591
+ 2592 1238
= 2593 1
+ 2583 1234
+ 252 2595
+ 2591 1238
+ 255 2597
= 2598 307
= 2597 1
+ 2582 1234
+ 255 2601
+ 2590 1238
+ 285 2603
= 2604 332
= 2603 1
+ 2581 1234
+ 82 2607
+ 2589 1238
+ 98 2609
= 2610 381
= 2609 1
+ 17 263
+ 254 2613
+ 253 2614
+ 256 2615
+ 82 316
+ 294 2617
+ 293 2618
+ 259 2619
= 2620 1
+ 256 2614
+ 253 2622
+ 259 2618
+ 293 2624
= 2625 328
= 2624 1
+ 256 2613
+ 254 2628
+ 259 2617
+ 294 2630
= 2631 330
spec 1200 263 1206
refl 2629
law 2634
subst 2632 2628 359 2633 2635
spec 1213 2613 1214
subst 2627 2629 360 2636 2637
refl 2623
law 2639
subst 2626 2622 360 2638 2640
spec 1222 2614 1223
subst 2621 2623 361 2641 2642
+ 2580 1234
+ 256 2644
+ 2588 1238
+ 259 2646
= 2647 443
= 2646 1
+ 17 262
+ 254 2650
+ 253 2651
+ 257 2652
+ 82 315
+ 294 2654
+ 293 2655
+ 286 2656
= 2657 1
+ 257 2651
+ 253 2659
+ 286 2655
+ 293 2661
= 2662 328
= 2661 1
+ 257 2650
+ 254 2665
+ 286 2654
+ 294 2667
= 2668 330
spec 462 262 463
refl 2666
law 2671
subst 2669 2665 2613 2670 2672
spec 471 2650 472
subst 2664 2666 2614 2673 2674
refl 2660
law 2676
subst 2663 2659 2614 2675 2677
spec 480 2651 481
subst 2658 2660 2615 2678 2679
+ 2579 1234
+ 257 2681
+ 2587 1238
+ 286 2683
= 2684 445
= 2683 1
+ 17 261
+ 254 2687
+ 253 2688
+ 258 2689
+ 82 314
+ 294 2691
+ 293 2692
+ 287 2693
= 2694 1
+ 258 2688
+ 253 2696
+ 287 2692
+ 293 2698
= 2699 328
= 2698 1
+ 258 2687
+ 254 2702
+ 287 2691
+ 294 2704
= 2705 330
spec 536 261 537
refl 2703
law 2708
subst 2706 2702 2650 2707 2709
spec 545 2687 546
subst 2701 2703 2651 2710 2711
refl 2697
law 2713
subst 2700 2696 2651 2712 2714
spec 554 2688 555
subst 2695 2697 2652 2715 2716
+ 2578 1234
+ 258 2718
+ 2586 1238
+ 287 2720
= 2721 519
= 2720 1
+ 17 260
+ 254 2724
+ 253 2725
+ 259 2726
+ 82 313
+ 294 2728
+ 293 2729
+ 295 2730
= 2731 1
+ 259 2725
+ 253 2733
+ 295 2729
+ 293 2735
= 2736 328
= 2735 1
+ 259 2724
+ 254 2739
+ 295 2728
+ 294 2741
= 2742 330
spec 1254 260 1261
refl 2740
law 2745
subst 2743 2739 2687 2744 2746
spec 1268 2724 1269
subst 2738 2740 2688 2747 2748
refl 2734
law 2750
subst 2737 2733 2688 2749 2751
spec 1277 2725 1278
subst 2732 2734 2689 2752 2753
+ 81 1234
+ 259 2755
+ 73 1238
+ 295 2757
= 2758 587
= 2757 1
+ 81 1233
+ 253 2761
+ 73 1237
+ 293 2763
= 2764 328
= 2763 1
+ 81 1232
+ 254 2767
+ 73 1236
+ 294 2769
= 2770 330
spec 614 73 615
refl 2768
law 2773
subst 2771 2767 2724 2772 2774
spec 623 1232 624
subst 2766 2768 2725 2775 2776
refl 2762
law 2778
subst 2765 2761 2725 2777 2779
spec 632 1233 633
subst 2760 2762 2726 2780 2781
refl 2756
law 2783
subst 2759 2755 2726 2782 2784
+ 2586 1
= 2786 590
spec 1333 81 1334
spec 2787 1234 2788
subst 2723 2756 2727 2785 2789
subst 2723 2727 2689 2754 2790
refl 2719
law 2792
subst 2722 2718 2689 2791 2793
+ 2587 1
+ 287 2786
= 2795 2796
spec 645 2578 646
spec 2797 1234 2798
subst 2686 2719 2690 2794 2799
subst 2686 2690 2652 2717 2800
refl 2682
law 2802
subst 2685 2681 2652 2801 2803
+ 2588 1
+ 286 2795
= 2805 2806
spec 660 2579 661
spec 2807 1234 2808
subst 2649 2682 2653 2804 2809
subst 2649 2653 2615 2680 2810
refl 2645
law 2812
subst 2648 2644 2615 2811 2813
+ 2589 1
+ 259 2805
= 2815 2816
spec 1347 2580 1348
spec 2817 1234 2818
subst 2612 2645 2616 2814 2819
subst 2612 2616 361 2643 2820
refl 2608
law 2822
subst 2611 2607 361 2821 2823
+ 2590 1
+ 98 2815
= 2825 2826
spec 675 2581 676
spec 2827 1234 2828
subst 2606 2608 362 2824 2829
subst 2606 362 311 408 2830
refl 2602
law 2832
subst 2605 2601 311 2831 2833
+ 2591 1
+ 285 2825
= 2835 2836
spec 690 2582 691
spec 2837 1234 2838
subst 2600 2602 312 2834 2839
subst 2600 312 269 352 2840
refl 2596
law 2842
subst 2599 2595 269 2841 2843
+ 2592 1
+ 255 2835
= 2845 2846
spec 706 2583 707
spec 2847 1234 2848
subst 2594 2596 270 2844 2849
+ 2584 2519
+ 2592 2567
= 2852 2845
= 2567 1
+ 1234 0
add0 1234
law 2856
+ 1234 2518
+ 1238 2566
+ 1238 1
= 2859 2860
= 2566 1
* 787 0
mul0 787
law 2864
= 2566 726
= 2555 1
= 2555 589
refl 87
law 2869
subst 2868 86 730 935 2870
subst 2867 828 787 865 2871
refl 2518
law 2873
subst 2866 87 787 2872 2874
subst 2862 2863 0 2865 2875
refl 2858
law 2877
subst 2861 2518 0 2876 2878
+ 1 2566
= 2567 2880
= 2565 1
* 1234 45
* 1238 45
= 2884 1
* 1233 45
+ 994 2886
* 1237 45
+ 997 2888
= 2889 1
+ 253 2886
+ 293 2888
= 2892 328
= 2888 1
* 1232 45
+ 1005 2895
* 1236 45
+ 1008 2897
= 2898 1
+ 254 2895
+ 294 2897
= 2901 330
= 2897 1
+ 1016 1038
+ 1019 1041
= 2905 1
+ 17 1038
+ 82 1041
= 2908 379
refl 2907
law 2910
subst 2909 1038 73 1047 2911
= 2905 1051
refl 2904
law 2914
subst 2913 1016 17 1101 2915
subst 2906 2907 1232 2912 2916
* 1236 1
+ 1107 84
= 2918 2919
spec 1114 73 1115
spec 2920 45 2921
subst 2903 2904 1232 2917 2922
refl 2900
law 2924
subst 2902 2895 1232 2923 2925
+ 1 2897
= 2898 2927
refl 2896
law 2929
subst 2928 1005 254 1124 2930
subst 2899 2900 1233 2926 2931
* 1237 1
+ 1130 2918
= 2933 2934
spec 1139 1232 1140
spec 2935 45 2936
subst 2894 2896 1233 2932 2937
refl 2891
law 2939
subst 2893 2886 1233 2938 2940
+ 1 2888
= 2889 2942
refl 2887
law 2944
subst 2943 994 253 1149 2945
subst 2890 2891 1234 2941 2946
* 1238 1
+ 1155 2933
= 2948 2949
spec 1164 1233 1165
spec 2950 45 2951
subst 2885 2887 1234 2947 2952
= 2565 46
= 2557 1
= 2557 593
refl 80
law 2957
subst 2956 79 1172 1410 2958
subst 2955 1281 1234 1324 2959
refl 2517
law 2961
subst 2954 80 1234 2960 2962
subst 2882 2883 1234 2953 2963
subst 2881 2517 1234 2964 2570
subst 2854 2858 2855 2879 2965
subst 2854 2855 1234 2857 2966
refl 2851
law 2968
subst 2853 2519 1234 2967 2969
+ 1 2567
= 2575 2971
= 2534 1
+ 82 1417
+ 255 2974
+ 252 2975
+ 275 2976
+ 98 1419
+ 285 2978
+ 255 2979
+ 289 2980
= 2981 1
+ 256 2579
+ 82 2983
+ 255 2984
+ 252 2985
+ 257 2986
+ 259 2587
+ 98 2988
+ 285 2989
+ 255 2990
+ 286 2991
= 2992 1
+ 257 2985
+ 252 2994
+ 286 2990
+ 255 2996
= 2997 307
= 2996 1
+ 257 2984
+ 255 3000
+ 286 2989
+ 285 3002
= 3003 332
= 3002 1
+ 257 2983
+ 82 3006
+ 286 2988
+ 98 3008
= 3009 381
spec 447 2579 455
refl 3007
law 3012
subst 3010 3006 2581 3011 3013
spec 758 2983 759
subst 3005 3007 2582 3014 3015
refl 3001
law 3017
subst 3004 3000 2582 3016 3018
spec 766 2984 767
subst 2999 3001 2583 3019 3020
refl 2995
law 3022
subst 2998 2994 2583 3021 3023
spec 775 2985 776
subst 2993 2995 2584 3024 3025
+ 274 2976
+ 257 3027
+ 288 2980
+ 286 3029
= 3030 445
= 3029 1
+ 256 2578
+ 82 3033
+ 255 3034
+ 252 3035
+ 258 3036
+ 259 2586
+ 98 3038
+ 285 3039
+ 255 3040
+ 287 3041
= 3042 1
+ 258 3035
+ 252 3044
+ 287 3040
+ 255 3046
= 3047 307
= 3046 1
+ 258 3034
+ 255 3050
+ 287 3039
+ 285 3052
= 3053 332
= 3052 1
+ 258 3033
+ 82 3056
+ 287 3038
+ 98 3058
= 3059 381
spec 521 2578 529
refl 3057
law 3062
subst 3060 3056 2983 3061 3063
spec 807 3033 808
subst 3055 3057 2984 3064 3065
refl 3051
law 3067
subst 3054 3050 2984 3066 3068
spec 815 3034 816
subst 3049 3051 2985 3069 3070
refl 3045
law 3072
subst 3048 3044 2985 3071 3073
spec 824 3035 825
subst 3043 3045 2986 3074 3075
+ 81 2976
+ 258 3077
+ 73 2980
+ 287 3079
= 3080 519
= 3079 1
+ 81 2975
+ 252 3083
+ 73 2979
+ 255 3085
= 3086 307
= 3085 1
+ 81 2974
+ 255 3089
+ 73 2978
+ 285 3091
= 3092 332
= 3091 1
+ 81 1417
+ 82 3095
+ 73 1419
+ 98 3097
= 3098 381
= 3097 1
+ 81 259
+ 256 3101
+ 73 295
+ 259 3103
= 3104 443
spec 845 259 846
refl 3102
law 3107
subst 3105 3101 2578 3106 3108
spec 605 259 606
subst 3100 3102 3033 3109 3110
refl 3096
law 3112
subst 3099 3095 3033 3111 3113
spec 1516 1417 1517
subst 3094 3096 3034 3114 3115
refl 3090
law 3117
subst 3093 3089 3034 3116 3118
spec 853 2974 854
subst 3088 3090 3035 3119 3120
refl 3084
law 3122
subst 3087 3083 3035 3121 3123
spec 862 2975 863
subst 3082 3084 3036 3124 3125
refl 3078
law 3127
subst 3081 3077 3036 3126 3128
spec 641 2976 647
subst 3032 3078 3037 3129 3130
subst 3032 3037 2986 3076 3131
refl 3028
law 3133
subst 3031 3027 2986 3132 3134
spec 656 2976 662
subst 2982 3028 2987 3135 3136
subst 2982 2987 2584 3026 3137
+ 275 2513
+ 289 2533
= 3140 654
= 2533 1
+ 255 1417
+ 252 3143
+ 82 3144
+ 285 1419
+ 255 3146
+ 98 3147
= 3148 1
+ 82 3143
+ 252 3150
+ 98 3146
+ 255 3152
= 3153 307
spec 1546 1417 1547
refl 3151
law 3156
subst 3154 3150 2975 3155 3157
spec 901 3143 902
subst 3149 3151 2976 3158 3159
= 2533 381
= 2532 1
+ 255 259
+ 252 256
+ 3163 3164
+ 285 295
+ 3166 3163
= 3167 1
+ 252 1417
+ 255 3169
spec 1567 1417 1568
+ 259 3164
+ 255 3172
+ 295 3163
+ 285 3174
= 3175 332
= 3174 1
+ 252 1427
+ 295 259
+ 255 3179
= 3180 307
refl 3178
law 3182
subst 3181 1427 1417 1431 3183
spec 1888 256 1889
subst 3177 3178 3169 3184 3185
refl 3173
law 3187
subst 3176 3172 3169 3186 3188
+ 3166 1
= 3190 1878
spec 690 259 691
spec 3191 3164 3192
subst 3168 3173 3170 3189 3193
subst 3168 3170 3144 3171 3194
+ 3163 2511
+ 3166 2510
= 3197 3190
= 2510 1
* 74 892
+ 5 96
* 76 3201
= 3202 1
+ 84 99
+ 83 97
= 3205 1
+ 252 99
+ 255 97
= 3208 307
refl 3207
law 3210
subst 3209 99 256 1435 3211
= 3205 1439
refl 3204
law 3214
subst 3213 84 252 917 3215
subst 3206 3207 3164 3212 3216
spec 1611 98 1617
subst 3203 3204 3164 3217 3218
= 2510 77
spec 1667 1 1668
refl 2511
law 3222
subst 3220 381 892 3221 3223
subst 3199 3200 3164 3219 3224
refl 3196
law 3226
subst 3198 2511 3164 3225 3227
+ 1 2510
= 2532 3229
= 2496 1
+ 17 81
* 118 3232
= 3233 1
+ 223 228
= 3235 1
+ 285 228
= 3237 332
refl 3208
law 3239
subst 3238 97 259 1441 3240
= 3235 2368
refl 3205
law 3243
subst 3242 83 255 926 3244
subst 3236 3208 3163 3241 3245
spec 1657 96 1663
subst 3234 3205 3163 3246 3247
= 2496 119
spec 1623 5 1624
refl 2510
law 3251
subst 3249 672 3201 3250 3252
subst 3231 3202 3163 3248 3253
refl 2512
law 3255
subst 3230 2510 3163 3254 3256
subst 3162 3196 3165 3228 3257
subst 3162 3165 3144 3195 3258
refl 2513
law 3260
subst 3161 2512 3144 3259 3261
subst 3142 3145 2976 3160 3262
refl 3139
law 3264
subst 3141 2513 2976 3263 3265
+ 1 2533
= 2534 3267
refl 2514
law 3269
subst 3268 106 275 975 3270
subst 2973 3139 2977 3266 3271
subst 2973 2977 2584 3138 3272
refl 2562
law 3274
subst 2972 2514 2584 3273 3275
subst 2577 2851 2585 2970 3276
subst 2577 2585 270 2850 3277
subst 2576 2562 270 3278 3275
+ 258 279
+ 257 3280
+ 256 3281
+ 17 3282
+ 254 3283
+ 253 3284
+ 3285 787
+ 287 296
+ 286 3287
+ 259 3288
+ 82 3289
+ 294 3290
+ 293 3291
+ 3292 791
= 3293 1
+ 3284 787
+ 253 3295
+ 3291 791
+ 293 3297
= 3298 328
= 3297 1
+ 3283 787
+ 254 3301
+ 3290 791
+ 294 3303
= 3304 330
= 3303 1
+ 3282 787
+ 17 3307
+ 3289 791
+ 82 3309
= 3310 379
= 3309 1
+ 3281 787
+ 256 3313
+ 3288 791
+ 259 3315
= 3316 443
= 3315 1
+ 82 262
+ 255 3319
+ 252 3320
+ 257 3321
+ 98 315
+ 285 3323
+ 255 3324
+ 286 3325
= 3326 1
+ 257 3320
+ 252 3328
+ 286 3324
+ 255 3330
= 3331 307
= 3330 1
+ 257 3319
+ 255 3334
+ 286 3323
+ 285 3336
= 3337 332
spec 758 262 759
refl 3335
law 3340
subst 3338 3334 1766 3339 3341
spec 766 3319 767
subst 3333 3335 1767 3342 3343
refl 3329
law 3345
subst 3332 3328 1767 3344 3346
spec 775 3320 776
subst 3327 3329 1768 3347 3348
+ 3280 787
+ 257 3350
+ 3287 791
+ 286 3352
= 3353 445
= 3352 1
+ 82 261
+ 255 3356
+ 252 3357
+ 258 3358
+ 98 314
+ 285 3360
+ 255 3361
+ 287 3362
= 3363 1
+ 258 3357
+ 252 3365
+ 287 3361
+ 255 3367
= 3368 307
= 3367 1
+ 258 3356
+ 255 3371
+ 287 3360
+ 285 3373
= 3374 332
spec 807 261 808
refl 3372
law 3377
subst 3375 3371 3319 3376 3378
spec 815 3356 816
subst 3370 3372 3320 3379 3380
refl 3366
law 3382
subst 3369 3365 3320 3381 3383
spec 824 3357 825
subst 3364 3366 3321 3384 3385
+ 279 787
+ 258 3387
+ 296 791
+ 287 3389
= 3390 519
= 3389 1
+ 82 260
+ 255 3393
+ 252 3394
+ 259 3395
+ 98 313
+ 285 3397
+ 255 3398
+ 295 3399
= 3400 1
+ 259 3394
+ 252 3402
+ 295 3398
+ 255 3404
= 3405 307
= 3404 1
+ 259 3393
+ 255 3408
+ 295 3397
+ 285 3410
= 3411 332
spec 1870 260 1871
refl 3409
law 3414
subst 3412 3408 3356 3413 3415
spec 1879 3393 1880
subst 3407 3409 3357 3416 3417
refl 3403
law 3419
subst 3406 3402 3357 3418 3420
spec 1888 3394 1889
subst 3401 3403 3358 3421 3422
+ 73 787
+ 259 3424
+ 74 791
+ 295 3426
= 3427 587
= 3426 1
+ 73 786
+ 252 3430
+ 74 790
+ 255 3432
= 3433 307
= 3432 1
+ 73 785
+ 255 3436
+ 74 789
+ 285 3438
= 3439 332
= 3438 1
+ 82 1922
+ 98 1924
= 3443 381
refl 3442
law 3445
subst 3444 1922 260 1927 3446
spec 1951 81 1952
subst 3441 3442 3393 3447 3448
refl 3437
law 3450
subst 3440 3436 3393 3449 3451
spec 1960 785 1961
subst 3435 3437 3394 3452 3453
refl 3431
law 3455
subst 3434 3430 3394 3454 3456
spec 1969 786 1970
subst 3429 3431 3395 3457 3458
refl 3425
law 3460
subst 3428 3424 3395 3459 3461
spec 1330 787 1335
subst 3392 3425 3396 3462 3463
subst 3392 3396 3358 3423 3464
refl 3388
law 3466
subst 3391 3387 3358 3465 3467
+ 3287 1
+ 287 1328
= 3469 3470
spec 645 279 646
spec 3471 787 3472
subst 3355 3388 3359 3468 3473
subst 3355 3359 3321 3386 3474
refl 3351
law 3476
subst 3354 3350 3321 3475 3477
+ 3288 1
+ 286 3469
= 3479 3480
spec 660 3280 661
spec 3481 787 3482
subst 3318 3351 3322 3478 3483
subst 3318 3322 1768 3349 3484
refl 3314
law 3486
subst 3317 3313 1768 3485 3487
+ 3289 1
+ 259 3479
= 3489 3490
spec 1347 3281 1348
spec 3491 787 3492
subst 3312 3314 1769 3488 3493
subst 3312 1769 1735 1808 3494
refl 3308
law 3496
subst 3311 3307 1735 3495 3497
+ 3290 1
+ 82 3489
= 3499 3500
spec 1993 3282 1994
spec 3501 787 3502
subst 3306 3308 1736 3498 3503
subst 3306 1736 1715 1759 3504
refl 3302
law 3506
subst 3305 3301 1715 3505 3507
+ 3291 1
+ 294 3499
= 3509 3510
spec 2007 3283 2008
spec 3511 787 3512
subst 3300 3302 1716 3508 3513
subst 3300 1716 1696 1727 3514
refl 3296
law 3516
subst 3299 3295 1696 3515 3517
+ 3292 1
+ 293 3509
= 3519 3520
spec 2020 3284 2021
spec 3521 787 3522
subst 3294 3296 1697 3518 3523
subst 3294 1697 270 1708 3524
+ 3285 2522
+ 3292 2559
= 3527 3519
= 2559 1
+ 787 0
add0 787
law 3531
+ 787 2521
+ 791 2558
+ 791 1
= 3534 3535
= 2558 1
* 1234 0
mul0 1234
law 3539
= 2558 726
refl 2521
law 3542
subst 3541 80 1234 2960 3543
subst 3537 3538 0 3540 3544
refl 3533
law 3546
subst 3536 2521 0 3545 3547
+ 1 2558
= 2559 3549
= 2556 1
* 787 45
* 791 45
= 3553 1
* 786 45
+ 2054 3555
* 790 45
+ 2057 3557
= 3558 1
+ 252 3555
+ 255 3557
= 3561 307
= 3557 1
* 785 45
+ 2057 3564
* 789 45
+ 2067 3566
= 3567 1
+ 255 3564
+ 285 3566
= 3570 332
= 3566 1
+ 1019 2097
+ 2077 1038
= 3574 1
+ 82 2097
+ 98 1038
= 3577 381
refl 3576
law 3579
subst 3578 2097 81 2105 3580
= 3574 2109
refl 3573
law 3583
subst 3582 1019 82 2158 3584
subst 3575 3576 785 3581 3585
* 789 1
+ 1111 2118
= 3587 3588
spec 2170 81 2171
spec 3589 45 3590
subst 3572 3573 785 3586 3591
refl 3569
law 3593
subst 3571 3564 785 3592 3594
+ 1 3566
= 3567 3596
refl 3565
law 3598
subst 3597 2057 255 2180 3599
subst 3568 3569 786 3595 3600
* 790 1
+ 2186 3587
= 3602 3603
spec 2193 785 2194
spec 3604 45 3605
subst 3563 3565 786 3601 3606
refl 3560
law 3608
subst 3562 3555 786 3607 3609
+ 1 3557
= 3558 3611
refl 3556
law 3613
subst 3612 2054 252 2203 3614
subst 3559 3560 787 3610 3615
* 791 1
+ 2209 3602
= 3617 3618
spec 2215 786 2216
spec 3619 45 3620
subst 3554 3556 787 3616 3621
= 2556 46
refl 2520
law 3624
subst 3623 87 787 2872 3625
subst 3551 3552 787 3622 3626
refl 2522
law 3628
subst 3550 2520 787 3627 3629
subst 3529 3533 3530 3548 3630
subst 3529 3530 787 3532 3631
refl 3526
law 3633
subst 3528 2522 787 3632 3634
+ 1 2559
= 2560 3636
= 2530 1
+ 17 942
+ 254 3639
+ 253 3640
+ 280 3641
+ 82 944
+ 294 3643
+ 293 3644
+ 297 3645
= 3646 1
+ 17 3281
+ 254 3648
+ 253 3649
+ 256 3650
+ 82 3288
+ 294 3652
+ 293 3653
+ 259 3654
= 3655 1
+ 256 3649
+ 253 3657
+ 259 3653
+ 293 3659
= 3660 328
= 3659 1
+ 256 3648
+ 254 3663
+ 259 3652
+ 294 3665
= 3666 330
spec 1200 3281 1206
refl 3664
law 3669
subst 3667 3663 3283 3668 3670
spec 1213 3648 1214
subst 3662 3664 3284 3671 3672
refl 3658
law 3674
subst 3661 3657 3284 3673 3675
spec 1222 3649 1223
subst 3656 3658 3285 3676 3677
+ 279 3641
+ 256 3679
+ 296 3645
+ 259 3681
= 3682 443
= 3681 1
+ 258 73
+ 257 3685
+ 17 3686
+ 254 3687
+ 253 3688
+ 259 3689
+ 287 74
+ 286 3691
+ 82 3692
+ 294 3693
+ 293 3694
+ 295 3695
= 3696 1
+ 259 3688
+ 253 3698
+ 295 3694
+ 293 3700
= 3701 328
= 3700 1
+ 259 3687
+ 254 3704
+ 295 3693
+ 294 3706
= 3707 330
= 3706 1
+ 259 3686
+ 17 3710
+ 295 3692
+ 82 3712
= 3713 379
= 3712 1
+ 259 3685
+ 257 3716
+ 295 3691
+ 286 3718
= 3719 445
spec 1853 73 1854
refl 3717
law 3722
subst 3720 3716 3280 3721 3723
spec 1861 3685 1862
subst 3715 3717 3281 3724 3725
refl 3711
law 3727
subst 3714 3710 3281 3726 3728
spec 1254 3686 1261
subst 3709 3711 3648 3729 3730
refl 3705
law 3732
subst 3708 3704 3648 3731 3733
spec 1268 3687 1269
subst 3703 3705 3649 3734 3735
refl 3699
law 3737
subst 3702 3698 3649 3736 3738
spec 1277 3688 1278
subst 3697 3699 3650 3739 3740
+ 73 3641
+ 259 3742
+ 74 3645
+ 295 3744
= 3745 587
= 3744 1
+ 73 3640
+ 253 3748
+ 74 3644
+ 293 3750
= 3751 328
= 3750 1
+ 73 3639
+ 254 3754
+ 74 3643
+ 294 3756
= 3757 330
= 3756 1
+ 73 942
+ 17 3760
+ 74 944
+ 82 3762
= 3763 379
= 3762 1
+ 73 258
+ 257 3766
+ 74 287
+ 286 3768
= 3769 445
spec 1298 258 1299
refl 3767
law 3772
subst 3770 3766 3685 3771 3773
spec 1942 258 1943
subst 3765 3767 3686 3774 3775
refl 3761
law 3777
subst 3764 3760 3686 3776 3778
spec 2283 942 2284
subst 3759 3761 3687 3779 3780
refl 3755
law 3782
subst 3758 3754 3687 3781 3783
spec 1306 3639 1313
subst 3753 3755 3688 3784 3785
refl 3749
law 3787
subst 3752 3748 3688 3786 3788
spec 1321 3640 1322
subst 3747 3749 3689 3789 3790
refl 3743
law 3792
subst 3746 3742 3689 3791 3793
spec 1330 3641 1335
subst 3684 3743 3690 3794 3795
subst 3684 3690 3650 3741 3796
refl 3680
law 3798
subst 3683 3679 3650 3797 3799
spec 1344 3641 1349
subst 3647 3680 3651 3800 3801
subst 3647 3651 3285 3678 3802
+ 280 2508
+ 297 2529
= 3805 1342
= 2529 1
+ 254 942
+ 253 3808
+ 17 3809
+ 294 944
+ 293 3811
+ 82 3812
= 3813 1
+ 17 3808
+ 253 3815
+ 82 3811
+ 293 3817
= 3818 328
spec 2313 942 2314
refl 3816
law 3821
subst 3819 3815 3640 3820 3822
spec 1376 3808 1382
subst 3814 3816 3641 3823 3824
= 2529 379
= 2528 1
+ 254 258
+ 253 257
+ 3828 3829
+ 294 287
+ 293 286
+ 3831 3832
= 3833 1
+ 253 942
+ 254 3835
spec 2334 942 2335
+ 258 3829
+ 254 3838
+ 287 3832
+ 294 3840
= 3841 330
= 3840 1
+ 253 952
+ 287 286
+ 293 3845
= 3846 328
refl 3844
law 3848
subst 3847 952 942 956 3849
spec 554 257 555
subst 3843 3844 3835 3850 3851
refl 3839
law 3853
subst 3842 3838 3835 3852 3854
+ 3831 1
= 3856 544
spec 2007 258 2008
spec 3857 3829 3858
subst 3834 3839 3836 3855 3859
subst 3834 3836 3809 3837 3860
+ 3828 2506
+ 3831 2527
= 3863 3856
= 2527 1
* 76 892
* 118 3201
= 3867 1
+ 77 104
+ 123 220
= 3870 1
+ 253 104
+ 293 220
= 3873 328
refl 3872
law 3875
subst 3874 104 257 960 3876
= 3870 964
refl 3869
law 3879
subst 3878 77 253 1395 3880
subst 3871 3872 3829 3877 3881
spec 1614 98 2374
subst 3868 3869 3829 3882 3883
= 2527 119
refl 2506
law 3886
subst 3885 381 892 3221 3887
subst 3865 3866 3829 3884 3888
refl 3862
law 3890
subst 3864 2506 3829 3889 3891
+ 1 2527
= 2528 3893
= 2492 1
* 74 3201
* 76 3232
= 3897 1
+ 75 103
+ 231 219
= 3900 1
+ 254 103
+ 294 219
= 3903 330
refl 3902
law 3905
subst 3904 103 258 966 3906
= 3900 1603
refl 3899
law 3909
subst 3908 75 254 1401 3910
subst 3901 3902 3828 3907 3911
spec 2407 96 2408
subst 3898 3899 3828 3912 3913
= 2492 77
refl 2505
law 3916
subst 3915 672 3201 3250 3917
subst 3895 3896 3828 3914 3918
refl 2507
law 3920
subst 3894 2505 3828 3919 3921
subst 3827 3862 3830 3892 3922
subst 3827 3830 3809 3861 3923
refl 2508
law 3925
subst 3826 2507 3809 3924 3926
subst 3807 3810 3641 3825 3927
refl 3804
law 3929
subst 3806 2508 3641 3928 3930
+ 1 2529
= 2530 3932
refl 2509
law 3934
subst 3933 101 280 1450 3935
subst 3638 3804 3642 3931 3936
subst 3638 3642 3285 3803 3937
refl 2524
law 3939
subst 3637 2509 3285 3938 3940
subst 2561 3526 3286 3635 3941
subst 2561 3286 270 3525 3942
subst 2561 270 2562 3279 3943
subst 2561 2562 2525 2574 3944
mp 2526 2554 3945
intro 3946
+ 46 2566
+ 2556 726
= 3948 3949
= 1 2557
subst 3951 80 87 117 2958
+ 2520 2518
refl 3953
law 3954
subst 3950 87 80 3952 3955
mp 2523 3947 3956
mp 2515 2516 3957
intro 3958
mp 2503 2504 3959
intro 3960
mp 2490 117 3961
intro 3962
gen 3963
mp 91 117 3964
intro 3965
dne 3966
mp 2474 117 3967
intro 3968
gen 3969
mp 94 117 3970
intro 3971
dne 3972
intro 3973
mp 115 2465 3974
intro 3975
gen 3976
gen 3977
gen 3978
gen 3979
gen 3980
gen 3981
gen 3982
gen 3983
intro 3984
+ 82 17
* 3986 5
= 3987 1
* 1 18
* 5 3986
= 3990 1
* 1 17
+ 3992 55
* 5 82
* 5 17
+ 3994 3995
= 3996 1
+ 61 55
* 82 5
+ 3999 3995
+ 3999 1
= 4000 4001
spec 57 1 117
spec 56 5 4003
refl 3998
law 4005
subst 4002 55 50 4004 4006
+ 1 3995
= 3996 4008
spec 56 17 4003
refl 3993
law 4011
subst 4009 3992 61 4010 4012
subst 3997 3998 68 4007 4013
* 5 379
+ 3994 50
= 4015 4016
spec 65 1 117
spec 64 17 4018
spec 4017 5 4019
subst 3991 3993 68 4014 4020
* 3986 1
* 1 3986
= 4022 4023
spec 57 18 117
spec 4024 1 4025
subst 3988 3989 68 4021 4026
gen 4027
gen 4028
gen 4029
mp 72 3985 4030
intro 4031
s 1
+ 5 4033
* 17 4034
* 17 4033
+ 60 4036
= 4035 4037
imp 63 4038
all 4039
+ 1 0
* 5 4041
* 5 0
+ 50 4043
= 4042 4044
ind 63
+ 5 0
* 17 4047
= 4048 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 4052 4053
* 17 0
= 1 4055
mul0 5
law 4057
refl 4043
law 4059
subst 4056 4043 0 4058 4060
refl 4051
law 4062
subst 4054 0 4043 4061 4063
= 1 4052
add0 50
law 4066
subst 4065 4051 50 4067 4063
subst 4050 4051 4044 4064 4068
= 4048 61
add0 1
law 4071
refl 4042
law 4073
subst 4070 4041 1 4072 4074
subst 4049 50 4044 4069 4075
mp 4045 4046 4076
+ 17 6
* 82 4078
= 4079 1
* 17 9
s 18
* 82 4082
= 4083 1
+ 59 17
* 82 18
+ 4086 82
= 4087 1
+ 62 17
* 82 17
+ 4090 3999
+ 4091 82
= 4092 1
+ 61 17
+ 60 4094
+ 3999 82
+ 4090 4096
+ 4090 1
= 4097 4098
* 82 6
= 1 4100
mulS 17 1
law 4102
refl 4036
law 4104
subst 4101 4036 4094 4103 4105
refl 4095
law 4107
subst 4099 4094 4036 4106 4108
+ 4091 1
+ 4090 4001
= 4110 4111
* 98 82
+ 4113 5
+ 4114 1
+ 4113 8
= 4115 4116
all 4117
spec 23 60 117
spec 4118 61 4119
spec 4112 17 4120
subst 4093 4095 4037 4109 4121
= 4087 1367
refl 4085
law 4124
subst 4123 59 62 117 4125
subst 4088 4089 4037 4122 4126
mulS 17 8
law 4128
subst 4084 4085 4037 4127 4129
= 4079 1107
addS 5 1
law 4132
refl 4035
law 4134
subst 4131 4034 9 4133 4135
subst 4080 4081 4037 4130 4136
intro 4137
gen 4138
mp 4040 4077 4139
gen 4140
gen 4141
mp 66 4032 4142
intro 4143
* 5 4033
* 4033 5
= 4145 4146
imp 56 4147
all 4148
= 726 42
ind 56
= 4043 1
* 0 5
= 1 4153
spec 43 1 117
refl 42
law 4156
subst 4154 42 0 4155 4157
mul0 1
law 4159
subst 4152 0 42 4158 4160
mp 4150 4151 4161
* 17 6
= 4163 1
+ 50 5
+ 60 17
= 4166 1
+ 55 5
* 6 17
= 1 4169
spec 53 1 117
spec 52 5 4171
refl 4146
law 4173
subst 4170 4146 4168 4172 4174
+ 1 17
= 4166 4176
refl 4165
law 4178
subst 4177 50 55 117 4179
subst 4167 4168 4146 4175 4180
mulS 5 1
law 4182
subst 4164 4165 4146 4181 4183
intro 4184
gen 4185
mp 4149 4162 4186
gen 4187
mp 58 4144 4188
intro 4189
* 6 4033
+ 4145 4033
= 4191 4192
imp 52 4193
all 4194
* 4033 0
+ 726 0
= 4196 4197
ind 52
* 6 0
= 4200 1
= 0 1
+ 4043 0
= 1 4203
add0 726
law 4205
refl 4197
law 4207
subst 4204 4197 726 4206 4208
= 1 4043
refl 726
law 4211
subst 4210 726 0 4160 4212
subst 4202 726 4197 4209 4213
mul0 4033
law 4215
subst 4201 0 4197 4214 4216
mp 4198 4199 4217
s 17
* 4219 6
= 4220 1
+ 49 6
* 4219 5
+ 4223 4219
= 4224 1
+ 51 6
+ 60 5
+ 4227 4219
= 4228 1
+ 51 5
s 4230
+ 4227 17
s 4232
= 4233 1
+ 4165 1
s 4235
+ 4166 5
s 4237
= 4238 1
+ 4165 4033
+ 4166 6
+ 1 6
= 4241 4242
= 1 4163
refl 4145
law 4245
subst 4244 4145 4165 4183 4246
refl 4240
law 4248
subst 4243 4165 4145 4247 4249
= 1 4241
addS 4165 1
law 4252
subst 4251 4240 4236 4253 4249
subst 4239 4240 4192 4250 4254
= 4233 4033
+ 4227 1
+ 4053 5
= 4257 4258
+ 4090 5
+ 4260 1
+ 4098 5
= 4261 4262
all 4263
spec 29 50 117
spec 4264 1 4265
spec 4259 5 4266
refl 4231
law 4268
subst 4256 4230 4235 4267 4269
subst 4234 4236 4192 4255 4270
addS 51 5
law 4272
subst 4229 4231 4192 4271 4273
+ 1 4219
= 4224 4275
refl 4222
law 4277
subst 4276 49 51 117 4278
subst 4225 4226 4192 4274 4279
mulS 6 1
law 4281
subst 4221 4222 4192 4280 4282
intro 4283
gen 4284
mp 4195 4218 4285
gen 4286
mp 54 4190 4287
intro 4288
* 5 45
= 4290 1
+ 726 1
+ 4043 5
= 4293 1
spec 3 1 117
= 4293 13
refl 4292
law 4297
subst 4296 726 0 4160 4298
subst 4294 2 1 4295 4299
mulS 1 0
law 4301
subst 4291 4292 1 4300 4302
gen 4303
mp 48 4289 4304
intro 4305
* 0 4033
= 4307 0
imp 43 4308
all 4309
* 0 0
= 4311 0
ind 43
mul0 0
law 4314
mp 4312 4313 4315
* 0 6
= 4317 1
+ 42 0
+ 4153 0
= 4320 1
add0 42
law 4322
subst 4321 42 0 117 4323
mulS 0 1
law 4325
subst 4318 4319 0 4324 4326
intro 4327
gen 4328
mp 4310 4316 4329
mp 44 4306 4330
intro 4331
+ 17 4033
= 4333 4034
imp 4334 37
imp 38 4335
all 4336
= 4047 4041
= 5 1
imp 4338 4339
ind 38
= 17 1
+ 17 0
= 4343 1
subst 4344 4041 1 4072 117
= 1 4343
add0 5
law 4347
refl 4047
law 4349
subst 4346 4047 5 4348 4350
subst 4342 4047 1 4345 4351
intro 4352
mp 4340 4341 4353
s 25
= 4355 9
inj 25 8
law 4357
+ 82 5
s 4359
= 4360 1
+ 82 6
= 4362 1
subst 4363 4034 9 4133 117
= 1 4362
addS 17 1
law 4366
refl 4333
law 4368
subst 4365 4333 4355 4367 4369
subst 4361 4333 9 4364 4370
mp 4356 4358 4371
mp 36 117 4372
intro 4373
intro 4374
gen 4375
mp 4337 4354 4376
gen 4377
gen 4378
mp 41 4332 4379
intro 4380
+ 82 18
= 4382 1
+ 3986 5
= 4384 1
+ 5 17
+ 4386 1
+ 17 82
+ 4388 1
+ 17 379
= 4389 4390
+ 4359 1
+ 82 8
= 4392 4393
all 4394
spec 23 5 117
spec 4395 17 4396
spec 4391 1 4397
= 4384 13
spec 1368 5 1369
refl 19
law 4401
subst 4399 18 4386 4400 4402
subst 4385 4387 31 4398 4403
= 1 4384
+ 3986 1
+ 82 25
= 4406 4407
spec 1993 5 1994
spec 4408 1 4409
subst 4405 19 20 4410 4402
subst 4383 19 31 4404 4411
gen 4412
gen 4413
gen 4414
mp 35 4381 4415
intro 4416
+ 17 13
+ 4359 17
= 1 4419
spec 1993 1 1994
spec 4394 5 4421
refl 26
law 4423
subst 4420 26 4418 4422 4424
= 4382 379
= 25 4176
spec 15 5 117
spec 4427 1 4428
refl 20
law 4430
subst 4426 8 13 4429 4431
subst 4383 4418 26 4425 4432
subst 4385 20 26 4433 4410
gen 4434
gen 4435
gen 4436
mp 30 4417 4437
intro 4438
+ 18 4033
+ 17 4034
= 4440 4441
imp 21 4442
all 4443
+ 8 0
+ 5 4041
= 4445 4446
ind 21
+ 18 0
= 4449 1
= 18 25
= 1 4047
refl 4041
law 4453
subst 4452 4041 1 4072 4454
refl 8
law 4456
subst 4451 1 4041 4455 4457
add0 8
law 4459
subst 4450 8 4446 4458 4460
mp 4447 4448 4461
+ 3986 6
= 4463 1
s 19
s 4384
= 4466 1
s 20
s 4382
= 4469 1
+ 17 9
+ 82 4082
= 4472 379
= 1 4078
refl 4034
law 4475
subst 4474 4034 9 4133 4476
refl 4471
law 4478
subst 4473 9 4034 4477 4479
= 1 4472
addS 17 8
law 4482
subst 4481 4471 4468 4483 4479
subst 4470 4471 4441 4480 4484
= 4466 4033
refl 4465
law 4487
subst 4486 19 20 117 4488
subst 4467 4468 4441 4485 4489
addS 18 1
law 4491
subst 4464 4465 4441 4490 4492
intro 4493
gen 4494
mp 4444 4462 4495
gen 4496
gen 4497
mp 24 4439 4498
intro 4499
+ 4033 5
= 4034 4501
imp 14 4502
all 4503
= 4041 2
ind 14
= 4047 1
+ 0 5
= 1 4508
refl 2
law 4510
subst 4509 2 1 4295 4511
subst 4507 1 2 4512 4072
mp 4505 4506 4513
= 4078 1
= 4082 1
s 13
+ 6 17
= 1 4518
spec 11 1 117
spec 10 5 4520
refl 4501
law 4522
subst 4519 4501 4517 4521 4523
= 4082 4033
refl 9
law 4526
subst 4525 8 13 117 4527
subst 4516 4517 4501 4524 4528
subst 4515 9 4501 4529 4133
intro 4530
gen 4531
mp 4504 4514 4532
gen 4533
mp 16 4500 4534
intro 4535
+ 6 4033
s 4034
= 4537 4538
imp 10 4539
all 4540
+ 4033 0
s 4041
= 4542 4543
ind 10
+ 6 0
= 4546 1
= 6 4033
refl 4033
law 4549
subst 4548 1 4041 4455 4550
add0 4033
law 4552
subst 4547 4033 4543 4551 4553
mp 4544 4545 4554
+ 4219 6
= 4556 1
s 7
+ 4219 5
s 4559
= 4560 1
s 9
s 4082
= 4563 4033
refl 4562
law 4565
subst 4564 9 4034 4477 4566
= 4560 4033
refl 4558
law 4569
subst 4568 7 9 117 4570
subst 4561 4562 4538 4567 4571
addS 6 1
law 4573
subst 4557 4558 4538 4572 4574
intro 4575
gen 4576
mp 4541 4555 4577
gen 4578
mp 12 4536 4579
intro 4580
+ 0 4033
= 4582 4033
imp 3 4583
all 4584
+ 0 0
= 4586 0
ind 3
add0 0
law 4589
mp 4587 4588 4590
+ 0 6
= 4592 1
s 2
s 4508
= 4595 4033
refl 4594
law 4597
subst 4596 2 1 117 4598
addS 0 1
law 4600
subst 4593 4594 4033 4599 4601
intro 4602
gen 4603
mp 4585 4591 4604
mp 4 4581 4605"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, ((((((n0 * n4) + (n1 * n5)) + n2) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((((n1 * n4) + (n0 * n5)) + n3) + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((((n0 * n4) + (n1 * n5)) + n2) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((((n1 * n4) + (n0 * n5)) + n3) + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (∃ n9 : Nat, (((((n0 * n4) + (n1 * n5)) + n2) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((((n1 * n4) + (n0 * n5)) + n3) + (n6 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (((((n0 * n4) + (n1 * n5)) + n2) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((((n1 * n4) + (n0 * n5)) + n3) + (n6 + ((n0 * n8) + (n1 * n9))))))))))))))))) :=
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
