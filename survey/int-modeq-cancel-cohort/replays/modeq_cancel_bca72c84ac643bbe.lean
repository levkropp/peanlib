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



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end Peanis.ReplayBlock


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
z
+ 0 1
v n0
+ 3 1
= 2 4
bot
imp 5 6
v n7
v n3
* 8 9
v n6
v n2
* 11 12
+ 10 13
v n4
* 15 9
v n5
* 17 12
+ 16 18
v n8
* 20 9
v n9
* 22 12
+ 21 23
* 24 0
* 22 9
* 20 12
+ 26 27
* 28 3
+ 25 29
+ 19 30
+ 14 31
* 11 9
* 8 12
+ 33 34
* 17 9
* 15 12
+ 36 37
* 28 0
* 24 3
+ 39 40
+ 38 41
+ 35 42
= 32 43
imp 44 6
all 45
imp 46 6
imp 47 6
all 48
imp 49 6
* 20 0
* 22 3
+ 51 52
+ 15 53
+ 8 54
* 22 0
* 20 3
+ 56 57
+ 17 58
+ 11 59
= 55 60
imp 61 6
all 62
imp 63 6
imp 64 6
all 65
imp 66 6
imp 50 67
imp 7 68
all 69
all 70
all 71
all 72
all 73
all 74
all 75
all 76"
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
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 2 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 25 5
imp 91 86
all 92
imp 93 86
s 17
+ 95 1
= 96 6
imp 97 86
all 98
imp 99 86
imp 94 100
all 101
all 102
= 1 0
imp 104 86
s 1
= 5 106
imp 107 86
all 108
imp 109 86
imp 105 110
all 111
imp 94 86
= 8 17
imp 114 86
all 115
imp 116 86
imp 113 117
all 118
all 119
= 8 0
imp 121 104
all 122
all 123
v n3
+ 125 1
= 126 17
imp 127 86
all 128
imp 129 86
* 17 106
* 5 106
= 131 132
imp 133 37
imp 130 134
all 135
all 136
all 137
all 134
all 139
all 140
= 125 17
imp 142 86
* 5 125
* 1 17
+ 144 145
* 1 125
* 5 17
+ 147 148
= 146 149
= 5 1
imp 150 151
imp 143 152
all 153
all 154
all 155
all 156
v n7
* 158 125
v n6
* 160 17
+ 159 161
v n4
* 163 125
v n5
* 165 17
+ 164 166
v n8
* 168 125
v n9
* 170 17
+ 169 171
* 172 5
* 170 125
* 168 17
+ 174 175
* 176 1
+ 173 177
+ 167 178
+ 162 179
* 160 125
* 158 17
+ 181 182
* 165 125
* 163 17
+ 184 185
* 176 5
* 172 1
+ 187 188
+ 186 189
+ 183 190
= 180 191
imp 192 86
all 193
imp 194 86
imp 195 86
all 196
hyp
* 170 5
v n10
* 200 1
+ 199 201
+ 165 202
+ 168 203
* 200 5
* 170 1
+ 205 206
+ 160 207
+ 158 208
= 204 209
imp 210 86
all 211
imp 212 86
imp 213 86
all 214
imp 215 86
v n11
* 217 1
+ 205 218
+ 160 219
+ 170 220
* 217 5
+ 222 201
+ 158 223
+ 168 224
= 221 225
imp 226 86
all 227
imp 228 86
imp 229 86
all 230
imp 231 86
+ 171 201
+ 165 233
+ 168 234
* 200 17
+ 236 206
+ 160 237
+ 158 238
= 235 239
imp 240 86
all 241
imp 242 86
spec 230 5 198
* 168 5
+ 245 206
+ 163 246
+ 158 247
* 168 1
+ 199 249
+ 165 250
+ 160 251
= 248 252
spec 241 1 198
+ 125 0
* 248 255
+ 17 0
* 252 257
+ 256 258
* 252 255
* 248 257
+ 260 261
= 259 262
= 255 257
imp 264 86
+ 163 0
= 266 255
imp 267 86
+ 171 205
+ 165 269
+ 168 270
* 271 266
* 1 255
+ 272 273
* 1 266
* 271 255
+ 275 276
= 274 277
= 271 1
imp 278 279
imp 268 280
+ 165 0
= 282 266
imp 283 86
* 5 282
+ 285 275
* 1 282
* 5 266
+ 287 288
= 286 289
imp 290 151
imp 284 291
all 292
+ 160 0
= 294 17
imp 295 86
* 5 294
+ 297 145
* 1 294
+ 299 148
= 298 300
imp 301 151
imp 296 302
all 303
all 304
spec 156 255 198
spec 305 257 306
spec 293 248 307
spec 281 252 308
mp 265 309 198
* 180 51
* 191 0
+ 311 312
* 191 51
* 180 0
+ 314 315
= 313 316
+ 259 316
+ 262 316
= 318 319
+ 236 199
+ 160 321
+ 158 322
* 323 255
+ 272 324
+ 325 1
* 323 266
+ 327 276
+ 328 1
= 326 329
= 325 328
imp 330 331
* 200 125
* 217 17
+ 333 334
+ 160 335
+ 170 336
* 337 282
* 217 125
+ 339 236
+ 158 340
+ 168 341
* 342 266
+ 338 343
+ 344 1
= 345 8
= 344 5
imp 346 347
all 348
spec 40 259 198
spec 349 262 350
spec 332 316 351
mp 320 352 198
intro 353
* 158 163
+ 355 169
* 160 163
+ 357 184
* 200 163
+ 359 174
* 360 17
* 170 163
+ 362 333
* 363 5
+ 361 364
+ 358 365
+ 356 366
* 367 51
* 168 163
+ 369 159
* 165 163
+ 371 181
* 363 17
* 360 5
+ 373 374
+ 372 375
+ 370 376
* 377 0
+ 368 378
+ 325 379
= 380 1
+ 262 313
+ 328 379
= 329 383
* 377 51
* 367 0
+ 385 386
= 1 387
refl 313
law 389
subst 388 313 316 198 390
refl 319
law 392
subst 384 316 313 391 393
* 17 168
* 1 395
* 17 170
* 1 397
* 125 168
* 1 399
* 125 170
* 1 401
* 5 395
* 5 397
* 5 399
* 5 401
* 17 163
* 17 165
* 17 160
* 17 158
* 125 163
* 125 165
* 125 160
* 125 158
+ 413 414
+ 412 415
+ 411 416
+ 410 417
+ 409 418
+ 408 419
+ 407 420
+ 406 421
+ 405 422
+ 404 423
+ 403 424
+ 402 425
+ 400 426
+ 398 427
+ 396 428
+ 328 387
= 1 430
= 430 1
+ 412 413
+ 410 433
+ 407 434
+ 406 435
+ 403 436
+ 400 437
+ 398 438
+ 411 414
+ 409 440
+ 408 441
+ 405 442
+ 404 443
+ 402 444
+ 396 445
+ 439 446
* 125 200
* 5 448
* 163 170
* 5 450
* 17 401
* 163 200
* 17 453
* 163 160
* 163 158
+ 455 456
+ 399 457
+ 412 458
+ 454 459
+ 452 460
+ 451 461
+ 449 462
* 5 453
* 17 448
* 17 450
* 163 165
* 163 168
+ 467 468
+ 414 469
+ 413 470
+ 466 471
+ 465 472
+ 464 473
+ 406 474
+ 463 475
= 476 1
+ 396 427
+ 398 478
+ 406 1
+ 449 480
+ 449 1
+ 406 482
= 481 483
* 163 217
* 17 485
+ 486 8
+ 486 1
+ 5 488
= 487 489
all 490
spec 34 398 198
spec 491 396 492
spec 484 427 493
+ 438 446
+ 398 495
+ 462 475
+ 449 497
= 498 482
= 497 1
+ 396 426
+ 400 501
+ 451 480
+ 451 1
+ 406 504
= 503 505
* 165 200
* 17 507
+ 508 8
+ 508 1
+ 5 510
= 509 511
all 512
spec 34 400 198
spec 513 396 514
spec 506 426 515
+ 437 446
+ 400 517
+ 461 475
+ 451 519
= 520 504
= 519 1
+ 402 424
+ 396 523
+ 403 524
+ 456 468
+ 455 526
+ 467 527
+ 399 528
+ 414 529
+ 413 530
+ 412 531
+ 454 532
+ 466 533
+ 465 534
+ 464 535
+ 406 536
+ 452 537
= 538 1
+ 403 523
+ 396 540
+ 452 536
+ 406 542
= 543 480
+ 464 1
+ 452 545
+ 452 1
+ 464 547
= 546 548
* 125 453
+ 550 8
+ 550 1
+ 5 552
= 551 553
all 554
spec 34 403 198
spec 555 402 556
spec 549 424 557
refl 541
law 559
subst 544 540 426 558 560
+ 452 480
+ 406 547
= 562 563
spec 555 396 556
spec 564 523 565
subst 539 541 501 561 566
+ 436 446
+ 403 568
+ 460 475
+ 452 570
= 571 547
= 570 1
+ 405 421
+ 404 574
+ 402 575
+ 396 576
+ 406 577
+ 466 532
+ 465 579
+ 464 580
+ 406 581
+ 454 582
= 583 1
+ 406 576
+ 396 585
+ 454 581
+ 406 587
= 588 480
= 587 1
+ 406 575
+ 402 591
+ 454 580
+ 464 593
= 594 545
= 593 1
+ 406 574
+ 404 597
+ 454 579
+ 465 599
+ 465 1
= 600 601
+ 466 1
+ 454 603
+ 454 1
+ 466 605
= 604 606
* 165 217
* 125 608
+ 609 8
+ 609 1
+ 5 611
= 610 612
all 613
spec 34 406 198
spec 614 405 615
spec 607 421 616
refl 598
law 618
subst 602 597 423 617 619
+ 454 601
+ 465 605
= 621 622
spec 614 404 615
spec 623 574 624
subst 596 598 424 620 625
refl 592
law 627
subst 595 591 424 626 628
+ 454 545
+ 464 605
= 630 631
spec 614 402 615
spec 632 575 633
subst 590 592 523 629 634
refl 586
law 636
subst 589 585 523 635 637
+ 454 480
+ 406 605
= 639 640
spec 614 396 615
spec 641 576 642
subst 584 586 524 638 643
+ 435 446
+ 406 645
+ 459 475
+ 454 647
= 648 605
= 647 1
+ 405 420
+ 404 651
+ 402 652
+ 396 653
+ 407 654
+ 466 531
+ 465 656
+ 464 657
+ 406 658
+ 412 659
= 660 1
+ 407 653
+ 396 662
+ 412 658
+ 406 664
= 665 480
= 664 1
+ 407 652
+ 402 668
+ 412 657
+ 464 670
= 671 545
= 670 1
+ 407 651
+ 404 674
+ 412 656
+ 465 676
= 677 601
+ 412 603
+ 412 1
+ 466 680
= 679 681
+ 455 8
+ 455 1
+ 5 684
= 683 685
all 686
spec 34 407 198
spec 687 405 688
spec 682 420 689
refl 675
law 691
subst 678 674 574 690 692
+ 412 601
+ 465 680
= 694 695
spec 687 404 688
spec 696 651 697
subst 673 675 575 693 698
refl 669
law 700
subst 672 668 575 699 701
+ 412 545
+ 464 680
= 703 704
spec 687 402 688
spec 705 652 706
subst 667 669 576 702 707
refl 663
law 709
subst 666 662 576 708 710
+ 412 480
+ 406 680
= 712 713
spec 687 396 688
spec 714 653 715
subst 661 663 577 711 716
+ 434 446
+ 407 718
+ 458 475
+ 412 720
= 721 680
= 720 1
+ 409 417
+ 408 724
+ 405 725
+ 404 726
+ 402 727
+ 396 728
+ 410 729
+ 414 528
+ 413 731
+ 466 732
+ 465 733
+ 464 734
+ 406 735
+ 399 736
= 737 1
+ 410 728
+ 396 739
+ 399 735
+ 406 741
= 742 480
= 741 1
+ 410 727
+ 402 745
+ 399 734
+ 464 747
= 748 545
= 747 1
+ 410 726
+ 404 751
+ 399 733
+ 465 753
= 754 601
= 753 1
+ 410 725
+ 405 757
+ 399 732
+ 466 759
= 760 603
= 759 1
+ 410 724
+ 408 763
+ 399 731
+ 413 765
+ 413 1
= 766 767
+ 414 1
+ 399 769
+ 399 1
+ 414 771
= 770 772
+ 450 8
+ 450 1
+ 5 775
= 774 776
all 777
spec 34 410 198
spec 778 409 779
spec 773 417 780
refl 764
law 782
subst 768 763 419 781 783
+ 399 767
+ 413 771
= 785 786
spec 778 408 779
spec 787 724 788
subst 762 764 420 784 789
refl 758
law 791
subst 761 757 420 790 792
+ 399 603
+ 466 771
= 794 795
spec 778 405 779
spec 796 725 797
subst 756 758 651 793 798
refl 752
law 800
subst 755 751 651 799 801
+ 399 601
+ 465 771
= 803 804
spec 778 404 779
spec 805 726 806
subst 750 752 652 802 807
refl 746
law 809
subst 749 745 652 808 810
+ 399 545
+ 464 771
= 812 813
spec 778 402 779
spec 814 727 815
subst 744 746 653 811 816
refl 740
law 818
subst 743 739 653 817 819
+ 399 480
+ 406 771
= 821 822
spec 778 396 779
spec 823 728 824
subst 738 740 654 820 825
+ 433 446
+ 410 827
+ 457 475
+ 399 829
= 830 771
= 829 1
+ 411 415
+ 409 833
+ 408 834
+ 405 835
+ 404 836
+ 402 837
+ 396 838
+ 412 839
+ 467 526
+ 414 841
+ 413 842
+ 466 843
+ 465 844
+ 464 845
+ 406 846
+ 455 847
= 848 1
+ 412 838
+ 396 850
+ 455 846
+ 406 852
= 853 480
= 852 1
+ 412 837
+ 402 856
+ 455 845
+ 464 858
= 859 545
= 858 1
+ 412 836
+ 404 862
+ 455 844
+ 465 864
= 865 601
= 864 1
+ 412 835
+ 405 868
+ 455 843
+ 466 870
= 871 603
= 870 1
+ 412 834
+ 408 874
+ 455 842
+ 413 876
= 877 767
= 876 1
+ 412 833
+ 409 880
+ 455 841
+ 414 882
= 883 769
+ 467 1
+ 455 885
+ 467 684
= 886 887
* 165 158
+ 889 8
+ 889 1
+ 5 891
= 890 892
all 893
spec 34 412 198
spec 894 411 895
spec 888 415 896
refl 881
law 898
subst 884 880 417 897 899
+ 455 769
+ 414 684
= 901 902
spec 894 409 895
spec 903 833 904
subst 879 881 724 900 905
refl 875
law 907
subst 878 874 724 906 908
+ 455 767
+ 413 684
= 910 911
spec 894 408 895
spec 912 834 913
subst 873 875 725 909 914
refl 869
law 916
subst 872 868 725 915 917
+ 455 603
+ 466 684
= 919 920
spec 894 405 895
spec 921 835 922
subst 867 869 726 918 923
refl 863
law 925
subst 866 862 726 924 926
+ 455 601
+ 465 684
= 928 929
spec 894 404 895
spec 930 836 931
subst 861 863 727 927 932
refl 857
law 934
subst 860 856 727 933 935
+ 455 545
+ 464 684
= 937 938
spec 894 402 895
spec 939 837 940
subst 855 857 728 936 941
refl 851
law 943
subst 854 850 728 942 944
+ 455 480
+ 406 684
= 946 947
spec 894 396 895
spec 948 838 949
subst 849 851 729 945 950
+ 413 446
+ 412 952
+ 456 475
+ 455 954
= 955 684
= 954 1
+ 413 445
+ 396 958
+ 456 474
+ 406 960
= 961 480
= 960 1
+ 413 444
+ 402 964
+ 456 473
+ 464 966
= 967 545
= 966 1
+ 413 443
+ 404 970
+ 456 472
+ 465 972
= 973 601
= 972 1
+ 413 442
+ 405 976
+ 456 471
+ 466 978
= 979 603
= 978 1
+ 413 441
+ 408 982
+ 456 470
+ 413 984
= 985 767
= 984 1
+ 413 440
+ 409 988
+ 456 469
+ 414 990
= 991 769
+ 456 885
+ 456 1
+ 467 994
= 993 995
* 165 168
+ 997 8
+ 997 1
+ 5 999
= 998 1000
all 1001
spec 34 413 198
spec 1002 411 1003
spec 996 414 1004
refl 989
law 1006
subst 992 988 833 1005 1007
+ 456 769
+ 414 994
= 1009 1010
spec 1002 409 1003
spec 1011 440 1012
subst 987 989 834 1008 1013
refl 983
law 1015
subst 986 982 834 1014 1016
+ 456 767
+ 413 994
= 1018 1019
spec 1002 408 1003
spec 1020 441 1021
subst 981 983 835 1017 1022
refl 977
law 1024
subst 980 976 835 1023 1025
+ 456 603
+ 466 994
= 1027 1028
spec 1002 405 1003
spec 1029 442 1030
subst 975 977 836 1026 1031
refl 971
law 1033
subst 974 970 836 1032 1034
+ 456 601
+ 465 994
= 1036 1037
spec 1002 404 1003
spec 1038 443 1039
subst 969 971 837 1035 1040
refl 965
law 1042
subst 968 964 837 1041 1043
+ 456 545
+ 464 994
= 1045 1046
spec 1002 402 1003
spec 1047 444 1048
subst 963 965 838 1044 1049
refl 959
law 1051
subst 962 958 838 1050 1052
+ 456 480
+ 406 994
= 1054 1055
spec 1002 396 1003
spec 1056 445 1057
subst 957 959 839 1053 1058
refl 953
law 1060
subst 956 952 839 1059 1061
+ 457 1
+ 455 994
= 1063 1064
+ 889 5
+ 1066 1
= 1067 890
all 1068
spec 23 412 198
spec 1069 413 1070
spec 1065 446 1071
subst 832 953 840 1062 1072
subst 832 840 729 951 1073
refl 828
law 1075
subst 831 827 729 1074 1076
+ 458 1
+ 399 1063
= 1078 1079
+ 450 5
+ 1081 1
= 1082 774
all 1083
spec 23 410 198
spec 1084 433 1085
spec 1080 446 1086
subst 723 828 730 1077 1087
subst 723 730 654 826 1088
refl 719
law 1090
subst 722 718 654 1089 1091
+ 459 1
+ 412 1078
= 1093 1094
+ 455 5
+ 1096 1
= 1097 683
all 1098
spec 23 407 198
spec 1099 434 1100
spec 1095 446 1101
subst 650 719 655 1092 1102
subst 650 655 577 717 1103
refl 646
law 1105
subst 649 645 577 1104 1106
+ 460 1
+ 454 1093
= 1108 1109
+ 609 5
+ 1111 1
= 1112 610
all 1113
spec 23 406 198
spec 1114 435 1115
spec 1110 446 1116
subst 573 646 578 1107 1117
subst 573 578 524 644 1118
refl 569
law 1120
subst 572 568 524 1119 1121
+ 461 1
+ 452 1108
= 1123 1124
+ 550 5
+ 1126 1
= 1127 551
all 1128
spec 23 403 198
spec 1129 436 1130
spec 1125 446 1131
subst 522 569 525 1122 1132
subst 522 525 501 567 1133
refl 518
law 1135
subst 521 517 501 1134 1136
+ 462 1
+ 451 1123
= 1138 1139
+ 508 5
+ 1141 1
= 1142 509
all 1143
spec 23 400 198
spec 1144 437 1145
spec 1140 446 1146
subst 500 518 502 1137 1147
subst 500 502 478 516 1148
refl 496
law 1150
subst 499 495 478 1149 1151
+ 463 1
+ 449 1138
= 1153 1154
+ 486 5
+ 1156 1
= 1157 487
all 1158
spec 23 398 198
spec 1159 438 1160
spec 1155 446 1161
subst 477 496 479 1152 1162
subst 477 479 429 494 1163
+ 439 313
+ 463 387
= 1166 1153
= 387 1
+ 446 0
add0 446
law 1170
+ 446 312
+ 475 386
+ 475 1
= 1173 1174
= 386 1
* 439 0
mul0 439
law 1178
* 1 0
= 386 1180
= 367 1
+ 410 413
+ 407 412
+ 406 1184
+ 403 1185
+ 400 1186
+ 398 1187
+ 1183 1188
+ 399 456
+ 412 455
+ 454 1191
+ 452 1192
+ 451 1193
+ 449 1194
+ 1190 1195
= 1196 1
+ 407 433
+ 406 1198
+ 403 1199
+ 400 1200
+ 398 1201
+ 410 1202
+ 412 457
+ 454 1204
+ 452 1205
+ 451 1206
+ 449 1207
+ 399 1208
= 1209 1
+ 410 1201
+ 398 1211
+ 399 1207
+ 449 1213
= 1214 482
= 1213 1
+ 410 1200
+ 400 1217
+ 399 1206
+ 451 1219
= 1220 504
= 1219 1
+ 410 1199
+ 403 1223
+ 399 1205
+ 452 1225
= 1226 547
= 1225 1
+ 410 1198
+ 406 1229
+ 399 1204
+ 454 1231
= 1232 605
+ 399 680
+ 412 771
= 1234 1235
spec 778 407 779
spec 1236 433 1237
refl 1230
law 1239
subst 1233 1229 435 1238 1240
+ 399 605
+ 454 771
= 1242 1243
spec 778 406 779
spec 1244 1198 1245
subst 1228 1230 436 1241 1246
refl 1224
law 1248
subst 1227 1223 436 1247 1249
+ 399 547
+ 452 771
= 1251 1252
spec 778 403 779
spec 1253 1199 1254
subst 1222 1224 437 1250 1255
refl 1218
law 1257
subst 1221 1217 437 1256 1258
+ 399 504
+ 451 771
= 1260 1261
spec 778 400 779
spec 1262 1200 1263
subst 1216 1218 438 1259 1264
refl 1212
law 1266
subst 1215 1211 438 1265 1267
+ 399 482
+ 449 771
= 1269 1270
spec 778 398 779
spec 1271 1201 1272
subst 1210 1212 439 1268 1273
+ 413 1188
+ 410 1275
+ 456 1195
+ 399 1277
= 1278 771
= 1277 1
+ 413 1187
+ 398 1281
+ 456 1194
+ 449 1283
= 1284 482
= 1283 1
+ 413 1186
+ 400 1287
+ 456 1193
+ 451 1289
= 1290 504
= 1289 1
+ 413 1185
+ 403 1293
+ 456 1192
+ 452 1295
= 1296 547
= 1295 1
+ 413 1184
+ 406 1299
+ 456 1191
+ 454 1301
= 1302 605
= 1301 1
+ 413 412
+ 407 1305
+ 456 455
+ 412 1307
= 1308 680
+ 1 456
= 994 1310
spec 15 413 198
spec 1311 412 1312
refl 1306
law 1314
subst 1309 1305 433 1313 1315
+ 456 680
+ 412 994
= 1317 1318
spec 1002 407 1003
spec 1319 412 1320
subst 1304 1306 1198 1316 1321
refl 1300
law 1323
subst 1303 1299 1198 1322 1324
+ 456 605
+ 454 994
= 1326 1327
spec 1002 406 1003
spec 1328 1184 1329
subst 1298 1300 1199 1325 1330
refl 1294
law 1332
subst 1297 1293 1199 1331 1333
+ 456 547
+ 452 994
= 1335 1336
spec 1002 403 1003
spec 1337 1185 1338
subst 1292 1294 1200 1334 1339
refl 1288
law 1341
subst 1291 1287 1200 1340 1342
+ 456 504
+ 451 994
= 1344 1345
spec 1002 400 1003
spec 1346 1186 1347
subst 1286 1288 1201 1343 1348
refl 1282
law 1350
subst 1285 1281 1201 1349 1351
+ 456 482
+ 449 994
= 1353 1354
spec 1002 398 1003
spec 1355 1187 1356
subst 1280 1282 1202 1352 1357
refl 1276
law 1359
subst 1279 1275 1202 1358 1360
+ 1190 1
+ 399 994
= 1362 1363
spec 1084 413 1085
spec 1364 1188 1365
subst 1197 1276 1203 1361 1366
subst 1197 1203 439 1274 1367
+ 1183 190
+ 1190 366
= 1370 1362
= 366 1
+ 403 406
+ 400 1373
+ 398 1374
+ 1184 1375
+ 452 454
+ 451 1377
+ 449 1378
+ 1191 1379
= 1380 1
+ 406 412
+ 403 1382
+ 400 1383
+ 398 1384
+ 407 1385
+ 454 455
+ 452 1387
+ 451 1388
+ 449 1389
+ 412 1390
= 1391 1
+ 407 1384
+ 398 1393
+ 412 1389
+ 449 1395
= 1396 482
= 1395 1
+ 407 1383
+ 400 1399
+ 412 1388
+ 451 1401
= 1402 504
= 1401 1
+ 407 1382
+ 403 1405
+ 412 1387
+ 452 1407
= 1408 547
+ 412 605
+ 454 680
= 1410 1411
spec 687 406 688
spec 1412 412 1413
refl 1406
law 1415
subst 1409 1405 1185 1414 1416
+ 412 547
+ 452 680
= 1418 1419
spec 687 403 688
spec 1420 1382 1421
subst 1404 1406 1186 1417 1422
refl 1400
law 1424
subst 1403 1399 1186 1423 1425
+ 412 504
+ 451 680
= 1427 1428
spec 687 400 688
spec 1429 1383 1430
subst 1398 1400 1187 1426 1431
refl 1394
law 1433
subst 1397 1393 1187 1432 1434
+ 412 482
+ 449 680
= 1436 1437
spec 687 398 688
spec 1438 1384 1439
subst 1392 1394 1188 1435 1440
+ 412 1375
+ 407 1442
+ 455 1379
+ 412 1444
= 1445 680
= 1444 1
+ 412 1374
+ 398 1448
+ 455 1378
+ 449 1450
= 1451 482
= 1450 1
+ 412 1373
+ 400 1454
+ 455 1377
+ 451 1456
= 1457 504
= 1456 1
+ 412 406
+ 403 1460
+ 455 454
+ 452 1462
= 1463 547
+ 1 455
= 684 1465
spec 15 412 198
spec 1466 406 1467
refl 1461
law 1469
subst 1464 1460 1382 1468 1470
+ 455 547
+ 452 684
= 1472 1473
spec 894 403 895
spec 1474 406 1475
subst 1459 1461 1383 1471 1476
refl 1455
law 1478
subst 1458 1454 1383 1477 1479
+ 455 504
+ 451 684
= 1481 1482
spec 894 400 895
spec 1483 1373 1484
subst 1453 1455 1384 1480 1485
refl 1449
law 1487
subst 1452 1448 1384 1486 1488
+ 455 482
+ 449 684
= 1490 1491
spec 894 398 895
spec 1492 1374 1493
subst 1447 1449 1385 1489 1494
refl 1443
law 1496
subst 1446 1442 1385 1495 1497
+ 1191 1
+ 412 684
= 1499 1500
spec 1099 412 1100
spec 1501 1375 1502
subst 1381 1443 1386 1498 1503
subst 1381 1386 1188 1441 1504
+ 1184 189
+ 1191 365
= 1507 1499
= 365 1
+ 398 400
+ 1373 1510
+ 449 451
+ 1377 1512
= 1513 1
+ 400 406
+ 398 1515
+ 403 1516
+ 451 454
+ 449 1518
+ 452 1519
= 1520 1
+ 403 1515
+ 398 1522
+ 452 1518
+ 449 1524
= 1525 482
+ 452 504
+ 451 547
= 1527 1528
spec 555 400 556
spec 1529 406 1530
refl 1523
law 1532
subst 1526 1522 1374 1531 1533
+ 452 482
+ 449 547
= 1535 1536
spec 555 398 556
spec 1537 1515 1538
subst 1521 1523 1375 1534 1539
+ 406 1510
+ 403 1541
+ 454 1512
+ 452 1543
= 1544 547
= 1543 1
+ 406 400
+ 398 1547
+ 454 451
+ 449 1549
= 1550 482
+ 1 454
= 605 1552
spec 15 406 198
spec 1553 400 1554
refl 1548
law 1556
subst 1551 1547 1515 1555 1557
+ 454 482
+ 449 605
= 1559 1560
spec 614 398 615
spec 1561 400 1562
subst 1546 1548 1516 1558 1563
refl 1542
law 1565
subst 1545 1541 1516 1564 1566
+ 1377 1
+ 452 605
= 1568 1569
spec 1129 406 1130
spec 1570 1510 1571
subst 1514 1542 1517 1567 1572
subst 1514 1517 1375 1540 1573
+ 1373 188
+ 1377 364
= 1576 1568
= 364 1
+ 397 399
* 1579 1
+ 448 450
* 1581 5
= 1582 1
* 397 1
* 399 1
+ 1584 1585
* 448 5
* 450 5
+ 1587 1588
= 1589 1
+ 398 1585
+ 449 1588
= 1592 482
= 1588 1
* 1 168
* 125 1595
* 5 170
* 163 1597
= 1598 1
* 147 168
* 5 163
* 1601 1
* 163 1
* 5 1603
= 1602 1604
spec 83 1 198
spec 82 125 1606
spec 1605 168 1607
* 125 1
* 1609 168
* 163 5
* 1611 170
* 1 170
= 1612 1613
* 1 163
= 1603 1615
spec 63 125 198
spec 1616 1 1617
refl 1610
law 1619
subst 1614 1609 147 1618 1620
= 1 1612
* 1611 1
* 163 56
= 1623 1624
* 165 5
* 1626 1
* 165 56
= 1627 1628
all 1629
spec 83 125 198
spec 1630 1 1631
spec 1625 168 1632
subst 1622 1610 1596 1633 1620
subst 1599 1610 1600 1621 1634
subst 1599 1600 400 1608 1635
* 125 249
* 163 199
= 1638 1603
= 206 1613
spec 63 168 198
spec 1640 1 1641
refl 1637
law 1643
subst 1639 249 1595 1642 1644
* 450 1
* 163 206
= 1646 1647
spec 1630 168 1631
spec 1648 1 1649
subst 1594 1637 1596 1645 1650
subst 1594 1596 400 1636 1651
refl 1591
law 1653
subst 1593 1585 400 1652 1654
+ 1 1588
= 1589 1656
= 1587 1
* 17 1613
* 5 200
* 125 1660
= 1661 1
* 145 170
* 144 1
* 5 1609
= 1664 1665
spec 82 17 1606
spec 1666 170 1667
* 67 170
* 125 5
* 1670 200
* 1 200
= 1671 1672
= 1609 147
spec 63 17 198
spec 1674 1 1675
refl 1669
law 1677
subst 1673 67 145 1676 1678
= 1 1671
* 1670 1
* 125 56
= 1681 1682
all 1625
spec 83 17 198
spec 1684 1 1685
spec 1683 170 1686
subst 1680 1669 1659 1687 1678
subst 1662 1669 1663 1679 1688
subst 1662 1663 398 1668 1689
* 17 206
* 125 205
= 1692 1609
= 201 1672
spec 63 170 198
spec 1694 1 1695
refl 1691
law 1697
subst 1693 206 1613 1696 1698
* 448 1
* 125 201
= 1700 1701
spec 1684 170 1685
spec 1702 1 1703
subst 1658 1691 1659 1699 1704
subst 1658 1659 398 1690 1705
refl 1586
law 1707
subst 1657 1584 398 1706 1708
subst 1590 1591 1510 1655 1709
* 1581 1
+ 1700 1646
= 1711 1712
+ 485 5
* 1714 1
* 485 1
+ 1716 56
= 1715 1717
all 1718
spec 77 397 198
spec 1719 399 1720
spec 1713 1 1721
subst 1583 1586 1510 1710 1722
= 364 61
= 363 1
+ 399 397
+ 1 450
= 775 1727
spec 15 399 198
spec 1728 397 1729
+ 399 171
+ 450 333
= 1732 775
spec 1694 17 1695
refl 1731
law 1735
subst 1733 171 397 1734 1736
+ 1 333
= 363 1738
spec 1640 125 1641
refl 172
law 1741
subst 1739 169 399 1740 1742
subst 1725 1731 1726 1737 1743
subst 1725 1726 1579 1730 1744
refl 188
law 1746
subst 1724 172 1579 1745 1747
subst 1578 1580 1510 1723 1748
refl 1575
law 1750
subst 1577 188 1510 1749 1751
+ 1 364
= 365 1753
= 361 1
+ 395 401
* 1756 5
+ 401 453
* 1758 17
= 1759 1
* 395 5
* 401 5
+ 1761 1762
* 401 17
* 453 17
+ 1764 1765
= 1766 1
+ 403 1762
+ 452 1765
= 1769 547
= 1765 1
* 125 1597
* 17 200
* 163 1773
= 1774 1
* 144 170
* 407 1
* 17 1603
= 1777 1778
all 1683
spec 83 5 198
spec 1780 125 1781
spec 1779 170 1782
* 1670 170
* 185 200
= 1785 1672
spec 1616 5 1617
refl 1784
law 1788
subst 1786 1670 144 1787 1789
= 1 1785
* 185 1
* 163 67
= 1792 1793
spec 1630 5 1631
spec 1794 170 1795
subst 1791 1784 1772 1796 1789
subst 1775 1784 1776 1790 1797
subst 1775 1776 406 1783 1798
* 125 199
* 163 236
= 1801 1603
spec 1694 5 1695
refl 1800
law 1804
subst 1802 199 1597 1803 1805
* 453 1
* 163 201
= 1807 1808
spec 1630 170 1631
spec 1809 5 1810
subst 1771 1800 1772 1806 1811
subst 1771 1772 406 1799 1812
refl 1768
law 1814
subst 1770 1762 406 1813 1815
+ 1 1765
= 1766 1817
= 1764 1
* 5 168
* 17 1820
* 125 397
= 1822 1
* 148 168
* 17 125
* 1825 1
* 17 1609
= 1826 1827
spec 1780 17 1781
spec 1828 168 1829
* 66 168
* 125 17
* 1832 170
= 1833 1613
spec 1674 5 1675
refl 1831
law 1836
subst 1834 66 148 1835 1837
= 1 1833
* 1832 1
* 125 67
= 1840 1841
spec 1684 5 1685
spec 1842 168 1843
subst 1839 1831 1821 1844 1837
subst 1823 1831 1824 1838 1845
subst 1823 1824 403 1830 1846
* 17 245
* 125 171
= 1849 1609
spec 1640 5 1641
refl 1848
law 1852
subst 1850 245 1820 1851 1853
* 401 1
* 125 206
= 1855 1856
spec 1684 168 1685
spec 1857 5 1858
subst 1819 1848 1821 1854 1859
subst 1819 1821 403 1847 1860
refl 1763
law 1862
subst 1818 1761 403 1861 1863
subst 1767 1768 1373 1816 1864
* 1758 1
+ 1855 1807
= 1866 1867
+ 453 5
* 1869 1
+ 1807 56
= 1870 1871
all 1872
spec 77 395 198
spec 1873 401 1874
spec 1868 5 1875
subst 1760 1763 1373 1865 1876
= 361 145
= 360 1
+ 401 395
+ 453 1
+ 1 453
= 1881 1882
spec 15 401 198
spec 1883 395 1884
+ 401 175
+ 453 174
= 1887 1881
spec 1640 17 1641
refl 1886
law 1890
subst 1888 175 395 1889 1891
+ 1 174
= 360 1893
spec 1694 125 1695
refl 176
law 1896
subst 1894 174 401 1895 1897
subst 1879 1886 1880 1892 1898
subst 1879 1880 1756 1885 1899
refl 187
law 1901
subst 1878 176 1756 1900 1902
subst 1755 1757 1373 1877 1903
refl 189
law 1905
subst 1754 187 1373 1904 1906
subst 1509 1575 1511 1752 1907
subst 1509 1511 1375 1574 1908
refl 1506
law 1910
subst 1508 189 1375 1909 1911
+ 1 365
= 366 1913
= 358 1
+ 412 407
spec 1466 407 1467
+ 412 185
+ 455 184
= 1919 684
* 165 1
* 1 165
= 1921 1922
spec 63 163 198
spec 1923 17 1924
refl 1918
law 1926
subst 1920 185 407 1925 1927
+ 1 184
= 358 1929
* 160 1
* 1 160
= 1931 1932
spec 63 165 198
spec 1933 125 1934
refl 186
law 1936
subst 1930 184 412 1935 1937
subst 1915 1918 1916 1928 1938
subst 1915 1916 1184 1917 1939
refl 190
law 1941
subst 1914 186 1184 1940 1942
subst 1372 1506 1376 1912 1943
subst 1372 1376 1188 1505 1944
refl 1369
law 1946
subst 1371 190 1188 1945 1947
+ 1 366
= 367 1949
= 356 1
+ 413 410
spec 1311 410 1312
+ 413 182
+ 456 169
= 1955 994
= 249 1595
spec 63 158 198
spec 1957 17 1958
refl 1954
law 1960
subst 1956 182 410 1959 1961
+ 1 169
= 356 1963
* 158 1
* 1 158
= 1965 1966
spec 63 160 198
spec 1967 125 1968
refl 183
law 1970
subst 1964 181 413 1969 1971
subst 1951 1954 1952 1962 1972
subst 1951 1952 1183 1953 1973
refl 191
law 1975
subst 1950 183 1183 1974 1976
subst 1182 1369 1189 1948 1977
subst 1182 1189 439 1368 1978
refl 312
law 1980
subst 1181 191 439 1979 1981
subst 1176 1177 0 1179 1982
refl 1172
law 1984
subst 1175 312 0 1983 1985
+ 1 386
= 387 1987
= 385 1
* 446 51
* 475 51
= 1991 1
* 396 51
* 445 51
+ 1993 1994
* 406 51
* 474 51
+ 1996 1997
= 1998 1
+ 396 1994
+ 406 1997
= 2001 480
= 1997 1
* 402 51
* 444 51
+ 2004 2005
* 464 51
* 473 51
+ 2007 2008
= 2009 1
+ 402 2005
+ 464 2008
= 2012 545
= 2008 1
* 404 51
* 443 51
+ 2015 2016
* 465 51
* 472 51
+ 2018 2019
= 2020 1
+ 404 2016
+ 465 2019
= 2023 601
= 2019 1
* 405 51
* 442 51
+ 2026 2027
* 466 51
* 471 51
+ 2029 2030
= 2031 1
+ 405 2027
+ 466 2030
= 2034 603
= 2030 1
* 408 51
* 441 51
+ 2037 2038
* 413 51
* 470 51
+ 2040 2041
= 2042 1
+ 408 2038
+ 413 2041
= 2045 767
= 2041 1
* 409 51
* 440 51
+ 2048 2049
* 414 51
* 469 51
+ 2051 2052
= 2053 1
+ 409 2049
+ 414 2052
= 2056 769
= 2052 1
* 411 51
+ 2059 2051
* 467 51
* 468 51
+ 2061 2062
= 2063 1
+ 411 2051
+ 467 2062
= 2066 885
spec 53 414 198
refl 2065
law 2069
subst 2067 2051 414 2068 2070
+ 1 2062
= 2063 2072
spec 53 411 198
refl 2060
law 2075
subst 2073 2059 411 2074 2076
subst 2064 2065 440 2071 2077
* 469 1
* 467 1
* 468 1
+ 2080 2081
= 2079 2082
* 165 160
+ 2084 5
* 2085 1
* 2084 1
+ 2087 56
= 2086 2088
all 2089
spec 77 411 198
spec 2090 414 2091
spec 2083 51 2092
subst 2058 2060 440 2078 2093
refl 2055
law 2095
subst 2057 2049 440 2094 2096
+ 1 2052
= 2053 2098
spec 53 409 198
refl 2050
law 2101
subst 2099 2048 409 2100 2102
subst 2054 2055 441 2097 2103
* 470 1
* 414 1
+ 2106 2079
= 2105 2107
+ 468 5
* 2109 1
+ 2081 56
= 2110 2111
all 2112
spec 77 409 198
spec 2113 440 2114
spec 2108 51 2115
subst 2047 2050 441 2104 2116
refl 2044
law 2118
subst 2046 2038 441 2117 2119
+ 1 2041
= 2042 2121
spec 53 408 198
refl 2039
law 2124
subst 2122 2037 408 2123 2125
subst 2043 2044 442 2120 2126
* 471 1
* 413 1
+ 2129 2105
= 2128 2130
+ 456 5
* 2132 1
* 456 1
+ 2134 56
= 2133 2135
all 2136
spec 77 408 198
spec 2137 441 2138
spec 2131 51 2139
subst 2036 2039 442 2127 2140
refl 2033
law 2142
subst 2035 2027 442 2141 2143
+ 1 2030
= 2031 2145
spec 53 405 198
refl 2028
law 2148
subst 2146 2026 405 2147 2149
subst 2032 2033 443 2144 2150
* 472 1
* 466 1
+ 2153 2128
= 2152 2154
* 125 507
+ 2156 5
* 2157 1
* 2156 1
+ 2159 56
= 2158 2160
all 2161
spec 77 405 198
spec 2162 442 2163
spec 2155 51 2164
subst 2025 2028 443 2151 2165
refl 2022
law 2167
subst 2024 2016 443 2166 2168
+ 1 2019
= 2020 2170
spec 53 404 198
refl 2017
law 2173
subst 2171 2015 404 2172 2174
subst 2021 2022 444 2169 2175
* 473 1
* 465 1
+ 2178 2152
= 2177 2179
* 125 485
+ 2181 5
* 2182 1
* 2181 1
+ 2184 56
= 2183 2185
all 2186
spec 77 404 198
spec 2187 443 2188
spec 2180 51 2189
subst 2014 2017 444 2176 2190
refl 2011
law 2192
subst 2013 2005 444 2191 2193
+ 1 2008
= 2009 2195
spec 53 402 198
refl 2006
law 2198
subst 2196 2004 402 2197 2199
subst 2010 2011 445 2194 2200
* 474 1
* 464 1
+ 2203 2177
= 2202 2204
* 17 608
+ 2206 5
* 2207 1
* 2206 1
+ 2209 56
= 2208 2210
all 2211
spec 77 402 198
spec 2212 444 2213
spec 2205 51 2214
subst 2003 2006 445 2201 2215
refl 2000
law 2217
subst 2002 1994 445 2216 2218
+ 1 1997
= 1998 2220
spec 53 396 198
refl 1995
law 2223
subst 2221 1993 396 2222 2224
subst 1999 2000 446 2219 2225
* 475 1
* 406 1
+ 2228 2202
= 2227 2229
+ 454 5
* 2231 1
* 454 1
+ 2233 56
= 2232 2234
all 2235
spec 77 396 198
spec 2236 445 2237
spec 2230 51 2238
subst 1992 1995 446 2226 2239
= 385 52
= 377 1
+ 409 414
+ 408 411
+ 405 2244
+ 404 2245
+ 402 2246
+ 396 2247
+ 2243 2248
+ 414 468
+ 413 467
+ 466 2251
+ 465 2252
+ 464 2253
+ 406 2254
+ 2250 2255
= 2256 1
+ 408 440
+ 405 2258
+ 404 2259
+ 402 2260
+ 396 2261
+ 409 2262
+ 413 469
+ 466 2264
+ 465 2265
+ 464 2266
+ 406 2267
+ 414 2268
= 2269 1
+ 409 2261
+ 396 2271
+ 414 2267
+ 406 2273
= 2274 480
= 2273 1
+ 409 2260
+ 402 2277
+ 414 2266
+ 464 2279
= 2280 545
= 2279 1
+ 409 2259
+ 404 2283
+ 414 2265
+ 465 2285
= 2286 601
= 2285 1
+ 409 2258
+ 405 2289
+ 414 2264
+ 466 2291
= 2292 603
+ 414 767
+ 413 769
= 2294 2295
+ 468 8
+ 468 1
+ 5 2298
= 2297 2299
all 2300
spec 34 409 198
spec 2301 408 2302
spec 2296 440 2303
refl 2290
law 2305
subst 2293 2289 442 2304 2306
+ 414 603
+ 466 769
= 2308 2309
spec 2301 405 2302
spec 2310 2258 2311
subst 2288 2290 443 2307 2312
refl 2284
law 2314
subst 2287 2283 443 2313 2315
+ 414 601
+ 465 769
= 2317 2318
spec 2301 404 2302
spec 2319 2259 2320
subst 2282 2284 444 2316 2321
refl 2278
law 2323
subst 2281 2277 444 2322 2324
+ 414 545
+ 464 769
= 2326 2327
spec 2301 402 2302
spec 2328 2260 2329
subst 2276 2278 445 2325 2330
refl 2272
law 2332
subst 2275 2271 445 2331 2333
+ 414 480
+ 406 769
= 2335 2336
spec 2301 396 2302
spec 2337 2261 2338
subst 2270 2272 446 2334 2339
+ 414 2248
+ 409 2341
+ 468 2255
+ 414 2343
= 2344 769
= 2343 1
+ 414 2247
+ 396 2347
+ 468 2254
+ 406 2349
= 2350 480
= 2349 1
+ 414 2246
+ 402 2353
+ 468 2253
+ 464 2355
= 2356 545
= 2355 1
+ 414 2245
+ 404 2359
+ 468 2252
+ 465 2361
= 2362 601
= 2361 1
+ 414 2244
+ 405 2365
+ 468 2251
+ 466 2367
= 2368 603
= 2367 1
+ 414 411
+ 408 2371
+ 468 467
+ 413 2373
= 2374 767
+ 1 468
= 2298 2376
spec 15 414 198
spec 2377 411 2378
refl 2372
law 2380
subst 2375 2371 440 2379 2381
+ 468 767
+ 413 2298
= 2383 2384
* 165 170
+ 2386 8
+ 2386 1
+ 5 2388
= 2387 2389
all 2390
spec 34 414 198
spec 2391 408 2392
spec 2385 411 2393
subst 2370 2372 2258 2382 2394
refl 2366
law 2396
subst 2369 2365 2258 2395 2397
+ 468 603
+ 466 2298
= 2399 2400
spec 2391 405 2392
spec 2401 2244 2402
subst 2364 2366 2259 2398 2403
refl 2360
law 2405
subst 2363 2359 2259 2404 2406
+ 468 601
+ 465 2298
= 2408 2409
spec 2391 404 2392
spec 2410 2245 2411
subst 2358 2360 2260 2407 2412
refl 2354
law 2414
subst 2357 2353 2260 2413 2415
+ 468 545
+ 464 2298
= 2417 2418
spec 2391 402 2392
spec 2419 2246 2420
subst 2352 2354 2261 2416 2421
refl 2348
law 2423
subst 2351 2347 2261 2422 2424
+ 468 480
+ 406 2298
= 2426 2427
spec 2391 396 2392
spec 2428 2247 2429
subst 2346 2348 2262 2425 2430
refl 2342
law 2432
subst 2345 2341 2262 2431 2433
+ 2250 1
+ 414 2298
= 2435 2436
+ 2109 1
= 2438 2297
all 2439
spec 23 409 198
spec 2440 414 2441
spec 2437 2248 2442
subst 2257 2342 2263 2434 2443
subst 2257 2263 446 2340 2444
+ 2243 179
+ 2250 376
= 2447 2435
= 376 1
+ 404 405
+ 402 2450
+ 396 2451
+ 2244 2452
+ 465 466
+ 464 2454
+ 406 2455
+ 2251 2456
= 2457 1
+ 405 411
+ 404 2459
+ 402 2460
+ 396 2461
+ 408 2462
+ 466 467
+ 465 2464
+ 464 2465
+ 406 2466
+ 413 2467
= 2468 1
+ 408 2461
+ 396 2470
+ 413 2466
+ 406 2472
= 2473 480
= 2472 1
+ 408 2460
+ 402 2476
+ 413 2465
+ 464 2478
= 2479 545
= 2478 1
+ 408 2459
+ 404 2482
+ 413 2464
+ 465 2484
= 2485 601
+ 413 603
+ 466 767
= 2487 2488
+ 456 8
+ 5 994
= 2490 2491
all 2492
spec 34 408 198
spec 2493 405 2494
spec 2489 411 2495
refl 2483
law 2497
subst 2486 2482 2245 2496 2498
+ 413 601
+ 465 767
= 2500 2501
spec 2493 404 2494
spec 2502 2459 2503
subst 2481 2483 2246 2499 2504
refl 2477
law 2506
subst 2480 2476 2246 2505 2507
+ 413 545
+ 464 767
= 2509 2510
spec 2493 402 2494
spec 2511 2460 2512
subst 2475 2477 2247 2508 2513
refl 2471
law 2515
subst 2474 2470 2247 2514 2516
+ 413 480
+ 406 767
= 2518 2519
spec 2493 396 2494
spec 2520 2461 2521
subst 2469 2471 2248 2517 2522
+ 411 2452
+ 408 2524
+ 467 2456
+ 413 2526
= 2527 767
= 2526 1
+ 411 2451
+ 396 2530
+ 467 2455
+ 406 2532
= 2533 480
= 2532 1
+ 411 2450
+ 402 2536
+ 467 2454
+ 464 2538
= 2539 545
= 2538 1
+ 411 405
+ 404 2542
+ 467 466
+ 465 2544
= 2545 601
+ 1 467
= 885 2547
spec 15 411 198
spec 2548 405 2549
refl 2543
law 2551
subst 2546 2542 2459 2550 2552
+ 467 601
+ 465 885
= 2554 2555
+ 2084 8
+ 2084 1
+ 5 2558
= 2557 2559
all 2560
spec 34 411 198
spec 2561 404 2562
spec 2556 405 2563
subst 2541 2543 2460 2553 2564
refl 2537
law 2566
subst 2540 2536 2460 2565 2567
+ 467 545
+ 464 885
= 2569 2570
spec 2561 402 2562
spec 2571 2450 2572
subst 2535 2537 2461 2568 2573
refl 2531
law 2575
subst 2534 2530 2461 2574 2576
+ 467 480
+ 406 885
= 2578 2579
spec 2561 396 2562
spec 2580 2451 2581
subst 2529 2531 2462 2577 2582
refl 2525
law 2584
subst 2528 2524 2462 2583 2585
+ 2251 1
+ 413 885
= 2587 2588
+ 2132 1
= 2590 2490
all 2591
spec 23 408 198
spec 2592 411 2593
spec 2589 2452 2594
subst 2458 2525 2463 2586 2595
subst 2458 2463 2248 2523 2596
+ 2244 178
+ 2251 375
= 2599 2587
= 375 1
+ 396 402
+ 2450 2602
+ 406 464
+ 2454 2604
= 2605 1
+ 402 405
+ 396 2607
+ 404 2608
+ 464 466
+ 406 2610
+ 465 2611
= 2612 1
+ 404 2607
+ 396 2614
+ 465 2610
+ 406 2616
= 2617 480
+ 465 545
+ 464 601
= 2619 2620
+ 2181 8
+ 2181 1
+ 5 2623
= 2622 2624
all 2625
spec 34 404 198
spec 2626 402 2627
spec 2621 405 2628
refl 2615
law 2630
subst 2618 2614 2451 2629 2631
+ 465 480
+ 406 601
= 2633 2634
spec 2626 396 2627
spec 2635 2607 2636
subst 2613 2615 2452 2632 2637
+ 405 2602
+ 404 2639
+ 466 2604
+ 465 2641
= 2642 601
= 2641 1
+ 405 402
+ 396 2645
+ 466 464
+ 406 2647
= 2648 480
+ 1 466
= 603 2650
spec 15 405 198
spec 2651 402 2652
refl 2646
law 2654
subst 2649 2645 2607 2653 2655
+ 466 480
+ 406 603
= 2657 2658
+ 2156 8
+ 2156 1
+ 5 2661
= 2660 2662
all 2663
spec 34 405 198
spec 2664 396 2665
spec 2659 402 2666
subst 2644 2646 2608 2656 2667
refl 2640
law 2669
subst 2643 2639 2608 2668 2670
+ 2454 1
+ 465 603
= 2672 2673
+ 2182 1
= 2675 2622
all 2676
spec 23 404 198
spec 2677 405 2678
spec 2674 2602 2679
subst 2606 2640 2609 2671 2680
subst 2606 2609 2452 2638 2681
+ 2450 177
+ 2454 374
= 2684 2672
= 374 1
* 1756 1
* 1758 5
= 2688 1
* 395 1
+ 2690 1855
* 453 5
+ 1762 2692
= 2693 1
+ 396 1855
+ 406 2692
= 2696 480
= 2692 1
* 125 1613
* 163 1660
= 2700 1
* 147 170
spec 1605 170 1607
* 1609 170
* 1611 200
= 2705 1672
refl 2704
law 2707
subst 2706 1609 147 1618 2708
= 1 2705
spec 1625 170 1632
subst 2710 2704 2699 2711 2708
subst 2701 2704 2702 2709 2712
subst 2701 2702 402 2703 2713
* 163 205
= 2715 1603
refl 1856
law 2717
subst 2716 206 1613 1696 2718
spec 1809 1 1810
subst 2698 1856 2699 2719 2720
subst 2698 2699 402 2714 2721
refl 2695
law 2723
subst 2697 1855 402 2722 2724
+ 1 2692
= 2693 2726
= 1762 1
* 17 1595
= 1772 1
* 145 168
spec 1666 168 1667
* 67 168
= 1784 1613
refl 2733
law 2735
subst 2734 67 145 1676 2736
= 1 1784
spec 1683 168 1686
subst 2738 2733 2729 2739 2736
subst 2730 2733 2731 2737 2740
subst 2730 2731 396 2732 2741
* 17 249
= 1800 1609
refl 2743
law 2745
subst 2744 249 1595 1642 2746
spec 1857 1 1858
subst 2728 2743 2729 2747 2748
subst 2728 2729 396 2742 2749
refl 2691
law 2751
subst 2727 2690 396 2750 2752
subst 2694 2695 2602 2725 2753
spec 1868 1 1875
subst 2689 2691 2602 2754 2755
= 374 61
refl 177
law 2758
subst 2757 176 1756 1900 2759
subst 2686 2687 2602 2756 2760
refl 2683
law 2762
subst 2685 177 2602 2761 2763
+ 1 374
= 375 2765
= 373 1
* 1579 5
* 1581 17
= 2769 1
* 397 5
* 399 5
+ 2771 2772
* 448 17
* 450 17
+ 2774 2775
= 2776 1
+ 404 2772
+ 465 2775
= 2779 601
= 2775 1
* 125 1820
* 163 397
= 2783 1
* 144 168
spec 1779 168 1782
* 1670 168
* 185 170
= 2788 1613
refl 2787
law 2790
subst 2789 1670 144 1787 2791
= 1 2788
spec 1794 168 1795
subst 2793 2787 2782 2794 2791
subst 2784 2787 2785 2792 2795
subst 2784 2785 405 2786 2796
* 125 245
* 163 171
= 2799 1603
refl 2798
law 2801
subst 2800 245 1820 1851 2802
spec 1648 5 1649
subst 2781 2798 2782 2803 2804
subst 2781 2782 405 2797 2805
refl 2778
law 2807
subst 2780 2772 405 2806 2808
+ 1 2775
= 2776 2810
= 2774 1
* 17 1597
* 125 1773
= 2814 1
* 148 170
spec 1828 170 1829
* 66 170
* 1832 200
= 2819 1672
refl 2818
law 2821
subst 2820 66 148 1835 2822
= 1 2819
spec 1842 170 1843
subst 2824 2818 2813 2825 2822
subst 2815 2818 2816 2823 2826
subst 2815 2816 404 2817 2827
* 17 199
* 125 236
= 2830 1609
refl 2829
law 2832
subst 2831 199 1597 1803 2833
spec 1702 5 1703
subst 2812 2829 2813 2834 2835
subst 2812 2813 404 2828 2836
refl 2773
law 2838
subst 2811 2771 404 2837 2839
subst 2777 2778 2450 2809 2840
spec 1713 5 1721
subst 2770 2773 2450 2841 2842
= 373 145
refl 173
law 2845
subst 2844 172 1579 1745 2846
subst 2767 2768 2450 2843 2847
refl 178
law 2849
subst 2766 173 2450 2848 2850
subst 2601 2683 2603 2764 2851
subst 2601 2603 2452 2682 2852
refl 2598
law 2854
subst 2600 178 2452 2853 2855
+ 1 375
= 376 2857
= 372 1
+ 411 408
spec 2548 408 2549
+ 411 166
+ 467 181
= 2863 885
spec 1933 17 1934
refl 2862
law 2866
subst 2864 166 408 2865 2867
+ 1 181
= 372 2869
spec 1923 125 1924
refl 167
law 2872
subst 2870 164 411 2871 2873
subst 2859 2862 2860 2868 2874
subst 2859 2860 2244 2861 2875
refl 179
law 2877
subst 2858 167 2244 2876 2878
subst 2449 2598 2453 2856 2879
subst 2449 2453 2248 2597 2880
refl 2446
law 2882
subst 2448 179 2248 2881 2883
+ 1 376
= 377 2885
= 370 1
+ 414 409
spec 2377 409 2378
+ 414 161
+ 468 159
= 2891 2298
spec 1967 17 1968
refl 2890
law 2894
subst 2892 161 409 2893 2895
+ 1 159
= 370 2897
spec 1957 125 1958
refl 162
law 2900
subst 2898 159 414 2899 2901
subst 2887 2890 2888 2896 2902
subst 2887 2888 2243 2889 2903
refl 180
law 2905
subst 2886 162 2243 2904 2906
subst 2242 2446 2249 2884 2907
subst 2242 2249 446 2445 2908
refl 311
law 2910
subst 2241 180 446 2909 2911
subst 1989 1990 446 2240 2912
subst 1988 311 446 2913 390
subst 1168 1172 1169 1986 2914
subst 1168 1169 446 1171 2915
refl 1165
law 2917
subst 1167 313 446 2916 2918
+ 1 387
= 430 2920
= 328 1
+ 406 433
+ 400 2923
+ 407 410
+ 403 2925
+ 398 2926
+ 2924 2927
+ 454 457
+ 451 2929
+ 412 399
+ 452 2931
+ 449 2932
+ 2930 2933
= 2934 1
+ 398 437
+ 400 2936
+ 451 482
+ 449 504
= 2938 2939
spec 513 398 514
spec 2940 437 2941
+ 2923 2927
+ 400 2943
+ 2929 2933
+ 451 2945
= 2946 504
= 2945 1
+ 403 435
+ 398 2949
+ 406 2950
+ 452 459
+ 449 2952
+ 454 2953
= 2954 1
+ 406 2949
+ 398 2956
+ 454 2952
+ 449 2958
= 2959 482
+ 454 547
= 2961 1569
spec 614 403 615
spec 2962 435 2963
refl 2957
law 2965
subst 2960 2956 437 2964 2966
spec 1561 2949 1562
subst 2955 2957 2936 2967 2968
+ 433 2927
+ 406 2970
+ 457 2933
+ 454 2972
= 2973 605
= 2972 1
+ 407 1183
+ 403 2976
+ 398 2977
+ 412 2978
+ 412 1190
+ 452 2980
+ 449 2981
+ 455 2982
= 2983 1
+ 412 2977
+ 398 2985
+ 455 2981
+ 449 2987
= 2988 482
= 2987 1
+ 412 2976
+ 403 2991
+ 455 2980
+ 452 2993
= 2994 547
= 2993 1
+ 412 1183
+ 407 2997
+ 455 1190
+ 412 2999
= 3000 680
+ 455 771
+ 399 684
= 3002 3003
spec 894 410 895
spec 3004 413 3005
refl 2998
law 3007
subst 3001 2997 434 3006 3008
+ 455 680
= 3010 1500
spec 894 407 895
spec 3011 1183 3012
subst 2996 2998 435 3009 3013
refl 2992
law 3015
subst 2995 2991 435 3014 3016
spec 1474 2976 1475
subst 2990 2992 2949 3017 3018
refl 2986
law 3020
subst 2989 2985 2949 3019 3021
spec 1492 2977 1493
subst 2984 2986 2950 3022 3023
+ 413 2927
+ 412 3025
+ 456 2933
+ 455 3027
= 3028 684
= 3027 1
+ 413 2926
+ 398 3031
+ 456 2932
+ 449 3033
= 3034 482
= 3033 1
+ 413 2925
+ 403 3037
+ 456 2931
+ 452 3039
= 3040 547
= 3039 1
+ 407 1952
+ 456 399
+ 412 3044
= 3045 680
refl 3043
law 3047
subst 3046 1952 1183 1953 3048
spec 1319 410 1320
subst 3042 3043 2976 3049 3050
refl 3038
law 3052
subst 3041 3037 2976 3051 3053
spec 1337 2925 1338
subst 3036 3038 2977 3054 3055
refl 3032
law 3057
subst 3035 3031 2977 3056 3058
spec 1355 2926 1356
subst 3030 3032 2978 3059 3060
refl 3026
law 3062
subst 3029 3025 2978 3061 3063
spec 1065 2927 1071
subst 2975 3026 2979 3064 3065
subst 2975 2979 2950 3024 3066
refl 2971
law 3068
subst 2974 2970 2950 3067 3069
+ 2929 1
+ 454 1063
= 3071 3072
spec 1114 433 1115
spec 3073 2927 3074
subst 2948 2971 2951 3070 3075
subst 2948 2951 2936 2969 3076
refl 2944
law 3078
subst 2947 2943 2936 3077 3079
+ 2930 1
+ 451 3071
= 3081 3082
spec 1144 2923 1145
spec 3083 2927 3084
subst 2935 2944 2937 3080 3085
subst 2935 2937 439 2942 3086
+ 2924 261
+ 2930 276
= 3089 3081
= 276 1
+ 163 158
+ 1820 3092
+ 1613 3093
* 3094 17
+ 165 168
+ 397 3096
+ 1660 3097
* 3098 125
= 3099 1
* 1613 17
* 3093 17
+ 3101 3102
* 1660 125
* 3097 125
+ 3104 3105
= 3106 1
+ 398 3102
+ 449 3105
= 3109 482
= 3105 1
* 1820 17
* 3092 17
+ 3112 3113
* 397 125
* 3096 125
+ 3115 3116
= 3117 1
+ 403 3113
+ 452 3116
= 3120 547
= 3116 1
+ 185 182
+ 184 169
= 3124 1
+ 407 182
+ 412 169
= 3127 680
refl 3126
law 3129
subst 3128 182 410 1959 3130
= 3124 1963
refl 3123
law 3133
subst 3132 185 407 1925 3134
subst 3125 3126 2925 3131 3135
* 3096 1
+ 1921 249
= 3137 3138
+ 160 5
* 3140 1
+ 1931 56
= 3141 3142
all 3143
spec 77 163 198
spec 3144 158 3145
spec 3139 17 3146
subst 3122 3123 2925 3136 3147
refl 3119
law 3149
subst 3121 3113 2925 3148 3150
+ 1 3116
= 3117 3152
= 3115 1
* 5 175
* 17 174
= 3156 67
refl 3155
law 3158
subst 3157 175 395 1889 3159
= 1584 1691
spec 1780 168 1781
spec 3161 17 3162
subst 3154 3155 403 3160 3163
refl 3114
law 3165
subst 3153 3112 403 3164 3166
subst 3118 3119 2926 3151 3167
* 3097 1
+ 1584 3137
= 3169 3170
+ 448 5
* 3172 1
+ 1700 56
= 3173 3174
all 3175
spec 77 1820 198
spec 3176 3092 3177
spec 3171 17 3178
subst 3111 3114 2926 3168 3179
refl 3108
law 3181
subst 3110 3102 2926 3180 3182
+ 1 3105
= 3106 3184
= 3104 1
* 1 171
* 5 333
= 3188 56
refl 3187
law 3190
subst 3189 171 397 1734 3191
* 1660 1
* 5 201
= 3193 3194
spec 82 170 1606
spec 3195 17 3196
subst 3186 3187 398 3192 3197
refl 3103
law 3199
subst 3185 3101 398 3198 3200
subst 3107 3108 2927 3183 3201
* 3098 1
+ 3193 3169
= 3203 3204
* 17 217
+ 3206 5
* 3207 1
* 3206 1
+ 3209 56
= 3208 3210
all 3211
spec 77 1613 198
spec 3212 3093 3213
spec 3205 17 3214
subst 3100 3103 2927 3202 3215
* 3094 257
* 3098 255
= 3218 3203
add0 17
law 3220
refl 3217
law 3222
subst 3219 257 17 3221 3223
= 276 273
+ 1820 163
+ 1613 3226
+ 158 3227
+ 397 165
+ 1660 3229
+ 168 3230
= 3231 1
+ 158 3226
+ 1613 3233
+ 168 3229
+ 1660 3235
+ 1660 1
= 3236 3237
= 3235 1
+ 158 163
+ 1820 3240
+ 168 165
+ 397 3242
+ 397 1
= 3243 3244
+ 168 1
+ 1 168
= 3246 3247
spec 15 158 198
spec 3248 163 3249
refl 3241
law 3251
subst 3245 3240 3092 3250 3252
+ 168 3244
+ 397 3246
= 3254 3255
+ 170 8
+ 170 1
+ 5 3258
= 3257 3259
all 3260
spec 34 158 198
spec 3261 1820 3262
spec 3256 163 3263
subst 3239 3241 3093 3253 3264
refl 3234
law 3266
subst 3238 3233 3093 3265 3267
+ 168 3237
+ 1660 3246
= 3269 3270
spec 3261 1613 3262
spec 3271 3226 3272
subst 3232 3234 3094 3268 3273
= 271 3246
= 270 1
+ 1613 1820
+ 163 3277
+ 1660 397
+ 165 3279
= 3280 1
+ 163 1820
+ 1613 3282
+ 165 397
+ 1660 3284
= 3285 3237
+ 165 1
+ 1 165
= 3287 3288
spec 15 163 198
spec 3289 1820 3290
refl 3283
law 3292
subst 3286 3282 3226 3291 3293
+ 165 3237
+ 1660 3287
= 3295 3296
+ 160 8
+ 160 1
+ 5 3299
= 3298 3300
all 3301
spec 34 163 198
spec 3302 1613 3303
spec 3297 1820 3304
subst 3281 3283 3227 3294 3305
= 270 3287
= 269 1
+ 1820 1613
+ 1 397
= 3244 3310
spec 15 1820 198
spec 3311 1613 3312
+ 1820 206
+ 397 205
= 3315 3244
refl 3314
law 3317
subst 3316 206 1613 1696 3318
+ 1 205
= 269 3320
refl 246
law 3322
subst 3321 245 1820 1851 3323
subst 3308 3314 3309 3319 3324
subst 3308 3309 3277 3313 3325
refl 247
law 3327
subst 3307 246 3277 3326 3328
subst 3276 3278 3227 3306 3329
refl 248
law 3331
subst 3275 247 3227 3330 3332
subst 279 3228 3094 3274 3333
refl 261
law 3335
subst 3225 248 3094 3334 3336
subst 3091 3217 3095 3224 3337
subst 3091 3095 2927 3216 3338
refl 3088
law 3340
subst 3090 261 2927 3339 3341
+ 1 276
= 328 3343
= 327 1
+ 165 160
+ 1597 3346
+ 1595 3347
* 3348 125
+ 160 158
+ 1773 3350
+ 1597 3351
* 3352 163
= 3353 1
* 1595 125
* 3347 125
+ 3355 3356
* 1597 163
* 3351 163
+ 3358 3359
= 3360 1
+ 400 3356
+ 451 3359
= 3363 504
= 3359 1
* 1597 125
* 3346 125
+ 3366 3367
* 1773 163
* 3350 163
+ 3369 3370
= 3371 1
+ 406 3367
+ 454 3370
= 3374 605
= 3370 1
+ 184 181
+ 357 355
= 3378 1
+ 412 181
+ 455 355
= 3381 684
refl 3380
law 3383
subst 3382 181 413 1969 3384
+ 1 355
= 3378 3386
refl 3377
law 3388
subst 3387 184 412 1935 3389
subst 3379 3380 433 3385 3390
* 3350 1
+ 1931 1965
= 3392 3393
+ 158 5
* 3395 1
+ 1965 56
= 3396 3397
all 3398
spec 77 165 198
spec 3399 160 3400
spec 3394 125 3401
subst 3376 3377 433 3391 3402
refl 3373
law 3404
subst 3375 3367 433 3403 3405
+ 1 3370
= 3371 3407
= 3369 1
* 5 174
* 17 359
= 3411 67
refl 3410
law 3413
subst 3412 174 401 1895 3414
* 1773 1
* 17 201
= 3416 3417
spec 1780 170 1781
spec 3418 125 3419
subst 3409 3410 406 3415 3420
refl 3368
law 3422
subst 3408 3366 406 3421 3423
subst 3372 3373 2923 3406 3424
* 3351 1
+ 3416 3392
= 3426 3427
* 125 217
+ 3429 5
* 3430 1
* 3429 1
+ 3432 56
= 3431 3433
all 3434
spec 77 1597 198
spec 3435 3346 3436
spec 3428 125 3437
subst 3365 3368 2923 3425 3438
refl 3362
law 3440
subst 3364 3356 2923 3439 3441
+ 1 3359
= 3360 3443
= 3358 1
* 1 169
* 5 362
= 3447 56
refl 3446
law 3449
subst 3448 169 399 1740 3450
* 1597 1
* 5 206
= 3452 3453
spec 82 168 1606
spec 3454 125 3455
subst 3445 3446 400 3451 3456
refl 3357
law 3458
subst 3444 3355 400 3457 3459
subst 3361 3362 2924 3442 3460
* 3352 1
+ 3452 3426
= 3462 3463
+ 1773 5
* 3465 1
+ 3416 56
= 3466 3467
all 3468
spec 77 1595 198
spec 3469 3347 3470
spec 3464 125 3471
subst 3354 3357 2924 3461 3472
* 3348 255
* 3352 266
= 3475 3462
add0 125
law 3477
refl 3474
law 3479
subst 3476 255 125 3478 3480
= 327 275
= 323 1
+ 1597 165
+ 1595 3484
+ 160 3485
+ 1773 160
+ 1597 3487
+ 158 3488
= 3489 1
+ 160 3484
+ 1595 3491
+ 158 3487
+ 1597 3493
+ 1597 1
= 3494 3495
= 3493 1
+ 160 165
+ 1597 3498
+ 158 160
+ 1773 3500
+ 1773 1
= 3501 3502
+ 158 1
+ 1 158
= 3504 3505
spec 15 160 198
spec 3506 165 3507
refl 3499
law 3509
subst 3503 3498 3346 3508 3510
+ 158 3502
+ 1773 3504
= 3512 3513
+ 168 8
+ 5 3246
= 3515 3516
all 3517
spec 34 160 198
spec 3518 1597 3519
spec 3514 165 3520
subst 3497 3499 3347 3511 3521
refl 3492
law 3523
subst 3496 3491 3347 3522 3524
+ 158 3495
+ 1597 3504
= 3526 3527
spec 3518 1595 3519
spec 3528 3484 3529
subst 3490 3492 3348 3525 3530
= 323 3504
= 322 1
+ 1595 1597
+ 165 3534
+ 1597 1773
+ 160 3536
= 3537 1
+ 165 1597
+ 1595 3539
+ 160 1773
+ 1597 3541
= 3542 3495
+ 1 160
= 3299 3544
spec 15 165 198
spec 3545 1597 3546
refl 3540
law 3548
subst 3543 3539 3484 3547 3549
+ 160 3495
+ 1597 3299
= 3551 3552
+ 158 8
+ 5 3504
= 3554 3555
all 3556
spec 34 165 198
spec 3557 1595 3558
spec 3553 1597 3559
subst 3538 3540 3485 3550 3560
= 322 3299
= 321 1
+ 1597 1595
+ 1 1773
= 3502 3565
spec 15 1597 198
spec 3566 1595 3567
+ 1597 249
+ 1773 199
= 3570 3502
refl 3569
law 3572
subst 3571 249 1595 1642 3573
+ 1 199
= 321 3575
refl 250
law 3577
subst 3576 199 1597 1803 3578
subst 3563 3569 3564 3574 3579
subst 3563 3564 3534 3568 3580
refl 251
law 3582
subst 3562 250 3534 3581 3583
subst 3533 3535 3485 3561 3584
refl 252
law 3586
subst 3532 251 3485 3585 3587
subst 3483 3486 3348 3531 3588
refl 260
law 3590
subst 3482 252 3348 3589 3591
subst 3345 3474 3349 3481 3592
subst 3345 3349 2924 3473 3593
refl 262
law 3595
subst 3344 260 2924 3594 3596
subst 2922 3088 2928 3342 3597
subst 2922 2928 439 3087 3598
refl 382
law 3600
subst 2921 262 439 3599 3601
subst 432 1165 447 2919 3602
subst 432 447 429 1164 3603
subst 431 382 429 3604 3601
+ 446 439
+ 475 463
= 3607 1
+ 445 439
+ 396 3609
+ 474 463
+ 406 3611
= 3612 480
= 3611 1
+ 400 425
+ 398 3615
+ 402 3616
+ 452 535
+ 451 3618
+ 449 3619
+ 464 3620
= 3621 1
+ 402 3615
+ 398 3623
+ 464 3619
+ 449 3625
= 3626 482
+ 464 504
+ 451 545
= 3628 3629
+ 2206 8
+ 2206 1
+ 5 3632
= 3631 3633
all 3634
spec 34 402 198
spec 3635 400 3636
spec 3630 425 3637
refl 3624
law 3639
subst 3627 3623 427 3638 3640
+ 464 482
+ 449 545
= 3642 3643
spec 3635 398 3636
spec 3644 3615 3645
subst 3622 3624 428 3641 3646
+ 444 439
+ 402 3648
+ 473 463
+ 464 3650
= 3651 545
= 3650 1
+ 403 423
+ 400 3654
+ 398 3655
+ 404 3656
+ 452 534
+ 451 3658
+ 449 3659
+ 465 3660
= 3661 1
+ 404 3655
+ 398 3663
+ 465 3659
+ 449 3665
= 3666 482
= 3665 1
+ 404 3654
+ 400 3669
+ 465 3658
+ 451 3671
= 3672 504
+ 465 547
+ 452 601
= 3674 3675
spec 2626 403 2627
spec 3676 423 3677
refl 3670
law 3679
subst 3673 3669 425 3678 3680
+ 465 504
+ 451 601
= 3682 3683
spec 2626 400 2627
spec 3684 3654 3685
subst 3668 3670 3615 3681 3686
refl 3664
law 3688
subst 3667 3663 3615 3687 3689
+ 465 482
+ 449 601
= 3691 3692
spec 2626 398 2627
spec 3693 3655 3694
subst 3662 3664 3616 3690 3695
+ 443 439
+ 404 3697
+ 472 463
+ 465 3699
= 3700 601
= 3699 1
+ 403 422
+ 400 3703
+ 398 3704
+ 405 3705
+ 452 533
+ 451 3707
+ 449 3708
+ 466 3709
= 3710 1
+ 405 3704
+ 398 3712
+ 466 3708
+ 449 3714
= 3715 482
= 3714 1
+ 405 3703
+ 400 3718
+ 466 3707
+ 451 3720
= 3721 504
+ 466 547
+ 452 603
= 3723 3724
spec 2664 403 2665
spec 3725 422 3726
refl 3719
law 3728
subst 3722 3718 3654 3727 3729
+ 466 504
+ 451 603
= 3731 3732
spec 2664 400 2665
spec 3733 3703 3734
subst 3717 3719 3655 3730 3735
refl 3713
law 3737
subst 3716 3712 3655 3736 3738
+ 466 482
+ 449 603
= 3740 3741
spec 2664 398 2665
spec 3742 3704 3743
subst 3711 3713 3656 3739 3744
+ 442 439
+ 405 3746
+ 471 463
+ 466 3748
= 3749 603
= 3748 1
+ 407 419
+ 406 3752
+ 403 3753
+ 400 3754
+ 398 3755
+ 408 3756
+ 412 530
+ 454 3758
+ 452 3759
+ 451 3760
+ 449 3761
+ 413 3762
= 3763 1
+ 408 3755
+ 398 3765
+ 413 3761
+ 449 3767
= 3768 482
= 3767 1
+ 408 3754
+ 400 3771
+ 413 3760
+ 451 3773
= 3774 504
= 3773 1
+ 408 3753
+ 403 3777
+ 413 3759
+ 452 3779
= 3780 547
= 3779 1
+ 408 3752
+ 406 3783
+ 413 3758
+ 454 3785
= 3786 605
+ 413 680
+ 412 767
= 3788 3789
spec 2493 407 2494
spec 3790 419 3791
refl 3784
law 3793
subst 3787 3783 421 3792 3794
+ 413 605
+ 454 767
= 3796 3797
spec 2493 406 2494
spec 3798 3752 3799
subst 3782 3784 422 3795 3800
refl 3778
law 3802
subst 3781 3777 422 3801 3803
+ 413 547
+ 452 767
= 3805 3806
spec 2493 403 2494
spec 3807 3753 3808
subst 3776 3778 3703 3804 3809
refl 3772
law 3811
subst 3775 3771 3703 3810 3812
+ 413 504
+ 451 767
= 3814 3815
spec 2493 400 2494
spec 3816 3754 3817
subst 3770 3772 3704 3813 3818
refl 3766
law 3820
subst 3769 3765 3704 3819 3821
+ 413 482
+ 449 767
= 3823 3824
spec 2493 398 2494
spec 3825 3755 3826
subst 3764 3766 3705 3822 3827
+ 441 439
+ 408 3829
+ 470 463
+ 413 3831
= 3832 767
= 3831 1
+ 407 418
+ 406 3835
+ 403 3836
+ 400 3837
+ 398 3838
+ 409 3839
+ 412 529
+ 454 3841
+ 452 3842
+ 451 3843
+ 449 3844
+ 414 3845
= 3846 1
+ 409 3838
+ 398 3848
+ 414 3844
+ 449 3850
= 3851 482
= 3850 1
+ 409 3837
+ 400 3854
+ 414 3843
+ 451 3856
= 3857 504
= 3856 1
+ 409 3836
+ 403 3860
+ 414 3842
+ 452 3862
= 3863 547
= 3862 1
+ 409 3835
+ 406 3866
+ 414 3841
+ 454 3868
= 3869 605
+ 414 680
+ 412 769
= 3871 3872
spec 2301 407 2302
spec 3873 418 3874
refl 3867
law 3876
subst 3870 3866 3752 3875 3877
+ 414 605
+ 454 769
= 3879 3880
spec 2301 406 2302
spec 3881 3835 3882
subst 3865 3867 3753 3878 3883
refl 3861
law 3885
subst 3864 3860 3753 3884 3886
+ 414 547
+ 452 769
= 3888 3889
spec 2301 403 2302
spec 3890 3836 3891
subst 3859 3861 3754 3887 3892
refl 3855
law 3894
subst 3858 3854 3754 3893 3895
+ 414 504
+ 451 769
= 3897 3898
spec 2301 400 2302
spec 3899 3837 3900
subst 3853 3855 3755 3896 3901
refl 3849
law 3903
subst 3852 3848 3755 3902 3904
+ 414 482
+ 449 769
= 3906 3907
spec 2301 398 2302
spec 3908 3838 3909
subst 3847 3849 3756 3905 3910
+ 440 439
+ 409 3912
+ 469 463
+ 414 3914
= 3915 769
= 3914 1
+ 410 416
+ 407 3918
+ 406 3919
+ 403 3920
+ 400 3921
+ 398 3922
+ 411 3923
+ 399 527
+ 412 3925
+ 454 3926
+ 452 3927
+ 451 3928
+ 449 3929
+ 467 3930
= 3931 1
+ 411 3922
+ 398 3933
+ 467 3929
+ 449 3935
= 3936 482
= 3935 1
+ 411 3921
+ 400 3939
+ 467 3928
+ 451 3941
= 3942 504
= 3941 1
+ 411 3920
+ 403 3945
+ 467 3927
+ 452 3947
= 3948 547
= 3947 1
+ 411 3919
+ 406 3951
+ 467 3926
+ 454 3953
= 3954 605
= 3953 1
+ 411 3918
+ 407 3957
+ 467 3925
+ 412 3959
= 3960 680
+ 467 771
+ 399 885
= 3962 3963
spec 2561 410 2562
spec 3964 416 3965
refl 3958
law 3967
subst 3961 3957 418 3966 3968
+ 467 680
+ 412 885
= 3970 3971
spec 2561 407 2562
spec 3972 3918 3973
subst 3956 3958 3835 3969 3974
refl 3952
law 3976
subst 3955 3951 3835 3975 3977
+ 467 605
+ 454 885
= 3979 3980
spec 2561 406 2562
spec 3981 3919 3982
subst 3950 3952 3836 3978 3983
refl 3946
law 3985
subst 3949 3945 3836 3984 3986
+ 467 547
+ 452 885
= 3988 3989
spec 2561 403 2562
spec 3990 3920 3991
subst 3944 3946 3837 3987 3992
refl 3940
law 3994
subst 3943 3939 3837 3993 3995
+ 467 504
+ 451 885
= 3997 3998
spec 2561 400 2562
spec 3999 3921 4000
subst 3938 3940 3838 3996 4001
refl 3934
law 4003
subst 3937 3933 3838 4002 4004
+ 467 482
+ 449 885
= 4006 4007
spec 2561 398 2562
spec 4008 3922 4009
subst 3932 3934 3839 4005 4010
+ 414 439
+ 411 4012
+ 468 463
+ 467 4014
= 4015 885
= 4014 1
+ 414 438
+ 398 4018
+ 468 462
+ 449 4020
= 4021 482
= 4020 1
+ 414 437
+ 400 4024
+ 468 461
+ 451 4026
= 4027 504
= 4026 1
+ 414 436
+ 403 4030
+ 468 460
+ 452 4032
= 4033 547
= 4032 1
+ 414 435
+ 406 4036
+ 468 459
+ 454 4038
= 4039 605
= 4038 1
+ 414 434
+ 407 4042
+ 468 458
+ 412 4044
= 4045 680
= 4044 1
+ 414 433
+ 410 4048
+ 468 457
+ 399 4050
= 4051 771
= 4050 1
+ 414 413
+ 412 4054
+ 468 456
+ 455 4056
= 4057 684
spec 2377 413 2378
refl 4055
law 4060
subst 4058 4054 415 4059 4061
+ 468 684
+ 455 2298
= 4063 4064
spec 2391 412 2392
spec 4065 413 4066
subst 4053 4055 416 4062 4067
refl 4049
law 4069
subst 4052 4048 416 4068 4070
+ 468 771
+ 399 2298
= 4072 4073
spec 2391 410 2392
spec 4074 433 4075
subst 4047 4049 3918 4071 4076
refl 4043
law 4078
subst 4046 4042 3918 4077 4079
+ 468 680
+ 412 2298
= 4081 4082
spec 2391 407 2392
spec 4083 434 4084
subst 4041 4043 3919 4080 4085
refl 4037
law 4087
subst 4040 4036 3919 4086 4088
+ 468 605
+ 454 2298
= 4090 4091
spec 2391 406 2392
spec 4092 435 4093
subst 4035 4037 3920 4089 4094
refl 4031
law 4096
subst 4034 4030 3920 4095 4097
+ 468 547
+ 452 2298
= 4099 4100
spec 2391 403 2392
spec 4101 436 4102
subst 4029 4031 3921 4098 4103
refl 4025
law 4105
subst 4028 4024 3921 4104 4106
+ 468 504
+ 451 2298
= 4108 4109
spec 2391 400 2392
spec 4110 437 4111
subst 4023 4025 3922 4107 4112
refl 4019
law 4114
subst 4022 4018 3922 4113 4115
+ 468 482
+ 449 2298
= 4117 4118
spec 2391 398 2392
spec 4119 438 4120
subst 4017 4019 3923 4116 4121
refl 4013
law 4123
subst 4016 4012 3923 4122 4124
+ 469 1
+ 467 2298
= 4126 4127
+ 2085 1
= 4129 2557
all 4130
spec 23 411 198
spec 4131 414 4132
spec 4128 439 4133
subst 3917 4013 3924 4125 4134
subst 3917 3924 3839 4011 4135
refl 3913
law 4137
subst 3916 3912 3839 4136 4138
+ 470 1
+ 414 4126
= 4140 4141
spec 2440 440 2441
spec 4142 439 4143
subst 3834 3913 3840 4139 4144
subst 3834 3840 3756 3911 4145
refl 3830
law 4147
subst 3833 3829 3756 4146 4148
+ 471 1
+ 413 4140
= 4150 4151
spec 2592 441 2593
spec 4152 439 4153
subst 3751 3830 3757 4149 4154
subst 3751 3757 3705 3828 4155
refl 3747
law 4157
subst 3750 3746 3705 4156 4158
+ 472 1
+ 466 4150
= 4160 4161
+ 2157 1
= 4163 2660
all 4164
spec 23 405 198
spec 4165 442 4166
spec 4162 439 4167
subst 3702 3747 3706 4159 4168
subst 3702 3706 3656 3745 4169
refl 3698
law 4171
subst 3701 3697 3656 4170 4172
+ 473 1
+ 465 4160
= 4174 4175
spec 2677 443 2678
spec 4176 439 4177
subst 3653 3698 3657 4173 4178
subst 3653 3657 3616 3696 4179
refl 3649
law 4181
subst 3652 3648 3616 4180 4182
+ 474 1
+ 464 4174
= 4184 4185
+ 2207 1
= 4187 3631
all 4188
spec 23 402 198
spec 4189 444 4190
spec 4186 439 4191
subst 3614 3649 3617 4183 4192
subst 3614 3617 428 3647 4193
refl 3610
law 4195
subst 3613 3609 428 4194 4196
+ 406 4184
= 1174 4198
+ 2231 1
+ 454 8
= 4200 4201
all 4202
spec 23 396 198
spec 4203 445 4204
spec 4199 439 4205
subst 3608 3610 429 4197 4206
+ 446 316
+ 475 379
= 4209 1174
= 379 1
+ 439 0
add0 439
law 4213
+ 439 315
+ 463 378
= 4216 1153
= 378 1
* 446 0
mul0 446
law 4220
= 378 1180
refl 315
law 4223
subst 4222 180 446 2909 4224
subst 4218 4219 0 4221 4225
refl 4215
law 4227
subst 4217 315 0 4226 4228
+ 1 378
= 379 4230
= 368 1
* 439 51
* 463 51
= 4234 1
* 398 51
* 438 51
+ 4236 4237
* 449 51
* 462 51
+ 4239 4240
= 4241 1
+ 398 4237
+ 449 4240
= 4244 482
= 4240 1
* 400 51
* 437 51
+ 4247 4248
* 451 51
* 461 51
+ 4250 4251
= 4252 1
+ 400 4248
+ 451 4251
= 4255 504
= 4251 1
* 403 51
* 436 51
+ 4258 4259
* 452 51
* 460 51
+ 4261 4262
= 4263 1
+ 403 4259
+ 452 4262
= 4266 547
= 4262 1
* 435 51
+ 1996 4269
* 454 51
* 459 51
+ 4271 4272
= 4273 1
+ 406 4269
+ 454 4272
= 4276 605
= 4272 1
* 407 51
* 434 51
+ 4279 4280
* 412 51
* 458 51
+ 4282 4283
= 4284 1
+ 407 4280
+ 412 4283
= 4287 680
= 4283 1
* 410 51
* 433 51
+ 4290 4291
* 399 51
* 457 51
+ 4293 4294
= 4295 1
+ 410 4291
+ 399 4294
= 4298 771
= 4294 1
+ 4282 2040
* 455 51
* 456 51
+ 4302 4303
= 4304 1
+ 412 2040
+ 455 4303
= 4307 684
spec 53 413 198
refl 4306
law 4310
subst 4308 2040 413 4309 4311
+ 1 4303
= 4304 4313
spec 53 412 198
refl 4301
law 4316
subst 4314 4282 412 4315 4317
subst 4305 4306 433 4312 4318
* 457 1
* 455 1
+ 4321 2134
= 4320 4322
* 1066 1
* 889 1
+ 4325 56
= 4324 4326
all 4327
spec 77 412 198
spec 4328 413 4329
spec 4323 51 4330
subst 4300 4301 433 4319 4331
refl 4297
law 4333
subst 4299 4291 433 4332 4334
+ 1 4294
= 4295 4336
spec 53 410 198
refl 4292
law 4339
subst 4337 4290 410 4338 4340
subst 4296 4297 434 4335 4341
* 458 1
+ 1585 4320
= 4343 4344
* 1081 1
+ 1646 56
= 4346 4347
all 4348
spec 77 410 198
spec 4349 433 4350
spec 4345 51 4351
subst 4289 4292 434 4342 4352
refl 4286
law 4354
subst 4288 4280 434 4353 4355
+ 1 4283
= 4284 4357
spec 53 407 198
refl 4281
law 4360
subst 4358 4279 407 4359 4361
subst 4285 4286 435 4356 4362
* 459 1
* 412 1
+ 4365 4343
= 4364 4366
* 1096 1
+ 4321 56
= 4368 4369
all 4370
spec 77 407 198
spec 4371 434 4372
spec 4367 51 4373
subst 4278 4281 435 4363 4374
refl 4275
law 4376
subst 4277 4269 435 4375 4377
+ 1 4272
= 4273 4379
spec 53 406 198
refl 4270
law 4382
subst 4380 1996 406 4381 4383
subst 4274 4275 436 4378 4384
* 460 1
+ 2233 4364
= 4386 4387
* 1111 1
* 609 1
+ 4390 56
= 4389 4391
all 4392
spec 77 406 198
spec 4393 435 4394
spec 4388 51 4395
subst 4268 4270 436 4385 4396
refl 4265
law 4398
subst 4267 4259 436 4397 4399
+ 1 4262
= 4263 4401
spec 53 403 198
refl 4260
law 4404
subst 4402 4258 403 4403 4405
subst 4264 4265 437 4400 4406
* 461 1
* 452 1
+ 4409 4386
= 4408 4410
* 1126 1
* 550 1
+ 4413 56
= 4412 4414
all 4415
spec 77 403 198
spec 4416 436 4417
spec 4411 51 4418
subst 4257 4260 437 4407 4419
refl 4254
law 4421
subst 4256 4248 437 4420 4422
+ 1 4251
= 4252 4424
spec 53 400 198
refl 4249
law 4427
subst 4425 4247 400 4426 4428
subst 4253 4254 438 4423 4429
* 462 1
* 451 1
+ 4432 4408
= 4431 4433
* 1141 1
* 508 1
+ 4436 56
= 4435 4437
all 4438
spec 77 400 198
spec 4439 437 4440
spec 4434 51 4441
subst 4246 4249 438 4430 4442
refl 4243
law 4444
subst 4245 4237 438 4443 4445
+ 1 4240
= 4241 4447
spec 53 398 198
refl 4238
law 4450
subst 4448 4236 398 4449 4451
subst 4242 4243 439 4446 4452
* 463 1
* 449 1
+ 4455 4431
= 4454 4456
* 1156 1
* 486 1
+ 4459 56
= 4458 4460
all 4461
spec 77 398 198
spec 4462 438 4463
spec 4457 51 4464
subst 4235 4238 439 4453 4465
= 368 52
refl 314
law 4468
subst 4467 191 439 1979 4469
subst 4232 4233 439 4466 4470
refl 316
law 4472
subst 4231 314 439 4471 4473
subst 4211 4215 4212 4229 4474
subst 4211 4212 439 4214 4475
refl 4208
law 4477
subst 4210 316 439 4476 4478
+ 1 379
= 380 4480
= 325 1
+ 405 440
+ 402 4483
+ 408 409
+ 404 4485
+ 396 4486
+ 4484 4487
+ 466 469
+ 464 4489
+ 465 415
+ 406 4491
+ 4490 4492
= 4493 1
+ 396 444
+ 402 4495
+ 464 480
+ 406 545
= 4497 4498
spec 3635 396 3636
spec 4499 444 4500
+ 4483 4487
+ 402 4502
+ 4489 4492
+ 464 4504
= 4505 545
= 4504 1
+ 404 442
+ 396 4508
+ 405 4509
+ 465 471
+ 406 4511
+ 466 4512
= 4513 1
+ 405 4508
+ 396 4515
+ 466 4511
+ 406 4517
= 4518 480
+ 466 601
= 4520 2673
spec 2664 404 2665
spec 4521 442 4522
refl 4516
law 4524
subst 4519 4515 444 4523 4525
spec 2659 4508 2666
subst 4514 4516 4495 4526 4527
+ 440 4487
+ 405 4529
+ 469 4492
+ 466 4531
= 4532 603
= 4531 1
+ 408 2243
+ 404 4535
+ 396 4536
+ 411 4537
+ 413 2250
+ 465 4539
+ 406 4540
+ 467 4541
= 4542 1
+ 411 4536
+ 396 4544
+ 467 4540
+ 406 4546
= 4547 480
= 4546 1
+ 411 4535
+ 404 4550
+ 467 4539
+ 465 4552
= 4553 601
= 4552 1
+ 411 2243
+ 408 4556
+ 467 2250
+ 413 4558
= 4559 767
+ 467 769
+ 414 885
= 4561 4562
spec 2561 409 2562
spec 4563 414 4564
refl 4557
law 4566
subst 4560 4556 441 4565 4567
+ 467 767
= 4569 2588
spec 2561 408 2562
spec 4570 2243 4571
subst 4555 4557 442 4568 4572
refl 4551
law 4574
subst 4554 4550 442 4573 4575
spec 2556 4535 2563
subst 4549 4551 4508 4576 4577
refl 4545
law 4579
subst 4548 4544 4508 4578 4580
spec 2580 4536 2581
subst 4543 4545 4509 4581 4582
+ 414 4487
+ 411 4584
+ 468 4492
+ 467 4586
= 4587 885
= 4586 1
+ 414 4486
+ 396 4590
+ 468 4491
+ 406 4592
= 4593 480
= 4592 1
+ 414 4485
+ 404 4596
+ 468 415
+ 465 4598
= 4599 601
= 4598 1
+ 408 2888
+ 468 414
+ 413 4603
= 4604 767
refl 4602
law 4606
subst 4605 2888 2243 2889 4607
spec 2385 409 2393
subst 4601 4602 4535 4608 4609
refl 4597
law 4611
subst 4600 4596 4535 4610 4612
spec 2410 4485 2411
subst 4595 4597 4536 4613 4614
refl 4591
law 4616
subst 4594 4590 4536 4615 4617
spec 2428 4486 2429
subst 4589 4591 4537 4618 4619
refl 4585
law 4621
subst 4588 4584 4537 4620 4622
spec 4128 4487 4133
subst 4534 4585 4538 4623 4624
subst 4534 4538 4509 4583 4625
refl 4530
law 4627
subst 4533 4529 4509 4626 4628
+ 4489 1
+ 466 4126
= 4630 4631
spec 4165 440 4166
spec 4632 4487 4633
subst 4507 4530 4510 4629 4634
subst 4507 4510 4495 4528 4635
refl 4503
law 4637
subst 4506 4502 4495 4636 4638
+ 4490 1
+ 464 4630
= 4640 4641
spec 4189 4483 4190
spec 4642 4487 4643
subst 4494 4503 4496 4639 4644
subst 4494 4496 446 4501 4645
+ 4484 258
+ 4490 324
= 4648 4640
= 324 1
* 3348 17
* 3352 125
= 4652 1
* 1595 17
* 3347 17
+ 4654 4655
* 3351 125
+ 3366 4657
= 4658 1
+ 396 4655
+ 406 4657
= 4661 480
= 4657 1
* 1597 17
* 3346 17
+ 4664 4665
* 1773 125
* 3350 125
+ 4667 4668
= 4669 1
+ 404 4665
+ 465 4668
= 4672 601
= 4668 1
+ 166 161
+ 181 159
= 4676 1
+ 408 161
+ 413 159
= 4679 767
refl 4678
law 4681
subst 4680 161 409 2893 4682
= 4676 2897
refl 4675
law 4685
subst 4684 166 408 2865 4686
subst 4677 4678 4485 4683 4687
spec 3394 17 3401
subst 4674 4675 4485 4688 4689
refl 4671
law 4691
subst 4673 4665 4485 4690 4692
+ 1 4668
= 4669 4694
= 4667 1
* 5 171
* 17 333
= 4698 67
refl 4697
law 4700
subst 4699 171 397 1734 4701
spec 3418 17 3419
subst 4696 4697 404 4702 4703
refl 4666
law 4705
subst 4695 4664 404 4704 4706
subst 4670 4671 4486 4693 4707
spec 3428 17 3437
subst 4663 4666 4486 4708 4709
refl 4660
law 4711
subst 4662 4655 4486 4710 4712
+ 1 4657
= 4658 4714
= 3366 1
* 1 175
= 3410 56
refl 4717
law 4719
subst 4718 175 395 1889 4720
spec 3454 17 3455
subst 4716 4717 396 4721 4722
refl 4656
law 4724
subst 4715 4654 396 4723 4725
subst 4659 4660 4487 4713 4726
spec 3464 17 3471
subst 4653 4656 4487 4727 4728
* 3348 257
* 3352 255
= 4731 3462
refl 4730
law 4733
subst 4732 257 17 3221 4734
= 324 273
refl 258
law 4737
subst 4736 252 3348 3589 4738
subst 4650 4730 4651 4735 4739
subst 4650 4651 4487 4729 4740
refl 4647
law 4742
subst 4649 258 4487 4741 4743
+ 1 324
= 325 4745
= 272 1
* 3094 125
* 3098 163
= 4749 1
* 1613 125
* 3093 125
+ 4751 4752
* 1660 163
* 3097 163
+ 4754 4755
= 4756 1
+ 402 4752
+ 464 4755
= 4759 545
= 4755 1
* 1820 125
* 3092 125
+ 4762 4763
* 397 163
* 3096 163
+ 4765 4766
= 4767 1
+ 405 4763
+ 466 4766
= 4770 603
= 4766 1
+ 164 159
+ 371 369
= 4774 1
+ 411 159
+ 467 369
= 4777 885
refl 4776
law 4779
subst 4778 159 414 2899 4780
+ 1 369
= 4774 4782
refl 4773
law 4784
subst 4783 164 411 2871 4785
subst 4775 4776 440 4781 4786
spec 3139 125 3146
subst 4772 4773 440 4787 4788
refl 4769
law 4790
subst 4771 4763 440 4789 4791
+ 1 4766
= 4767 4793
= 4765 1
* 5 169
* 17 362
= 4797 67
refl 4796
law 4799
subst 4798 169 399 1740 4800
spec 3161 125 3162
subst 4795 4796 405 4801 4802
refl 4764
law 4804
subst 4794 4762 405 4803 4805
subst 4768 4769 4483 4792 4806
spec 3171 125 3178
subst 4761 4764 4483 4807 4808
refl 4758
law 4810
subst 4760 4752 4483 4809 4811
+ 1 4755
= 4756 4813
= 4754 1
* 1 174
* 5 359
= 4817 56
refl 4816
law 4819
subst 4818 174 401 1895 4820
spec 3195 125 3196
subst 4815 4816 402 4821 4822
refl 4753
law 4824
subst 4814 4751 402 4823 4825
subst 4757 4758 4484 4812 4826
spec 3205 125 3214
subst 4750 4753 4484 4827 4828
* 3094 255
* 3098 266
= 4831 3203
refl 4830
law 4833
subst 4832 255 125 3478 4834
= 272 275
refl 256
law 4837
subst 4836 248 3094 3334 4838
subst 4747 4830 4748 4835 4839
subst 4747 4748 4484 4829 4840
refl 259
law 4842
subst 4746 256 4484 4841 4843
subst 4482 4647 4488 4744 4844
subst 4482 4488 446 4646 4845
refl 318
law 4847
subst 4481 259 446 4846 4848
subst 381 4208 3606 4479 4849
subst 381 3606 429 4207 4850
subst 381 429 382 3605 4851
subst 381 382 319 394 4852
mp 320 354 4853
intro 4854
+ 52 386
+ 368 1180
= 4856 4857
= 1 377
subst 4859 180 191 198 2906
+ 314 312
refl 4861
law 4862
subst 4858 191 180 4860 4863
mp 317 4855 4864
mp 263 310 4865
mp 253 254 4866
intro 4867
mp 243 244 4868
intro 4869
mp 232 198 4870
intro 4871
gen 4872
mp 194 198 4873
intro 4874
dne 4875
mp 216 198 4876
intro 4877
gen 4878
mp 197 198 4879
intro 4880
dne 4881
intro 4882
intro 4883
gen 4884
gen 4885
gen 4886
gen 4887
gen 4888
gen 4889
gen 4890
gen 4891
intro 4892
+ 163 1
= 4894 125
imp 4895 86
all 4896
imp 4897 86
imp 4898 86
= 126 163
imp 4900 86
all 4901
imp 4902 86
= 17 125
imp 4904 86
+ 145 144
+ 148 147
= 4906 4907
spec 111 1 198
mp 105 4909 198
+ 163 106
= 4911 165
* 125 106
+ 407 411
+ 4913 4914
+ 131 4914
= 4915 4916
= 4913 131
* 163 106
= 4919 4913
= 163 125
imp 4920 4921
* 165 106
= 4923 132
= 165 5
imp 4924 4925
all 4926
spec 140 125 198
spec 4927 17 4928
spec 4922 1 4929
* 163 6
+ 4931 1
* 125 6
+ 4933 1
= 4932 4934
= 4931 4933
imp 4935 4936
* 165 95
+ 4938 1
= 4939 8
= 4938 5
imp 4940 4941
all 4942
spec 40 4913 198
spec 4943 131 4944
spec 4937 4914 4945
mp 4917 4946 198
mp 4918 4930 4947
intro 4948
+ 412 467
+ 4931 4950
= 4951 1
* 125 4911
+ 407 4953
+ 165 6
* 163 4955
+ 412 4956
= 4957 1
* 17 4911
+ 411 4959
* 125 4955
+ 467 4961
= 4962 1
+ 17 4914
+ 145 4964
+ 4933 4950
= 1 4966
= 4966 1
+ 145 17
+ 4969 4914
+ 144 125
+ 4971 1
+ 144 126
= 4972 4973
+ 407 5
+ 4975 1
+ 407 8
= 4976 4977
all 4978
spec 23 145 198
spec 4979 17 4980
spec 4974 4914 4981
+ 1 4950
= 4966 4983
= 4933 1
+ 51 1
* 17 4986
+ 51 5
* 125 4988
= 4989 1
+ 17 145
+ 1 125
= 126 4992
spec 15 17 198
spec 4993 145 4994
* 17 51
+ 4996 67
* 125 51
+ 4998 1670
= 4999 1
+ 17 67
+ 125 1670
= 5002 126
refl 5001
law 5004
subst 5003 67 145 1676 5005
+ 1 1670
= 4999 5007
spec 53 17 198
refl 4997
law 5010
subst 5008 4996 17 5009 5011
subst 5000 5001 4991 5006 5012
* 125 4986
+ 4998 1609
= 5014 5015
* 163 8
+ 1611 1603
= 5017 5018
all 5019
spec 71 17 198
spec 5020 51 5021
spec 5016 1 5022
subst 4990 4997 4991 5013 5023
subst 4990 4991 4969 4995 5024
= 4933 1609
= 6 1
+ 1 51
spec 15 1 198
spec 14 51 5029
+ 5 51
= 1 5031
= 5031 1
+ 1 0
s 5034
+ 5 0
s 5036
= 5037 106
add0 1
law 5039
refl 5035
law 5041
subst 5038 5034 1 5040 5042
addS 1 0
law 5044
subst 5033 5035 106 5043 5045
refl 5028
law 5047
subst 5032 5028 106 5046 5048
subst 5027 5028 4986 5030 5049
refl 131
law 5051
subst 5026 106 4986 5050 5052
subst 4985 4987 4969 5025 5053
refl 4916
law 5055
subst 4984 131 4969 5054 5056
subst 4968 4970 4965 4982 5057
subst 4967 4916 4965 5058 5056
+ 17 407
+ 145 5060
+ 411 5061
+ 125 412
+ 144 5063
+ 467 5064
= 5065 1
+ 411 5060
+ 145 5067
+ 467 5063
+ 144 5069
+ 144 1
= 5070 5071
= 5069 1
+ 411 407
+ 17 5074
+ 467 412
+ 125 5076
= 5077 126
spec 2548 407 2549
refl 5075
law 5080
subst 5078 5074 4914 5079 5081
+ 467 126
+ 125 885
= 5083 5084
spec 2561 17 2562
spec 5085 407 5086
subst 5073 5075 4964 5082 5087
refl 5068
law 5089
subst 5072 5067 4964 5088 5090
+ 467 5071
+ 144 885
= 5092 5093
spec 2561 145 2562
spec 5094 5060 5095
subst 5066 5068 4965 5091 5096
= 4962 885
= 4961 1
+ 1 163
+ 51 5100
* 17 5101
+ 5 165
+ 51 5103
* 125 5104
= 5105 1
+ 145 407
+ 17 5107
+ 125 5071
= 5109 4973
+ 163 8
+ 5 4894
= 5111 5112
all 5113
spec 34 17 198
spec 5114 145 5115
spec 5110 407 5116
* 17 5100
+ 4996 5118
* 125 5103
+ 4998 5120
= 5121 1
+ 17 5118
+ 125 5120
= 5124 126
= 5120 1
+ 67 407
+ 1670 412
+ 1 412
= 5128 5129
refl 5127
law 5131
subst 5130 67 145 1676 5132
* 125 8
+ 1670 1609
= 5134 5135
spec 5020 1 5021
spec 5136 163 5137
subst 5126 5127 5107 5133 5138
refl 5123
law 5140
subst 5125 5118 5107 5139 5141
+ 1 5120
= 5121 5143
refl 5119
law 5145
subst 5144 4996 17 5009 5146
subst 5122 5123 5108 5142 5147
spec 5016 5100 5022
subst 5106 5119 5108 5148 5149
subst 5106 5108 5061 5117 5150
= 4961 1609
= 4955 1
+ 163 4986
+ 165 4988
= 5155 1
+ 51 4894
+ 165 5
+ 51 5158
= 5159 4986
spec 3289 1 3290
refl 5157
law 5162
subst 5160 4894 5100 5161 5163
+ 165 4986
+ 51 3287
= 5165 5166
spec 3302 51 3303
spec 5167 1 5168
subst 5156 5157 5101 5164 5169
= 4955 3287
refl 4911
law 5172
subst 5171 106 4986 5050 5173
subst 5153 5154 5101 5170 5174
refl 4959
law 5176
subst 5152 4911 5101 5175 5177
subst 5099 5102 5061 5151 5178
refl 4960
law 5180
subst 5098 4959 5061 5179 5181
subst 4963 5062 4965 5097 5182
subst 4963 4965 4916 5059 5183
+ 412 1603
+ 467 1609
= 5185 5186
= 1 4955
subst 5188 4911 165 198 5173
subst 5187 165 4911 5189 198
subst 4958 4960 4916 5184 5190
+ 125 411
+ 407 5192
+ 147 5193
= 1 4957
+ 147 5192
+ 407 5196
+ 1601 1
+ 412 5198
+ 1601 680
= 5199 5200
spec 687 147 688
spec 5201 5192 5202
= 4957 680
= 4956 1
* 125 5101
* 163 5104
= 5207 1
+ 147 411
+ 125 5209
+ 163 5198
+ 1601 4894
= 5211 5212
+ 165 8
+ 5 3287
= 5214 5215
all 5216
spec 34 125 198
spec 5217 147 5218
spec 5213 411 5219
* 125 5100
+ 4998 5221
* 163 51
* 163 5103
+ 5223 5224
= 5225 1
+ 125 5221
+ 163 5224
= 5228 4894
= 5224 1
+ 1609 411
+ 1611 467
= 5232 2547
refl 5231
law 5234
subst 5233 1609 147 1618 5235
* 165 8
+ 1626 1921
= 5237 5238
all 5239
spec 71 125 198
spec 5240 1 5241
spec 5019 163 5242
subst 5230 5231 5209 5236 5243
refl 5227
law 5245
subst 5229 5221 5209 5244 5246
+ 1 5224
= 5225 5248
spec 53 125 198
refl 5222
law 5251
subst 5249 4998 125 5250 5252
subst 5226 5227 5210 5247 5253
* 163 4986
+ 5223 1603
= 5255 5256
spec 5240 51 5241
spec 5257 5100 5258
subst 5208 5222 5210 5254 5259
subst 5208 5210 5196 5220 5260
= 4956 1603
refl 4953
law 5263
subst 5262 4911 5101 5175 5264
subst 5205 5206 5196 5261 5265
refl 4954
law 5267
subst 5204 4953 5196 5266 5268
subst 4958 5197 5194 5203 5269
subst 5195 4954 5194 5270 5268
+ 147 125
+ 5272 4914
+ 1601 163
+ 5274 4950
= 5275 1
+ 125 4914
+ 147 5277
+ 163 4950
+ 1601 5279
= 5280 5198
+ 163 680
+ 412 4894
= 5282 5283
spec 5217 407 5218
spec 5284 411 5285
refl 5278
law 5287
subst 5281 5277 5193 5286 5288
+ 5274 1
= 5290 5212
+ 408 5
+ 5292 1
+ 408 8
= 5293 5294
all 5295
spec 23 147 198
spec 5296 125 5297
spec 5291 4914 5298
subst 5276 5278 5194 5289 5299
= 4951 4983
= 4931 1
* 163 4988
= 5303 1
+ 125 147
= 4894 5100
spec 15 125 198
spec 5306 147 5307
+ 5223 1611
= 5309 1
+ 125 1609
+ 163 1611
= 5312 4894
refl 5311
law 5314
subst 5313 1609 147 1618 5315
+ 1 1611
= 5309 5317
refl 5015
law 5319
subst 5318 4998 125 5250 5320
subst 5310 5311 5305 5316 5321
spec 5257 1 5258
subst 5304 5015 5305 5322 5323
subst 5304 5305 5272 5308 5324
= 4931 1603
refl 4913
law 5327
subst 5326 106 4986 5050 5328
subst 5302 5014 5272 5325 5329
refl 4915
law 5331
subst 5301 4913 5272 5330 5332
subst 4952 5273 5194 5300 5333
subst 4952 5194 4954 5271 5334
subst 4952 4954 4916 5191 5335
mp 4917 4949 5336
intro 5337
= 3287 160
= 1 6
= 1 17
refl 5
law 5342
subst 5341 5 106 198 5343
refl 106
law 5345
subst 5340 106 5 5344 5346
subst 5339 5 106 5347 198
mp 4912 5338 5348
mp 142 198 5349
intro 5350
gen 5351
mp 109 4910 5352
intro 5353
dne 5354
intro 5355
= 125 163
= 163 1
= 163 4894
= 1 5
refl 1
law 5361
subst 5360 1 0 198 5362
= 1 266
refl 255
law 5365
subst 5364 255 125 3478 5366
subst 5359 0 1 5363 5367
subst 5358 126 163 198 5368
mp 5357 198 5369
intro 5370
mp 105 5356 5371
mp 37 198 5372
intro 5373
gen 5374
mp 4902 198 5375
intro 5376
dne 5377
intro 5378
+ 144 407
= 5380 1
+ 407 144
= 5382 1
+ 1825 1601
= 1 5384
+ 1825 1
+ 1 1825
= 5386 5387
spec 15 148 198
spec 5388 147 5389
refl 4907
law 5391
subst 5385 4907 149 5390 5392
subst 5383 149 4907 5393 198
= 1 5382
+ 407 1
+ 1 407
= 5396 5397
spec 15 144 198
spec 5398 145 5399
refl 146
law 5401
subst 5395 146 4906 5400 5402
subst 5381 146 4907 5394 5403
mp 4908 5379 5404
intro 5405
= 1 125
refl 17
law 5408
subst 5407 17 125 198 5409
mp 142 198 5410
intro 5411
mp 4905 5406 5412
intro 5413
= 3287 5
imp 5415 86
all 5416
imp 5417 86
imp 5418 86
= 8 165
imp 5420 86
all 5421
imp 5422 86
imp 5419 5423
spec 119 125 198
spec 5424 17 5425
mp 4899 5426 198
mp 4903 5414 5427
mp 151 198 5428
intro 5429
+ 165 106
= 5431 163
+ 412 408
+ 131 5433
+ 4913 5433
= 5434 5435
= 131 4913
= 4913 4919
imp 5438 5357
= 4919 132
= 163 5
imp 5440 5441
all 5442
spec 140 17 198
spec 5443 125 5444
spec 5439 1 5445
= 4934 4932
= 4933 4931
imp 5447 5448
* 163 95
+ 5450 1
= 5451 8
= 5450 5
imp 5452 5453
all 5454
spec 40 131 198
spec 5455 4913 5456
spec 5449 5433 5457
mp 5436 5458 198
mp 5437 5446 5459
subst 5407 17 125 5460 5409
intro 5461
+ 455 413
+ 4933 5463
= 5464 1
* 17 5431
+ 412 5466
+ 160 6
* 125 5468
+ 455 5469
= 5470 1
* 125 5431
+ 408 5472
* 163 5468
+ 413 5474
= 5475 1
+ 408 5063
+ 147 5477
+ 4931 5463
= 1 5479
= 5479 1
+ 408 412
+ 5272 5482
+ 413 455
+ 5274 5484
= 5485 1
+ 125 5482
+ 147 5487
+ 163 5484
+ 1601 5489
= 5490 5198
+ 163 767
+ 413 4894
= 5492 5493
spec 5217 408 5218
spec 5494 412 5495
refl 5488
law 5497
subst 5491 5487 5477 5496 5498
spec 5291 5482 5298
subst 5486 5488 5478 5499 5500
+ 5272 5433
+ 5274 5463
= 5503 5290
spec 1466 408 1467
refl 5502
law 5506
subst 5504 5433 5482 5505 5507
+ 1 5463
= 5479 5509
refl 5435
law 5511
subst 5510 4913 5272 5330 5512
subst 5481 5502 5483 5508 5513
subst 5481 5483 5478 5501 5514
subst 5480 5435 5478 5515 5512
+ 147 5063
+ 408 5517
+ 413 5198
+ 1601 767
= 5519 5520
spec 2493 147 2494
spec 5521 5063 5522
= 5475 767
= 5474 1
+ 51 3288
* 125 5526
+ 5 160
+ 51 5528
* 163 5529
= 5530 1
+ 147 412
+ 125 5532
spec 5213 412 5219
* 125 3288
+ 4998 5535
* 163 5528
+ 5223 5537
= 5538 1
+ 125 5535
+ 163 5537
= 5541 4894
= 5537 1
+ 1609 412
+ 1611 455
= 5545 1465
refl 5544
law 5547
subst 5546 1609 147 1618 5548
spec 5019 165 5242
subst 5543 5544 5532 5549 5550
refl 5540
law 5552
subst 5542 5535 5532 5551 5553
+ 1 5537
= 5538 5555
refl 5536
law 5557
subst 5556 4998 125 5250 5558
subst 5539 5540 5533 5554 5559
spec 5257 3288 5258
subst 5531 5536 5533 5560 5561
subst 5531 5533 5517 5534 5562
= 5474 1603
= 5468 1
+ 160 4988
= 5566 1
+ 51 3140
= 5568 4986
spec 3545 1 3546
refl 5166
law 5571
subst 5569 3287 3288 5570 5572
+ 160 4986
+ 51 3299
= 5574 5575
spec 3557 51 3558
spec 5576 1 5577
subst 5567 5166 5526 5573 5578
= 5468 3299
refl 5431
law 5581
subst 5580 106 4986 5050 5582
subst 5565 5165 5526 5579 5583
refl 5472
law 5585
subst 5564 5431 5526 5584 5586
subst 5525 5527 5517 5563 5587
refl 5473
law 5589
subst 5524 5472 5517 5588 5590
subst 5476 5518 5478 5523 5591
subst 5476 5478 5435 5516 5592
+ 455 1609
+ 413 1603
= 5594 5595
= 1 5468
subst 5597 5431 163 198 5582
subst 5596 163 5431 5598 198
subst 5471 5473 5435 5593 5599
+ 17 5482
+ 145 5601
= 1 5470
+ 17 408
+ 145 5604
+ 412 5605
+ 125 413
+ 144 5607
+ 455 5608
= 5609 1
+ 412 5604
+ 145 5611
+ 455 5607
+ 144 5613
= 5614 5071
= 5613 1
+ 17 5433
+ 125 5463
= 5618 126
refl 5617
law 5620
subst 5619 5433 5482 5505 5621
+ 455 126
+ 125 684
= 5623 5624
spec 894 17 895
spec 5625 408 5626
subst 5616 5617 5601 5622 5627
refl 5612
law 5629
subst 5615 5611 5601 5628 5630
+ 455 5071
+ 144 684
= 5632 5633
spec 894 145 895
spec 5634 5604 5635
subst 5610 5612 5602 5631 5636
= 5470 684
= 5469 1
* 17 5526
* 125 5529
= 5641 1
+ 145 408
+ 17 5643
spec 5110 408 5116
* 17 3288
+ 4996 5646
* 125 5528
+ 4998 5648
= 5649 1
+ 17 5646
+ 125 5648
= 5652 126
= 5648 1
+ 67 408
+ 1670 413
+ 1 413
= 5656 5657
refl 5655
law 5659
subst 5658 67 145 1676 5660
spec 5136 165 5137
subst 5654 5655 5643 5661 5662
refl 5651
law 5664
subst 5653 5646 5643 5663 5665
+ 1 5648
= 5649 5667
refl 5647
law 5669
subst 5668 4996 17 5009 5670
subst 5650 5651 5644 5666 5671
spec 5016 3288 5022
subst 5642 5647 5644 5672 5673
subst 5642 5644 5605 5645 5674
= 5469 1609
refl 5466
law 5677
subst 5676 5431 5526 5584 5678
subst 5639 5640 5605 5675 5679
refl 5467
law 5681
subst 5638 5466 5605 5680 5682
subst 5471 5606 5602 5637 5683
subst 5603 5467 5602 5684 5682
+ 4969 5482
spec 4974 5482 4981
+ 4969 5433
+ 4971 5463
= 5689 4972
refl 5688
law 5691
subst 5690 5433 5482 5505 5692
= 5464 5509
refl 5434
law 5695
subst 5694 131 4969 5054 5696
subst 5465 5688 5686 5693 5697
subst 5465 5686 5602 5687 5698
subst 5465 5602 5467 5685 5699
subst 5465 5467 5435 5600 5700
mp 5436 5462 5701
intro 5702
= 3299 165
subst 5704 5 106 5347 198
mp 5432 5703 5705
mp 142 198 5706
intro 5707
gen 5708
mp 109 4910 5709
intro 5710
dne 5711
intro 5712
= 165 1
= 165 3287
= 1 282
add0 163
law 5717
refl 266
law 5719
subst 5716 266 163 5718 5720
subst 5715 0 1 5363 5721
subst 5714 4894 125 198 5722
mp 4921 198 5723
intro 5724
mp 105 5713 5725
mp 37 198 5726
intro 5727
gen 5728
mp 4897 198 5729
intro 5730
dne 5731
mp 151 198 5732
intro 5733
mp 4899 5430 5734
intro 5735
dne 5736
intro 5737
intro 5738
gen 5739
gen 5740
gen 5741
gen 5742
mp 157 4893 5743
intro 5744
imp 130 86
= 132 131
= 25 125
imp 5748 86
all 5749
imp 5750 86
imp 5437 4904
imp 4903 5752
= 4894 17
imp 5754 86
all 5755
imp 5756 86
= 4913 132
= 125 5
imp 5758 5759
imp 5757 5760
all 5761
spec 137 5 198
spec 5762 17 5763
spec 5753 1 5764
= 4894 5
imp 5766 86
all 5767
imp 5768 86
imp 5769 86
= 8 163
imp 5771 86
all 5772
imp 5773 86
imp 5770 5774
spec 119 17 198
spec 5775 5 5776
mp 5746 5777 198
mp 5751 5765 5778
= 1 4933
subst 5780 131 132 198 5052
mp 5747 5779 5781
subst 5341 5 17 5782 5343
mp 37 198 5783
intro 5784
imp 4918 142
imp 4898 5786
= 3287 17
imp 5788 86
all 5789
imp 5790 86
imp 5791 5442
all 5792
spec 137 17 198
spec 5793 5 5794
spec 5787 1 5795
mp 130 5796 198
mp 133 5797 198
mp 37 198 5798
intro 5799
mp 5746 5785 5800
intro 5801
dne 5802
intro 5803
gen 5804
gen 5805
gen 5806
mp 141 5745 5807
intro 5808
* 1 6
= 5810 0
subst 5358 126 17 198 5368
intro 5812
+ 61 1
= 5814 0
+ 148 1
= 5816 0
imp 5817 104
spec 123 61 198
spec 5818 1 5819
+ 148 5
= 5821 1
* 5 95
= 1 5823
mulS 1 5
law 5825
refl 5810
law 5827
subst 5824 5810 5814 5826 5828
subst 5822 5810 0 198 5829
mp 5815 5820 5830
mp 104 5813 5831
intro 5832
+ 4933 5810
+ 4933 0
= 5834 5835
+ 1 5823
= 5837 5034
= 5823 0
imp 5838 5839
s 125
* 17 5841
+ 1 5842
= 5843 13
= 5842 5
imp 5844 5845
all 5846
spec 46 5810 198
spec 5847 0 5848
spec 5840 4933 5849
+ 5450 5823
= 5851 1
* 126 6
+ 163 5
* 5854 95
= 5855 1
* 17 6
* 125 95
= 5858 1
+ 5450 0
= 1 5860
add0 4933
law 5862
refl 5835
law 5864
subst 5861 5835 4933 5863 5865
= 1 5450
refl 4933
law 5868
subst 5867 4933 5857 198 5869
subst 5859 4933 5835 5866 5870
* 1 95
= 5855 5872
refl 5853
law 5874
subst 5873 126 17 198 5875
subst 5856 5857 5835 5871 5876
+ 61 4971
+ 1 5878
= 1 5855
* 4992 4988
+ 5 163
+ 51 17
* 5882 5883
= 5884 1
+ 1 61
+ 5886 4971
+ 5 148
+ 5888 1
+ 5 5816
= 5889 5890
spec 23 1 198
spec 22 61 5892
spec 5891 4971 5893
* 1 4988
+ 5895 4989
* 5 5883
* 163 5883
+ 5897 5898
= 5899 1
+ 5886 4989
+ 5888 5898
= 5902 5889
= 5898 1
+ 125 144
spec 5306 144 5307
+ 5223 185
= 5907 1
+ 163 185
= 5909 4894
refl 5002
law 5911
subst 5910 1670 144 1787 5912
+ 1 185
= 5907 5914
refl 4999
law 5916
subst 5915 4998 125 5250 5917
subst 5908 5002 5905 5913 5918
spec 5257 5 5258
subst 5904 4999 5905 5919 5920
subst 5904 5905 4971 5906 5921
refl 5901
law 5923
subst 5903 4989 4971 5922 5924
+ 1 5898
= 5899 5926
= 5897 1
+ 52 61
* 5 51
+ 5930 148
+ 1 148
= 5931 5932
spec 53 1 198
refl 5929
law 5935
subst 5933 52 1 5934 5936
* 5 4986
+ 5930 56
= 5938 5939
spec 71 1 198
spec 70 51 5941
spec 5940 5 5942
subst 5928 5929 5886 5937 5943
refl 5896
law 5945
subst 5927 5895 5886 5944 5946
subst 5900 5901 5887 5925 5947
* 5882 1
+ 56 1603
= 5949 5950
spec 77 1 198
spec 76 125 5952
spec 5951 4988 5953
subst 5885 5896 5887 5948 5954
subst 5885 5887 5879 5894 5955
* 4992 6
* 5882 95
= 5958 5949
= 95 1
= 25 42
spec 15 5 198
spec 5961 51 5962
+ 17 51
= 1 5964
= 5964 1
s 257
= 5967 106
add0 5
law 5969
refl 5037
law 5971
subst 5968 5036 5 5970 5972
addS 5 0
law 5974
subst 5966 5037 6 5973 5975
refl 5031
law 5977
subst 5965 5031 6 5976 5978
subst 5960 5031 4988 5963 5979
refl 5957
law 5981
subst 5959 6 4988 5980 5982
spec 5306 1 5307
subst 5873 126 4992 5984 5875
subst 5856 5957 5881 5983 5985
subst 5856 5881 5879 5956 5986
subst 5880 5853 5879 5987 5875
+ 4971 5886
+ 407 163
+ 5990 5888
= 5991 1
+ 61 125
+ 1 5993
+ 144 5994
+ 148 163
+ 5 5996
+ 407 5997
= 5998 1
+ 144 5993
+ 1 6000
+ 407 5996
+ 5 6002
= 6003 8
+ 407 5816
+ 148 5396
= 6005 6006
+ 412 8
+ 5 680
= 6008 6009
all 6010
spec 34 144 198
spec 6011 61 6012
spec 6007 125 6013
refl 6001
law 6015
subst 6004 6000 5878 6014 6016
+ 5 5396
= 4977 6018
spec 6011 1 6012
spec 6019 5993 6020
subst 5999 6001 5879 6017 6021
+ 125 5886
+ 144 6023
+ 163 5888
+ 407 6025
= 6026 5396
= 6025 1
+ 125 61
+ 1 6029
+ 163 148
+ 5 6031
= 6032 8
spec 5306 61 5307
refl 6030
law 6035
subst 6033 6029 5993 6034 6036
spec 5217 1 5218
spec 5113 61 6038
subst 6028 6030 5994 6037 6039
refl 6024
law 6041
subst 6027 6023 5994 6040 6042
+ 5990 1
+ 407 4894
= 6044 6045
+ 412 5
+ 6047 1
= 6048 6008
all 6049
spec 23 144 198
spec 6050 125 6051
spec 6046 5886 6052
subst 5992 6024 5995 6043 6053
subst 5992 5995 5879 6022 6054
+ 4971 5810
+ 5990 5823
= 6057 6044
= 5823 1
= 5823 56
subst 6060 6 4988 5980 5828
subst 6059 5895 5886 5944 6061
refl 6056
law 6063
subst 6058 5810 5886 6062 6064
= 5851 5837
= 5450 1
= 5450 1603
subst 6068 6 4988 5980 5869
subst 6067 4989 4971 5922 6069
refl 5834
law 6071
subst 6066 4933 4971 6070 6072
subst 5852 6056 5989 6065 6073
subst 5852 5989 5879 6055 6074
subst 5852 5879 5853 5988 6075
subst 5852 5853 5835 5877 6076
mp 5836 5850 6077
mp 5811 5833 6078
mp 142 198 6079
intro 6080
gen 6081
mp 129 198 6082
intro 6083
dne 6084
intro 6085
intro 6086
gen 6087
gen 6088
gen 6089
mp 138 5809 6090
intro 6091
+ 5 106
= 6093 0
= 106 0
imp 6094 6095
imp 122 6096
all 6097
= 5034 0
= 0 0
imp 6099 6100
ind 122
refl 0
law 6103
intro 6104
mp 6101 6102 6105
= 9 0
nz 8
law 6108
s 18
= 6110 1
+ 17 6
= 1 6112
addS 5 1
law 6114
refl 6093
law 6116
subst 6113 6093 9 6115 6117
subst 6111 6093 0 198 6118
mp 6107 6109 6119
intro 6120
dne 6121
intro 6122
intro 6123
gen 6124
mp 6098 6106 6125
gen 6126
mp 124 6092 6127
intro 6128
= 96 5
imp 6130 86
all 6131
imp 6132 86
imp 6133 86
= 8 95
imp 6135 86
all 6136
imp 6137 86
imp 6134 6138
all 6139
imp 119 6140
all 6141
imp 89 86
imp 121 86
all 6144
imp 6145 86
imp 6143 6146
all 6147
ind 119
spec 89 1 198
mp 89 198 6150
intro 6151
dne 6152
intro 6153
gen 6154
mp 6148 6149 6155
= 25 5841
imp 6157 86
all 6158
imp 6159 86
s 163
= 8 6161
imp 6162 86
all 6163
imp 6164 86
= 8 125
imp 6166 86
all 6167
imp 6168 86
spec 102 1 198
spec 101 17 6170
= 126 5
imp 6172 86
all 6173
imp 6174 86
imp 6175 86
spec 5775 1 198
+ 5841 1
= 6178 17
imp 6179 86
all 6180
imp 6181 86
+ 6161 1
= 6183 5
imp 6184 86
all 6185
imp 6186 86
= 6183 6
imp 6188 86
all 6189
imp 6190 86
imp 5769 6191
spec 102 17 198
spec 6192 1 6193
mp 6175 6194 198
subst 6187 106 5 5344 6195
mp 6182 198 6196
intro 6197
mp 6176 6177 6198
mp 6169 6171 6199
subst 6165 106 5 5344 6200
mp 6160 198 6201
intro 6202
gen 6203
mp 109 4910 6204
intro 6205
dne 6206
mp 6138 198 6207
intro 6208
= 8 5841
imp 6210 86
all 6211
imp 6212 86
spec 89 6 198
subst 6213 0 1 5363 6214
mp 6138 198 6215
intro 6216
mp 105 6209 6217
intro 6218
dne 6219
intro 6220
gen 6221
intro 6222
gen 6223
mp 6142 6156 6224
mp 120 6129 6225
intro 6226
imp 6095 86
= 6 106
imp 6229 86
all 6230
imp 6231 86
imp 6228 6232
imp 111 6233
all 6234
imp 6100 86
= 0 106
imp 6237 86
all 6238
imp 6239 86
imp 6236 6240
ind 111
mp 6100 198 6104
intro 6243
dne 6244
intro 6245
mp 6241 6242 6246
= 106 106
spec 6230 1 198
mp 6248 6249 5346
intro 6250
intro 6251
intro 6252
gen 6253
mp 6235 6247 6254
mp 112 6227 6255
intro 6256
= 6178 95
imp 6258 86
all 6259
imp 6260 86
spec 6259 1 198
+ 5841 5
= 6263 106
+ 125 5
= 1 6265
refl 25
law 6267
subst 6266 25 5 198 6268
subst 5341 5 25 6269 5343
= 6263 1
+ 51 42
s 25
s 6265
= 1 6274
= 6274 1
+ 42 51
+ 5 125
+ 6278 51
= 6279 1
+ 1 5883
+ 5 4986
+ 51 8
= 6282 6283
spec 34 1 198
spec 33 51 6285
spec 6284 17 6286
+ 1 5964
+ 125 51
+ 5 6289
= 6290 8
spec 4993 51 4994
refl 6288
law 6293
subst 6291 5964 5883 6292 6294
+ 6278 1
+ 5 126
= 6296 6297
spec 22 17 5892
spec 6298 51 6299
subst 6280 6288 6281 6295 6300
subst 6280 6281 6272 6287 6301
s 42
= 1 6279
+ 42 0
s 6305
+ 6278 0
s 6307
= 6308 106
add0 42
law 6310
refl 6306
law 6312
subst 6309 6305 42 6311 6313
addS 42 0
law 6315
subst 6280 6306 6303 6314 6316
refl 6277
law 6318
subst 6304 6277 6303 6317 6319
= 6274 106
spec 4993 1 4994
refl 6273
law 6323
subst 6321 25 42 6322 6324
subst 6276 6303 6277 6320 6325
subst 6276 6277 6272 6302 6326
subst 6275 6273 6272 6327 6324
+ 5883 1
+ 51 125
+ 6330 5
= 6331 1
+ 51 25
+ 51 6265
= 6334 4986
refl 6333
law 6336
subst 6335 25 42 6322 6337
+ 6330 1
+ 51 126
= 6339 6340
+ 4988 1
= 6342 6283
all 6343
spec 23 51 198
spec 6344 17 6345
spec 6341 1 6346
subst 6332 6333 6272 6338 6347
= 6263 13
= 5841 1
= 1 6289
= 6289 1
s 255
= 6353 106
refl 5967
law 6355
subst 6354 257 17 3221 6356
addS 17 0
law 6358
subst 6352 5967 95 6357 6359
refl 5964
law 6361
subst 6351 5964 95 6360 6362
subst 6350 5964 5883 6292 6363
refl 96
law 6365
subst 6349 95 5883 6364 6366
subst 6271 6329 6272 6348 6367
subst 6271 6272 6273 6328 6368
subst 6264 25 5 6270 6369
mp 97 6262 6370
intro 6371
mp 6261 198 6372
intro 6373
gen 6374
mp 93 198 6375
intro 6376
dne 6377
intro 6378
gen 6379
gen 6380
mp 103 6257 6381
intro 6382
spec 87 1 198
spec 3 1 198
mp 3 6384 6385
intro 6386
gen 6387
mp 90 6383 6388
intro 6389
* 66 106
* 17 132
= 6391 6392
imp 81 6393
all 6394
* 56 0
* 5 1180
= 6396 6397
ind 81
* 66 0
= 6400 1
= 0 1
* 5 0
* 17 0
= 6404 67
= 1 6403
mul0 1
law 6407
refl 1180
law 6409
subst 6406 1180 0 6408 6410
refl 6403
law 6412
subst 6405 0 1180 6411 6413
= 1 6404
mul0 5
law 6416
subst 6415 6403 0 6417 6413
subst 6402 6403 6397 6414 6418
mul0 56
law 6420
subst 6401 0 6397 6419 6421
mp 6398 6399 6422
* 1832 6
= 6424 1
+ 79 66
* 1832 5
+ 6427 1832
= 6428 1
+ 80 66
* 125 66
+ 6431 1832
= 6432 1
+ 56 5
* 17 6434
+ 66 17
* 125 6436
= 6437 1609
= 1 5857
mulS 5 1
law 6440
refl 132
law 6442
subst 6439 132 6434 6441 6443
refl 6435
law 6445
subst 6438 6434 132 6444 6446
= 1 6437
+ 66 1
* 125 6449
+ 6431 1609
= 6450 6451
spec 5020 56 5021
spec 6452 5 6453
subst 6448 6435 6430 6454 6446
subst 6433 6435 6392 6447 6455
+ 1 1832
= 6428 6457
refl 6426
law 6459
subst 6458 79 80 198 6460
subst 6429 6430 6392 6456 6461
mulS 66 1
law 6463
subst 6425 6426 6392 6462 6464
intro 6465
gen 6466
mp 6395 6423 6467
gen 6468
gen 6469
mp 84 6390 6470
intro 6471
+ 125 17
* 6473 5
= 6474 1
* 1 18
* 5 6473
= 6477 1
+ 145 61
+ 144 148
= 6480 1
+ 67 61
+ 1670 148
+ 1670 1
= 6483 6484
spec 63 1 198
spec 62 5 6486
refl 6482
law 6488
subst 6485 61 56 6487 6489
= 6480 5932
spec 62 17 6486
refl 6479
law 6493
subst 6491 145 67 6492 6494
subst 6481 6482 74 6490 6495
* 5 126
+ 144 56
= 6497 6498
spec 70 17 5941
spec 6499 5 6500
subst 6478 6479 74 6496 6501
* 6473 1
* 1 6473
= 6503 6504
spec 63 18 198
spec 6505 1 6506
subst 6475 6476 74 6502 6507
gen 6508
gen 6509
gen 6510
mp 78 6472 6511
intro 6512
* 17 6093
+ 66 131
= 6514 6515
imp 69 6516
all 6517
* 5 5034
+ 56 6403
= 6519 6520
ind 69
* 17 5036
= 6523 1
= 66 1
+ 56 0
+ 66 0
= 6527 6449
refl 6526
law 6529
subst 6528 0 6403 6418 6530
= 1 6527
add0 56
law 6533
subst 6532 6526 56 6534 6530
subst 6525 6526 6520 6531 6535
= 6523 67
refl 6519
law 6538
subst 6537 5034 1 5040 6539
subst 6524 56 6520 6536 6540
mp 6521 6522 6541
* 125 6112
= 6543 1
* 17 9
* 125 6110
= 6546 1
+ 65 17
* 125 18
+ 6549 125
= 6550 1
+ 68 17
+ 1832 1670
+ 6553 125
= 6554 1
+ 67 17
+ 66 6556
+ 1670 125
+ 1832 6558
+ 1832 1
= 6559 6560
mulS 17 1
law 6562
subst 5780 131 6556 6563 5052
refl 6557
law 6565
subst 6561 6556 131 6564 6566
+ 6553 1
+ 1832 6484
= 6568 6569
+ 164 5
+ 6571 1
+ 164 8
= 6572 6573
all 6574
spec 23 66 198
spec 6575 67 6576
spec 6570 17 6577
subst 6555 6557 6515 6567 6578
= 6550 4992
refl 6548
law 6581
subst 6580 65 68 198 6582
subst 6551 6552 6515 6579 6583
mulS 17 8
law 6585
subst 6547 6548 6515 6584 6586
= 6543 1609
refl 6514
law 6589
subst 6588 6093 9 6115 6590
subst 6544 6545 6515 6587 6591
intro 6592
gen 6593
mp 6518 6542 6594
gen 6595
gen 6596
mp 72 6513 6597
intro 6598
* 106 5
= 132 6600
imp 62 6601
all 6602
= 1180 48
ind 62
= 6403 1
* 0 5
= 1 6607
spec 49 1 198
refl 48
law 6610
subst 6608 48 0 6609 6611
subst 6606 0 48 6612 6408
mp 6604 6605 6613
= 5857 1
= 6436 1
+ 61 5
* 6 17
= 1 6618
spec 59 1 198
spec 58 5 6620
refl 6600
law 6622
subst 6619 6600 6617 6621 6623
= 6436 42
refl 6434
law 6626
subst 6625 56 61 198 6627
subst 6616 6617 6600 6624 6628
subst 6615 6434 6600 6629 6441
intro 6630
gen 6631
mp 6603 6614 6632
gen 6633
mp 64 6599 6634
intro 6635
* 6 106
+ 132 106
= 6637 6638
imp 58 6639
all 6640
* 106 0
+ 1180 0
= 6642 6643
ind 58
* 6 0
= 6646 1
+ 6403 0
= 1 6648
add0 1180
law 6650
refl 6643
law 6652
subst 6649 6643 1180 6651 6653
subst 6402 1180 6643 6654 6411
mul0 106
law 6656
subst 6647 0 6643 6655 6657
mp 6644 6645 6658
* 95 6
= 6660 1
+ 55 6
* 95 5
+ 6663 95
= 6664 1
+ 57 6
+ 66 5
+ 6667 95
= 6668 1
+ 57 5
s 6670
+ 6667 17
s 6672
= 6673 1
+ 6434 1
s 6675
+ 6436 5
s 6677
= 6678 1
+ 6434 106
+ 6436 6
+ 1 6
= 6681 6682
refl 6680
law 6684
subst 6683 6434 132 6444 6685
= 1 6681
addS 6434 1
law 6688
subst 6687 6680 6676 6689 6685
subst 6679 6680 6638 6686 6690
= 6673 106
+ 6667 1
+ 6449 5
= 6693 6694
+ 1832 5
+ 6696 1
+ 6560 5
= 6697 6698
all 6699
spec 29 56 198
spec 6700 1 6701
spec 6695 5 6702
refl 6671
law 6704
subst 6692 6670 6675 6703 6705
subst 6674 6676 6638 6691 6706
addS 57 5
law 6708
subst 6669 6671 6638 6707 6709
+ 1 95
= 6664 6711
refl 6662
law 6713
subst 6712 55 57 198 6714
subst 6665 6666 6638 6710 6715
mulS 6 1
law 6717
subst 6661 6662 6638 6716 6718
intro 6719
gen 6720
mp 6641 6659 6721
gen 6722
mp 60 6636 6723
intro 6724
= 5930 1
+ 1180 1
+ 6403 5
= 6728 1
= 6728 13
refl 6727
law 6731
subst 6730 1180 0 6408 6732
subst 6729 2 1 6385 6733
mulS 1 0
law 6735
subst 6726 6727 1 6734 6736
gen 6737
mp 54 6725 6738
intro 6739
* 0 106
= 6741 0
imp 49 6742
all 6743
* 0 0
= 6745 0
ind 49
mul0 0
law 6748
mp 6746 6747 6749
* 0 6
= 6751 1
+ 48 0
+ 6607 0
= 6754 1
add0 48
law 6756
subst 6755 48 0 198 6757
mulS 0 1
law 6759
subst 6752 6753 0 6758 6760
intro 6761
gen 6762
mp 6744 6750 6763
mp 50 6740 6764
intro 6765
= 126 25
imp 6767 142
= 4894 8
imp 6769 5441
all 6770
spec 40 17 198
spec 6771 5 6772
spec 6768 1 6773
= 6265 1
= 6278 1
spec 14 5 5029
subst 6776 13 8 6777 198
subst 6775 42 8 6778 6322
mp 36 6774 6779
intro 6780
gen 6781
gen 6782
gen 6783
mp 47 6766 6784
intro 6785
+ 17 106
= 6787 6093
imp 6788 37
imp 38 6789
all 6790
= 5036 5034
imp 6792 151
ind 38
= 17 1
= 257 1
subst 6796 5034 1 5040 198
= 1 257
refl 5036
law 6799
subst 6798 5036 5 5970 6800
subst 6795 5036 1 6797 6801
intro 6802
mp 6793 6794 6803
= 6273 9
inj 25 8
law 6806
+ 125 6
= 6808 1
subst 6809 6093 9 6115 198
= 1 6808
addS 17 1
law 6812
refl 6787
law 6814
subst 6811 6787 6273 6813 6815
subst 6276 6787 9 6810 6816
mp 6805 6807 6817
mp 36 198 6818
intro 6819
intro 6820
gen 6821
mp 6791 6804 6822
gen 6823
gen 6824
mp 41 6786 6825
intro 6826
+ 125 18
= 6828 1
+ 6473 5
= 6830 1
+ 5 17
+ 6832 1
+ 17 125
+ 6834 1
+ 17 126
= 6835 6836
+ 6265 1
+ 125 8
= 6838 6839
all 6840
spec 23 5 198
spec 6841 17 6842
spec 6837 1 6843
= 6830 13
spec 4993 5 4994
refl 19
law 6847
subst 6845 18 6832 6846 6848
subst 6831 6833 31 6844 6849
= 1 6830
+ 6473 1
+ 125 25
= 6852 6853
+ 5854 1
= 6855 5111
all 6856
spec 23 17 198
spec 6857 5 6858
spec 6854 1 6859
subst 6851 19 20 6860 6848
subst 6829 19 31 6850 6861
gen 6862
gen 6863
gen 6864
mp 35 6827 6865
intro 6866
+ 17 13
+ 6265 17
= 1 6869
spec 6857 1 6858
spec 6840 5 6871
refl 26
law 6873
subst 6870 26 6868 6872 6874
= 6828 126
spec 5961 1 5962
refl 20
law 6878
subst 6876 8 13 6877 6879
subst 6829 6868 26 6875 6880
subst 6831 20 26 6881 6860
gen 6882
gen 6883
gen 6884
mp 30 6867 6885
intro 6886
+ 18 106
+ 17 6093
= 6888 6889
imp 21 6890
all 6891
+ 8 0
+ 5 5034
= 6893 6894
ind 21
+ 18 0
= 6897 1
= 18 25
= 1 5036
refl 5034
law 6901
subst 6900 5034 1 5040 6902
refl 8
law 6904
subst 6899 1 5034 6903 6905
add0 8
law 6907
subst 6898 8 6894 6906 6908
mp 6895 6896 6909
+ 6473 6
= 6911 1
s 19
s 6830
= 6914 1
s 20
s 6828
= 6917 1
+ 17 9
+ 125 6110
= 6920 126
refl 6919
law 6922
subst 6921 9 6093 6118 6923
= 1 6920
addS 17 8
law 6926
subst 6925 6919 6916 6927 6923
subst 6918 6919 6889 6924 6928
= 6914 106
refl 6913
law 6931
subst 6930 19 20 198 6932
subst 6915 6916 6889 6929 6933
addS 18 1
law 6935
subst 6912 6913 6889 6934 6936
intro 6937
gen 6938
mp 6892 6910 6939
gen 6940
gen 6941
mp 24 6887 6942
intro 6943
+ 106 5
= 6093 6945
imp 14 6946
all 6947
= 5034 2
ind 14
= 5036 1
+ 0 5
= 1 6952
refl 2
law 6954
subst 6953 2 1 6385 6955
subst 6951 1 2 6956 5040
mp 6949 6950 6957
= 6112 1
s 13
+ 6 17
= 1 6961
spec 11 1 198
spec 10 5 6963
refl 6945
law 6965
subst 6962 6945 6960 6964 6966
= 6110 106
refl 9
law 6969
subst 6968 8 13 198 6970
subst 6111 6960 6945 6967 6971
subst 6959 9 6945 6972 6115
intro 6973
gen 6974
mp 6948 6958 6975
gen 6976
mp 16 6944 6977
intro 6978
+ 6 106
s 6093
= 6980 6981
imp 10 6982
all 6983
+ 106 0
= 6985 5035
ind 10
+ 6 0
= 6988 1
subst 6229 1 5034 6903 5346
add0 106
law 6991
subst 6989 106 5035 6990 6992
mp 6986 6987 6993
+ 95 6
= 6995 1
s 7
+ 95 5
s 6998
= 6999 1
s 9
s 6110
= 7002 106
refl 7001
law 7004
subst 7003 9 6093 6118 7005
= 6999 106
refl 6997
law 7008
subst 7007 7 9 198 7009
subst 7000 7001 6981 7006 7010
addS 6 1
law 7012
subst 6996 6997 6981 7011 7013
intro 7014
gen 7015
mp 6984 6994 7016
gen 7017
mp 12 6979 7018
intro 7019
+ 0 106
= 7021 106
imp 3 7022
all 7023
+ 0 0
= 7025 0
ind 3
add0 0
law 7028
mp 7026 7027 7029
+ 0 6
= 7031 1
s 2
s 6952
= 7034 106
refl 7033
law 7036
subst 7035 2 1 198 7037
addS 0 1
law 7039
subst 7032 7033 106 7038 7040
intro 7041
gen 7042
mp 7024 7030 7043
mp 4 7020 7044"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((n6 + 0) = (n7 + 0)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n2 * n6) + (n3 * n7)) + (((n5 * n6) + (n4 * n7)) + ((((n1 * n6) + (n0 * n7)) * n8) + (((n0 * n6) + (n1 * n7)) * n9)))) = (((n3 * n6) + (n2 * n7)) + (((n4 * n6) + (n5 * n7)) + ((((n0 * n6) + (n1 * n7)) * n8) + (((n1 * n6) + (n0 * n7)) * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((n6 + 0) = (n7 + 0)) → False) → ((∃ n8 : Nat, (∃ n9 : Nat, ((((n2 * n6) + (n3 * n7)) + (((n5 * n6) + (n4 * n7)) + ((((n1 * n6) + (n0 * n7)) * n8) + (((n0 * n6) + (n1 * n7)) * n9)))) = (((n3 * n6) + (n2 * n7)) + (((n4 * n6) + (n5 * n7)) + ((((n0 * n6) + (n1 * n7)) * n8) + (((n1 * n6) + (n0 * n7)) * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))))))))))))) :=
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
