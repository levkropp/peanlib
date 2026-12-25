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
imp 67 50
imp 69 6
imp 68 70
imp 71 6
imp 7 72
all 73
all 74
all 75
all 76
all 77
all 78
all 79
all 80"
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
v n4
v n8
* 160 5
v n9
* 162 1
+ 161 163
+ 159 164
+ 158 165
v n6
v n5
* 162 5
* 160 1
+ 169 170
+ 168 171
+ 167 172
= 166 173
imp 174 86
all 175
imp 176 86
imp 177 86
all 178
imp 179 86
* 158 125
* 167 17
+ 181 182
* 159 125
* 168 17
+ 184 185
* 160 125
* 162 17
+ 187 188
* 189 5
* 162 125
* 160 17
+ 191 192
* 193 1
+ 190 194
+ 186 195
+ 183 196
* 167 125
* 158 17
+ 198 199
* 168 125
* 159 17
+ 201 202
* 193 5
* 189 1
+ 204 205
+ 203 206
+ 200 207
= 197 208
imp 209 86
all 210
imp 211 86
imp 212 86
all 213
imp 214 86
imp 180 215
imp 215 180
hyp
v n10
* 219 1
+ 169 220
+ 168 221
+ 160 222
* 219 5
+ 224 163
+ 167 225
+ 158 226
= 223 227
imp 228 86
all 229
imp 230 86
imp 231 86
all 232
imp 233 86
v n11
* 235 1
+ 224 236
+ 167 237
+ 162 238
* 235 5
+ 240 220
+ 158 241
+ 160 242
= 239 243
imp 244 86
all 245
imp 246 86
imp 247 86
all 248
imp 249 86
+ 188 220
+ 168 251
+ 160 252
* 219 17
+ 254 163
+ 167 255
+ 158 256
= 253 257
imp 258 86
all 259
imp 260 86
spec 248 5 218
spec 259 1 218
+ 125 0
* 166 264
+ 17 0
* 173 266
+ 265 267
* 173 264
* 166 266
+ 269 270
= 268 271
= 264 266
imp 273 86
+ 159 0
= 275 264
imp 276 86
+ 188 224
+ 168 278
+ 160 279
* 280 275
* 1 264
+ 281 282
* 1 275
* 280 264
+ 284 285
= 283 286
= 280 1
imp 287 288
imp 277 289
+ 168 0
= 291 275
imp 292 86
* 5 291
+ 294 284
* 1 291
* 5 275
+ 296 297
= 295 298
imp 299 151
imp 293 300
all 301
+ 167 0
= 303 17
imp 304 86
* 5 303
+ 306 145
* 1 303
+ 308 148
= 307 309
imp 310 151
imp 305 311
all 312
all 313
spec 156 264 218
spec 314 266 315
spec 302 166 316
spec 290 173 317
mp 274 318 218
* 197 51
* 208 0
+ 320 321
* 208 51
* 197 0
+ 323 324
= 322 325
+ 268 325
+ 271 325
= 327 328
+ 254 169
+ 167 330
+ 158 331
* 332 264
+ 281 333
+ 334 1
* 332 275
+ 336 285
+ 337 1
= 335 338
= 334 337
imp 339 340
* 219 125
* 235 17
+ 342 343
+ 167 344
+ 162 345
* 346 291
* 235 125
+ 348 254
+ 158 349
+ 160 350
* 351 275
+ 347 352
+ 353 1
= 354 8
= 353 5
imp 355 356
all 357
spec 40 268 218
spec 358 271 359
spec 341 325 360
mp 329 361 218
intro 362
* 158 159
+ 364 187
* 167 159
+ 366 201
* 219 159
+ 368 191
* 369 17
* 162 159
+ 371 342
* 372 5
+ 370 373
+ 367 374
+ 365 375
* 376 51
* 160 159
+ 378 181
* 168 159
+ 380 198
* 372 17
* 369 5
+ 382 383
+ 381 384
+ 379 385
* 386 0
+ 377 387
+ 334 388
= 389 1
+ 271 322
+ 337 388
= 338 392
* 386 51
* 376 0
+ 394 395
= 1 396
refl 322
law 398
subst 397 322 325 218 399
refl 328
law 401
subst 393 325 322 400 402
* 17 160
* 1 404
* 17 162
* 1 406
* 125 160
* 1 408
* 125 162
* 1 410
* 5 404
* 5 406
* 5 408
* 5 410
* 17 159
* 17 168
* 17 167
* 17 158
* 125 159
* 125 168
* 125 167
* 125 158
+ 422 423
+ 421 424
+ 420 425
+ 419 426
+ 418 427
+ 417 428
+ 416 429
+ 415 430
+ 414 431
+ 413 432
+ 412 433
+ 411 434
+ 409 435
+ 407 436
+ 405 437
+ 337 396
= 1 439
= 439 1
+ 421 422
+ 419 442
+ 416 443
+ 415 444
+ 412 445
+ 409 446
+ 407 447
+ 420 423
+ 418 449
+ 417 450
+ 414 451
+ 413 452
+ 411 453
+ 405 454
+ 448 455
* 125 219
* 5 457
* 159 162
* 5 459
* 17 410
* 159 219
* 17 462
* 159 167
* 159 158
+ 464 465
+ 408 466
+ 421 467
+ 463 468
+ 461 469
+ 460 470
+ 458 471
* 5 462
* 17 457
* 17 459
* 159 168
* 159 160
+ 476 477
+ 423 478
+ 422 479
+ 475 480
+ 474 481
+ 473 482
+ 415 483
+ 472 484
= 485 1
+ 405 436
+ 407 487
+ 415 1
+ 458 489
+ 458 1
+ 415 491
= 490 492
* 159 235
* 17 494
+ 495 8
+ 495 1
+ 5 497
= 496 498
all 499
spec 34 407 218
spec 500 405 501
spec 493 436 502
+ 447 455
+ 407 504
+ 471 484
+ 458 506
= 507 491
= 506 1
+ 405 435
+ 409 510
+ 460 489
+ 460 1
+ 415 513
= 512 514
* 168 219
* 17 516
+ 517 8
+ 517 1
+ 5 519
= 518 520
all 521
spec 34 409 218
spec 522 405 523
spec 515 435 524
+ 446 455
+ 409 526
+ 470 484
+ 460 528
= 529 513
= 528 1
+ 411 433
+ 405 532
+ 412 533
+ 465 477
+ 464 535
+ 476 536
+ 408 537
+ 423 538
+ 422 539
+ 421 540
+ 463 541
+ 475 542
+ 474 543
+ 473 544
+ 415 545
+ 461 546
= 547 1
+ 412 532
+ 405 549
+ 461 545
+ 415 551
= 552 489
+ 473 1
+ 461 554
+ 461 1
+ 473 556
= 555 557
* 125 462
+ 559 8
+ 559 1
+ 5 561
= 560 562
all 563
spec 34 412 218
spec 564 411 565
spec 558 433 566
refl 550
law 568
subst 553 549 435 567 569
+ 461 489
+ 415 556
= 571 572
spec 564 405 565
spec 573 532 574
subst 548 550 510 570 575
+ 445 455
+ 412 577
+ 469 484
+ 461 579
= 580 556
= 579 1
+ 414 430
+ 413 583
+ 411 584
+ 405 585
+ 415 586
+ 475 541
+ 474 588
+ 473 589
+ 415 590
+ 463 591
= 592 1
+ 415 585
+ 405 594
+ 463 590
+ 415 596
= 597 489
= 596 1
+ 415 584
+ 411 600
+ 463 589
+ 473 602
= 603 554
= 602 1
+ 415 583
+ 413 606
+ 463 588
+ 474 608
+ 474 1
= 609 610
+ 475 1
+ 463 612
+ 463 1
+ 475 614
= 613 615
* 168 235
* 125 617
+ 618 8
+ 618 1
+ 5 620
= 619 621
all 622
spec 34 415 218
spec 623 414 624
spec 616 430 625
refl 607
law 627
subst 611 606 432 626 628
+ 463 610
+ 474 614
= 630 631
spec 623 413 624
spec 632 583 633
subst 605 607 433 629 634
refl 601
law 636
subst 604 600 433 635 637
+ 463 554
+ 473 614
= 639 640
spec 623 411 624
spec 641 584 642
subst 599 601 532 638 643
refl 595
law 645
subst 598 594 532 644 646
+ 463 489
+ 415 614
= 648 649
spec 623 405 624
spec 650 585 651
subst 593 595 533 647 652
+ 444 455
+ 415 654
+ 468 484
+ 463 656
= 657 614
= 656 1
+ 414 429
+ 413 660
+ 411 661
+ 405 662
+ 416 663
+ 475 540
+ 474 665
+ 473 666
+ 415 667
+ 421 668
= 669 1
+ 416 662
+ 405 671
+ 421 667
+ 415 673
= 674 489
= 673 1
+ 416 661
+ 411 677
+ 421 666
+ 473 679
= 680 554
= 679 1
+ 416 660
+ 413 683
+ 421 665
+ 474 685
= 686 610
+ 421 612
+ 421 1
+ 475 689
= 688 690
+ 464 8
+ 464 1
+ 5 693
= 692 694
all 695
spec 34 416 218
spec 696 414 697
spec 691 429 698
refl 684
law 700
subst 687 683 583 699 701
+ 421 610
+ 474 689
= 703 704
spec 696 413 697
spec 705 660 706
subst 682 684 584 702 707
refl 678
law 709
subst 681 677 584 708 710
+ 421 554
+ 473 689
= 712 713
spec 696 411 697
spec 714 661 715
subst 676 678 585 711 716
refl 672
law 718
subst 675 671 585 717 719
+ 421 489
+ 415 689
= 721 722
spec 696 405 697
spec 723 662 724
subst 670 672 586 720 725
+ 443 455
+ 416 727
+ 467 484
+ 421 729
= 730 689
= 729 1
+ 418 426
+ 417 733
+ 414 734
+ 413 735
+ 411 736
+ 405 737
+ 419 738
+ 423 537
+ 422 740
+ 475 741
+ 474 742
+ 473 743
+ 415 744
+ 408 745
= 746 1
+ 419 737
+ 405 748
+ 408 744
+ 415 750
= 751 489
= 750 1
+ 419 736
+ 411 754
+ 408 743
+ 473 756
= 757 554
= 756 1
+ 419 735
+ 413 760
+ 408 742
+ 474 762
= 763 610
= 762 1
+ 419 734
+ 414 766
+ 408 741
+ 475 768
= 769 612
= 768 1
+ 419 733
+ 417 772
+ 408 740
+ 422 774
+ 422 1
= 775 776
+ 423 1
+ 408 778
+ 408 1
+ 423 780
= 779 781
+ 459 8
+ 459 1
+ 5 784
= 783 785
all 786
spec 34 419 218
spec 787 418 788
spec 782 426 789
refl 773
law 791
subst 777 772 428 790 792
+ 408 776
+ 422 780
= 794 795
spec 787 417 788
spec 796 733 797
subst 771 773 429 793 798
refl 767
law 800
subst 770 766 429 799 801
+ 408 612
+ 475 780
= 803 804
spec 787 414 788
spec 805 734 806
subst 765 767 660 802 807
refl 761
law 809
subst 764 760 660 808 810
+ 408 610
+ 474 780
= 812 813
spec 787 413 788
spec 814 735 815
subst 759 761 661 811 816
refl 755
law 818
subst 758 754 661 817 819
+ 408 554
+ 473 780
= 821 822
spec 787 411 788
spec 823 736 824
subst 753 755 662 820 825
refl 749
law 827
subst 752 748 662 826 828
+ 408 489
+ 415 780
= 830 831
spec 787 405 788
spec 832 737 833
subst 747 749 663 829 834
+ 442 455
+ 419 836
+ 466 484
+ 408 838
= 839 780
= 838 1
+ 420 424
+ 418 842
+ 417 843
+ 414 844
+ 413 845
+ 411 846
+ 405 847
+ 421 848
+ 476 535
+ 423 850
+ 422 851
+ 475 852
+ 474 853
+ 473 854
+ 415 855
+ 464 856
= 857 1
+ 421 847
+ 405 859
+ 464 855
+ 415 861
= 862 489
= 861 1
+ 421 846
+ 411 865
+ 464 854
+ 473 867
= 868 554
= 867 1
+ 421 845
+ 413 871
+ 464 853
+ 474 873
= 874 610
= 873 1
+ 421 844
+ 414 877
+ 464 852
+ 475 879
= 880 612
= 879 1
+ 421 843
+ 417 883
+ 464 851
+ 422 885
= 886 776
= 885 1
+ 421 842
+ 418 889
+ 464 850
+ 423 891
= 892 778
+ 476 1
+ 464 894
+ 476 693
= 895 896
* 168 158
+ 898 8
+ 898 1
+ 5 900
= 899 901
all 902
spec 34 421 218
spec 903 420 904
spec 897 424 905
refl 890
law 907
subst 893 889 426 906 908
+ 464 778
+ 423 693
= 910 911
spec 903 418 904
spec 912 842 913
subst 888 890 733 909 914
refl 884
law 916
subst 887 883 733 915 917
+ 464 776
+ 422 693
= 919 920
spec 903 417 904
spec 921 843 922
subst 882 884 734 918 923
refl 878
law 925
subst 881 877 734 924 926
+ 464 612
+ 475 693
= 928 929
spec 903 414 904
spec 930 844 931
subst 876 878 735 927 932
refl 872
law 934
subst 875 871 735 933 935
+ 464 610
+ 474 693
= 937 938
spec 903 413 904
spec 939 845 940
subst 870 872 736 936 941
refl 866
law 943
subst 869 865 736 942 944
+ 464 554
+ 473 693
= 946 947
spec 903 411 904
spec 948 846 949
subst 864 866 737 945 950
refl 860
law 952
subst 863 859 737 951 953
+ 464 489
+ 415 693
= 955 956
spec 903 405 904
spec 957 847 958
subst 858 860 738 954 959
+ 422 455
+ 421 961
+ 465 484
+ 464 963
= 964 693
= 963 1
+ 422 454
+ 405 967
+ 465 483
+ 415 969
= 970 489
= 969 1
+ 422 453
+ 411 973
+ 465 482
+ 473 975
= 976 554
= 975 1
+ 422 452
+ 413 979
+ 465 481
+ 474 981
= 982 610
= 981 1
+ 422 451
+ 414 985
+ 465 480
+ 475 987
= 988 612
= 987 1
+ 422 450
+ 417 991
+ 465 479
+ 422 993
= 994 776
= 993 1
+ 422 449
+ 418 997
+ 465 478
+ 423 999
= 1000 778
+ 465 894
+ 465 1
+ 476 1003
= 1002 1004
* 168 160
+ 1006 8
+ 1006 1
+ 5 1008
= 1007 1009
all 1010
spec 34 422 218
spec 1011 420 1012
spec 1005 423 1013
refl 998
law 1015
subst 1001 997 842 1014 1016
+ 465 778
+ 423 1003
= 1018 1019
spec 1011 418 1012
spec 1020 449 1021
subst 996 998 843 1017 1022
refl 992
law 1024
subst 995 991 843 1023 1025
+ 465 776
+ 422 1003
= 1027 1028
spec 1011 417 1012
spec 1029 450 1030
subst 990 992 844 1026 1031
refl 986
law 1033
subst 989 985 844 1032 1034
+ 465 612
+ 475 1003
= 1036 1037
spec 1011 414 1012
spec 1038 451 1039
subst 984 986 845 1035 1040
refl 980
law 1042
subst 983 979 845 1041 1043
+ 465 610
+ 474 1003
= 1045 1046
spec 1011 413 1012
spec 1047 452 1048
subst 978 980 846 1044 1049
refl 974
law 1051
subst 977 973 846 1050 1052
+ 465 554
+ 473 1003
= 1054 1055
spec 1011 411 1012
spec 1056 453 1057
subst 972 974 847 1053 1058
refl 968
law 1060
subst 971 967 847 1059 1061
+ 465 489
+ 415 1003
= 1063 1064
spec 1011 405 1012
spec 1065 454 1066
subst 966 968 848 1062 1067
refl 962
law 1069
subst 965 961 848 1068 1070
+ 466 1
+ 464 1003
= 1072 1073
+ 898 5
+ 1075 1
= 1076 899
all 1077
spec 23 421 218
spec 1078 422 1079
spec 1074 455 1080
subst 841 962 849 1071 1081
subst 841 849 738 960 1082
refl 837
law 1084
subst 840 836 738 1083 1085
+ 467 1
+ 408 1072
= 1087 1088
+ 459 5
+ 1090 1
= 1091 783
all 1092
spec 23 419 218
spec 1093 442 1094
spec 1089 455 1095
subst 732 837 739 1086 1096
subst 732 739 663 835 1097
refl 728
law 1099
subst 731 727 663 1098 1100
+ 468 1
+ 421 1087
= 1102 1103
+ 464 5
+ 1105 1
= 1106 692
all 1107
spec 23 416 218
spec 1108 443 1109
spec 1104 455 1110
subst 659 728 664 1101 1111
subst 659 664 586 726 1112
refl 655
law 1114
subst 658 654 586 1113 1115
+ 469 1
+ 463 1102
= 1117 1118
+ 618 5
+ 1120 1
= 1121 619
all 1122
spec 23 415 218
spec 1123 444 1124
spec 1119 455 1125
subst 582 655 587 1116 1126
subst 582 587 533 653 1127
refl 578
law 1129
subst 581 577 533 1128 1130
+ 470 1
+ 461 1117
= 1132 1133
+ 559 5
+ 1135 1
= 1136 560
all 1137
spec 23 412 218
spec 1138 445 1139
spec 1134 455 1140
subst 531 578 534 1131 1141
subst 531 534 510 576 1142
refl 527
law 1144
subst 530 526 510 1143 1145
+ 471 1
+ 460 1132
= 1147 1148
+ 517 5
+ 1150 1
= 1151 518
all 1152
spec 23 409 218
spec 1153 446 1154
spec 1149 455 1155
subst 509 527 511 1146 1156
subst 509 511 487 525 1157
refl 505
law 1159
subst 508 504 487 1158 1160
+ 472 1
+ 458 1147
= 1162 1163
+ 495 5
+ 1165 1
= 1166 496
all 1167
spec 23 407 218
spec 1168 447 1169
spec 1164 455 1170
subst 486 505 488 1161 1171
subst 486 488 438 503 1172
+ 448 322
+ 472 396
= 1175 1162
= 396 1
+ 455 0
add0 455
law 1179
+ 455 321
+ 484 395
+ 484 1
= 1182 1183
= 395 1
* 448 0
mul0 448
law 1187
* 1 0
= 395 1189
= 376 1
+ 419 422
+ 416 421
+ 415 1193
+ 412 1194
+ 409 1195
+ 407 1196
+ 1192 1197
+ 408 465
+ 421 464
+ 463 1200
+ 461 1201
+ 460 1202
+ 458 1203
+ 1199 1204
= 1205 1
+ 416 442
+ 415 1207
+ 412 1208
+ 409 1209
+ 407 1210
+ 419 1211
+ 421 466
+ 463 1213
+ 461 1214
+ 460 1215
+ 458 1216
+ 408 1217
= 1218 1
+ 419 1210
+ 407 1220
+ 408 1216
+ 458 1222
= 1223 491
= 1222 1
+ 419 1209
+ 409 1226
+ 408 1215
+ 460 1228
= 1229 513
= 1228 1
+ 419 1208
+ 412 1232
+ 408 1214
+ 461 1234
= 1235 556
= 1234 1
+ 419 1207
+ 415 1238
+ 408 1213
+ 463 1240
= 1241 614
+ 408 689
+ 421 780
= 1243 1244
spec 787 416 788
spec 1245 442 1246
refl 1239
law 1248
subst 1242 1238 444 1247 1249
+ 408 614
+ 463 780
= 1251 1252
spec 787 415 788
spec 1253 1207 1254
subst 1237 1239 445 1250 1255
refl 1233
law 1257
subst 1236 1232 445 1256 1258
+ 408 556
+ 461 780
= 1260 1261
spec 787 412 788
spec 1262 1208 1263
subst 1231 1233 446 1259 1264
refl 1227
law 1266
subst 1230 1226 446 1265 1267
+ 408 513
+ 460 780
= 1269 1270
spec 787 409 788
spec 1271 1209 1272
subst 1225 1227 447 1268 1273
refl 1221
law 1275
subst 1224 1220 447 1274 1276
+ 408 491
+ 458 780
= 1278 1279
spec 787 407 788
spec 1280 1210 1281
subst 1219 1221 448 1277 1282
+ 422 1197
+ 419 1284
+ 465 1204
+ 408 1286
= 1287 780
= 1286 1
+ 422 1196
+ 407 1290
+ 465 1203
+ 458 1292
= 1293 491
= 1292 1
+ 422 1195
+ 409 1296
+ 465 1202
+ 460 1298
= 1299 513
= 1298 1
+ 422 1194
+ 412 1302
+ 465 1201
+ 461 1304
= 1305 556
= 1304 1
+ 422 1193
+ 415 1308
+ 465 1200
+ 463 1310
= 1311 614
= 1310 1
+ 422 421
+ 416 1314
+ 465 464
+ 421 1316
= 1317 689
+ 1 465
= 1003 1319
spec 15 422 218
spec 1320 421 1321
refl 1315
law 1323
subst 1318 1314 442 1322 1324
+ 465 689
+ 421 1003
= 1326 1327
spec 1011 416 1012
spec 1328 421 1329
subst 1313 1315 1207 1325 1330
refl 1309
law 1332
subst 1312 1308 1207 1331 1333
+ 465 614
+ 463 1003
= 1335 1336
spec 1011 415 1012
spec 1337 1193 1338
subst 1307 1309 1208 1334 1339
refl 1303
law 1341
subst 1306 1302 1208 1340 1342
+ 465 556
+ 461 1003
= 1344 1345
spec 1011 412 1012
spec 1346 1194 1347
subst 1301 1303 1209 1343 1348
refl 1297
law 1350
subst 1300 1296 1209 1349 1351
+ 465 513
+ 460 1003
= 1353 1354
spec 1011 409 1012
spec 1355 1195 1356
subst 1295 1297 1210 1352 1357
refl 1291
law 1359
subst 1294 1290 1210 1358 1360
+ 465 491
+ 458 1003
= 1362 1363
spec 1011 407 1012
spec 1364 1196 1365
subst 1289 1291 1211 1361 1366
refl 1285
law 1368
subst 1288 1284 1211 1367 1369
+ 1199 1
+ 408 1003
= 1371 1372
spec 1093 422 1094
spec 1373 1197 1374
subst 1206 1285 1212 1370 1375
subst 1206 1212 448 1283 1376
+ 1192 207
+ 1199 375
= 1379 1371
= 375 1
+ 412 415
+ 409 1382
+ 407 1383
+ 1193 1384
+ 461 463
+ 460 1386
+ 458 1387
+ 1200 1388
= 1389 1
+ 415 421
+ 412 1391
+ 409 1392
+ 407 1393
+ 416 1394
+ 463 464
+ 461 1396
+ 460 1397
+ 458 1398
+ 421 1399
= 1400 1
+ 416 1393
+ 407 1402
+ 421 1398
+ 458 1404
= 1405 491
= 1404 1
+ 416 1392
+ 409 1408
+ 421 1397
+ 460 1410
= 1411 513
= 1410 1
+ 416 1391
+ 412 1414
+ 421 1396
+ 461 1416
= 1417 556
+ 421 614
+ 463 689
= 1419 1420
spec 696 415 697
spec 1421 421 1422
refl 1415
law 1424
subst 1418 1414 1194 1423 1425
+ 421 556
+ 461 689
= 1427 1428
spec 696 412 697
spec 1429 1391 1430
subst 1413 1415 1195 1426 1431
refl 1409
law 1433
subst 1412 1408 1195 1432 1434
+ 421 513
+ 460 689
= 1436 1437
spec 696 409 697
spec 1438 1392 1439
subst 1407 1409 1196 1435 1440
refl 1403
law 1442
subst 1406 1402 1196 1441 1443
+ 421 491
+ 458 689
= 1445 1446
spec 696 407 697
spec 1447 1393 1448
subst 1401 1403 1197 1444 1449
+ 421 1384
+ 416 1451
+ 464 1388
+ 421 1453
= 1454 689
= 1453 1
+ 421 1383
+ 407 1457
+ 464 1387
+ 458 1459
= 1460 491
= 1459 1
+ 421 1382
+ 409 1463
+ 464 1386
+ 460 1465
= 1466 513
= 1465 1
+ 421 415
+ 412 1469
+ 464 463
+ 461 1471
= 1472 556
+ 1 464
= 693 1474
spec 15 421 218
spec 1475 415 1476
refl 1470
law 1478
subst 1473 1469 1391 1477 1479
+ 464 556
+ 461 693
= 1481 1482
spec 903 412 904
spec 1483 415 1484
subst 1468 1470 1392 1480 1485
refl 1464
law 1487
subst 1467 1463 1392 1486 1488
+ 464 513
+ 460 693
= 1490 1491
spec 903 409 904
spec 1492 1382 1493
subst 1462 1464 1393 1489 1494
refl 1458
law 1496
subst 1461 1457 1393 1495 1497
+ 464 491
+ 458 693
= 1499 1500
spec 903 407 904
spec 1501 1383 1502
subst 1456 1458 1394 1498 1503
refl 1452
law 1505
subst 1455 1451 1394 1504 1506
+ 1200 1
+ 421 693
= 1508 1509
spec 1108 421 1109
spec 1510 1384 1511
subst 1390 1452 1395 1507 1512
subst 1390 1395 1197 1450 1513
+ 1193 206
+ 1200 374
= 1516 1508
= 374 1
+ 407 409
+ 1382 1519
+ 458 460
+ 1386 1521
= 1522 1
+ 409 415
+ 407 1524
+ 412 1525
+ 460 463
+ 458 1527
+ 461 1528
= 1529 1
+ 412 1524
+ 407 1531
+ 461 1527
+ 458 1533
= 1534 491
+ 461 513
+ 460 556
= 1536 1537
spec 564 409 565
spec 1538 415 1539
refl 1532
law 1541
subst 1535 1531 1383 1540 1542
+ 461 491
+ 458 556
= 1544 1545
spec 564 407 565
spec 1546 1524 1547
subst 1530 1532 1384 1543 1548
+ 415 1519
+ 412 1550
+ 463 1521
+ 461 1552
= 1553 556
= 1552 1
+ 415 409
+ 407 1556
+ 463 460
+ 458 1558
= 1559 491
+ 1 463
= 614 1561
spec 15 415 218
spec 1562 409 1563
refl 1557
law 1565
subst 1560 1556 1524 1564 1566
+ 463 491
+ 458 614
= 1568 1569
spec 623 407 624
spec 1570 409 1571
subst 1555 1557 1525 1567 1572
refl 1551
law 1574
subst 1554 1550 1525 1573 1575
+ 1386 1
+ 461 614
= 1577 1578
spec 1138 415 1139
spec 1579 1519 1580
subst 1523 1551 1526 1576 1581
subst 1523 1526 1384 1549 1582
+ 1382 205
+ 1386 373
= 1585 1577
= 373 1
+ 406 408
* 1588 1
+ 457 459
* 1590 5
= 1591 1
* 406 1
* 408 1
+ 1593 1594
* 457 5
* 459 5
+ 1596 1597
= 1598 1
+ 407 1594
+ 458 1597
= 1601 491
= 1597 1
* 1 160
* 125 1604
* 5 162
* 159 1606
= 1607 1
* 147 160
* 5 159
* 1610 1
* 159 1
* 5 1612
= 1611 1613
spec 83 1 218
spec 82 125 1615
spec 1614 160 1616
* 125 1
* 1618 160
* 159 5
* 1620 162
* 1 162
= 1621 1622
* 1 159
= 1612 1624
spec 63 125 218
spec 1625 1 1626
refl 1619
law 1628
subst 1623 1618 147 1627 1629
= 1 1621
* 1620 1
* 159 56
= 1632 1633
* 168 5
* 1635 1
* 168 56
= 1636 1637
all 1638
spec 83 125 218
spec 1639 1 1640
spec 1634 160 1641
subst 1631 1619 1605 1642 1629
subst 1608 1619 1609 1630 1643
subst 1608 1609 409 1617 1644
* 125 170
* 159 169
= 1647 1612
= 163 1622
spec 63 160 218
spec 1649 1 1650
refl 1646
law 1652
subst 1648 170 1604 1651 1653
* 459 1
* 159 163
= 1655 1656
spec 1639 160 1640
spec 1657 1 1658
subst 1603 1646 1605 1654 1659
subst 1603 1605 409 1645 1660
refl 1600
law 1662
subst 1602 1594 409 1661 1663
+ 1 1597
= 1598 1665
= 1596 1
* 17 1622
* 5 219
* 125 1669
= 1670 1
* 145 162
* 144 1
* 5 1618
= 1673 1674
spec 82 17 1615
spec 1675 162 1676
* 67 162
* 125 5
* 1679 219
* 1 219
= 1680 1681
= 1618 147
spec 63 17 218
spec 1683 1 1684
refl 1678
law 1686
subst 1682 67 145 1685 1687
= 1 1680
* 1679 1
* 125 56
= 1690 1691
all 1634
spec 83 17 218
spec 1693 1 1694
spec 1692 162 1695
subst 1689 1678 1668 1696 1687
subst 1671 1678 1672 1688 1697
subst 1671 1672 407 1677 1698
* 17 163
* 125 224
= 1701 1618
= 220 1681
spec 63 162 218
spec 1703 1 1704
refl 1700
law 1706
subst 1702 163 1622 1705 1707
* 457 1
* 125 220
= 1709 1710
spec 1693 162 1694
spec 1711 1 1712
subst 1667 1700 1668 1708 1713
subst 1667 1668 407 1699 1714
refl 1595
law 1716
subst 1666 1593 407 1715 1717
subst 1599 1600 1519 1664 1718
* 1590 1
+ 1709 1655
= 1720 1721
+ 494 5
* 1723 1
* 494 1
+ 1725 56
= 1724 1726
all 1727
spec 77 406 218
spec 1728 408 1729
spec 1722 1 1730
subst 1592 1595 1519 1719 1731
= 373 61
= 372 1
+ 408 406
+ 1 459
= 784 1736
spec 15 408 218
spec 1737 406 1738
+ 408 188
+ 459 342
= 1741 784
spec 1703 17 1704
refl 1740
law 1744
subst 1742 188 406 1743 1745
+ 1 342
= 372 1747
spec 1649 125 1650
refl 189
law 1750
subst 1748 187 408 1749 1751
subst 1734 1740 1735 1746 1752
subst 1734 1735 1588 1739 1753
refl 205
law 1755
subst 1733 189 1588 1754 1756
subst 1587 1589 1519 1732 1757
refl 1584
law 1759
subst 1586 205 1519 1758 1760
+ 1 373
= 374 1762
= 370 1
+ 404 410
* 1765 5
+ 410 462
* 1767 17
= 1768 1
* 404 5
* 410 5
+ 1770 1771
* 410 17
* 462 17
+ 1773 1774
= 1775 1
+ 412 1771
+ 461 1774
= 1778 556
= 1774 1
* 125 1606
* 17 219
* 159 1782
= 1783 1
* 144 162
* 416 1
* 17 1612
= 1786 1787
all 1692
spec 83 5 218
spec 1789 125 1790
spec 1788 162 1791
* 1679 162
* 202 219
= 1794 1681
spec 1625 5 1626
refl 1793
law 1797
subst 1795 1679 144 1796 1798
= 1 1794
* 202 1
* 159 67
= 1801 1802
spec 1639 5 1640
spec 1803 162 1804
subst 1800 1793 1781 1805 1798
subst 1784 1793 1785 1799 1806
subst 1784 1785 415 1792 1807
* 125 169
* 159 254
= 1810 1612
spec 1703 5 1704
refl 1809
law 1813
subst 1811 169 1606 1812 1814
* 462 1
* 159 220
= 1816 1817
spec 1639 162 1640
spec 1818 5 1819
subst 1780 1809 1781 1815 1820
subst 1780 1781 415 1808 1821
refl 1777
law 1823
subst 1779 1771 415 1822 1824
+ 1 1774
= 1775 1826
= 1773 1
* 5 160
* 17 1829
* 125 406
= 1831 1
* 148 160
* 17 125
* 1834 1
* 17 1618
= 1835 1836
spec 1789 17 1790
spec 1837 160 1838
* 66 160
* 125 17
* 1841 162
= 1842 1622
spec 1683 5 1684
refl 1840
law 1845
subst 1843 66 148 1844 1846
= 1 1842
* 1841 1
* 125 67
= 1849 1850
spec 1693 5 1694
spec 1851 160 1852
subst 1848 1840 1830 1853 1846
subst 1832 1840 1833 1847 1854
subst 1832 1833 412 1839 1855
* 17 161
* 125 188
= 1858 1618
spec 1649 5 1650
refl 1857
law 1861
subst 1859 161 1829 1860 1862
* 410 1
* 125 163
= 1864 1865
spec 1693 160 1694
spec 1866 5 1867
subst 1828 1857 1830 1863 1868
subst 1828 1830 412 1856 1869
refl 1772
law 1871
subst 1827 1770 412 1870 1872
subst 1776 1777 1382 1825 1873
* 1767 1
+ 1864 1816
= 1875 1876
+ 462 5
* 1878 1
+ 1816 56
= 1879 1880
all 1881
spec 77 404 218
spec 1882 410 1883
spec 1877 5 1884
subst 1769 1772 1382 1874 1885
= 370 145
= 369 1
+ 410 404
+ 462 1
+ 1 462
= 1890 1891
spec 15 410 218
spec 1892 404 1893
+ 410 192
+ 462 191
= 1896 1890
spec 1649 17 1650
refl 1895
law 1899
subst 1897 192 404 1898 1900
+ 1 191
= 369 1902
spec 1703 125 1704
refl 193
law 1905
subst 1903 191 410 1904 1906
subst 1888 1895 1889 1901 1907
subst 1888 1889 1765 1894 1908
refl 204
law 1910
subst 1887 193 1765 1909 1911
subst 1764 1766 1382 1886 1912
refl 206
law 1914
subst 1763 204 1382 1913 1915
subst 1518 1584 1520 1761 1916
subst 1518 1520 1384 1583 1917
refl 1515
law 1919
subst 1517 206 1384 1918 1920
+ 1 374
= 375 1922
= 367 1
+ 421 416
spec 1475 416 1476
+ 421 202
+ 464 201
= 1928 693
* 168 1
* 1 168
= 1930 1931
spec 63 159 218
spec 1932 17 1933
refl 1927
law 1935
subst 1929 202 416 1934 1936
+ 1 201
= 367 1938
* 167 1
* 1 167
= 1940 1941
spec 63 168 218
spec 1942 125 1943
refl 203
law 1945
subst 1939 201 421 1944 1946
subst 1924 1927 1925 1937 1947
subst 1924 1925 1193 1926 1948
refl 207
law 1950
subst 1923 203 1193 1949 1951
subst 1381 1515 1385 1921 1952
subst 1381 1385 1197 1514 1953
refl 1378
law 1955
subst 1380 207 1197 1954 1956
+ 1 375
= 376 1958
= 365 1
+ 422 419
spec 1320 419 1321
+ 422 199
+ 465 187
= 1964 1003
= 170 1604
spec 63 158 218
spec 1966 17 1967
refl 1963
law 1969
subst 1965 199 419 1968 1970
+ 1 187
= 365 1972
* 158 1
* 1 158
= 1974 1975
spec 63 167 218
spec 1976 125 1977
refl 200
law 1979
subst 1973 198 422 1978 1980
subst 1960 1963 1961 1971 1981
subst 1960 1961 1192 1962 1982
refl 208
law 1984
subst 1959 200 1192 1983 1985
subst 1191 1378 1198 1957 1986
subst 1191 1198 448 1377 1987
refl 321
law 1989
subst 1190 208 448 1988 1990
subst 1185 1186 0 1188 1991
refl 1181
law 1993
subst 1184 321 0 1992 1994
+ 1 395
= 396 1996
= 394 1
* 455 51
* 484 51
= 2000 1
* 405 51
* 454 51
+ 2002 2003
* 415 51
* 483 51
+ 2005 2006
= 2007 1
+ 405 2003
+ 415 2006
= 2010 489
= 2006 1
* 411 51
* 453 51
+ 2013 2014
* 473 51
* 482 51
+ 2016 2017
= 2018 1
+ 411 2014
+ 473 2017
= 2021 554
= 2017 1
* 413 51
* 452 51
+ 2024 2025
* 474 51
* 481 51
+ 2027 2028
= 2029 1
+ 413 2025
+ 474 2028
= 2032 610
= 2028 1
* 414 51
* 451 51
+ 2035 2036
* 475 51
* 480 51
+ 2038 2039
= 2040 1
+ 414 2036
+ 475 2039
= 2043 612
= 2039 1
* 417 51
* 450 51
+ 2046 2047
* 422 51
* 479 51
+ 2049 2050
= 2051 1
+ 417 2047
+ 422 2050
= 2054 776
= 2050 1
* 418 51
* 449 51
+ 2057 2058
* 423 51
* 478 51
+ 2060 2061
= 2062 1
+ 418 2058
+ 423 2061
= 2065 778
= 2061 1
* 420 51
+ 2068 2060
* 476 51
* 477 51
+ 2070 2071
= 2072 1
+ 420 2060
+ 476 2071
= 2075 894
spec 53 423 218
refl 2074
law 2078
subst 2076 2060 423 2077 2079
+ 1 2071
= 2072 2081
spec 53 420 218
refl 2069
law 2084
subst 2082 2068 420 2083 2085
subst 2073 2074 449 2080 2086
* 478 1
* 476 1
* 477 1
+ 2089 2090
= 2088 2091
* 168 167
+ 2093 5
* 2094 1
* 2093 1
+ 2096 56
= 2095 2097
all 2098
spec 77 420 218
spec 2099 423 2100
spec 2092 51 2101
subst 2067 2069 449 2087 2102
refl 2064
law 2104
subst 2066 2058 449 2103 2105
+ 1 2061
= 2062 2107
spec 53 418 218
refl 2059
law 2110
subst 2108 2057 418 2109 2111
subst 2063 2064 450 2106 2112
* 479 1
* 423 1
+ 2115 2088
= 2114 2116
+ 477 5
* 2118 1
+ 2090 56
= 2119 2120
all 2121
spec 77 418 218
spec 2122 449 2123
spec 2117 51 2124
subst 2056 2059 450 2113 2125
refl 2053
law 2127
subst 2055 2047 450 2126 2128
+ 1 2050
= 2051 2130
spec 53 417 218
refl 2048
law 2133
subst 2131 2046 417 2132 2134
subst 2052 2053 451 2129 2135
* 480 1
* 422 1
+ 2138 2114
= 2137 2139
+ 465 5
* 2141 1
* 465 1
+ 2143 56
= 2142 2144
all 2145
spec 77 417 218
spec 2146 450 2147
spec 2140 51 2148
subst 2045 2048 451 2136 2149
refl 2042
law 2151
subst 2044 2036 451 2150 2152
+ 1 2039
= 2040 2154
spec 53 414 218
refl 2037
law 2157
subst 2155 2035 414 2156 2158
subst 2041 2042 452 2153 2159
* 481 1
* 475 1
+ 2162 2137
= 2161 2163
* 125 516
+ 2165 5
* 2166 1
* 2165 1
+ 2168 56
= 2167 2169
all 2170
spec 77 414 218
spec 2171 451 2172
spec 2164 51 2173
subst 2034 2037 452 2160 2174
refl 2031
law 2176
subst 2033 2025 452 2175 2177
+ 1 2028
= 2029 2179
spec 53 413 218
refl 2026
law 2182
subst 2180 2024 413 2181 2183
subst 2030 2031 453 2178 2184
* 482 1
* 474 1
+ 2187 2161
= 2186 2188
* 125 494
+ 2190 5
* 2191 1
* 2190 1
+ 2193 56
= 2192 2194
all 2195
spec 77 413 218
spec 2196 452 2197
spec 2189 51 2198
subst 2023 2026 453 2185 2199
refl 2020
law 2201
subst 2022 2014 453 2200 2202
+ 1 2017
= 2018 2204
spec 53 411 218
refl 2015
law 2207
subst 2205 2013 411 2206 2208
subst 2019 2020 454 2203 2209
* 483 1
* 473 1
+ 2212 2186
= 2211 2213
* 17 617
+ 2215 5
* 2216 1
* 2215 1
+ 2218 56
= 2217 2219
all 2220
spec 77 411 218
spec 2221 453 2222
spec 2214 51 2223
subst 2012 2015 454 2210 2224
refl 2009
law 2226
subst 2011 2003 454 2225 2227
+ 1 2006
= 2007 2229
spec 53 405 218
refl 2004
law 2232
subst 2230 2002 405 2231 2233
subst 2008 2009 455 2228 2234
* 484 1
* 415 1
+ 2237 2211
= 2236 2238
+ 463 5
* 2240 1
* 463 1
+ 2242 56
= 2241 2243
all 2244
spec 77 405 218
spec 2245 454 2246
spec 2239 51 2247
subst 2001 2004 455 2235 2248
= 394 52
= 386 1
+ 418 423
+ 417 420
+ 414 2253
+ 413 2254
+ 411 2255
+ 405 2256
+ 2252 2257
+ 423 477
+ 422 476
+ 475 2260
+ 474 2261
+ 473 2262
+ 415 2263
+ 2259 2264
= 2265 1
+ 417 449
+ 414 2267
+ 413 2268
+ 411 2269
+ 405 2270
+ 418 2271
+ 422 478
+ 475 2273
+ 474 2274
+ 473 2275
+ 415 2276
+ 423 2277
= 2278 1
+ 418 2270
+ 405 2280
+ 423 2276
+ 415 2282
= 2283 489
= 2282 1
+ 418 2269
+ 411 2286
+ 423 2275
+ 473 2288
= 2289 554
= 2288 1
+ 418 2268
+ 413 2292
+ 423 2274
+ 474 2294
= 2295 610
= 2294 1
+ 418 2267
+ 414 2298
+ 423 2273
+ 475 2300
= 2301 612
+ 423 776
+ 422 778
= 2303 2304
+ 477 8
+ 477 1
+ 5 2307
= 2306 2308
all 2309
spec 34 418 218
spec 2310 417 2311
spec 2305 449 2312
refl 2299
law 2314
subst 2302 2298 451 2313 2315
+ 423 612
+ 475 778
= 2317 2318
spec 2310 414 2311
spec 2319 2267 2320
subst 2297 2299 452 2316 2321
refl 2293
law 2323
subst 2296 2292 452 2322 2324
+ 423 610
+ 474 778
= 2326 2327
spec 2310 413 2311
spec 2328 2268 2329
subst 2291 2293 453 2325 2330
refl 2287
law 2332
subst 2290 2286 453 2331 2333
+ 423 554
+ 473 778
= 2335 2336
spec 2310 411 2311
spec 2337 2269 2338
subst 2285 2287 454 2334 2339
refl 2281
law 2341
subst 2284 2280 454 2340 2342
+ 423 489
+ 415 778
= 2344 2345
spec 2310 405 2311
spec 2346 2270 2347
subst 2279 2281 455 2343 2348
+ 423 2257
+ 418 2350
+ 477 2264
+ 423 2352
= 2353 778
= 2352 1
+ 423 2256
+ 405 2356
+ 477 2263
+ 415 2358
= 2359 489
= 2358 1
+ 423 2255
+ 411 2362
+ 477 2262
+ 473 2364
= 2365 554
= 2364 1
+ 423 2254
+ 413 2368
+ 477 2261
+ 474 2370
= 2371 610
= 2370 1
+ 423 2253
+ 414 2374
+ 477 2260
+ 475 2376
= 2377 612
= 2376 1
+ 423 420
+ 417 2380
+ 477 476
+ 422 2382
= 2383 776
+ 1 477
= 2307 2385
spec 15 423 218
spec 2386 420 2387
refl 2381
law 2389
subst 2384 2380 449 2388 2390
+ 477 776
+ 422 2307
= 2392 2393
* 168 162
+ 2395 8
+ 2395 1
+ 5 2397
= 2396 2398
all 2399
spec 34 423 218
spec 2400 417 2401
spec 2394 420 2402
subst 2379 2381 2267 2391 2403
refl 2375
law 2405
subst 2378 2374 2267 2404 2406
+ 477 612
+ 475 2307
= 2408 2409
spec 2400 414 2401
spec 2410 2253 2411
subst 2373 2375 2268 2407 2412
refl 2369
law 2414
subst 2372 2368 2268 2413 2415
+ 477 610
+ 474 2307
= 2417 2418
spec 2400 413 2401
spec 2419 2254 2420
subst 2367 2369 2269 2416 2421
refl 2363
law 2423
subst 2366 2362 2269 2422 2424
+ 477 554
+ 473 2307
= 2426 2427
spec 2400 411 2401
spec 2428 2255 2429
subst 2361 2363 2270 2425 2430
refl 2357
law 2432
subst 2360 2356 2270 2431 2433
+ 477 489
+ 415 2307
= 2435 2436
spec 2400 405 2401
spec 2437 2256 2438
subst 2355 2357 2271 2434 2439
refl 2351
law 2441
subst 2354 2350 2271 2440 2442
+ 2259 1
+ 423 2307
= 2444 2445
+ 2118 1
= 2447 2306
all 2448
spec 23 418 218
spec 2449 423 2450
spec 2446 2257 2451
subst 2266 2351 2272 2443 2452
subst 2266 2272 455 2349 2453
+ 2252 196
+ 2259 385
= 2456 2444
= 385 1
+ 413 414
+ 411 2459
+ 405 2460
+ 2253 2461
+ 474 475
+ 473 2463
+ 415 2464
+ 2260 2465
= 2466 1
+ 414 420
+ 413 2468
+ 411 2469
+ 405 2470
+ 417 2471
+ 475 476
+ 474 2473
+ 473 2474
+ 415 2475
+ 422 2476
= 2477 1
+ 417 2470
+ 405 2479
+ 422 2475
+ 415 2481
= 2482 489
= 2481 1
+ 417 2469
+ 411 2485
+ 422 2474
+ 473 2487
= 2488 554
= 2487 1
+ 417 2468
+ 413 2491
+ 422 2473
+ 474 2493
= 2494 610
+ 422 612
+ 475 776
= 2496 2497
+ 465 8
+ 5 1003
= 2499 2500
all 2501
spec 34 417 218
spec 2502 414 2503
spec 2498 420 2504
refl 2492
law 2506
subst 2495 2491 2254 2505 2507
+ 422 610
+ 474 776
= 2509 2510
spec 2502 413 2503
spec 2511 2468 2512
subst 2490 2492 2255 2508 2513
refl 2486
law 2515
subst 2489 2485 2255 2514 2516
+ 422 554
+ 473 776
= 2518 2519
spec 2502 411 2503
spec 2520 2469 2521
subst 2484 2486 2256 2517 2522
refl 2480
law 2524
subst 2483 2479 2256 2523 2525
+ 422 489
+ 415 776
= 2527 2528
spec 2502 405 2503
spec 2529 2470 2530
subst 2478 2480 2257 2526 2531
+ 420 2461
+ 417 2533
+ 476 2465
+ 422 2535
= 2536 776
= 2535 1
+ 420 2460
+ 405 2539
+ 476 2464
+ 415 2541
= 2542 489
= 2541 1
+ 420 2459
+ 411 2545
+ 476 2463
+ 473 2547
= 2548 554
= 2547 1
+ 420 414
+ 413 2551
+ 476 475
+ 474 2553
= 2554 610
+ 1 476
= 894 2556
spec 15 420 218
spec 2557 414 2558
refl 2552
law 2560
subst 2555 2551 2468 2559 2561
+ 476 610
+ 474 894
= 2563 2564
+ 2093 8
+ 2093 1
+ 5 2567
= 2566 2568
all 2569
spec 34 420 218
spec 2570 413 2571
spec 2565 414 2572
subst 2550 2552 2469 2562 2573
refl 2546
law 2575
subst 2549 2545 2469 2574 2576
+ 476 554
+ 473 894
= 2578 2579
spec 2570 411 2571
spec 2580 2459 2581
subst 2544 2546 2470 2577 2582
refl 2540
law 2584
subst 2543 2539 2470 2583 2585
+ 476 489
+ 415 894
= 2587 2588
spec 2570 405 2571
spec 2589 2460 2590
subst 2538 2540 2471 2586 2591
refl 2534
law 2593
subst 2537 2533 2471 2592 2594
+ 2260 1
+ 422 894
= 2596 2597
+ 2141 1
= 2599 2499
all 2600
spec 23 417 218
spec 2601 420 2602
spec 2598 2461 2603
subst 2467 2534 2472 2595 2604
subst 2467 2472 2257 2532 2605
+ 2253 195
+ 2260 384
= 2608 2596
= 384 1
+ 405 411
+ 2459 2611
+ 415 473
+ 2463 2613
= 2614 1
+ 411 414
+ 405 2616
+ 413 2617
+ 473 475
+ 415 2619
+ 474 2620
= 2621 1
+ 413 2616
+ 405 2623
+ 474 2619
+ 415 2625
= 2626 489
+ 474 554
+ 473 610
= 2628 2629
+ 2190 8
+ 2190 1
+ 5 2632
= 2631 2633
all 2634
spec 34 413 218
spec 2635 411 2636
spec 2630 414 2637
refl 2624
law 2639
subst 2627 2623 2460 2638 2640
+ 474 489
+ 415 610
= 2642 2643
spec 2635 405 2636
spec 2644 2616 2645
subst 2622 2624 2461 2641 2646
+ 414 2611
+ 413 2648
+ 475 2613
+ 474 2650
= 2651 610
= 2650 1
+ 414 411
+ 405 2654
+ 475 473
+ 415 2656
= 2657 489
+ 1 475
= 612 2659
spec 15 414 218
spec 2660 411 2661
refl 2655
law 2663
subst 2658 2654 2616 2662 2664
+ 475 489
+ 415 612
= 2666 2667
+ 2165 8
+ 2165 1
+ 5 2670
= 2669 2671
all 2672
spec 34 414 218
spec 2673 405 2674
spec 2668 411 2675
subst 2653 2655 2617 2665 2676
refl 2649
law 2678
subst 2652 2648 2617 2677 2679
+ 2463 1
+ 474 612
= 2681 2682
+ 2191 1
= 2684 2631
all 2685
spec 23 413 218
spec 2686 414 2687
spec 2683 2611 2688
subst 2615 2649 2618 2680 2689
subst 2615 2618 2461 2647 2690
+ 2459 194
+ 2463 383
= 2693 2681
= 383 1
* 1765 1
* 1767 5
= 2697 1
* 404 1
+ 2699 1864
* 462 5
+ 1771 2701
= 2702 1
+ 405 1864
+ 415 2701
= 2705 489
= 2701 1
* 125 1622
* 159 1669
= 2709 1
* 147 162
spec 1614 162 1616
* 1618 162
* 1620 219
= 2714 1681
refl 2713
law 2716
subst 2715 1618 147 1627 2717
= 1 2714
spec 1634 162 1641
subst 2719 2713 2708 2720 2717
subst 2710 2713 2711 2718 2721
subst 2710 2711 411 2712 2722
* 159 224
= 2724 1612
refl 1865
law 2726
subst 2725 163 1622 1705 2727
spec 1818 1 1819
subst 2707 1865 2708 2728 2729
subst 2707 2708 411 2723 2730
refl 2704
law 2732
subst 2706 1864 411 2731 2733
+ 1 2701
= 2702 2735
= 1771 1
* 17 1604
= 1781 1
* 145 160
spec 1675 160 1676
* 67 160
= 1793 1622
refl 2742
law 2744
subst 2743 67 145 1685 2745
= 1 1793
spec 1692 160 1695
subst 2747 2742 2738 2748 2745
subst 2739 2742 2740 2746 2749
subst 2739 2740 405 2741 2750
* 17 170
= 1809 1618
refl 2752
law 2754
subst 2753 170 1604 1651 2755
spec 1866 1 1867
subst 2737 2752 2738 2756 2757
subst 2737 2738 405 2751 2758
refl 2700
law 2760
subst 2736 2699 405 2759 2761
subst 2703 2704 2611 2734 2762
spec 1877 1 1884
subst 2698 2700 2611 2763 2764
= 383 61
refl 194
law 2767
subst 2766 193 1765 1909 2768
subst 2695 2696 2611 2765 2769
refl 2692
law 2771
subst 2694 194 2611 2770 2772
+ 1 383
= 384 2774
= 382 1
* 1588 5
* 1590 17
= 2778 1
* 406 5
* 408 5
+ 2780 2781
* 457 17
* 459 17
+ 2783 2784
= 2785 1
+ 413 2781
+ 474 2784
= 2788 610
= 2784 1
* 125 1829
* 159 406
= 2792 1
* 144 160
spec 1788 160 1791
* 1679 160
* 202 162
= 2797 1622
refl 2796
law 2799
subst 2798 1679 144 1796 2800
= 1 2797
spec 1803 160 1804
subst 2802 2796 2791 2803 2800
subst 2793 2796 2794 2801 2804
subst 2793 2794 414 2795 2805
* 125 161
* 159 188
= 2808 1612
refl 2807
law 2810
subst 2809 161 1829 1860 2811
spec 1657 5 1658
subst 2790 2807 2791 2812 2813
subst 2790 2791 414 2806 2814
refl 2787
law 2816
subst 2789 2781 414 2815 2817
+ 1 2784
= 2785 2819
= 2783 1
* 17 1606
* 125 1782
= 2823 1
* 148 162
spec 1837 162 1838
* 66 162
* 1841 219
= 2828 1681
refl 2827
law 2830
subst 2829 66 148 1844 2831
= 1 2828
spec 1851 162 1852
subst 2833 2827 2822 2834 2831
subst 2824 2827 2825 2832 2835
subst 2824 2825 413 2826 2836
* 17 169
* 125 254
= 2839 1618
refl 2838
law 2841
subst 2840 169 1606 1812 2842
spec 1711 5 1712
subst 2821 2838 2822 2843 2844
subst 2821 2822 413 2837 2845
refl 2782
law 2847
subst 2820 2780 413 2846 2848
subst 2786 2787 2459 2818 2849
spec 1722 5 1730
subst 2779 2782 2459 2850 2851
= 382 145
refl 190
law 2854
subst 2853 189 1588 1754 2855
subst 2776 2777 2459 2852 2856
refl 195
law 2858
subst 2775 190 2459 2857 2859
subst 2610 2692 2612 2773 2860
subst 2610 2612 2461 2691 2861
refl 2607
law 2863
subst 2609 195 2461 2862 2864
+ 1 384
= 385 2866
= 381 1
+ 420 417
spec 2557 417 2558
+ 420 185
+ 476 198
= 2872 894
spec 1942 17 1943
refl 2871
law 2875
subst 2873 185 417 2874 2876
+ 1 198
= 381 2878
spec 1932 125 1933
refl 186
law 2881
subst 2879 184 420 2880 2882
subst 2868 2871 2869 2877 2883
subst 2868 2869 2253 2870 2884
refl 196
law 2886
subst 2867 186 2253 2885 2887
subst 2458 2607 2462 2865 2888
subst 2458 2462 2257 2606 2889
refl 2455
law 2891
subst 2457 196 2257 2890 2892
+ 1 385
= 386 2894
= 379 1
+ 423 418
spec 2386 418 2387
+ 423 182
+ 477 181
= 2900 2307
spec 1976 17 1977
refl 2899
law 2903
subst 2901 182 418 2902 2904
+ 1 181
= 379 2906
spec 1966 125 1967
refl 183
law 2909
subst 2907 181 423 2908 2910
subst 2896 2899 2897 2905 2911
subst 2896 2897 2252 2898 2912
refl 197
law 2914
subst 2895 183 2252 2913 2915
subst 2251 2455 2258 2893 2916
subst 2251 2258 455 2454 2917
refl 320
law 2919
subst 2250 197 455 2918 2920
subst 1998 1999 455 2249 2921
subst 1997 320 455 2922 399
subst 1177 1181 1178 1995 2923
subst 1177 1178 455 1180 2924
refl 1174
law 2926
subst 1176 322 455 2925 2927
+ 1 396
= 439 2929
= 337 1
+ 415 442
+ 409 2932
+ 416 419
+ 412 2934
+ 407 2935
+ 2933 2936
+ 463 466
+ 460 2938
+ 421 408
+ 461 2940
+ 458 2941
+ 2939 2942
= 2943 1
+ 407 446
+ 409 2945
+ 460 491
+ 458 513
= 2947 2948
spec 522 407 523
spec 2949 446 2950
+ 2932 2936
+ 409 2952
+ 2938 2942
+ 460 2954
= 2955 513
= 2954 1
+ 412 444
+ 407 2958
+ 415 2959
+ 461 468
+ 458 2961
+ 463 2962
= 2963 1
+ 415 2958
+ 407 2965
+ 463 2961
+ 458 2967
= 2968 491
+ 463 556
= 2970 1578
spec 623 412 624
spec 2971 444 2972
refl 2966
law 2974
subst 2969 2965 446 2973 2975
spec 1570 2958 1571
subst 2964 2966 2945 2976 2977
+ 442 2936
+ 415 2979
+ 466 2942
+ 463 2981
= 2982 614
= 2981 1
+ 416 1192
+ 412 2985
+ 407 2986
+ 421 2987
+ 421 1199
+ 461 2989
+ 458 2990
+ 464 2991
= 2992 1
+ 421 2986
+ 407 2994
+ 464 2990
+ 458 2996
= 2997 491
= 2996 1
+ 421 2985
+ 412 3000
+ 464 2989
+ 461 3002
= 3003 556
= 3002 1
+ 421 1192
+ 416 3006
+ 464 1199
+ 421 3008
= 3009 689
+ 464 780
+ 408 693
= 3011 3012
spec 903 419 904
spec 3013 422 3014
refl 3007
law 3016
subst 3010 3006 443 3015 3017
+ 464 689
= 3019 1509
spec 903 416 904
spec 3020 1192 3021
subst 3005 3007 444 3018 3022
refl 3001
law 3024
subst 3004 3000 444 3023 3025
spec 1483 2985 1484
subst 2999 3001 2958 3026 3027
refl 2995
law 3029
subst 2998 2994 2958 3028 3030
spec 1501 2986 1502
subst 2993 2995 2959 3031 3032
+ 422 2936
+ 421 3034
+ 465 2942
+ 464 3036
= 3037 693
= 3036 1
+ 422 2935
+ 407 3040
+ 465 2941
+ 458 3042
= 3043 491
= 3042 1
+ 422 2934
+ 412 3046
+ 465 2940
+ 461 3048
= 3049 556
= 3048 1
+ 416 1961
+ 465 408
+ 421 3053
= 3054 689
refl 3052
law 3056
subst 3055 1961 1192 1962 3057
spec 1328 419 1329
subst 3051 3052 2985 3058 3059
refl 3047
law 3061
subst 3050 3046 2985 3060 3062
spec 1346 2934 1347
subst 3045 3047 2986 3063 3064
refl 3041
law 3066
subst 3044 3040 2986 3065 3067
spec 1364 2935 1365
subst 3039 3041 2987 3068 3069
refl 3035
law 3071
subst 3038 3034 2987 3070 3072
spec 1074 2936 1080
subst 2984 3035 2988 3073 3074
subst 2984 2988 2959 3033 3075
refl 2980
law 3077
subst 2983 2979 2959 3076 3078
+ 2938 1
+ 463 1072
= 3080 3081
spec 1123 442 1124
spec 3082 2936 3083
subst 2957 2980 2960 3079 3084
subst 2957 2960 2945 2978 3085
refl 2953
law 3087
subst 2956 2952 2945 3086 3088
+ 2939 1
+ 460 3080
= 3090 3091
spec 1153 2932 1154
spec 3092 2936 3093
subst 2944 2953 2946 3089 3094
subst 2944 2946 448 2951 3095
+ 2933 270
+ 2939 285
= 3098 3090
= 285 1
+ 159 158
+ 1829 3101
+ 1622 3102
* 3103 17
+ 168 160
+ 406 3105
+ 1669 3106
* 3107 125
= 3108 1
* 1622 17
* 3102 17
+ 3110 3111
* 1669 125
* 3106 125
+ 3113 3114
= 3115 1
+ 407 3111
+ 458 3114
= 3118 491
= 3114 1
* 1829 17
* 3101 17
+ 3121 3122
* 406 125
* 3105 125
+ 3124 3125
= 3126 1
+ 412 3122
+ 461 3125
= 3129 556
= 3125 1
+ 202 199
+ 201 187
= 3133 1
+ 416 199
+ 421 187
= 3136 689
refl 3135
law 3138
subst 3137 199 419 1968 3139
= 3133 1972
refl 3132
law 3142
subst 3141 202 416 1934 3143
subst 3134 3135 2934 3140 3144
* 3105 1
+ 1930 170
= 3146 3147
+ 167 5
* 3149 1
+ 1940 56
= 3150 3151
all 3152
spec 77 159 218
spec 3153 158 3154
spec 3148 17 3155
subst 3131 3132 2934 3145 3156
refl 3128
law 3158
subst 3130 3122 2934 3157 3159
+ 1 3125
= 3126 3161
= 3124 1
* 5 192
* 17 191
= 3165 67
refl 3164
law 3167
subst 3166 192 404 1898 3168
= 1593 1700
spec 1789 160 1790
spec 3170 17 3171
subst 3163 3164 412 3169 3172
refl 3123
law 3174
subst 3162 3121 412 3173 3175
subst 3127 3128 2935 3160 3176
* 3106 1
+ 1593 3146
= 3178 3179
+ 457 5
* 3181 1
+ 1709 56
= 3182 3183
all 3184
spec 77 1829 218
spec 3185 3101 3186
spec 3180 17 3187
subst 3120 3123 2935 3177 3188
refl 3117
law 3190
subst 3119 3111 2935 3189 3191
+ 1 3114
= 3115 3193
= 3113 1
* 1 188
* 5 342
= 3197 56
refl 3196
law 3199
subst 3198 188 406 1743 3200
* 1669 1
* 5 220
= 3202 3203
spec 82 162 1615
spec 3204 17 3205
subst 3195 3196 407 3201 3206
refl 3112
law 3208
subst 3194 3110 407 3207 3209
subst 3116 3117 2936 3192 3210
* 3107 1
+ 3202 3178
= 3212 3213
* 17 235
+ 3215 5
* 3216 1
* 3215 1
+ 3218 56
= 3217 3219
all 3220
spec 77 1622 218
spec 3221 3102 3222
spec 3214 17 3223
subst 3109 3112 2936 3211 3224
* 3103 266
* 3107 264
= 3227 3212
add0 17
law 3229
refl 3226
law 3231
subst 3228 266 17 3230 3232
= 285 282
+ 1829 159
+ 1622 3235
+ 158 3236
+ 406 168
+ 1669 3238
+ 160 3239
= 3240 1
+ 158 3235
+ 1622 3242
+ 160 3238
+ 1669 3244
+ 1669 1
= 3245 3246
= 3244 1
+ 158 159
+ 1829 3249
+ 160 168
+ 406 3251
+ 406 1
= 3252 3253
+ 160 1
+ 1 160
= 3255 3256
spec 15 158 218
spec 3257 159 3258
refl 3250
law 3260
subst 3254 3249 3101 3259 3261
+ 160 3253
+ 406 3255
= 3263 3264
+ 162 8
+ 162 1
+ 5 3267
= 3266 3268
all 3269
spec 34 158 218
spec 3270 1829 3271
spec 3265 159 3272
subst 3248 3250 3102 3262 3273
refl 3243
law 3275
subst 3247 3242 3102 3274 3276
+ 160 3246
+ 1669 3255
= 3278 3279
spec 3270 1622 3271
spec 3280 3235 3281
subst 3241 3243 3103 3277 3282
= 280 3255
= 279 1
+ 1622 1829
+ 159 3286
+ 1669 406
+ 168 3288
= 3289 1
+ 159 1829
+ 1622 3291
+ 168 406
+ 1669 3293
= 3294 3246
+ 168 1
+ 1 168
= 3296 3297
spec 15 159 218
spec 3298 1829 3299
refl 3292
law 3301
subst 3295 3291 3235 3300 3302
+ 168 3246
+ 1669 3296
= 3304 3305
+ 167 8
+ 167 1
+ 5 3308
= 3307 3309
all 3310
spec 34 159 218
spec 3311 1622 3312
spec 3306 1829 3313
subst 3290 3292 3236 3303 3314
= 279 3296
= 278 1
+ 1829 1622
+ 1 406
= 3253 3319
spec 15 1829 218
spec 3320 1622 3321
+ 1829 163
+ 406 224
= 3324 3253
refl 3323
law 3326
subst 3325 163 1622 1705 3327
+ 1 224
= 278 3329
refl 164
law 3331
subst 3330 161 1829 1860 3332
subst 3317 3323 3318 3328 3333
subst 3317 3318 3286 3322 3334
refl 165
law 3336
subst 3316 164 3286 3335 3337
subst 3285 3287 3236 3315 3338
refl 166
law 3340
subst 3284 165 3236 3339 3341
subst 288 3237 3103 3283 3342
refl 270
law 3344
subst 3234 166 3103 3343 3345
subst 3100 3226 3104 3233 3346
subst 3100 3104 2936 3225 3347
refl 3097
law 3349
subst 3099 270 2936 3348 3350
+ 1 285
= 337 3352
= 336 1
+ 168 167
+ 1606 3355
+ 1604 3356
* 3357 125
+ 167 158
+ 1782 3359
+ 1606 3360
* 3361 159
= 3362 1
* 1604 125
* 3356 125
+ 3364 3365
* 1606 159
* 3360 159
+ 3367 3368
= 3369 1
+ 409 3365
+ 460 3368
= 3372 513
= 3368 1
* 1606 125
* 3355 125
+ 3375 3376
* 1782 159
* 3359 159
+ 3378 3379
= 3380 1
+ 415 3376
+ 463 3379
= 3383 614
= 3379 1
+ 201 198
+ 366 364
= 3387 1
+ 421 198
+ 464 364
= 3390 693
refl 3389
law 3392
subst 3391 198 422 1978 3393
+ 1 364
= 3387 3395
refl 3386
law 3397
subst 3396 201 421 1944 3398
subst 3388 3389 442 3394 3399
* 3359 1
+ 1940 1974
= 3401 3402
+ 158 5
* 3404 1
+ 1974 56
= 3405 3406
all 3407
spec 77 168 218
spec 3408 167 3409
spec 3403 125 3410
subst 3385 3386 442 3400 3411
refl 3382
law 3413
subst 3384 3376 442 3412 3414
+ 1 3379
= 3380 3416
= 3378 1
* 5 191
* 17 368
= 3420 67
refl 3419
law 3422
subst 3421 191 410 1904 3423
* 1782 1
* 17 220
= 3425 3426
spec 1789 162 1790
spec 3427 125 3428
subst 3418 3419 415 3424 3429
refl 3377
law 3431
subst 3417 3375 415 3430 3432
subst 3381 3382 2932 3415 3433
* 3360 1
+ 3425 3401
= 3435 3436
* 125 235
+ 3438 5
* 3439 1
* 3438 1
+ 3441 56
= 3440 3442
all 3443
spec 77 1606 218
spec 3444 3355 3445
spec 3437 125 3446
subst 3374 3377 2932 3434 3447
refl 3371
law 3449
subst 3373 3365 2932 3448 3450
+ 1 3368
= 3369 3452
= 3367 1
* 1 187
* 5 371
= 3456 56
refl 3455
law 3458
subst 3457 187 408 1749 3459
* 1606 1
* 5 163
= 3461 3462
spec 82 160 1615
spec 3463 125 3464
subst 3454 3455 409 3460 3465
refl 3366
law 3467
subst 3453 3364 409 3466 3468
subst 3370 3371 2933 3451 3469
* 3361 1
+ 3461 3435
= 3471 3472
+ 1782 5
* 3474 1
+ 3425 56
= 3475 3476
all 3477
spec 77 1604 218
spec 3478 3356 3479
spec 3473 125 3480
subst 3363 3366 2933 3470 3481
* 3357 264
* 3361 275
= 3484 3471
add0 125
law 3486
refl 3483
law 3488
subst 3485 264 125 3487 3489
= 336 284
= 332 1
+ 1606 168
+ 1604 3493
+ 167 3494
+ 1782 167
+ 1606 3496
+ 158 3497
= 3498 1
+ 167 3493
+ 1604 3500
+ 158 3496
+ 1606 3502
+ 1606 1
= 3503 3504
= 3502 1
+ 167 168
+ 1606 3507
+ 158 167
+ 1782 3509
+ 1782 1
= 3510 3511
+ 158 1
+ 1 158
= 3513 3514
spec 15 167 218
spec 3515 168 3516
refl 3508
law 3518
subst 3512 3507 3355 3517 3519
+ 158 3511
+ 1782 3513
= 3521 3522
+ 160 8
+ 5 3255
= 3524 3525
all 3526
spec 34 167 218
spec 3527 1606 3528
spec 3523 168 3529
subst 3506 3508 3356 3520 3530
refl 3501
law 3532
subst 3505 3500 3356 3531 3533
+ 158 3504
+ 1606 3513
= 3535 3536
spec 3527 1604 3528
spec 3537 3493 3538
subst 3499 3501 3357 3534 3539
= 332 3513
= 331 1
+ 1604 1606
+ 168 3543
+ 1606 1782
+ 167 3545
= 3546 1
+ 168 1606
+ 1604 3548
+ 167 1782
+ 1606 3550
= 3551 3504
+ 1 167
= 3308 3553
spec 15 168 218
spec 3554 1606 3555
refl 3549
law 3557
subst 3552 3548 3493 3556 3558
+ 167 3504
+ 1606 3308
= 3560 3561
+ 158 8
+ 5 3513
= 3563 3564
all 3565
spec 34 168 218
spec 3566 1604 3567
spec 3562 1606 3568
subst 3547 3549 3494 3559 3569
= 331 3308
= 330 1
+ 1606 1604
+ 1 1782
= 3511 3574
spec 15 1606 218
spec 3575 1604 3576
+ 1606 170
+ 1782 169
= 3579 3511
refl 3578
law 3581
subst 3580 170 1604 1651 3582
+ 1 169
= 330 3584
refl 171
law 3586
subst 3585 169 1606 1812 3587
subst 3572 3578 3573 3583 3588
subst 3572 3573 3543 3577 3589
refl 172
law 3591
subst 3571 171 3543 3590 3592
subst 3542 3544 3494 3570 3593
refl 173
law 3595
subst 3541 172 3494 3594 3596
subst 3492 3495 3357 3540 3597
refl 269
law 3599
subst 3491 173 3357 3598 3600
subst 3354 3483 3358 3490 3601
subst 3354 3358 2933 3482 3602
refl 271
law 3604
subst 3353 269 2933 3603 3605
subst 2931 3097 2937 3351 3606
subst 2931 2937 448 3096 3607
refl 391
law 3609
subst 2930 271 448 3608 3610
subst 441 1174 456 2928 3611
subst 441 456 438 1173 3612
subst 440 391 438 3613 3610
+ 455 448
+ 484 472
= 3616 1
+ 454 448
+ 405 3618
+ 483 472
+ 415 3620
= 3621 489
= 3620 1
+ 409 434
+ 407 3624
+ 411 3625
+ 461 544
+ 460 3627
+ 458 3628
+ 473 3629
= 3630 1
+ 411 3624
+ 407 3632
+ 473 3628
+ 458 3634
= 3635 491
+ 473 513
+ 460 554
= 3637 3638
+ 2215 8
+ 2215 1
+ 5 3641
= 3640 3642
all 3643
spec 34 411 218
spec 3644 409 3645
spec 3639 434 3646
refl 3633
law 3648
subst 3636 3632 436 3647 3649
+ 473 491
+ 458 554
= 3651 3652
spec 3644 407 3645
spec 3653 3624 3654
subst 3631 3633 437 3650 3655
+ 453 448
+ 411 3657
+ 482 472
+ 473 3659
= 3660 554
= 3659 1
+ 412 432
+ 409 3663
+ 407 3664
+ 413 3665
+ 461 543
+ 460 3667
+ 458 3668
+ 474 3669
= 3670 1
+ 413 3664
+ 407 3672
+ 474 3668
+ 458 3674
= 3675 491
= 3674 1
+ 413 3663
+ 409 3678
+ 474 3667
+ 460 3680
= 3681 513
+ 474 556
+ 461 610
= 3683 3684
spec 2635 412 2636
spec 3685 432 3686
refl 3679
law 3688
subst 3682 3678 434 3687 3689
+ 474 513
+ 460 610
= 3691 3692
spec 2635 409 2636
spec 3693 3663 3694
subst 3677 3679 3624 3690 3695
refl 3673
law 3697
subst 3676 3672 3624 3696 3698
+ 474 491
+ 458 610
= 3700 3701
spec 2635 407 2636
spec 3702 3664 3703
subst 3671 3673 3625 3699 3704
+ 452 448
+ 413 3706
+ 481 472
+ 474 3708
= 3709 610
= 3708 1
+ 412 431
+ 409 3712
+ 407 3713
+ 414 3714
+ 461 542
+ 460 3716
+ 458 3717
+ 475 3718
= 3719 1
+ 414 3713
+ 407 3721
+ 475 3717
+ 458 3723
= 3724 491
= 3723 1
+ 414 3712
+ 409 3727
+ 475 3716
+ 460 3729
= 3730 513
+ 475 556
+ 461 612
= 3732 3733
spec 2673 412 2674
spec 3734 431 3735
refl 3728
law 3737
subst 3731 3727 3663 3736 3738
+ 475 513
+ 460 612
= 3740 3741
spec 2673 409 2674
spec 3742 3712 3743
subst 3726 3728 3664 3739 3744
refl 3722
law 3746
subst 3725 3721 3664 3745 3747
+ 475 491
+ 458 612
= 3749 3750
spec 2673 407 2674
spec 3751 3713 3752
subst 3720 3722 3665 3748 3753
+ 451 448
+ 414 3755
+ 480 472
+ 475 3757
= 3758 612
= 3757 1
+ 416 428
+ 415 3761
+ 412 3762
+ 409 3763
+ 407 3764
+ 417 3765
+ 421 539
+ 463 3767
+ 461 3768
+ 460 3769
+ 458 3770
+ 422 3771
= 3772 1
+ 417 3764
+ 407 3774
+ 422 3770
+ 458 3776
= 3777 491
= 3776 1
+ 417 3763
+ 409 3780
+ 422 3769
+ 460 3782
= 3783 513
= 3782 1
+ 417 3762
+ 412 3786
+ 422 3768
+ 461 3788
= 3789 556
= 3788 1
+ 417 3761
+ 415 3792
+ 422 3767
+ 463 3794
= 3795 614
+ 422 689
+ 421 776
= 3797 3798
spec 2502 416 2503
spec 3799 428 3800
refl 3793
law 3802
subst 3796 3792 430 3801 3803
+ 422 614
+ 463 776
= 3805 3806
spec 2502 415 2503
spec 3807 3761 3808
subst 3791 3793 431 3804 3809
refl 3787
law 3811
subst 3790 3786 431 3810 3812
+ 422 556
+ 461 776
= 3814 3815
spec 2502 412 2503
spec 3816 3762 3817
subst 3785 3787 3712 3813 3818
refl 3781
law 3820
subst 3784 3780 3712 3819 3821
+ 422 513
+ 460 776
= 3823 3824
spec 2502 409 2503
spec 3825 3763 3826
subst 3779 3781 3713 3822 3827
refl 3775
law 3829
subst 3778 3774 3713 3828 3830
+ 422 491
+ 458 776
= 3832 3833
spec 2502 407 2503
spec 3834 3764 3835
subst 3773 3775 3714 3831 3836
+ 450 448
+ 417 3838
+ 479 472
+ 422 3840
= 3841 776
= 3840 1
+ 416 427
+ 415 3844
+ 412 3845
+ 409 3846
+ 407 3847
+ 418 3848
+ 421 538
+ 463 3850
+ 461 3851
+ 460 3852
+ 458 3853
+ 423 3854
= 3855 1
+ 418 3847
+ 407 3857
+ 423 3853
+ 458 3859
= 3860 491
= 3859 1
+ 418 3846
+ 409 3863
+ 423 3852
+ 460 3865
= 3866 513
= 3865 1
+ 418 3845
+ 412 3869
+ 423 3851
+ 461 3871
= 3872 556
= 3871 1
+ 418 3844
+ 415 3875
+ 423 3850
+ 463 3877
= 3878 614
+ 423 689
+ 421 778
= 3880 3881
spec 2310 416 2311
spec 3882 427 3883
refl 3876
law 3885
subst 3879 3875 3761 3884 3886
+ 423 614
+ 463 778
= 3888 3889
spec 2310 415 2311
spec 3890 3844 3891
subst 3874 3876 3762 3887 3892
refl 3870
law 3894
subst 3873 3869 3762 3893 3895
+ 423 556
+ 461 778
= 3897 3898
spec 2310 412 2311
spec 3899 3845 3900
subst 3868 3870 3763 3896 3901
refl 3864
law 3903
subst 3867 3863 3763 3902 3904
+ 423 513
+ 460 778
= 3906 3907
spec 2310 409 2311
spec 3908 3846 3909
subst 3862 3864 3764 3905 3910
refl 3858
law 3912
subst 3861 3857 3764 3911 3913
+ 423 491
+ 458 778
= 3915 3916
spec 2310 407 2311
spec 3917 3847 3918
subst 3856 3858 3765 3914 3919
+ 449 448
+ 418 3921
+ 478 472
+ 423 3923
= 3924 778
= 3923 1
+ 419 425
+ 416 3927
+ 415 3928
+ 412 3929
+ 409 3930
+ 407 3931
+ 420 3932
+ 408 536
+ 421 3934
+ 463 3935
+ 461 3936
+ 460 3937
+ 458 3938
+ 476 3939
= 3940 1
+ 420 3931
+ 407 3942
+ 476 3938
+ 458 3944
= 3945 491
= 3944 1
+ 420 3930
+ 409 3948
+ 476 3937
+ 460 3950
= 3951 513
= 3950 1
+ 420 3929
+ 412 3954
+ 476 3936
+ 461 3956
= 3957 556
= 3956 1
+ 420 3928
+ 415 3960
+ 476 3935
+ 463 3962
= 3963 614
= 3962 1
+ 420 3927
+ 416 3966
+ 476 3934
+ 421 3968
= 3969 689
+ 476 780
+ 408 894
= 3971 3972
spec 2570 419 2571
spec 3973 425 3974
refl 3967
law 3976
subst 3970 3966 427 3975 3977
+ 476 689
+ 421 894
= 3979 3980
spec 2570 416 2571
spec 3981 3927 3982
subst 3965 3967 3844 3978 3983
refl 3961
law 3985
subst 3964 3960 3844 3984 3986
+ 476 614
+ 463 894
= 3988 3989
spec 2570 415 2571
spec 3990 3928 3991
subst 3959 3961 3845 3987 3992
refl 3955
law 3994
subst 3958 3954 3845 3993 3995
+ 476 556
+ 461 894
= 3997 3998
spec 2570 412 2571
spec 3999 3929 4000
subst 3953 3955 3846 3996 4001
refl 3949
law 4003
subst 3952 3948 3846 4002 4004
+ 476 513
+ 460 894
= 4006 4007
spec 2570 409 2571
spec 4008 3930 4009
subst 3947 3949 3847 4005 4010
refl 3943
law 4012
subst 3946 3942 3847 4011 4013
+ 476 491
+ 458 894
= 4015 4016
spec 2570 407 2571
spec 4017 3931 4018
subst 3941 3943 3848 4014 4019
+ 423 448
+ 420 4021
+ 477 472
+ 476 4023
= 4024 894
= 4023 1
+ 423 447
+ 407 4027
+ 477 471
+ 458 4029
= 4030 491
= 4029 1
+ 423 446
+ 409 4033
+ 477 470
+ 460 4035
= 4036 513
= 4035 1
+ 423 445
+ 412 4039
+ 477 469
+ 461 4041
= 4042 556
= 4041 1
+ 423 444
+ 415 4045
+ 477 468
+ 463 4047
= 4048 614
= 4047 1
+ 423 443
+ 416 4051
+ 477 467
+ 421 4053
= 4054 689
= 4053 1
+ 423 442
+ 419 4057
+ 477 466
+ 408 4059
= 4060 780
= 4059 1
+ 423 422
+ 421 4063
+ 477 465
+ 464 4065
= 4066 693
spec 2386 422 2387
refl 4064
law 4069
subst 4067 4063 424 4068 4070
+ 477 693
+ 464 2307
= 4072 4073
spec 2400 421 2401
spec 4074 422 4075
subst 4062 4064 425 4071 4076
refl 4058
law 4078
subst 4061 4057 425 4077 4079
+ 477 780
+ 408 2307
= 4081 4082
spec 2400 419 2401
spec 4083 442 4084
subst 4056 4058 3927 4080 4085
refl 4052
law 4087
subst 4055 4051 3927 4086 4088
+ 477 689
+ 421 2307
= 4090 4091
spec 2400 416 2401
spec 4092 443 4093
subst 4050 4052 3928 4089 4094
refl 4046
law 4096
subst 4049 4045 3928 4095 4097
+ 477 614
+ 463 2307
= 4099 4100
spec 2400 415 2401
spec 4101 444 4102
subst 4044 4046 3929 4098 4103
refl 4040
law 4105
subst 4043 4039 3929 4104 4106
+ 477 556
+ 461 2307
= 4108 4109
spec 2400 412 2401
spec 4110 445 4111
subst 4038 4040 3930 4107 4112
refl 4034
law 4114
subst 4037 4033 3930 4113 4115
+ 477 513
+ 460 2307
= 4117 4118
spec 2400 409 2401
spec 4119 446 4120
subst 4032 4034 3931 4116 4121
refl 4028
law 4123
subst 4031 4027 3931 4122 4124
+ 477 491
+ 458 2307
= 4126 4127
spec 2400 407 2401
spec 4128 447 4129
subst 4026 4028 3932 4125 4130
refl 4022
law 4132
subst 4025 4021 3932 4131 4133
+ 478 1
+ 476 2307
= 4135 4136
+ 2094 1
= 4138 2566
all 4139
spec 23 420 218
spec 4140 423 4141
spec 4137 448 4142
subst 3926 4022 3933 4134 4143
subst 3926 3933 3848 4020 4144
refl 3922
law 4146
subst 3925 3921 3848 4145 4147
+ 479 1
+ 423 4135
= 4149 4150
spec 2449 449 2450
spec 4151 448 4152
subst 3843 3922 3849 4148 4153
subst 3843 3849 3765 3920 4154
refl 3839
law 4156
subst 3842 3838 3765 4155 4157
+ 480 1
+ 422 4149
= 4159 4160
spec 2601 450 2602
spec 4161 448 4162
subst 3760 3839 3766 4158 4163
subst 3760 3766 3714 3837 4164
refl 3756
law 4166
subst 3759 3755 3714 4165 4167
+ 481 1
+ 475 4159
= 4169 4170
+ 2166 1
= 4172 2669
all 4173
spec 23 414 218
spec 4174 451 4175
spec 4171 448 4176
subst 3711 3756 3715 4168 4177
subst 3711 3715 3665 3754 4178
refl 3707
law 4180
subst 3710 3706 3665 4179 4181
+ 482 1
+ 474 4169
= 4183 4184
spec 2686 452 2687
spec 4185 448 4186
subst 3662 3707 3666 4182 4187
subst 3662 3666 3625 3705 4188
refl 3658
law 4190
subst 3661 3657 3625 4189 4191
+ 483 1
+ 473 4183
= 4193 4194
+ 2216 1
= 4196 3640
all 4197
spec 23 411 218
spec 4198 453 4199
spec 4195 448 4200
subst 3623 3658 3626 4192 4201
subst 3623 3626 437 3656 4202
refl 3619
law 4204
subst 3622 3618 437 4203 4205
+ 415 4193
= 1183 4207
+ 2240 1
+ 463 8
= 4209 4210
all 4211
spec 23 405 218
spec 4212 454 4213
spec 4208 448 4214
subst 3617 3619 438 4206 4215
+ 455 325
+ 484 388
= 4218 1183
= 388 1
+ 448 0
add0 448
law 4222
+ 448 324
+ 472 387
= 4225 1162
= 387 1
* 455 0
mul0 455
law 4229
= 387 1189
refl 324
law 4232
subst 4231 197 455 2918 4233
subst 4227 4228 0 4230 4234
refl 4224
law 4236
subst 4226 324 0 4235 4237
+ 1 387
= 388 4239
= 377 1
* 448 51
* 472 51
= 4243 1
* 407 51
* 447 51
+ 4245 4246
* 458 51
* 471 51
+ 4248 4249
= 4250 1
+ 407 4246
+ 458 4249
= 4253 491
= 4249 1
* 409 51
* 446 51
+ 4256 4257
* 460 51
* 470 51
+ 4259 4260
= 4261 1
+ 409 4257
+ 460 4260
= 4264 513
= 4260 1
* 412 51
* 445 51
+ 4267 4268
* 461 51
* 469 51
+ 4270 4271
= 4272 1
+ 412 4268
+ 461 4271
= 4275 556
= 4271 1
* 444 51
+ 2005 4278
* 463 51
* 468 51
+ 4280 4281
= 4282 1
+ 415 4278
+ 463 4281
= 4285 614
= 4281 1
* 416 51
* 443 51
+ 4288 4289
* 421 51
* 467 51
+ 4291 4292
= 4293 1
+ 416 4289
+ 421 4292
= 4296 689
= 4292 1
* 419 51
* 442 51
+ 4299 4300
* 408 51
* 466 51
+ 4302 4303
= 4304 1
+ 419 4300
+ 408 4303
= 4307 780
= 4303 1
+ 4291 2049
* 464 51
* 465 51
+ 4311 4312
= 4313 1
+ 421 2049
+ 464 4312
= 4316 693
spec 53 422 218
refl 4315
law 4319
subst 4317 2049 422 4318 4320
+ 1 4312
= 4313 4322
spec 53 421 218
refl 4310
law 4325
subst 4323 4291 421 4324 4326
subst 4314 4315 442 4321 4327
* 466 1
* 464 1
+ 4330 2143
= 4329 4331
* 1075 1
* 898 1
+ 4334 56
= 4333 4335
all 4336
spec 77 421 218
spec 4337 422 4338
spec 4332 51 4339
subst 4309 4310 442 4328 4340
refl 4306
law 4342
subst 4308 4300 442 4341 4343
+ 1 4303
= 4304 4345
spec 53 419 218
refl 4301
law 4348
subst 4346 4299 419 4347 4349
subst 4305 4306 443 4344 4350
* 467 1
+ 1594 4329
= 4352 4353
* 1090 1
+ 1655 56
= 4355 4356
all 4357
spec 77 419 218
spec 4358 442 4359
spec 4354 51 4360
subst 4298 4301 443 4351 4361
refl 4295
law 4363
subst 4297 4289 443 4362 4364
+ 1 4292
= 4293 4366
spec 53 416 218
refl 4290
law 4369
subst 4367 4288 416 4368 4370
subst 4294 4295 444 4365 4371
* 468 1
* 421 1
+ 4374 4352
= 4373 4375
* 1105 1
+ 4330 56
= 4377 4378
all 4379
spec 77 416 218
spec 4380 443 4381
spec 4376 51 4382
subst 4287 4290 444 4372 4383
refl 4284
law 4385
subst 4286 4278 444 4384 4386
+ 1 4281
= 4282 4388
spec 53 415 218
refl 4279
law 4391
subst 4389 2005 415 4390 4392
subst 4283 4284 445 4387 4393
* 469 1
+ 2242 4373
= 4395 4396
* 1120 1
* 618 1
+ 4399 56
= 4398 4400
all 4401
spec 77 415 218
spec 4402 444 4403
spec 4397 51 4404
subst 4277 4279 445 4394 4405
refl 4274
law 4407
subst 4276 4268 445 4406 4408
+ 1 4271
= 4272 4410
spec 53 412 218
refl 4269
law 4413
subst 4411 4267 412 4412 4414
subst 4273 4274 446 4409 4415
* 470 1
* 461 1
+ 4418 4395
= 4417 4419
* 1135 1
* 559 1
+ 4422 56
= 4421 4423
all 4424
spec 77 412 218
spec 4425 445 4426
spec 4420 51 4427
subst 4266 4269 446 4416 4428
refl 4263
law 4430
subst 4265 4257 446 4429 4431
+ 1 4260
= 4261 4433
spec 53 409 218
refl 4258
law 4436
subst 4434 4256 409 4435 4437
subst 4262 4263 447 4432 4438
* 471 1
* 460 1
+ 4441 4417
= 4440 4442
* 1150 1
* 517 1
+ 4445 56
= 4444 4446
all 4447
spec 77 409 218
spec 4448 446 4449
spec 4443 51 4450
subst 4255 4258 447 4439 4451
refl 4252
law 4453
subst 4254 4246 447 4452 4454
+ 1 4249
= 4250 4456
spec 53 407 218
refl 4247
law 4459
subst 4457 4245 407 4458 4460
subst 4251 4252 448 4455 4461
* 472 1
* 458 1
+ 4464 4440
= 4463 4465
* 1165 1
* 495 1
+ 4468 56
= 4467 4469
all 4470
spec 77 407 218
spec 4471 447 4472
spec 4466 51 4473
subst 4244 4247 448 4462 4474
= 377 52
refl 323
law 4477
subst 4476 208 448 1988 4478
subst 4241 4242 448 4475 4479
refl 325
law 4481
subst 4240 323 448 4480 4482
subst 4220 4224 4221 4238 4483
subst 4220 4221 448 4223 4484
refl 4217
law 4486
subst 4219 325 448 4485 4487
+ 1 388
= 389 4489
= 334 1
+ 414 449
+ 411 4492
+ 417 418
+ 413 4494
+ 405 4495
+ 4493 4496
+ 475 478
+ 473 4498
+ 474 424
+ 415 4500
+ 4499 4501
= 4502 1
+ 405 453
+ 411 4504
+ 473 489
+ 415 554
= 4506 4507
spec 3644 405 3645
spec 4508 453 4509
+ 4492 4496
+ 411 4511
+ 4498 4501
+ 473 4513
= 4514 554
= 4513 1
+ 413 451
+ 405 4517
+ 414 4518
+ 474 480
+ 415 4520
+ 475 4521
= 4522 1
+ 414 4517
+ 405 4524
+ 475 4520
+ 415 4526
= 4527 489
+ 475 610
= 4529 2682
spec 2673 413 2674
spec 4530 451 4531
refl 4525
law 4533
subst 4528 4524 453 4532 4534
spec 2668 4517 2675
subst 4523 4525 4504 4535 4536
+ 449 4496
+ 414 4538
+ 478 4501
+ 475 4540
= 4541 612
= 4540 1
+ 417 2252
+ 413 4544
+ 405 4545
+ 420 4546
+ 422 2259
+ 474 4548
+ 415 4549
+ 476 4550
= 4551 1
+ 420 4545
+ 405 4553
+ 476 4549
+ 415 4555
= 4556 489
= 4555 1
+ 420 4544
+ 413 4559
+ 476 4548
+ 474 4561
= 4562 610
= 4561 1
+ 420 2252
+ 417 4565
+ 476 2259
+ 422 4567
= 4568 776
+ 476 778
+ 423 894
= 4570 4571
spec 2570 418 2571
spec 4572 423 4573
refl 4566
law 4575
subst 4569 4565 450 4574 4576
+ 476 776
= 4578 2597
spec 2570 417 2571
spec 4579 2252 4580
subst 4564 4566 451 4577 4581
refl 4560
law 4583
subst 4563 4559 451 4582 4584
spec 2565 4544 2572
subst 4558 4560 4517 4585 4586
refl 4554
law 4588
subst 4557 4553 4517 4587 4589
spec 2589 4545 2590
subst 4552 4554 4518 4590 4591
+ 423 4496
+ 420 4593
+ 477 4501
+ 476 4595
= 4596 894
= 4595 1
+ 423 4495
+ 405 4599
+ 477 4500
+ 415 4601
= 4602 489
= 4601 1
+ 423 4494
+ 413 4605
+ 477 424
+ 474 4607
= 4608 610
= 4607 1
+ 417 2897
+ 477 423
+ 422 4612
= 4613 776
refl 4611
law 4615
subst 4614 2897 2252 2898 4616
spec 2394 418 2402
subst 4610 4611 4544 4617 4618
refl 4606
law 4620
subst 4609 4605 4544 4619 4621
spec 2419 4494 2420
subst 4604 4606 4545 4622 4623
refl 4600
law 4625
subst 4603 4599 4545 4624 4626
spec 2437 4495 2438
subst 4598 4600 4546 4627 4628
refl 4594
law 4630
subst 4597 4593 4546 4629 4631
spec 4137 4496 4142
subst 4543 4594 4547 4632 4633
subst 4543 4547 4518 4592 4634
refl 4539
law 4636
subst 4542 4538 4518 4635 4637
+ 4498 1
+ 475 4135
= 4639 4640
spec 4174 449 4175
spec 4641 4496 4642
subst 4516 4539 4519 4638 4643
subst 4516 4519 4504 4537 4644
refl 4512
law 4646
subst 4515 4511 4504 4645 4647
+ 4499 1
+ 473 4639
= 4649 4650
spec 4198 4492 4199
spec 4651 4496 4652
subst 4503 4512 4505 4648 4653
subst 4503 4505 455 4510 4654
+ 4493 267
+ 4499 333
= 4657 4649
= 333 1
* 3357 17
* 3361 125
= 4661 1
* 1604 17
* 3356 17
+ 4663 4664
* 3360 125
+ 3375 4666
= 4667 1
+ 405 4664
+ 415 4666
= 4670 489
= 4666 1
* 1606 17
* 3355 17
+ 4673 4674
* 1782 125
* 3359 125
+ 4676 4677
= 4678 1
+ 413 4674
+ 474 4677
= 4681 610
= 4677 1
+ 185 182
+ 198 181
= 4685 1
+ 417 182
+ 422 181
= 4688 776
refl 4687
law 4690
subst 4689 182 418 2902 4691
= 4685 2906
refl 4684
law 4694
subst 4693 185 417 2874 4695
subst 4686 4687 4494 4692 4696
spec 3403 17 3410
subst 4683 4684 4494 4697 4698
refl 4680
law 4700
subst 4682 4674 4494 4699 4701
+ 1 4677
= 4678 4703
= 4676 1
* 5 188
* 17 342
= 4707 67
refl 4706
law 4709
subst 4708 188 406 1743 4710
spec 3427 17 3428
subst 4705 4706 413 4711 4712
refl 4675
law 4714
subst 4704 4673 413 4713 4715
subst 4679 4680 4495 4702 4716
spec 3437 17 3446
subst 4672 4675 4495 4717 4718
refl 4669
law 4720
subst 4671 4664 4495 4719 4721
+ 1 4666
= 4667 4723
= 3375 1
* 1 192
= 3419 56
refl 4726
law 4728
subst 4727 192 404 1898 4729
spec 3463 17 3464
subst 4725 4726 405 4730 4731
refl 4665
law 4733
subst 4724 4663 405 4732 4734
subst 4668 4669 4496 4722 4735
spec 3473 17 3480
subst 4662 4665 4496 4736 4737
* 3357 266
* 3361 264
= 4740 3471
refl 4739
law 4742
subst 4741 266 17 3230 4743
= 333 282
refl 267
law 4746
subst 4745 173 3357 3598 4747
subst 4659 4739 4660 4744 4748
subst 4659 4660 4496 4738 4749
refl 4656
law 4751
subst 4658 267 4496 4750 4752
+ 1 333
= 334 4754
= 281 1
* 3103 125
* 3107 159
= 4758 1
* 1622 125
* 3102 125
+ 4760 4761
* 1669 159
* 3106 159
+ 4763 4764
= 4765 1
+ 411 4761
+ 473 4764
= 4768 554
= 4764 1
* 1829 125
* 3101 125
+ 4771 4772
* 406 159
* 3105 159
+ 4774 4775
= 4776 1
+ 414 4772
+ 475 4775
= 4779 612
= 4775 1
+ 184 181
+ 380 378
= 4783 1
+ 420 181
+ 476 378
= 4786 894
refl 4785
law 4788
subst 4787 181 423 2908 4789
+ 1 378
= 4783 4791
refl 4782
law 4793
subst 4792 184 420 2880 4794
subst 4784 4785 449 4790 4795
spec 3148 125 3155
subst 4781 4782 449 4796 4797
refl 4778
law 4799
subst 4780 4772 449 4798 4800
+ 1 4775
= 4776 4802
= 4774 1
* 5 187
* 17 371
= 4806 67
refl 4805
law 4808
subst 4807 187 408 1749 4809
spec 3170 125 3171
subst 4804 4805 414 4810 4811
refl 4773
law 4813
subst 4803 4771 414 4812 4814
subst 4777 4778 4492 4801 4815
spec 3180 125 3187
subst 4770 4773 4492 4816 4817
refl 4767
law 4819
subst 4769 4761 4492 4818 4820
+ 1 4764
= 4765 4822
= 4763 1
* 1 191
* 5 368
= 4826 56
refl 4825
law 4828
subst 4827 191 410 1904 4829
spec 3204 125 3205
subst 4824 4825 411 4830 4831
refl 4762
law 4833
subst 4823 4760 411 4832 4834
subst 4766 4767 4493 4821 4835
spec 3214 125 3223
subst 4759 4762 4493 4836 4837
* 3103 264
* 3107 275
= 4840 3212
refl 4839
law 4842
subst 4841 264 125 3487 4843
= 281 284
refl 265
law 4846
subst 4845 166 3103 3343 4847
subst 4756 4839 4757 4844 4848
subst 4756 4757 4493 4838 4849
refl 268
law 4851
subst 4755 265 4493 4850 4852
subst 4491 4656 4497 4753 4853
subst 4491 4497 455 4655 4854
refl 327
law 4856
subst 4490 268 455 4855 4857
subst 390 4217 3615 4488 4858
subst 390 3615 438 4216 4859
subst 390 438 391 3614 4860
subst 390 391 328 403 4861
mp 329 363 4862
intro 4863
+ 52 395
+ 377 1189
= 4865 4866
= 1 386
subst 4868 197 208 218 2915
+ 323 321
refl 4870
law 4871
subst 4867 208 197 4869 4872
mp 326 4864 4873
mp 272 319 4874
mp 174 263 4875
intro 4876
mp 261 262 4877
intro 4878
mp 250 218 4879
intro 4880
gen 4881
mp 211 218 4882
intro 4883
dne 4884
mp 234 218 4885
intro 4886
gen 4887
mp 214 218 4888
intro 4889
dne 4890
intro 4891
mp 217 218 4892
* 369 1
+ 373 4894
+ 381 4895
+ 379 4896
* 372 1
+ 383 4898
+ 367 4899
+ 365 4900
= 4897 4901
imp 4902 86
all 4903
imp 4904 86
imp 4905 86
all 4906
imp 4907 86
* 162 168
+ 4909 378
* 167 168
+ 4911 364
* 219 168
* 235 159
+ 4913 4914
* 4915 5
* 235 168
+ 4917 368
* 4918 1
+ 4916 4919
+ 4912 4920
+ 4910 4921
* 160 168
+ 4923 371
* 158 168
+ 4925 366
* 4918 5
* 4915 1
+ 4927 4928
+ 4926 4929
+ 4924 4930
= 4922 4931
imp 4932 86
all 4933
imp 4934 86
imp 4935 86
all 4936
imp 4937 86
+ 382 4894
+ 381 4939
+ 379 4940
+ 370 4898
+ 367 4942
+ 365 4943
= 4941 4944
imp 4945 86
all 4946
imp 4947 86
spec 4936 5 218
spec 4946 1 218
* 166 125
* 173 17
+ 4951 4952
* 173 125
* 166 17
+ 4954 4955
= 4953 4956
+ 197 4956
+ 208 4956
= 4958 4959
+ 386 1
+ 376 1
= 4961 4962
= 386 376
imp 4963 4964
* 4915 125
* 4918 17
+ 4966 4967
+ 4912 4968
+ 4910 4969
+ 4970 1
= 4971 8
= 4970 5
imp 4972 4973
all 4974
spec 40 197 218
spec 4975 208 4976
spec 4965 4956 4977
mp 4960 4978 218
intro 4979
* 332 159
* 280 125
+ 4981 4982
+ 386 4983
= 4984 1
+ 208 4953
+ 376 4983
= 4962 4987
* 280 159
* 332 125
+ 4989 4990
= 1 4991
refl 4953
law 4993
subst 4992 4953 4956 218 4994
refl 4959
law 4996
subst 4988 4956 4953 4995 4997
+ 376 4991
= 1 4999
= 4999 1
+ 448 4953
+ 472 4991
= 5003 1162
= 4991 1
+ 4493 4952
+ 4499 4990
= 5007 4649
= 4990 1
= 4990 147
refl 4952
law 5011
subst 5010 173 3357 3598 5012
subst 5009 4660 4496 4738 5013
refl 5006
law 5015
subst 5008 4952 4496 5014 5016
+ 1 4990
= 4991 5018
= 4989 1
= 4989 1624
refl 4951
law 5022
subst 5021 166 3103 3343 5023
subst 5020 4757 4493 4838 5024
subst 5019 4951 4493 5025 4994
subst 5005 5006 4497 5017 5026
subst 5005 4497 455 4655 5027
refl 5002
law 5029
subst 5004 4953 455 5028 5030
+ 1 4991
= 4999 5032
refl 4986
law 5034
subst 5033 208 448 1988 5035
subst 5001 5002 456 5031 5036
subst 5001 456 438 1173 5037
subst 5000 4986 438 5038 5035
+ 455 4956
+ 484 4983
= 5041 1183
= 4983 1
+ 2933 4955
+ 2939 4982
= 5045 3090
= 4982 1
= 4982 147
refl 4955
law 5049
subst 5048 166 3103 3343 5050
subst 5047 3104 2936 3225 5051
refl 5044
law 5053
subst 5046 4955 2936 5052 5054
+ 1 4982
= 4983 5056
= 4981 1
= 4981 1624
refl 4954
law 5060
subst 5059 173 3357 3598 5061
subst 5058 3358 2933 3482 5062
refl 4956
law 5064
subst 5057 4954 2933 5063 5065
subst 5043 5044 2937 5055 5066
subst 5043 2937 448 3096 5067
refl 5040
law 5069
subst 5042 4956 448 5068 5070
+ 1 4983
= 4984 5072
refl 4958
law 5074
subst 5073 197 455 2918 5075
subst 4985 5040 3615 5071 5076
subst 4985 3615 438 4216 5077
subst 4985 438 4986 5039 5078
subst 4985 4986 4959 4998 5079
mp 4960 4980 5080
intro 5081
+ 1624 4990
+ 4981 147
= 5083 5084
= 1 280
subst 5086 166 173 218 3341
+ 4954 4952
refl 5088
law 5089
subst 5085 173 166 5087 5090
mp 4957 5082 5091
mp 209 4950 5092
intro 5093
mp 4948 4949 5094
intro 5095
mp 4938 218 5096
intro 5097
gen 5098
mp 176 218 5099
intro 5100
dne 5101
mp 4908 218 5102
intro 5103
gen 5104
mp 179 218 5105
intro 5106
dne 5107
intro 5108
mp 216 4893 5109
intro 5110
intro 5111
gen 5112
gen 5113
gen 5114
gen 5115
gen 5116
gen 5117
gen 5118
gen 5119
intro 5120
+ 159 1
= 5122 125
imp 5123 86
all 5124
imp 5125 86
imp 5126 86
= 126 159
imp 5128 86
all 5129
imp 5130 86
= 17 125
imp 5132 86
+ 145 144
+ 148 147
= 5134 5135
spec 111 1 218
mp 105 5137 218
+ 159 106
= 5139 168
* 125 106
+ 416 420
+ 5141 5142
+ 131 5142
= 5143 5144
= 5141 131
* 159 106
= 5147 5141
= 159 125
imp 5148 5149
* 168 106
= 5151 132
= 168 5
imp 5152 5153
all 5154
spec 140 125 218
spec 5155 17 5156
spec 5150 1 5157
* 159 6
+ 5159 1
* 125 6
+ 5161 1
= 5160 5162
= 5159 5161
imp 5163 5164
* 168 95
+ 5166 1
= 5167 8
= 5166 5
imp 5168 5169
all 5170
spec 40 5141 218
spec 5171 131 5172
spec 5165 5142 5173
mp 5145 5174 218
mp 5146 5158 5175
intro 5176
+ 421 476
+ 5159 5178
= 5179 1
* 125 5139
+ 416 5181
+ 168 6
* 159 5183
+ 421 5184
= 5185 1
* 17 5139
+ 420 5187
* 125 5183
+ 476 5189
= 5190 1
+ 17 5142
+ 145 5192
+ 5161 5178
= 1 5194
= 5194 1
+ 145 17
+ 5197 5142
+ 144 125
+ 5199 1
+ 144 126
= 5200 5201
+ 416 5
+ 5203 1
+ 416 8
= 5204 5205
all 5206
spec 23 145 218
spec 5207 17 5208
spec 5202 5142 5209
+ 1 5178
= 5194 5211
= 5161 1
+ 51 1
* 17 5214
+ 51 5
* 125 5216
= 5217 1
+ 17 145
+ 1 125
= 126 5220
spec 15 17 218
spec 5221 145 5222
* 17 51
+ 5224 67
* 125 51
+ 5226 1679
= 5227 1
+ 17 67
+ 125 1679
= 5230 126
refl 5229
law 5232
subst 5231 67 145 1685 5233
+ 1 1679
= 5227 5235
spec 53 17 218
refl 5225
law 5238
subst 5236 5224 17 5237 5239
subst 5228 5229 5219 5234 5240
* 125 5214
+ 5226 1618
= 5242 5243
* 159 8
+ 1620 1612
= 5245 5246
all 5247
spec 71 17 218
spec 5248 51 5249
spec 5244 1 5250
subst 5218 5225 5219 5241 5251
subst 5218 5219 5197 5223 5252
= 5161 1618
= 6 1
+ 1 51
spec 15 1 218
spec 14 51 5257
+ 5 51
= 1 5259
= 5259 1
+ 1 0
s 5262
+ 5 0
s 5264
= 5265 106
add0 1
law 5267
refl 5263
law 5269
subst 5266 5262 1 5268 5270
addS 1 0
law 5272
subst 5261 5263 106 5271 5273
refl 5256
law 5275
subst 5260 5256 106 5274 5276
subst 5255 5256 5214 5258 5277
refl 131
law 5279
subst 5254 106 5214 5278 5280
subst 5213 5215 5197 5253 5281
refl 5144
law 5283
subst 5212 131 5197 5282 5284
subst 5196 5198 5193 5210 5285
subst 5195 5144 5193 5286 5284
+ 17 416
+ 145 5288
+ 420 5289
+ 125 421
+ 144 5291
+ 476 5292
= 5293 1
+ 420 5288
+ 145 5295
+ 476 5291
+ 144 5297
+ 144 1
= 5298 5299
= 5297 1
+ 420 416
+ 17 5302
+ 476 421
+ 125 5304
= 5305 126
spec 2557 416 2558
refl 5303
law 5308
subst 5306 5302 5142 5307 5309
+ 476 126
+ 125 894
= 5311 5312
spec 2570 17 2571
spec 5313 416 5314
subst 5301 5303 5192 5310 5315
refl 5296
law 5317
subst 5300 5295 5192 5316 5318
+ 476 5299
+ 144 894
= 5320 5321
spec 2570 145 2571
spec 5322 5288 5323
subst 5294 5296 5193 5319 5324
= 5190 894
= 5189 1
+ 1 159
+ 51 5328
* 17 5329
+ 5 168
+ 51 5331
* 125 5332
= 5333 1
+ 145 416
+ 17 5335
+ 125 5299
= 5337 5201
+ 159 8
+ 5 5122
= 5339 5340
all 5341
spec 34 17 218
spec 5342 145 5343
spec 5338 416 5344
* 17 5328
+ 5224 5346
* 125 5331
+ 5226 5348
= 5349 1
+ 17 5346
+ 125 5348
= 5352 126
= 5348 1
+ 67 416
+ 1679 421
+ 1 421
= 5356 5357
refl 5355
law 5359
subst 5358 67 145 1685 5360
* 125 8
+ 1679 1618
= 5362 5363
spec 5248 1 5249
spec 5364 159 5365
subst 5354 5355 5335 5361 5366
refl 5351
law 5368
subst 5353 5346 5335 5367 5369
+ 1 5348
= 5349 5371
refl 5347
law 5373
subst 5372 5224 17 5237 5374
subst 5350 5351 5336 5370 5375
spec 5244 5328 5250
subst 5334 5347 5336 5376 5377
subst 5334 5336 5289 5345 5378
= 5189 1618
= 5183 1
+ 159 5214
+ 168 5216
= 5383 1
+ 51 5122
+ 168 5
+ 51 5386
= 5387 5214
spec 3298 1 3299
refl 5385
law 5390
subst 5388 5122 5328 5389 5391
+ 168 5214
+ 51 3296
= 5393 5394
spec 3311 51 3312
spec 5395 1 5396
subst 5384 5385 5329 5392 5397
= 5183 3296
refl 5139
law 5400
subst 5399 106 5214 5278 5401
subst 5381 5382 5329 5398 5402
refl 5187
law 5404
subst 5380 5139 5329 5403 5405
subst 5327 5330 5289 5379 5406
refl 5188
law 5408
subst 5326 5187 5289 5407 5409
subst 5191 5290 5193 5325 5410
subst 5191 5193 5144 5287 5411
+ 421 1612
+ 476 1618
= 5413 5414
= 1 5183
subst 5416 5139 168 218 5401
subst 5415 168 5139 5417 218
subst 5186 5188 5144 5412 5418
+ 125 420
+ 416 5420
+ 147 5421
= 1 5185
+ 147 5420
+ 416 5424
+ 1610 1
+ 421 5426
+ 1610 689
= 5427 5428
spec 696 147 697
spec 5429 5420 5430
= 5185 689
= 5184 1
* 125 5329
* 159 5332
= 5435 1
+ 147 420
+ 125 5437
+ 159 5426
+ 1610 5122
= 5439 5440
+ 168 8
+ 5 3296
= 5442 5443
all 5444
spec 34 125 218
spec 5445 147 5446
spec 5441 420 5447
* 125 5328
+ 5226 5449
* 159 51
* 159 5331
+ 5451 5452
= 5453 1
+ 125 5449
+ 159 5452
= 5456 5122
= 5452 1
+ 1618 420
+ 1620 476
= 5460 2556
refl 5459
law 5462
subst 5461 1618 147 1627 5463
* 168 8
+ 1635 1930
= 5465 5466
all 5467
spec 71 125 218
spec 5468 1 5469
spec 5247 159 5470
subst 5458 5459 5437 5464 5471
refl 5455
law 5473
subst 5457 5449 5437 5472 5474
+ 1 5452
= 5453 5476
spec 53 125 218
refl 5450
law 5479
subst 5477 5226 125 5478 5480
subst 5454 5455 5438 5475 5481
* 159 5214
+ 5451 1612
= 5483 5484
spec 5468 51 5469
spec 5485 5328 5486
subst 5436 5450 5438 5482 5487
subst 5436 5438 5424 5448 5488
= 5184 1612
refl 5181
law 5491
subst 5490 5139 5329 5403 5492
subst 5433 5434 5424 5489 5493
refl 5182
law 5495
subst 5432 5181 5424 5494 5496
subst 5186 5425 5422 5431 5497
subst 5423 5182 5422 5498 5496
+ 147 125
+ 5500 5142
+ 1610 159
+ 5502 5178
= 5503 1
+ 125 5142
+ 147 5505
+ 159 5178
+ 1610 5507
= 5508 5426
+ 159 689
+ 421 5122
= 5510 5511
spec 5445 416 5446
spec 5512 420 5513
refl 5506
law 5515
subst 5509 5505 5421 5514 5516
+ 5502 1
= 5518 5440
+ 417 5
+ 5520 1
+ 417 8
= 5521 5522
all 5523
spec 23 147 218
spec 5524 125 5525
spec 5519 5142 5526
subst 5504 5506 5422 5517 5527
= 5179 5211
= 5159 1
* 159 5216
= 5531 1
+ 125 147
= 5122 5328
spec 15 125 218
spec 5534 147 5535
+ 5451 1620
= 5537 1
+ 125 1618
+ 159 1620
= 5540 5122
refl 5539
law 5542
subst 5541 1618 147 1627 5543
+ 1 1620
= 5537 5545
refl 5243
law 5547
subst 5546 5226 125 5478 5548
subst 5538 5539 5533 5544 5549
spec 5485 1 5486
subst 5532 5243 5533 5550 5551
subst 5532 5533 5500 5536 5552
= 5159 1612
refl 5141
law 5555
subst 5554 106 5214 5278 5556
subst 5530 5242 5500 5553 5557
refl 5143
law 5559
subst 5529 5141 5500 5558 5560
subst 5180 5501 5422 5528 5561
subst 5180 5422 5182 5499 5562
subst 5180 5182 5144 5419 5563
mp 5145 5177 5564
intro 5565
= 3296 167
= 1 6
= 1 17
refl 5
law 5570
subst 5569 5 106 218 5571
refl 106
law 5573
subst 5568 106 5 5572 5574
subst 5567 5 106 5575 218
mp 5140 5566 5576
mp 142 218 5577
intro 5578
gen 5579
mp 109 5138 5580
intro 5581
dne 5582
intro 5583
= 125 159
= 159 1
= 159 5122
= 1 5
refl 1
law 5589
subst 5588 1 0 218 5590
= 1 275
refl 264
law 5593
subst 5592 264 125 3487 5594
subst 5587 0 1 5591 5595
subst 5586 126 159 218 5596
mp 5585 218 5597
intro 5598
mp 105 5584 5599
mp 37 218 5600
intro 5601
gen 5602
mp 5130 218 5603
intro 5604
dne 5605
intro 5606
+ 144 416
= 5608 1
+ 416 144
= 5610 1
+ 1834 1610
= 1 5612
+ 1834 1
+ 1 1834
= 5614 5615
spec 15 148 218
spec 5616 147 5617
refl 5135
law 5619
subst 5613 5135 149 5618 5620
subst 5611 149 5135 5621 218
= 1 5610
+ 416 1
+ 1 416
= 5624 5625
spec 15 144 218
spec 5626 145 5627
refl 146
law 5629
subst 5623 146 5134 5628 5630
subst 5609 146 5135 5622 5631
mp 5136 5607 5632
intro 5633
= 1 125
refl 17
law 5636
subst 5635 17 125 218 5637
mp 142 218 5638
intro 5639
mp 5133 5634 5640
intro 5641
= 3296 5
imp 5643 86
all 5644
imp 5645 86
imp 5646 86
= 8 168
imp 5648 86
all 5649
imp 5650 86
imp 5647 5651
spec 119 125 218
spec 5652 17 5653
mp 5127 5654 218
mp 5131 5642 5655
mp 151 218 5656
intro 5657
+ 168 106
= 5659 159
+ 421 417
+ 131 5661
+ 5141 5661
= 5662 5663
= 131 5141
= 5141 5147
imp 5666 5585
= 5147 132
= 159 5
imp 5668 5669
all 5670
spec 140 17 218
spec 5671 125 5672
spec 5667 1 5673
= 5162 5160
= 5161 5159
imp 5675 5676
* 159 95
+ 5678 1
= 5679 8
= 5678 5
imp 5680 5681
all 5682
spec 40 131 218
spec 5683 5141 5684
spec 5677 5661 5685
mp 5664 5686 218
mp 5665 5674 5687
subst 5635 17 125 5688 5637
intro 5689
+ 464 422
+ 5161 5691
= 5692 1
* 17 5659
+ 421 5694
+ 167 6
* 125 5696
+ 464 5697
= 5698 1
* 125 5659
+ 417 5700
* 159 5696
+ 422 5702
= 5703 1
+ 417 5291
+ 147 5705
+ 5159 5691
= 1 5707
= 5707 1
+ 417 421
+ 5500 5710
+ 422 464
+ 5502 5712
= 5713 1
+ 125 5710
+ 147 5715
+ 159 5712
+ 1610 5717
= 5718 5426
+ 159 776
+ 422 5122
= 5720 5721
spec 5445 417 5446
spec 5722 421 5723
refl 5716
law 5725
subst 5719 5715 5705 5724 5726
spec 5519 5710 5526
subst 5714 5716 5706 5727 5728
+ 5500 5661
+ 5502 5691
= 5731 5518
spec 1475 417 1476
refl 5730
law 5734
subst 5732 5661 5710 5733 5735
+ 1 5691
= 5707 5737
refl 5663
law 5739
subst 5738 5141 5500 5558 5740
subst 5709 5730 5711 5736 5741
subst 5709 5711 5706 5729 5742
subst 5708 5663 5706 5743 5740
+ 147 5291
+ 417 5745
+ 422 5426
+ 1610 776
= 5747 5748
spec 2502 147 2503
spec 5749 5291 5750
= 5703 776
= 5702 1
+ 51 3297
* 125 5754
+ 5 167
+ 51 5756
* 159 5757
= 5758 1
+ 147 421
+ 125 5760
spec 5441 421 5447
* 125 3297
+ 5226 5763
* 159 5756
+ 5451 5765
= 5766 1
+ 125 5763
+ 159 5765
= 5769 5122
= 5765 1
+ 1618 421
+ 1620 464
= 5773 1474
refl 5772
law 5775
subst 5774 1618 147 1627 5776
spec 5247 168 5470
subst 5771 5772 5760 5777 5778
refl 5768
law 5780
subst 5770 5763 5760 5779 5781
+ 1 5765
= 5766 5783
refl 5764
law 5785
subst 5784 5226 125 5478 5786
subst 5767 5768 5761 5782 5787
spec 5485 3297 5486
subst 5759 5764 5761 5788 5789
subst 5759 5761 5745 5762 5790
= 5702 1612
= 5696 1
+ 167 5216
= 5794 1
+ 51 3149
= 5796 5214
spec 3554 1 3555
refl 5394
law 5799
subst 5797 3296 3297 5798 5800
+ 167 5214
+ 51 3308
= 5802 5803
spec 3566 51 3567
spec 5804 1 5805
subst 5795 5394 5754 5801 5806
= 5696 3308
refl 5659
law 5809
subst 5808 106 5214 5278 5810
subst 5793 5393 5754 5807 5811
refl 5700
law 5813
subst 5792 5659 5754 5812 5814
subst 5753 5755 5745 5791 5815
refl 5701
law 5817
subst 5752 5700 5745 5816 5818
subst 5704 5746 5706 5751 5819
subst 5704 5706 5663 5744 5820
+ 464 1618
+ 422 1612
= 5822 5823
= 1 5696
subst 5825 5659 159 218 5810
subst 5824 159 5659 5826 218
subst 5699 5701 5663 5821 5827
+ 17 5710
+ 145 5829
= 1 5698
+ 17 417
+ 145 5832
+ 421 5833
+ 125 422
+ 144 5835
+ 464 5836
= 5837 1
+ 421 5832
+ 145 5839
+ 464 5835
+ 144 5841
= 5842 5299
= 5841 1
+ 17 5661
+ 125 5691
= 5846 126
refl 5845
law 5848
subst 5847 5661 5710 5733 5849
+ 464 126
+ 125 693
= 5851 5852
spec 903 17 904
spec 5853 417 5854
subst 5844 5845 5829 5850 5855
refl 5840
law 5857
subst 5843 5839 5829 5856 5858
+ 464 5299
+ 144 693
= 5860 5861
spec 903 145 904
spec 5862 5832 5863
subst 5838 5840 5830 5859 5864
= 5698 693
= 5697 1
* 17 5754
* 125 5757
= 5869 1
+ 145 417
+ 17 5871
spec 5338 417 5344
* 17 3297
+ 5224 5874
* 125 5756
+ 5226 5876
= 5877 1
+ 17 5874
+ 125 5876
= 5880 126
= 5876 1
+ 67 417
+ 1679 422
+ 1 422
= 5884 5885
refl 5883
law 5887
subst 5886 67 145 1685 5888
spec 5364 168 5365
subst 5882 5883 5871 5889 5890
refl 5879
law 5892
subst 5881 5874 5871 5891 5893
+ 1 5876
= 5877 5895
refl 5875
law 5897
subst 5896 5224 17 5237 5898
subst 5878 5879 5872 5894 5899
spec 5244 3297 5250
subst 5870 5875 5872 5900 5901
subst 5870 5872 5833 5873 5902
= 5697 1618
refl 5694
law 5905
subst 5904 5659 5754 5812 5906
subst 5867 5868 5833 5903 5907
refl 5695
law 5909
subst 5866 5694 5833 5908 5910
subst 5699 5834 5830 5865 5911
subst 5831 5695 5830 5912 5910
+ 5197 5710
spec 5202 5710 5209
+ 5197 5661
+ 5199 5691
= 5917 5200
refl 5916
law 5919
subst 5918 5661 5710 5733 5920
= 5692 5737
refl 5662
law 5923
subst 5922 131 5197 5282 5924
subst 5693 5916 5914 5921 5925
subst 5693 5914 5830 5915 5926
subst 5693 5830 5695 5913 5927
subst 5693 5695 5663 5828 5928
mp 5664 5690 5929
intro 5930
= 3308 168
subst 5932 5 106 5575 218
mp 5660 5931 5933
mp 142 218 5934
intro 5935
gen 5936
mp 109 5138 5937
intro 5938
dne 5939
intro 5940
= 168 1
= 168 3296
= 1 291
add0 159
law 5945
refl 275
law 5947
subst 5944 275 159 5946 5948
subst 5943 0 1 5591 5949
subst 5942 5122 125 218 5950
mp 5149 218 5951
intro 5952
mp 105 5941 5953
mp 37 218 5954
intro 5955
gen 5956
mp 5125 218 5957
intro 5958
dne 5959
mp 151 218 5960
intro 5961
mp 5127 5658 5962
intro 5963
dne 5964
intro 5965
intro 5966
gen 5967
gen 5968
gen 5969
gen 5970
mp 157 5121 5971
intro 5972
imp 130 86
= 132 131
= 25 125
imp 5976 86
all 5977
imp 5978 86
imp 5665 5132
imp 5131 5980
= 5122 17
imp 5982 86
all 5983
imp 5984 86
= 5141 132
= 125 5
imp 5986 5987
imp 5985 5988
all 5989
spec 137 5 218
spec 5990 17 5991
spec 5981 1 5992
= 5122 5
imp 5994 86
all 5995
imp 5996 86
imp 5997 86
= 8 159
imp 5999 86
all 6000
imp 6001 86
imp 5998 6002
spec 119 17 218
spec 6003 5 6004
mp 5974 6005 218
mp 5979 5993 6006
= 1 5161
subst 6008 131 132 218 5280
mp 5975 6007 6009
subst 5569 5 17 6010 5571
mp 37 218 6011
intro 6012
imp 5146 142
imp 5126 6014
= 3296 17
imp 6016 86
all 6017
imp 6018 86
imp 6019 5670
all 6020
spec 137 17 218
spec 6021 5 6022
spec 6015 1 6023
mp 130 6024 218
mp 133 6025 218
mp 37 218 6026
intro 6027
mp 5974 6013 6028
intro 6029
dne 6030
intro 6031
gen 6032
gen 6033
gen 6034
mp 141 5973 6035
intro 6036
* 1 6
= 6038 0
subst 5586 126 17 218 5596
intro 6040
+ 61 1
= 6042 0
+ 148 1
= 6044 0
imp 6045 104
spec 123 61 218
spec 6046 1 6047
+ 148 5
= 6049 1
* 5 95
= 1 6051
mulS 1 5
law 6053
refl 6038
law 6055
subst 6052 6038 6042 6054 6056
subst 6050 6038 0 218 6057
mp 6043 6048 6058
mp 104 6041 6059
intro 6060
+ 5161 6038
+ 5161 0
= 6062 6063
+ 1 6051
= 6065 5262
= 6051 0
imp 6066 6067
s 125
* 17 6069
+ 1 6070
= 6071 13
= 6070 5
imp 6072 6073
all 6074
spec 46 6038 218
spec 6075 0 6076
spec 6068 5161 6077
+ 5678 6051
= 6079 1
* 126 6
+ 159 5
* 6082 95
= 6083 1
* 17 6
* 125 95
= 6086 1
+ 5678 0
= 1 6088
add0 5161
law 6090
refl 6063
law 6092
subst 6089 6063 5161 6091 6093
= 1 5678
refl 5161
law 6096
subst 6095 5161 6085 218 6097
subst 6087 5161 6063 6094 6098
* 1 95
= 6083 6100
refl 6081
law 6102
subst 6101 126 17 218 6103
subst 6084 6085 6063 6099 6104
+ 61 5199
+ 1 6106
= 1 6083
* 5220 5216
+ 5 159
+ 51 17
* 6110 6111
= 6112 1
+ 1 61
+ 6114 5199
+ 5 148
+ 6116 1
+ 5 6044
= 6117 6118
spec 23 1 218
spec 22 61 6120
spec 6119 5199 6121
* 1 5216
+ 6123 5217
* 5 6111
* 159 6111
+ 6125 6126
= 6127 1
+ 6114 5217
+ 6116 6126
= 6130 6117
= 6126 1
+ 125 144
spec 5534 144 5535
+ 5451 202
= 6135 1
+ 159 202
= 6137 5122
refl 5230
law 6139
subst 6138 1679 144 1796 6140
+ 1 202
= 6135 6142
refl 5227
law 6144
subst 6143 5226 125 5478 6145
subst 6136 5230 6133 6141 6146
spec 5485 5 5486
subst 6132 5227 6133 6147 6148
subst 6132 6133 5199 6134 6149
refl 6129
law 6151
subst 6131 5217 5199 6150 6152
+ 1 6126
= 6127 6154
= 6125 1
+ 52 61
* 5 51
+ 6158 148
+ 1 148
= 6159 6160
spec 53 1 218
refl 6157
law 6163
subst 6161 52 1 6162 6164
* 5 5214
+ 6158 56
= 6166 6167
spec 71 1 218
spec 70 51 6169
spec 6168 5 6170
subst 6156 6157 6114 6165 6171
refl 6124
law 6173
subst 6155 6123 6114 6172 6174
subst 6128 6129 6115 6153 6175
* 6110 1
+ 56 1612
= 6177 6178
spec 77 1 218
spec 76 125 6180
spec 6179 5216 6181
subst 6113 6124 6115 6176 6182
subst 6113 6115 6107 6122 6183
* 5220 6
* 6110 95
= 6186 6177
= 95 1
= 25 42
spec 15 5 218
spec 6189 51 6190
+ 17 51
= 1 6192
= 6192 1
s 266
= 6195 106
add0 5
law 6197
refl 5265
law 6199
subst 6196 5264 5 6198 6200
addS 5 0
law 6202
subst 6194 5265 6 6201 6203
refl 5259
law 6205
subst 6193 5259 6 6204 6206
subst 6188 5259 5216 6191 6207
refl 6185
law 6209
subst 6187 6 5216 6208 6210
spec 5534 1 5535
subst 6101 126 5220 6212 6103
subst 6084 6185 6109 6211 6213
subst 6084 6109 6107 6184 6214
subst 6108 6081 6107 6215 6103
+ 5199 6114
+ 416 159
+ 6218 6116
= 6219 1
+ 61 125
+ 1 6221
+ 144 6222
+ 148 159
+ 5 6224
+ 416 6225
= 6226 1
+ 144 6221
+ 1 6228
+ 416 6224
+ 5 6230
= 6231 8
+ 416 6044
+ 148 5624
= 6233 6234
+ 421 8
+ 5 689
= 6236 6237
all 6238
spec 34 144 218
spec 6239 61 6240
spec 6235 125 6241
refl 6229
law 6243
subst 6232 6228 6106 6242 6244
+ 5 5624
= 5205 6246
spec 6239 1 6240
spec 6247 6221 6248
subst 6227 6229 6107 6245 6249
+ 125 6114
+ 144 6251
+ 159 6116
+ 416 6253
= 6254 5624
= 6253 1
+ 125 61
+ 1 6257
+ 159 148
+ 5 6259
= 6260 8
spec 5534 61 5535
refl 6258
law 6263
subst 6261 6257 6221 6262 6264
spec 5445 1 5446
spec 5341 61 6266
subst 6256 6258 6222 6265 6267
refl 6252
law 6269
subst 6255 6251 6222 6268 6270
+ 6218 1
+ 416 5122
= 6272 6273
+ 421 5
+ 6275 1
= 6276 6236
all 6277
spec 23 144 218
spec 6278 125 6279
spec 6274 6114 6280
subst 6220 6252 6223 6271 6281
subst 6220 6223 6107 6250 6282
+ 5199 6038
+ 6218 6051
= 6285 6272
= 6051 1
= 6051 56
subst 6288 6 5216 6208 6056
subst 6287 6123 6114 6172 6289
refl 6284
law 6291
subst 6286 6038 6114 6290 6292
= 6079 6065
= 5678 1
= 5678 1612
subst 6296 6 5216 6208 6097
subst 6295 5217 5199 6150 6297
refl 6062
law 6299
subst 6294 5161 5199 6298 6300
subst 6080 6284 6217 6293 6301
subst 6080 6217 6107 6283 6302
subst 6080 6107 6081 6216 6303
subst 6080 6081 6063 6105 6304
mp 6064 6078 6305
mp 6039 6061 6306
mp 142 218 6307
intro 6308
gen 6309
mp 129 218 6310
intro 6311
dne 6312
intro 6313
intro 6314
gen 6315
gen 6316
gen 6317
mp 138 6037 6318
intro 6319
+ 5 106
= 6321 0
= 106 0
imp 6322 6323
imp 122 6324
all 6325
= 5262 0
= 0 0
imp 6327 6328
ind 122
refl 0
law 6331
intro 6332
mp 6329 6330 6333
= 9 0
nz 8
law 6336
s 18
= 6338 1
+ 17 6
= 1 6340
addS 5 1
law 6342
refl 6321
law 6344
subst 6341 6321 9 6343 6345
subst 6339 6321 0 218 6346
mp 6335 6337 6347
intro 6348
dne 6349
intro 6350
intro 6351
gen 6352
mp 6326 6334 6353
gen 6354
mp 124 6320 6355
intro 6356
= 96 5
imp 6358 86
all 6359
imp 6360 86
imp 6361 86
= 8 95
imp 6363 86
all 6364
imp 6365 86
imp 6362 6366
all 6367
imp 119 6368
all 6369
imp 89 86
imp 121 86
all 6372
imp 6373 86
imp 6371 6374
all 6375
ind 119
spec 89 1 218
mp 89 218 6378
intro 6379
dne 6380
intro 6381
gen 6382
mp 6376 6377 6383
= 25 6069
imp 6385 86
all 6386
imp 6387 86
s 159
= 8 6389
imp 6390 86
all 6391
imp 6392 86
= 8 125
imp 6394 86
all 6395
imp 6396 86
spec 102 1 218
spec 101 17 6398
= 126 5
imp 6400 86
all 6401
imp 6402 86
imp 6403 86
spec 6003 1 218
+ 6069 1
= 6406 17
imp 6407 86
all 6408
imp 6409 86
+ 6389 1
= 6411 5
imp 6412 86
all 6413
imp 6414 86
= 6411 6
imp 6416 86
all 6417
imp 6418 86
imp 5997 6419
spec 102 17 218
spec 6420 1 6421
mp 6403 6422 218
subst 6415 106 5 5572 6423
mp 6410 218 6424
intro 6425
mp 6404 6405 6426
mp 6397 6399 6427
subst 6393 106 5 5572 6428
mp 6388 218 6429
intro 6430
gen 6431
mp 109 5138 6432
intro 6433
dne 6434
mp 6366 218 6435
intro 6436
= 8 6069
imp 6438 86
all 6439
imp 6440 86
spec 89 6 218
subst 6441 0 1 5591 6442
mp 6366 218 6443
intro 6444
mp 105 6437 6445
intro 6446
dne 6447
intro 6448
gen 6449
intro 6450
gen 6451
mp 6370 6384 6452
mp 120 6357 6453
intro 6454
imp 6323 86
= 6 106
imp 6457 86
all 6458
imp 6459 86
imp 6456 6460
imp 111 6461
all 6462
imp 6328 86
= 0 106
imp 6465 86
all 6466
imp 6467 86
imp 6464 6468
ind 111
mp 6328 218 6332
intro 6471
dne 6472
intro 6473
mp 6469 6470 6474
= 106 106
spec 6458 1 218
mp 6476 6477 5574
intro 6478
intro 6479
intro 6480
gen 6481
mp 6463 6475 6482
mp 112 6455 6483
intro 6484
= 6406 95
imp 6486 86
all 6487
imp 6488 86
spec 6487 1 218
+ 6069 5
= 6491 106
+ 125 5
= 1 6493
refl 25
law 6495
subst 6494 25 5 218 6496
subst 5569 5 25 6497 5571
= 6491 1
+ 51 42
s 25
s 6493
= 1 6502
= 6502 1
+ 42 51
+ 5 125
+ 6506 51
= 6507 1
+ 1 6111
+ 5 5214
+ 51 8
= 6510 6511
spec 34 1 218
spec 33 51 6513
spec 6512 17 6514
+ 1 6192
+ 125 51
+ 5 6517
= 6518 8
spec 5221 51 5222
refl 6516
law 6521
subst 6519 6192 6111 6520 6522
+ 6506 1
+ 5 126
= 6524 6525
spec 22 17 6120
spec 6526 51 6527
subst 6508 6516 6509 6523 6528
subst 6508 6509 6500 6515 6529
s 42
= 1 6507
+ 42 0
s 6533
+ 6506 0
s 6535
= 6536 106
add0 42
law 6538
refl 6534
law 6540
subst 6537 6533 42 6539 6541
addS 42 0
law 6543
subst 6508 6534 6531 6542 6544
refl 6505
law 6546
subst 6532 6505 6531 6545 6547
= 6502 106
spec 5221 1 5222
refl 6501
law 6551
subst 6549 25 42 6550 6552
subst 6504 6531 6505 6548 6553
subst 6504 6505 6500 6530 6554
subst 6503 6501 6500 6555 6552
+ 6111 1
+ 51 125
+ 6558 5
= 6559 1
+ 51 25
+ 51 6493
= 6562 5214
refl 6561
law 6564
subst 6563 25 42 6550 6565
+ 6558 1
+ 51 126
= 6567 6568
+ 5216 1
= 6570 6511
all 6571
spec 23 51 218
spec 6572 17 6573
spec 6569 1 6574
subst 6560 6561 6500 6566 6575
= 6491 13
= 6069 1
= 1 6517
= 6517 1
s 264
= 6581 106
refl 6195
law 6583
subst 6582 266 17 3230 6584
addS 17 0
law 6586
subst 6580 6195 95 6585 6587
refl 6192
law 6589
subst 6579 6192 95 6588 6590
subst 6578 6192 6111 6520 6591
refl 96
law 6593
subst 6577 95 6111 6592 6594
subst 6499 6557 6500 6576 6595
subst 6499 6500 6501 6556 6596
subst 6492 25 5 6498 6597
mp 97 6490 6598
intro 6599
mp 6489 218 6600
intro 6601
gen 6602
mp 93 218 6603
intro 6604
dne 6605
intro 6606
gen 6607
gen 6608
mp 103 6485 6609
intro 6610
spec 87 1 218
spec 3 1 218
mp 3 6612 6613
intro 6614
gen 6615
mp 90 6611 6616
intro 6617
* 66 106
* 17 132
= 6619 6620
imp 81 6621
all 6622
* 56 0
* 5 1189
= 6624 6625
ind 81
* 66 0
= 6628 1
= 0 1
* 5 0
* 17 0
= 6632 67
= 1 6631
mul0 1
law 6635
refl 1189
law 6637
subst 6634 1189 0 6636 6638
refl 6631
law 6640
subst 6633 0 1189 6639 6641
= 1 6632
mul0 5
law 6644
subst 6643 6631 0 6645 6641
subst 6630 6631 6625 6642 6646
mul0 56
law 6648
subst 6629 0 6625 6647 6649
mp 6626 6627 6650
* 1841 6
= 6652 1
+ 79 66
* 1841 5
+ 6655 1841
= 6656 1
+ 80 66
* 125 66
+ 6659 1841
= 6660 1
+ 56 5
* 17 6662
+ 66 17
* 125 6664
= 6665 1618
= 1 6085
mulS 5 1
law 6668
refl 132
law 6670
subst 6667 132 6662 6669 6671
refl 6663
law 6673
subst 6666 6662 132 6672 6674
= 1 6665
+ 66 1
* 125 6677
+ 6659 1618
= 6678 6679
spec 5248 56 5249
spec 6680 5 6681
subst 6676 6663 6658 6682 6674
subst 6661 6663 6620 6675 6683
+ 1 1841
= 6656 6685
refl 6654
law 6687
subst 6686 79 80 218 6688
subst 6657 6658 6620 6684 6689
mulS 66 1
law 6691
subst 6653 6654 6620 6690 6692
intro 6693
gen 6694
mp 6623 6651 6695
gen 6696
gen 6697
mp 84 6618 6698
intro 6699
+ 125 17
* 6701 5
= 6702 1
* 1 18
* 5 6701
= 6705 1
+ 145 61
+ 144 148
= 6708 1
+ 67 61
+ 1679 148
+ 1679 1
= 6711 6712
spec 63 1 218
spec 62 5 6714
refl 6710
law 6716
subst 6713 61 56 6715 6717
= 6708 6160
spec 62 17 6714
refl 6707
law 6721
subst 6719 145 67 6720 6722
subst 6709 6710 74 6718 6723
* 5 126
+ 144 56
= 6725 6726
spec 70 17 6169
spec 6727 5 6728
subst 6706 6707 74 6724 6729
* 6701 1
* 1 6701
= 6731 6732
spec 63 18 218
spec 6733 1 6734
subst 6703 6704 74 6730 6735
gen 6736
gen 6737
gen 6738
mp 78 6700 6739
intro 6740
* 17 6321
+ 66 131
= 6742 6743
imp 69 6744
all 6745
* 5 5262
+ 56 6631
= 6747 6748
ind 69
* 17 5264
= 6751 1
= 66 1
+ 56 0
+ 66 0
= 6755 6677
refl 6754
law 6757
subst 6756 0 6631 6646 6758
= 1 6755
add0 56
law 6761
subst 6760 6754 56 6762 6758
subst 6753 6754 6748 6759 6763
= 6751 67
refl 6747
law 6766
subst 6765 5262 1 5268 6767
subst 6752 56 6748 6764 6768
mp 6749 6750 6769
* 125 6340
= 6771 1
* 17 9
* 125 6338
= 6774 1
+ 65 17
* 125 18
+ 6777 125
= 6778 1
+ 68 17
+ 1841 1679
+ 6781 125
= 6782 1
+ 67 17
+ 66 6784
+ 1679 125
+ 1841 6786
+ 1841 1
= 6787 6788
mulS 17 1
law 6790
subst 6008 131 6784 6791 5280
refl 6785
law 6793
subst 6789 6784 131 6792 6794
+ 6781 1
+ 1841 6712
= 6796 6797
+ 184 5
+ 6799 1
+ 184 8
= 6800 6801
all 6802
spec 23 66 218
spec 6803 67 6804
spec 6798 17 6805
subst 6783 6785 6743 6795 6806
= 6778 5220
refl 6776
law 6809
subst 6808 65 68 218 6810
subst 6779 6780 6743 6807 6811
mulS 17 8
law 6813
subst 6775 6776 6743 6812 6814
= 6771 1618
refl 6742
law 6817
subst 6816 6321 9 6343 6818
subst 6772 6773 6743 6815 6819
intro 6820
gen 6821
mp 6746 6770 6822
gen 6823
gen 6824
mp 72 6741 6825
intro 6826
* 106 5
= 132 6828
imp 62 6829
all 6830
= 1189 48
ind 62
= 6631 1
* 0 5
= 1 6835
spec 49 1 218
refl 48
law 6838
subst 6836 48 0 6837 6839
subst 6834 0 48 6840 6636
mp 6832 6833 6841
= 6085 1
= 6664 1
+ 61 5
* 6 17
= 1 6846
spec 59 1 218
spec 58 5 6848
refl 6828
law 6850
subst 6847 6828 6845 6849 6851
= 6664 42
refl 6662
law 6854
subst 6853 56 61 218 6855
subst 6844 6845 6828 6852 6856
subst 6843 6662 6828 6857 6669
intro 6858
gen 6859
mp 6831 6842 6860
gen 6861
mp 64 6827 6862
intro 6863
* 6 106
+ 132 106
= 6865 6866
imp 58 6867
all 6868
* 106 0
+ 1189 0
= 6870 6871
ind 58
* 6 0
= 6874 1
+ 6631 0
= 1 6876
add0 1189
law 6878
refl 6871
law 6880
subst 6877 6871 1189 6879 6881
subst 6630 1189 6871 6882 6639
mul0 106
law 6884
subst 6875 0 6871 6883 6885
mp 6872 6873 6886
* 95 6
= 6888 1
+ 55 6
* 95 5
+ 6891 95
= 6892 1
+ 57 6
+ 66 5
+ 6895 95
= 6896 1
+ 57 5
s 6898
+ 6895 17
s 6900
= 6901 1
+ 6662 1
s 6903
+ 6664 5
s 6905
= 6906 1
+ 6662 106
+ 6664 6
+ 1 6
= 6909 6910
refl 6908
law 6912
subst 6911 6662 132 6672 6913
= 1 6909
addS 6662 1
law 6916
subst 6915 6908 6904 6917 6913
subst 6907 6908 6866 6914 6918
= 6901 106
+ 6895 1
+ 6677 5
= 6921 6922
+ 1841 5
+ 6924 1
+ 6788 5
= 6925 6926
all 6927
spec 29 56 218
spec 6928 1 6929
spec 6923 5 6930
refl 6899
law 6932
subst 6920 6898 6903 6931 6933
subst 6902 6904 6866 6919 6934
addS 57 5
law 6936
subst 6897 6899 6866 6935 6937
+ 1 95
= 6892 6939
refl 6890
law 6941
subst 6940 55 57 218 6942
subst 6893 6894 6866 6938 6943
mulS 6 1
law 6945
subst 6889 6890 6866 6944 6946
intro 6947
gen 6948
mp 6869 6887 6949
gen 6950
mp 60 6864 6951
intro 6952
= 6158 1
+ 1189 1
+ 6631 5
= 6956 1
= 6956 13
refl 6955
law 6959
subst 6958 1189 0 6636 6960
subst 6957 2 1 6613 6961
mulS 1 0
law 6963
subst 6954 6955 1 6962 6964
gen 6965
mp 54 6953 6966
intro 6967
* 0 106
= 6969 0
imp 49 6970
all 6971
* 0 0
= 6973 0
ind 49
mul0 0
law 6976
mp 6974 6975 6977
* 0 6
= 6979 1
+ 48 0
+ 6835 0
= 6982 1
add0 48
law 6984
subst 6983 48 0 218 6985
mulS 0 1
law 6987
subst 6980 6981 0 6986 6988
intro 6989
gen 6990
mp 6972 6978 6991
mp 50 6968 6992
intro 6993
= 126 25
imp 6995 142
= 5122 8
imp 6997 5669
all 6998
spec 40 17 218
spec 6999 5 7000
spec 6996 1 7001
= 6493 1
= 6506 1
spec 14 5 5257
subst 7004 13 8 7005 218
subst 7003 42 8 7006 6550
mp 36 7002 7007
intro 7008
gen 7009
gen 7010
gen 7011
mp 47 6994 7012
intro 7013
+ 17 106
= 7015 6321
imp 7016 37
imp 38 7017
all 7018
= 5264 5262
imp 7020 151
ind 38
= 17 1
= 266 1
subst 7024 5262 1 5268 218
= 1 266
refl 5264
law 7027
subst 7026 5264 5 6198 7028
subst 7023 5264 1 7025 7029
intro 7030
mp 7021 7022 7031
= 6501 9
inj 25 8
law 7034
+ 125 6
= 7036 1
subst 7037 6321 9 6343 218
= 1 7036
addS 17 1
law 7040
refl 7015
law 7042
subst 7039 7015 6501 7041 7043
subst 6504 7015 9 7038 7044
mp 7033 7035 7045
mp 36 218 7046
intro 7047
intro 7048
gen 7049
mp 7019 7032 7050
gen 7051
gen 7052
mp 41 7014 7053
intro 7054
+ 125 18
= 7056 1
+ 6701 5
= 7058 1
+ 5 17
+ 7060 1
+ 17 125
+ 7062 1
+ 17 126
= 7063 7064
+ 6493 1
+ 125 8
= 7066 7067
all 7068
spec 23 5 218
spec 7069 17 7070
spec 7065 1 7071
= 7058 13
spec 5221 5 5222
refl 19
law 7075
subst 7073 18 7060 7074 7076
subst 7059 7061 31 7072 7077
= 1 7058
+ 6701 1
+ 125 25
= 7080 7081
+ 6082 1
= 7083 5339
all 7084
spec 23 17 218
spec 7085 5 7086
spec 7082 1 7087
subst 7079 19 20 7088 7076
subst 7057 19 31 7078 7089
gen 7090
gen 7091
gen 7092
mp 35 7055 7093
intro 7094
+ 17 13
+ 6493 17
= 1 7097
spec 7085 1 7086
spec 7068 5 7099
refl 26
law 7101
subst 7098 26 7096 7100 7102
= 7056 126
spec 6189 1 6190
refl 20
law 7106
subst 7104 8 13 7105 7107
subst 7057 7096 26 7103 7108
subst 7059 20 26 7109 7088
gen 7110
gen 7111
gen 7112
mp 30 7095 7113
intro 7114
+ 18 106
+ 17 6321
= 7116 7117
imp 21 7118
all 7119
+ 8 0
+ 5 5262
= 7121 7122
ind 21
+ 18 0
= 7125 1
= 18 25
= 1 5264
refl 5262
law 7129
subst 7128 5262 1 5268 7130
refl 8
law 7132
subst 7127 1 5262 7131 7133
add0 8
law 7135
subst 7126 8 7122 7134 7136
mp 7123 7124 7137
+ 6701 6
= 7139 1
s 19
s 7058
= 7142 1
s 20
s 7056
= 7145 1
+ 17 9
+ 125 6338
= 7148 126
refl 7147
law 7150
subst 7149 9 6321 6346 7151
= 1 7148
addS 17 8
law 7154
subst 7153 7147 7144 7155 7151
subst 7146 7147 7117 7152 7156
= 7142 106
refl 7141
law 7159
subst 7158 19 20 218 7160
subst 7143 7144 7117 7157 7161
addS 18 1
law 7163
subst 7140 7141 7117 7162 7164
intro 7165
gen 7166
mp 7120 7138 7167
gen 7168
gen 7169
mp 24 7115 7170
intro 7171
+ 106 5
= 6321 7173
imp 14 7174
all 7175
= 5262 2
ind 14
= 5264 1
+ 0 5
= 1 7180
refl 2
law 7182
subst 7181 2 1 6613 7183
subst 7179 1 2 7184 5268
mp 7177 7178 7185
= 6340 1
s 13
+ 6 17
= 1 7189
spec 11 1 218
spec 10 5 7191
refl 7173
law 7193
subst 7190 7173 7188 7192 7194
= 6338 106
refl 9
law 7197
subst 7196 8 13 218 7198
subst 6339 7188 7173 7195 7199
subst 7187 9 7173 7200 6343
intro 7201
gen 7202
mp 7176 7186 7203
gen 7204
mp 16 7172 7205
intro 7206
+ 6 106
s 6321
= 7208 7209
imp 10 7210
all 7211
+ 106 0
= 7213 5263
ind 10
+ 6 0
= 7216 1
subst 6457 1 5262 7131 5574
add0 106
law 7219
subst 7217 106 5263 7218 7220
mp 7214 7215 7221
+ 95 6
= 7223 1
s 7
+ 95 5
s 7226
= 7227 1
s 9
s 6338
= 7230 106
refl 7229
law 7232
subst 7231 9 6321 6346 7233
= 7227 106
refl 7225
law 7236
subst 7235 7 9 218 7237
subst 7228 7229 7209 7234 7238
addS 6 1
law 7240
subst 7224 7225 7209 7239 7241
intro 7242
gen 7243
mp 7212 7222 7244
gen 7245
mp 12 7207 7246
intro 7247
+ 0 106
= 7249 106
imp 3 7250
all 7251
+ 0 0
= 7253 0
ind 3
add0 0
law 7256
mp 7254 7255 7257
+ 0 6
= 7259 1
s 2
s 7180
= 7262 106
refl 7261
law 7264
subst 7263 2 1 218 7265
addS 0 1
law 7267
subst 7260 7261 106 7266 7268
intro 7269
gen 7270
mp 7252 7258 7271
mp 4 7248 7272"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((n6 + 0) = (n7 + 0)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((n2 * n6) + (n3 * n7)) + (((n5 * n6) + (n4 * n7)) + ((((n1 * n6) + (n0 * n7)) * n8) + (((n0 * n6) + (n1 * n7)) * n9)))) = (((n3 * n6) + (n2 * n7)) + (((n4 * n6) + (n5 * n7)) + ((((n0 * n6) + (n1 * n7)) * n8) + (((n1 * n6) + (n0 * n7)) * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((n2 * n6) + (n3 * n7)) + (((n5 * n6) + (n4 * n7)) + ((((n1 * n6) + (n0 * n7)) * n8) + (((n0 * n6) + (n1 * n7)) * n9)))) = (((n3 * n6) + (n2 * n7)) + (((n4 * n6) + (n5 * n7)) + ((((n0 * n6) + (n1 * n7)) * n8) + (((n1 * n6) + (n0 * n7)) * n9))))) → False)) → False) → False)) → False)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((n6 + 0) = (n7 + 0)) → False) → (((∃ n8 : Nat, (∃ n9 : Nat, ((((n2 * n6) + (n3 * n7)) + (((n5 * n6) + (n4 * n7)) + ((((n1 * n6) + (n0 * n7)) * n8) + (((n0 * n6) + (n1 * n7)) * n9)))) = (((n3 * n6) + (n2 * n7)) + (((n4 * n6) + (n5 * n7)) + ((((n0 * n6) + (n1 * n7)) * n8) + (((n1 * n6) + (n0 * n7)) * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((((n2 * n6) + (n3 * n7)) + (((n5 * n6) + (n4 * n7)) + ((((n1 * n6) + (n0 * n7)) * n8) + (((n0 * n6) + (n1 * n7)) * n9)))) = (((n3 * n6) + (n2 * n7)) + (((n4 * n6) + (n5 * n7)) + ((((n0 * n6) + (n1 * n7)) * n8) + (((n1 * n6) + (n0 * n7)) * n9)))))))))))))))))) :=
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
