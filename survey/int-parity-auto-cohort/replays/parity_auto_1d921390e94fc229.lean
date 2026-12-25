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
  peanis_table% "z
s 0
s 1
v n3
* 2 3
v n2
* 0 5
+ 4 6
+ 7 1
v n1
* 0 9
v n0
* 2 11
+ 10 12
+ 0 13
+ 8 14
* 0 3
* 2 5
+ 16 17
+ 18 0
* 2 9
* 0 11
+ 20 21
+ 0 22
+ 19 23
= 15 24
bot
imp 25 26
all 27
imp 28 26
imp 29 26
all 30
imp 31 26
imp 32 26
all 33
all 34"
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
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
s 17
+ 116 1
= 117 6
imp 118 83
all 119
imp 120 83
imp 97 121
all 122
all 123
= 7 5
imp 125 83
all 126
imp 127 83
imp 128 83
all 129
= 117 5
imp 131 83
all 132
imp 133 83
imp 93 83
imp 134 135
all 136
all 137
= 1 0
imp 139 83
s 1
= 5 141
imp 142 83
all 143
imp 144 83
imp 140 145
all 146
imp 97 83
= 8 17
imp 149 83
all 150
imp 151 83
imp 148 152
all 153
all 154
s 51
* 156 5
+ 157 51
* 156 1
= 158 159
imp 160 83
all 161
all 162
* 156 101
* 0 17
+ 164 165
+ 166 51
* 0 5
+ 168 159
+ 0 169
+ 167 170
* 0 101
* 156 17
+ 172 173
+ 174 0
+ 157 48
+ 0 176
+ 175 177
= 171 178
imp 179 83
all 180
imp 181 83
imp 182 83
all 183
hyp
* 156 102
+ 186 51
* 156 18
= 187 188
v n4
+ 190 5
* 156 191
+ 192 51
= 193 159
imp 194 83
spec 162 102 185
spec 195 18 196
* 171 51
* 178 0
+ 198 199
* 178 51
* 171 0
+ 201 202
= 200 203
+ 187 203
+ 188 203
= 205 206
+ 193 1
+ 101 17
* 156 209
+ 210 1
= 208 211
= 193 210
imp 212 213
v n5
+ 215 17
* 156 216
+ 217 51
+ 218 1
= 219 8
= 218 5
imp 220 221
all 222
spec 40 187 185
spec 223 188 224
spec 214 203 225
mp 207 226 185
intro 227
* 0 190
+ 229 164
+ 230 0
+ 173 168
+ 0 232
+ 231 233
* 234 51
* 156 190
+ 236 172
+ 237 51
+ 165 157
+ 0 239
+ 238 240
* 241 0
+ 235 242
+ 193 243
= 244 1
+ 188 200
+ 210 243
= 211 247
* 241 51
* 234 0
+ 249 250
= 1 251
refl 200
law 253
subst 252 200 203 185 254
refl 206
law 256
subst 248 203 200 255 257
+ 101 101
+ 17 259
+ 17 260
+ 5 261
+ 5 262
+ 1 263
+ 1 264
+ 51 265
+ 210 251
= 1 267
= 267 1
+ 17 17
+ 5 270
+ 5 271
+ 1 259
+ 1 273
+ 51 274
+ 272 275
+ 190 190
+ 5 277
+ 5 278
+ 51 279
+ 261 280
= 281 1
+ 1 262
+ 1 283
+ 51 284
+ 5 285
+ 101 277
+ 101 287
+ 17 288
+ 5 289
+ 5 290
+ 51 291
+ 17 292
= 293 1
+ 5 284
+ 51 295
+ 17 291
+ 51 297
+ 51 1
= 298 299
= 297 1
+ 5 283
+ 1 302
+ 17 290
+ 5 304
= 305 8
+ 101 8
+ 5 102
= 307 308
all 309
spec 34 5 185
spec 310 1 311
spec 32 262 312
refl 303
law 314
subst 306 302 264 313 315
spec 32 283 312
subst 301 303 265 316 317
refl 296
law 319
subst 300 295 265 318 320
+ 17 299
+ 51 25
= 322 323
spec 310 51 311
spec 324 284 325
subst 294 296 266 321 326
+ 271 275
+ 5 328
+ 260 280
+ 17 330
= 331 25
= 330 1
+ 1 261
+ 1 334
+ 51 335
+ 5 336
+ 5 288
+ 5 338
+ 51 339
+ 17 340
= 341 1
+ 5 335
+ 51 343
+ 17 339
+ 51 345
= 346 299
= 345 1
+ 5 334
+ 1 349
+ 17 338
+ 5 351
= 352 8
spec 32 261 312
refl 350
law 355
subst 353 349 283 354 356
spec 32 334 312
subst 348 350 284 357 358
refl 344
law 360
subst 347 343 284 359 361
spec 324 335 325
subst 342 344 285 362 363
+ 270 275
+ 5 365
+ 259 280
+ 17 367
= 368 25
= 367 1
+ 1 260
+ 1 371
+ 51 372
+ 17 373
+ 5 287
+ 5 375
+ 51 376
+ 101 377
= 378 1
+ 17 372
+ 51 380
+ 101 376
+ 51 382
= 383 299
= 382 1
+ 17 371
+ 1 386
+ 101 375
+ 5 388
= 389 8
+ 190 8
+ 190 1
+ 5 392
= 391 393
all 394
spec 34 17 185
spec 395 1 396
spec 309 260 397
refl 387
law 399
subst 390 386 334 398 400
spec 309 371 397
subst 385 387 335 401 402
refl 381
law 404
subst 384 380 335 403 405
+ 101 299
+ 51 102
= 407 408
spec 395 51 396
spec 409 372 410
subst 379 381 336 406 411
+ 17 275
+ 17 413
+ 101 280
+ 101 415
= 416 102
= 415 1
+ 17 274
+ 51 419
+ 101 279
+ 51 421
= 422 299
= 421 1
+ 17 273
+ 1 425
+ 101 278
+ 5 427
= 428 8
spec 309 259 397
refl 426
law 431
subst 429 425 371 430 432
spec 309 273 397
subst 424 426 372 433 434
refl 420
law 436
subst 423 419 372 435 437
spec 409 274 410
subst 418 420 373 438 439
refl 414
law 441
subst 417 413 373 440 442
+ 259 1
+ 101 102
= 444 445
+ 191 1
= 447 391
all 448
spec 23 17 185
spec 449 17 450
spec 446 275 451
subst 370 414 374 443 452
subst 370 374 336 412 453
refl 366
law 455
subst 369 365 336 454 456
+ 260 1
+ 17 444
= 458 459
+ 101 5
+ 461 1
= 462 307
all 463
spec 23 5 185
spec 464 270 465
spec 460 275 466
subst 333 366 337 457 467
subst 333 337 285 364 468
refl 329
law 470
subst 332 328 285 469 471
+ 261 1
+ 17 458
= 473 474
spec 464 271 465
spec 475 275 476
subst 282 329 286 472 477
subst 282 286 266 327 478
+ 272 200
+ 261 251
= 481 473
= 251 1
+ 275 0
add0 275
law 485
+ 275 199
+ 280 250
+ 280 1
= 488 489
= 250 1
* 272 0
mul0 272
law 493
* 1 0
= 250 495
= 234 1
+ 5 5
+ 270 498
+ 259 270
= 500 1
+ 5 17
+ 5 502
+ 17 503
+ 17 101
+ 17 505
+ 101 506
= 507 1
+ 17 502
+ 5 509
+ 101 505
+ 17 511
= 512 25
+ 101 25
+ 17 102
= 514 515
spec 395 5 396
spec 516 17 517
refl 510
law 519
subst 513 509 271 518 520
spec 516 502 517
subst 508 510 272 521 522
+ 17 498
+ 17 524
+ 101 270
+ 101 526
= 527 102
= 526 1
+ 5 18
+ 17 209
= 531 25
+ 1 101
= 102 533
spec 15 17 185
spec 534 5 535
refl 530
law 537
subst 532 18 502 536 538
spec 516 5 517
subst 529 530 503 539 540
refl 525
law 542
subst 528 524 503 541 543
spec 446 498 451
subst 501 525 504 544 545
subst 501 504 272 523 546
+ 270 177
+ 259 233
= 549 444
= 233 1
+ 0 498
spec 3 498 185
= 233 2
= 232 1
+ 498 0
add0 498
law 557
+ 498 48
+ 270 168
+ 270 1
= 560 561
spec 49 1 185
refl 559
law 564
subst 562 48 0 563 565
+ 1 168
= 232 567
= 173 1
+ 51 51
* 570 5
* 570 17
= 572 1
* 51 5
+ 574 574
* 51 17
+ 576 576
= 577 1
+ 5 574
+ 17 576
= 580 25
spec 56 5 185
refl 579
law 583
subst 581 574 5 582 584
+ 1 576
= 577 586
refl 575
law 588
subst 587 574 5 582 589
subst 578 579 498 585 590
* 570 1
+ 55 55
= 592 593
+ 51 5
* 595 1
+ 55 59
= 596 597
all 598
spec 80 51 185
spec 599 51 600
spec 594 5 601
subst 573 575 498 591 602
* 1 17
= 173 604
= 1 570
= 570 1
+ 51 0
s 608
= 609 141
add0 51
law 611
refl 609
law 613
subst 610 608 51 612 614
addS 51 0
law 616
subst 607 609 156 615 617
refl 570
law 619
subst 606 570 156 618 620
refl 157
law 622
subst 605 156 570 621 623
subst 569 571 498 603 624
refl 176
law 626
subst 568 157 498 625 627
subst 555 559 556 566 628
subst 555 556 498 558 629
refl 177
law 631
subst 554 176 498 630 632
subst 551 552 498 553 633
refl 548
law 635
subst 550 177 498 634 636
+ 1 233
= 234 638
= 231 1
+ 270 0
add0 270
law 642
+ 1 0
= 231 644
= 230 1
+ 0 270
spec 3 270 185
+ 0 173
+ 0 164
= 650 2
= 164 1
* 570 101
= 653 1
* 51 101
+ 655 655
= 656 1
+ 101 655
= 658 102
spec 56 17 185
refl 580
law 661
subst 659 576 17 660 662
+ 1 655
= 656 664
refl 577
law 666
subst 665 576 17 660 667
subst 657 580 270 663 668
spec 594 17 601
subst 654 577 270 669 670
* 1 101
= 164 672
refl 173
law 674
subst 673 156 570 621 675
subst 652 572 270 671 676
refl 649
law 678
subst 651 173 270 677 679
+ 1 164
= 230 681
spec 49 101 185
refl 174
law 684
subst 682 172 0 683 685
subst 646 649 647 680 686
subst 646 647 270 648 687
refl 175
law 689
subst 645 174 270 688 690
subst 640 641 270 643 691
refl 178
law 693
subst 639 175 270 692 694
subst 497 548 499 637 695
subst 497 499 272 547 696
refl 199
law 698
subst 496 178 272 697 699
subst 491 492 0 494 700
refl 487
law 702
subst 490 199 0 701 703
+ 1 250
= 251 705
= 249 1
* 275 51
* 280 51
= 709 1
* 51 51
* 274 51
+ 711 712
* 279 51
+ 711 714
= 715 1
+ 51 712
+ 51 714
= 718 299
= 714 1
* 273 51
+ 52 721
* 5 51
* 278 51
+ 723 724
= 725 1
+ 1 721
+ 5 724
= 728 8
= 724 1
* 259 51
+ 52 731
* 277 51
+ 723 733
= 734 1
+ 1 731
+ 5 733
= 737 8
= 733 1
* 101 51
+ 740 740
* 190 51
+ 742 742
= 743 1
+ 101 740
+ 190 742
= 746 392
spec 53 101 185
refl 745
law 749
subst 747 740 101 748 750
+ 1 742
= 743 752
refl 741
law 754
subst 753 740 101 748 755
subst 744 745 259 751 756
* 277 1
* 190 1
+ 759 759
= 758 760
+ 215 5
* 762 1
* 215 1
+ 764 59
= 763 765
all 766
spec 80 101 185
spec 767 101 768
spec 761 51 769
subst 739 741 259 757 770
refl 736
law 772
subst 738 731 259 771 773
+ 1 733
= 734 775
spec 53 1 185
refl 732
law 778
subst 776 52 1 777 779
subst 735 736 273 774 780
* 278 1
+ 59 758
= 782 783
spec 80 1 185
spec 79 259 785
spec 784 51 786
subst 730 732 273 781 787
refl 727
law 789
subst 729 721 273 788 790
+ 1 724
= 725 792
refl 722
law 794
subst 793 52 1 777 795
subst 726 727 274 791 796
* 279 1
+ 59 782
= 798 799
spec 79 273 785
spec 800 51 801
subst 720 722 274 797 802
refl 717
law 804
subst 719 712 274 803 805
+ 1 714
= 715 807
spec 56 51 185
refl 713
law 810
subst 808 711 51 809 811
subst 716 717 275 806 812
* 280 1
+ 55 798
= 814 815
spec 599 274 600
spec 816 51 817
subst 710 713 275 813 818
= 249 52
= 241 1
+ 51 259
+ 1 1
+ 822 823
+ 51 277
+ 825 498
= 826 1
+ 259 823
+ 51 828
+ 277 498
+ 51 830
= 831 299
= 830 1
+ 1 533
+ 101 834
+ 5 190
+ 5 836
+ 190 837
= 838 1
+ 101 533
+ 1 840
+ 190 836
+ 5 842
= 843 8
+ 215 8
+ 215 1
+ 5 846
= 845 847
all 848
spec 34 101 185
spec 849 1 850
spec 394 101 851
refl 841
law 853
subst 844 840 273 852 854
spec 394 533 851
subst 839 841 274 855 856
+ 101 823
+ 101 858
+ 190 498
+ 190 860
= 861 392
= 860 1
+ 1 102
+ 5 191
= 865 8
+ 1 190
= 392 867
spec 15 101 185
spec 868 1 869
refl 864
law 871
subst 866 102 533 870 872
spec 394 1 851
subst 863 864 834 873 874
refl 859
law 876
subst 862 858 834 875 877
+ 277 1
+ 190 392
= 879 880
+ 762 1
= 882 845
all 883
spec 23 101 185
spec 884 101 885
spec 881 823 886
subst 833 859 835 878 887
subst 833 835 274 857 888
refl 829
law 890
subst 832 828 274 889 891
+ 825 1
+ 51 879
= 893 894
+ 595 1
+ 51 8
= 896 897
all 898
spec 23 51 185
spec 899 259 900
spec 895 823 901
subst 827 829 275 892 902
+ 822 170
+ 825 240
= 905 893
= 240 1
+ 0 823
spec 3 823 185
= 240 2
= 239 1
+ 0 159
+ 0 157
= 913 2
= 157 1
= 571 1
= 575 1
+ 1 55
= 579 8
spec 56 1 185
refl 918
law 921
subst 919 55 1 920 922
+ 1 574
= 575 924
refl 593
law 926
subst 925 55 1 920 927
subst 917 918 823 923 928
spec 594 1 601
subst 916 593 823 929 930
= 157 64
refl 159
law 933
subst 932 156 570 621 934
subst 915 592 823 931 935
refl 912
law 937
subst 914 159 823 936 938
+ 1 157
= 239 940
spec 49 5 185
refl 169
law 943
subst 941 168 0 942 944
subst 911 912 908 939 945
subst 911 908 823 909 946
refl 170
law 948
subst 910 169 823 947 949
subst 907 908 823 909 950
refl 904
law 952
subst 906 170 823 951 953
+ 1 240
= 241 955
= 238 1
+ 259 51
+ 277 51
= 959 1
+ 51 101
+ 101 961
+ 190 299
+ 51 392
= 963 964
spec 849 51 850
spec 965 101 966
+ 101 51
+ 101 968
+ 190 51
+ 190 970
= 971 392
spec 868 51 869
refl 969
law 974
subst 972 968 961 973 975
spec 881 51 886
subst 960 969 962 976 977
subst 960 962 822 967 978
+ 1 51
= 238 980
= 237 1
+ 259 0
add0 259
law 984
+ 259 165
+ 277 172
= 987 879
spec 49 17 185
refl 986
law 990
subst 988 165 0 989 991
+ 1 172
= 237 993
= 236 1
* 570 190
= 996 1
* 51 190
+ 998 998
= 999 1
+ 190 998
= 1001 392
spec 56 101 185
refl 658
law 1004
subst 1002 655 101 1003 1005
+ 1 998
= 999 1007
refl 656
law 1009
subst 1008 655 101 1003 1010
subst 1000 658 259 1006 1011
spec 594 101 601
subst 997 656 259 1012 1013
* 1 190
= 236 1015
refl 164
law 1017
subst 1016 156 570 621 1018
subst 995 653 259 1014 1019
refl 166
law 1021
subst 994 164 259 1020 1022
subst 982 986 983 992 1023
subst 982 983 259 985 1024
refl 167
law 1026
subst 981 166 259 1025 1027
subst 957 958 822 979 1028
refl 171
law 1030
subst 956 167 822 1029 1031
subst 821 904 824 954 1032
subst 821 824 275 903 1033
refl 198
law 1035
subst 820 171 275 1034 1036
subst 707 708 275 819 1037
subst 706 198 275 1038 254
subst 483 487 484 704 1039
subst 483 484 275 486 1040
refl 480
law 1042
subst 482 200 275 1041 1043
+ 1 251
= 267 1045
= 210 1
* 570 502
* 570 505
= 1049 1
+ 502 502
+ 505 505
= 1052 1
+ 505 1
= 1054 515
spec 464 17 465
spec 1055 502 1056
subst 1053 510 272 521 1057
* 51 502
+ 1059 1059
* 51 505
+ 1061 1061
= 1062 1
+ 502 1059
+ 505 1061
= 1065 1054
= 1061 1
+ 574 576
+ 576 655
= 1069 1
+ 5 576
+ 17 655
= 1072 25
refl 1071
law 1074
subst 1073 576 17 660 1075
= 1069 664
refl 1068
law 1078
subst 1077 574 5 582 1079
subst 1070 1071 502 1076 1080
* 51 25
+ 576 55
= 1082 1083
* 51 8
+ 574 55
= 1085 1086
all 1087
spec 74 51 185
spec 1088 5 1089
spec 1084 17 1090
subst 1067 1068 502 1081 1091
refl 1064
law 1093
subst 1066 1059 502 1092 1094
+ 1 1061
= 1062 1096
refl 1060
law 1098
subst 1097 1059 502 1092 1099
subst 1063 1064 1051 1095 1100
spec 594 502 601
subst 1050 1060 1051 1101 1102
subst 1050 1051 272 1058 1103
* 570 18
* 570 209
= 1106 592
refl 1105
law 1108
subst 1107 18 502 536 1109
* 1 209
= 210 1111
refl 188
law 1113
subst 1112 156 570 621 1114
subst 1047 1105 1048 1110 1115
subst 1047 1048 272 1104 1116
refl 246
law 1118
subst 1046 188 272 1117 1119
subst 269 480 276 1044 1120
subst 269 276 266 479 1121
subst 268 246 266 1122 1119
+ 275 272
+ 280 261
= 1125 1
+ 274 272
+ 51 1127
+ 279 261
+ 51 1129
= 1130 299
= 1129 1
+ 273 272
+ 1 1133
+ 278 261
+ 5 1135
= 1136 8
= 1135 1
+ 259 272
+ 1 1139
+ 277 261
+ 5 1141
= 1142 8
= 1141 1
+ 5 506
+ 5 1145
+ 101 1146
+ 101 190
+ 101 1148
+ 17 1149
+ 17 1150
+ 190 1151
= 1152 1
+ 101 1145
+ 5 1154
+ 190 1150
+ 17 1156
= 1157 25
= 1156 1
+ 5 507
+ 190 1149
+ 17 1161
= 1162 25
= 1161 1
+ 190 1148
+ 101 1165
= 1166 102
+ 190 102
+ 101 392
= 1168 1169
spec 849 17 850
spec 1170 101 1171
refl 512
law 1173
subst 1167 511 260 1172 1174
spec 1170 505 1171
subst 1164 512 261 1175 1176
refl 1160
law 1178
subst 1163 507 261 1177 1179
+ 190 25
+ 17 392
= 1181 1182
spec 849 5 850
spec 1183 506 1184
subst 1159 1160 262 1180 1185
refl 1155
law 1187
subst 1158 1154 262 1186 1188
spec 1183 1145 1184
subst 1153 1155 263 1189 1190
+ 101 272
+ 101 1192
+ 190 261
+ 190 1194
= 1195 392
= 1194 1
+ 101 271
+ 5 1198
+ 190 260
+ 17 1200
= 1201 25
= 1200 1
+ 5 526
+ 190 259
+ 17 1205
= 1206 25
= 1205 1
+ 190 101
+ 101 1209
= 1210 102
spec 868 17 869
refl 531
law 1213
subst 1211 209 505 1212 1214
spec 1170 17 1171
subst 1208 531 506 1215 1216
refl 1204
law 1218
subst 1207 526 506 1217 1219
spec 1183 270 1184
subst 1203 1204 1145 1220 1221
refl 1199
law 1223
subst 1202 1198 1145 1222 1224
spec 1183 271 1184
subst 1197 1199 1146 1225 1226
refl 1193
law 1228
subst 1196 1192 1146 1227 1229
spec 881 272 886
subst 1144 1193 1147 1230 1231
subst 1144 1147 263 1191 1232
refl 1140
law 1234
subst 1143 1139 263 1233 1235
+ 278 1
+ 5 879
= 1237 1238
spec 23 1 185
spec 22 259 1240
spec 1239 272 1241
subst 1138 1140 264 1236 1242
refl 1134
law 1244
subst 1137 1133 264 1243 1245
+ 279 1
+ 5 1237
= 1247 1248
spec 22 273 1240
spec 1249 272 1250
subst 1132 1134 265 1246 1251
refl 1128
law 1253
subst 1131 1127 265 1252 1254
+ 51 1247
= 489 1256
spec 899 274 900
spec 1257 272 1258
subst 1126 1128 266 1255 1259
+ 275 203
+ 280 243
= 1262 489
= 243 1
+ 272 0
add0 272
law 1266
+ 272 202
+ 261 242
= 1269 473
= 242 1
* 275 0
mul0 275
law 1273
= 242 495
refl 202
law 1276
subst 1275 171 275 1034 1277
subst 1271 1272 0 1274 1278
refl 1268
law 1280
subst 1270 202 0 1279 1281
+ 1 242
= 243 1283
= 235 1
* 272 51
* 261 51
= 1287 1
* 271 51
+ 723 1289
* 17 51
* 260 51
+ 1291 1292
= 1293 1
+ 5 1289
+ 17 1292
= 1296 25
= 1292 1
* 270 51
+ 723 1299
+ 1291 731
= 1301 1
+ 5 1299
+ 17 731
= 1304 25
= 731 1
+ 1291 1291
= 741 1
+ 17 1291
= 745 102
spec 53 17 185
refl 1309
law 1312
subst 1310 1291 17 1311 1313
+ 1 740
= 741 1315
refl 1307
law 1317
subst 1316 1291 17 1311 1318
subst 1308 1309 270 1314 1319
* 259 1
* 101 1
+ 1322 1322
= 1321 1323
* 191 1
+ 759 59
= 1325 1326
all 1327
spec 80 17 185
spec 1328 17 1329
spec 1324 51 1330
subst 1306 1307 270 1320 1331
refl 1303
law 1333
subst 1305 1299 270 1332 1334
= 1301 736
spec 53 5 185
refl 1300
law 1338
subst 1336 723 5 1337 1339
subst 1302 1303 271 1335 1340
* 260 1
+ 70 1321
= 1342 1343
* 461 1
+ 1322 59
= 1345 1346
all 1347
spec 80 5 185
spec 1348 270 1349
spec 1344 51 1350
subst 1298 1300 271 1341 1351
refl 1295
law 1353
subst 1297 1289 271 1352 1354
+ 1 1292
= 1293 1356
refl 1290
law 1358
subst 1357 723 5 1337 1359
subst 1294 1295 272 1355 1360
* 261 1
+ 70 1342
= 1362 1363
spec 1348 271 1349
spec 1364 51 1365
subst 1288 1290 272 1361 1366
= 235 52
refl 201
law 1369
subst 1368 178 272 697 1370
subst 1285 1286 272 1367 1371
refl 203
law 1373
subst 1284 201 272 1372 1374
subst 1264 1268 1265 1282 1375
subst 1264 1265 272 1267 1376
refl 1261
law 1378
subst 1263 203 272 1377 1379
+ 1 243
= 244 1381
= 193 1
+ 274 51
+ 279 51
= 1385 1
+ 51 273
+ 1 1387
+ 5 299
= 1389 897
spec 34 1 185
spec 33 51 1391
spec 1390 273 1392
+ 273 51
+ 1 1394
+ 278 51
+ 5 1396
= 1397 8
= 1396 1
+ 1 822
spec 1390 259 1392
+ 1 958
+ 5 959
= 1403 8
refl 1402
law 1405
subst 1404 958 822 979 1406
spec 1239 51 1241
subst 1399 1402 1400 1407 1408
subst 1399 1400 1387 1401 1409
refl 1395
law 1411
subst 1398 1394 1387 1410 1412
spec 1249 51 1250
subst 1386 1395 1388 1413 1414
subst 1386 1388 275 1393 1415
= 193 980
= 192 1
* 570 533
* 570 836
= 1420 1
+ 533 533
+ 836 836
= 1423 1
+ 836 1
= 1425 393
spec 22 101 1240
spec 1426 533 1427
subst 1424 841 274 855 1428
* 51 533
+ 1430 1430
* 51 836
+ 1432 1432
= 1433 1
+ 533 1430
+ 836 1432
= 1436 1425
= 1432 1
+ 55 655
+ 574 998
= 1440 1
+ 5 998
= 1442 8
refl 664
law 1444
subst 1443 655 101 1003 1445
= 1440 1007
refl 1439
law 1448
subst 1447 55 1 920 1449
subst 1441 664 533 1446 1450
spec 1088 1 1089
spec 1087 101 1452
subst 1438 1439 533 1451 1453
refl 1435
law 1455
subst 1437 1430 533 1454 1456
+ 1 1432
= 1433 1458
refl 1431
law 1460
subst 1459 1430 533 1454 1461
subst 1434 1435 1422 1457 1462
spec 594 533 601
subst 1421 1431 1422 1463 1464
subst 1421 1422 274 1429 1465
* 570 102
* 570 191
= 1468 592
refl 1467
law 1470
subst 1469 102 533 870 1471
* 1 191
= 192 1473
refl 186
law 1475
subst 1474 156 570 621 1476
subst 1418 1467 1419 1472 1477
subst 1418 1419 274 1466 1478
refl 187
law 1480
subst 1417 186 274 1479 1481
subst 1383 1384 275 1416 1482
refl 205
law 1484
subst 1382 187 275 1483 1485
subst 245 1261 1124 1380 1486
subst 245 1124 266 1260 1487
subst 245 266 246 1123 1488
subst 245 246 206 258 1489
mp 207 228 1490
intro 1491
+ 52 250
+ 235 495
= 1493 1494
= 1 241
subst 1496 171 178 185 1031
+ 201 199
refl 1498
law 1499
subst 1495 178 171 1497 1500
mp 204 1492 1501
mp 189 197 1502
mp 83 185 1503
intro 1504
gen 1505
mp 181 185 1506
intro 1507
dne 1508
mp 83 185 1509
intro 1510
gen 1511
mp 184 185 1512
intro 1513
dne 1514
intro 1515
gen 1516
gen 1517
intro 1518
imp 152 83
+ 173 51
= 1521 157
imp 1522 83
spec 146 1 185
mp 140 1524 185
+ 164 51
= 1526 173
imp 1527 83
+ 236 51
s 1529
+ 1530 1
= 1531 164
imp 1532 83
all 1533
imp 1534 83
* 156 215
+ 1536 51
s 1537
+ 1538 1
= 1539 5
imp 1540 83
all 1541
imp 1542 83
= 1529 1
imp 1544 83
imp 1543 1545
spec 137 1526 185
spec 1546 173 1547
mp 1535 1548 185
intro 1549
s 1526
+ 1551 159
= 1552 173
spec 1533 159 185
+ 1530 157
= 1555 159
= 1 101
+ 190 17
= 1 1558
refl 461
law 1560
subst 1559 461 17 185 1561
refl 17
law 1563
subst 1557 17 461 1562 1564
* 156 392
= 1555 1566
= 1 17
refl 5
law 1569
subst 1568 5 141 185 1570
= 1555 1
+ 51 275
+ 101 141
* 156 1574
+ 190 6
* 156 1576
= 1 1577
= 1577 1
+ 51 533
* 570 1580
+ 51 836
* 570 1582
= 1583 1
+ 1580 1580
+ 1582 1582
= 1586 1
+ 533 1580
+ 51 1588
+ 836 1582
+ 51 1590
= 1591 299
= 1590 1
+ 101 1580
+ 1 1594
+ 190 1582
+ 5 1596
= 1597 8
= 1596 1
+ 51 840
+ 51 842
= 1601 299
refl 1600
law 1603
subst 1602 840 273 852 1604
spec 965 533 966
subst 1599 1600 1387 1605 1606
refl 1595
law 1608
subst 1598 1594 1387 1607 1609
spec 1426 1580 1427
subst 1593 1595 1388 1610 1611
subst 1593 1388 275 1393 1612
refl 1589
law 1614
subst 1592 1588 275 1613 1615
+ 1582 1
+ 51 1425
= 1617 1618
spec 899 533 900
spec 1619 1580 1620
subst 1587 1589 1573 1616 1621
* 51 1580
+ 1623 1623
* 51 1582
+ 1625 1625
= 1626 1
+ 1580 1623
+ 1582 1625
= 1629 1617
= 1625 1
+ 711 1430
+ 711 1432
= 1633 1
+ 51 1430
+ 51 1432
= 1636 299
refl 1635
law 1638
subst 1637 1430 533 1454 1639
= 1633 1458
refl 1632
law 1642
subst 1641 711 51 809 1643
subst 1634 1635 1580 1640 1644
* 51 299
+ 711 55
= 1646 1647
spec 1088 51 1089
spec 1648 533 1649
subst 1631 1632 1580 1645 1650
refl 1628
law 1652
subst 1630 1623 1580 1651 1653
+ 1 1625
= 1626 1655
refl 1624
law 1657
subst 1656 1623 1580 1651 1658
subst 1627 1628 1585 1654 1659
spec 594 1580 601
subst 1584 1624 1585 1660 1661
subst 1584 1585 1573 1622 1662
* 570 1574
* 570 1576
= 1665 592
= 1576 1
+ 190 595
= 1668 1
+ 51 191
= 1670 299
refl 408
law 1672
subst 1671 102 533 870 1673
spec 965 1 966
subst 1669 408 1580 1674 1675
= 1576 392
= 6 1
spec 15 1 185
spec 14 51 1679
+ 5 51
= 1 1681
= 1681 1
s 644
+ 5 0
s 1685
= 1686 141
add0 1
law 1688
refl 1684
law 1690
subst 1687 644 1 1689 1691
addS 1 0
law 1693
subst 1683 1684 141 1692 1694
refl 980
law 1696
subst 1682 980 141 1695 1697
subst 1678 980 299 1680 1698
refl 1574
law 1700
subst 1677 141 299 1699 1701
subst 1667 407 1580 1676 1702
refl 1664
law 1704
subst 1666 1574 1580 1703 1705
* 1 1576
= 1577 1707
refl 1575
law 1709
subst 1708 156 570 621 1710
subst 1579 1664 1581 1706 1711
subst 1579 1581 1573 1663 1712
subst 1578 1575 1573 1713 1710
+ 51 822
+ 1715 823
+ 51 825
+ 1717 498
= 1718 1
+ 51 824
+ 51 826
= 1721 299
refl 1720
law 1723
subst 1722 824 275 903 1724
+ 1717 1
+ 51 893
= 1726 1727
spec 899 822 900
spec 1728 823 1729
subst 1719 1720 1573 1725 1730
+ 1715 159
+ 1717 157
= 1733 1726
refl 1732
law 1735
subst 1734 159 823 936 1736
= 1555 940
= 1530 1
+ 822 51
+ 825 51
= 1741 1
+ 51 958
+ 51 959
= 1744 299
refl 1743
law 1746
subst 1745 958 822 979 1747
spec 895 51 901
subst 1742 1743 1715 1748 1749
s 822
= 1 1741
+ 822 0
s 1753
+ 825 0
s 1755
= 1756 141
add0 822
law 1758
refl 1754
law 1760
subst 1757 1753 822 1759 1761
addS 822 0
law 1763
subst 1742 1754 1751 1762 1764
refl 1740
law 1766
subst 1752 1740 1751 1765 1767
= 1530 141
= 1529 980
refl 1526
law 1771
subst 1770 164 259 1020 1772
subst 1544 958 822 979 1773
refl 1551
law 1775
subst 1769 1526 822 1774 1776
subst 1739 1751 1740 1768 1777
subst 1739 1740 1715 1750 1778
refl 1552
law 1780
subst 1738 1551 1715 1779 1781
subst 1572 1732 1716 1737 1782
subst 1572 1716 1573 1731 1783
subst 1572 1573 1575 1714 1784
subst 1567 141 5 1571 1785
subst 1556 461 17 1565 1786
mp 1553 1554 1787
intro 1788
mp 1535 1550 1789
mp 1528 185 1790
intro 1791
gen 1792
mp 144 1525 1793
intro 1794
dne 1795
intro 1796
= 25 101
imp 1798 83
all 1799
imp 1800 83
= 8 190
imp 1802 83
all 1803
imp 1804 83
subst 1557 17 5 185 1564
subst 1568 5 17 1806 1570
spec 86 17 185
subst 1805 17 5 1807 1808
mp 1801 185 1809
intro 1810
= 101 1
= 101 102
= 1 5
refl 1
law 1815
subst 1814 1 0 185 1816
+ 101 0
= 1 1818
+ 17 0
add0 17
law 1821
refl 1820
law 1823
subst 1819 1820 17 1822 1824
subst 1813 0 1 1817 1825
subst 1812 25 5 185 1826
mp 37 1811 1827
intro 1828
mp 140 1797 1829
mp 1523 185 1830
intro 1831
gen 1832
mp 96 185 1833
intro 1834
dne 1835
intro 1836
spec 154 1 185
spec 153 5 1838
mp 1520 1839 185
mp 97 1837 1840
mp 161 185 1841
intro 1842
s 173
+ 1844 1
= 1845 1526
imp 1846 83
all 1847
imp 1848 83
= 157 1521
s 164
+ 1851 1
= 1852 5
imp 1853 83
all 1854
imp 1855 83
imp 569 83
imp 1856 1857
spec 137 157 185
spec 1858 1521 1859
mp 1849 1860 185
= 1 1526
refl 1521
law 1863
subst 1862 1521 157 185 1864
mp 1850 1861 1865
intro 1866
intro 1867
s 157
+ 1869 159
= 1870 1521
spec 1847 159 185
+ 1844 157
+ 159 51
= 1873 1874
= 1 18
refl 8
law 1877
subst 1876 8 17 185 1878
subst 1557 17 8 1879 1564
= 1873 1
+ 1 498
+ 1 1882
+ 51 1883
* 156 8
+ 1885 51
+ 188 51
= 1 1887
= 1887 1
+ 1883 51
+ 272 51
= 1891 1
+ 51 1882
+ 1 1893
spec 1390 1882 1392
+ 1882 51
+ 1 1896
+ 271 51
+ 5 1898
= 1899 8
= 1898 1
+ 51 498
+ 1 1902
spec 1390 498 1392
+ 498 51
+ 1 1905
+ 270 51
+ 5 1907
= 1908 8
= 1907 1
+ 5 595
spec 324 5 325
+ 5 1681
+ 17 51
+ 17 1914
= 1915 25
= 25 42
spec 15 5 185
spec 1917 51 1918
refl 1913
law 1920
subst 1916 1681 595 1919 1921
+ 17 25
= 561 1923
spec 464 5 465
spec 1924 51 1925
subst 1910 1913 1911 1922 1926
subst 1910 1911 1902 1912 1927
refl 1906
law 1929
subst 1909 1905 1902 1928 1930
+ 271 1
+ 5 561
= 1932 1933
spec 22 498 1240
spec 1934 51 1935
subst 1901 1906 1903 1931 1936
subst 1901 1903 1893 1904 1937
refl 1897
law 1939
subst 1900 1896 1893 1938 1940
+ 272 1
+ 5 1932
= 1942 1943
spec 22 1882 1240
spec 1944 51 1945
subst 1892 1897 1894 1941 1946
subst 1892 1894 1884 1895 1947
= 1887 980
= 188 1
* 570 13
= 1048 1
+ 13 13
= 1051 1
+ 5 13
+ 1 1955
= 510 8
spec 32 5 312
refl 1956
law 1959
subst 1957 1955 1882 1958 1960
+ 502 1
= 1962 31
spec 22 5 1240
spec 1963 13 1964
subst 1954 1956 1883 1961 1965
* 51 13
+ 1967 1967
= 1060 1
+ 13 1967
= 1064 1962
= 1059 1
+ 55 574
= 1068 1
= 1071 8
refl 924
law 1976
subst 1975 574 5 582 1977
= 1068 586
refl 1973
law 1980
subst 1979 55 1 920 1981
subst 1974 924 13 1978 1982
spec 1087 5 1452
subst 1972 1973 13 1983 1984
refl 1970
law 1986
subst 1971 1967 13 1985 1987
+ 1 1059
= 1060 1989
refl 1968
law 1991
subst 1990 1967 13 1985 1992
subst 1969 1970 1953 1988 1993
spec 594 13 601
subst 1952 1968 1953 1994 1995
subst 1952 1953 1883 1966 1996
* 570 8
= 1105 592
spec 1917 1 1918
refl 1998
law 2001
subst 1999 8 13 2000 2002
* 1 18
= 188 2004
refl 1885
law 2006
subst 2005 156 570 621 2007
subst 1950 1998 1951 2003 2008
subst 1950 1951 1883 1997 2009
refl 1886
law 2011
subst 1949 1885 1883 2010 2012
subst 1889 1890 1884 1948 2013
subst 1888 1886 1884 2014 2012
+ 1902 823
+ 51 270
+ 2017 498
= 2018 1
+ 498 823
+ 51 2020
+ 51 499
= 2022 299
= 499 1
+ 1 13
+ 5 2025
= 504 1
spec 32 13 312
subst 2027 1956 1883 1961 2028
+ 5 823
+ 5 2030
= 525 25
= 524 1
+ 1 8
= 530 8
refl 2034
law 2036
subst 2035 8 13 2000 2037
spec 32 1 312
subst 2033 2034 2025 2038 2039
refl 2031
law 2041
subst 2032 2030 2025 2040 2042
spec 1924 823 1925
subst 2024 2031 2026 2043 2044
subst 2024 2026 1883 2029 2045
refl 2021
law 2047
subst 2023 2020 1883 2046 2048
+ 2017 1
+ 51 561
= 2050 2051
spec 899 498 900
spec 2052 823 2053
subst 2019 2021 1884 2049 2054
+ 1902 159
+ 2017 157
= 2057 2050
refl 2056
law 2059
subst 2058 159 823 936 2060
= 1873 940
= 1844 1
s 498
= 1 1907
s 556
s 641
= 2067 141
refl 2066
law 2069
subst 2068 556 498 558 2070
addS 498 0
law 2072
subst 1910 2066 2064 2071 2073
refl 1905
law 2075
subst 2065 1905 2064 2074 2076
= 1844 141
refl 1869
law 2079
subst 2078 157 498 625 2080
subst 2063 2064 1905 2077 2081
subst 2063 1905 1902 1928 2082
refl 1870
law 2084
subst 2062 1869 1902 2083 2085
subst 1881 2056 2016 2061 2086
subst 1881 2016 1884 2055 2087
subst 1881 1884 1886 2015 2088
subst 1875 8 17 1880 2089
mp 1871 1872 2090
intro 2091
mp 1849 1868 2092
mp 1523 185 2093
intro 2094
gen 2095
mp 151 185 2096
intro 2097
dne 2098
mp 161 185 2099
intro 2100
mp 1520 1843 2101
intro 2102
dne 2103
gen 2104
gen 2105
mp 163 1519 2106
intro 2107
imp 134 83
= 8 116
imp 2110 83
all 2111
imp 2112 83
imp 2109 2113
all 2114
imp 154 2115
all 2116
imp 91 83
= 8 0
imp 2119 83
all 2120
imp 2121 83
imp 2118 2122
all 2123
ind 154
spec 91 1 185
mp 91 185 2126
intro 2127
dne 2128
intro 2129
gen 2130
mp 2124 2125 2131
s 101
= 25 2133
imp 2134 83
all 2135
imp 2136 83
s 190
= 8 2138
imp 2139 83
all 2140
imp 2141 83
= 8 101
imp 2143 83
all 2144
imp 2145 83
spec 123 1 185
spec 122 17 2147
imp 110 83
= 392 5
imp 2150 83
all 2151
imp 2152 83
imp 2153 83
imp 2154 1805
spec 2155 1 185
+ 2133 1
= 2157 17
imp 2158 83
all 2159
imp 2160 83
+ 2138 1
= 2162 5
imp 2163 83
all 2164
imp 2165 83
= 2162 6
imp 2167 83
all 2168
imp 2169 83
imp 2153 2170
spec 123 17 185
spec 2171 1 2172
mp 110 2173 185
subst 2166 141 5 1571 2174
mp 2161 185 2175
intro 2176
mp 2149 2156 2177
mp 2146 2148 2178
subst 2142 141 5 1571 2179
mp 2137 185 2180
intro 2181
gen 2182
mp 144 1525 2183
intro 2184
dne 2185
mp 2113 185 2186
intro 2187
= 8 2133
imp 2189 83
all 2190
imp 2191 83
spec 91 6 185
subst 2192 0 1 1817 2193
mp 2113 185 2194
intro 2195
mp 140 2188 2196
intro 2197
dne 2198
intro 2199
gen 2200
intro 2201
gen 2202
mp 2117 2132 2203
mp 155 2108 2204
intro 2205
= 141 0
imp 2207 83
= 6 141
imp 2209 83
all 2210
imp 2211 83
imp 2208 2212
imp 146 2213
all 2214
= 0 0
imp 2216 83
= 0 141
imp 2218 83
all 2219
imp 2220 83
imp 2217 2221
ind 146
refl 0
law 2224
mp 2216 185 2225
intro 2226
dne 2227
intro 2228
mp 2222 2223 2229
= 141 141
spec 2210 1 185
refl 141
law 2233
mp 2231 2232 2234
intro 2235
intro 2236
intro 2237
gen 2238
mp 2215 2230 2239
mp 147 2206 2240
intro 2241
= 117 17
imp 2243 83
all 2244
imp 2245 83
spec 129 5 185
= 2157 5
imp 2248 83
all 2249
imp 2250 83
imp 97 2251
imp 2161 2252
= 2162 17
imp 2254 83
all 2255
imp 2256 83
imp 97 2166
imp 2257 2258
all 2259
spec 114 6 185
spec 2260 1 2261
spec 2253 5 2262
mp 134 2263 185
spec 99 1 185
spec 98 5 2265
subst 1568 5 1 185 1570
mp 1814 2266 2267
mp 152 2264 2268
mp 2246 2247 2269
intro 2270
intro 2271
gen 2272
gen 2273
mp 138 2242 2274
intro 2275
nz 1
law 2277
+ 5 141
= 2279 1685
+ 1 6
= 2281 644
= 6 0
imp 2282 2283
+ 1 116
= 2285 13
= 116 5
imp 2286 2287
all 2288
spec 46 141 185
spec 2289 0 2290
spec 2284 5 2291
+ 17 6
= 2293 1
+ 116 5
= 2295 1
= 1 1820
add0 5
law 2298
refl 1685
law 2300
subst 2297 1685 5 2299 2301
subst 2296 5 1685 2302 185
+ 51 13
= 1 2295
+ 51 17
+ 2306 5
= 2307 1
+ 51 18
= 2309 299
refl 897
law 2311
subst 2310 8 13 2000 2312
+ 2306 1
= 2314 323
spec 899 5 900
spec 2315 1 2316
subst 2308 897 2304 2313 2317
= 2295 13
= 116 1
= 1 1914
= 1914 1
s 1820
= 2323 141
refl 1686
law 2325
subst 2324 1685 5 2299 2326
addS 5 0
law 2328
subst 2322 1686 6 2327 2329
refl 1681
law 2331
subst 2321 1681 6 2330 2332
subst 2320 1681 595 1919 2333
refl 7
law 2335
subst 2319 6 595 2334 2336
subst 2296 896 2304 2318 2337
subst 2305 7 2304 2338 2336
+ 17 595
= 2340 1
spec 324 1 325
subst 2341 897 2304 2313 2342
= 2293 25
refl 2279
law 2345
subst 2344 141 299 1699 2346
subst 2294 1389 2304 2343 2347
subst 2294 2304 7 2339 2348
subst 2294 7 1685 2303 2349
mp 2280 2292 2350
mp 2207 2278 2351
mp 83 185 2352
intro 2353
gen 2354
mp 127 185 2355
intro 2356
dne 2357
intro 2358
gen 2359
mp 130 2276 2360
intro 2361
= 2157 116
imp 2363 83
all 2364
imp 2365 83
spec 2364 1 185
+ 2133 5
= 2368 141
= 1 461
refl 25
law 2371
subst 2370 25 5 185 2372
subst 1568 5 25 2373 1570
= 2368 1
+ 51 42
s 25
s 461
= 1 2378
= 2378 1
+ 42 51
+ 5 101
+ 2382 51
= 2383 1
+ 1 2306
spec 1390 17 1392
+ 1 1914
+ 5 968
= 2388 8
spec 534 51 535
refl 2387
law 2391
subst 2389 1914 2306 2390 2392
+ 2382 1
= 2394 308
spec 22 17 1240
spec 2395 51 2396
subst 2384 2387 2385 2393 2397
subst 2384 2385 2376 2386 2398
s 42
= 1 2383
+ 42 0
s 2402
+ 2382 0
s 2404
= 2405 141
add0 42
law 2407
refl 2403
law 2409
subst 2406 2402 42 2408 2410
addS 42 0
law 2412
subst 2384 2403 2400 2411 2413
refl 2381
law 2415
subst 2401 2381 2400 2414 2416
= 2378 141
spec 534 1 535
refl 2377
law 2420
subst 2418 25 42 2419 2421
subst 2380 2400 2381 2417 2422
subst 2380 2381 2376 2399 2423
subst 2379 2377 2376 2424 2421
+ 961 5
= 2426 1
+ 51 461
= 2428 299
refl 323
law 2430
subst 2429 25 42 2419 2431
+ 961 1
= 2433 408
spec 899 17 900
spec 2434 1 2435
subst 2427 323 2376 2432 2436
= 2368 13
= 2133 1
= 1 968
= 968 1
s 1818
= 2442 141
refl 2323
law 2444
subst 2443 1820 17 1822 2445
addS 17 0
law 2447
subst 2441 2323 116 2446 2448
refl 1914
law 2450
subst 2440 1914 116 2449 2451
subst 2439 1914 2306 2390 2452
refl 117
law 2454
subst 2438 116 2306 2453 2455
subst 2375 2314 2376 2437 2456
subst 2375 2376 2377 2425 2457
subst 2369 25 5 2374 2458
mp 118 2367 2459
intro 2460
mp 2366 185 2461
intro 2462
gen 2463
mp 96 185 2464
intro 2465
dne 2466
intro 2467
gen 2468
gen 2469
mp 124 2362 2470
intro 2471
= 392 17
imp 2473 83
all 2474
imp 2475 83
= 846 101
imp 2477 83
all 2478
imp 2479 83
= 391 17
spec 2478 8 185
+ 215 18
= 2483 1
= 1 191
refl 102
law 2486
subst 2485 102 17 185 2487
subst 1557 17 102 2488 1564
= 2483 13
= 1 190
= 1 216
refl 191
law 2493
subst 2492 191 101 185 2494
refl 101
law 2496
subst 2491 101 191 2495 2497
+ 1 836
+ 216 5
= 1 2500
= 2500 1
+ 17 215
+ 2503 5
= 2504 1
+ 5 867
spec 32 190 312
+ 17 762
= 2508 25
+ 1 215
= 846 2510
spec 15 190 185
spec 2511 1 2512
refl 393
law 2514
subst 2509 392 867 2513 2515
+ 2503 1
+ 17 846
= 2517 2518
spec 464 190 465
spec 2519 1 2520
subst 2505 393 2506 2516 2521
subst 2505 2506 2499 2507 2522
= 2500 13
spec 2511 5 2512
refl 447
law 2526
subst 2524 191 836 2525 2527
subst 2502 1425 2499 2523 2528
subst 2501 447 2499 2529 2527
+ 190 13
+ 215 502
= 2532 1
+ 1 191
+ 5 216
= 2535 8
refl 2534
law 2537
subst 2536 191 836 2525 2538
v n6
+ 2540 8
+ 2540 1
+ 5 2542
= 2541 2543
all 2544
spec 34 190 185
spec 2545 1 2546
spec 848 5 2547
subst 2533 2534 2499 2539 2548
= 2483 846
refl 391
law 2551
subst 2550 8 13 2000 2552
subst 2484 2531 2499 2549 2553
subst 2484 2499 447 2530 2554
subst 2490 191 101 2498 2555
subst 2484 102 17 2489 2556
mp 2481 2482 2557
intro 2558
mp 2480 185 2559
intro 2560
gen 2561
mp 105 185 2562
intro 2563
dne 2564
mp 2476 185 2565
intro 2566
gen 2567
mp 105 185 2568
intro 2569
dne 2570
intro 2571
intro 2572
gen 2573
gen 2574
gen 2575
mp 115 2472 2576
intro 2577
= 1685 1
spec 95 0 185
= 1820 1
subst 2581 5 1 185 2299
mp 2579 2580 2582
intro 2583
intro 2584
gen 2585
gen 2586
mp 100 2578 2587
intro 2588
spec 89 1 185
spec 3 1 185
mp 3 2590 2591
intro 2592
gen 2593
mp 92 2589 2594
intro 2595
= 644 1
spec 84 0 185
mp 2597 2598 1689
intro 2599
gen 2600
mp 87 2596 2601
intro 2602
* 209 5
= 2604 1
* 5 209
= 2606 1
+ 604 64
* 5 101
* 5 17
+ 2609 2610
= 2611 1
+ 70 64
* 101 5
+ 2614 2610
+ 2614 1
= 2615 2616
spec 66 1 185
spec 65 5 2618
refl 2613
law 2620
subst 2617 64 59 2619 2621
+ 1 2610
= 2611 2623
spec 65 17 2618
refl 2608
law 2626
subst 2624 604 70 2625 2627
subst 2612 2613 77 2622 2628
* 5 102
+ 2609 59
= 2630 2631
spec 74 1 185
spec 73 17 2633
spec 2632 5 2634
subst 2607 2608 77 2629 2635
* 209 1
= 2637 1111
spec 66 18 185
spec 2638 1 2639
subst 2605 2004 77 2636 2640
gen 2641
gen 2642
gen 2643
mp 81 2603 2644
intro 2645
* 17 2279
* 17 141
+ 69 2648
= 2647 2649
imp 72 2650
all 2651
* 5 644
* 5 0
+ 59 2654
= 2653 2655
ind 72
* 17 1685
= 2658 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2662 2663
* 17 0
= 1 2665
mul0 5
law 2667
refl 2654
law 2669
subst 2666 2654 0 2668 2670
refl 2661
law 2672
subst 2664 0 2654 2671 2673
= 1 2662
add0 59
law 2676
subst 2675 2661 59 2677 2673
subst 2660 2661 2655 2674 2678
= 2658 70
refl 2653
law 2681
subst 2680 644 1 1689 2682
subst 2659 59 2655 2679 2683
mp 2656 2657 2684
* 101 2293
= 2686 1
* 17 9
s 18
* 101 2689
= 2690 1
+ 68 17
* 101 18
+ 2693 101
= 2694 1
+ 71 17
* 101 17
+ 2697 2614
+ 2698 101
= 2699 1
+ 70 17
+ 69 2701
+ 2614 101
+ 2697 2703
+ 2697 1
= 2704 2705
* 101 6
= 1 2707
mulS 17 1
law 2709
refl 2648
law 2711
subst 2708 2648 2701 2710 2712
refl 2702
law 2714
subst 2706 2701 2648 2713 2715
+ 2698 1
+ 2697 2616
= 2717 2718
* 190 101
+ 2720 5
+ 2721 1
+ 2720 8
= 2722 2723
all 2724
spec 23 69 185
spec 2725 70 2726
spec 2719 17 2727
subst 2700 2702 2649 2716 2728
= 2694 533
refl 2692
law 2731
subst 2730 68 71 185 2732
subst 2695 2696 2649 2729 2733
mulS 17 8
law 2735
subst 2691 2692 2649 2734 2736
= 2686 1322
addS 5 1
law 2739
refl 2647
law 2741
subst 2738 2279 9 2740 2742
subst 2687 2688 2649 2737 2743
intro 2744
gen 2745
mp 2652 2685 2746
gen 2747
gen 2748
mp 75 2646 2749
intro 2750
* 5 141
* 141 5
= 2752 2753
imp 65 2754
all 2755
= 495 48
ind 65
= 2654 1
= 1 168
refl 48
law 2761
subst 2760 48 0 563 2762
mul0 1
law 2764
subst 2759 0 48 2763 2765
mp 2757 2758 2766
* 17 6
= 2768 1
+ 59 5
+ 69 17
= 2771 1
+ 64 5
* 6 17
= 1 2774
spec 62 1 185
spec 61 5 2776
refl 2753
law 2778
subst 2775 2753 2773 2777 2779
= 2771 42
refl 2770
law 2782
subst 2781 59 64 185 2783
subst 2772 2773 2753 2780 2784
mulS 5 1
law 2786
subst 2769 2770 2753 2785 2787
intro 2788
gen 2789
mp 2756 2767 2790
gen 2791
mp 67 2751 2792
intro 2793
* 6 141
+ 2752 141
= 2795 2796
imp 61 2797
all 2798
* 141 0
+ 495 0
= 2800 2801
ind 61
* 6 0
= 2804 1
= 0 1
+ 2654 0
= 1 2807
add0 495
law 2809
refl 2801
law 2811
subst 2808 2801 495 2810 2812
= 1 2654
refl 495
law 2815
subst 2814 495 0 2765 2816
subst 2806 495 2801 2813 2817
mul0 141
law 2819
subst 2805 0 2801 2818 2820
mp 2802 2803 2821
* 116 6
= 2823 1
+ 58 6
* 116 5
+ 2826 116
= 2827 1
+ 60 6
+ 69 5
+ 2830 116
= 2831 1
+ 60 5
s 2833
+ 2830 17
s 2835
= 2836 1
+ 2770 1
s 2838
+ 2771 5
s 2840
= 2841 1
+ 2770 141
+ 2771 6
= 2844 2281
= 1 2768
refl 2752
law 2847
subst 2846 2752 2770 2787 2848
refl 2843
law 2850
subst 2845 2770 2752 2849 2851
= 1 2844
addS 2770 1
law 2854
subst 2853 2843 2839 2855 2851
subst 2842 2843 2796 2852 2856
= 2836 141
+ 2830 1
+ 2663 5
= 2859 2860
+ 2697 5
+ 2862 1
+ 2705 5
= 2863 2864
all 2865
spec 29 59 185
spec 2866 1 2867
spec 2861 5 2868
refl 2834
law 2870
subst 2858 2833 2838 2869 2871
subst 2837 2839 2796 2857 2872
addS 60 5
law 2874
subst 2832 2834 2796 2873 2875
= 2827 2285
refl 2825
law 2878
subst 2877 58 60 185 2879
subst 2828 2829 2796 2876 2880
mulS 6 1
law 2882
subst 2824 2825 2796 2881 2883
intro 2884
gen 2885
mp 2799 2822 2886
gen 2887
mp 63 2794 2888
intro 2889
* 51 141
= 2891 141
imp 56 2892
all 2893
* 51 0
= 2895 0
ind 56
mul0 51
law 2898
mp 2896 2897 2899
* 51 6
= 2901 1
+ 55 51
+ 574 51
= 2904 1
+ 55 0
s 2906
+ 574 0
s 2908
= 2909 1
s 55
s 574
= 2912 141
refl 2911
law 2914
subst 2913 55 1 185 2915
= 2909 141
add0 55
law 2918
refl 2907
law 2920
subst 2917 2906 55 2919 2921
subst 2910 2911 141 2916 2922
addS 55 0
law 2924
subst 2905 2907 141 2923 2925
mulS 51 1
law 2927
subst 2902 2903 141 2926 2928
intro 2929
gen 2930
mp 2894 2900 2931
mp 57 2890 2932
intro 2933
= 723 1
+ 495 1
+ 2654 5
= 2937 1
= 2937 13
refl 2936
law 2940
subst 2939 495 0 2765 2941
subst 2938 2 1 2591 2942
mulS 1 0
law 2944
subst 2935 2936 1 2943 2945
gen 2946
mp 54 2934 2947
intro 2948
* 0 141
= 2950 0
imp 49 2951
all 2952
* 0 0
= 2954 0
ind 49
mul0 0
law 2957
mp 2955 2956 2958
* 0 6
= 2960 1
+ 48 0
+ 168 0
= 2963 1
add0 48
law 2965
subst 2964 48 0 185 2966
mulS 0 1
law 2968
subst 2961 2962 0 2967 2969
intro 2970
gen 2971
mp 2953 2959 2972
mp 50 2949 2973
intro 2974
= 102 25
= 101 17
imp 2976 2977
= 392 8
= 190 5
imp 2979 2980
all 2981
spec 40 17 185
spec 2982 5 2983
spec 2978 1 2984
= 461 1
= 2382 1
spec 14 5 1679
subst 2987 13 8 2988 185
subst 2986 42 8 2989 2419
mp 36 2985 2990
intro 2991
gen 2992
gen 2993
gen 2994
mp 47 2975 2995
intro 2996
+ 17 141
= 2998 2279
imp 2999 37
imp 38 3000
all 3001
= 1685 644
imp 3003 93
ind 38
= 17 1
subst 2581 644 1 1689 185
subst 3006 1685 1 3007 2302
intro 3008
mp 3004 3005 3009
= 2377 9
inj 25 8
law 3012
+ 101 6
= 3014 1
subst 3015 2279 9 2740 185
= 1 3014
addS 17 1
law 3018
refl 2998
law 3020
subst 3017 2998 2377 3019 3021
subst 2380 2998 9 3016 3022
mp 3011 3013 3023
mp 36 185 3024
intro 3025
intro 3026
gen 3027
mp 3002 3010 3028
gen 3029
gen 3030
mp 41 2997 3031
intro 3032
+ 101 18
= 3034 1
+ 209 5
= 3036 1
spec 1055 1 1056
= 3036 13
refl 19
law 3040
subst 3039 18 502 536 3041
subst 3037 1962 31 3038 3042
= 1 3036
+ 209 1
= 3045 514
spec 449 5 450
spec 3046 1 3047
subst 3044 19 20 3048 3041
subst 3035 19 31 3043 3049
gen 3050
gen 3051
gen 3052
mp 35 3033 3053
intro 3054
+ 17 13
+ 461 17
= 1 3057
spec 449 1 450
spec 463 5 3059
refl 26
law 3061
subst 3058 26 3056 3060 3062
= 3034 102
refl 20
law 3065
subst 3064 8 13 2000 3066
subst 3035 3056 26 3063 3067
subst 3037 20 26 3068 3048
gen 3069
gen 3070
gen 3071
mp 30 3055 3072
intro 3073
+ 18 141
+ 17 2279
= 3075 3076
imp 21 3077
all 3078
+ 8 0
+ 5 644
= 3080 3081
ind 21
+ 18 0
= 3084 1
= 18 25
= 1 1685
refl 644
law 3088
subst 3087 644 1 1689 3089
subst 3086 1 644 3090 1878
add0 8
law 3092
subst 3085 8 3081 3091 3093
mp 3082 3083 3094
+ 209 6
= 3096 1
s 19
s 3036
= 3099 1
s 20
s 3034
= 3102 1
+ 17 9
+ 101 2689
= 3105 102
= 1 2293
subst 3107 2279 9 2740 2346
refl 3104
law 3109
subst 3106 9 2279 3108 3110
= 1 3105
addS 17 8
law 3113
subst 3112 3104 3101 3114 3110
subst 3103 3104 3076 3111 3115
= 3099 141
refl 3098
law 3118
subst 3117 19 20 185 3119
subst 3100 3101 3076 3116 3120
addS 18 1
law 3122
subst 3097 3098 3076 3121 3123
intro 3124
gen 3125
mp 3079 3095 3126
gen 3127
gen 3128
mp 24 3074 3129
intro 3130
+ 141 5
= 2279 3132
imp 14 3133
all 3134
= 644 2
ind 14
+ 0 5
= 1 3138
refl 2
law 3140
subst 3139 2 1 2591 3141
subst 2579 1 2 3142 1689
mp 3136 3137 3143
= 2689 1
s 13
+ 6 17
= 1 3147
spec 11 1 185
spec 10 5 3149
refl 3132
law 3151
subst 3148 3132 3146 3150 3152
= 2689 141
refl 9
law 3155
subst 3154 8 13 185 3156
subst 3145 3146 3132 3153 3157
subst 2294 9 3132 3158 2740
intro 3159
gen 3160
mp 3135 3144 3161
gen 3162
mp 16 3131 3163
intro 3164
+ 6 141
s 2279
= 3166 3167
imp 10 3168
all 3169
+ 141 0
= 3171 1684
ind 10
+ 6 0
= 3174 1
subst 2209 1 644 3090 2234
add0 141
law 3177
subst 3175 141 1684 3176 3178
mp 3172 3173 3179
+ 116 6
= 3181 1
s 7
s 2295
= 3184 1
s 9
s 2689
= 3187 141
refl 3186
law 3189
subst 3188 9 2279 3108 3190
= 3184 141
refl 3183
law 3193
subst 3192 7 9 185 3194
subst 3185 3186 3167 3191 3195
addS 6 1
law 3197
subst 3182 3183 3167 3196 3198
intro 3199
gen 3200
mp 3170 3180 3201
gen 3202
mp 12 3165 3203
intro 3204
+ 0 141
= 3206 141
imp 3 3207
all 3208
+ 0 0
= 3210 0
ind 3
add0 0
law 3213
mp 3211 3212 3214
+ 0 6
= 3216 1
s 2
s 3138
= 3219 141
refl 3218
law 3221
subst 3220 2 1 185 3222
addS 0 1
law 3224
subst 3217 3218 141 3223 3225
intro 3226
gen 3227
mp 3209 3215 3228
mp 4 3205 3229"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((Nat.succ (Nat.succ 0)) * n0) + (0 * n1)) + (Nat.succ 0)) + (0 + ((0 * n2) + ((Nat.succ (Nat.succ 0)) * n3)))) = ((((0 * n0) + ((Nat.succ (Nat.succ 0)) * n1)) + 0) + (0 + (((Nat.succ (Nat.succ 0)) * n2) + (0 * n3))))) → False)) → False) → False)) → False) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) * n0) + (0 * n1)) + (Nat.succ 0)) + (0 + ((0 * n2) + ((Nat.succ (Nat.succ 0)) * n3)))) = ((((0 * n0) + ((Nat.succ (Nat.succ 0)) * n1)) + 0) + (0 + (((Nat.succ (Nat.succ 0)) * n2) + (0 * n3))))))) → False))) :=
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
