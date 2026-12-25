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
  peanis_table% "v n3
z
s 1
+ 0 2
* 0 3
v n2
+ 5 1
* 5 6
+ 4 7
v n1
* 1 9
s 2
v n0
* 11 12
+ 10 13
+ 1 14
+ 8 15
* 5 3
* 0 6
+ 17 18
* 11 9
* 1 12
+ 20 21
+ 1 22
+ 19 23
= 16 24
bot
imp 25 26
all 27
imp 28 26
imp 29 26
all 30
imp 31 26
all 32
all 33"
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
* 45 1
= 49 1
all 50
* 6 1
* 5 1
+ 53 1
= 52 54
all 55
all 56
* 1 5
= 53 58
all 59
all 60
* 17 8
* 17 5
* 17 1
+ 63 64
= 62 65
all 66
all 67
all 68
* 18 1
+ 64 53
= 70 71
all 72
all 73
all 74
+ 5 45
* 5 76
s 45
* 78 1
= 77 79
bot
imp 80 81
all 82
imp 83 81
all 84
+ 17 45
* 17 86
= 87 79
imp 88 81
all 89
hyp
spec 84 5 91
v n4
+ 93 45
* 93 94
v n3
+ 96 0
* 96 97
+ 95 98
* 0 5
+ 100 79
+ 0 101
+ 99 102
* 96 94
* 93 97
+ 104 105
* 78 5
+ 107 42
+ 0 108
+ 106 109
= 103 110
imp 111 81
all 112
imp 113 81
imp 114 81
all 115
imp 116 81
v n5
+ 118 45
* 118 119
+ 93 0
* 93 121
+ 120 122
+ 123 102
* 93 119
* 118 121
+ 125 126
+ 127 109
= 124 128
imp 129 81
all 130
imp 131 81
imp 132 81
all 133
imp 134 81
* 0 18
+ 136 79
+ 0 137
+ 99 138
* 78 18
+ 140 42
+ 0 141
+ 106 142
= 139 143
imp 144 81
all 145
imp 146 81
spec 133 8 91
+ 96 45
* 96 149
+ 17 0
* 17 151
+ 150 152
* 0 8
* 96 17
+ 155 17
* 78 156
+ 154 157
+ 0 158
+ 153 159
* 17 149
* 96 151
+ 161 162
* 78 8
* 0 156
+ 164 165
+ 0 166
+ 163 167
= 160 168
spec 145 156 91
* 150 45
* 107 0
+ 171 172
* 87 45
* 79 0
+ 174 175
+ 173 176
* 107 45
* 150 0
+ 178 179
* 79 45
* 87 0
+ 181 182
+ 180 183
= 177 184
+ 160 184
+ 168 184
= 186 187
* 93 96
+ 189 96
* 78 190
+ 136 191
+ 0 192
+ 99 193
+ 194 1
* 0 190
+ 140 196
+ 0 197
+ 106 198
+ 199 1
= 195 200
= 194 199
imp 201 202
+ 96 17
* 0 204
* 118 93
+ 206 93
* 78 207
+ 205 208
+ 0 209
+ 123 210
+ 211 1
= 212 8
= 211 5
imp 213 214
all 215
spec 40 160 91
spec 216 168 217
spec 203 184 218
mp 188 219 91
intro 220
* 78 17
* 222 45
* 95 0
+ 223 224
+ 225 180
+ 194 226
= 227 1
+ 168 177
+ 199 226
= 200 230
* 95 45
* 222 0
+ 232 233
+ 234 173
= 1 235
refl 177
law 237
subst 236 177 184 91 238
refl 187
law 240
subst 231 184 177 239 241
* 17 17
* 17 96
* 96 96
+ 96 245
+ 244 246
+ 244 247
+ 243 248
+ 17 249
+ 17 250
+ 5 251
+ 5 252
+ 1 253
+ 1 254
+ 199 235
= 1 256
= 256 1
+ 244 244
+ 17 259
+ 5 260
+ 5 261
+ 1 262
+ 1 263
+ 243 246
+ 17 265
+ 264 266
* 96 93
+ 268 268
+ 96 269
+ 17 270
+ 17 271
+ 5 272
+ 5 273
* 93 93
+ 93 275
+ 245 276
+ 96 277
+ 274 278
= 279 1
+ 263 266
+ 1 281
+ 273 278
+ 5 283
= 284 8
= 283 1
+ 262 266
+ 1 287
+ 272 278
+ 5 289
= 290 8
= 289 1
+ 261 266
+ 5 293
+ 271 278
+ 17 295
= 296 25
= 295 1
+ 260 266
+ 5 299
+ 270 278
+ 17 301
= 302 25
= 301 1
+ 259 266
+ 17 305
+ 269 278
+ 96 307
+ 96 1
= 308 309
= 307 1
+ 243 247
+ 17 312
+ 244 313
+ 268 276
+ 245 315
+ 96 316
+ 268 317
= 318 1
+ 244 312
+ 17 320
+ 268 316
+ 96 322
= 323 309
+ 245 1
+ 268 325
+ 268 1
+ 245 327
= 326 328
* 93 118
+ 330 8
+ 330 1
+ 5 332
= 331 333
all 334
spec 34 244 91
spec 335 243 336
spec 329 247 337
refl 321
law 339
subst 324 320 249 338 340
+ 268 309
+ 96 327
= 342 343
spec 335 17 336
spec 344 312 345
subst 319 321 250 341 346
+ 244 266
+ 244 348
+ 268 278
+ 268 350
= 351 327
= 350 1
+ 244 265
+ 17 354
+ 268 277
+ 96 356
= 357 309
spec 329 246 337
refl 355
law 360
subst 358 354 312 359 361
spec 344 265 345
subst 353 355 313 362 363
refl 349
law 365
subst 352 348 313 364 366
+ 269 1
+ 268 327
= 368 369
+ 330 5
+ 371 1
= 372 331
all 373
spec 23 244 91
spec 374 244 375
spec 370 266 376
subst 311 349 314 367 377
subst 311 314 250 347 378
refl 306
law 380
subst 310 305 250 379 381
+ 270 1
+ 96 368
= 383 384
+ 93 5
+ 386 1
+ 93 8
= 387 388
all 389
spec 23 17 91
spec 390 259 391
spec 385 266 392
subst 304 306 251 382 393
refl 300
law 395
subst 303 299 251 394 396
+ 271 1
+ 17 383
= 398 399
+ 96 5
+ 401 1
+ 96 8
= 402 403
all 404
spec 23 5 91
spec 405 260 406
spec 400 266 407
subst 298 300 252 397 408
refl 294
law 410
subst 297 293 252 409 411
+ 272 1
+ 17 398
= 413 414
spec 405 261 406
spec 415 266 416
subst 292 294 253 412 417
refl 288
law 419
subst 291 287 253 418 420
+ 273 1
+ 5 413
= 422 423
spec 23 1 91
spec 22 262 425
spec 424 266 426
subst 286 288 254 421 427
refl 282
law 429
subst 285 281 254 428 430
+ 274 1
+ 5 422
= 432 433
spec 22 263 425
spec 434 266 435
subst 280 282 255 431 436
+ 264 177
+ 274 235
= 439 432
= 235 1
+ 17 243
+ 246 442
+ 276 246
= 444 1
+ 243 245
+ 17 446
+ 96 447
+ 245 275
+ 96 449
+ 93 450
= 451 1
+ 96 446
+ 17 453
+ 93 449
+ 96 455
= 456 309
+ 93 325
+ 93 1
+ 245 459
= 458 460
+ 118 8
+ 118 1
+ 5 463
= 462 464
all 465
spec 34 96 91
spec 466 243 467
spec 461 245 468
refl 454
law 470
subst 457 453 265 469 471
+ 93 309
+ 96 459
= 473 474
spec 466 17 467
spec 475 446 476
subst 452 454 266 472 477
+ 245 442
+ 96 479
+ 275 246
+ 93 481
= 482 459
= 481 1
+ 245 243
+ 17 485
+ 275 245
+ 96 487
= 488 309
+ 275 1
+ 1 275
= 490 491
spec 15 245 91
spec 492 243 493
refl 486
law 495
subst 489 485 446 494 496
+ 275 309
+ 96 490
= 498 499
* 118 118
+ 501 8
+ 501 1
+ 5 503
= 502 504
all 505
spec 34 245 91
spec 506 17 507
spec 500 243 508
subst 484 486 447 497 509
refl 480
law 511
subst 483 479 447 510 512
+ 276 1
+ 93 490
= 514 515
+ 118 5
+ 517 1
= 518 462
all 519
spec 23 96 91
spec 520 245 521
spec 516 442 522
subst 445 480 448 513 523
subst 445 448 266 478 524
+ 246 176
+ 276 173
= 527 514
= 173 1
+ 442 0
add0 442
law 531
+ 442 175
+ 246 172
+ 246 1
= 534 535
= 172 1
+ 1 1
* 538 0
mul0 538
law 540
* 1 0
= 172 542
= 107 1
+ 45 45
* 545 1
* 545 5
= 547 1
+ 49 49
* 45 5
+ 550 550
= 551 1
+ 1 49
+ 5 550
= 554 8
spec 50 1 91
refl 553
law 557
subst 555 49 1 556 558
+ 1 550
= 551 560
refl 549
law 562
subst 561 49 1 556 563
subst 552 553 538 559 564
= 546 549
+ 45 5
* 567 1
+ 49 53
= 568 569
all 570
spec 74 45 91
spec 571 45 572
spec 566 1 573
subst 548 549 538 565 574
= 107 58
= 1 545
= 545 1
+ 45 0
s 579
s 1
= 580 581
add0 45
law 583
refl 580
law 585
subst 582 579 45 584 586
addS 45 0
law 588
subst 578 580 78 587 589
refl 545
law 591
subst 577 545 78 590 592
refl 79
law 594
subst 576 78 545 593 595
subst 544 546 538 575 596
refl 175
law 598
subst 543 79 538 597 599
subst 537 539 0 541 600
refl 533
law 602
subst 536 175 0 601 603
+ 1 172
= 173 605
= 171 1
* 442 45
* 246 45
= 609 1
* 17 45
* 243 45
+ 611 612
* 96 45
* 245 45
+ 614 615
= 616 1
+ 17 612
+ 96 615
= 619 309
spec 47 243 91
refl 618
law 622
subst 620 612 243 621 623
+ 1 615
= 616 625
spec 47 17 91
refl 613
law 628
subst 626 611 17 627 629
subst 617 618 442 624 630
* 246 1
* 96 1
* 245 1
+ 633 634
= 632 635
* 386 1
* 93 1
+ 638 53
= 637 639
all 640
spec 74 17 91
spec 641 243 642
spec 636 45 643
subst 610 613 442 631 644
= 171 46
= 150 1
+ 45 17
* 17 648
+ 45 96
* 96 650
= 651 1
+ 611 243
+ 614 245
+ 1 245
= 654 655
refl 653
law 657
subst 656 611 17 627 658
+ 45 1
* 96 660
+ 614 633
= 661 662
* 93 8
* 93 5
+ 665 638
= 664 666
all 667
spec 68 17 91
spec 668 45 669
spec 663 17 670
subst 652 653 442 659 671
= 150 633
+ 1 96
= 309 674
spec 15 17 91
spec 675 45 676
refl 87
law 678
subst 673 86 648 677 679
subst 647 649 442 672 680
refl 174
law 682
subst 646 87 442 681 683
subst 607 608 442 645 684
refl 176
law 686
subst 606 174 442 685 687
subst 529 533 530 604 688
subst 529 530 442 532 689
refl 526
law 691
subst 528 176 442 690 692
+ 1 173
= 235 694
= 234 1
+ 246 0
add0 246
law 698
+ 276 233
= 700 514
= 233 1
+ 5 5
* 703 0
mul0 703
law 705
= 233 542
= 222 1
* 545 17
= 709 1
* 45 17
+ 711 711
= 712 1
+ 17 711
= 714 25
spec 50 5 91
refl 554
law 717
subst 715 550 5 716 718
+ 1 711
= 712 720
refl 551
law 722
subst 721 550 5 716 723
subst 713 554 703 719 724
spec 566 5 573
subst 710 551 703 725 726
* 1 17
= 222 728
refl 107
law 730
subst 729 78 545 593 731
subst 708 547 703 727 732
refl 172
law 734
subst 707 107 703 733 735
subst 702 704 0 706 736
refl 534
law 738
subst 701 172 0 737 739
+ 1 233
= 234 741
= 232 1
* 276 45
= 744 1
* 93 45
* 275 45
+ 746 747
= 748 1
+ 93 747
= 750 459
spec 47 245 91
refl 619
law 753
subst 751 615 245 752 754
+ 1 747
= 748 756
spec 47 96 91
refl 616
law 759
subst 757 614 96 758 760
subst 749 619 246 755 761
* 276 1
* 275 1
+ 638 764
= 763 765
* 517 1
* 118 1
+ 768 53
= 767 769
all 770
spec 74 96 91
spec 771 245 772
spec 766 45 773
subst 745 616 246 762 774
= 232 46
= 95 1
+ 45 93
* 93 778
= 779 1
+ 746 275
= 781 491
refl 654
law 783
subst 782 614 96 758 784
* 93 660
+ 746 638
= 786 787
* 118 8
* 118 5
+ 790 768
= 789 791
all 792
spec 68 96 91
spec 793 45 794
spec 788 96 795
subst 780 654 246 785 796
= 95 638
+ 1 93
= 459 799
spec 15 96 91
spec 800 45 801
refl 150
law 803
subst 798 149 650 802 804
subst 777 651 246 797 805
refl 171
law 807
subst 776 150 246 806 808
subst 743 609 246 775 809
refl 173
law 811
subst 742 171 246 810 812
subst 696 534 697 740 813
subst 696 697 246 699 814
subst 695 173 246 815 238
subst 441 526 443 693 816
subst 441 443 266 525 817
refl 438
law 819
subst 440 177 266 818 820
+ 1 235
= 256 822
= 199 1
+ 1 703
+ 1 825
+ 260 826
+ 17 17
+ 5 828
+ 5 829
+ 270 830
= 831 1
+ 5 259
+ 5 833
+ 1 834
+ 1 835
+ 17 836
+ 17 269
+ 17 838
+ 5 839
+ 5 840
+ 96 841
= 842 1
+ 17 835
+ 1 844
+ 96 840
+ 5 846
= 847 8
= 846 1
+ 17 834
+ 1 850
+ 96 839
+ 5 852
= 853 8
= 852 1
+ 17 833
+ 5 856
+ 96 838
+ 17 858
= 859 25
+ 96 25
+ 17 309
= 861 862
+ 5 459
= 388 864
all 865
spec 34 17 91
spec 866 5 867
spec 863 259 868
refl 857
law 870
subst 860 856 261 869 871
spec 863 833 868
subst 855 857 262 872 873
refl 851
law 875
subst 854 850 262 874 876
+ 5 309
= 403 878
spec 866 1 867
spec 879 834 880
subst 849 851 263 877 881
refl 845
law 883
subst 848 844 263 882 884
spec 879 835 880
subst 843 845 264 885 886
+ 259 826
+ 17 888
+ 269 830
+ 96 890
= 891 309
= 890 1
+ 5 244
+ 5 894
+ 1 895
+ 1 896
+ 244 897
+ 17 268
+ 17 899
+ 5 900
+ 5 901
+ 268 902
= 903 1
+ 244 896
+ 1 905
+ 268 901
+ 5 907
= 908 8
= 907 1
+ 244 895
+ 1 911
+ 268 900
+ 5 913
= 914 8
= 913 1
+ 244 894
+ 5 917
+ 268 899
+ 17 919
= 920 25
+ 268 25
+ 17 327
= 922 923
spec 335 5 336
spec 924 244 925
refl 918
law 927
subst 921 917 833 926 928
spec 924 894 925
subst 916 918 834 929 930
refl 912
law 932
subst 915 911 834 931 933
+ 268 8
+ 5 327
= 935 936
spec 335 1 336
spec 937 895 938
subst 910 912 835 934 939
refl 906
law 941
subst 909 905 835 940 942
spec 937 896 938
subst 904 906 836 943 944
+ 244 826
+ 244 946
+ 268 830
+ 268 948
= 949 327
= 948 1
+ 244 825
+ 1 952
+ 268 829
+ 5 954
= 955 8
= 954 1
+ 244 703
+ 1 958
+ 268 828
+ 5 960
= 961 8
= 960 1
+ 244 5
+ 5 964
+ 268 17
+ 17 966
= 967 25
+ 1 268
= 327 969
spec 15 244 91
spec 970 5 971
refl 965
law 973
subst 968 964 894 972 974
spec 924 5 925
subst 963 965 895 975 976
refl 959
law 978
subst 962 958 895 977 979
spec 937 703 938
subst 957 959 896 980 981
refl 953
law 983
subst 956 952 896 982 984
spec 937 825 938
subst 951 953 897 985 986
refl 947
law 988
subst 950 946 897 987 989
spec 370 826 376
subst 893 947 898 990 991
subst 893 898 836 945 992
refl 889
law 994
subst 892 888 836 993 995
spec 385 826 392
subst 832 889 837 996 997
subst 832 837 264 887 998
+ 260 167
+ 270 198
= 1001 383
= 198 1
+ 0 826
spec 3 826 91
= 198 2
= 197 1
+ 826 0
add0 826
law 1009
+ 826 165
+ 830 196
+ 830 1
= 1012 1013
= 196 1
+ 17 244
* 0 1016
spec 43 1016 91
= 196 42
= 190 1
+ 244 17
spec 970 17 971
= 190 674
* 1 93
= 638 1024
spec 60 96 91
spec 1025 17 1026
refl 156
law 1028
subst 1023 155 244 1027 1029
subst 1020 1021 1016 1022 1030
refl 165
law 1032
subst 1019 156 1016 1031 1033
subst 1015 1017 0 1018 1034
refl 1011
law 1036
subst 1014 165 0 1035 1037
+ 1 196
= 197 1039
= 140 1
* 545 13
+ 5 17
* 545 1043
= 1044 1
+ 13 13
+ 1043 1043
= 1047 1
+ 5 13
+ 1 1049
+ 17 1043
+ 5 1051
= 1052 8
all 879
spec 34 5 91
spec 1054 1 1055
spec 32 5 1056
refl 1050
law 1058
subst 1053 1049 825 1057 1059
+ 1043 1
= 1061 31
spec 22 5 425
spec 1062 13 1063
subst 1048 1050 826 1060 1064
* 45 13
+ 1066 1066
* 45 1043
+ 1068 1068
= 1069 1
+ 13 1066
+ 1043 1068
= 1072 1061
= 1068 1
+ 49 550
+ 550 711
= 1076 1
+ 5 711
= 1078 8
refl 560
law 1080
subst 1079 550 5 716 1081
= 1076 720
refl 1075
law 1084
subst 1083 49 1 556 1085
subst 1077 560 13 1082 1086
* 45 8
+ 550 49
= 1088 1089
all 1090
spec 68 45 91
spec 1091 1 1092
spec 1090 5 1093
subst 1074 1075 13 1087 1094
refl 1071
law 1096
subst 1073 1066 13 1095 1097
+ 1 1068
= 1069 1099
refl 1067
law 1101
subst 1100 1066 13 1095 1102
subst 1070 1071 1046 1098 1103
spec 566 13 573
subst 1045 1067 1046 1104 1105
subst 1045 1046 826 1065 1106
* 545 8
* 545 18
= 1109 546
+ 1 17
= 25 1111
spec 15 5 91
spec 1112 1 1113
refl 1108
law 1115
subst 1110 8 13 1114 1116
* 1 18
= 140 1118
refl 164
law 1120
subst 1119 78 545 593 1121
subst 1041 1108 1042 1117 1122
subst 1041 1042 826 1107 1123
refl 166
law 1125
subst 1040 164 826 1124 1126
subst 1007 1011 1008 1038 1127
subst 1007 1008 826 1010 1128
refl 167
law 1130
subst 1006 166 826 1129 1131
subst 1003 1004 826 1005 1132
refl 1000
law 1134
subst 1002 167 826 1133 1135
+ 1 198
= 199 1137
= 106 1
+ 1016 244
+ 96 268
+ 1141 1
= 1142 343
spec 390 244 391
spec 1143 244 1144
+ 1016 162
+ 1141 105
= 1147 1142
= 105 1
= 105 638
add0 17
law 1151
refl 162
law 1153
subst 1150 151 17 1152 1154
subst 1149 155 244 1027 1155
refl 1146
law 1157
subst 1148 162 244 1156 1158
+ 1 105
= 106 1160
= 104 1
* 17 650
* 96 778
= 1164 1
+ 611 244
+ 614 268
= 1167 969
refl 1166
law 1169
subst 1168 611 17 627 1170
spec 663 96 670
subst 1165 1166 1016 1171 1172
= 104 633
refl 161
law 1175
subst 1174 149 650 802 1176
subst 1162 1163 1016 1173 1177
refl 163
law 1179
subst 1161 161 1016 1178 1180
subst 1139 1146 1140 1159 1181
subst 1139 1140 260 1145 1182
refl 168
law 1184
subst 1138 163 260 1183 1185
subst 824 1000 827 1136 1186
subst 824 827 264 999 1187
refl 229
law 1189
subst 823 168 264 1188 1190
subst 258 438 267 821 1191
subst 258 267 255 437 1192
subst 257 229 255 1193 1190
+ 251 826
+ 268 315
+ 245 1196
+ 96 1197
+ 96 1198
+ 1199 830
= 1200 1
+ 5 250
+ 5 1202
+ 1 1203
+ 1 1204
+ 17 1205
+ 17 1198
+ 17 1207
+ 5 1208
+ 5 1209
+ 96 1210
= 1211 1
+ 17 1204
+ 1 1213
+ 96 1209
+ 5 1215
= 1216 8
= 1215 1
+ 17 1203
+ 1 1219
+ 96 1208
+ 5 1221
= 1222 8
= 1221 1
+ 17 1202
+ 5 1225
+ 96 1207
+ 17 1227
= 1228 25
spec 863 250 868
refl 1226
law 1231
subst 1229 1225 252 1230 1232
spec 863 1202 868
subst 1224 1226 253 1233 1234
refl 1220
law 1236
subst 1223 1219 253 1235 1237
spec 879 1203 880
subst 1218 1220 254 1238 1239
refl 1214
law 1241
subst 1217 1213 254 1240 1242
spec 879 1204 880
subst 1212 1214 255 1243 1244
+ 250 826
+ 17 1246
+ 1198 830
+ 96 1248
= 1249 309
= 1248 1
+ 5 249
+ 5 1252
+ 1 1253
+ 1 1254
+ 17 1255
+ 17 1197
+ 17 1257
+ 5 1258
+ 5 1259
+ 96 1260
= 1261 1
+ 17 1254
+ 1 1263
+ 96 1259
+ 5 1265
= 1266 8
= 1265 1
+ 17 1253
+ 1 1269
+ 96 1258
+ 5 1271
= 1272 8
= 1271 1
+ 17 1252
+ 5 1275
+ 96 1257
+ 17 1277
= 1278 25
spec 863 249 868
refl 1276
law 1281
subst 1279 1275 1202 1280 1282
spec 863 1252 868
subst 1274 1276 1203 1283 1284
refl 1270
law 1286
subst 1273 1269 1203 1285 1287
spec 879 1253 880
subst 1268 1270 1204 1288 1289
refl 1264
law 1291
subst 1267 1263 1204 1290 1292
spec 879 1254 880
subst 1262 1264 1205 1293 1294
+ 249 826
+ 17 1296
+ 1197 830
+ 96 1298
= 1299 309
= 1298 1
+ 5 248
+ 5 1302
+ 1 1303
+ 1 1304
+ 243 1305
+ 17 1196
+ 17 1307
+ 5 1308
+ 5 1309
+ 245 1310
= 1311 1
+ 243 1304
+ 1 1313
+ 245 1309
+ 5 1315
= 1316 8
= 1315 1
+ 243 1303
+ 1 1319
+ 245 1308
+ 5 1321
= 1322 8
= 1321 1
+ 243 1302
+ 5 1325
+ 245 1307
+ 17 1327
= 1328 25
+ 245 25
+ 17 325
= 1330 1331
+ 275 8
+ 5 490
= 1333 1334
all 1335
spec 34 243 91
spec 1336 5 1337
spec 1332 248 1338
refl 1326
law 1340
subst 1329 1325 1252 1339 1341
spec 1332 1302 1338
subst 1324 1326 1253 1342 1343
refl 1320
law 1345
subst 1323 1319 1253 1344 1346
+ 245 8
+ 5 325
= 1348 1349
spec 1336 1 1337
spec 1350 1303 1351
subst 1318 1320 1254 1347 1352
refl 1314
law 1354
subst 1317 1313 1254 1353 1355
spec 1350 1304 1351
subst 1312 1314 1255 1356 1357
+ 248 826
+ 243 1359
+ 1196 830
+ 245 1361
= 1362 325
= 1361 1
+ 5 247
+ 5 1365
+ 1 1366
+ 1 1367
+ 244 1368
+ 17 315
+ 17 1370
+ 5 1371
+ 5 1372
+ 268 1373
= 1374 1
+ 244 1367
+ 1 1376
+ 268 1372
+ 5 1378
= 1379 8
= 1378 1
+ 244 1366
+ 1 1382
+ 268 1371
+ 5 1384
= 1385 8
= 1384 1
+ 244 1365
+ 5 1388
+ 268 1370
+ 17 1390
= 1391 25
spec 924 247 925
refl 1389
law 1394
subst 1392 1388 1302 1393 1395
spec 924 1365 925
subst 1387 1389 1303 1396 1397
refl 1383
law 1399
subst 1386 1382 1303 1398 1400
spec 937 1366 938
subst 1381 1383 1304 1401 1402
refl 1377
law 1404
subst 1380 1376 1304 1403 1405
spec 937 1367 938
subst 1375 1377 1305 1406 1407
+ 247 826
+ 244 1409
+ 315 830
+ 268 1411
= 1412 327
= 1411 1
+ 5 246
+ 5 1415
+ 1 1416
+ 1 1417
+ 244 1418
+ 17 276
+ 17 1420
+ 5 1421
+ 5 1422
+ 268 1423
= 1424 1
+ 244 1417
+ 1 1426
+ 268 1422
+ 5 1428
= 1429 8
= 1428 1
+ 244 1416
+ 1 1432
+ 268 1421
+ 5 1434
= 1435 8
= 1434 1
+ 244 1415
+ 5 1438
+ 268 1420
+ 17 1440
= 1441 25
spec 924 246 925
refl 1439
law 1444
subst 1442 1438 1365 1443 1445
spec 924 1415 925
subst 1437 1439 1366 1446 1447
refl 1433
law 1449
subst 1436 1432 1366 1448 1450
spec 937 1416 938
subst 1431 1433 1367 1451 1452
refl 1427
law 1454
subst 1430 1426 1367 1453 1455
spec 937 1417 938
subst 1425 1427 1368 1456 1457
+ 246 826
+ 244 1459
+ 276 830
+ 268 1461
= 1462 327
= 1461 1
+ 5 245
+ 5 1465
+ 1 1466
+ 1 1467
+ 96 1468
+ 17 275
+ 17 1470
+ 5 1471
+ 5 1472
+ 93 1473
= 1474 1
+ 96 1467
+ 1 1476
+ 93 1472
+ 5 1478
= 1479 8
= 1478 1
+ 96 1466
+ 1 1482
+ 93 1471
+ 5 1484
= 1485 8
= 1484 1
+ 96 1465
+ 5 1488
+ 93 1470
+ 17 1490
= 1491 25
+ 93 25
+ 17 459
= 1493 1494
spec 466 5 467
spec 1495 245 1496
refl 1489
law 1498
subst 1492 1488 1415 1497 1499
spec 1495 1465 1496
subst 1487 1489 1416 1500 1501
refl 1483
law 1503
subst 1486 1482 1416 1502 1504
spec 466 1 467
spec 865 1466 1506
subst 1481 1483 1417 1505 1507
refl 1477
law 1509
subst 1480 1476 1417 1508 1510
spec 865 1467 1506
subst 1475 1477 1418 1511 1512
+ 245 826
+ 96 1514
+ 275 830
+ 93 1516
= 1517 459
= 1516 1
+ 245 825
+ 1 1520
+ 275 829
+ 5 1522
= 1523 8
= 1522 1
+ 245 703
+ 1 1526
+ 275 828
+ 5 1528
= 1529 8
= 1528 1
+ 245 5
+ 5 1532
+ 275 17
+ 17 1534
= 1535 25
spec 492 5 493
refl 1533
law 1538
subst 1536 1532 1465 1537 1539
+ 275 25
+ 17 490
= 1541 1542
spec 506 5 507
spec 1543 5 1544
subst 1531 1533 1466 1540 1545
refl 1527
law 1547
subst 1530 1526 1466 1546 1548
spec 506 1 507
spec 1335 703 1550
subst 1525 1527 1467 1549 1551
refl 1521
law 1553
subst 1524 1520 1467 1552 1554
spec 1335 825 1550
subst 1519 1521 1468 1555 1556
refl 1515
law 1558
subst 1518 1514 1468 1557 1559
spec 516 826 522
subst 1464 1515 1469 1560 1561
subst 1464 1469 1418 1513 1562
refl 1460
law 1564
subst 1463 1459 1418 1563 1565
+ 315 1
+ 268 514
= 1567 1568
spec 374 246 375
spec 1569 826 1570
subst 1414 1460 1419 1566 1571
subst 1414 1419 1368 1458 1572
refl 1410
law 1574
subst 1413 1409 1368 1573 1575
+ 1196 1
+ 268 1567
= 1577 1578
spec 374 247 375
spec 1579 826 1580
subst 1364 1410 1369 1576 1581
subst 1364 1369 1305 1408 1582
refl 1360
law 1584
subst 1363 1359 1305 1583 1585
+ 1197 1
+ 245 1577
= 1587 1588
+ 275 5
+ 1590 1
= 1591 1333
all 1592
spec 23 243 91
spec 1593 248 1594
spec 1589 826 1595
subst 1301 1360 1306 1586 1596
subst 1301 1306 1255 1358 1597
refl 1297
law 1599
subst 1300 1296 1255 1598 1600
+ 1198 1
+ 96 1587
= 1602 1603
spec 390 249 391
spec 1604 826 1605
subst 1251 1297 1256 1601 1606
subst 1251 1256 1205 1295 1607
refl 1247
law 1609
subst 1250 1246 1205 1608 1610
+ 1199 1
+ 96 1602
= 1612 1613
spec 390 250 391
spec 1614 826 1615
subst 1201 1247 1206 1611 1616
subst 1201 1206 255 1245 1617
+ 251 184
+ 1199 226
= 1620 1612
= 226 1
+ 703 538
+ 828 703
= 1624 1
+ 1 13
+ 5 1626
+ 5 1043
+ 17 1628
= 1629 1
spec 32 13 1056
subst 1630 1050 826 1060 1631
+ 5 538
+ 5 1633
+ 17 703
+ 17 1635
= 1636 25
= 1635 1
+ 1 8
+ 5 18
= 1640 8
refl 1639
law 1642
subst 1641 8 13 1114 1643
spec 32 1 1056
subst 1638 1639 1626 1644 1645
refl 1634
law 1647
subst 1637 1633 1626 1646 1648
+ 828 1
+ 17 25
= 1650 1651
spec 405 5 406
spec 1652 538 1653
subst 1625 1634 1627 1649 1654
subst 1625 1627 826 1632 1655
+ 703 183
+ 828 180
= 1658 1650
= 180 1
+ 538 0
add0 538
law 1662
+ 538 182
+ 703 179
+ 703 1
= 1665 1666
= 179 1
* 442 0
mul0 442
law 1670
= 179 542
refl 182
law 1673
subst 1672 87 442 681 1674
subst 1668 1669 0 1671 1675
refl 1664
law 1677
subst 1667 182 0 1676 1678
+ 1 179
= 180 1680
= 178 1
* 538 45
* 703 45
= 1684 1
+ 46 46
* 5 45
+ 1687 1687
= 1688 1
+ 1 46
+ 5 1687
= 1691 8
spec 47 1 91
refl 1690
law 1694
subst 1692 46 1 1693 1695
+ 1 1687
= 1688 1697
refl 1686
law 1699
subst 1698 46 1 1693 1700
subst 1689 1690 538 1696 1701
* 703 1
+ 53 53
= 1703 1704
spec 74 1 91
spec 73 1 1706
spec 1705 45 1707
subst 1685 1686 538 1702 1708
= 178 46
refl 181
law 1711
subst 1710 79 538 597 1712
subst 1682 1683 538 1709 1713
refl 183
law 1715
subst 1681 181 538 1714 1716
subst 1660 1664 1661 1679 1717
subst 1660 1661 538 1663 1718
refl 1657
law 1720
subst 1659 183 538 1719 1721
+ 1 180
= 226 1723
= 225 1
+ 703 0
add0 703
law 1727
+ 828 224
= 1729 1650
= 224 1
* 246 0
mul0 246
law 1733
= 224 542
refl 179
law 1736
subst 1735 150 246 806 1737
subst 1731 1732 0 1734 1738
refl 1665
law 1740
subst 1730 179 0 1739 1741
+ 1 224
= 225 1743
= 223 1
* 828 45
= 1746 1
+ 611 611
= 1748 1
+ 17 611
= 1750 25
spec 47 5 91
refl 1691
law 1753
subst 1751 1687 5 1752 1754
+ 1 611
= 1748 1756
refl 1688
law 1758
subst 1757 1687 5 1752 1759
subst 1749 1691 703 1755 1760
* 828 1
+ 64 64
= 1762 1763
* 401 1
+ 633 53
= 1765 1766
all 1767
spec 74 5 91
spec 1768 5 1769
spec 1764 45 1770
subst 1747 1688 703 1761 1771
= 223 46
refl 178
law 1774
subst 1773 107 703 733 1775
subst 1745 1684 703 1772 1776
refl 180
law 1778
subst 1744 178 703 1777 1779
subst 1725 1665 1726 1742 1780
subst 1725 1726 703 1728 1781
refl 184
law 1783
subst 1724 180 703 1782 1784
subst 1622 1657 1623 1722 1785
subst 1622 1623 826 1656 1786
refl 1619
law 1788
subst 1621 184 826 1787 1789
+ 1 226
= 227 1791
= 194 1
+ 17 260
+ 265 1794
+ 96 270
+ 277 1796
= 1797 1
+ 17 248
+ 17 1799
+ 243 1800
+ 96 1196
+ 96 1802
+ 245 1803
= 1804 1
+ 243 1799
+ 17 1806
+ 245 1802
+ 96 1808
= 1809 309
+ 245 309
+ 96 325
= 1811 1812
spec 1336 17 1337
spec 1813 248 1814
refl 1807
law 1816
subst 1810 1806 250 1815 1817
spec 1813 1799 1814
subst 1805 1807 251 1818 1819
+ 246 1794
+ 243 1821
+ 276 1796
+ 245 1823
= 1824 325
= 1823 1
+ 244 245
+ 244 1827
+ 17 1828
+ 17 1829
+ 96 1830
+ 268 275
+ 268 1832
+ 96 1833
+ 96 1834
+ 93 1835
= 1836 1
+ 96 1829
+ 17 1838
+ 93 1834
+ 96 1840
= 1841 309
= 1840 1
+ 96 1828
+ 17 1844
+ 93 1833
+ 96 1846
= 1847 309
= 1846 1
+ 96 1827
+ 244 1850
+ 93 1832
+ 268 1852
= 1853 327
+ 93 327
+ 268 459
= 1855 1856
spec 466 244 467
spec 1857 245 1858
refl 1851
law 1860
subst 1854 1850 247 1859 1861
spec 1857 1827 1858
subst 1849 1851 248 1862 1863
refl 1845
law 1865
subst 1848 1844 248 1864 1866
spec 475 1828 476
subst 1843 1845 1799 1867 1868
refl 1839
law 1870
subst 1842 1838 1799 1869 1871
spec 475 1829 476
subst 1837 1839 1800 1872 1873
+ 245 1794
+ 96 1875
+ 275 1796
+ 93 1877
= 1878 459
= 1877 1
+ 245 260
+ 17 1881
+ 275 270
+ 96 1883
= 1884 309
= 1883 1
+ 245 259
+ 17 1887
+ 275 269
+ 96 1889
= 1890 309
= 1889 1
+ 245 244
+ 244 1893
+ 275 268
+ 268 1895
= 1896 327
spec 492 244 493
refl 1894
law 1899
subst 1897 1893 1827 1898 1900
+ 275 327
+ 268 490
= 1902 1903
spec 506 244 507
spec 1904 244 1905
subst 1892 1894 1828 1901 1906
refl 1888
law 1908
subst 1891 1887 1828 1907 1909
spec 500 259 508
subst 1886 1888 1829 1910 1911
refl 1882
law 1913
subst 1885 1881 1829 1912 1914
spec 500 260 508
subst 1880 1882 1830 1915 1916
refl 1876
law 1918
subst 1879 1875 1830 1917 1919
spec 516 1794 522
subst 1826 1876 1831 1920 1921
subst 1826 1831 1800 1874 1922
refl 1822
law 1924
subst 1825 1821 1800 1923 1925
+ 277 1
+ 245 514
= 1927 1928
spec 1593 246 1594
spec 1929 1794 1930
subst 1798 1822 1801 1926 1931
subst 1798 1801 251 1820 1932
+ 265 159
+ 277 193
= 1935 1927
= 193 1
+ 0 1794
spec 3 1794 91
= 193 2
= 192 1
+ 0 157
+ 0 191
= 1943 2
= 191 1
* 545 1016
* 545 1141
= 1947 1
+ 1016 1016
+ 1141 1141
= 1950 1
+ 244 1016
+ 17 1952
+ 268 1141
+ 96 1954
= 1955 309
spec 344 244 345
refl 1953
law 1958
subst 1956 1952 260 1957 1959
spec 1143 1016 1144
subst 1951 1953 1794 1960 1961
* 45 1016
+ 1963 1963
* 45 1141
+ 1965 1965
= 1966 1
+ 1016 1963
+ 1141 1965
= 1969 1142
= 1965 1
* 45 244
+ 711 1972
* 45 96
* 45 268
+ 1974 1975
= 1976 1
+ 17 1972
+ 96 1975
= 1979 309
spec 50 244 91
refl 1978
law 1982
subst 1980 1972 244 1981 1983
+ 1 1975
= 1976 1985
spec 50 17 91
refl 1973
law 1988
subst 1986 711 17 1987 1989
subst 1977 1978 1016 1984 1990
* 45 309
+ 1974 49
= 1992 1993
spec 1091 17 1092
spec 1994 244 1995
subst 1971 1973 1016 1991 1996
refl 1968
law 1998
subst 1970 1963 1016 1997 1999
+ 1 1965
= 1966 2001
refl 1964
law 2003
subst 2002 1963 1016 1997 2004
subst 1967 1968 1949 2000 2005
spec 566 1016 573
subst 1948 1964 1949 2006 2007
subst 1948 1949 1794 1962 2008
* 545 156
* 545 190
= 2011 546
refl 2010
law 2013
subst 2012 156 1016 1031 2014
* 1 190
= 191 2016
refl 157
law 2018
subst 2017 78 545 593 2019
subst 1945 2010 1946 2015 2020
subst 1945 1946 1794 2009 2021
refl 1942
law 2023
subst 1944 157 1794 2022 2024
+ 1 191
= 192 2026
= 136 1
* 0 13
spec 43 13 91
= 136 42
refl 154
law 2032
subst 2031 8 13 1114 2033
subst 2028 2029 0 2030 2034
refl 158
law 2036
subst 2027 154 0 2035 2037
subst 1941 1942 1938 2025 2038
subst 1941 1938 1794 1939 2039
refl 159
law 2041
subst 1940 158 1794 2040 2042
subst 1937 1938 1794 1939 2043
refl 1934
law 2045
subst 1936 159 1794 2044 2046
+ 1 193
= 194 2048
= 99 1
+ 246 243
+ 276 245
= 2052 1
+ 96 485
+ 93 487
= 2055 459
refl 2054
law 2057
subst 2056 485 446 494 2058
spec 516 243 522
subst 2053 2054 453 2059 2060
subst 2053 453 265 469 2061
+ 246 152
+ 276 98
= 2064 514
= 98 633
refl 152
law 2067
subst 2066 151 17 1152 2068
refl 2063
law 2070
subst 2065 152 243 2069 2071
+ 1 98
= 99 2073
refl 153
law 2075
subst 2074 150 246 806 2076
subst 2050 2063 2051 2072 2077
subst 2050 2051 265 2062 2078
refl 160
law 2080
subst 2049 153 265 2079 2081
subst 1793 1934 1795 2047 2082
subst 1793 1795 251 1933 2083
refl 186
law 2085
subst 1792 160 251 2084 2086
subst 228 1619 1195 1790 2087
subst 228 1195 255 1618 2088
subst 228 255 229 1194 2089
subst 228 229 187 242 2090
mp 188 221 2091
intro 2092
+ 46 172
+ 234 2094
+ 178 542
+ 225 2096
= 2095 2097
= 1 150
subst 2099 87 79 91 679
+ 46 233
+ 178 172
+ 2101 2102
+ 223 542
+ 2104 2102
= 2103 2105
= 1 95
subst 2107 150 107 91 804
+ 181 175
+ 2102 2109
refl 2110
law 2111
subst 2106 107 150 2108 2112
subst 2098 79 87 2100 2113
mp 185 2093 2114
mp 169 170 2115
intro 2116
mp 147 148 2117
intro 2118
mp 135 91 2119
intro 2120
gen 2121
mp 90 92 2122
intro 2123
dne 2124
mp 117 91 2125
intro 2126
gen 2127
mp 90 92 2128
intro 2129
dne 2130
gen 2131
gen 2132
intro 2133
+ 6 45
* 6 2135
= 2136 79
imp 2137 81
all 2138
imp 2139 81
imp 84 2140
all 2141
+ 0 45
* 0 2143
= 2144 79
imp 2145 81
all 2146
imp 2147 81
ind 84
* 78 0
= 2144 2150
spec 2146 0 91
= 2144 1
= 1 2150
= 2150 1
* 545 0
mul0 545
law 2157
= 2150 542
refl 2150
law 2160
subst 2159 78 545 593 2161
subst 2155 2156 0 2158 2162
subst 2154 2150 0 2163 2161
* 0 45
spec 43 45 91
= 2144 42
spec 3 45 91
refl 2144
law 2169
subst 2167 2143 45 2168 2170
subst 2153 2165 0 2166 2171
subst 2153 0 2150 2164 2172
mp 2151 2152 2173
intro 2174
mp 2148 2149 2175
s 17
+ 2177 45
* 2177 2178
= 2179 79
imp 2180 81
all 2181
imp 2182 81
+ 1 76
* 78 2184
= 2136 2185
spec 2181 2184 91
= 2179 1
* 78 76
+ 77 2189
* 78 86
+ 1 2191
+ 5 86
* 78 2193
= 2192 2194
= 1 87
refl 77
law 2197
subst 2196 77 79 91 2198
+ 107 2191
= 2200 1
+ 45 826
+ 45 2202
= 1 2194
= 2194 1
+ 45 13
* 545 2206
+ 45 1043
* 545 2208
= 2209 1
+ 2206 2206
+ 2208 2208
= 2212 1
+ 13 2206
+ 45 2214
+ 1043 2208
+ 45 2216
= 2217 660
= 2216 1
+ 45 825
+ 1 2220
+ 5 660
+ 45 8
= 2222 2223
spec 34 1 91
spec 33 45 2225
spec 2224 825 2226
+ 5 2206
+ 1 2228
+ 17 2208
+ 5 2230
= 2231 8
= 2230 1
+ 45 1049
+ 45 1051
= 2235 660
refl 2234
law 2237
subst 2236 1049 825 1057 2238
+ 17 660
+ 45 25
= 2240 2241
spec 1054 45 1055
spec 2242 13 2243
subst 2233 2234 2220 2239 2244
refl 2229
law 2246
subst 2232 2228 2220 2245 2247
spec 1062 2206 1063
subst 2219 2229 2221 2248 2249
subst 2219 2221 2202 2227 2250
refl 2215
law 2252
subst 2218 2214 2202 2251 2253
+ 2208 1
+ 45 1061
= 2255 2256
+ 567 1
= 2258 2223
all 2259
spec 23 45 91
spec 2260 13 2261
spec 2257 2206 2262
subst 2213 2215 2203 2254 2263
* 45 2206
+ 2265 2265
* 45 2208
+ 2267 2267
= 2268 1
+ 2206 2265
+ 2208 2267
= 2271 2255
= 2267 1
* 45 45
+ 2274 1066
+ 2274 1068
= 2276 1
+ 45 1066
+ 45 1068
= 2279 660
refl 2278
law 2281
subst 2280 1066 13 1095 2282
= 2276 1099
spec 50 45 91
refl 2275
law 2286
subst 2284 2274 45 2285 2287
subst 2277 2278 2206 2283 2288
* 45 660
+ 2274 49
= 2290 2291
spec 1091 45 1092
spec 2292 13 2293
subst 2273 2275 2206 2289 2294
refl 2270
law 2296
subst 2272 2265 2206 2295 2297
+ 1 2267
= 2268 2299
refl 2266
law 2301
subst 2300 2265 2206 2295 2302
subst 2269 2270 2211 2298 2303
spec 566 2206 573
subst 2210 2266 2211 2304 2305
subst 2210 2211 2203 2264 2306
* 545 2184
* 545 2193
= 2309 546
= 2193 1
+ 1 567
spec 2224 5 2226
= 2193 8
spec 1112 45 1113
refl 2184
law 2316
subst 2314 76 567 2315 2317
subst 2311 2312 2206 2313 2318
refl 2308
law 2320
subst 2310 2184 2206 2319 2321
* 1 2193
= 2194 2323
refl 2185
law 2325
subst 2324 78 545 593 2326
subst 2205 2308 2207 2322 2327
subst 2205 2207 2203 2307 2328
subst 2204 2185 2203 2329 2326
+ 45 703
+ 45 2331
+ 538 2332
+ 45 828
+ 45 2334
+ 703 2335
= 2336 1
+ 45 2220
+ 1 2338
+ 45 829
+ 45 2340
+ 5 2341
= 2342 1
+ 45 2221
+ 5 2340
+ 45 2345
= 2346 660
refl 2344
law 2348
subst 2347 2221 2202 2227 2349
spec 2224 2220 2226
subst 2343 2344 2203 2350 2351
+ 1 2332
+ 1 2353
+ 5 2335
+ 5 2355
= 2356 8
= 2355 1
+ 1 2331
+ 45 2359
+ 5 2334
+ 45 2361
= 2362 660
spec 2224 703 2226
refl 2360
law 2365
subst 2363 2359 2220 2364 2366
spec 2224 2331 2226
subst 2358 2360 2338 2367 2368
refl 2354
law 2370
subst 2357 2353 2338 2369 2371
+ 5 8
= 1666 2373
spec 22 1 425
spec 2374 2332 2375
subst 2337 2354 2339 2372 2376
subst 2337 2339 2203 2352 2377
+ 538 2189
+ 703 2191
= 2380 1666
= 2191 1
* 545 567
* 545 648
= 2384 1
+ 567 567
+ 648 648
= 2387 1
+ 5 567
+ 45 2389
+ 17 648
+ 45 2391
= 2392 660
spec 2242 5 2243
refl 2390
law 2395
subst 2393 2389 2331 2394 2396
+ 648 1
= 2398 2241
spec 2260 5 2261
spec 2399 567 2400
subst 2388 2390 2332 2397 2401
* 45 567
+ 2403 2403
* 45 648
+ 2405 2405
= 2406 1
+ 567 2403
+ 648 2405
= 2409 2398
= 2405 1
+ 2274 550
+ 2274 711
= 2413 1
+ 45 550
+ 45 711
= 2416 660
refl 2415
law 2418
subst 2417 550 5 716 2419
= 2413 720
refl 2412
law 2422
subst 2421 2274 45 2285 2423
subst 2414 2415 567 2420 2424
spec 2292 5 2293
subst 2411 2412 567 2425 2426
refl 2408
law 2428
subst 2410 2403 567 2427 2429
+ 1 2405
= 2406 2431
refl 2404
law 2433
subst 2432 2403 567 2427 2434
subst 2407 2408 2386 2430 2435
spec 566 567 573
subst 2385 2404 2386 2436 2437
subst 2385 2386 2332 2402 2438
* 545 76
* 545 86
= 2441 546
refl 2440
law 2443
subst 2442 76 567 2315 2444
* 1 86
= 2191 2446
refl 2189
law 2448
subst 2447 78 545 593 2449
subst 2382 2440 2383 2445 2450
subst 2382 2383 2332 2439 2451
refl 2379
law 2453
subst 2381 2189 2332 2452 2454
= 2200 2192
+ 79 2189
refl 2457
law 2458
subst 2456 79 538 597 2459
subst 2201 2379 2333 2455 2460
subst 2201 2333 2203 2378 2461
subst 2201 2203 2185 2330 2462
subst 2195 79 77 2199 2463
* 5 5
+ 5 2465
+ 5 2466
+ 5 2467
+ 45 2468
+ 45 2469
+ 87 2191
= 1 2471
= 2471 1
+ 2466 2332
+ 442 2335
= 2475 1
+ 45 2467
+ 45 2477
+ 5 2478
+ 17 442
+ 45 2480
+ 45 2481
+ 17 2482
= 2483 1
+ 5 2477
+ 45 2485
+ 17 2481
+ 45 2487
= 2488 660
spec 2242 2467 2243
refl 2486
law 2491
subst 2489 2485 2469 2490 2492
spec 2242 2477 2243
subst 2484 2486 2470 2493 2494
+ 2465 2332
+ 5 2496
+ 243 2335
+ 17 2498
= 2499 25
= 2498 1
+ 2465 2331
+ 45 2502
+ 243 2334
+ 45 2504
= 2505 660
= 2504 1
+ 2465 703
+ 45 2508
+ 243 828
+ 45 2510
= 2511 660
= 2510 1
+ 2465 5
+ 5 2514
+ 243 17
+ 17 2516
= 2517 25
+ 243 1
+ 1 243
= 2519 2520
spec 15 2465 91
spec 2521 5 2522
refl 2515
law 2524
subst 2518 2514 2466 2523 2525
+ 243 25
+ 17 2519
= 2527 2528
all 1350
spec 34 2465 91
spec 2530 5 2531
spec 2529 5 2532
subst 2513 2515 2467 2526 2533
refl 2509
law 2535
subst 2512 2508 2467 2534 2536
+ 243 660
+ 45 2519
= 2538 2539
spec 2530 45 2531
spec 2540 703 2541
subst 2507 2509 2477 2537 2542
refl 2503
law 2544
subst 2506 2502 2477 2543 2545
spec 2540 2331 2541
subst 2501 2503 2478 2546 2547
refl 2497
law 2549
subst 2500 2496 2478 2548 2550
+ 442 1
= 2552 2528
spec 405 2465 406
spec 2553 2332 2554
subst 2476 2497 2479 2551 2555
subst 2476 2479 2470 2495 2556
+ 2466 2189
+ 442 2191
= 2559 2552
refl 2558
law 2561
subst 2560 2189 2332 2452 2562
= 2471 2192
= 87 1
* 5 567
= 649 1
+ 1687 2465
= 653 2520
refl 2568
law 2570
subst 2569 1687 5 1752 2571
* 17 660
+ 611 64
= 2573 2574
* 96 8
* 96 5
+ 2577 633
= 2576 2578
all 2579
spec 68 5 91
spec 2580 45 2581
spec 2575 5 2582
subst 2567 2568 2466 2572 2583
= 87 64
subst 2585 76 567 2315 2198
subst 2565 2566 2466 2584 2586
refl 2190
law 2588
subst 2564 77 2466 2587 2589
subst 2473 2558 2474 2563 2590
subst 2473 2474 2470 2557 2591
subst 2472 2190 2470 2592 2589
+ 45 567
* 567 2594
+ 45 648
* 648 2596
= 2597 1
+ 2594 2467
+ 2596 2480
= 2600 1
+ 567 2467
+ 45 2602
+ 648 2480
+ 45 2604
= 2605 660
spec 2399 2467 2400
refl 2603
law 2608
subst 2606 2602 2469 2607 2609
+ 2596 1
+ 45 2398
= 2611 2612
spec 2260 567 2261
spec 2613 2467 2614
subst 2601 2603 2470 2610 2615
* 45 2594
* 5 2594
+ 2617 2618
* 45 2596
* 17 2596
+ 2620 2621
= 2622 1
+ 2594 2618
+ 2596 2621
= 2625 2611
= 2621 1
+ 1687 2566
+ 611 649
= 2629 1
+ 5 2566
+ 17 649
= 2632 25
refl 2631
law 2634
subst 2633 2566 2466 2584 2635
+ 1 649
= 2629 2637
refl 2628
law 2639
subst 2638 1687 5 1752 2640
subst 2630 2631 2467 2636 2641
spec 2575 567 2582
subst 2627 2628 2467 2642 2643
refl 2624
law 2645
subst 2626 2618 2467 2644 2646
+ 1 2621
= 2622 2648
= 2620 1
+ 2274 2403
+ 2274 2405
= 2652 1
+ 45 2403
+ 45 2405
= 2655 660
refl 2654
law 2657
subst 2656 2403 567 2427 2658
= 2652 2431
refl 2651
law 2661
subst 2660 2274 45 2285 2662
subst 2653 2654 2594 2659 2663
spec 2292 567 2293
subst 2650 2651 2594 2664 2665
refl 2619
law 2667
subst 2649 2617 2594 2666 2668
subst 2623 2624 2599 2647 2669
* 648 1
+ 49 64
= 2671 2672
spec 571 5 572
spec 2673 2594 2674
subst 2598 2619 2599 2670 2675
subst 2598 2599 2470 2616 2676
* 567 2135
* 648 2178
= 2679 2671
= 2178 1
+ 567 45
+ 648 45
= 2683 1
+ 45 76
+ 45 86
= 2686 660
refl 2685
law 2688
subst 2687 76 567 2315 2689
spec 2399 45 2400
subst 2684 2685 2594 2690 2691
+ 1 45
= 2178 2693
= 2177 1
= 1 86
= 86 1
+ 5 0
s 2698
s 151
= 2700 581
add0 5
law 2702
refl 2699
law 2704
subst 2701 2698 5 2703 2705
addS 5 0
law 2707
subst 2697 2699 6 2706 2708
refl 76
law 2710
subst 2696 76 6 2709 2711
subst 2695 76 567 2315 2712
refl 2135
law 2714
subst 2694 6 567 2713 2715
subst 2681 2682 2594 2692 2716
refl 2678
law 2718
subst 2680 2135 2594 2717 2719
* 1 2178
= 2179 2721
refl 2136
law 2723
subst 2722 6 567 2713 2724
subst 2188 2678 2595 2720 2725
subst 2188 2595 2470 2677 2726
subst 2188 2470 2190 2593 2727
subst 2188 2190 2185 2464 2728
mp 2186 2187 2729
intro 2730
mp 2183 91 2731
intro 2732
gen 2733
mp 83 91 2734
intro 2735
dne 2736
intro 2737
gen 2738
mp 2142 2176 2739
mp 85 2134 2740
intro 2741
* 204 5
= 2743 1
* 5 204
= 2745 1
+ 728 58
* 5 96
* 5 17
+ 2748 2749
= 2750 1
+ 64 58
+ 2577 2749
+ 2577 1
= 2753 2754
spec 60 1 91
spec 59 5 2756
refl 2752
law 2758
subst 2755 58 53 2757 2759
+ 1 2749
= 2750 2761
spec 59 17 2756
refl 2747
law 2764
subst 2762 728 64 2763 2765
subst 2751 2752 71 2760 2766
* 5 309
+ 2748 53
= 2768 2769
spec 68 1 91
spec 67 17 2771
spec 2770 5 2772
subst 2746 2747 71 2767 2773
* 204 1
* 1 204
= 2775 2776
spec 60 18 91
spec 2777 1 2778
subst 2744 1118 71 2774 2779
gen 2780
gen 2781
gen 2782
mp 75 2742 2783
intro 2784
+ 5 581
* 17 2786
* 17 581
+ 63 2788
= 2787 2789
imp 66 2790
all 2791
+ 1 0
* 5 2793
* 5 0
+ 53 2795
= 2794 2796
ind 66
* 17 2698
= 2799 1
= 63 1
+ 53 0
+ 63 0
+ 63 1
= 2803 2804
* 17 0
= 1 2806
mul0 5
law 2808
refl 2795
law 2810
subst 2807 2795 0 2809 2811
refl 2802
law 2813
subst 2805 0 2795 2812 2814
= 1 2803
add0 53
law 2817
subst 2816 2802 53 2818 2814
subst 2801 2802 2796 2815 2819
= 2799 64
add0 1
law 2822
refl 2794
law 2824
subst 2821 2793 1 2823 2825
subst 2800 53 2796 2820 2826
mp 2797 2798 2827
+ 17 6
* 96 2829
= 2830 1
* 17 9
s 18
* 96 2833
= 2834 1
+ 62 17
* 96 18
+ 2837 96
= 2838 1
+ 65 17
+ 155 2577
+ 2841 96
= 2842 1
+ 64 17
+ 63 2844
+ 2577 96
+ 155 2846
+ 155 1
= 2847 2848
* 96 6
= 1 2850
mulS 17 1
law 2852
refl 2788
law 2854
subst 2851 2788 2844 2853 2855
refl 2845
law 2857
subst 2849 2844 2788 2856 2858
+ 2841 1
+ 155 2754
= 2860 2861
+ 189 5
+ 2863 1
+ 189 8
= 2864 2865
all 2866
spec 23 63 91
spec 2867 64 2868
spec 2862 17 2869
subst 2843 2845 2789 2859 2870
= 2838 674
refl 2836
law 2873
subst 2872 62 65 91 2874
subst 2839 2840 2789 2871 2875
mulS 17 8
law 2877
subst 2835 2836 2789 2876 2878
= 2830 633
addS 5 1
law 2881
refl 2787
law 2883
subst 2880 2786 9 2882 2884
subst 2831 2832 2789 2879 2885
intro 2886
gen 2887
mp 2792 2828 2888
gen 2889
gen 2890
mp 69 2785 2891
intro 2892
* 5 581
* 581 5
= 2894 2895
imp 59 2896
all 2897
= 542 42
ind 59
= 2795 1
= 1 100
spec 43 1 91
refl 42
law 2904
subst 2902 42 0 2903 2905
mul0 1
law 2907
subst 2901 0 42 2906 2908
mp 2899 2900 2909
* 17 6
= 2911 1
+ 53 5
+ 63 17
= 2914 1
+ 58 5
* 6 17
= 1 2917
spec 56 1 91
spec 55 5 2919
refl 2895
law 2921
subst 2918 2895 2916 2920 2922
= 2914 1111
refl 2913
law 2925
subst 2924 53 58 91 2926
subst 2915 2916 2895 2923 2927
mulS 5 1
law 2929
subst 2912 2913 2895 2928 2930
intro 2931
gen 2932
mp 2898 2910 2933
gen 2934
mp 61 2893 2935
intro 2936
* 6 581
+ 2894 581
= 2938 2939
imp 55 2940
all 2941
* 581 0
+ 542 0
= 2943 2944
ind 55
* 6 0
= 2947 1
= 0 1
+ 2795 0
= 1 2950
add0 542
law 2952
refl 2944
law 2954
subst 2951 2944 542 2953 2955
= 1 2795
refl 542
law 2958
subst 2957 542 0 2908 2959
subst 2949 542 2944 2956 2960
mul0 581
law 2962
subst 2948 0 2944 2961 2963
mp 2945 2946 2964
* 2177 6
= 2966 1
+ 52 6
* 2177 5
+ 2969 2177
= 2970 1
+ 54 6
+ 63 5
+ 2973 2177
= 2974 1
+ 54 5
s 2976
+ 2973 17
s 2978
= 2979 1
+ 2913 1
s 2981
+ 2914 5
s 2983
= 2984 1
+ 2913 581
+ 2914 6
+ 1 6
= 2987 2988
= 1 2911
refl 2894
law 2991
subst 2990 2894 2913 2930 2992
refl 2986
law 2994
subst 2989 2913 2894 2993 2995
= 1 2987
addS 2913 1
law 2998
subst 2997 2986 2982 2999 2995
subst 2985 2986 2939 2996 3000
= 2979 581
+ 2973 1
+ 2804 5
= 3003 3004
+ 155 5
+ 3006 1
+ 2848 5
= 3007 3008
all 3009
spec 29 53 91
spec 3010 1 3011
spec 3005 5 3012
refl 2977
law 3014
subst 3002 2976 2981 3013 3015
subst 2980 2982 2939 3001 3016
addS 54 5
law 3018
subst 2975 2977 2939 3017 3019
+ 1 2177
= 2970 3021
refl 2968
law 3023
subst 3022 52 54 91 3024
subst 2971 2972 2939 3020 3025
mulS 6 1
law 3027
subst 2967 2968 2939 3026 3028
intro 3029
gen 3030
mp 2942 2965 3031
gen 3032
mp 57 2937 3033
intro 3034
* 45 581
= 3036 581
imp 50 3037
all 3038
* 45 0
= 3040 0
ind 50
mul0 45
law 3043
mp 3041 3042 3044
* 45 6
= 3046 1
+ 49 45
+ 550 45
= 3049 1
+ 49 0
s 3051
+ 550 0
s 3053
= 3054 1
s 49
s 550
= 3057 581
refl 3056
law 3059
subst 3058 49 1 91 3060
= 3054 581
add0 49
law 3063
refl 3052
law 3065
subst 3062 3051 49 3064 3066
subst 3055 3056 581 3061 3067
addS 49 0
law 3069
subst 3050 3052 581 3068 3070
mulS 45 1
law 3072
subst 3047 3048 581 3071 3073
intro 3074
gen 3075
mp 3039 3045 3076
mp 51 3035 3077
intro 3078
= 1687 1
+ 542 1
+ 2795 5
= 3082 1
spec 3 1 91
= 3082 13
refl 3081
law 3086
subst 3085 542 0 2908 3087
subst 3083 2 1 3084 3088
mulS 1 0
law 3090
subst 3080 3081 1 3089 3091
gen 3092
mp 48 3079 3093
intro 3094
* 0 581
= 3096 0
imp 43 3097
all 3098
* 0 0
= 3100 0
ind 43
mul0 0
law 3103
mp 3101 3102 3104
* 0 6
= 3106 1
+ 42 0
+ 100 0
= 3109 1
add0 42
law 3111
subst 3110 42 0 91 3112
mulS 0 1
law 3114
subst 3107 3108 0 3113 3115
intro 3116
gen 3117
mp 3099 3105 3118
mp 44 3095 3119
intro 3120
+ 17 581
= 3122 2786
imp 3123 37
imp 38 3124
all 3125
= 2698 2793
= 5 1
imp 3127 3128
ind 38
= 17 1
= 151 1
subst 3132 2793 1 2823 91
= 1 151
refl 2698
law 3135
subst 3134 2698 5 2703 3136
subst 3131 2698 1 3133 3137
intro 3138
mp 3129 3130 3139
s 25
= 3141 9
inj 25 8
law 3143
s 401
= 3145 1
+ 96 6
= 3147 1
subst 3148 2786 9 2882 91
= 1 3147
addS 17 1
law 3151
refl 3122
law 3153
subst 3150 3122 3141 3152 3154
subst 3146 3122 9 3149 3155
mp 3142 3144 3156
mp 36 91 3157
intro 3158
intro 3159
gen 3160
mp 3126 3140 3161
gen 3162
gen 3163
mp 41 3121 3164
intro 3165
+ 96 18
= 3167 1
+ 204 5
= 3169 1
+ 17 96
+ 3171 1
= 3172 862
spec 405 17 406
spec 3173 1 3174
= 3169 13
spec 675 5 676
refl 19
law 3178
subst 3176 18 1043 3177 3179
subst 3170 1061 31 3175 3180
= 1 3169
+ 204 1
= 3183 861
spec 390 5 391
spec 3184 1 3185
subst 3182 19 20 3186 3179
subst 3168 19 31 3181 3187
gen 3188
gen 3189
gen 3190
mp 35 3166 3191
intro 3192
+ 17 13
+ 401 17
= 1 3195
spec 390 1 391
spec 404 5 3197
refl 26
law 3199
subst 3196 26 3194 3198 3200
= 3167 309
refl 20
law 3203
subst 3202 8 13 1114 3204
subst 3168 3194 26 3201 3205
subst 3170 20 26 3206 3186
gen 3207
gen 3208
gen 3209
mp 30 3193 3210
intro 3211
+ 18 581
+ 17 2786
= 3213 3214
imp 21 3215
all 3216
+ 8 0
+ 5 2793
= 3218 3219
ind 21
+ 18 0
= 3222 1
= 18 25
= 1 2698
refl 2793
law 3226
subst 3225 2793 1 2823 3227
refl 8
law 3229
subst 3224 1 2793 3228 3230
add0 8
law 3232
subst 3223 8 3219 3231 3233
mp 3220 3221 3234
+ 204 6
= 3236 1
s 19
s 3169
= 3239 1
s 20
s 3167
= 3242 1
+ 17 9
+ 96 2833
= 3245 309
= 1 2829
refl 2786
law 3248
subst 3247 2786 9 2882 3249
refl 3244
law 3251
subst 3246 9 2786 3250 3252
= 1 3245
addS 17 8
law 3255
subst 3254 3244 3241 3256 3252
subst 3243 3244 3214 3253 3257
= 3239 581
refl 3238
law 3260
subst 3259 19 20 91 3261
subst 3240 3241 3214 3258 3262
addS 18 1
law 3264
subst 3237 3238 3214 3263 3265
intro 3266
gen 3267
mp 3217 3235 3268
gen 3269
gen 3270
mp 24 3212 3271
intro 3272
+ 581 5
= 2786 3274
imp 14 3275
all 3276
= 2793 2
ind 14
= 2698 1
+ 0 5
= 1 3281
refl 2
law 3283
subst 3282 2 1 3084 3284
subst 3280 1 2 3285 2823
mp 3278 3279 3286
= 2829 1
= 2833 1
s 13
+ 6 17
= 1 3291
spec 11 1 91
spec 10 5 3293
refl 3274
law 3295
subst 3292 3274 3290 3294 3296
= 2833 581
refl 9
law 3299
subst 3298 8 13 91 3300
subst 3289 3290 3274 3297 3301
subst 3288 9 3274 3302 2882
intro 3303
gen 3304
mp 3277 3287 3305
gen 3306
mp 16 3273 3307
intro 3308
+ 6 581
s 2786
= 3310 3311
imp 10 3312
all 3313
+ 581 0
s 2793
= 3315 3316
ind 10
+ 6 0
= 3319 1
= 6 581
refl 581
law 3322
subst 3321 1 2793 3228 3323
add0 581
law 3325
subst 3320 581 3316 3324 3326
mp 3317 3318 3327
+ 2177 6
= 3329 1
s 7
+ 2177 5
s 3332
= 3333 1
s 9
s 2833
= 3336 581
refl 3335
law 3338
subst 3337 9 2786 3250 3339
= 3333 581
refl 3331
law 3342
subst 3341 7 9 91 3343
subst 3334 3335 3311 3340 3344
addS 6 1
law 3346
subst 3330 3331 3311 3345 3347
intro 3348
gen 3349
mp 3314 3328 3350
gen 3351
mp 12 3309 3352
intro 3353
+ 0 581
= 3355 581
imp 3 3356
all 3357
+ 0 0
= 3359 0
ind 3
add0 0
law 3362
mp 3360 3361 3363
+ 0 6
= 3365 1
s 2
s 3281
= 3368 581
refl 3367
law 3370
subst 3369 2 1 91 3371
addS 0 1
law 3373
subst 3366 3367 581 3372 3374
intro 3375
gen 3376
mp 3358 3364 3377
mp 4 3354 3378"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 14
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 14 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((((n0 * (n0 + (Nat.succ 0))) + (n1 * (n1 + 0))) + (0 + ((0 * n2) + ((Nat.succ (Nat.succ 0)) * n3)))) = (((n1 * (n0 + (Nat.succ 0))) + (n0 * (n1 + 0))) + (0 + (((Nat.succ (Nat.succ 0)) * n2) + (0 * n3))))) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, ((((n0 * (n0 + (Nat.succ 0))) + (n1 * (n1 + 0))) + (0 + ((0 * n2) + ((Nat.succ (Nat.succ 0)) * n3)))) = (((n1 * (n0 + (Nat.succ 0))) + (n0 * (n1 + 0))) + (0 + (((Nat.succ (Nat.succ 0)) * n2) + (0 * n3))))))))) :=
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
