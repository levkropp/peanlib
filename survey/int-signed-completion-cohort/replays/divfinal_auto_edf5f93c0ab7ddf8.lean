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
v n6
v n1
* 1 2
v n7
v n0
* 4 5
+ 3 6
+ 0 7
v n2
* 4 2
* 1 5
+ 10 11
+ 9 12
= 8 13
z
+ 4 15
+ 1 15
= 16 17
+ 2 15
+ 5 15
= 19 20
imp 18 21
v n5
v n8
* 24 4
v n9
* 26 1
+ 25 27
* 28 2
* 26 4
* 24 1
+ 30 31
* 32 5
+ 29 33
+ 15 34
+ 23 35
v n4
* 32 2
* 28 5
+ 38 39
+ 15 40
+ 37 41
= 36 42
bot
imp 43 44
all 45
imp 46 44
imp 47 44
all 48
imp 49 44
+ 15 7
+ 0 51
+ 15 12
+ 9 53
= 52 54
imp 55 44
all 56
imp 57 44
imp 58 44
all 59
imp 60 44
imp 50 61
imp 22 62
imp 14 63
all 64
all 65
all 66
all 67
all 68
all 69
all 70
all 71"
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
+ 158 0
v n6
+ 160 0
= 159 161
imp 162 86
v n5
v n8
* 165 158
v n9
* 167 160
+ 166 168
* 169 5
* 167 158
* 165 160
+ 171 172
* 173 1
+ 170 174
+ 0 175
+ 164 176
v n4
* 173 5
* 169 1
+ 179 180
+ 0 181
+ 178 182
= 177 183
imp 184 86
all 185
imp 186 86
imp 187 86
all 188
imp 189 86
* 160 5
* 158 1
+ 191 192
+ 0 193
+ 125 194
* 158 5
* 160 1
+ 196 197
+ 0 198
+ 17 199
= 195 200
imp 201 86
all 202
imp 203 86
imp 204 86
all 205
imp 206 86
imp 190 207
hyp
* 165 1
+ 196 210
+ 0 211
+ 178 212
* 165 5
+ 214 192
+ 0 215
+ 125 216
= 213 217
imp 218 86
all 219
imp 220 86
imp 221 86
all 222
imp 223 86
* 167 1
+ 214 225
+ 0 226
+ 164 227
* 167 5
+ 229 210
+ 0 230
+ 178 231
= 228 232
imp 233 86
all 234
imp 235 86
imp 236 86
all 237
imp 238 86
* 158 17
+ 240 210
+ 0 241
+ 178 242
* 165 17
+ 244 192
+ 0 245
+ 125 246
= 243 247
imp 248 86
all 249
imp 250 86
spec 237 5 209
spec 249 1 209
+ 167 0
* 195 254
+ 165 0
* 200 256
+ 255 257
* 200 254
* 195 256
+ 259 260
= 258 261
= 254 256
imp 263 86
v n10
+ 265 0
= 266 254
imp 267 86
+ 240 214
+ 0 269
+ 178 270
* 271 266
* 1 254
+ 272 273
* 1 266
* 271 254
+ 275 276
= 274 277
= 271 1
imp 278 279
imp 268 280
v n11
+ 282 0
= 283 266
imp 284 86
* 5 283
+ 286 275
* 1 283
* 5 266
+ 288 289
= 287 290
imp 291 151
imp 285 292
all 293
v n12
+ 295 0
= 296 17
imp 297 86
* 5 296
+ 299 145
* 1 296
+ 301 148
= 300 302
imp 303 151
imp 298 304
all 305
all 306
spec 156 254 209
spec 307 256 308
spec 294 195 309
spec 281 200 310
mp 264 311 209
* 165 125
* 167 17
+ 313 314
+ 164 315
* 316 0
* 167 125
+ 318 244
+ 178 319
* 320 51
+ 317 321
* 177 51
* 183 0
+ 323 324
+ 322 325
* 320 0
* 316 51
+ 327 328
* 183 51
* 177 0
+ 330 331
+ 329 332
= 326 333
+ 258 333
+ 261 333
= 335 336
+ 244 196
+ 0 338
+ 125 339
* 340 254
+ 272 341
+ 342 1
* 340 266
+ 344 276
+ 345 1
= 343 346
= 342 345
imp 347 348
+ 0 315
+ 164 350
* 351 283
+ 0 319
+ 178 353
* 354 266
+ 352 355
+ 356 1
= 357 8
= 356 5
imp 358 359
all 360
spec 40 258 209
spec 361 261 362
spec 349 333 363
mp 337 364 209
intro 365
* 265 178
+ 367 318
+ 164 368
* 369 0
* 167 178
* 265 125
+ 371 372
+ 160 373
* 374 51
+ 370 375
* 265 165
+ 377 171
* 378 17
* 167 165
* 265 158
+ 380 381
* 382 5
+ 379 383
+ 0 384
+ 164 385
* 386 51
* 382 17
* 378 5
+ 388 389
+ 0 390
+ 160 391
* 392 0
+ 387 393
+ 376 394
+ 342 395
= 396 1
+ 261 326
+ 345 395
= 346 399
* 374 0
* 369 51
+ 401 402
* 392 51
* 386 0
+ 404 405
+ 403 406
= 1 407
refl 326
law 409
subst 408 326 333 209 410
refl 336
law 412
subst 400 333 326 411 413
* 160 165
* 1 415
* 160 167
* 1 417
* 158 165
* 1 419
* 158 167
* 1 421
* 5 415
* 5 417
* 5 419
* 5 421
* 17 165
* 17 167
* 125 165
* 125 167
+ 178 164
+ 430 431
+ 429 432
+ 428 433
+ 427 434
+ 426 435
+ 425 436
+ 424 437
+ 423 438
+ 422 439
+ 420 440
+ 418 441
+ 416 442
+ 345 407
= 1 444
= 444 1
+ 428 429
+ 426 447
+ 423 448
+ 420 449
+ 418 450
+ 427 432
+ 425 452
+ 424 453
+ 422 454
+ 416 455
+ 451 456
* 158 265
* 5 458
* 165 167
* 5 460
* 17 421
* 165 265
* 17 463
* 125 265
* 178 167
+ 465 466
+ 464 467
+ 462 468
+ 461 469
+ 459 470
* 5 463
* 17 458
* 17 460
* 178 265
+ 164 160
+ 475 476
+ 430 477
+ 474 478
+ 473 479
+ 472 480
+ 426 481
+ 471 482
= 483 1
+ 416 441
+ 418 485
+ 426 1
+ 459 487
+ 459 1
+ 426 489
= 488 490
* 165 282
* 17 492
+ 493 8
+ 493 1
+ 5 495
= 494 496
all 497
spec 34 418 209
spec 498 416 499
spec 491 441 500
+ 450 456
+ 418 502
+ 470 482
+ 459 504
= 505 489
= 504 1
+ 416 440
+ 420 508
+ 461 487
+ 461 1
+ 426 511
= 510 512
* 167 265
* 17 514
+ 515 8
+ 515 1
+ 5 517
= 516 518
all 519
spec 34 420 209
spec 520 416 521
spec 513 440 522
+ 449 456
+ 420 524
+ 469 482
+ 461 526
= 527 511
= 526 1
+ 422 438
+ 416 530
+ 423 531
+ 466 477
+ 465 533
+ 430 534
+ 464 535
+ 474 536
+ 473 537
+ 472 538
+ 426 539
+ 462 540
= 541 1
+ 423 530
+ 416 543
+ 462 539
+ 426 545
= 546 487
+ 472 1
+ 462 548
+ 462 1
+ 472 550
= 549 551
* 125 463
+ 553 8
+ 553 1
+ 5 555
= 554 556
all 557
spec 34 423 209
spec 558 422 559
spec 552 438 560
refl 544
law 562
subst 547 543 440 561 563
+ 462 487
+ 426 550
= 565 566
spec 558 416 559
spec 567 530 568
subst 542 544 508 564 569
+ 448 456
+ 423 571
+ 468 482
+ 462 573
= 574 550
= 573 1
+ 425 435
+ 424 577
+ 422 578
+ 416 579
+ 426 580
+ 474 535
+ 473 582
+ 472 583
+ 426 584
+ 464 585
= 586 1
+ 426 579
+ 416 588
+ 464 584
+ 426 590
= 591 487
= 590 1
+ 426 578
+ 422 594
+ 464 583
+ 472 596
= 597 548
= 596 1
+ 426 577
+ 424 600
+ 464 582
+ 473 602
+ 473 1
= 603 604
+ 474 1
+ 464 606
+ 464 1
+ 474 608
= 607 609
* 167 282
* 125 611
+ 612 8
+ 612 1
+ 5 614
= 613 615
all 616
spec 34 426 209
spec 617 425 618
spec 610 435 619
refl 601
law 621
subst 605 600 437 620 622
+ 464 604
+ 473 608
= 624 625
spec 617 424 618
spec 626 577 627
subst 599 601 438 623 628
refl 595
law 630
subst 598 594 438 629 631
+ 464 548
+ 472 608
= 633 634
spec 617 422 618
spec 635 578 636
subst 593 595 530 632 637
refl 589
law 639
subst 592 588 530 638 640
+ 464 487
+ 426 608
= 642 643
spec 617 416 618
spec 644 579 645
subst 587 589 531 641 646
+ 447 456
+ 426 648
+ 467 482
+ 464 650
= 651 608
= 650 1
+ 427 433
+ 425 654
+ 424 655
+ 422 656
+ 416 657
+ 428 658
+ 430 533
+ 474 660
+ 473 661
+ 472 662
+ 426 663
+ 465 664
= 665 1
+ 428 657
+ 416 667
+ 465 663
+ 426 669
= 670 487
= 669 1
+ 428 656
+ 422 673
+ 465 662
+ 472 675
= 676 548
= 675 1
+ 428 655
+ 424 679
+ 465 661
+ 473 681
= 682 604
= 681 1
+ 428 654
+ 425 685
+ 465 660
+ 474 687
= 688 606
+ 430 1
+ 465 690
+ 465 1
+ 430 692
= 691 693
* 178 282
+ 695 8
+ 695 1
+ 5 697
= 696 698
all 699
spec 34 428 209
spec 700 427 701
spec 694 433 702
refl 686
law 704
subst 689 685 435 703 705
+ 465 606
+ 474 692
= 707 708
spec 700 425 701
spec 709 654 710
subst 684 686 577 706 711
refl 680
law 713
subst 683 679 577 712 714
+ 465 604
+ 473 692
= 716 717
spec 700 424 701
spec 718 655 719
subst 678 680 578 715 720
refl 674
law 722
subst 677 673 578 721 723
+ 465 548
+ 472 692
= 725 726
spec 700 422 701
spec 727 656 728
subst 672 674 579 724 729
refl 668
law 731
subst 671 667 579 730 732
+ 465 487
+ 426 692
= 734 735
spec 700 416 701
spec 736 657 737
subst 666 668 580 733 738
+ 429 456
+ 428 740
+ 466 482
+ 465 742
= 743 692
= 742 1
+ 429 455
+ 416 746
+ 466 481
+ 426 748
= 749 487
= 748 1
+ 429 454
+ 422 752
+ 466 480
+ 472 754
= 755 548
= 754 1
+ 429 453
+ 424 758
+ 466 479
+ 473 760
= 761 604
= 760 1
+ 429 452
+ 425 764
+ 466 478
+ 474 766
= 767 606
+ 466 690
+ 466 1
+ 430 770
= 769 771
* 164 265
+ 773 8
+ 773 1
+ 5 775
= 774 776
all 777
spec 34 429 209
spec 778 427 779
spec 772 432 780
refl 765
law 782
subst 768 764 654 781 783
+ 466 606
+ 474 770
= 785 786
spec 778 425 779
spec 787 452 788
subst 763 765 655 784 789
refl 759
law 791
subst 762 758 655 790 792
+ 466 604
+ 473 770
= 794 795
spec 778 424 779
spec 796 453 797
subst 757 759 656 793 798
refl 753
law 800
subst 756 752 656 799 801
+ 466 548
+ 472 770
= 803 804
spec 778 422 779
spec 805 454 806
subst 751 753 657 802 807
refl 747
law 809
subst 750 746 657 808 810
+ 466 487
+ 426 770
= 812 813
spec 778 416 779
spec 814 455 815
subst 745 747 658 811 816
refl 741
law 818
subst 744 740 658 817 819
+ 467 1
+ 465 770
= 821 822
+ 695 5
+ 824 1
= 825 696
all 826
spec 23 428 209
spec 827 429 828
spec 823 456 829
subst 653 741 659 820 830
subst 653 659 580 739 831
refl 649
law 833
subst 652 648 580 832 834
+ 468 1
+ 464 821
= 836 837
+ 612 5
+ 839 1
= 840 613
all 841
spec 23 426 209
spec 842 447 843
spec 838 456 844
subst 576 649 581 835 845
subst 576 581 531 647 846
refl 572
law 848
subst 575 571 531 847 849
+ 469 1
+ 462 836
= 851 852
+ 553 5
+ 854 1
= 855 554
all 856
spec 23 423 209
spec 857 448 858
spec 853 456 859
subst 529 572 532 850 860
subst 529 532 508 570 861
refl 525
law 863
subst 528 524 508 862 864
+ 470 1
+ 461 851
= 866 867
+ 515 5
+ 869 1
= 870 516
all 871
spec 23 420 209
spec 872 449 873
spec 868 456 874
subst 507 525 509 865 875
subst 507 509 485 523 876
refl 503
law 878
subst 506 502 485 877 879
+ 471 1
+ 459 866
= 881 882
+ 493 5
+ 884 1
= 885 494
all 886
spec 23 418 209
spec 887 450 888
spec 883 456 889
subst 484 503 486 880 890
subst 484 486 443 501 891
+ 451 326
+ 471 407
= 894 881
= 407 1
+ 430 178
+ 427 897
+ 425 164
+ 424 899
+ 422 900
+ 416 901
+ 898 902
+ 475 164
+ 430 904
+ 474 160
+ 473 906
+ 472 907
+ 426 908
+ 905 909
= 910 1
+ 425 432
+ 424 912
+ 422 913
+ 416 914
+ 427 915
+ 474 477
+ 473 917
+ 472 918
+ 426 919
+ 430 920
= 921 1
+ 427 914
+ 416 923
+ 430 919
+ 426 925
= 926 487
= 925 1
+ 427 913
+ 422 929
+ 430 918
+ 472 931
= 932 548
= 931 1
+ 427 912
+ 424 935
+ 430 917
+ 473 937
= 938 604
+ 430 606
+ 474 690
= 940 941
+ 475 8
+ 475 1
+ 5 944
= 943 945
all 946
spec 34 427 209
spec 947 425 948
spec 942 432 949
refl 936
law 951
subst 939 935 453 950 952
+ 430 604
+ 473 690
= 954 955
spec 947 424 948
spec 956 912 957
subst 934 936 454 953 958
refl 930
law 960
subst 933 929 454 959 961
+ 430 548
+ 472 690
= 963 964
spec 947 422 948
spec 965 913 966
subst 928 930 455 962 967
refl 924
law 969
subst 927 923 455 968 970
+ 430 487
+ 426 690
= 972 973
spec 947 416 948
spec 974 914 975
subst 922 924 456 971 976
+ 897 902
+ 427 978
+ 904 909
+ 430 980
= 981 690
= 980 1
+ 425 431
+ 424 984
+ 422 985
+ 416 986
+ 430 987
+ 474 476
+ 473 989
+ 472 990
+ 426 991
+ 475 992
= 993 1
+ 430 986
+ 416 995
+ 475 991
+ 426 997
= 998 487
= 997 1
+ 430 985
+ 422 1001
+ 475 990
+ 472 1003
= 1004 548
= 1003 1
+ 430 984
+ 424 1007
+ 475 989
+ 473 1009
= 1010 604
+ 475 606
+ 474 944
= 1012 1013
* 164 282
+ 1015 8
+ 1015 1
+ 5 1017
= 1016 1018
all 1019
spec 34 430 209
spec 1020 425 1021
spec 1014 431 1022
refl 1008
law 1024
subst 1011 1007 912 1023 1025
+ 475 604
+ 473 944
= 1027 1028
spec 1020 424 1021
spec 1029 984 1030
subst 1006 1008 913 1026 1031
refl 1002
law 1033
subst 1005 1001 913 1032 1034
+ 475 548
+ 472 944
= 1036 1037
spec 1020 422 1021
spec 1038 985 1039
subst 1000 1002 914 1035 1040
refl 996
law 1042
subst 999 995 914 1041 1043
+ 475 487
+ 426 944
= 1045 1046
spec 1020 416 1021
spec 1047 986 1048
subst 994 996 915 1044 1049
+ 178 902
+ 430 1051
+ 164 909
+ 475 1053
= 1054 944
= 1053 1
+ 178 901
+ 416 1057
+ 164 908
+ 426 1059
= 1060 487
= 1059 1
+ 178 900
+ 422 1063
+ 164 907
+ 472 1065
= 1066 548
= 1065 1
+ 178 899
+ 424 1069
+ 164 906
+ 473 1071
= 1072 604
+ 164 606
+ 164 1
+ 474 1075
= 1074 1076
+ 160 8
+ 160 1
+ 5 1079
= 1078 1080
all 1081
spec 34 178 209
spec 1082 425 1083
spec 1077 164 1084
refl 1070
law 1086
subst 1073 1069 984 1085 1087
+ 164 604
+ 473 1075
= 1089 1090
spec 1082 424 1083
spec 1091 899 1092
subst 1068 1070 985 1088 1093
refl 1064
law 1095
subst 1067 1063 985 1094 1096
+ 164 548
+ 472 1075
= 1098 1099
spec 1082 422 1083
spec 1100 900 1101
subst 1062 1064 986 1097 1102
refl 1058
law 1104
subst 1061 1057 986 1103 1105
+ 164 487
+ 426 1075
= 1107 1108
spec 1082 416 1083
spec 1109 901 1110
subst 1056 1058 987 1106 1111
refl 1052
law 1113
subst 1055 1051 987 1112 1114
+ 904 1
+ 475 1075
= 1116 1117
+ 1015 5
+ 1119 1
= 1120 1016
all 1121
spec 23 430 209
spec 1122 178 1123
spec 1118 902 1124
subst 983 1052 988 1115 1125
subst 983 988 915 1050 1126
refl 979
law 1128
subst 982 978 915 1127 1129
+ 905 1
+ 430 1116
= 1131 1132
+ 475 5
+ 1134 1
= 1135 943
all 1136
spec 23 427 209
spec 1137 897 1138
spec 1133 902 1139
subst 911 979 916 1130 1140
subst 911 916 456 977 1141
+ 898 325
+ 905 406
= 1144 1131
= 406 1
+ 902 0
add0 902
law 1148
+ 902 324
+ 909 405
+ 909 1
= 1151 1152
= 405 1
+ 426 178
+ 423 1155
+ 420 1156
+ 418 1157
* 1158 0
mul0 1158
law 1160
* 1 0
= 405 1162
= 386 1
+ 423 426
+ 420 1165
+ 418 1166
+ 178 1167
+ 462 464
+ 461 1169
+ 459 1170
+ 164 1171
= 1172 1
+ 178 1166
+ 418 1174
+ 164 1170
+ 459 1176
= 1177 489
= 1176 1
+ 178 1165
+ 420 1180
+ 164 1169
+ 461 1182
= 1183 511
= 1182 1
+ 178 426
+ 423 1186
+ 164 464
+ 462 1188
= 1189 550
+ 1 164
= 1075 1191
spec 15 178 209
spec 1192 426 1193
refl 1187
law 1195
subst 1190 1186 1155 1194 1196
+ 164 550
+ 462 1075
= 1198 1199
spec 1082 423 1083
spec 1200 426 1201
subst 1185 1187 1156 1197 1202
refl 1181
law 1204
subst 1184 1180 1156 1203 1205
+ 164 511
+ 461 1075
= 1207 1208
spec 1082 420 1083
spec 1209 1165 1210
subst 1179 1181 1157 1206 1211
refl 1175
law 1213
subst 1178 1174 1157 1212 1214
+ 164 489
+ 459 1075
= 1216 1217
spec 1082 418 1083
spec 1218 1166 1219
subst 1173 1175 1158 1215 1220
= 386 1075
= 385 1
+ 0 1167
spec 3 1167 209
= 385 2
= 384 1
+ 418 420
+ 1165 1228
+ 459 461
+ 1169 1230
= 1231 1
+ 420 426
+ 418 1233
+ 423 1234
+ 461 464
+ 459 1236
+ 462 1237
= 1238 1
+ 423 1233
+ 418 1240
+ 462 1236
+ 459 1242
= 1243 489
+ 462 511
+ 461 550
= 1245 1246
spec 558 420 559
spec 1247 426 1248
refl 1241
law 1250
subst 1244 1240 1166 1249 1251
+ 462 489
+ 459 550
= 1253 1254
spec 558 418 559
spec 1255 1233 1256
subst 1239 1241 1167 1252 1257
+ 426 1228
+ 423 1259
+ 464 1230
+ 462 1261
= 1262 550
= 1261 1
+ 426 420
+ 418 1265
+ 464 461
+ 459 1267
= 1268 489
+ 1 464
= 608 1270
spec 15 426 209
spec 1271 420 1272
refl 1266
law 1274
subst 1269 1265 1233 1273 1275
+ 464 489
+ 459 608
= 1277 1278
spec 617 418 618
spec 1279 420 1280
subst 1264 1266 1234 1276 1281
refl 1260
law 1283
subst 1263 1259 1234 1282 1284
+ 1169 1
+ 462 608
= 1286 1287
spec 857 426 858
spec 1288 1228 1289
subst 1232 1260 1235 1285 1290
subst 1232 1235 1167 1258 1291
+ 1165 180
+ 1169 383
= 1294 1286
= 383 1
+ 417 419
* 1297 1
+ 458 460
* 1299 5
= 1300 1
* 417 1
* 419 1
+ 1302 1303
* 458 5
* 460 5
+ 1305 1306
= 1307 1
+ 418 1303
+ 459 1306
= 1310 489
= 1306 1
* 1 165
* 158 1313
* 5 167
* 165 1315
= 1316 1
* 1 158
* 1318 165
* 5 165
* 1320 1
* 5 210
= 1321 1322
spec 83 1 209
spec 82 158 1324
spec 1323 165 1325
* 192 165
* 214 167
* 1 167
= 1328 1329
= 210 1313
spec 63 158 209
spec 1331 1 1332
refl 1327
law 1334
subst 1330 192 1318 1333 1335
= 1 1328
* 214 1
* 165 56
= 1338 1339
* 229 1
* 167 56
= 1341 1342
all 1343
spec 83 158 209
spec 1344 1 1345
spec 1340 165 1346
subst 1337 1327 1314 1347 1335
subst 1317 1327 1319 1336 1348
subst 1317 1319 420 1326 1349
* 158 210
* 165 229
= 1352 210
= 225 1329
spec 63 165 209
spec 1354 1 1355
refl 1351
law 1357
subst 1353 210 1313 1356 1358
* 460 1
* 165 225
= 1360 1361
spec 1344 165 1345
spec 1362 1 1363
subst 1312 1351 1314 1359 1364
subst 1312 1314 420 1350 1365
refl 1309
law 1367
subst 1311 1303 420 1366 1368
+ 1 1306
= 1307 1370
= 1305 1
* 160 1329
* 5 265
* 158 1374
= 1375 1
* 1 160
* 1377 167
* 5 158
* 1379 1
* 5 192
= 1380 1381
spec 82 160 1324
spec 1382 167 1383
* 197 167
* 196 265
* 1 265
= 1386 1387
= 192 1318
spec 63 160 209
spec 1389 1 1390
refl 1385
law 1392
subst 1388 197 1377 1391 1393
= 1 1386
* 196 1
* 158 56
= 1396 1397
all 1340
spec 83 160 209
spec 1399 1 1400
spec 1398 167 1401
subst 1395 1385 1373 1402 1393
subst 1376 1385 1378 1394 1403
subst 1376 1378 418 1384 1404
* 160 225
* 265 5
* 158 1407
= 1408 192
* 265 1
= 1410 1387
spec 63 167 209
spec 1411 1 1412
refl 1406
law 1414
subst 1409 225 1329 1413 1415
* 458 1
* 158 1410
= 1417 1418
spec 1399 167 1400
spec 1419 1 1420
subst 1372 1406 1373 1416 1421
subst 1372 1373 418 1405 1422
refl 1304
law 1424
subst 1371 1302 418 1423 1425
subst 1308 1309 1228 1369 1426
* 1299 1
+ 1417 1360
= 1428 1429
+ 492 5
* 1431 1
* 492 1
+ 1433 56
= 1432 1434
all 1435
spec 77 417 209
spec 1436 419 1437
spec 1430 1 1438
subst 1301 1304 1228 1427 1439
= 383 61
= 382 1
+ 419 417
+ 460 1
+ 1 460
= 1444 1445
spec 15 419 209
spec 1446 417 1447
+ 419 168
+ 460 381
= 1450 1444
spec 1411 160 1412
refl 1449
law 1453
subst 1451 168 417 1452 1454
+ 1 381
= 382 1456
spec 1354 158 1355
refl 169
law 1459
subst 1457 166 419 1458 1460
subst 1442 1449 1443 1455 1461
subst 1442 1443 1297 1448 1462
refl 180
law 1464
subst 1441 169 1297 1463 1465
subst 1296 1298 1228 1440 1466
refl 1293
law 1468
subst 1295 180 1228 1467 1469
+ 1 383
= 384 1471
= 379 1
+ 415 421
* 1474 5
+ 421 463
* 1476 17
= 1477 1
* 415 5
* 421 5
+ 1479 1480
* 421 17
* 463 17
+ 1482 1483
= 1484 1
+ 423 1480
+ 462 1483
= 1487 550
= 1483 1
* 158 1315
* 17 265
* 165 1491
= 1492 1
* 1379 167
* 427 1
* 17 210
= 1495 1496
* 125 5
* 1498 1
* 125 56
= 1499 1500
all 1501
spec 83 5 209
spec 1502 158 1503
spec 1497 167 1504
* 196 167
* 244 265
= 1507 1387
spec 1331 5 1332
refl 1506
law 1510
subst 1508 196 1379 1509 1511
= 1 1507
* 244 1
* 165 67
= 1514 1515
spec 1344 5 1345
spec 1516 167 1517
subst 1513 1506 1490 1518 1511
subst 1493 1506 1494 1512 1519
subst 1493 1494 426 1505 1520
* 158 229
* 265 17
* 165 1523
= 1524 210
spec 1411 5 1412
refl 1522
law 1527
subst 1525 229 1315 1526 1528
* 463 1
* 165 1410
= 1530 1531
spec 1344 167 1345
spec 1532 5 1533
subst 1489 1522 1490 1529 1534
subst 1489 1490 426 1521 1535
refl 1486
law 1537
subst 1488 1480 426 1536 1538
+ 1 1483
= 1484 1540
= 1482 1
* 160 1320
* 158 428
= 1544 1
* 5 160
* 1546 165
* 17 158
* 1548 1
* 17 192
= 1549 1550
spec 1502 160 1503
spec 1551 165 1552
* 191 165
* 240 167
= 1555 1329
spec 1389 5 1390
refl 1554
law 1558
subst 1556 191 1546 1557 1559
= 1 1555
* 240 1
* 158 67
= 1562 1563
spec 1399 5 1400
spec 1564 165 1565
subst 1561 1554 1543 1566 1559
subst 1545 1554 1547 1560 1567
subst 1545 1547 423 1553 1568
* 160 214
* 158 314
= 1571 192
spec 1354 5 1355
refl 1570
law 1574
subst 1572 214 1320 1573 1575
* 421 1
* 158 225
= 1577 1578
spec 1399 165 1400
spec 1579 5 1580
subst 1542 1570 1543 1576 1581
subst 1542 1543 423 1569 1582
refl 1481
law 1584
subst 1541 1479 423 1583 1585
subst 1485 1486 1165 1539 1586
* 1476 1
+ 1577 1530
= 1588 1589
+ 463 5
* 1591 1
+ 1530 56
= 1592 1593
all 1594
spec 77 415 209
spec 1595 421 1596
spec 1590 5 1597
subst 1478 1481 1165 1587 1598
= 379 145
= 378 1
+ 421 415
+ 463 1
+ 1 463
= 1603 1604
spec 15 421 209
spec 1605 415 1606
+ 421 172
+ 463 171
= 1609 1603
spec 1354 160 1355
refl 1608
law 1612
subst 1610 172 415 1611 1613
+ 1 171
= 378 1615
spec 1411 158 1412
refl 173
law 1618
subst 1616 171 421 1617 1619
subst 1601 1608 1602 1614 1620
subst 1601 1602 1474 1607 1621
refl 179
law 1623
subst 1600 173 1474 1622 1624
subst 1473 1475 1165 1599 1625
refl 181
law 1627
subst 1472 179 1165 1626 1628
subst 1227 1293 1229 1470 1629
subst 1227 1229 1167 1292 1630
refl 182
law 1632
subst 1226 181 1167 1631 1633
subst 1223 1224 1167 1225 1634
refl 183
law 1636
subst 1222 182 1167 1635 1637
subst 1164 1168 1158 1221 1638
refl 324
law 1640
subst 1163 183 1158 1639 1641
subst 1154 1159 0 1161 1642
refl 1150
law 1644
subst 1153 324 0 1643 1645
+ 1 405
= 406 1647
= 404 1
* 902 51
* 909 51
= 1651 1
* 416 51
* 901 51
+ 1653 1654
* 426 51
* 908 51
+ 1656 1657
= 1658 1
+ 416 1654
+ 426 1657
= 1661 487
= 1657 1
* 422 51
* 900 51
+ 1664 1665
* 472 51
* 907 51
+ 1667 1668
= 1669 1
+ 422 1665
+ 472 1668
= 1672 548
= 1668 1
* 424 51
* 899 51
+ 1675 1676
* 473 51
* 906 51
+ 1678 1679
= 1680 1
+ 424 1676
+ 473 1679
= 1683 604
= 1679 1
* 425 51
* 164 51
+ 1686 1687
* 474 51
* 160 51
+ 1689 1690
= 1691 1
+ 425 1687
+ 474 1690
= 1694 606
spec 53 164 209
refl 1693
law 1697
subst 1695 1687 164 1696 1698
+ 1 1690
= 1691 1700
spec 53 425 209
refl 1688
law 1703
subst 1701 1686 425 1702 1704
subst 1692 1693 899 1699 1705
* 906 1
* 474 1
+ 1708 197
= 1707 1709
* 125 514
+ 1711 5
* 1712 1
* 1711 1
+ 1714 56
= 1713 1715
all 1716
spec 77 425 209
spec 1717 164 1718
spec 1710 51 1719
subst 1685 1688 899 1706 1720
refl 1682
law 1722
subst 1684 1676 899 1721 1723
+ 1 1679
= 1680 1725
spec 53 424 209
refl 1677
law 1728
subst 1726 1675 424 1727 1729
subst 1681 1682 900 1724 1730
* 907 1
* 473 1
+ 1733 1707
= 1732 1734
* 125 492
+ 1736 5
* 1737 1
* 1736 1
+ 1739 56
= 1738 1740
all 1741
spec 77 424 209
spec 1742 899 1743
spec 1735 51 1744
subst 1674 1677 900 1731 1745
refl 1671
law 1747
subst 1673 1665 900 1746 1748
+ 1 1668
= 1669 1750
spec 53 422 209
refl 1666
law 1753
subst 1751 1664 422 1752 1754
subst 1670 1671 901 1749 1755
* 908 1
* 472 1
+ 1758 1732
= 1757 1759
* 17 611
+ 1761 5
* 1762 1
* 1761 1
+ 1764 56
= 1763 1765
all 1766
spec 77 422 209
spec 1767 900 1768
spec 1760 51 1769
subst 1663 1666 901 1756 1770
refl 1660
law 1772
subst 1662 1654 901 1771 1773
+ 1 1657
= 1658 1775
spec 53 416 209
refl 1655
law 1778
subst 1776 1653 416 1777 1779
subst 1659 1660 902 1774 1780
* 909 1
* 426 1
+ 1783 1757
= 1782 1784
+ 464 5
* 1786 1
* 464 1
+ 1788 56
= 1787 1789
all 1790
spec 77 416 209
spec 1791 901 1792
spec 1785 51 1793
subst 1652 1655 902 1781 1794
= 404 52
= 392 1
+ 424 425
+ 422 1798
+ 416 1799
+ 164 1800
+ 473 474
+ 472 1802
+ 426 1803
+ 160 1804
= 1805 1
+ 164 1799
+ 416 1807
+ 160 1803
+ 426 1809
= 1810 487
= 1809 1
+ 164 1798
+ 422 1813
+ 160 1802
+ 472 1815
= 1816 548
= 1815 1
+ 164 425
+ 424 1819
+ 160 474
+ 473 1821
= 1822 604
+ 1 160
= 1079 1824
spec 15 164 209
spec 1825 425 1826
refl 1820
law 1828
subst 1823 1819 899 1827 1829
+ 160 604
+ 473 1079
= 1831 1832
+ 158 8
+ 158 1
+ 5 1835
= 1834 1836
all 1837
spec 34 164 209
spec 1838 424 1839
spec 1833 425 1840
subst 1818 1820 900 1830 1841
refl 1814
law 1843
subst 1817 1813 900 1842 1844
+ 160 548
+ 472 1079
= 1846 1847
spec 1838 422 1839
spec 1848 1798 1849
subst 1812 1814 901 1845 1850
refl 1808
law 1852
subst 1811 1807 901 1851 1853
+ 160 487
+ 426 1079
= 1855 1856
spec 1838 416 1839
spec 1857 1799 1858
subst 1806 1808 902 1854 1859
= 392 1079
= 391 1
+ 0 1800
spec 3 1800 209
= 391 2
= 390 1
+ 416 422
+ 1798 1867
+ 426 472
+ 1802 1869
= 1870 1
+ 422 425
+ 416 1872
+ 424 1873
+ 472 474
+ 426 1875
+ 473 1876
= 1877 1
+ 424 1872
+ 416 1879
+ 473 1875
+ 426 1881
= 1882 487
+ 473 548
+ 472 604
= 1884 1885
+ 1736 8
+ 1736 1
+ 5 1888
= 1887 1889
all 1890
spec 34 424 209
spec 1891 422 1892
spec 1886 425 1893
refl 1880
law 1895
subst 1883 1879 1799 1894 1896
+ 473 487
+ 426 604
= 1898 1899
spec 1891 416 1892
spec 1900 1872 1901
subst 1878 1880 1800 1897 1902
+ 425 1867
+ 424 1904
+ 474 1869
+ 473 1906
= 1907 604
= 1906 1
+ 425 422
+ 416 1910
+ 474 472
+ 426 1912
= 1913 487
+ 1 474
= 606 1915
spec 15 425 209
spec 1916 422 1917
refl 1911
law 1919
subst 1914 1910 1872 1918 1920
+ 474 487
+ 426 606
= 1922 1923
+ 1711 8
+ 1711 1
+ 5 1926
= 1925 1927
all 1928
spec 34 425 209
spec 1929 416 1930
spec 1924 422 1931
subst 1909 1911 1873 1921 1932
refl 1905
law 1934
subst 1908 1904 1873 1933 1935
+ 1802 1
+ 473 606
= 1937 1938
+ 1737 1
= 1940 1887
all 1941
spec 23 424 209
spec 1942 425 1943
spec 1939 1867 1944
subst 1871 1905 1874 1936 1945
subst 1871 1874 1800 1903 1946
+ 1798 174
+ 1802 389
= 1949 1937
= 389 1
* 1474 1
* 1476 5
= 1953 1
* 415 1
+ 1955 1577
* 463 5
+ 1480 1957
= 1958 1
+ 416 1577
+ 426 1957
= 1961 487
= 1957 1
* 158 1329
* 165 1374
= 1965 1
* 1318 167
spec 1323 167 1325
* 192 167
* 214 265
= 1970 1387
refl 1969
law 1972
subst 1971 192 1318 1333 1973
= 1 1970
spec 1340 167 1346
subst 1975 1969 1964 1976 1973
subst 1966 1969 1967 1974 1977
subst 1966 1967 422 1968 1978
* 165 1407
= 1980 210
refl 1578
law 1982
subst 1981 225 1329 1413 1983
spec 1532 1 1533
subst 1963 1578 1964 1984 1985
subst 1963 1964 422 1979 1986
refl 1960
law 1988
subst 1962 1577 422 1987 1989
+ 1 1957
= 1958 1991
= 1480 1
* 160 1313
= 1490 1
* 1377 165
spec 1382 165 1383
* 197 165
= 1506 1329
refl 1998
law 2000
subst 1999 197 1377 1391 2001
= 1 1506
spec 1398 165 1401
subst 2003 1998 1994 2004 2001
subst 1995 1998 1996 2002 2005
subst 1995 1996 416 1997 2006
* 160 210
= 1522 192
refl 2008
law 2010
subst 2009 210 1313 1356 2011
spec 1579 1 1580
subst 1993 2008 1994 2012 2013
subst 1993 1994 416 2007 2014
refl 1956
law 2016
subst 1992 1955 416 2015 2017
subst 1959 1960 1867 1990 2018
spec 1590 1 1597
subst 1954 1956 1867 2019 2020
= 389 61
refl 174
law 2023
subst 2022 173 1474 1622 2024
subst 1951 1952 1867 2021 2025
refl 1948
law 2027
subst 1950 174 1867 2026 2028
+ 1 389
= 390 2030
= 388 1
* 1297 5
* 1299 17
= 2034 1
* 417 5
* 419 5
+ 2036 2037
* 458 17
* 460 17
+ 2039 2040
= 2041 1
+ 424 2037
+ 473 2040
= 2044 604
= 2040 1
* 158 1320
* 165 428
= 2048 1
* 1379 165
spec 1497 165 1504
* 196 165
* 244 167
= 2053 1329
refl 2052
law 2055
subst 2054 196 1379 1509 2056
= 1 2053
spec 1516 165 1517
subst 2058 2052 2047 2059 2056
subst 2049 2052 2050 2057 2060
subst 2049 2050 425 2051 2061
* 158 214
* 165 314
= 2064 210
refl 2063
law 2066
subst 2065 214 1320 1573 2067
spec 1362 5 1363
subst 2046 2063 2047 2068 2069
subst 2046 2047 425 2062 2070
refl 2043
law 2072
subst 2045 2037 425 2071 2073
+ 1 2040
= 2041 2075
= 2039 1
* 160 1315
* 158 1491
= 2079 1
* 1546 167
spec 1551 167 1552
* 191 167
* 240 265
= 2084 1387
refl 2083
law 2086
subst 2085 191 1546 1557 2087
= 1 2084
spec 1564 167 1565
subst 2089 2083 2078 2090 2087
subst 2080 2083 2081 2088 2091
subst 2080 2081 424 2082 2092
* 160 229
* 158 1523
= 2095 192
refl 2094
law 2097
subst 2096 229 1315 1526 2098
spec 1419 5 1420
subst 2077 2094 2078 2099 2100
subst 2077 2078 424 2093 2101
refl 2038
law 2103
subst 2076 2036 424 2102 2104
subst 2042 2043 1798 2074 2105
spec 1430 5 1438
subst 2035 2038 1798 2106 2107
= 388 145
refl 170
law 2110
subst 2109 169 1297 1463 2111
subst 2032 2033 1798 2108 2112
refl 175
law 2114
subst 2031 170 1798 2113 2115
subst 1866 1948 1868 2029 2116
subst 1866 1868 1800 1947 2117
refl 176
law 2119
subst 1865 175 1800 2118 2120
subst 1862 1863 1800 1864 2121
refl 177
law 2123
subst 1861 176 1800 2122 2124
subst 1797 1801 902 1860 2125
refl 323
law 2127
subst 1796 177 902 2126 2128
subst 1649 1650 902 1795 2129
refl 325
law 2131
subst 1648 323 902 2130 2132
subst 1146 1150 1147 1646 2133
subst 1146 1147 902 1149 2134
refl 1143
law 2136
subst 1145 325 902 2135 2137
+ 1 406
= 407 2139
= 403 1
+ 0 898
spec 3 898 209
+ 0 321
+ 0 402
= 2145 2
= 402 1
* 898 51
* 905 51
= 2149 1
* 427 51
* 897 51
+ 2151 2152
* 430 51
* 904 51
+ 2154 2155
= 2156 1
+ 427 2152
+ 430 2155
= 2159 690
= 2155 1
* 178 51
+ 2154 2162
* 475 51
+ 2164 1687
= 2165 1
+ 430 2162
+ 475 1687
= 2168 944
spec 53 178 209
refl 2167
law 2171
subst 2169 2162 178 2170 2172
+ 1 1687
= 2165 2174
spec 53 430 209
refl 2163
law 2177
subst 2175 2154 430 2176 2178
subst 2166 2167 897 2173 2179
* 904 1
* 475 1
* 164 1
+ 2182 2183
= 2181 2184
* 1119 1
* 1015 1
+ 2187 56
= 2186 2188
all 2189
spec 77 430 209
spec 2190 178 2191
spec 2185 51 2192
subst 2161 2163 897 2180 2193
refl 2158
law 2195
subst 2160 2152 897 2194 2196
+ 1 2155
= 2156 2198
spec 53 427 209
refl 2153
law 2201
subst 2199 2151 427 2200 2202
subst 2157 2158 898 2197 2203
* 905 1
* 430 1
+ 2206 2181
= 2205 2207
* 1134 1
+ 2182 56
= 2209 2210
all 2211
spec 77 427 209
spec 2212 897 2213
spec 2208 51 2214
subst 2150 2153 898 2204 2215
= 402 52
= 369 1
+ 427 430
+ 178 2219
+ 430 475
+ 164 2221
= 2222 1
+ 178 430
+ 427 2224
+ 164 475
+ 430 2226
= 2227 690
spec 1192 430 1193
refl 2225
law 2230
subst 2228 2224 897 2229 2231
+ 164 690
+ 430 1075
= 2233 2234
spec 1082 427 1083
spec 2235 430 2236
subst 2223 2225 898 2232 2237
= 369 1075
= 368 1
+ 430 427
+ 1 475
= 944 2242
spec 15 430 209
spec 2243 427 2244
+ 430 244
+ 475 318
= 2247 944
spec 1354 17 1355
refl 2246
law 2250
subst 2248 244 427 2249 2251
+ 1 318
= 368 2253
spec 1411 125 1412
refl 319
law 2256
subst 2254 318 430 2255 2257
subst 2240 2246 2241 2252 2258
subst 2240 2241 2219 2245 2259
refl 320
law 2261
subst 2239 319 2219 2260 2262
subst 2218 2220 898 2238 2263
refl 321
law 2265
subst 2217 320 898 2264 2266
subst 2147 2148 898 2216 2267
refl 2144
law 2269
subst 2146 321 898 2268 2270
+ 1 402
= 403 2272
= 401 1
+ 429 164
+ 428 2275
* 2276 0
mul0 2276
law 2278
= 401 1162
= 374 1
+ 164 447
+ 160 467
= 2283 1
+ 164 429
+ 428 2285
+ 160 466
+ 465 2287
= 2288 692
spec 1825 429 1826
refl 2286
law 2291
subst 2289 2285 2275 2290 2292
+ 160 692
+ 465 1079
= 2294 2295
spec 1838 428 1839
spec 2296 429 2297
subst 2284 2286 2276 2293 2298
= 374 1079
= 373 1
+ 429 428
+ 1 466
= 770 2303
spec 15 429 209
spec 2304 428 2305
+ 429 314
+ 466 372
= 2308 770
spec 1411 17 1412
refl 2307
law 2311
subst 2309 314 428 2310 2312
+ 1 372
= 373 2314
spec 1354 125 1355
refl 315
law 2317
subst 2315 313 429 2316 2318
subst 2301 2307 2302 2313 2319
subst 2301 2302 447 2306 2320
refl 316
law 2322
subst 2300 315 447 2321 2323
subst 2281 2282 2276 2299 2324
refl 317
law 2326
subst 2280 316 2276 2325 2327
subst 2274 2277 0 2279 2328
refl 322
law 2330
subst 2273 317 0 2329 2331
subst 2141 2144 2142 2271 2332
subst 2141 2142 898 2143 2333
subst 2140 322 898 2334 410
subst 896 1143 903 2138 2335
subst 896 903 456 1142 2336
refl 893
law 2338
subst 895 326 456 2337 2339
+ 1 407
= 444 2341
= 345 1
+ 426 428
+ 418 2344
+ 423 429
+ 420 2346
+ 2345 2347
+ 464 465
+ 459 2349
+ 462 466
+ 461 2351
+ 2350 2352
= 2353 1
+ 2344 2347
+ 418 2355
+ 2349 2352
+ 459 2357
= 2358 489
= 2357 1
+ 423 447
+ 420 2361
+ 426 2362
+ 462 467
+ 461 2364
+ 464 2365
= 2366 1
+ 426 2361
+ 420 2368
+ 464 2364
+ 461 2370
= 2371 511
+ 464 550
= 2373 1287
spec 617 423 618
spec 2374 447 2375
refl 2369
law 2377
subst 2372 2368 449 2376 2378
+ 464 511
+ 461 608
= 2380 2381
spec 617 420 618
spec 2382 2361 2383
subst 2367 2369 450 2379 2384
+ 428 2347
+ 426 2386
+ 465 2352
+ 464 2388
= 2389 608
= 2388 1
+ 428 2346
+ 420 2392
+ 465 2351
+ 461 2394
= 2395 511
+ 465 550
+ 462 692
= 2397 2398
spec 700 423 701
spec 2399 429 2400
refl 2393
law 2402
subst 2396 2392 2361 2401 2403
+ 465 511
+ 461 692
= 2405 2406
spec 700 420 701
spec 2407 2346 2408
subst 2391 2393 2362 2404 2409
refl 2387
law 2411
subst 2390 2386 2362 2410 2412
+ 2349 1
+ 464 692
= 2414 2415
spec 842 428 843
spec 2416 2347 2417
subst 2360 2387 2363 2413 2418
subst 2360 2363 450 2385 2419
refl 2356
law 2421
subst 2359 2355 450 2420 2422
+ 2350 1
+ 459 2414
= 2424 2425
spec 887 2344 888
spec 2426 2347 2427
subst 2354 2356 451 2423 2428
+ 2345 260
+ 2350 276
= 2431 2424
= 276 1
+ 1546 125
+ 1318 2434
* 2435 165
+ 1548 178
+ 1320 2437
* 2438 167
= 2439 1
* 2434 165
+ 1319 2441
* 1320 167
* 2437 167
+ 2443 2444
= 2445 1
+ 420 2441
+ 461 2444
= 2448 511
= 2444 1
+ 1547 429
* 1548 167
+ 2452 466
= 2453 2303
refl 2451
law 2455
subst 2454 1547 423 1553 2456
* 2437 1
* 178 1
+ 1549 2459
= 2458 2460
+ 429 5
* 2462 1
* 429 1
+ 2464 56
= 2463 2465
all 2466
spec 77 1546 209
spec 2467 125 2468
spec 2461 165 2469
subst 2450 2451 2346 2457 2470
refl 2447
law 2472
subst 2449 2441 2346 2471 2473
+ 1 2444
= 2445 2475
refl 2442
law 2477
subst 2476 1319 420 1326 2478
subst 2446 2447 2347 2474 2479
* 2438 1
+ 1321 2458
= 2481 2482
+ 428 5
* 2484 1
* 428 1
+ 2486 56
= 2485 2487
all 2488
spec 77 1318 209
spec 2489 2434 2490
spec 2483 165 2491
subst 2440 2442 2347 2480 2492
* 2435 256
* 2438 254
= 2495 2481
add0 165
law 2497
refl 2494
law 2499
subst 2496 256 165 2498 2500
= 276 273
+ 1318 1546
+ 125 2503
+ 1320 1548
+ 178 2505
= 2506 1
+ 125 1546
+ 1318 2508
+ 178 1548
+ 1320 2510
+ 1320 1
= 2511 2512
+ 178 1
+ 1 178
= 2514 2515
spec 15 125 209
spec 2516 1546 2517
refl 2509
law 2519
subst 2513 2508 2434 2518 2520
+ 178 2512
+ 1320 2514
= 2522 2523
+ 164 8
+ 5 1075
= 2525 2526
all 2527
spec 34 125 209
spec 2528 1318 2529
spec 2524 1546 2530
subst 2507 2509 2435 2521 2531
= 271 2514
= 270 1
+ 0 2503
spec 3 2503 209
= 270 2
= 269 1
+ 1546 1318
+ 1548 1
+ 1 1548
= 2540 2541
spec 15 1546 209
spec 2542 1318 2543
+ 1546 192
+ 1548 214
= 2546 2540
refl 2545
law 2548
subst 2547 192 1318 1333 2549
+ 1 214
= 269 2551
refl 193
law 2553
subst 2552 191 1546 1557 2554
subst 2538 2545 2539 2550 2555
subst 2538 2539 2503 2544 2556
refl 194
law 2558
subst 2537 193 2503 2557 2559
subst 2534 2535 2503 2536 2560
refl 195
law 2562
subst 2533 194 2503 2561 2563
subst 279 2504 2435 2532 2564
refl 260
law 2566
subst 2502 195 2435 2565 2567
subst 2433 2494 2436 2501 2568
subst 2433 2436 2347 2493 2569
refl 2430
law 2571
subst 2432 260 2347 2570 2572
+ 1 276
= 345 2574
= 344 1
+ 1379 17
+ 1377 2577
* 2578 167
+ 427 125
+ 1379 2580
* 2581 265
= 2582 1
* 2577 167
+ 1378 2584
* 1379 265
* 2580 265
+ 2586 2587
= 2588 1
+ 418 2584
+ 459 2587
= 2591 489
= 2587 1
+ 1494 428
* 427 265
+ 2595 465
+ 1 465
= 2596 2597
refl 2594
law 2599
subst 2598 1494 426 1505 2600
* 2580 1
* 125 1
+ 1495 2603
= 2602 2604
+ 430 5
* 2606 1
+ 2206 56
= 2607 2608
all 2609
spec 77 1379 209
spec 2610 17 2611
spec 2605 167 2612
subst 2593 2594 2344 2601 2613
refl 2590
law 2615
subst 2592 2584 2344 2614 2616
+ 1 2587
= 2588 2618
refl 2585
law 2620
subst 2619 1378 418 1384 2621
subst 2589 2590 2345 2617 2622
* 2581 1
+ 1380 2602
= 2624 2625
+ 427 5
* 2627 1
+ 1495 56
= 2628 2629
all 2630
spec 77 1377 209
spec 2631 2577 2632
spec 2626 167 2633
subst 2583 2585 2345 2623 2634
* 2578 254
* 2581 266
= 2637 2624
add0 167
law 2639
refl 2636
law 2641
subst 2638 254 167 2640 2642
= 344 275
= 340 1
+ 1377 1379
+ 17 2646
+ 1379 427
+ 125 2648
= 2649 1
+ 17 1379
+ 1377 2651
+ 125 427
+ 1379 2653
+ 1379 1
= 2654 2655
+ 1 125
= 126 2657
spec 15 17 209
spec 2658 1379 2659
refl 2652
law 2661
subst 2656 2651 2577 2660 2662
+ 125 2655
+ 1379 126
= 2664 2665
+ 178 8
+ 5 2514
= 2667 2668
all 2669
spec 34 17 209
spec 2670 1377 2671
spec 2666 1379 2672
subst 2650 2652 2578 2663 2673
= 340 126
= 339 1
+ 0 2646
spec 3 2646 209
= 339 2
= 338 1
+ 1379 1377
+ 427 1
+ 1 427
= 2682 2683
spec 15 1379 209
spec 2684 1377 2685
+ 1379 197
+ 427 196
= 2688 2682
refl 2687
law 2690
subst 2689 197 1377 1391 2691
+ 1 196
= 338 2693
refl 198
law 2695
subst 2694 196 1379 1509 2696
subst 2680 2687 2681 2692 2697
subst 2680 2681 2646 2686 2698
refl 199
law 2700
subst 2679 198 2646 2699 2701
subst 2676 2677 2646 2678 2702
refl 200
law 2704
subst 2675 199 2646 2703 2705
subst 2645 2647 2578 2674 2706
refl 259
law 2708
subst 2644 200 2578 2707 2709
subst 2576 2636 2579 2643 2710
subst 2576 2579 2345 2635 2711
refl 261
law 2713
subst 2575 259 2345 2712 2714
subst 2343 2430 2348 2573 2715
subst 2343 2348 451 2429 2716
refl 398
law 2718
subst 2342 261 451 2717 2719
subst 446 893 457 2340 2720
subst 446 457 443 892 2721
subst 445 398 443 2722 2719
+ 425 2219
+ 424 2724
+ 422 2725
+ 416 2726
+ 429 431
+ 428 2728
+ 426 2729
+ 423 2730
+ 420 2731
+ 418 2732
+ 2727 2733
+ 474 2221
+ 473 2735
+ 472 2736
+ 426 2737
+ 466 476
+ 465 2739
+ 464 2740
+ 462 2741
+ 461 2742
+ 459 2743
+ 2738 2744
= 2745 1
+ 2726 2733
+ 416 2747
+ 2737 2744
+ 426 2749
= 2750 487
= 2749 1
+ 420 439
+ 418 2753
+ 422 2754
+ 462 538
+ 461 2756
+ 459 2757
+ 472 2758
= 2759 1
+ 422 2753
+ 418 2761
+ 472 2757
+ 459 2763
= 2764 489
+ 472 511
+ 461 548
= 2766 2767
+ 1761 8
+ 1761 1
+ 5 2770
= 2769 2771
all 2772
spec 34 422 209
spec 2773 420 2774
spec 2768 439 2775
refl 2762
law 2777
subst 2765 2761 441 2776 2778
+ 472 489
+ 459 548
= 2780 2781
spec 2773 418 2774
spec 2782 2753 2783
subst 2760 2762 442 2779 2784
+ 2725 2733
+ 422 2786
+ 2736 2744
+ 472 2788
= 2789 548
= 2788 1
+ 423 437
+ 420 2792
+ 418 2793
+ 424 2794
+ 462 537
+ 461 2796
+ 459 2797
+ 473 2798
= 2799 1
+ 424 2793
+ 418 2801
+ 473 2797
+ 459 2803
= 2804 489
= 2803 1
+ 424 2792
+ 420 2807
+ 473 2796
+ 461 2809
= 2810 511
+ 473 550
+ 462 604
= 2812 2813
spec 1891 423 1892
spec 2814 437 2815
refl 2808
law 2817
subst 2811 2807 439 2816 2818
+ 473 511
+ 461 604
= 2820 2821
spec 1891 420 1892
spec 2822 2792 2823
subst 2806 2808 2753 2819 2824
refl 2802
law 2826
subst 2805 2801 2753 2825 2827
+ 473 489
+ 459 604
= 2829 2830
spec 1891 418 1892
spec 2831 2793 2832
subst 2800 2802 2754 2828 2833
+ 2724 2733
+ 424 2835
+ 2735 2744
+ 473 2837
= 2838 604
= 2837 1
+ 423 436
+ 420 2841
+ 418 2842
+ 425 2843
+ 462 536
+ 461 2845
+ 459 2846
+ 474 2847
= 2848 1
+ 425 2842
+ 418 2850
+ 474 2846
+ 459 2852
= 2853 489
= 2852 1
+ 425 2841
+ 420 2856
+ 474 2845
+ 461 2858
= 2859 511
+ 474 550
+ 462 606
= 2861 2862
spec 1929 423 1930
spec 2863 436 2864
refl 2857
law 2866
subst 2860 2856 2792 2865 2867
+ 474 511
+ 461 606
= 2869 2870
spec 1929 420 1930
spec 2871 2841 2872
subst 2855 2857 2793 2868 2873
refl 2851
law 2875
subst 2854 2850 2793 2874 2876
+ 474 489
+ 459 606
= 2878 2879
spec 1929 418 1930
spec 2880 2842 2881
subst 2849 2851 2794 2877 2882
+ 2219 2733
+ 425 2884
+ 2221 2744
+ 474 2886
= 2887 606
= 2886 1
+ 426 434
+ 423 2890
+ 420 2891
+ 418 2892
+ 427 2893
+ 464 534
+ 462 2895
+ 461 2896
+ 459 2897
+ 430 2898
= 2899 1
+ 427 2892
+ 418 2901
+ 430 2897
+ 459 2903
= 2904 489
= 2903 1
+ 427 2891
+ 420 2907
+ 430 2896
+ 461 2909
= 2910 511
= 2909 1
+ 427 2890
+ 423 2913
+ 430 2895
+ 462 2915
= 2916 550
+ 430 608
+ 464 690
= 2918 2919
spec 947 426 948
spec 2920 434 2921
refl 2914
law 2923
subst 2917 2913 436 2922 2924
+ 430 550
+ 462 690
= 2926 2927
spec 947 423 948
spec 2928 2890 2929
subst 2912 2914 2841 2925 2930
refl 2908
law 2932
subst 2911 2907 2841 2931 2933
+ 430 511
+ 461 690
= 2935 2936
spec 947 420 948
spec 2937 2891 2938
subst 2906 2908 2842 2934 2939
refl 2902
law 2941
subst 2905 2901 2842 2940 2942
+ 430 489
+ 459 690
= 2944 2945
spec 947 418 948
spec 2946 2892 2947
subst 2900 2902 2843 2943 2948
+ 430 2733
+ 427 2950
+ 475 2744
+ 430 2952
= 2953 690
= 2952 1
+ 430 2732
+ 418 2956
+ 475 2743
+ 459 2958
= 2959 489
= 2958 1
+ 430 2731
+ 420 2962
+ 475 2742
+ 461 2964
= 2965 511
= 2964 1
+ 430 2730
+ 423 2968
+ 475 2741
+ 462 2970
= 2971 550
= 2970 1
+ 430 2729
+ 426 2974
+ 475 2740
+ 464 2976
= 2977 608
= 2976 1
+ 430 2728
+ 428 2980
+ 475 2739
+ 465 2982
= 2983 692
+ 475 770
+ 466 944
= 2985 2986
spec 1020 429 1021
spec 2987 431 2988
refl 2981
law 2990
subst 2984 2980 433 2989 2991
+ 475 692
+ 465 944
= 2993 2994
spec 1020 428 1021
spec 2995 2728 2996
subst 2979 2981 434 2992 2997
refl 2975
law 2999
subst 2978 2974 434 2998 3000
+ 475 608
+ 464 944
= 3002 3003
spec 1020 426 1021
spec 3004 2729 3005
subst 2973 2975 2890 3001 3006
refl 2969
law 3008
subst 2972 2968 2890 3007 3009
+ 475 550
+ 462 944
= 3011 3012
spec 1020 423 1021
spec 3013 2730 3014
subst 2967 2969 2891 3010 3015
refl 2963
law 3017
subst 2966 2962 2891 3016 3018
+ 475 511
+ 461 944
= 3020 3021
spec 1020 420 1021
spec 3022 2731 3023
subst 2961 2963 2892 3019 3024
refl 2957
law 3026
subst 2960 2956 2892 3025 3027
+ 475 489
+ 459 944
= 3029 3030
spec 1020 418 1021
spec 3031 2732 3032
subst 2955 2957 2893 3028 3033
refl 2951
law 3035
subst 2954 2950 2893 3034 3036
+ 2221 1
+ 430 944
= 3038 3039
spec 1137 430 1138
spec 3040 2733 3041
subst 2889 2951 2894 3037 3042
subst 2889 2894 2843 2949 3043
refl 2885
law 3045
subst 2888 2884 2843 3044 3046
+ 2735 1
+ 474 3038
= 3048 3049
+ 1712 1
= 3051 1925
all 3052
spec 23 425 209
spec 3053 2219 3054
spec 3050 2733 3055
subst 2840 2885 2844 3047 3056
subst 2840 2844 2794 2883 3057
refl 2836
law 3059
subst 2839 2835 2794 3058 3060
+ 2736 1
+ 473 3048
= 3062 3063
spec 1942 2724 1943
spec 3064 2733 3065
subst 2791 2836 2795 3061 3066
subst 2791 2795 2754 2834 3067
refl 2787
law 3069
subst 2790 2786 2754 3068 3070
+ 2737 1
+ 472 3062
= 3072 3073
+ 1762 1
= 3075 2769
all 3076
spec 23 422 209
spec 3077 2725 3078
spec 3074 2733 3079
subst 2752 2787 2755 3071 3080
subst 2752 2755 442 2785 3081
refl 2748
law 3083
subst 2751 2747 442 3082 3084
+ 2738 1
+ 426 3072
= 3086 3087
+ 1786 1
+ 464 8
= 3089 3090
all 3091
spec 23 416 209
spec 3092 2726 3093
spec 3088 2733 3094
subst 2746 2748 443 3085 3095
+ 2727 333
+ 2738 395
= 3098 3086
= 395 1
+ 2276 1158
+ 466 160
+ 465 3102
+ 464 164
+ 462 3104
+ 461 3105
+ 459 3106
+ 3103 3107
= 3108 1
+ 426 2728
+ 423 3110
+ 420 3111
+ 418 3112
+ 428 3113
+ 464 2739
+ 462 3115
+ 461 3116
+ 459 3117
+ 465 3118
= 3119 1
+ 428 3112
+ 418 3121
+ 465 3117
+ 459 3123
= 3124 489
= 3123 1
+ 428 3111
+ 420 3127
+ 465 3116
+ 461 3129
= 3130 511
= 3129 1
+ 428 3110
+ 423 3133
+ 465 3115
+ 462 3135
= 3136 550
+ 465 608
= 3138 2415
spec 700 426 701
spec 3139 2728 3140
refl 3134
law 3142
subst 3137 3133 2730 3141 3143
spec 2399 3110 2400
subst 3132 3134 2731 3144 3145
refl 3128
law 3147
subst 3131 3127 2731 3146 3148
spec 2407 3111 2408
subst 3126 3128 2732 3149 3150
refl 3122
law 3152
subst 3125 3121 2732 3151 3153
+ 465 489
+ 459 692
= 3155 3156
spec 700 418 701
spec 3157 3112 3158
subst 3120 3122 2733 3154 3159
+ 2275 1158
+ 428 3161
+ 3102 3107
+ 465 3163
= 3164 692
= 3163 1
+ 426 431
+ 423 3167
+ 420 3168
+ 418 3169
+ 429 3170
+ 464 476
+ 462 3172
+ 461 3173
+ 459 3174
+ 466 3175
= 3176 1
+ 429 3169
+ 418 3178
+ 466 3174
+ 459 3180
= 3181 489
= 3180 1
+ 429 3168
+ 420 3184
+ 466 3173
+ 461 3186
= 3187 511
= 3186 1
+ 429 3167
+ 423 3190
+ 466 3172
+ 462 3192
= 3193 550
+ 466 608
+ 464 770
= 3195 3196
spec 778 426 779
spec 3197 431 3198
refl 3191
law 3200
subst 3194 3190 3110 3199 3201
+ 466 550
+ 462 770
= 3203 3204
spec 778 423 779
spec 3205 3167 3206
subst 3189 3191 3111 3202 3207
refl 3185
law 3209
subst 3188 3184 3111 3208 3210
+ 466 511
+ 461 770
= 3212 3213
spec 778 420 779
spec 3214 3168 3215
subst 3183 3185 3112 3211 3216
refl 3179
law 3218
subst 3182 3178 3112 3217 3219
+ 466 489
+ 459 770
= 3221 3222
spec 778 418 779
spec 3223 3169 3224
subst 3177 3179 3113 3220 3225
+ 164 1158
+ 429 3227
+ 160 3107
+ 466 3229
= 3230 770
= 3229 1
+ 164 1157
+ 418 3233
+ 160 3106
+ 459 3235
= 3236 489
= 3235 1
+ 164 1156
+ 420 3239
+ 160 3105
+ 461 3241
= 3242 511
= 3241 1
+ 164 1155
+ 423 3245
+ 160 3104
+ 462 3247
= 3248 550
= 3247 1
+ 164 178
+ 426 3251
+ 160 164
+ 464 3253
= 3254 608
spec 1825 178 1826
refl 3252
law 3257
subst 3255 3251 431 3256 3258
+ 160 608
+ 464 1079
= 3260 3261
spec 1838 426 1839
spec 3262 178 3263
subst 3250 3252 3167 3259 3264
refl 3246
law 3266
subst 3249 3245 3167 3265 3267
+ 160 550
+ 462 1079
= 3269 3270
spec 1838 423 1839
spec 3271 1155 3272
subst 3244 3246 3168 3268 3273
refl 3240
law 3275
subst 3243 3239 3168 3274 3276
+ 160 511
+ 461 1079
= 3278 3279
spec 1838 420 1839
spec 3280 1156 3281
subst 3238 3240 3169 3277 3282
refl 3234
law 3284
subst 3237 3233 3169 3283 3285
+ 160 489
+ 459 1079
= 3287 3288
spec 1838 418 1839
spec 3289 1157 3290
subst 3232 3234 3170 3286 3291
refl 3228
law 3293
subst 3231 3227 3170 3292 3294
+ 3102 1
+ 466 1079
= 3296 3297
+ 773 5
+ 3299 1
= 3300 774
all 3301
spec 23 429 209
spec 3302 164 3303
spec 3298 1158 3304
subst 3166 3228 3171 3295 3305
subst 3166 3171 3113 3226 3306
refl 3162
law 3308
subst 3165 3161 3113 3307 3309
+ 3103 1
+ 465 3296
= 3311 3312
spec 827 2275 828
spec 3313 1158 3314
subst 3109 3162 3114 3310 3315
subst 3109 3114 2733 3160 3316
+ 2276 332
+ 3103 394
= 3319 3311
= 394 1
+ 1158 0
add0 1158
law 3323
+ 1158 331
+ 3107 393
+ 3107 1
= 3326 3327
= 393 1
* 902 0
mul0 902
law 3331
= 393 1162
refl 331
law 3334
subst 3333 177 902 2126 3335
subst 3329 3330 0 3332 3336
refl 3325
law 3338
subst 3328 331 0 3337 3339
+ 1 393
= 394 3341
= 387 1
* 1158 51
* 3107 51
= 3345 1
* 418 51
* 1157 51
+ 3347 3348
* 459 51
* 3106 51
+ 3350 3351
= 3352 1
+ 418 3348
+ 459 3351
= 3355 489
= 3351 1
* 420 51
* 1156 51
+ 3358 3359
* 461 51
* 3105 51
+ 3361 3362
= 3363 1
+ 420 3359
+ 461 3362
= 3366 511
= 3362 1
* 423 51
* 1155 51
+ 3369 3370
* 462 51
* 3104 51
+ 3372 3373
= 3374 1
+ 423 3370
+ 462 3373
= 3377 550
= 3373 1
+ 1656 2162
* 464 51
+ 3381 1687
= 3382 1
+ 426 2162
+ 464 1687
= 3385 608
refl 3384
law 3387
subst 3386 2162 178 2170 3388
= 3382 2174
spec 53 426 209
refl 3380
law 3392
subst 3390 1656 426 3391 3393
subst 3383 3384 1155 3389 3394
* 3104 1
+ 1788 2183
= 3396 3397
* 839 1
* 612 1
+ 3400 56
= 3399 3401
all 3402
spec 77 426 209
spec 3403 178 3404
spec 3398 51 3405
subst 3379 3380 1155 3395 3406
refl 3376
law 3408
subst 3378 3370 1155 3407 3409
+ 1 3373
= 3374 3411
spec 53 423 209
refl 3371
law 3414
subst 3412 3369 423 3413 3415
subst 3375 3376 1156 3410 3416
* 3105 1
* 462 1
+ 3419 3396
= 3418 3420
* 854 1
* 553 1
+ 3423 56
= 3422 3424
all 3425
spec 77 423 209
spec 3426 1155 3427
spec 3421 51 3428
subst 3368 3371 1156 3417 3429
refl 3365
law 3431
subst 3367 3359 1156 3430 3432
+ 1 3362
= 3363 3434
spec 53 420 209
refl 3360
law 3437
subst 3435 3358 420 3436 3438
subst 3364 3365 1157 3433 3439
* 3106 1
* 461 1
+ 3442 3418
= 3441 3443
* 869 1
* 515 1
+ 3446 56
= 3445 3447
all 3448
spec 77 420 209
spec 3449 1156 3450
spec 3444 51 3451
subst 3357 3360 1157 3440 3452
refl 3354
law 3454
subst 3356 3348 1157 3453 3455
+ 1 3351
= 3352 3457
spec 53 418 209
refl 3349
law 3460
subst 3458 3347 418 3459 3461
subst 3353 3354 1158 3456 3462
* 3107 1
* 459 1
+ 3465 3441
= 3464 3466
* 884 1
* 493 1
+ 3469 56
= 3468 3470
all 3471
spec 77 418 209
spec 3472 1157 3473
spec 3467 51 3474
subst 3346 3349 1158 3463 3475
= 387 52
refl 330
law 3478
subst 3477 183 1158 1639 3479
subst 3343 3344 1158 3476 3480
refl 332
law 3482
subst 3342 330 1158 3481 3483
subst 3321 3325 3322 3340 3484
subst 3321 3322 1158 3324 3485
refl 3318
law 3487
subst 3320 332 1158 3486 3488
+ 1 394
= 395 3490
= 376 1
+ 0 2276
spec 3 2276 209
+ 0 328
+ 0 375
= 3496 2
= 375 1
* 2276 51
* 3103 51
= 3500 1
* 428 51
* 2275 51
+ 3502 3503
* 465 51
* 3102 51
+ 3505 3506
= 3507 1
+ 428 3503
+ 465 3506
= 3510 692
= 3506 1
* 429 51
+ 3513 1687
* 466 51
+ 3515 1690
= 3516 1
+ 429 1687
+ 466 1690
= 3519 770
refl 3518
law 3521
subst 3520 1687 164 1696 3522
= 3516 1700
spec 53 429 209
refl 3514
law 3526
subst 3524 3513 429 3525 3527
subst 3517 3518 2275 3523 3528
* 3102 1
* 466 1
+ 3531 197
= 3530 3532
* 3299 1
* 773 1
+ 3535 56
= 3534 3536
all 3537
spec 77 429 209
spec 3538 164 3539
spec 3533 51 3540
subst 3512 3514 2275 3529 3541
refl 3509
law 3543
subst 3511 3503 2275 3542 3544
+ 1 3506
= 3507 3546
spec 53 428 209
refl 3504
law 3549
subst 3547 3502 428 3548 3550
subst 3508 3509 2276 3545 3551
* 3103 1
* 465 1
+ 3554 3530
= 3553 3555
* 824 1
* 695 1
+ 3558 56
= 3557 3559
all 3560
spec 77 428 209
spec 3561 2275 3562
spec 3556 51 3563
subst 3501 3504 2276 3552 3564
= 375 52
refl 328
law 3567
subst 3566 316 2276 2325 3568
subst 3498 3499 2276 3565 3569
refl 3495
law 3571
subst 3497 328 2276 3570 3572
+ 1 375
= 376 3574
= 370 1
* 898 0
mul0 898
law 3578
= 370 1162
refl 327
law 3581
subst 3580 320 898 2264 3582
subst 3576 3577 0 3579 3583
refl 329
law 3585
subst 3575 327 0 3584 3586
subst 3492 3495 3493 3573 3587
subst 3492 3493 2276 3494 3588
refl 333
law 3590
subst 3491 329 2276 3589 3591
subst 3100 3318 3101 3489 3592
subst 3100 3101 2733 3317 3593
refl 3097
law 3595
subst 3099 333 2733 3594 3596
+ 1 395
= 396 3598
= 342 1
+ 424 430
+ 422 3601
+ 425 427
+ 416 3603
+ 3602 3604
+ 473 475
+ 472 3606
+ 474 430
+ 426 3608
+ 3607 3609
= 3610 1
+ 416 2725
+ 422 3612
+ 472 487
+ 426 548
= 3614 3615
spec 2773 416 2774
spec 3616 2725 3617
+ 3601 3604
+ 422 3619
+ 3606 3609
+ 472 3621
= 3622 548
= 3621 1
+ 416 2724
+ 424 3625
spec 1900 2724 1901
+ 430 3604
+ 424 3628
+ 475 3609
+ 473 3630
= 3631 604
= 3630 1
+ 430 3603
+ 416 3634
+ 475 3608
+ 426 3636
= 3637 487
= 3636 1
+ 425 2241
+ 475 430
+ 474 3641
= 3642 606
refl 3640
law 3644
subst 3643 2241 2219 2245 3645
spec 1014 427 1022
subst 3639 3640 2724 3646 3647
refl 3635
law 3649
subst 3638 3634 2724 3648 3650
spec 1047 3603 1048
subst 3633 3635 3625 3651 3652
refl 3629
law 3654
subst 3632 3628 3625 3653 3655
+ 3606 1
= 3657 1028
spec 1942 430 1943
spec 3658 3604 3659
subst 3624 3629 3626 3656 3660
subst 3624 3626 3612 3627 3661
refl 3620
law 3663
subst 3623 3619 3612 3662 3664
+ 3607 1
+ 472 3657
= 3666 3667
spec 3077 3601 3078
spec 3668 3604 3669
subst 3611 3620 3613 3665 3670
subst 3611 3613 2727 3618 3671
+ 3602 257
+ 3607 341
= 3674 3666
= 341 1
* 2578 165
* 2581 167
= 3678 1
* 2577 165
+ 1996 3680
* 2580 167
+ 1494 3682
= 3683 1
+ 416 3680
+ 426 3682
= 3686 487
= 3682 1
+ 2050 427
* 427 167
+ 3690 430
+ 1 430
= 3691 3692
refl 3689
law 3694
subst 3693 2050 425 2051 3695
spec 2605 165 2612
subst 3688 3689 3603 3696 3697
refl 3685
law 3699
subst 3687 3680 3603 3698 3700
+ 1 3682
= 3683 3702
refl 3681
law 3704
subst 3703 1996 416 1997 3705
subst 3684 3685 3604 3701 3706
spec 2626 165 2633
subst 3679 3681 3604 3707 3708
* 2578 256
* 2581 254
= 3711 2624
refl 3710
law 3713
subst 3712 256 165 2498 3714
= 341 273
refl 257
law 3717
subst 3716 200 2578 2707 3718
subst 3676 3710 3677 3715 3719
subst 3676 3677 3604 3709 3720
refl 3673
law 3722
subst 3675 257 3604 3721 3723
+ 1 341
= 342 3725
= 272 1
* 2435 167
* 2438 265
= 3729 1
* 2434 167
+ 1967 3731
* 1320 265
* 2437 265
+ 3733 3734
= 3735 1
+ 422 3731
+ 472 3734
= 3738 548
= 3734 1
+ 2081 430
* 1548 265
+ 3742 475
= 3743 2242
refl 3741
law 3745
subst 3744 2081 424 2082 3746
spec 2461 167 2469
subst 3740 3741 3601 3747 3748
refl 3737
law 3750
subst 3739 3731 3601 3749 3751
+ 1 3734
= 3735 3753
refl 3732
law 3755
subst 3754 1967 422 1968 3756
subst 3736 3737 3602 3752 3757
spec 2483 167 2491
subst 3730 3732 3602 3758 3759
* 2435 254
* 2438 266
= 3762 2481
refl 3761
law 3764
subst 3763 254 167 2640 3765
= 272 275
refl 255
law 3768
subst 3767 195 2435 2565 3769
subst 3727 3761 3728 3766 3770
subst 3727 3728 3602 3760 3771
refl 258
law 3773
subst 3726 255 3602 3772 3774
subst 3600 3673 3605 3724 3775
subst 3600 3605 2727 3672 3776
refl 335
law 3778
subst 3599 258 2727 3777 3779
subst 397 3097 2734 3597 3780
subst 397 2734 443 3096 3781
subst 397 443 398 2723 3782
subst 397 398 336 414 3783
mp 337 366 3784
intro 3785
+ 52 405
+ 403 3787
+ 387 1162
+ 376 3789
= 3788 3790
= 1 392
subst 3792 177 183 209 2124
+ 1162 402
+ 387 405
+ 3794 3795
+ 370 52
+ 3797 3795
= 3796 3798
= 1 374
subst 3800 316 320 209 2323
+ 327 321
+ 330 324
+ 3802 3803
refl 3804
law 3805
subst 3799 320 316 3801 3806
subst 3791 183 177 3793 3807
mp 334 3786 3808
mp 262 312 3809
mp 201 253 3810
intro 3811
mp 251 252 3812
intro 3813
mp 239 209 3814
intro 3815
gen 3816
mp 186 209 3817
intro 3818
dne 3819
mp 224 209 3820
intro 3821
gen 3822
mp 189 209 3823
intro 3824
dne 3825
intro 3826
mp 208 209 3827
intro 3828
+ 5 0
+ 1 0
= 3830 3831
* 158 0
+ 3833 210
+ 0 3834
+ 178 3835
* 165 0
+ 3837 192
+ 0 3838
+ 125 3839
= 3836 3840
imp 3841 86
all 3842
imp 3843 86
spec 237 0 209
* 160 0
+ 3846 3833
+ 0 3847
+ 125 3848
+ 3833 3846
+ 0 3850
+ 17 3851
= 3849 3852
spec 3842 0 209
+ 125 0
* 3855 51
+ 17 0
* 3857 0
+ 3856 3858
* 3857 51
* 3855 0
+ 3860 3861
= 3859 3862
+ 3849 3862
+ 3852 3862
= 3864 3865
+ 3833 3837
+ 0 3867
+ 178 3868
+ 3869 1
+ 3837 3833
+ 0 3871
+ 125 3872
+ 3873 1
= 3870 3874
= 3869 3873
imp 3875 3876
* 167 0
+ 3837 3878
+ 0 3879
+ 164 3880
+ 3881 1
= 3882 8
= 3881 5
imp 3883 3884
all 3885
spec 40 3849 209
spec 3886 3852 3887
spec 3877 3862 3888
mp 3866 3889 209
intro 3890
+ 178 0
* 3892 0
+ 3856 3893
+ 3869 3894
= 3895 1
+ 3852 3859
+ 3873 3894
= 3874 3898
* 3892 51
+ 3900 3861
= 1 3901
refl 3859
law 3903
subst 3902 3859 3862 209 3904
refl 3865
law 3906
subst 3899 3862 3859 3905 3907
+ 17 125
+ 3873 3901
= 1 3910
= 3910 1
+ 17 3859
+ 125 3901
= 3914 126
= 3901 1
add0 125
law 3917
+ 125 3858
+ 178 3861
= 3920 2514
= 3861 1
* 17 0
mul0 17
law 3924
= 3861 1162
add0 17
law 3927
refl 3858
law 3929
subst 3926 3857 17 3928 3930
subst 3922 3923 0 3925 3931
refl 3919
law 3933
subst 3921 3858 0 3932 3934
+ 1 3861
= 3901 3936
= 3900 1
* 125 51
spec 53 125 209
= 3900 52
refl 3856
law 3942
subst 3941 3855 125 3918 3943
subst 3938 3939 125 3940 3944
subst 3937 3856 125 3945 3904
subst 3916 3919 3855 3935 3946
subst 3916 3855 125 3918 3947
refl 3913
law 3949
subst 3915 3859 125 3948 3950
+ 1 3901
= 3910 3952
= 3873 1
= 3873 126
= 3872 1
+ 0 0
add0 0
law 3958
= 3872 2
= 3871 1
+ 0 3846
+ 0 3833
= 3963 2
mul0 160
law 3965
refl 3962
law 3967
subst 3964 3846 0 3966 3968
+ 1 3833
= 3871 3970
mul0 158
law 3972
refl 3850
law 3974
subst 3971 3833 0 3973 3975
subst 3961 3962 3957 3969 3976
subst 3961 3957 0 3959 3977
refl 3851
law 3979
subst 3960 3850 0 3978 3980
subst 3956 3957 0 3959 3981
refl 3852
law 3983
subst 3955 3851 0 3982 3984
subst 3954 3857 17 3928 3985
refl 3897
law 3987
subst 3953 3852 17 3986 3988
subst 3912 3913 3909 3951 3989
subst 3911 3897 3909 3990 3988
+ 125 17
spec 2516 17 2517
+ 125 3862
+ 178 3894
= 3995 2514
= 3894 1
+ 17 3861
+ 125 3893
= 3999 126
= 3893 1
* 125 0
mul0 125
law 4003
= 3893 1162
refl 3861
law 4006
subst 4005 3855 125 3918 4007
subst 4001 4002 0 4004 4008
refl 3998
law 4010
subst 4000 3861 0 4009 4011
+ 1 3893
= 3894 4013
= 3856 1
* 17 51
spec 53 17 209
= 3856 52
refl 3860
law 4019
subst 4018 3857 17 3928 4020
subst 4015 4016 17 4017 4021
refl 3862
law 4023
subst 4014 3860 17 4022 4024
subst 3997 3998 3857 4012 4025
subst 3997 3857 17 3928 4026
refl 3994
law 4028
subst 3996 3862 17 4027 4029
+ 1 3894
= 3895 4031
= 3869 1
= 3869 2514
= 3868 1
= 3868 2
= 3867 1
+ 0 3837
= 4038 2
refl 3963
law 4040
subst 4039 3833 0 3973 4041
+ 1 3837
= 3867 4043
refl 3847
law 4045
subst 4044 3846 0 3966 4046
subst 4037 3963 3957 4042 4047
subst 4037 3957 0 3959 4048
refl 3848
law 4050
subst 4036 3847 0 4049 4051
subst 4035 3957 0 3959 4052
refl 3849
law 4054
subst 4034 3848 0 4053 4055
subst 4033 3855 125 3918 4056
refl 3864
law 4058
subst 4032 3849 125 4057 4059
subst 3896 3994 3992 4030 4060
subst 3896 3992 3909 3993 4061
subst 3896 3909 3897 3991 4062
subst 3896 3897 3865 3908 4063
mp 3866 3891 4064
intro 4065
+ 52 3861
+ 3856 1162
= 4067 4068
= 1 3892
refl 3855
law 4071
subst 4070 3855 3857 209 4072
+ 3860 3858
refl 4074
law 4075
subst 4069 3857 3855 4073 4076
mp 3863 4066 4077
mp 3853 3854 4078
intro 4079
mp 3844 3845 4080
intro 4081
mp 239 209 4082
intro 4083
gen 4084
mp 186 209 4085
intro 4086
dne 4087
mp 224 209 4088
intro 4089
gen 4090
mp 189 209 4091
intro 4092
dne 4093
intro 4094
intro 4095
mp 162 209 209
mp 3832 4096 4097
mp 208 209 4098
intro 4099
mp 163 3829 4100
intro 4101
dne 4102
intro 4103
intro 4104
gen 4105
gen 4106
gen 4107
gen 4108
gen 4109
gen 4110
gen 4111
gen 4112
intro 4113
= 2514 125
imp 4115 86
all 4116
imp 4117 86
imp 4118 86
= 126 178
imp 4120 86
all 4121
imp 4122 86
= 17 125
imp 4124 86
+ 145 144
+ 148 147
= 4126 4127
spec 111 1 209
mp 105 4129 209
+ 178 106
= 4131 164
* 125 106
* 17 178
* 125 178
+ 4134 4135
+ 4133 4136
+ 131 4136
= 4137 4138
= 4133 131
* 178 106
= 4141 4133
= 178 125
imp 4142 4143
* 164 106
= 4145 132
= 164 5
imp 4146 4147
all 4148
spec 140 125 209
spec 4149 17 4150
spec 4144 1 4151
* 178 6
+ 4153 1
* 125 6
+ 4155 1
= 4154 4156
= 4153 4155
imp 4157 4158
* 164 95
+ 4160 1
= 4161 8
= 4160 5
imp 4162 4163
all 4164
spec 40 4133 209
spec 4165 131 4166
spec 4159 4136 4167
mp 4139 4168 209
mp 4140 4152 4169
intro 4170
* 125 164
* 178 164
+ 4172 4173
+ 4153 4174
= 4175 1
* 125 4131
+ 4134 4177
+ 164 6
* 178 4179
+ 4172 4180
= 4181 1
* 17 4131
+ 4135 4183
* 125 4179
+ 4173 4185
= 4186 1
+ 17 4136
+ 145 4188
+ 4155 4174
= 1 4190
= 4190 1
+ 145 17
+ 4193 4136
+ 144 125
+ 4195 1
+ 144 126
= 4196 4197
+ 4134 5
+ 4199 1
+ 4134 8
= 4200 4201
all 4202
spec 23 145 209
spec 4203 17 4204
spec 4198 4136 4205
+ 1 4174
= 4190 4207
= 4155 1
+ 51 1
* 17 4210
+ 51 5
* 125 4212
= 4213 1
+ 17 145
spec 2658 145 2659
+ 4016 67
+ 3939 1498
= 4218 1
+ 17 67
+ 125 1498
= 4221 126
= 2603 147
spec 63 17 209
spec 4223 1 4224
refl 4220
law 4226
subst 4222 67 145 4225 4227
+ 1 1498
= 4218 4229
refl 4217
law 4231
subst 4230 4016 17 4017 4232
subst 4219 4220 4215 4228 4233
* 125 4210
+ 3939 2603
= 4235 4236
* 178 8
* 178 5
+ 4239 2459
= 4238 4240
all 4241
spec 71 17 209
spec 4242 51 4243
spec 4237 1 4244
subst 4214 4217 4215 4234 4245
subst 4214 4215 4193 4216 4246
= 4155 2603
= 6 1
+ 1 51
spec 15 1 209
spec 14 51 4251
+ 5 51
= 1 4253
= 4253 1
s 3831
s 3830
= 4257 106
add0 1
law 4259
refl 4256
law 4261
subst 4258 3831 1 4260 4262
addS 1 0
law 4264
subst 4255 4256 106 4263 4265
refl 4250
law 4267
subst 4254 4250 106 4266 4268
subst 4249 4250 4210 4252 4269
refl 131
law 4271
subst 4248 106 4210 4270 4272
subst 4209 4211 4193 4247 4273
refl 4138
law 4275
subst 4208 131 4193 4274 4276
subst 4192 4194 4189 4206 4277
subst 4191 4138 4189 4278 4276
+ 17 4134
+ 145 4280
+ 4135 4281
+ 125 4172
+ 144 4283
+ 4173 4284
= 4285 1
+ 4135 4280
+ 145 4287
+ 4173 4283
+ 144 4289
+ 144 1
= 4290 4291
= 4289 1
+ 4135 4134
+ 17 4294
+ 4173 4172
+ 125 4296
= 4297 126
+ 4173 1
+ 1 4173
= 4299 4300
spec 15 4135 209
spec 4301 4134 4302
refl 4295
law 4304
subst 4298 4294 4136 4303 4305
+ 4173 126
+ 125 4299
= 4307 4308
* 164 160
+ 4310 8
+ 4310 1
+ 5 4312
= 4311 4313
all 4314
spec 34 4135 209
spec 4315 17 4316
spec 4309 4134 4317
subst 4293 4295 4188 4306 4318
refl 4288
law 4320
subst 4292 4287 4188 4319 4321
+ 4173 4291
+ 144 4299
= 4323 4324
spec 4315 145 4316
spec 4325 4280 4326
subst 4286 4288 4189 4322 4327
= 4186 4299
= 4185 1
+ 51 2515
* 17 4331
+ 5 164
+ 51 4333
* 125 4334
= 4335 1
+ 145 4134
+ 17 4337
+ 125 4291
= 4339 4197
spec 2670 145 2671
spec 4340 4134 4341
* 17 2515
+ 4016 4343
* 125 4333
+ 3939 4345
= 4346 1
+ 17 4343
+ 125 4345
= 4349 126
= 4345 1
+ 67 4134
+ 1498 4172
+ 1 4172
= 4353 4354
refl 4352
law 4356
subst 4355 67 145 4225 4357
* 125 8
+ 1498 2603
= 4359 4360
spec 4242 1 4243
spec 4361 178 4362
subst 4351 4352 4337 4358 4363
refl 4348
law 4365
subst 4350 4343 4337 4364 4366
+ 1 4345
= 4346 4368
refl 4344
law 4370
subst 4369 4016 17 4017 4371
subst 4347 4348 4338 4367 4372
spec 4237 2515 4244
subst 4336 4344 4338 4373 4374
subst 4336 4338 4281 4342 4375
= 4185 2603
= 4179 1
+ 178 4210
+ 164 4212
= 4380 1
+ 51 2514
+ 164 5
+ 51 4383
= 4384 4210
spec 1192 1 1193
refl 4382
law 4387
subst 4385 2514 2515 4386 4388
+ 164 4210
+ 51 1075
= 4390 4391
spec 1082 51 1083
spec 4392 1 4393
subst 4381 4382 4331 4389 4394
= 4179 1075
refl 4131
law 4397
subst 4396 106 4210 4270 4398
subst 4378 4379 4331 4395 4399
refl 4183
law 4401
subst 4377 4131 4331 4400 4402
subst 4330 4332 4281 4376 4403
refl 4184
law 4405
subst 4329 4183 4281 4404 4406
subst 4187 4282 4189 4328 4407
subst 4187 4189 4138 4279 4408
+ 4172 2459
+ 4173 2603
= 4410 4411
= 1 4179
subst 4413 4131 164 209 4398
subst 4412 164 4131 4414 209
subst 4182 4184 4138 4409 4415
+ 125 4135
+ 4134 4417
+ 147 4418
= 1 4181
+ 147 4417
+ 4134 4421
* 5 178
+ 4423 1
+ 4172 4424
+ 4172 1
+ 4423 4426
= 4425 4427
* 178 160
+ 4429 8
+ 4429 1
+ 5 4431
= 4430 4432
all 4433
spec 34 4134 209
spec 4434 147 4435
spec 4428 4417 4436
= 4181 4426
= 4180 1
* 125 4331
* 178 4334
= 4441 1
+ 147 4135
+ 125 4443
+ 178 4424
+ 4423 2514
= 4445 4446
spec 2528 147 2529
spec 4447 4135 4448
* 125 2515
+ 3939 4450
* 178 4333
+ 2162 4452
= 4453 1
+ 125 4450
+ 178 4452
= 4456 2514
= 4452 1
+ 2603 4135
+ 4239 4173
= 4460 4300
* 1 178
= 2459 4462
spec 63 125 209
spec 4463 1 4464
refl 4459
law 4466
subst 4461 2603 147 4465 4467
* 164 8
* 164 5
+ 4470 2183
= 4469 4471
all 4472
spec 71 125 209
spec 4473 1 4474
spec 4241 178 4475
subst 4458 4459 4443 4468 4476
refl 4455
law 4478
subst 4457 4450 4443 4477 4479
+ 1 4452
= 4453 4481
refl 4451
law 4483
subst 4482 3939 125 3940 4484
subst 4454 4455 4444 4480 4485
* 178 4210
+ 2162 2459
= 4487 4488
spec 4473 51 4474
spec 4489 2515 4490
subst 4442 4451 4444 4486 4491
subst 4442 4444 4421 4449 4492
= 4180 2459
refl 4177
law 4495
subst 4494 4131 4331 4400 4496
subst 4439 4440 4421 4493 4497
refl 4178
law 4499
subst 4438 4177 4421 4498 4500
subst 4182 4422 4419 4437 4501
subst 4420 4178 4419 4502 4500
+ 147 125
+ 4504 4136
+ 4423 178
+ 4506 4174
= 4507 1
+ 125 4136
+ 147 4509
+ 178 4174
+ 4423 4511
= 4512 4424
+ 178 4426
+ 4172 2514
= 4514 4515
spec 2528 4134 2529
spec 4516 4135 4517
refl 4510
law 4519
subst 4513 4509 4418 4518 4520
+ 4506 1
= 4522 4446
* 17 164
+ 4524 5
+ 4525 1
+ 4524 8
= 4526 4527
all 4528
spec 23 147 209
spec 4529 125 4530
spec 4523 4136 4531
subst 4508 4510 4419 4521 4532
= 4175 4207
= 4153 1
* 178 4212
= 4536 1
+ 125 147
spec 2516 147 2517
+ 2162 4239
= 4540 1
+ 125 2603
+ 178 4239
= 4543 2514
refl 4542
law 4545
subst 4544 2603 147 4465 4546
+ 1 4239
= 4540 4548
refl 4236
law 4550
subst 4549 3939 125 3940 4551
subst 4541 4542 4538 4547 4552
spec 4489 1 4490
subst 4537 4236 4538 4553 4554
subst 4537 4538 4504 4539 4555
= 4153 2459
refl 4133
law 4558
subst 4557 106 4210 4270 4559
subst 4535 4235 4504 4556 4560
refl 4137
law 4562
subst 4534 4133 4504 4561 4563
subst 4176 4505 4419 4533 4564
subst 4176 4419 4178 4503 4565
subst 4176 4178 4138 4416 4566
mp 4139 4171 4567
intro 4568
= 1075 160
= 1 6
= 1 17
refl 5
law 4573
subst 4572 5 106 209 4574
refl 106
law 4576
subst 4571 106 5 4575 4577
subst 4570 5 106 4578 209
mp 4132 4569 4579
mp 142 209 4580
intro 4581
gen 4582
mp 109 4130 4583
intro 4584
dne 4585
intro 4586
= 125 178
= 178 1
= 178 2514
= 1 5
refl 1
law 4592
subst 4591 1 0 209 4593
subst 4070 3855 125 3918 4072
subst 4590 0 1 4594 4595
subst 4589 126 178 209 4596
mp 4588 209 4597
intro 4598
mp 105 4587 4599
mp 37 209 4600
intro 4601
gen 4602
mp 4122 209 4603
intro 4604
dne 4605
intro 4606
+ 144 4134
= 4608 1
+ 4134 144
= 4610 1
* 17 125
+ 4612 4423
= 1 4613
+ 4612 1
+ 1 4612
= 4615 4616
spec 15 148 209
spec 4617 147 4618
refl 4127
law 4620
subst 4614 4127 149 4619 4621
subst 4611 149 4127 4622 209
= 1 4610
+ 4134 1
+ 1 4134
= 4625 4626
spec 15 144 209
spec 4627 145 4628
refl 146
law 4630
subst 4624 146 4126 4629 4631
subst 4609 146 4127 4623 4632
mp 4128 4607 4633
intro 4634
= 1 125
refl 17
law 4637
subst 4636 17 125 209 4638
mp 142 209 4639
intro 4640
mp 4125 4635 4641
intro 4642
= 1075 5
imp 4644 86
all 4645
imp 4646 86
imp 4647 86
= 8 164
imp 4649 86
all 4650
imp 4651 86
imp 4648 4652
spec 119 125 209
spec 4653 17 4654
mp 4119 4655 209
mp 4123 4643 4656
mp 151 209 4657
intro 4658
+ 164 106
= 4660 178
+ 4172 4524
+ 131 4662
+ 4133 4662
= 4663 4664
= 131 4133
= 4133 4141
imp 4667 4588
= 4141 132
= 178 5
imp 4669 4670
all 4671
spec 140 17 209
spec 4672 125 4673
spec 4668 1 4674
= 4156 4154
= 4155 4153
imp 4676 4677
* 178 95
+ 4679 1
= 4680 8
= 4679 5
imp 4681 4682
all 4683
spec 40 131 209
spec 4684 4133 4685
spec 4678 4662 4686
mp 4665 4687 209
mp 4666 4675 4688
subst 4636 17 125 4689 4638
intro 4690
* 125 160
+ 4429 4692
+ 4155 4693
= 4694 1
* 17 4660
+ 4172 4696
+ 160 6
* 125 4698
+ 4429 4699
= 4700 1
* 125 4660
+ 4524 4702
* 178 4698
+ 4692 4704
= 4705 1
+ 4524 4283
+ 147 4707
+ 4153 4693
= 1 4709
= 4709 1
+ 4524 4172
+ 4504 4712
+ 4692 4429
+ 4506 4714
= 4715 1
+ 125 4712
+ 147 4717
+ 178 4714
+ 4423 4719
= 4720 4424
+ 4692 1
+ 178 4722
+ 4692 2514
= 4723 4724
spec 2528 4524 2529
spec 4725 4172 4726
refl 4718
law 4728
subst 4721 4717 4707 4727 4729
spec 4523 4712 4531
subst 4716 4718 4708 4730 4731
+ 4504 4662
+ 4506 4693
= 4734 4522
+ 1 4429
= 4431 4736
spec 15 4172 209
spec 4737 4524 4738
refl 4733
law 4740
subst 4735 4662 4712 4739 4741
+ 1 4693
= 4709 4743
refl 4664
law 4745
subst 4744 4133 4504 4561 4746
subst 4711 4733 4713 4742 4747
subst 4711 4713 4708 4732 4748
subst 4710 4664 4708 4749 4746
+ 147 4283
+ 4524 4751
+ 4692 4424
+ 4423 4722
= 4753 4754
* 178 158
+ 4756 8
+ 4756 1
+ 5 4758
= 4757 4759
all 4760
spec 34 4524 209
spec 4761 147 4762
spec 4755 4283 4763
= 4705 4722
= 4704 1
+ 51 1191
* 125 4767
+ 5 160
+ 51 4769
* 178 4770
= 4771 1
+ 147 4172
+ 125 4773
spec 4447 4172 4448
* 125 1191
+ 3939 4776
* 178 4769
+ 2162 4778
= 4779 1
+ 125 4776
+ 178 4778
= 4782 2514
= 4778 1
+ 2603 4172
+ 4239 4429
= 4786 4736
refl 4785
law 4788
subst 4787 2603 147 4465 4789
spec 4241 164 4475
subst 4784 4785 4773 4790 4791
refl 4781
law 4793
subst 4783 4776 4773 4792 4794
+ 1 4778
= 4779 4796
refl 4777
law 4798
subst 4797 3939 125 3940 4799
subst 4780 4781 4774 4795 4800
spec 4489 1191 4490
subst 4772 4777 4774 4801 4802
subst 4772 4774 4751 4775 4803
= 4704 2459
= 4698 1
+ 160 4212
= 4807 1
+ 160 5
+ 51 4809
= 4810 4210
spec 1825 1 1826
refl 4391
law 4813
subst 4811 1075 1191 4812 4814
+ 160 4210
+ 51 1079
= 4816 4817
spec 1838 51 1839
spec 4818 1 4819
subst 4808 4391 4767 4815 4820
= 4698 1079
refl 4660
law 4823
subst 4822 106 4210 4270 4824
subst 4806 4390 4767 4821 4825
refl 4702
law 4827
subst 4805 4660 4767 4826 4828
subst 4766 4768 4751 4804 4829
refl 4703
law 4831
subst 4765 4702 4751 4830 4832
subst 4706 4752 4708 4764 4833
subst 4706 4708 4664 4750 4834
+ 4429 2603
+ 4692 2459
= 4836 4837
= 1 4698
subst 4839 4660 178 209 4824
subst 4838 178 4660 4840 209
subst 4701 4703 4664 4835 4841
+ 17 4712
+ 145 4843
= 1 4700
+ 17 4524
+ 145 4846
+ 4172 4847
+ 125 4692
+ 144 4849
+ 4429 4850
= 4851 1
+ 4172 4846
+ 145 4853
+ 4429 4849
+ 144 4855
= 4856 4291
= 4855 1
+ 17 4662
+ 125 4693
= 4860 126
refl 4859
law 4862
subst 4861 4662 4712 4739 4863
+ 4429 126
+ 125 4431
= 4865 4866
* 164 158
+ 4868 8
+ 4868 1
+ 5 4870
= 4869 4871
all 4872
spec 34 4172 209
spec 4873 17 4874
spec 4867 4524 4875
subst 4858 4859 4843 4864 4876
refl 4854
law 4878
subst 4857 4853 4843 4877 4879
+ 4429 4291
+ 144 4431
= 4881 4882
spec 4873 145 4874
spec 4883 4846 4884
subst 4852 4854 4844 4880 4885
= 4700 4431
= 4699 1
* 17 4767
* 125 4770
= 4890 1
+ 145 4524
+ 17 4892
spec 4340 4524 4341
* 17 1191
+ 4016 4895
* 125 4769
+ 3939 4897
= 4898 1
+ 17 4895
+ 125 4897
= 4901 126
= 4897 1
+ 67 4524
+ 1498 4692
+ 1 4692
= 4905 4906
refl 4904
law 4908
subst 4907 67 145 4225 4909
spec 4361 164 4362
subst 4903 4904 4892 4910 4911
refl 4900
law 4913
subst 4902 4895 4892 4912 4914
+ 1 4897
= 4898 4916
refl 4896
law 4918
subst 4917 4016 17 4017 4919
subst 4899 4900 4893 4915 4920
spec 4237 1191 4244
subst 4891 4896 4893 4921 4922
subst 4891 4893 4847 4894 4923
= 4699 2603
refl 4696
law 4926
subst 4925 4660 4767 4826 4927
subst 4888 4889 4847 4924 4928
refl 4697
law 4930
subst 4887 4696 4847 4929 4931
subst 4701 4848 4844 4886 4932
subst 4845 4697 4844 4933 4931
+ 4193 4712
spec 4198 4712 4205
+ 4193 4662
+ 4195 4693
= 4938 4196
refl 4937
law 4940
subst 4939 4662 4712 4739 4941
= 4694 4743
refl 4663
law 4944
subst 4943 131 4193 4274 4945
subst 4695 4937 4935 4942 4946
subst 4695 4935 4844 4936 4947
subst 4695 4844 4697 4934 4948
subst 4695 4697 4664 4842 4949
mp 4665 4691 4950
intro 4951
= 1079 164
subst 4953 5 106 4578 209
mp 4661 4952 4954
mp 142 209 4955
intro 4956
gen 4957
mp 109 4130 4958
intro 4959
dne 4960
intro 4961
= 164 1
= 164 1075
+ 164 0
= 1 4965
add0 178
law 4967
refl 3892
law 4969
subst 4966 3892 178 4968 4970
subst 4964 0 1 4594 4971
subst 4963 2514 125 209 4972
mp 4143 209 4973
intro 4974
mp 105 4962 4975
mp 37 209 4976
intro 4977
gen 4978
mp 4117 209 4979
intro 4980
dne 4981
mp 151 209 4982
intro 4983
mp 4119 4659 4984
intro 4985
dne 4986
intro 4987
intro 4988
gen 4989
gen 4990
gen 4991
gen 4992
mp 157 4114 4993
intro 4994
imp 130 86
= 132 131
= 25 125
imp 4998 86
all 4999
imp 5000 86
imp 4666 4124
imp 4123 5002
= 2514 17
imp 5004 86
all 5005
imp 5006 86
= 4133 132
= 125 5
imp 5008 5009
imp 5007 5010
all 5011
spec 137 5 209
spec 5012 17 5013
spec 5003 1 5014
= 2514 5
imp 5016 86
all 5017
imp 5018 86
imp 5019 86
= 8 178
imp 5021 86
all 5022
imp 5023 86
imp 5020 5024
spec 119 17 209
spec 5025 5 5026
mp 4996 5027 209
mp 5001 5015 5028
= 1 4155
subst 5030 131 132 209 4272
mp 4997 5029 5031
subst 4572 5 17 5032 4574
mp 37 209 5033
intro 5034
imp 4140 142
imp 4118 5036
= 1075 17
imp 5038 86
all 5039
imp 5040 86
imp 5041 4671
all 5042
spec 137 17 209
spec 5043 5 5044
spec 5037 1 5045
mp 130 5046 209
mp 133 5047 209
mp 37 209 5048
intro 5049
mp 4996 5035 5050
intro 5051
dne 5052
intro 5053
gen 5054
gen 5055
gen 5056
mp 141 4995 5057
intro 5058
* 1 6
= 5060 0
subst 4589 126 17 209 4596
intro 5062
+ 61 1
= 5064 0
+ 148 1
= 5066 0
imp 5067 104
spec 123 61 209
spec 5068 1 5069
+ 148 5
= 5071 1
* 5 95
= 1 5073
mulS 1 5
law 5075
refl 5060
law 5077
subst 5074 5060 5064 5076 5078
subst 5072 5060 0 209 5079
mp 5065 5070 5080
mp 104 5063 5081
intro 5082
+ 4155 5060
+ 4155 0
= 5084 5085
+ 1 5073
= 5087 3831
= 5073 0
imp 5088 5089
s 125
* 17 5091
+ 1 5092
= 5093 13
= 5092 5
imp 5094 5095
all 5096
spec 46 5060 209
spec 5097 0 5098
spec 5090 4155 5099
+ 4679 5073
= 5101 1
* 126 6
+ 178 5
* 5104 95
= 5105 1
* 17 6
* 125 95
= 5108 1
+ 4679 0
= 1 5110
add0 4155
law 5112
refl 5085
law 5114
subst 5111 5085 4155 5113 5115
= 1 4679
refl 4155
law 5118
subst 5117 4155 5107 209 5119
subst 5109 4155 5085 5116 5120
* 1 95
= 5105 5122
refl 5103
law 5124
subst 5123 126 17 209 5125
subst 5106 5107 5085 5121 5126
+ 61 4195
+ 1 5128
= 1 5105
* 2657 4212
+ 5 178
+ 51 17
* 5132 5133
= 5134 1
+ 1 61
+ 5136 4195
+ 5 148
+ 5138 1
+ 5 5066
= 5139 5140
spec 23 1 209
spec 22 61 5142
spec 5141 4195 5143
* 1 4212
+ 5145 4213
* 5 5133
* 178 5133
+ 5147 5148
= 5149 1
+ 5136 4213
+ 5138 5148
= 5152 5139
= 5148 1
+ 125 144
spec 2516 144 2517
* 178 17
+ 2162 5157
= 5158 1
+ 178 5157
= 5160 2514
spec 4463 5 4464
refl 4221
law 5163
subst 5161 1498 144 5162 5164
+ 1 5157
= 5158 5166
refl 4218
law 5168
subst 5167 3939 125 3940 5169
subst 5159 4221 5155 5165 5170
spec 4489 5 4490
subst 5154 4218 5155 5171 5172
subst 5154 5155 4195 5156 5173
refl 5151
law 5175
subst 5153 4213 4195 5174 5176
+ 1 5148
= 5149 5178
= 5147 1
+ 52 61
* 5 51
+ 5182 148
+ 1 148
= 5183 5184
spec 53 1 209
refl 5181
law 5187
subst 5185 52 1 5186 5188
* 5 4210
+ 5182 56
= 5190 5191
spec 71 1 209
spec 70 51 5193
spec 5192 5 5194
subst 5180 5181 5136 5189 5195
refl 5146
law 5197
subst 5179 5145 5136 5196 5198
subst 5150 5151 5137 5177 5199
* 5132 1
+ 56 2459
= 5201 5202
spec 77 1 209
spec 76 125 5204
spec 5203 4212 5205
subst 5135 5146 5137 5200 5206
subst 5135 5137 5129 5144 5207
* 2657 6
* 5132 95
= 5210 5201
= 95 1
= 25 42
spec 15 5 209
spec 5213 51 5214
+ 17 51
= 1 5216
= 5216 1
s 3857
= 5219 106
add0 5
law 5221
refl 4257
law 5223
subst 5220 3830 5 5222 5224
addS 5 0
law 5226
subst 5218 4257 6 5225 5227
refl 4253
law 5229
subst 5217 4253 6 5228 5230
subst 5212 4253 4212 5215 5231
refl 5209
law 5233
subst 5211 6 4212 5232 5234
spec 2516 1 2517
subst 5123 126 2657 5236 5125
subst 5106 5209 5131 5235 5237
subst 5106 5131 5129 5208 5238
subst 5130 5103 5129 5239 5125
+ 4195 5136
+ 4134 178
+ 5242 5138
= 5243 1
+ 61 125
+ 1 5245
+ 144 5246
+ 148 178
+ 5 5248
+ 4134 5249
= 5250 1
+ 144 5245
+ 1 5252
+ 4134 5248
+ 5 5254
= 5255 8
+ 4134 5066
+ 148 4625
= 5257 5258
+ 4172 8
+ 5 4426
= 5260 5261
all 5262
spec 34 144 209
spec 5263 61 5264
spec 5259 125 5265
refl 5253
law 5267
subst 5256 5252 5128 5266 5268
+ 5 4625
= 4201 5270
spec 5263 1 5264
spec 5271 5245 5272
subst 5251 5253 5129 5269 5273
+ 125 5136
+ 144 5275
+ 178 5138
+ 4134 5277
= 5278 4625
= 5277 1
+ 125 61
+ 1 5281
+ 178 148
+ 5 5283
= 5284 8
spec 2516 61 2517
refl 5282
law 5287
subst 5285 5281 5245 5286 5288
spec 2528 1 2529
spec 2669 61 5290
subst 5280 5282 5246 5289 5291
refl 5276
law 5293
subst 5279 5275 5246 5292 5294
+ 5242 1
+ 4134 2514
= 5296 5297
+ 4172 5
+ 5299 1
= 5300 5260
all 5301
spec 23 144 209
spec 5302 125 5303
spec 5298 5136 5304
subst 5244 5276 5247 5295 5305
subst 5244 5247 5129 5274 5306
+ 4195 5060
+ 5242 5073
= 5309 5296
= 5073 1
= 5073 56
subst 5312 6 4212 5232 5078
subst 5311 5145 5136 5196 5313
refl 5308
law 5315
subst 5310 5060 5136 5314 5316
= 5101 5087
= 4679 1
= 4679 2459
subst 5320 6 4212 5232 5119
subst 5319 4213 4195 5174 5321
refl 5084
law 5323
subst 5318 4155 4195 5322 5324
subst 5102 5308 5241 5317 5325
subst 5102 5241 5129 5307 5326
subst 5102 5129 5103 5240 5327
subst 5102 5103 5085 5127 5328
mp 5086 5100 5329
mp 5061 5083 5330
mp 142 209 5331
intro 5332
gen 5333
mp 129 209 5334
intro 5335
dne 5336
intro 5337
intro 5338
gen 5339
gen 5340
gen 5341
mp 138 5059 5342
intro 5343
+ 5 106
= 5345 0
= 106 0
imp 5346 5347
imp 122 5348
all 5349
= 3831 0
= 0 0
imp 5351 5352
ind 122
refl 0
law 5355
intro 5356
mp 5353 5354 5357
= 9 0
nz 8
law 5360
s 18
= 5362 1
+ 17 6
= 1 5364
addS 5 1
law 5366
refl 5345
law 5368
subst 5365 5345 9 5367 5369
subst 5363 5345 0 209 5370
mp 5359 5361 5371
intro 5372
dne 5373
intro 5374
intro 5375
gen 5376
mp 5350 5358 5377
gen 5378
mp 124 5344 5379
intro 5380
= 96 5
imp 5382 86
all 5383
imp 5384 86
imp 5385 86
= 8 95
imp 5387 86
all 5388
imp 5389 86
imp 5386 5390
all 5391
imp 119 5392
all 5393
imp 89 86
imp 121 86
all 5396
imp 5397 86
imp 5395 5398
all 5399
ind 119
spec 89 1 209
mp 89 209 5402
intro 5403
dne 5404
intro 5405
gen 5406
mp 5400 5401 5407
= 25 5091
imp 5409 86
all 5410
imp 5411 86
s 178
= 8 5413
imp 5414 86
all 5415
imp 5416 86
= 8 125
imp 5418 86
all 5419
imp 5420 86
spec 102 1 209
spec 101 17 5422
= 126 5
imp 5424 86
all 5425
imp 5426 86
imp 5427 86
spec 5025 1 209
+ 5091 1
= 5430 17
imp 5431 86
all 5432
imp 5433 86
+ 5413 1
= 5435 5
imp 5436 86
all 5437
imp 5438 86
= 5435 6
imp 5440 86
all 5441
imp 5442 86
imp 5019 5443
spec 102 17 209
spec 5444 1 5445
mp 5427 5446 209
subst 5439 106 5 4575 5447
mp 5434 209 5448
intro 5449
mp 5428 5429 5450
mp 5421 5423 5451
subst 5417 106 5 4575 5452
mp 5412 209 5453
intro 5454
gen 5455
mp 109 4130 5456
intro 5457
dne 5458
mp 5390 209 5459
intro 5460
= 8 5091
imp 5462 86
all 5463
imp 5464 86
spec 89 6 209
subst 5465 0 1 4594 5466
mp 5390 209 5467
intro 5468
mp 105 5461 5469
intro 5470
dne 5471
intro 5472
gen 5473
intro 5474
gen 5475
mp 5394 5408 5476
mp 120 5381 5477
intro 5478
imp 5347 86
= 6 106
imp 5481 86
all 5482
imp 5483 86
imp 5480 5484
imp 111 5485
all 5486
imp 5352 86
= 0 106
imp 5489 86
all 5490
imp 5491 86
imp 5488 5492
ind 111
mp 5352 209 5356
intro 5495
dne 5496
intro 5497
mp 5493 5494 5498
= 106 106
spec 5482 1 209
mp 5500 5501 4577
intro 5502
intro 5503
intro 5504
gen 5505
mp 5487 5499 5506
mp 112 5479 5507
intro 5508
= 5430 95
imp 5510 86
all 5511
imp 5512 86
spec 5511 1 209
+ 5091 5
= 5515 106
+ 125 5
= 1 5517
refl 25
law 5519
subst 5518 25 5 209 5520
subst 4572 5 25 5521 4574
= 5515 1
+ 51 42
s 25
s 5517
= 1 5526
= 5526 1
+ 42 51
+ 5 125
+ 5530 51
= 5531 1
+ 1 5133
+ 5 4210
+ 51 8
= 5534 5535
spec 34 1 209
spec 33 51 5537
spec 5536 17 5538
+ 1 5216
+ 125 51
+ 5 5541
= 5542 8
spec 2658 51 2659
refl 5540
law 5545
subst 5543 5216 5133 5544 5546
+ 5530 1
+ 5 126
= 5548 5549
spec 22 17 5142
spec 5550 51 5551
subst 5532 5540 5533 5547 5552
subst 5532 5533 5524 5539 5553
s 42
= 1 5531
+ 42 0
s 5557
+ 5530 0
s 5559
= 5560 106
add0 42
law 5562
refl 5558
law 5564
subst 5561 5557 42 5563 5565
addS 42 0
law 5567
subst 5532 5558 5555 5566 5568
refl 5529
law 5570
subst 5556 5529 5555 5569 5571
= 5526 106
spec 2658 1 2659
refl 5525
law 5575
subst 5573 25 42 5574 5576
subst 5528 5555 5529 5572 5577
subst 5528 5529 5524 5554 5578
subst 5527 5525 5524 5579 5576
+ 5133 1
+ 51 125
+ 5582 5
= 5583 1
+ 51 25
+ 51 5517
= 5586 4210
refl 5585
law 5588
subst 5587 25 42 5574 5589
+ 5582 1
+ 51 126
= 5591 5592
+ 4212 1
= 5594 5535
all 5595
spec 23 51 209
spec 5596 17 5597
spec 5593 1 5598
subst 5584 5585 5524 5590 5599
= 5515 13
= 5091 1
= 1 5541
= 5541 1
s 3855
= 5605 106
refl 5219
law 5607
subst 5606 3857 17 3928 5608
addS 17 0
law 5610
subst 5604 5219 95 5609 5611
refl 5216
law 5613
subst 5603 5216 95 5612 5614
subst 5602 5216 5133 5544 5615
refl 96
law 5617
subst 5601 95 5133 5616 5618
subst 5523 5581 5524 5600 5619
subst 5523 5524 5525 5580 5620
subst 5516 25 5 5522 5621
mp 97 5514 5622
intro 5623
mp 5513 209 5624
intro 5625
gen 5626
mp 93 209 5627
intro 5628
dne 5629
intro 5630
gen 5631
gen 5632
mp 103 5509 5633
intro 5634
spec 87 1 209
spec 3 1 209
mp 3 5636 5637
intro 5638
gen 5639
mp 90 5635 5640
intro 5641
* 66 106
* 17 132
= 5643 5644
imp 81 5645
all 5646
* 56 0
* 5 1162
= 5648 5649
ind 81
* 66 0
= 5652 1
= 0 1
* 5 0
= 3923 67
= 1 5655
mul0 1
law 5658
refl 1162
law 5660
subst 5657 1162 0 5659 5661
refl 5655
law 5663
subst 5656 0 1162 5662 5664
= 1 3923
mul0 5
law 5667
subst 5666 5655 0 5668 5664
subst 5654 5655 5649 5665 5669
mul0 56
law 5671
subst 5653 0 5649 5670 5672
mp 5650 5651 5673
* 125 17
* 5675 6
= 5676 1
+ 79 66
* 5675 5
+ 5679 5675
= 5680 1
+ 80 66
* 125 66
+ 5683 5675
= 5684 1
+ 56 5
* 17 5686
+ 66 17
* 125 5688
= 5689 2603
= 1 5107
mulS 5 1
law 5692
refl 132
law 5694
subst 5691 132 5686 5693 5695
refl 5687
law 5697
subst 5690 5686 132 5696 5698
= 1 5689
+ 66 1
* 125 5701
+ 5683 2603
= 5702 5703
spec 4242 56 4243
spec 5704 5 5705
subst 5700 5687 5682 5706 5698
subst 5685 5687 5644 5699 5707
+ 1 5675
= 5680 5709
refl 5678
law 5711
subst 5710 79 80 209 5712
subst 5681 5682 5644 5708 5713
mulS 66 1
law 5715
subst 5677 5678 5644 5714 5716
intro 5717
gen 5718
mp 5647 5674 5719
gen 5720
gen 5721
mp 84 5642 5722
intro 5723
* 3992 5
= 5725 1
* 1 18
* 5 3992
= 5728 1
+ 145 61
+ 144 148
= 5731 1
+ 67 61
+ 1498 148
+ 1498 1
= 5734 5735
spec 63 1 209
spec 62 5 5737
refl 5733
law 5739
subst 5736 61 56 5738 5740
= 5731 5184
spec 62 17 5737
refl 5730
law 5744
subst 5742 145 67 5743 5745
subst 5732 5733 74 5741 5746
* 5 126
+ 144 56
= 5748 5749
spec 70 17 5193
spec 5750 5 5751
subst 5729 5730 74 5747 5752
* 3992 1
* 1 3992
= 5754 5755
spec 63 18 209
spec 5756 1 5757
subst 5726 5727 74 5753 5758
gen 5759
gen 5760
gen 5761
mp 78 5724 5762
intro 5763
* 17 5345
+ 66 131
= 5765 5766
imp 69 5767
all 5768
* 5 3831
+ 56 5655
= 5770 5771
ind 69
* 17 3830
= 5774 1
= 66 1
+ 56 0
+ 66 0
= 5778 5701
refl 5777
law 5780
subst 5779 0 5655 5669 5781
= 1 5778
add0 56
law 5784
subst 5783 5777 56 5785 5781
subst 5776 5777 5771 5782 5786
= 5774 67
refl 5770
law 5789
subst 5788 3831 1 4260 5790
subst 5775 56 5771 5787 5791
mp 5772 5773 5792
* 125 5364
= 5794 1
* 17 9
* 125 5362
= 5797 1
+ 65 17
* 125 18
+ 5800 125
= 5801 1
+ 68 17
+ 5675 1498
+ 5804 125
= 5805 1
+ 67 17
+ 66 5807
+ 1498 125
+ 5675 5809
+ 5675 1
= 5810 5811
mulS 17 1
law 5813
subst 5030 131 5807 5814 4272
refl 5808
law 5816
subst 5812 5807 131 5815 5817
+ 5804 1
+ 5675 5735
= 5819 5820
* 178 125
+ 5822 5
+ 5823 1
+ 5822 8
= 5824 5825
all 5826
spec 23 66 209
spec 5827 67 5828
spec 5821 17 5829
subst 5806 5808 5766 5818 5830
= 5801 2657
refl 5799
law 5833
subst 5832 65 68 209 5834
subst 5802 5803 5766 5831 5835
mulS 17 8
law 5837
subst 5798 5799 5766 5836 5838
= 5794 2603
refl 5765
law 5841
subst 5840 5345 9 5367 5842
subst 5795 5796 5766 5839 5843
intro 5844
gen 5845
mp 5769 5793 5846
gen 5847
gen 5848
mp 72 5764 5849
intro 5850
* 106 5
= 132 5852
imp 62 5853
all 5854
= 1162 48
ind 62
= 5655 1
* 0 5
= 1 5859
spec 49 1 209
refl 48
law 5862
subst 5860 48 0 5861 5863
subst 5858 0 48 5864 5659
mp 5856 5857 5865
= 5107 1
= 5688 1
+ 61 5
* 6 17
= 1 5870
spec 59 1 209
spec 58 5 5872
refl 5852
law 5874
subst 5871 5852 5869 5873 5875
= 5688 42
refl 5686
law 5878
subst 5877 56 61 209 5879
subst 5868 5869 5852 5876 5880
subst 5867 5686 5852 5881 5693
intro 5882
gen 5883
mp 5855 5866 5884
gen 5885
mp 64 5851 5886
intro 5887
* 6 106
+ 132 106
= 5889 5890
imp 58 5891
all 5892
* 106 0
+ 1162 0
= 5894 5895
ind 58
* 6 0
= 5898 1
+ 5655 0
= 1 5900
add0 1162
law 5902
refl 5895
law 5904
subst 5901 5895 1162 5903 5905
subst 5654 1162 5895 5906 5662
mul0 106
law 5908
subst 5899 0 5895 5907 5909
mp 5896 5897 5910
* 95 6
= 5912 1
+ 55 6
* 95 5
+ 5915 95
= 5916 1
+ 57 6
+ 66 5
+ 5919 95
= 5920 1
+ 57 5
s 5922
+ 5919 17
s 5924
= 5925 1
+ 5686 1
s 5927
+ 5688 5
s 5929
= 5930 1
+ 5686 106
+ 5688 6
+ 1 6
= 5933 5934
refl 5932
law 5936
subst 5935 5686 132 5696 5937
= 1 5933
addS 5686 1
law 5940
subst 5939 5932 5928 5941 5937
subst 5931 5932 5890 5938 5942
= 5925 106
+ 5919 1
+ 5701 5
= 5945 5946
+ 5675 5
+ 5948 1
+ 5811 5
= 5949 5950
all 5951
spec 29 56 209
spec 5952 1 5953
spec 5947 5 5954
refl 5923
law 5956
subst 5944 5922 5927 5955 5957
subst 5926 5928 5890 5943 5958
addS 57 5
law 5960
subst 5921 5923 5890 5959 5961
+ 1 95
= 5916 5963
refl 5914
law 5965
subst 5964 55 57 209 5966
subst 5917 5918 5890 5962 5967
mulS 6 1
law 5969
subst 5913 5914 5890 5968 5970
intro 5971
gen 5972
mp 5893 5911 5973
gen 5974
mp 60 5888 5975
intro 5976
= 5182 1
+ 1162 1
+ 5655 5
= 5980 1
= 5980 13
refl 5979
law 5983
subst 5982 1162 0 5659 5984
subst 5981 2 1 5637 5985
mulS 1 0
law 5987
subst 5978 5979 1 5986 5988
gen 5989
mp 54 5977 5990
intro 5991
* 0 106
= 5993 0
imp 49 5994
all 5995
* 0 0
= 5997 0
ind 49
mul0 0
law 6000
mp 5998 5999 6001
* 0 6
= 6003 1
+ 48 0
+ 5859 0
= 6006 1
add0 48
law 6008
subst 6007 48 0 209 6009
mulS 0 1
law 6011
subst 6004 6005 0 6010 6012
intro 6013
gen 6014
mp 5996 6002 6015
mp 50 5992 6016
intro 6017
= 126 25
imp 6019 142
= 2514 8
imp 6021 4670
all 6022
spec 40 17 209
spec 6023 5 6024
spec 6020 1 6025
= 5517 1
= 5530 1
spec 14 5 4251
subst 6028 13 8 6029 209
subst 6027 42 8 6030 5574
mp 36 6026 6031
intro 6032
gen 6033
gen 6034
gen 6035
mp 47 6018 6036
intro 6037
+ 17 106
= 6039 5345
imp 6040 37
imp 38 6041
all 6042
imp 3832 151
ind 38
= 17 1
= 3857 1
subst 6047 3831 1 4260 209
= 1 3857
refl 3830
law 6050
subst 6049 3830 5 5222 6051
subst 6046 3830 1 6048 6052
intro 6053
mp 6044 6045 6054
= 5525 9
inj 25 8
law 6057
+ 125 6
= 6059 1
subst 6060 5345 9 5367 209
= 1 6059
addS 17 1
law 6063
refl 6039
law 6065
subst 6062 6039 5525 6064 6066
subst 5528 6039 9 6061 6067
mp 6056 6058 6068
mp 36 209 6069
intro 6070
intro 6071
gen 6072
mp 6043 6055 6073
gen 6074
gen 6075
mp 41 6038 6076
intro 6077
+ 125 18
= 6079 1
+ 3992 5
= 6081 1
+ 5 17
+ 6083 1
+ 3909 1
+ 17 126
= 6085 6086
+ 5517 1
+ 125 8
= 6088 6089
all 6090
spec 23 5 209
spec 6091 17 6092
spec 6087 1 6093
= 6081 13
spec 2658 5 2659
refl 19
law 6097
subst 6095 18 6083 6096 6098
subst 6082 6084 31 6094 6099
= 1 6081
+ 3992 1
+ 125 25
= 6102 6103
+ 5104 1
= 6105 2667
all 6106
spec 23 17 209
spec 6107 5 6108
spec 6104 1 6109
subst 6101 19 20 6110 6098
subst 6080 19 31 6100 6111
gen 6112
gen 6113
gen 6114
mp 35 6078 6115
intro 6116
+ 17 13
+ 5517 17
= 1 6119
spec 6107 1 6108
spec 6090 5 6121
refl 26
law 6123
subst 6120 26 6118 6122 6124
= 6079 126
spec 5213 1 5214
refl 20
law 6128
subst 6126 8 13 6127 6129
subst 6080 6118 26 6125 6130
subst 6082 20 26 6131 6110
gen 6132
gen 6133
gen 6134
mp 30 6117 6135
intro 6136
+ 18 106
+ 17 5345
= 6138 6139
imp 21 6140
all 6141
+ 8 0
+ 5 3831
= 6143 6144
ind 21
+ 18 0
= 6147 1
= 18 25
= 1 3830
refl 3831
law 6151
subst 6150 3831 1 4260 6152
refl 8
law 6154
subst 6149 1 3831 6153 6155
add0 8
law 6157
subst 6148 8 6144 6156 6158
mp 6145 6146 6159
+ 3992 6
= 6161 1
s 19
s 6081
= 6164 1
s 20
s 6079
= 6167 1
+ 17 9
+ 125 5362
= 6170 126
refl 6169
law 6172
subst 6171 9 5345 5370 6173
= 1 6170
addS 17 8
law 6176
subst 6175 6169 6166 6177 6173
subst 6168 6169 6139 6174 6178
= 6164 106
refl 6163
law 6181
subst 6180 19 20 209 6182
subst 6165 6166 6139 6179 6183
addS 18 1
law 6185
subst 6162 6163 6139 6184 6186
intro 6187
gen 6188
mp 6142 6160 6189
gen 6190
gen 6191
mp 24 6137 6192
intro 6193
+ 106 5
= 5345 6195
imp 14 6196
all 6197
= 3831 2
ind 14
= 3830 1
+ 0 5
= 1 6202
refl 2
law 6204
subst 6203 2 1 5637 6205
subst 6201 1 2 6206 4260
mp 6199 6200 6207
= 5364 1
s 13
+ 6 17
= 1 6211
spec 11 1 209
spec 10 5 6213
refl 6195
law 6215
subst 6212 6195 6210 6214 6216
= 5362 106
refl 9
law 6219
subst 6218 8 13 209 6220
subst 5363 6210 6195 6217 6221
subst 6209 9 6195 6222 5367
intro 6223
gen 6224
mp 6198 6208 6225
gen 6226
mp 16 6194 6227
intro 6228
+ 6 106
s 5345
= 6230 6231
imp 10 6232
all 6233
+ 106 0
= 6235 4256
ind 10
+ 6 0
= 6238 1
subst 5481 1 3831 6153 4577
add0 106
law 6241
subst 6239 106 4256 6240 6242
mp 6236 6237 6243
+ 95 6
= 6245 1
s 7
+ 95 5
s 6248
= 6249 1
s 9
s 5362
= 6252 106
refl 6251
law 6254
subst 6253 9 5345 5370 6255
= 6249 106
refl 6247
law 6258
subst 6257 7 9 209 6259
subst 6250 6251 6231 6256 6260
addS 6 1
law 6262
subst 6246 6247 6231 6261 6263
intro 6264
gen 6265
mp 6234 6244 6266
gen 6267
mp 12 6229 6268
intro 6269
+ 0 106
= 6271 106
imp 3 6272
all 6273
= 3957 0
ind 3
mp 6275 6276 3959
+ 0 6
= 6278 1
s 2
s 6202
= 6281 106
refl 6280
law 6283
subst 6282 2 1 209 6284
addS 0 1
law 6286
subst 6279 6280 106 6285 6287
intro 6288
gen 6289
mp 6274 6277 6290
mp 4 6270 6291"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n4 + ((n1 * n6) + (n0 * n7))) = (n5 + ((n0 * n6) + (n1 * n7)))) → ((((n0 + 0) = (n1 + 0)) → ((n6 + 0) = (n7 + 0))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n4 + (0 + ((((n1 * n2) + (n0 * n3)) * n8) + (((n0 * n2) + (n1 * n3)) * n9)))) = (n5 + (0 + ((((n0 * n2) + (n1 * n3)) * n8) + (((n1 * n2) + (n0 * n3)) * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n6 + (0 + ((n3 * n8) + (n2 * n9)))) = (n7 + (0 + ((n2 * n8) + (n3 * n9))))) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n4 + ((n1 * n6) + (n0 * n7))) = (n5 + ((n0 * n6) + (n1 * n7)))) → ((((n0 + 0) = (n1 + 0)) → ((n6 + 0) = (n7 + 0))) → ((∃ n8 : Nat, (∃ n9 : Nat, ((n4 + (0 + ((((n1 * n2) + (n0 * n3)) * n8) + (((n0 * n2) + (n1 * n3)) * n9)))) = (n5 + (0 + ((((n0 * n2) + (n1 * n3)) * n8) + (((n1 * n2) + (n0 * n3)) * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n6 + (0 + ((n3 * n8) + (n2 * n9)))) = (n7 + (0 + ((n2 * n8) + (n3 * n9)))))))))))))))))) :=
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
