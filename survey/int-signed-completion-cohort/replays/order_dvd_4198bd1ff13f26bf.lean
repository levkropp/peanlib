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
v n5
+ 0 1
s 2
v n0
+ 3 4
v n6
+ 0 6
= 5 7
bot
imp 8 9
all 10
imp 11 9
v n3
v n4
v n1
* 14 15
* 1 4
+ 16 17
+ 13 18
v n2
* 1 15
* 14 4
+ 21 22
+ 20 23
= 19 24
+ 6 13
+ 26 4
+ 1 14
= 27 28
imp 29 9
all 30
imp 31 9
+ 0 13
s 33
+ 34 4
+ 0 14
= 35 36
imp 37 9
all 38
imp 39 9
imp 32 40
imp 40 32
imp 42 9
imp 41 43
imp 44 9
imp 25 45
imp 12 46
all 47
all 48
all 49
all 50
all 51
all 52"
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
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
* 121 17
+ 127 1
* 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
+ 106 5
+ 140 1
= 141 18
imp 142 83
all 143
imp 144 83
imp 145 111
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 83
all 153
imp 154 83
imp 102 155
all 156
all 157
= 7 5
imp 159 83
all 160
imp 161 83
imp 162 83
all 163
= 151 5
imp 165 83
all 166
imp 167 83
imp 98 83
imp 168 169
all 170
all 171
= 1 0
imp 173 83
s 1
= 5 175
imp 176 83
all 177
imp 178 83
imp 174 179
all 180
imp 102 83
= 8 17
imp 183 83
all 184
imp 185 83
imp 182 186
all 187
all 188
imp 169 168
imp 102 190
all 191
all 192
imp 186 98
imp 102 194
all 195
all 196
= 8 0
imp 198 173
all 199
all 200
* 17 175
* 5 175
= 202 203
imp 204 37
imp 111 205
all 206
all 207
all 208
all 205
all 210
all 211
* 106 6
+ 213 1
* 17 6
= 214 215
imp 216 83
all 217
imp 218 83
imp 219 111
all 220
all 221
all 222
= 106 17
imp 224 83
* 5 106
* 1 17
+ 226 227
* 1 106
* 5 17
+ 229 230
= 228 231
imp 232 98
imp 225 233
all 234
all 235
all 236
all 237
s 106
+ 239 1
= 240 121
imp 241 83
all 242
imp 243 83
* 17 121
+ 245 226
+ 246 1
* 5 121
* 17 106
+ 248 249
= 247 250
imp 251 83
all 252
imp 253 83
imp 102 254
imp 244 255
all 256
all 257
all 258
all 259
imp 254 102
imp 244 261
all 262
all 263
all 264
all 265
s 246
+ 267 1
= 268 250
imp 269 83
all 270
imp 271 83
imp 168 272
imp 244 273
all 274
all 275
all 276
all 277
imp 272 168
imp 244 279
all 280
all 281
all 282
all 283
+ 0 106
s 285
+ 286 1
+ 0 121
= 287 288
imp 289 83
all 290
imp 291 83
v n6
+ 293 106
+ 294 1
v n5
+ 296 121
= 295 297
imp 298 83
all 299
imp 300 83
imp 292 301
imp 301 292
hyp
+ 51 5
+ 305 1
+ 0 17
= 306 307
imp 308 83
all 309
imp 310 83
+ 0 5
s 312
+ 313 1
= 314 307
imp 315 83
all 316
imp 317 83
* 312 293
* 307 296
+ 319 320
s 321
+ 322 1
* 307 293
* 312 296
+ 324 325
= 323 326
imp 327 83
all 328
imp 329 83
s 288
+ 331 1
+ 0 296
= 332 333
imp 334 83
all 335
imp 336 83
spec 335 1 304
* 296 17
* 293 5
+ 339 340
+ 121 341
* 342 0
* 293 17
* 296 5
+ 344 345
+ 106 346
* 347 51
+ 343 348
* 323 51
* 326 0
+ 350 351
+ 349 352
* 347 0
* 342 51
+ 354 355
* 326 51
* 323 0
+ 357 358
+ 356 359
= 353 360
+ 287 360
+ 288 360
= 362 363
+ 331 5
+ 365 1
+ 333 1
= 366 367
= 365 333
imp 368 369
s 333
+ 371 17
+ 372 1
= 373 8
= 372 5
imp 374 375
all 376
spec 40 287 304
spec 377 288 378
spec 370 360 379
mp 364 380 304
intro 381
v n7
* 383 106
+ 384 344
+ 121 385
* 386 0
* 293 106
* 383 17
+ 388 389
+ 296 390
* 391 51
+ 387 392
* 285 383
+ 394 324
* 395 51
* 307 383
* 285 293
+ 397 398
s 399
+ 400 5
* 401 0
+ 396 402
+ 393 403
+ 365 404
= 405 1
+ 288 353
+ 333 404
= 367 408
* 391 0
* 386 51
+ 410 411
* 401 51
* 395 0
+ 413 414
+ 412 415
= 1 416
refl 353
law 418
subst 417 353 360 304 419
refl 363
law 421
subst 409 360 353 420 422
* 5 296
* 5 293
* 17 296
* 17 293
+ 106 121
+ 427 428
+ 426 429
+ 425 430
+ 424 431
+ 1 432
+ 51 433
+ 333 416
= 1 435
= 435 1
+ 427 106
+ 426 438
+ 425 439
+ 424 440
+ 1 441
+ 51 442
+ 121 443
* 17 383
* 106 293
* 106 383
+ 447 121
+ 446 448
+ 445 449
+ 427 450
+ 5 451
+ 51 452
+ 296 453
= 454 1
+ 121 442
+ 51 456
+ 296 452
+ 51 458
+ 51 1
= 459 460
= 458 1
+ 121 441
+ 1 463
+ 296 451
+ 5 465
= 466 8
= 465 1
+ 121 440
+ 424 469
+ 296 450
+ 427 471
+ 427 1
= 472 473
= 471 1
+ 121 439
+ 425 476
+ 296 449
+ 445 478
+ 445 1
= 479 480
= 478 1
+ 121 438
+ 426 483
+ 296 448
+ 446 485
+ 446 1
= 486 487
= 485 1
+ 121 106
+ 427 490
+ 447 297
+ 447 1
= 492 493
+ 296 1
+ 1 296
= 495 496
spec 15 121 304
spec 497 106 498
refl 491
law 500
subst 494 490 428 499 501
+ 296 493
+ 447 495
= 503 504
+ 293 8
+ 293 1
+ 5 507
= 506 508
all 509
spec 34 121 304
spec 510 427 511
spec 505 106 512
subst 489 491 429 502 513
refl 484
law 515
subst 488 483 429 514 516
+ 296 487
+ 446 495
= 518 519
spec 510 426 511
spec 520 438 521
subst 482 484 430 517 522
refl 477
law 524
subst 481 476 430 523 525
+ 296 480
+ 445 495
= 527 528
spec 510 425 511
spec 529 439 530
subst 475 477 431 526 531
refl 470
law 533
subst 474 469 431 532 534
+ 296 473
+ 427 495
= 536 537
spec 510 424 511
spec 538 440 539
subst 468 470 432 535 540
refl 464
law 542
subst 467 463 432 541 543
+ 296 8
+ 5 495
= 545 546
spec 510 1 511
spec 547 441 548
subst 462 464 433 544 549
refl 457
law 551
subst 461 456 433 550 552
+ 296 460
+ 51 495
= 554 555
spec 510 51 511
spec 556 442 557
subst 455 457 434 553 558
+ 121 353
+ 296 416
= 561 495
= 416 1
+ 424 438
+ 425 426
+ 1 565
+ 51 566
+ 564 567
+ 427 448
+ 445 446
+ 5 570
+ 51 571
+ 569 572
= 573 1
+ 1 440
+ 51 575
+ 424 576
+ 5 450
+ 51 578
+ 427 579
= 580 1
+ 424 575
+ 51 582
+ 427 578
+ 51 584
= 585 460
+ 427 8
+ 5 473
= 587 588
+ 447 8
+ 5 493
= 590 591
all 592
spec 34 424 304
spec 593 1 594
spec 589 440 595
refl 583
law 597
subst 586 582 442 596 598
+ 427 460
+ 51 473
= 600 601
spec 593 51 594
spec 602 575 603
subst 581 583 443 599 604
+ 438 567
+ 424 606
+ 448 572
+ 427 608
= 609 473
= 608 1
+ 426 106
+ 425 612
+ 1 613
+ 51 614
+ 427 615
+ 446 121
+ 445 617
+ 5 618
+ 51 619
+ 447 620
= 621 1
+ 427 614
+ 51 623
+ 447 619
+ 51 625
= 626 460
= 625 1
+ 427 613
+ 1 629
+ 447 618
+ 5 631
= 632 8
= 631 1
+ 427 612
+ 425 635
+ 447 617
+ 445 637
= 638 480
+ 447 487
+ 446 493
= 640 641
v n8
* 121 643
+ 644 8
+ 644 1
+ 5 646
= 645 647
all 648
spec 34 427 304
spec 649 426 650
spec 642 106 651
refl 636
law 653
subst 639 635 439 652 654
+ 447 480
+ 445 493
= 656 657
spec 649 425 650
spec 658 612 659
subst 634 636 440 655 660
refl 630
law 662
subst 633 629 440 661 663
spec 649 1 650
spec 592 613 665
subst 628 630 575 664 666
refl 624
law 668
subst 627 623 575 667 669
+ 447 460
+ 51 493
= 671 672
spec 649 51 650
spec 673 614 674
subst 622 624 576 670 675
+ 106 567
+ 427 677
+ 121 572
+ 447 679
= 680 493
= 679 1
+ 106 566
+ 51 683
+ 121 571
+ 51 685
= 686 460
= 685 1
+ 106 565
+ 1 689
+ 121 570
+ 5 691
= 692 8
= 691 1
+ 106 426
+ 425 695
+ 121 446
+ 445 697
= 698 480
+ 1 121
= 122 700
spec 15 106 304
spec 701 426 702
refl 696
law 704
subst 699 695 612 703 705
+ 121 480
+ 445 122
= 707 708
all 547
spec 34 106 304
spec 710 425 711
spec 709 426 712
subst 694 696 613 706 713
refl 690
law 715
subst 693 689 613 714 716
+ 121 8
+ 5 122
= 718 719
spec 710 1 711
spec 720 565 721
subst 688 690 614 717 722
refl 684
law 724
subst 687 683 614 723 725
+ 121 460
+ 51 122
= 727 728
spec 710 51 711
spec 729 566 730
subst 682 684 615 726 731
refl 678
law 733
subst 681 677 615 732 734
+ 448 1
+ 447 122
= 736 737
+ 644 5
+ 739 1
= 740 645
all 741
spec 23 427 304
spec 742 106 743
spec 738 567 744
subst 611 678 616 735 745
subst 611 616 576 676 746
refl 607
law 748
subst 610 606 576 747 749
+ 569 1
+ 427 736
= 751 752
+ 447 5
+ 754 1
= 755 590
all 756
spec 23 424 304
spec 757 438 758
spec 753 567 759
subst 574 607 577 750 760
subst 574 577 443 605 761
+ 564 352
+ 569 415
= 764 751
= 415 1
+ 567 0
add0 567
law 768
+ 567 351
+ 572 414
+ 572 1
= 771 772
= 414 1
+ 424 427
* 775 0
mul0 775
law 777
* 1 0
= 414 779
= 395 1
+ 427 424
+ 1 447
= 493 783
spec 15 427 304
spec 784 424 785
+ 427 325
+ 447 324
= 788 493
* 1 293
= 324 790
spec 3 5 304
refl 325
law 793
subst 791 312 5 792 794
refl 787
law 796
subst 789 325 424 795 797
+ 1 324
= 395 799
* 1 383
= 394 801
spec 3 17 304
refl 324
law 804
subst 802 307 17 803 805
refl 326
law 807
subst 800 324 427 806 808
subst 781 787 782 798 809
subst 781 782 775 786 810
refl 351
law 812
subst 780 326 775 811 813
subst 774 776 0 778 814
refl 770
law 816
subst 773 351 0 815 817
+ 1 414
= 415 819
= 413 1
* 567 51
* 572 51
= 823 1
* 51 51
* 566 51
+ 825 826
* 571 51
+ 825 828
= 829 1
+ 51 826
+ 51 828
= 832 460
= 828 1
* 565 51
+ 52 835
* 5 51
* 570 51
+ 837 838
= 839 1
+ 1 835
+ 5 838
= 842 8
= 838 1
* 425 51
* 426 51
+ 845 846
* 445 51
* 446 51
+ 848 849
= 850 1
+ 425 846
+ 445 849
= 853 480
spec 53 426 304
refl 852
law 856
subst 854 846 426 855 857
+ 1 849
= 850 859
spec 53 425 304
refl 847
law 862
subst 860 845 425 861 863
subst 851 852 565 858 864
* 570 1
* 445 1
* 446 1
+ 867 868
= 866 869
* 106 643
+ 871 5
* 872 1
* 871 1
+ 874 59
= 873 875
all 876
spec 80 425 304
spec 877 426 878
spec 870 51 879
subst 844 847 565 865 880
refl 841
law 882
subst 843 835 565 881 883
+ 1 838
= 839 885
spec 53 1 304
refl 836
law 888
subst 886 52 1 887 889
subst 840 841 566 884 890
* 571 1
+ 59 866
= 892 893
spec 80 1 304
spec 79 565 895
spec 894 51 896
subst 834 836 566 891 897
refl 831
law 899
subst 833 826 566 898 900
+ 1 828
= 829 902
spec 56 51 304
refl 827
law 905
subst 903 825 51 904 906
subst 830 831 567 901 907
* 572 1
+ 55 892
= 909 910
* 305 1
+ 55 59
= 912 913
all 914
spec 80 51 304
spec 915 566 916
spec 911 51 917
subst 824 827 567 908 918
= 413 52
= 401 1
+ 51 565
+ 922 1
+ 51 570
+ 924 5
= 925 1
+ 565 1
+ 51 927
+ 570 5
+ 51 929
= 930 460
= 929 1
+ 1 426
+ 425 933
+ 445 8
+ 5 480
= 935 936
+ 871 8
+ 871 1
+ 5 939
= 938 940
all 941
spec 34 425 304
spec 942 1 943
spec 937 426 944
+ 426 1
+ 425 946
+ 446 5
+ 445 948
= 949 480
+ 1 446
= 487 951
spec 15 426 304
spec 952 1 953
refl 947
law 955
subst 950 946 933 954 956
+ 570 1
+ 445 487
= 958 959
+ 872 1
= 961 938
all 962
spec 23 425 304
spec 963 426 964
spec 960 1 965
subst 932 947 934 957 966
subst 932 934 566 945 967
refl 928
law 969
subst 931 927 566 968 970
+ 924 1
+ 51 958
= 972 973
+ 51 8
= 306 975
all 976
spec 23 51 304
spec 977 565 978
spec 974 1 979
subst 926 928 567 971 980
= 401 13
= 400 1
+ 565 51
+ 570 51
= 985 1
+ 51 426
+ 425 987
+ 445 460
+ 51 480
= 989 990
spec 942 51 943
spec 991 426 992
+ 426 51
+ 425 994
+ 446 51
+ 445 996
= 997 480
spec 952 51 953
refl 995
law 1000
subst 998 994 987 999 1001
spec 960 51 965
subst 986 995 988 1002 1003
subst 986 988 922 993 1004
s 565
= 1 985
+ 565 0
s 1008
+ 570 0
s 1010
= 1011 175
add0 565
law 1013
refl 1009
law 1015
subst 1012 1008 565 1014 1016
addS 565 0
law 1018
subst 986 1009 1006 1017 1019
refl 984
law 1021
subst 1007 984 1006 1020 1022
= 400 175
= 399 1
+ 425 320
+ 445 398
= 1027 480
= 398 790
refl 320
law 1030
subst 1029 307 17 803 1031
refl 1026
law 1033
subst 1028 320 426 1032 1034
+ 1 398
= 399 1036
= 397 801
refl 319
law 1039
subst 1038 312 5 792 1040
refl 321
law 1042
subst 1037 319 425 1041 1043
subst 1025 1026 565 1035 1044
refl 322
law 1046
subst 1024 321 565 1045 1047
subst 983 1006 984 1023 1048
subst 983 984 922 1005 1049
refl 323
law 1051
subst 982 322 922 1050 1052
subst 921 923 567 981 1053
refl 350
law 1055
subst 920 323 567 1054 1056
subst 821 822 567 919 1057
refl 352
law 1059
subst 820 350 567 1058 1060
subst 766 770 767 818 1061
subst 766 767 567 769 1062
refl 763
law 1064
subst 765 352 567 1063 1065
+ 1 415
= 416 1067
= 412 1
+ 0 564
spec 3 564 304
+ 0 348
+ 0 411
= 1073 2
= 411 1
* 564 51
* 569 51
= 1077 1
* 424 51
* 438 51
+ 1079 1080
* 427 51
* 448 51
+ 1082 1083
= 1084 1
+ 424 1080
+ 427 1083
= 1087 473
= 1083 1
* 106 51
+ 1082 1090
* 447 51
* 121 51
+ 1092 1093
= 1094 1
+ 427 1090
+ 447 1093
= 1097 493
spec 53 106 304
refl 1096
law 1100
subst 1098 1090 106 1099 1101
+ 1 1093
= 1094 1103
spec 53 427 304
refl 1091
law 1106
subst 1104 1082 427 1105 1107
subst 1095 1096 438 1102 1108
* 448 1
* 447 1
* 121 1
+ 1111 1112
= 1110 1113
* 739 1
* 644 1
+ 1116 59
= 1115 1117
all 1118
spec 80 427 304
spec 1119 106 1120
spec 1114 51 1121
subst 1089 1091 438 1109 1122
refl 1086
law 1124
subst 1088 1080 438 1123 1125
+ 1 1083
= 1084 1127
spec 53 424 304
refl 1081
law 1130
subst 1128 1079 424 1129 1131
subst 1085 1086 564 1126 1132
* 569 1
* 427 1
+ 1135 1110
= 1134 1136
* 754 1
+ 1111 59
= 1138 1139
all 1140
spec 80 424 304
spec 1141 438 1142
spec 1137 51 1143
subst 1078 1081 564 1133 1144
= 411 52
= 386 1
+ 106 775
+ 427 447
+ 121 1149
= 1150 1
+ 106 427
+ 424 1152
+ 121 447
+ 427 1154
= 1155 473
spec 701 427 702
refl 1153
law 1158
subst 1156 1152 438 1157 1159
+ 121 473
+ 427 122
= 1161 1162
spec 710 424 711
spec 1163 427 1164
subst 1151 1153 564 1160 1165
= 386 122
= 385 1
+ 427 345
+ 447 344
= 1170 493
* 293 1
= 1172 790
spec 66 296 304
spec 1173 5 1174
refl 1169
law 1176
subst 1171 345 424 1175 1177
+ 1 344
= 385 1179
* 383 1
= 1181 801
spec 66 293 304
spec 1182 17 1183
refl 346
law 1185
subst 1180 344 427 1184 1186
subst 1168 1169 782 1178 1187
subst 1168 782 775 786 1188
refl 347
law 1190
subst 1167 346 775 1189 1191
subst 1147 1148 564 1166 1192
refl 348
law 1194
subst 1146 347 564 1193 1195
subst 1075 1076 564 1145 1196
refl 1072
law 1198
subst 1074 348 564 1197 1199
+ 1 411
= 412 1201
= 410 1
+ 426 121
+ 425 1204
* 1205 0
mul0 1205
law 1207
= 410 779
= 391 1
+ 121 565
+ 296 570
= 1212 1
+ 121 426
+ 425 1214
+ 296 446
+ 445 1216
= 1217 480
spec 497 426 498
refl 1215
law 1220
subst 1218 1214 1204 1219 1221
spec 529 426 530
subst 1213 1215 1205 1222 1223
= 391 495
= 390 1
+ 426 425
spec 952 425 953
+ 426 340
+ 446 389
= 1230 487
spec 1182 5 1183
refl 1229
law 1233
subst 1231 340 425 1232 1234
+ 1 389
= 390 1236
spec 1173 17 1174
refl 341
law 1239
subst 1237 339 426 1238 1240
subst 1226 1229 1227 1235 1241
subst 1226 1227 565 1228 1242
refl 342
law 1244
subst 1225 341 565 1243 1245
subst 1210 1211 1205 1224 1246
refl 343
law 1248
subst 1209 342 1205 1247 1249
subst 1203 1206 0 1208 1250
refl 349
law 1252
subst 1202 343 0 1251 1253
subst 1069 1072 1070 1200 1254
subst 1069 1070 564 1071 1255
subst 1068 349 564 1256 419
subst 563 763 568 1066 1257
subst 563 568 443 762 1258
refl 560
law 1260
subst 562 353 443 1259 1261
+ 1 416
= 435 1263
spec 3 121 304
refl 407
law 1266
subst 1264 288 121 1265 1267
subst 437 560 444 1262 1268
subst 437 444 434 559 1269
subst 436 407 434 1270 1267
+ 1 106
+ 51 1272
+ 427 121
+ 426 1274
+ 425 1275
+ 424 1276
+ 1273 1277
+ 5 121
+ 51 1279
+ 447 296
+ 446 1281
+ 445 1282
+ 427 1283
+ 1280 1284
= 1285 1
+ 1272 1277
+ 51 1287
+ 1279 1284
+ 51 1289
= 1290 460
= 1289 1
+ 106 1277
+ 1 1293
+ 121 1284
+ 5 1295
= 1296 8
= 1295 1
+ 106 1276
+ 424 1299
+ 121 1283
+ 427 1301
= 1302 473
= 1301 1
+ 106 1275
+ 425 1305
+ 121 1282
+ 445 1307
= 1308 480
= 1307 1
+ 106 1274
+ 426 1311
+ 121 1281
+ 446 1313
= 1314 487
+ 121 493
= 1316 737
spec 710 427 711
spec 1317 121 1318
refl 1312
law 1320
subst 1315 1311 429 1319 1321
+ 121 487
+ 446 122
= 1323 1324
spec 710 426 711
spec 1325 1274 1326
subst 1310 1312 430 1322 1327
refl 1306
law 1329
subst 1309 1305 430 1328 1330
spec 709 1275 712
subst 1304 1306 431 1331 1332
refl 1300
law 1334
subst 1303 1299 431 1333 1335
spec 1163 1276 1164
subst 1298 1300 432 1336 1337
refl 1294
law 1339
subst 1297 1293 432 1338 1340
+ 1279 1
= 1342 719
spec 23 1 304
spec 22 106 1344
spec 1343 1277 1345
subst 1292 1294 433 1341 1346
refl 1288
law 1348
subst 1291 1287 433 1347 1349
+ 1280 1
+ 51 1342
= 1351 1352
spec 977 1272 978
spec 1353 1277 1354
subst 1286 1288 434 1350 1355
+ 1273 360
+ 1280 404
= 1358 1351
= 404 1
+ 1205 775
+ 446 296
+ 445 1362
+ 1363 1149
= 1364 1
+ 424 1275
+ 425 1366
+ 445 473
+ 427 480
= 1368 1369
spec 942 424 943
spec 1370 1275 1371
+ 1204 775
+ 425 1373
+ 1362 1149
+ 445 1375
= 1376 480
= 1375 1
+ 424 1274
+ 426 1379
+ 446 473
+ 427 487
= 1381 1382
* 121 383
+ 1384 8
+ 1384 1
+ 5 1386
= 1385 1387
all 1388
spec 34 426 304
spec 1389 424 1390
spec 1383 1274 1391
+ 121 775
+ 426 1393
+ 296 1149
+ 446 1395
= 1396 487
= 1395 1
+ 121 427
+ 424 1399
+ 296 447
+ 427 1401
= 1402 473
spec 497 427 498
refl 1400
law 1405
subst 1403 1399 1274 1404 1406
spec 538 427 539
subst 1398 1400 1379 1407 1408
refl 1394
law 1410
subst 1397 1393 1379 1409 1411
+ 1362 1
= 1413 519
+ 1384 5
+ 1415 1
= 1416 1385
all 1417
spec 23 426 304
spec 1418 121 1419
spec 1414 775 1420
subst 1378 1394 1380 1412 1421
subst 1378 1380 1366 1392 1422
refl 1374
law 1424
subst 1377 1373 1366 1423 1425
+ 1363 1
+ 445 1413
= 1427 1428
spec 963 1204 964
spec 1429 775 1430
subst 1365 1374 1367 1426 1431
subst 1365 1367 1277 1372 1432
+ 1205 359
+ 1363 403
= 1435 1427
= 403 1
+ 775 0
add0 775
law 1439
+ 775 358
+ 1149 402
+ 1149 1
= 1442 1443
= 402 1
* 567 0
mul0 567
law 1447
= 402 779
refl 358
law 1450
subst 1449 323 567 1054 1451
subst 1445 1446 0 1448 1452
refl 1441
law 1454
subst 1444 358 0 1453 1455
+ 1 402
= 403 1457
= 396 1
* 775 51
* 1149 51
= 1461 1
+ 1079 1082
+ 1082 1092
= 1464 1
+ 424 1082
+ 427 1092
= 1467 473
refl 1466
law 1469
subst 1468 1082 427 1105 1470
+ 1 1092
= 1464 1472
refl 1463
law 1474
subst 1473 1079 424 1129 1475
subst 1465 1466 775 1471 1476
* 1149 1
+ 1135 1111
= 1478 1479
spec 1141 427 1142
spec 1480 51 1481
subst 1462 1463 775 1477 1482
= 396 52
refl 357
law 1485
subst 1484 326 775 811 1486
subst 1459 1460 775 1483 1487
refl 359
law 1489
subst 1458 357 775 1488 1490
subst 1437 1441 1438 1456 1491
subst 1437 1438 775 1440 1492
refl 1434
law 1494
subst 1436 359 775 1493 1495
+ 1 403
= 404 1497
= 393 1
+ 0 1205
spec 3 1205 304
+ 0 355
+ 0 392
= 1503 2
= 392 1
* 1205 51
* 1363 51
= 1507 1
* 1204 51
+ 845 1509
* 1362 51
+ 848 1511
= 1512 1
+ 425 1509
+ 445 1511
= 1515 480
= 1511 1
+ 846 1093
* 296 51
+ 849 1519
= 1520 1
+ 426 1093
+ 446 1519
= 1523 487
spec 53 121 304
refl 1522
law 1526
subst 1524 1093 121 1525 1527
+ 1 1519
= 1520 1529
refl 1518
law 1531
subst 1530 846 426 855 1532
subst 1521 1522 1204 1528 1533
* 1362 1
* 296 1
+ 868 1536
= 1535 1537
* 1415 1
* 1384 1
+ 1540 59
= 1539 1541
all 1542
spec 80 426 304
spec 1543 121 1544
spec 1538 51 1545
subst 1517 1518 1204 1534 1546
refl 1514
law 1548
subst 1516 1509 1204 1547 1549
+ 1 1511
= 1512 1551
refl 1510
law 1553
subst 1552 845 425 861 1554
subst 1513 1514 1205 1550 1555
* 1363 1
+ 867 1535
= 1557 1558
spec 877 1204 878
spec 1559 51 1560
subst 1508 1510 1205 1556 1561
= 392 52
refl 355
law 1564
subst 1563 342 1205 1247 1565
subst 1505 1506 1205 1562 1566
refl 1502
law 1568
subst 1504 355 1205 1567 1569
+ 1 392
= 393 1571
= 387 1
* 564 0
mul0 564
law 1575
= 387 779
refl 354
law 1578
subst 1577 347 564 1193 1579
subst 1573 1574 0 1576 1580
refl 356
law 1582
subst 1572 354 0 1581 1583
subst 1499 1502 1500 1570 1584
subst 1499 1500 1205 1501 1585
refl 360
law 1587
subst 1498 356 1205 1586 1588
subst 1360 1434 1361 1496 1589
subst 1360 1361 1277 1433 1590
refl 1357
law 1592
subst 1359 360 1277 1591 1593
+ 1 404
= 405 1595
= 365 1
+ 51 106
+ 1598 1
+ 51 121
+ 1600 5
= 1601 1
+ 51 107
+ 121 5
+ 51 1604
= 1605 460
spec 701 1 702
refl 1603
law 1608
subst 1606 107 1272 1607 1609
+ 1600 1
= 1611 728
spec 977 106 978
spec 1612 1 1613
subst 1602 1603 1273 1610 1614
= 365 13
= 331 1
+ 106 51
spec 701 51 702
+ 121 51
= 1 1620
= 1620 1
+ 106 0
s 1623
+ 121 0
s 1625
= 1626 175
add0 106
law 1628
refl 1624
law 1630
subst 1627 1623 106 1629 1631
addS 106 0
law 1633
subst 1622 1624 239 1632 1634
refl 1618
law 1636
subst 1621 1618 239 1635 1637
= 331 175
spec 3 106 304
refl 286
law 1641
subst 1639 285 106 1640 1642
subst 1617 239 1618 1638 1643
subst 1617 1618 1598 1619 1644
refl 287
law 1646
subst 1616 286 1598 1645 1647
subst 1597 1599 1273 1615 1648
refl 362
law 1650
subst 1596 287 1273 1649 1651
subst 406 1357 1278 1594 1652
subst 406 1278 434 1356 1653
subst 406 434 407 1271 1654
subst 406 407 363 423 1655
mp 364 382 1656
intro 1657
+ 52 414
+ 412 1659
+ 396 779
+ 393 1661
= 1660 1662
= 1 401
subst 1664 323 326 304 1052
+ 779 411
+ 396 414
+ 1666 1667
+ 387 52
+ 1669 1667
= 1668 1670
= 1 391
subst 1672 342 347 304 1245
+ 354 348
+ 357 351
+ 1674 1675
refl 1676
law 1677
subst 1671 347 342 1673 1678
subst 1663 326 323 1665 1679
mp 361 1658 1680
mp 289 338 1681
intro 1682
mp 337 304 1683
intro 1684
gen 1685
mp 329 304 1686
intro 1687
dne 1688
intro 1689
s 296
+ 1691 1
= 1692 293
imp 1693 83
all 1694
imp 1695 83
s 293
+ 1697 1
= 1698 383
imp 1699 83
all 1700
imp 1701 83
s 307
+ 1703 1
= 1704 5
imp 1705 83
all 1706
imp 1707 83
+ 397 425
s 1709
+ 1710 1
* 5 383
+ 1712 324
= 1711 1713
imp 1714 83
all 1715
imp 1716 83
imp 1708 1717
imp 1702 1718
s 383
+ 1720 1
= 1721 643
imp 1722 83
all 1723
imp 1724 83
* 17 643
+ 1726 1712
s 1727
+ 1728 1
* 5 643
+ 1730 445
= 1729 1731
imp 1732 83
all 1733
imp 1734 83
imp 168 1735
imp 1725 1736
all 1737
v n9
= 240 1739
imp 1740 83
all 1741
imp 1742 83
* 17 1739
+ 1744 226
s 1745
+ 1746 1
* 5 1739
+ 1748 249
= 1747 1749
imp 1750 83
all 1751
imp 1752 83
imp 168 1753
imp 1743 1754
all 1755
all 1756
spec 277 296 304
spec 1757 121 1758
spec 1738 2 1759
spec 1719 312 1760
= 7 383
imp 1762 83
all 1763
imp 1764 83
= 1 296
= 1 333
refl 288
law 1768
subst 1767 288 121 1265 1769
refl 121
law 1771
subst 1766 121 288 1770 1772
+ 0 293
s 1774
+ 1775 1
= 1776 5
imp 1777 83
all 1778
imp 1779 83
= 1 293
= 1 1774
spec 3 296 304
refl 333
law 1784
subst 1782 333 296 1783 1785
refl 296
law 1787
subst 1781 296 333 1786 1788
subst 1780 333 296 1789 304
subst 1765 288 121 1773 1790
mp 1696 1761 1791
mp 318 1792 304
mp 330 1690 1793
intro 1794
= 1704 285
imp 1796 83
all 1797
imp 1798 83
spec 1797 1 304
+ 1703 5
= 1801 1
+ 51 17
+ 1803 5
= 1804 1
refl 307
law 1806
subst 1805 307 307 1807 304
+ 51 13
= 1 1804
+ 51 18
= 1811 460
= 25 42
spec 15 5 304
spec 1813 1 1814
refl 975
law 1816
subst 1812 8 13 1815 1817
+ 1803 1
+ 51 25
= 1819 1820
spec 977 5 978
spec 1821 1 1822
subst 1805 975 1809 1818 1823
refl 306
law 1825
subst 1810 306 1809 1824 1826
= 1801 13
= 1703 1
+ 5 51
spec 1813 51 1814
+ 17 51
= 1 1832
= 1832 1
+ 5 0
s 1835
+ 17 0
s 1837
= 1838 175
add0 5
law 1840
refl 1836
law 1842
subst 1839 1835 5 1841 1843
addS 5 0
law 1845
subst 1834 1836 6 1844 1846
refl 1830
law 1848
subst 1833 1830 6 1847 1849
= 1703 175
refl 313
law 1852
subst 1851 312 5 792 1853
subst 1829 6 1830 1850 1854
subst 1829 1830 305 1831 1855
refl 314
law 1857
subst 1828 313 305 1856 1858
subst 1802 306 1809 1824 1859
subst 1802 1809 306 1827 1860
subst 1802 306 307 1808 1861
mp 315 1800 1862
intro 1863
mp 1799 304 1864
intro 1865
gen 1866
mp 310 304 1867
intro 1868
dne 1869
mp 318 1795 1870
intro 1871
* 305 293
+ 1873 320
+ 1874 1
* 305 296
+ 324 1876
= 1875 1877
imp 1878 83
all 1879
imp 1880 83
* 1803 383
+ 1882 425
+ 1883 1
* 1803 293
+ 1712 1885
= 1884 1886
imp 1887 83
all 1888
imp 1889 83
= 1819 5
imp 1891 83
all 1892
imp 1893 83
imp 1890 1894
imp 1702 1895
+ 1727 1
= 1897 1731
imp 1898 83
all 1899
imp 1900 83
imp 1901 102
imp 1725 1902
all 1903
+ 1745 1
= 1905 1749
imp 1906 83
all 1907
imp 1908 83
imp 1909 102
imp 1743 1910
all 1911
all 1912
spec 265 296 304
spec 1913 121 1914
spec 1904 460 1915
spec 1896 312 1916
mp 1696 1917 1791
mp 1881 1918 304
intro 1919
+ 1882 398
+ 1921 1
+ 394 1885
= 1922 1923
imp 1924 83
all 1925
imp 1926 83
spec 1925 1 304
+ 355 354
* 295 51
* 297 0
+ 1930 1931
+ 1929 1932
+ 348 343
* 297 51
* 295 0
+ 1935 1936
+ 1934 1937
= 1933 1938
+ 1875 1938
+ 1877 1938
= 1940 1941
+ 1921 5
+ 1943 1
+ 1923 1
= 1944 1945
= 1943 1923
imp 1946 1947
* 1598 643
* 288 383
+ 1949 1950
+ 1951 17
+ 1952 1
= 1953 8
= 1952 5
imp 1954 1955
all 1956
spec 40 1875 304
spec 1957 1877 1958
spec 1948 1938 1959
mp 1942 1960 304
intro 1961
+ 411 410
+ 293 296
* 1964 51
+ 383 121
+ 1966 5
* 1967 0
+ 1965 1968
+ 1963 1969
+ 1943 1970
= 1971 1
+ 1877 1933
+ 1923 1970
= 1945 1974
+ 392 387
* 1967 51
* 1964 0
+ 1977 1978
+ 1976 1979
= 1 1980
refl 1933
law 1982
subst 1981 1933 1938 304 1983
refl 1941
law 1985
subst 1975 1938 1933 1984 1986
+ 296 293
+ 121 1988
+ 106 1989
+ 427 1990
+ 426 1991
+ 425 1992
+ 424 1993
+ 1 1994
+ 1923 1980
= 1 1996
= 1996 1
+ 427 296
+ 424 1999
+ 121 293
+ 106 2001
+ 426 2002
+ 425 2003
+ 1 2004
+ 2000 2005
+ 447 293
+ 427 2007
+ 296 383
+ 121 2009
+ 446 2010
+ 445 2011
+ 5 2012
+ 2008 2013
= 2014 1
+ 1 1993
+ 424 2016
spec 589 1993 595
+ 1999 2005
+ 424 2019
+ 2007 2013
+ 427 2021
= 2022 473
= 2021 1
+ 426 1990
+ 425 2025
+ 1 2026
+ 427 2027
+ 293 383
+ 296 2029
+ 121 2030
+ 446 2031
+ 445 2032
+ 5 2033
+ 447 2034
= 2035 1
+ 427 2026
+ 1 2037
+ 447 2033
+ 5 2039
= 2040 8
= 2039 1
+ 427 2025
+ 425 2043
+ 447 2032
+ 445 2045
= 2046 480
spec 642 1990 651
refl 2044
law 2049
subst 2047 2043 1992 2048 2050
spec 658 2025 659
subst 2042 2044 1993 2051 2052
refl 2038
law 2054
subst 2041 2037 1993 2053 2055
spec 592 2026 665
subst 2036 2038 2016 2056 2057
+ 296 2005
+ 427 2059
+ 293 2013
+ 447 2061
= 2062 493
= 2061 1
+ 296 2004
+ 1 2065
+ 293 2012
+ 5 2067
= 2068 8
= 2067 1
+ 296 2003
+ 425 2071
+ 293 2011
+ 445 2073
= 2074 480
= 2073 1
+ 296 2002
+ 426 2077
+ 293 2010
+ 446 2079
= 2080 487
= 2079 1
+ 296 2001
+ 106 2083
+ 293 2009
+ 121 2085
= 2086 122
+ 293 495
+ 296 507
= 2088 2089
+ 383 8
+ 383 1
+ 5 2092
= 2091 2093
all 2094
spec 34 296 304
spec 2095 121 2096
spec 2090 293 2097
refl 2084
law 2099
subst 2087 2083 1989 2098 2100
+ 293 122
+ 121 507
= 2102 2103
spec 2095 106 2096
spec 2104 2001 2105
subst 2082 2084 1990 2101 2106
refl 2078
law 2108
subst 2081 2077 1990 2107 2109
+ 293 487
+ 446 507
= 2111 2112
spec 2095 426 2096
spec 2113 2002 2114
subst 2076 2078 2025 2110 2115
refl 2072
law 2117
subst 2075 2071 2025 2116 2118
+ 293 480
+ 445 507
= 2120 2121
spec 2095 425 2096
spec 2122 2003 2123
subst 2070 2072 2026 2119 2124
refl 2066
law 2126
subst 2069 2065 2026 2125 2127
spec 2095 1 2096
spec 509 2004 2129
subst 2064 2066 2027 2128 2130
refl 2060
law 2132
subst 2063 2059 2027 2131 2133
+ 2007 1
+ 447 507
= 2135 2136
spec 742 296 743
spec 2137 2005 2138
subst 2024 2060 2028 2134 2139
subst 2024 2028 2016 2058 2140
refl 2020
law 2142
subst 2023 2019 2016 2141 2143
+ 2008 1
+ 427 2135
= 2145 2146
spec 757 1999 758
spec 2147 2005 2148
subst 2015 2020 2017 2144 2149
subst 2015 2017 1995 2018 2150
+ 2000 1933
+ 2008 1980
= 2153 2145
= 1980 1
+ 106 293
+ 1 2156
+ 1205 2157
+ 121 383
+ 5 2159
+ 1363 2160
= 2161 1
+ 1 2003
+ 425 2163
spec 937 2003 944
+ 1204 2157
+ 425 2166
+ 1362 2160
+ 445 2168
= 2169 480
= 2168 1
+ 1 2002
+ 426 2172
+ 446 8
+ 5 487
= 2174 2175
spec 1389 1 1390
spec 2176 2002 2177
+ 121 2157
+ 426 2179
+ 296 2160
+ 446 2181
= 2182 487
= 2181 1
+ 121 2156
+ 1 2185
+ 296 2159
+ 5 2187
= 2188 8
+ 296 122
+ 121 495
= 2190 2191
spec 510 106 511
spec 2192 293 2193
refl 2186
law 2195
subst 2189 2185 2002 2194 2196
spec 547 2156 548
subst 2184 2186 2172 2197 2198
refl 2180
law 2200
subst 2183 2179 2172 2199 2201
spec 1414 2157 1420
subst 2171 2180 2173 2202 2203
subst 2171 2173 2163 2178 2204
refl 2167
law 2206
subst 2170 2166 2163 2205 2207
spec 1429 2157 1430
subst 2162 2167 2164 2208 2209
subst 2162 2164 2005 2165 2210
+ 1205 1932
+ 1363 1979
= 2213 1427
= 1979 1
+ 2157 0
add0 2157
law 2217
+ 2157 1931
+ 2160 1978
+ 2160 1
= 2220 2221
= 1978 1
+ 121 296
* 2224 0
mul0 2224
law 2226
= 1978 779
+ 1 293
= 507 2229
spec 15 296 304
spec 2230 121 2231
refl 1931
law 2233
subst 2228 297 2224 2232 2234
subst 2223 2225 0 2227 2235
refl 2219
law 2237
subst 2222 1931 0 2236 2238
+ 1 1978
= 1979 2240
= 1977 1
* 2157 51
* 2160 51
= 2244 1
* 2156 51
+ 52 2246
* 2159 51
+ 837 2248
= 2249 1
+ 1 2246
+ 5 2248
= 2252 8
= 2248 1
* 293 51
+ 1090 2255
* 383 51
+ 1093 2257
= 2258 1
+ 106 2255
+ 121 2257
= 2261 122
spec 53 293 304
refl 2260
law 2264
subst 2262 2255 293 2263 2265
+ 1 2257
= 2258 2267
refl 2256
law 2269
subst 2268 1090 106 1099 2270
subst 2259 2260 2156 2266 2271
* 2159 1
+ 1112 1181
= 2273 2274
+ 296 5
* 2276 1
+ 1536 59
= 2277 2278
all 2279
spec 80 106 304
spec 2280 293 2281
spec 2275 51 2282
subst 2254 2256 2156 2272 2283
refl 2251
law 2285
subst 2253 2246 2156 2284 2286
+ 1 2248
= 2249 2288
refl 2247
law 2290
subst 2289 52 1 887 2291
subst 2250 2251 2157 2287 2292
* 2160 1
+ 59 2273
= 2294 2295
spec 79 2156 895
spec 2296 51 2297
subst 2245 2247 2157 2293 2298
= 1977 52
= 1967 1
+ 2156 1
+ 2159 5
= 2303 1
+ 106 2229
spec 720 293 721
+ 106 507
+ 383 5
+ 121 2308
= 2309 122
+ 1 383
= 2092 2311
spec 15 293 304
spec 2312 1 2313
refl 2307
law 2315
subst 2310 507 2229 2314 2316
+ 2159 1
+ 121 2092
= 2318 2319
+ 2276 1
= 2321 545
all 2322
spec 23 106 304
spec 2323 293 2324
spec 2320 1 2325
subst 2304 2307 2305 2317 2326
subst 2304 2305 2157 2306 2327
= 1967 13
spec 2312 106 2313
refl 295
law 2331
subst 2329 294 2156 2330 2332
subst 2301 2302 2157 2328 2333
refl 1930
law 2335
subst 2300 295 2157 2334 2336
subst 2242 2243 2157 2299 2337
refl 1932
law 2339
subst 2241 1930 2157 2338 2340
subst 2215 2219 2216 2239 2341
subst 2215 2216 2157 2218 2342
refl 2212
law 2344
subst 2214 1932 2157 2343 2345
+ 1 1979
= 1980 2347
= 1976 1
+ 1205 0
add0 1205
law 2351
+ 1205 354
+ 1363 387
= 2354 1427
refl 2353
law 2356
subst 2355 354 0 1581 2357
+ 1 387
= 1976 2359
refl 1929
law 2361
subst 2360 355 1205 1567 2362
subst 2349 2353 2350 2358 2363
subst 2349 2350 1205 2352 2364
subst 2348 1929 1205 2365 1983
subst 2155 2212 2158 2346 2366
subst 2155 2158 2005 2211 2367
refl 2152
law 2369
subst 2154 1933 2005 2368 2370
+ 1 1980
= 1996 2372
= 1923 1
+ 424 296
+ 427 2375
+ 447 473
+ 427 493
= 2377 2378
spec 649 424 650
spec 2379 296 2380
+ 427 1876
+ 447 1885
= 2383 493
= 1885 1
+ 296 424
spec 2230 424 2231
* 51 296
+ 2388 424
* 51 293
+ 2390 427
+ 1 427
= 2391 2392
spec 56 296 304
refl 2389
law 2395
subst 2393 2388 296 2394 2396
* 1803 1
+ 55 70
= 2398 2399
spec 915 5 916
spec 2400 296 2401
subst 2385 2389 2386 2397 2402
subst 2385 2386 2375 2387 2403
refl 2382
law 2405
subst 2384 1876 2375 2404 2406
+ 1 1885
= 1923 2408
refl 1877
law 2410
subst 2409 324 427 806 2411
subst 2374 2382 2376 2407 2412
subst 2374 2376 2000 2381 2413
refl 1973
law 2415
subst 2373 1877 2000 2414 2416
subst 1998 2152 2006 2371 2417
subst 1998 2006 1995 2151 2418
subst 1997 1973 1995 2419 2416
+ 426 293
+ 425 2421
+ 1 2422
+ 106 2224
+ 427 2424
+ 424 2425
+ 2423 2426
+ 446 383
+ 445 2428
+ 5 2429
+ 447 1989
+ 427 2431
+ 2430 2432
= 2433 1
+ 2422 2426
+ 1 2435
+ 2429 2432
+ 5 2437
= 2438 8
= 2437 1
+ 424 1992
+ 425 2441
spec 1370 1992 1371
+ 2421 2426
+ 425 2444
+ 2428 2432
+ 445 2446
= 2447 480
= 2446 1
+ 424 1991
+ 426 2450
spec 1383 1991 1391
+ 293 2426
+ 426 2453
+ 383 2432
+ 446 2455
= 2456 487
= 2455 1
+ 293 2425
+ 424 2459
+ 383 2431
+ 427 2461
= 2462 473
= 2461 1
+ 293 2424
+ 427 2465
+ 383 1989
+ 447 2467
= 2468 493
= 2467 1
+ 293 2224
+ 106 2471
+ 383 1988
+ 121 2473
= 2474 122
= 2473 1
+ 121 1964
+ 383 293
+ 296 2478
= 2479 495
spec 2312 296 2313
refl 2477
law 2482
subst 2480 1964 1988 2481 2483
+ 383 495
+ 296 2092
= 2485 2486
+ 643 8
+ 643 1
+ 5 2489
= 2488 2490
all 2491
spec 34 293 304
spec 2492 121 2493
spec 2487 296 2494
subst 2476 2477 1989 2484 2495
refl 2472
law 2497
subst 2475 2471 1989 2496 2498
+ 383 122
= 2500 2319
spec 2492 106 2493
spec 2501 2224 2502
subst 2470 2472 1990 2499 2503
refl 2466
law 2505
subst 2469 2465 1990 2504 2506
+ 383 493
+ 447 2092
= 2508 2509
spec 2492 427 2493
spec 2510 2424 2511
subst 2464 2466 1991 2507 2512
refl 2460
law 2514
subst 2463 2459 1991 2513 2515
+ 383 473
+ 427 2092
= 2517 2518
spec 2492 424 2493
spec 2519 2425 2520
subst 2458 2460 2450 2516 2521
refl 2454
law 2523
subst 2457 2453 2450 2522 2524
+ 2428 1
+ 446 2092
= 2526 2527
spec 1418 293 1419
spec 2528 2426 2529
subst 2449 2454 2451 2525 2530
subst 2449 2451 2441 2452 2531
refl 2445
law 2533
subst 2448 2444 2441 2532 2534
+ 2429 1
+ 445 2526
= 2536 2537
spec 963 2421 964
spec 2538 2426 2539
subst 2440 2445 2442 2535 2540
subst 2440 2442 1994 2443 2541
refl 2436
law 2543
subst 2439 2435 1994 2542 2544
+ 2430 1
+ 5 2536
= 2546 2547
spec 22 2422 1344
spec 2548 2426 2549
subst 2434 2436 1995 2545 2550
+ 2423 1938
+ 2430 1970
= 2553 2546
= 1970 1
+ 564 2224
+ 569 1988
= 2557 1
+ 438 2224
+ 424 2559
+ 448 1988
+ 427 2561
= 2562 473
spec 738 2224 744
refl 2560
law 2565
subst 2563 2559 2425 2564 2566
spec 753 2224 759
subst 2558 2560 2426 2567 2568
+ 564 1937
+ 569 1969
= 2571 751
= 1969 1
+ 2224 0
add0 2224
law 2575
+ 2224 1936
+ 1988 1968
+ 1988 1
= 2578 2579
= 1968 1
* 2157 0
mul0 2157
law 2583
= 1968 779
refl 1936
law 2586
subst 2585 295 2157 2334 2587
subst 2581 2582 0 2584 2588
refl 2577
law 2590
subst 2580 1936 0 2589 2591
+ 1 1968
= 1969 2593
= 1965 1
* 2224 51
* 1988 51
= 2597 1
+ 1093 1519
+ 1519 2255
= 2600 1
+ 121 1519
+ 296 2255
= 2603 495
spec 53 296 304
refl 2602
law 2606
subst 2604 1519 296 2605 2607
+ 1 2255
= 2600 2609
refl 2599
law 2611
subst 2610 1093 121 1525 2612
subst 2601 2602 2224 2608 2613
* 1988 1
+ 1536 1172
= 2615 2616
+ 293 5
* 2618 1
+ 1172 59
= 2619 2620
all 2621
spec 80 121 304
spec 2622 296 2623
spec 2617 51 2624
subst 2598 2599 2224 2614 2625
= 1965 52
refl 1935
law 2628
subst 2627 297 2224 2232 2629
subst 2595 2596 2224 2626 2630
refl 1937
law 2632
subst 2594 1935 2224 2631 2633
subst 2573 2577 2574 2592 2634
subst 2573 2574 2224 2576 2635
refl 2570
law 2637
subst 2572 1937 2224 2636 2638
+ 1 1969
= 1970 2640
= 1963 1
+ 564 0
add0 564
law 2644
+ 564 343
+ 569 410
= 2647 751
refl 2646
law 2649
subst 2648 343 0 1251 2650
+ 1 410
= 1963 2652
refl 1934
law 2654
subst 2653 348 564 1197 2655
subst 2642 2646 2643 2651 2656
subst 2642 2643 564 2645 2657
refl 1938
law 2659
subst 2641 1934 564 2658 2660
subst 2555 2570 2556 2639 2661
subst 2555 2556 2426 2569 2662
refl 2552
law 2664
subst 2554 1938 2426 2663 2665
+ 1 1970
= 1971 2667
= 1943 1
+ 2422 1
+ 2429 5
= 2671 1
+ 1 2421
+ 425 2673
spec 937 2421 944
+ 2421 1
+ 425 2676
+ 2428 5
+ 445 2678
= 2679 480
= 2678 1
+ 426 2229
spec 2176 293 2177
+ 426 507
+ 446 2308
= 2685 487
refl 2684
law 2687
subst 2686 507 2229 2314 2688
spec 2528 1 2529
subst 2681 2684 2682 2689 2690
subst 2681 2682 2673 2683 2691
refl 2677
law 2693
subst 2680 2676 2673 2692 2694
spec 2538 1 2539
subst 2672 2677 2674 2695 2696
subst 2672 2674 2423 2675 2697
= 1943 13
= 1921 1
+ 425 293
+ 2701 426
+ 445 383
+ 2703 446
= 2704 1
+ 293 426
+ 425 2706
+ 383 446
+ 445 2708
= 2709 480
spec 2312 426 2313
refl 2707
law 2712
subst 2710 2706 2421 2711 2713
+ 2703 1
+ 445 2092
= 2715 2716
spec 963 293 964
spec 2717 426 2718
subst 2705 2707 2422 2714 2719
+ 2701 320
+ 2703 398
= 2722 2715
refl 2721
law 2724
subst 2723 320 426 1032 2725
= 1921 1036
= 1882 1
+ 293 425
spec 2312 425 2313
+ 2390 425
* 51 383
+ 2732 445
+ 1 445
= 2733 2734
spec 56 293 304
refl 2731
law 2737
subst 2735 2390 293 2736 2738
spec 2400 293 2401
subst 2728 2731 2729 2739 2740
subst 2728 2729 2701 2730 2741
refl 1874
law 2743
subst 2727 1873 2701 2742 2744
subst 2700 2721 2702 2726 2745
subst 2700 2702 2422 2720 2746
refl 1875
law 2748
subst 2699 1874 2422 2747 2749
subst 2669 2670 2423 2698 2750
refl 1940
law 2752
subst 2668 1875 2423 2751 2753
subst 1972 2552 2427 2666 2754
subst 1972 2427 1995 2551 2755
subst 1972 1995 1973 2420 2756
subst 1972 1973 1941 1987 2757
mp 1942 1962 2758
intro 2759
+ 52 1978
+ 1976 2761
+ 1965 779
+ 1963 2763
= 2762 2764
= 1 1967
subst 2766 295 297 304 2332
+ 52 387
+ 1965 1978
+ 2768 2769
+ 411 779
+ 2771 2769
= 2770 2772
+ 348 354
+ 1935 1931
+ 2774 2775
refl 2776
law 2777
subst 2773 347 342 1673 2778
subst 2765 297 295 2767 2779
mp 1939 2760 2780
mp 1878 1928 2781
intro 2782
mp 1927 304 2783
intro 2784
gen 2785
mp 300 304 2786
intro 2787
dne 2788
mp 1881 1920 2789
mp 311 1872 2790
intro 2791
mp 303 304 2792
+ 1966 1
= 2794 1964
imp 2795 83
all 2796
imp 2797 83
spec 2796 1 304
* 1875 51
* 1877 0
+ 2800 2801
+ 349 2802
* 1877 51
* 1875 0
+ 2804 2805
+ 356 2806
= 2803 2807
+ 295 2807
+ 297 2807
= 2809 2810
+ 1967 1
+ 1964 1
= 2812 2813
= 1967 1964
imp 2814 2815
+ 643 296
+ 2817 17
+ 2818 1
= 2819 8
= 2818 5
imp 2820 2821
all 2822
spec 40 295 304
spec 2823 297 2824
spec 2816 2807 2825
mp 2811 2826 304
intro 2827
* 1923 51
* 1943 0
+ 2829 2830
+ 393 2831
+ 1967 2832
= 2833 1
+ 297 2803
+ 1964 2832
= 2813 2836
* 1943 51
* 1923 0
+ 2838 2839
+ 412 2840
= 1 2841
refl 2803
law 2843
subst 2842 2803 2807 304 2844
refl 2810
law 2846
subst 2837 2807 2803 2845 2847
+ 1964 2841
= 1 2849
= 2849 1
+ 427 2156
+ 426 2852
+ 425 2853
+ 424 2854
+ 1 2855
+ 2224 2856
+ 447 2159
+ 446 2858
+ 445 2859
+ 427 2860
+ 5 2861
+ 1988 2862
= 2863 1
+ 106 1988
+ 427 2865
+ 426 2866
+ 425 2867
+ 424 2868
+ 1 2869
+ 121 2870
+ 121 2029
+ 447 2872
+ 446 2873
+ 445 2874
+ 427 2875
+ 5 2876
+ 296 2877
= 2878 1
+ 121 2869
+ 1 2880
+ 296 2876
+ 5 2882
= 2883 8
= 2882 1
+ 121 2868
+ 424 2886
+ 296 2875
+ 427 2888
= 2889 473
= 2888 1
+ 121 2867
+ 425 2892
+ 296 2874
+ 445 2894
= 2895 480
= 2894 1
+ 121 2866
+ 426 2898
+ 296 2873
+ 446 2900
= 2901 487
= 2900 1
+ 121 2865
+ 427 2904
+ 296 2872
+ 447 2906
= 2907 493
spec 2192 1988 2193
refl 2905
law 2910
subst 2908 2904 1990 2909 2911
spec 505 2865 512
subst 2903 2905 1991 2912 2913
refl 2899
law 2915
subst 2902 2898 1991 2914 2916
spec 520 2866 521
subst 2897 2899 1992 2917 2918
refl 2893
law 2920
subst 2896 2892 1992 2919 2921
spec 529 2867 530
subst 2891 2893 1993 2922 2923
refl 2887
law 2925
subst 2890 2886 1993 2924 2926
spec 538 2868 539
subst 2885 2887 1994 2927 2928
refl 2881
law 2930
subst 2884 2880 1994 2929 2931
spec 547 2869 548
subst 2879 2881 1995 2932 2933
+ 296 2856
+ 121 2935
+ 293 2862
+ 296 2937
= 2938 495
= 2937 1
+ 296 2855
+ 1 2941
+ 293 2861
+ 5 2943
= 2944 8
= 2943 1
+ 296 2854
+ 424 2947
+ 293 2860
+ 427 2949
= 2950 473
= 2949 1
+ 296 2853
+ 425 2953
+ 293 2859
+ 445 2955
= 2956 480
= 2955 1
+ 296 2852
+ 426 2959
+ 293 2858
+ 446 2961
= 2962 487
= 2961 1
+ 296 2156
+ 427 2965
+ 293 2159
+ 447 2967
= 2968 493
spec 2104 293 2105
refl 2966
law 2971
subst 2969 2965 2865 2970 2972
+ 293 493
= 2974 2136
spec 2095 427 2096
spec 2975 2156 2976
subst 2964 2966 2866 2973 2977
refl 2960
law 2979
subst 2963 2959 2866 2978 2980
spec 2113 2852 2114
subst 2958 2960 2867 2981 2982
refl 2954
law 2984
subst 2957 2953 2867 2983 2985
spec 2122 2853 2123
subst 2952 2954 2868 2986 2987
refl 2948
law 2989
subst 2951 2947 2868 2988 2990
+ 293 473
+ 427 507
= 2992 2993
spec 2095 424 2096
spec 2994 2854 2995
subst 2946 2948 2869 2991 2996
refl 2942
law 2998
subst 2945 2941 2869 2997 2999
spec 509 2855 2129
subst 2940 2942 2870 3000 3001
refl 2936
law 3003
subst 2939 2935 2870 3002 3004
= 2579 2089
+ 2618 1
= 3007 506
all 3008
spec 23 121 304
spec 3009 296 3010
spec 3006 2856 3011
subst 2864 2936 2871 3005 3012
subst 2864 2871 1995 2934 3013
+ 2224 2803
+ 1988 2841
= 3016 2579
= 2841 1
+ 564 2423
+ 569 2430
= 3020 1
+ 1 2854
+ 424 3022
spec 589 2854 595
+ 438 2423
+ 424 3025
+ 448 2430
+ 427 3027
= 3028 473
= 3027 1
+ 426 2156
+ 425 3031
+ 1 3032
+ 427 3033
+ 446 2159
+ 445 3035
+ 5 3036
+ 447 3037
= 3038 1
+ 427 3032
+ 1 3040
+ 447 3036
+ 5 3042
= 3043 8
= 3042 1
+ 427 3031
+ 425 3046
+ 447 3035
+ 445 3048
= 3049 480
spec 642 2156 651
refl 3047
law 3052
subst 3050 3046 2853 3051 3053
spec 658 3031 659
subst 3045 3047 2854 3054 3055
refl 3041
law 3057
subst 3044 3040 2854 3056 3058
spec 592 3032 665
subst 3039 3041 3022 3059 3060
+ 106 2423
+ 427 3062
+ 121 2430
+ 447 3064
= 3065 493
= 3064 1
+ 106 2422
+ 1 3068
+ 121 2429
+ 5 3070
= 3071 8
= 3070 1
+ 106 2421
+ 425 3074
+ 121 2428
+ 445 3076
= 3077 480
spec 1325 293 1326
refl 3075
law 3080
subst 3078 3074 3031 3079 3081
spec 709 2421 712
subst 3073 3075 3032 3082 3083
refl 3069
law 3085
subst 3072 3068 3032 3084 3086
spec 720 2422 721
subst 3067 3069 3033 3087 3088
refl 3063
law 3090
subst 3066 3062 3033 3089 3091
spec 738 2423 744
subst 3030 3063 3034 3092 3093
subst 3030 3034 3022 3061 3094
refl 3026
law 3096
subst 3029 3025 3022 3095 3097
spec 753 2423 759
subst 3021 3026 3023 3098 3099
subst 3021 3023 2856 3024 3100
+ 564 2802
+ 569 2840
= 3103 751
= 2840 1
+ 2423 0
add0 2423
law 3107
+ 2423 2801
+ 2430 2839
= 3110 2546
= 2839 1
* 2000 0
mul0 2000
law 3114
= 2839 779
refl 2801
law 3117
subst 3116 1877 2000 2414 3118
subst 3112 3113 0 3115 3119
refl 3109
law 3121
subst 3111 2801 0 3120 3122
+ 1 2839
= 2840 3124
= 2838 1
* 2423 51
* 2430 51
= 3128 1
* 2422 51
+ 52 3130
* 2429 51
+ 837 3132
= 3133 1
+ 1 3130
+ 5 3132
= 3136 8
= 3132 1
* 2421 51
+ 845 3139
* 2428 51
+ 848 3141
= 3142 1
+ 425 3139
+ 445 3141
= 3145 480
= 3141 1
+ 846 2255
+ 849 2257
= 3149 1
+ 426 2255
+ 446 2257
= 3152 487
refl 3151
law 3154
subst 3153 2255 293 2263 3155
= 3149 2267
refl 3148
law 3158
subst 3157 846 426 855 3159
subst 3150 3151 2421 3156 3160
* 2428 1
+ 868 1181
= 3162 3163
spec 1543 293 1544
spec 3164 51 3165
subst 3147 3148 2421 3161 3166
refl 3144
law 3168
subst 3146 3139 2421 3167 3169
+ 1 3141
= 3142 3171
refl 3140
law 3173
subst 3172 845 425 861 3174
subst 3143 3144 2422 3170 3175
* 2429 1
+ 867 3162
= 3177 3178
spec 877 2421 878
spec 3179 51 3180
subst 3138 3140 2422 3176 3181
refl 3135
law 3183
subst 3137 3130 2422 3182 3184
+ 1 3132
= 3133 3186
refl 3131
law 3188
subst 3187 52 1 887 3189
subst 3134 3135 2423 3185 3190
* 2430 1
+ 59 3177
= 3192 3193
spec 79 2422 895
spec 3194 51 3195
subst 3129 3131 2423 3191 3196
= 2838 52
refl 2800
law 3199
subst 3198 1875 2423 2751 3200
subst 3126 3127 2423 3197 3201
refl 2802
law 3203
subst 3125 2800 2423 3202 3204
subst 3105 3109 3106 3123 3205
subst 3105 3106 2423 3108 3206
refl 3102
law 3208
subst 3104 2802 2423 3207 3209
+ 1 2840
= 2841 3211
subst 3212 349 564 1256 2844
subst 3018 3102 3019 3210 3213
subst 3018 3019 2856 3101 3214
refl 3015
law 3216
subst 3017 2803 2856 3215 3217
+ 1 2841
= 2849 3219
refl 2835
law 3221
subst 3220 297 2224 2232 3222
subst 2851 3015 2857 3218 3223
subst 2851 2857 1995 3014 3224
subst 2850 2835 1995 3225 3222
+ 427 2224
+ 426 3227
+ 425 3228
+ 424 3229
+ 2157 3230
+ 447 1988
+ 446 3232
+ 445 3233
+ 427 3234
+ 2160 3235
= 3236 1
+ 2156 3230
+ 1 3238
+ 2159 3235
+ 5 3240
= 3241 8
= 3240 1
+ 427 1989
+ 426 3244
+ 425 3245
+ 424 3246
+ 106 3247
+ 447 2030
+ 446 3249
+ 445 3250
+ 427 3251
+ 121 3252
= 3253 1
+ 106 3246
+ 424 3255
+ 121 3251
+ 427 3257
= 3258 473
= 3257 1
+ 106 3245
+ 425 3261
+ 121 3250
+ 445 3263
= 3264 480
= 3263 1
+ 106 3244
+ 426 3267
+ 121 3249
+ 446 3269
= 3270 487
spec 1317 1989 1318
refl 3268
law 3273
subst 3271 3267 1991 3272 3274
spec 1325 3244 1326
subst 3266 3268 1992 3275 3276
refl 3262
law 3278
subst 3265 3261 1992 3277 3279
spec 709 3245 712
subst 3260 3262 1993 3280 3281
refl 3256
law 3283
subst 3259 3255 1993 3282 3284
spec 1163 3246 1164
subst 3254 3256 1994 3285 3286
+ 293 3230
+ 106 3288
+ 383 3235
+ 121 3290
= 3291 122
= 3290 1
+ 293 3229
+ 424 3294
+ 383 3234
+ 427 3296
= 3297 473
= 3296 1
+ 293 3228
+ 425 3300
+ 383 3233
+ 445 3302
= 3303 480
= 3302 1
+ 293 3227
+ 426 3306
+ 383 3232
+ 446 3308
= 3309 487
= 3308 1
+ 427 2471
+ 447 2473
= 3313 493
refl 3312
law 3315
subst 3314 2471 1989 2496 3316
spec 2510 2224 2511
subst 3311 3312 3244 3317 3318
refl 3307
law 3320
subst 3310 3306 3244 3319 3321
+ 383 487
= 3323 2527
spec 2492 426 2493
spec 3324 3227 3325
subst 3305 3307 3245 3322 3326
refl 3301
law 3328
subst 3304 3300 3245 3327 3329
+ 383 480
= 3331 2716
spec 2492 425 2493
spec 3332 3228 3333
subst 3299 3301 3246 3330 3334
refl 3295
law 3336
subst 3298 3294 3246 3335 3337
spec 2519 3229 2520
subst 3293 3295 3247 3338 3339
refl 3289
law 3341
subst 3292 3288 3247 3340 3342
spec 2320 3230 2325
subst 3243 3289 3248 3343 3344
subst 3243 3248 1994 3287 3345
refl 3239
law 3347
subst 3242 3238 1994 3346 3348
+ 5 2318
= 2221 3350
spec 22 2156 1344
spec 3351 3230 3352
subst 3237 3239 1995 3349 3353
+ 2157 2807
+ 2160 2832
= 3356 2221
= 2832 1
+ 1205 2000
+ 1363 2008
= 3360 1
+ 424 3228
+ 425 3362
spec 1370 3228 1371
+ 1204 2000
+ 425 3365
+ 1362 2008
+ 445 3367
= 3368 480
= 3367 1
+ 424 3227
+ 426 3371
spec 1383 3227 1391
+ 121 2000
+ 426 3374
+ 296 2008
+ 446 3376
= 3377 487
= 3376 1
+ 121 1999
+ 424 3380
+ 296 2007
+ 427 3382
= 3383 473
spec 505 296 512
refl 3381
law 3386
subst 3384 3380 3227 3385 3387
spec 538 1999 539
subst 3379 3381 3371 3388 3389
refl 3375
law 3391
subst 3378 3374 3371 3390 3392
spec 1414 2000 1420
subst 3370 3375 3372 3393 3394
subst 3370 3372 3362 3373 3395
refl 3366
law 3397
subst 3369 3365 3362 3396 3398
spec 1429 2000 1430
subst 3361 3366 3363 3399 3400
subst 3361 3363 3230 3364 3401
+ 1205 2806
+ 1363 2831
= 3404 1427
= 2831 1
+ 2000 0
add0 2000
law 3408
+ 2000 2805
+ 2008 2830
= 3411 2145
= 2830 1
* 2423 0
mul0 2423
law 3415
= 2830 779
refl 2805
law 3418
subst 3417 1875 2423 2751 3419
subst 3413 3414 0 3416 3420
refl 3410
law 3422
subst 3412 2805 0 3421 3423
+ 1 2830
= 2831 3425
= 2829 1
* 2000 51
* 2008 51
= 3429 1
* 1999 51
+ 1079 3431
* 2007 51
+ 1082 3433
= 3434 1
+ 424 3431
+ 427 3433
= 3437 473
= 3433 1
+ 1082 1519
+ 1092 2255
= 3441 1
+ 427 1519
+ 447 2255
= 3444 493
refl 3443
law 3446
subst 3445 1519 296 2605 3447
= 3441 2609
refl 3440
law 3450
subst 3449 1082 427 1105 3451
subst 3442 3443 1999 3448 3452
* 2007 1
+ 1111 1172
= 3454 3455
spec 1119 296 1120
spec 3456 51 3457
subst 3439 3440 1999 3453 3458
refl 3436
law 3460
subst 3438 3431 1999 3459 3461
+ 1 3433
= 3434 3463
refl 3432
law 3465
subst 3464 1079 424 1129 3466
subst 3435 3436 2000 3462 3467
* 2008 1
+ 1135 3454
= 3469 3470
spec 1141 1999 1142
spec 3471 51 3472
subst 3430 3432 2000 3468 3473
= 2829 52
refl 2804
law 3476
subst 3475 1877 2000 2414 3477
subst 3427 3428 2000 3474 3478
refl 2806
law 3480
subst 3426 2804 2000 3479 3481
subst 3406 3410 3407 3424 3482
subst 3406 3407 2000 3409 3483
refl 3403
law 3485
subst 3405 2806 2000 3484 3486
+ 1 2831
= 2832 3488
refl 2807
law 3490
subst 3489 356 1205 1586 3491
subst 3358 3403 3359 3487 3492
subst 3358 3359 3230 3402 3493
refl 3355
law 3495
subst 3357 2807 3230 3494 3496
+ 1 2832
= 2833 3498
refl 2809
law 3500
subst 3499 295 2157 2334 3501
subst 2834 3355 3231 3497 3502
subst 2834 3231 1995 3354 3503
subst 2834 1995 2835 3226 3504
subst 2834 2835 2810 2848 3505
mp 2811 2828 3506
intro 3507
+ 52 2839
+ 412 3509
+ 2829 779
+ 393 3511
= 3510 3512
= 1 1943
subst 3514 1875 1877 304 2749
+ 2829 2839
+ 1666 3516
+ 1669 3516
= 3517 3518
+ 2804 2801
+ 1674 3520
refl 3521
law 3522
subst 3519 347 342 1673 3523
subst 3513 1877 1875 3515 3524
mp 2808 3508 3525
mp 298 2799 3526
intro 3527
mp 2798 304 3528
intro 3529
gen 3530
mp 1880 304 3531
intro 3532
dne 3533
intro 3534
imp 1894 1890
imp 1702 3536
imp 102 1901
imp 1725 3538
all 3539
imp 102 1909
imp 1743 3541
all 3542
all 3543
spec 259 296 304
spec 3544 121 3545
spec 3540 460 3546
spec 3537 312 3547
mp 1696 3548 1791
mp 311 3549 304
mp 1881 3535 3550
intro 3551
= 1819 285
imp 3553 83
all 3554
imp 3555 83
spec 3554 1 304
subst 1802 307 307 1807 304
= 1 1801
subst 3559 314 1809 1860 1858
subst 1805 1809 314 3560 1824
subst 1805 314 307 3558 3561
mp 308 3557 3562
intro 3563
mp 3556 304 3564
intro 3565
gen 3566
mp 317 304 3567
intro 3568
dne 3569
mp 311 3552 3570
intro 3571
imp 1717 1708
imp 1702 3573
imp 1735 168
imp 1725 3575
all 3576
imp 1753 168
imp 1743 3578
all 3579
all 3580
spec 283 296 304
spec 3581 121 3582
spec 3577 2 3583
spec 3574 312 3584
mp 1696 3585 1791
mp 330 3586 304
intro 3587
+ 400 1
= 3589 395
imp 3590 83
all 3591
imp 3592 83
spec 3591 1 304
* 287 51
* 288 0
+ 3595 3596
+ 1929 3597
* 288 51
* 287 0
+ 3599 3600
+ 1934 3601
= 3598 3602
+ 323 3602
+ 326 3602
= 3604 3605
+ 401 1
+ 395 1
= 3607 3608
= 401 395
imp 3609 3610
* 285 643
+ 3612 1950
s 3613
+ 3614 17
+ 3615 1
= 3616 8
= 3615 5
imp 3617 3618
all 3619
spec 40 323 304
spec 3620 326 3621
spec 3611 3602 3622
mp 3606 3623 304
intro 3624
* 333 51
* 365 0
+ 3626 3627
+ 1963 3628
+ 401 3629
= 3630 1
+ 326 3598
+ 395 3629
= 3608 3633
* 365 51
* 333 0
+ 3635 3636
+ 1976 3637
= 1 3638
refl 3598
law 3640
subst 3639 3598 3602 304 3641
refl 3605
law 3643
subst 3634 3602 3598 3642 3644
+ 395 3638
= 1 3646
= 3646 1
+ 426 428
+ 425 3649
+ 1 3650
+ 51 3651
+ 775 3652
+ 446 2224
+ 445 3654
+ 5 3655
+ 51 3656
+ 1149 3657
= 3658 1
+ 1 431
+ 51 3660
+ 424 3661
+ 447 2224
+ 446 3663
+ 445 3664
+ 5 3665
+ 51 3666
+ 427 3667
= 3668 1
+ 424 3660
+ 51 3670
+ 427 3666
+ 51 3672
= 3673 460
spec 589 431 595
refl 3671
law 3676
subst 3674 3670 433 3675 3677
spec 602 3660 603
subst 3669 3671 434 3678 3679
+ 427 3652
+ 424 3681
+ 447 3657
+ 427 3683
= 3684 473
= 3683 1
+ 427 3651
+ 51 3687
+ 447 3656
+ 51 3689
= 3690 460
= 3689 1
+ 427 3650
+ 1 3693
+ 447 3655
+ 5 3695
= 3696 8
= 3695 1
+ 427 3649
+ 425 3699
+ 447 3654
+ 445 3701
= 3702 480
spec 642 428 651
refl 3700
law 3705
subst 3703 3699 430 3704 3706
spec 658 3649 659
subst 3698 3700 431 3707 3708
refl 3694
law 3710
subst 3697 3693 431 3709 3711
spec 592 3650 665
subst 3692 3694 3660 3712 3713
refl 3688
law 3715
subst 3691 3687 3660 3714 3716
spec 673 3651 674
subst 3686 3688 3661 3717 3718
refl 3682
law 3720
subst 3685 3681 3661 3719 3721
= 1443 2378
spec 757 427 758
spec 3723 3652 3724
subst 3659 3682 3662 3722 3725
subst 3659 3662 434 3680 3726
+ 775 3598
+ 1149 3638
= 3729 1443
= 3638 1
+ 1205 1273
+ 1363 1280
= 3733 1
+ 1 3649
+ 51 3735
+ 425 3736
+ 5 3654
+ 51 3738
+ 445 3739
= 3740 1
+ 425 3735
+ 51 3742
+ 445 3738
+ 51 3744
= 3745 460
spec 937 3649 944
refl 3743
law 3748
subst 3746 3742 3651 3747 3749
spec 991 3735 992
subst 3741 3743 3652 3750 3751
+ 1204 1273
+ 425 3753
+ 1362 1280
+ 445 3755
= 3756 480
= 3755 1
+ 1 428
+ 51 3759
+ 426 3760
+ 5 2224
+ 51 3762
+ 446 3763
= 3764 1
+ 426 3759
+ 51 3766
+ 446 3762
+ 51 3768
= 3769 460
spec 2176 428 2177
refl 3767
law 3772
subst 3770 3766 3735 3771 3773
+ 446 460
+ 51 487
= 3775 3776
spec 1389 51 1390
spec 3777 3759 3778
subst 3765 3767 3736 3774 3779
+ 121 1273
+ 426 3781
+ 296 1280
+ 446 3783
= 3784 487
= 3783 1
+ 121 1272
+ 51 3787
+ 296 1279
+ 51 3789
= 3790 460
= 3789 1
+ 1 490
+ 5 297
= 3794 8
refl 3793
law 3796
subst 3795 490 428 499 3797
spec 547 106 548
subst 3792 3793 3759 3798 3799
refl 3788
law 3801
subst 3791 3787 3759 3800 3802
spec 556 1272 557
subst 3786 3788 3760 3803 3804
refl 3782
law 3806
subst 3785 3781 3760 3805 3807
spec 1414 1273 1420
subst 3758 3782 3761 3808 3809
subst 3758 3761 3736 3780 3810
refl 3754
law 3812
subst 3757 3753 3736 3811 3813
spec 1429 1273 1430
subst 3734 3754 3737 3814 3815
subst 3734 3737 3652 3752 3816
+ 1205 3597
+ 1363 3637
= 3819 1427
= 3637 1
+ 1273 0
add0 1273
law 3823
+ 1273 3596
+ 1280 3636
= 3826 1351
= 3636 1
* 121 0
mul0 121
law 3830
= 3636 779
refl 3596
law 3833
subst 3832 288 121 1265 3834
subst 3828 3829 0 3831 3835
refl 3825
law 3837
subst 3827 3596 0 3836 3838
+ 1 3636
= 3637 3840
= 3635 1
* 1273 51
* 1280 51
= 3844 1
* 1272 51
+ 825 3846
* 1279 51
+ 825 3848
= 3849 1
+ 51 3846
+ 51 3848
= 3852 460
= 3848 1
+ 52 1090
+ 837 1093
= 3856 1
+ 1 1090
+ 5 1093
= 3859 8
refl 3858
law 3861
subst 3860 1090 106 1099 3862
= 3856 1103
refl 3855
law 3865
subst 3864 52 1 887 3866
subst 3857 3858 1272 3863 3867
* 1279 1
+ 59 1112
= 3869 3870
spec 79 106 895
spec 3871 51 3872
subst 3854 3855 1272 3868 3873
refl 3851
law 3875
subst 3853 3846 1272 3874 3876
+ 1 3848
= 3849 3878
refl 3847
law 3880
subst 3879 825 51 904 3881
subst 3850 3851 1273 3877 3882
* 1280 1
+ 55 3869
= 3884 3885
spec 915 1272 916
spec 3886 51 3887
subst 3845 3847 1273 3883 3888
= 3635 52
refl 3595
law 3891
subst 3890 287 1273 1649 3892
subst 3842 3843 1273 3889 3893
refl 3597
law 3895
subst 3841 3595 1273 3894 3896
subst 3821 3825 3822 3839 3897
subst 3821 3822 1273 3824 3898
refl 3818
law 3900
subst 3820 3597 1273 3899 3901
+ 1 3637
= 3638 3903
subst 3904 1929 1205 2365 3641
subst 3731 3818 3732 3902 3905
subst 3731 3732 3652 3817 3906
refl 3728
law 3908
subst 3730 3598 3652 3907 3909
+ 1 3638
= 3646 3911
refl 3632
law 3913
subst 3912 326 775 811 3914
subst 3648 3728 3653 3910 3915
subst 3648 3653 434 3727 3916
subst 3647 3632 434 3917 3914
+ 424 429
+ 567 3919
+ 427 3663
+ 572 3921
= 3922 1
+ 566 3919
+ 51 3924
+ 571 3921
+ 51 3926
= 3927 460
= 3926 1
+ 565 3919
+ 1 3930
+ 570 3921
+ 5 3932
= 3933 8
= 3932 1
+ 424 430
+ 425 3936
spec 1370 430 1371
+ 426 3919
+ 425 3939
+ 446 3921
+ 445 3941
= 3942 480
spec 1383 429 1391
refl 3940
law 3945
subst 3943 3939 3936 3944 3946
spec 960 3919 965
subst 3935 3940 3937 3947 3948
subst 3935 3937 432 3938 3949
refl 3931
law 3951
subst 3934 3930 432 3950 3952
+ 571 1
+ 5 958
= 3954 3955
spec 22 565 1344
spec 3956 3919 3957
subst 3929 3931 433 3953 3958
refl 3925
law 3960
subst 3928 3924 433 3959 3961
+ 51 3954
= 772 3963
spec 977 566 978
spec 3964 3919 3965
subst 3923 3925 434 3962 3966
+ 567 3602
+ 572 3629
= 3969 772
= 3629 1
+ 564 121
+ 569 296
= 3973 1
+ 438 121
+ 424 3975
+ 448 296
+ 427 3977
= 3978 473
spec 738 121 744
refl 3976
law 3981
subst 3979 3975 429 3980 3982
spec 753 121 759
subst 3974 3976 3919 3983 3984
+ 564 3601
+ 569 3628
= 3987 751
= 3628 1
add0 121
law 3990
+ 121 3600
+ 296 3627
= 3993 495
= 3627 1
* 1273 0
mul0 1273
law 3997
= 3627 779
refl 3600
law 4000
subst 3999 287 1273 1649 4001
subst 3995 3996 0 3998 4002
refl 3992
law 4004
subst 3994 3600 0 4003 4005
+ 1 3627
= 3628 4007
= 3626 1
= 3626 52
refl 3599
law 4011
subst 4010 288 121 1265 4012
subst 4009 1093 121 1525 4013
refl 3601
law 4015
subst 4008 3599 121 4014 4016
subst 3989 3992 1625 4006 4017
subst 3989 1625 121 3991 4018
refl 3986
law 4020
subst 3988 3601 121 4019 4021
+ 1 3628
= 3629 4023
refl 3602
law 4025
subst 4024 1934 564 2658 4026
subst 3971 3986 3972 4022 4027
subst 3971 3972 3919 3985 4028
refl 3968
law 4030
subst 3970 3602 3919 4029 4031
+ 1 3629
= 3630 4033
refl 3604
law 4035
subst 4034 323 567 1054 4036
subst 3631 3968 3920 4032 4037
subst 3631 3920 434 3967 4038
subst 3631 434 3632 3918 4039
subst 3631 3632 3605 3645 4040
mp 3606 3625 4041
intro 4042
+ 52 3636
+ 1976 4044
+ 3626 779
+ 1963 4046
= 4045 4047
= 1 365
subst 4049 287 288 304 1647
+ 3626 3636
+ 2768 4051
+ 2771 4051
= 4052 4053
+ 3599 3596
+ 2774 4055
refl 4056
law 4057
subst 4054 347 342 1673 4058
subst 4048 288 287 4050 4059
mp 3603 4043 4060
mp 327 3594 4061
intro 4062
mp 3593 304 4063
intro 4064
gen 4065
mp 291 304 4066
intro 4067
dne 4068
mp 330 3588 4069
mp 318 3572 4070
intro 4071
mp 302 2793 4072
intro 4073
intro 4074
intro 4075
gen 4076
gen 4077
gen 4078
gen 4079
gen 4080
gen 4081
intro 4082
= 17 1
imp 4084 83
= 240 5
imp 4086 83
all 4087
imp 4088 83
imp 4085 4089
imp 115 4090
spec 192 5 304
spec 4091 1 4092
mp 102 4093 304
* 106 296
+ 4095 245
s 4096
+ 4097 1
= 4098 5
imp 4099 83
all 4100
imp 4101 83
= 246 1
imp 4103 83
imp 4102 4104
spec 171 228 304
spec 4105 231 4106
mp 272 4107 304
* 1 121
+ 4109 226
+ 248 229
= 4110 4111
= 1 17
refl 5
law 4114
subst 4113 5 1 304 4115
+ 229 227
refl 4117
law 4118
subst 4112 1 5 4116 4119
mp 232 4108 4120
intro 4121
mp 169 4094 4122
intro 4123
s 121
+ 4125 1
= 4126 296
imp 4127 83
all 4128
imp 4129 83
+ 4095 248
+ 4131 1
* 106 121
+ 424 4133
= 4132 4134
imp 4135 83
all 4136
imp 4137 83
imp 4138 115
imp 4130 4139
+ 782 1
= 4141 565
imp 4142 83
all 4143
imp 4144 83
imp 4145 102
imp 1696 4146
all 4147
= 240 383
imp 4149 83
all 4150
imp 4151 83
+ 445 226
+ 4153 1
+ 1712 249
= 4154 4155
imp 4156 83
all 4157
imp 4158 83
imp 4159 102
imp 4152 4160
all 4161
all 4162
spec 265 106 304
spec 4163 17 4164
spec 4148 5 4165
spec 4140 1 4166
mp 244 4167 304
= 247 267
imp 4169 83
all 4170
imp 4171 83
+ 4096 1
= 4173 4097
imp 4174 83
all 4175
imp 4176 83
= 4173 5
imp 4178 83
all 4179
imp 4180 83
imp 4102 4181
imp 4177 4182
* 121 293
+ 4184 4095
+ 4185 1
= 4186 17
imp 4187 83
all 4188
imp 4189 83
= 4186 5
imp 4191 83
all 4192
imp 4193 83
imp 102 4194
imp 4190 4195
all 4196
s 228
spec 119 228 304
spec 4197 4198 4199
spec 4183 231 4200
spec 96 228 304
mp 4172 4201 4202
mp 272 4203 304
mp 254 4168 4204
mp 102 4124 4205
intro 4206
intro 4207
gen 4208
gen 4209
gen 4210
gen 4211
mp 284 4083 4212
intro 4213
imp 232 83
imp 4104 4102
imp 4181 4216
spec 192 228 304
spec 4217 231 4218
mp 254 4219 304
imp 4089 4085
spec 171 5 304
spec 4221 1 4222
mp 168 4223 304
= 121 106
imp 4225 83
+ 245 229
+ 4109 249
= 4227 4228
imp 4229 4084
imp 4226 4230
= 296 121
imp 4232 83
+ 424 4109
* 1 296
+ 4235 248
= 4234 4236
imp 4237 98
imp 4233 4238
all 4239
= 293 17
imp 4241 83
+ 425 227
+ 790 230
= 4243 4244
imp 4245 98
imp 4242 4246
all 4247
all 4248
spec 237 106 304
spec 4249 17 4250
spec 4240 5 4251
spec 4231 1 4252
mp 225 4253 304
mp 232 4254 304
mp 98 4224 4255
intro 4256
mp 4215 4220 4257
intro 4258
imp 115 4138
imp 4130 4260
imp 102 4145
imp 1696 4262
all 4263
imp 102 4159
imp 4152 4265
all 4266
all 4267
spec 259 106 304
spec 4268 17 4269
spec 4264 5 4270
spec 4261 1 4271
mp 244 4272 304
= 25 150
imp 4274 83
all 4275
imp 4276 83
= 107 239
imp 4278 83
all 4279
imp 4280 83
imp 4089 115
imp 4281 4282
= 122 17
imp 4284 83
all 4285
imp 4286 83
= 122 5
imp 4288 83
all 4289
imp 4290 83
imp 102 4291
imp 4287 4292
all 4293
spec 119 5 304
spec 4294 6 4295
spec 4283 1 4296
spec 96 5 304
mp 4277 4297 4298
mp 168 4299 304
mp 102 4273 4300
mp 254 4259 4301
intro 4302
= 17 106
= 4126 5
imp 4305 83
all 4306
imp 4307 83
= 106 1
imp 4309 83
imp 4308 4310
spec 171 17 304
spec 4311 106 4312
mp 244 4313 304
= 1 121
refl 106
law 4316
subst 4315 106 17 304 4317
mp 4304 4314 4318
intro 4319
mp 225 4303 4320
intro 4321
intro 4322
gen 4323
gen 4324
gen 4325
gen 4326
mp 278 4214 4327
intro 4328
+ 106 175
= 4330 121
+ 249 226
+ 202 4332
= 4333 246
+ 203 4332
= 4335 250
+ 4133 245
+ 213 4337
+ 4338 1
+ 215 4337
= 4339 4340
imp 4341 83
all 4342
imp 4343 83
* 121 6
+ 4345 1
= 4346 213
imp 4347 83
all 4348
imp 4349 83
imp 4350 126
* 296 6
+ 4352 1
= 4353 215
imp 4354 83
all 4355
imp 4356 83
= 495 17
imp 4358 83
all 4359
imp 4360 83
imp 4357 4361
all 4362
spec 222 17 304
spec 4363 5 4364
spec 4351 1 4365
mp 219 4366 304
intro 4367
* 121 150
+ 4369 5
+ 4370 1
* 106 150
+ 4372 5
= 4371 4373
imp 4374 83
all 4375
imp 4376 83
+ 4369 1
= 4378 4372
imp 4379 83
all 4380
imp 4381 83
imp 4377 4382
* 296 239
+ 4384 5
+ 4385 1
= 4386 18
imp 4387 83
all 4388
imp 4389 83
+ 4384 1
= 4391 17
imp 4392 83
all 4393
imp 4394 83
imp 4390 4395
all 4396
spec 148 202 304
spec 4397 203 4398
spec 4383 4332 4399
mp 4344 4400 304
mp 219 4368 4401
intro 4402
* 121 296
+ 4404 4095
+ 4372 4405
= 8 4406
imp 4407 83
all 4408
imp 4409 83
= 1 4338
refl 4333
law 4412
subst 4411 4333 246 304 4413
= 1 4340
refl 4335
law 4416
subst 4415 4335 250 304 4417
subst 4194 250 4335 4418 304
subst 4410 246 4333 4414 4419
mp 4344 4403 4420
intro 4421
+ 70 4133
= 4340 4423
+ 121 6
= 1 4425
refl 4330
law 4427
subst 4426 4330 121 304 4428
subst 1766 121 4330 4429 1772
= 4340 1
+ 226 249
+ 5 4432
+ 64 4433
* 5 4330
+ 4435 249
* 17 4425
+ 4437 4133
= 1 4438
= 4438 1
+ 5 226
+ 64 4441
+ 4442 249
+ 17 245
+ 230 4444
+ 4445 4133
= 4446 1
+ 4441 249
+ 64 4448
+ 4444 4133
+ 230 4450
+ 230 1
= 4451 4452
+ 4444 1
+ 245 1
+ 17 4455
= 4454 4456
+ 106 8
= 141 4458
all 4459
spec 23 5 304
spec 4460 226 4461
spec 4457 249 4462
refl 4449
law 4464
subst 4453 4448 4433 4463 4465
+ 4445 1
+ 230 4454
= 4467 4468
+ 249 5
+ 4470 1
+ 249 8
= 4471 4472
all 4473
spec 23 64 304
spec 4474 4441 4475
spec 4469 249 4476
subst 4447 4449 4434 4466 4477
+ 1 4133
= 4438 4479
= 4437 1
* 5 1273
* 17 1280
= 4483 1
+ 64 226
+ 5 4485
+ 17 4452
+ 230 25
= 4487 4488
+ 5 107
= 4458 4490
all 4491
spec 34 5 304
spec 4492 64 4493
spec 4489 226 4494
* 5 1272
+ 837 4496
* 17 51
* 17 1279
+ 4498 4499
= 4500 1
+ 5 4496
+ 17 4499
= 4503 25
= 4499 1
+ 59 226
+ 69 245
+ 1 245
= 4507 4508
= 70 227
spec 66 5 304
spec 4510 1 4511
refl 4506
law 4513
subst 4509 59 64 4512 4514
* 106 8
* 106 1
+ 129 4517
= 4516 4518
all 4519
spec 74 5 304
spec 4520 1 4521
spec 72 106 4522
subst 4505 4506 4485 4515 4523
refl 4502
law 4525
subst 4504 4496 4485 4524 4526
+ 1 4499
= 4500 4528
spec 53 5 304
refl 4497
law 4531
subst 4529 837 5 4530 4532
subst 4501 4502 4486 4527 4533
* 17 460
+ 4498 70
= 4535 4536
spec 4520 51 4521
spec 4537 1272 4538
subst 4484 4497 4486 4534 4539
subst 4484 4486 4442 4495 4540
= 4437 70
= 4425 1
+ 106 460
+ 121 305
= 4545 1
spec 729 1 730
subst 4546 1603 1273 1610 4547
= 4425 122
= 6 1
+ 1 51
spec 15 1 304
spec 14 51 4552
= 1 1830
= 1830 1
+ 1 0
s 4556
= 1836 175
add0 1
law 4559
refl 4557
law 4561
subst 4558 4556 1 4560 4562
addS 1 0
law 4564
subst 4555 4557 175 4563 4565
refl 4551
law 4567
subst 4554 4551 175 4566 4568
subst 4550 4551 460 4553 4569
subst 4549 175 460 4570 4428
subst 4543 4544 1273 4548 4571
refl 4435
law 4573
subst 4542 4330 1273 4572 4574
subst 4481 4482 4442 4541 4575
refl 4436
law 4577
subst 4480 4435 4442 4576 4578
subst 4440 4443 4434 4478 4579
subst 4439 4436 4434 4580 4578
+ 64 5
+ 4582 4432
+ 230 17
+ 4584 1
= 4585 4488
spec 4474 5 4475
spec 4586 4432 4587
+ 4582 4332
+ 4584 4337
= 4590 4585
+ 4133 1
= 4592 4479
spec 15 249 304
spec 4593 226 4594
refl 4589
law 4596
subst 4591 4332 4432 4595 4597
+ 1 4337
= 4340 4599
= 215 1
* 5 460
* 17 305
= 4603 1
+ 5 64
spec 1813 64 1814
+ 837 59
+ 4498 69
= 4608 1
+ 5 59
+ 17 69
= 4611 25
refl 4610
law 4613
subst 4612 59 64 4512 4614
+ 1 69
= 4608 4616
refl 4607
law 4618
subst 4617 837 5 4530 4619
subst 4609 4610 4605 4615 4620
spec 4537 1 4538
subst 4604 4607 4605 4621 4622
subst 4604 4605 4582 4606 4623
= 215 70
refl 203
law 4626
subst 4625 175 460 4570 4627
subst 4601 4602 4582 4624 4628
subst 4600 203 4582 4629 4417
subst 4431 4589 4583 4598 4630
subst 4431 4583 4434 4588 4631
subst 4431 4434 4436 4581 4632
subst 4424 4330 121 4430 4633
mp 4336 4422 4634
intro 4635
+ 4517 245
= 4338 4637
= 4338 1
+ 17 249
+ 226 4640
+ 227 4641
* 17 4330
+ 4643 226
* 106 4425
+ 4645 245
= 1 4646
= 4646 1
+ 227 4640
+ 4649 226
+ 106 4133
+ 226 4651
+ 4652 245
= 4653 1
+ 4640 226
+ 227 4655
+ 4651 245
+ 226 4657
+ 226 1
= 4658 4659
= 4657 1
+ 17 4432
+ 106 4455
+ 245 107
= 4663 4664
all 720
spec 34 17 304
spec 4666 226 4667
spec 4665 249 4668
+ 17 4332
+ 106 4337
= 4671 107
refl 4670
law 4673
subst 4672 4332 4432 4595 4674
+ 4651 1
+ 106 4592
= 4676 4677
+ 1604 1
= 4679 718
all 4680
spec 23 17 304
spec 4681 249 4682
spec 4678 226 4683
subst 4661 4670 4662 4675 4684
subst 4661 4662 4641 4669 4685
refl 4656
law 4687
subst 4660 4655 4641 4686 4688
+ 4652 1
+ 226 4676
= 4690 4691
+ 245 5
+ 4693 1
+ 245 8
= 4694 4695
all 4696
spec 23 227 304
spec 4697 4640 4698
spec 4692 226 4699
subst 4654 4656 4642 4689 4700
= 4646 4508
= 4645 1
* 17 1273
* 106 1280
= 4705 1
+ 227 249
+ 17 4707
+ 106 4659
+ 226 107
= 4709 4710
spec 4666 227 4667
spec 4711 249 4712
* 17 1272
+ 4498 4714
* 106 1279
+ 1090 4716
= 4717 1
+ 17 4714
+ 106 4716
= 4720 107
= 4716 1
+ 70 249
+ 129 4133
= 4724 4479
= 4517 229
spec 66 17 304
spec 4726 1 4727
refl 4723
law 4729
subst 4725 70 227 4728 4730
* 121 8
* 121 5
+ 4733 1112
= 4732 4734
all 4735
spec 74 17 304
spec 4736 1 4737
spec 4519 106 4738
subst 4722 4723 4707 4731 4739
refl 4719
law 4741
subst 4721 4714 4707 4740 4742
+ 1 4716
= 4717 4744
spec 53 17 304
refl 4715
law 4747
subst 4745 4498 17 4746 4748
subst 4718 4719 4708 4743 4749
* 106 460
+ 1090 4517
= 4751 4752
spec 4736 51 4737
spec 4753 1272 4754
subst 4706 4715 4708 4750 4755
subst 4706 4708 4649 4713 4756
= 4645 4517
refl 4643
law 4759
subst 4758 4330 1273 4572 4760
subst 4703 4704 4649 4757 4761
refl 4644
law 4763
subst 4702 4643 4649 4762 4764
subst 4648 4650 4642 4701 4765
subst 4647 4644 4642 4766 4764
+ 227 17
+ 4768 4432
+ 226 106
+ 245 4133
+ 4770 4771
= 4772 1
+ 227 4662
+ 106 4771
+ 226 4775
= 4776 4659
refl 4774
law 4778
subst 4777 4662 4641 4669 4779
+ 4770 1
= 4781 4710
spec 4697 17 4698
spec 4782 4432 4783
subst 4773 4774 4642 4780 4784
+ 4768 4332
+ 4770 4337
= 4787 4781
refl 4786
law 4789
subst 4788 4332 4432 4595 4790
= 4338 4599
= 213 1
* 106 305
= 4794 1
+ 17 227
= 107 1272
spec 15 17 304
spec 4797 227 4798
+ 1090 129
= 4800 1
+ 17 70
+ 106 129
= 4803 107
refl 4802
law 4805
subst 4804 70 227 4728 4806
+ 1 129
= 4800 4808
refl 4536
law 4810
subst 4809 4498 17 4746 4811
subst 4801 4802 4796 4807 4812
spec 4753 1 4754
subst 4795 4536 4796 4813 4814
subst 4795 4796 4768 4799 4815
= 213 4517
refl 202
law 4818
subst 4817 175 460 4570 4819
subst 4793 4535 4768 4816 4820
subst 4792 202 4768 4821 4413
subst 4639 4786 4769 4791 4822
subst 4639 4769 4642 4785 4823
subst 4639 4642 4644 4767 4824
subst 4638 4330 121 4430 4825
mp 4334 4636 4826
intro 4827
+ 4125 5
= 1 4829
= 4829 1
= 4829 13
= 4125 1
subst 4833 1618 1598 1619 1638
refl 240
law 4835
subst 4832 239 1598 4834 4836
subst 4831 1599 1273 1615 4837
subst 4830 240 1273 4838 4836
subst 4543 1273 240 4839 4572
subst 4543 240 121 304 4840
mp 4331 4828 4841
mp 111 304 4842
intro 4843
gen 4844
mp 243 304 4845
intro 4846
dne 4847
intro 4848
intro 4849
gen 4850
gen 4851
gen 4852
gen 4853
mp 266 4329 4854
intro 4855
+ 426 4133
= 4173 4857
imp 4858 83
all 4859
imp 4860 83
+ 446 4404
= 4186 4862
imp 4863 83
all 4864
imp 4865 83
* 1 6
+ 4096 4867
= 4868 4857
spec 4864 4867 304
+ 1112 4095
* 5 150
+ 4871 4872
+ 4517 4404
= 4873 4874
+ 296 150
= 1 4876
refl 4425
law 4878
subst 4877 4425 296 304 4879
subst 1781 296 4425 4880 1788
* 121 4876
+ 4882 4235
+ 4883 4872
* 1 4876
+ 4885 4404
= 4884 4886
= 1 106
= 1 1604
refl 107
law 4890
subst 4889 107 17 304 4891
refl 17
law 4893
subst 4888 17 107 4892 4894
* 1604 296
+ 4882 4896
+ 4897 4872
= 4898 1
+ 4133 4133
+ 106 4900
+ 226 4901
+ 4109 4902
+ 64 4903
+ 1 4904
* 107 4425
+ 4906 4133
* 1604 4876
+ 4908 4404
= 1 4909
= 4909 1
+ 4109 4652
+ 64 4912
+ 1 4913
+ 4914 4133
+ 121 4404
+ 245 4916
+ 424 4917
+ 230 4918
+ 5 4919
+ 4920 4404
= 4921 1
+ 4913 4133
+ 1 4923
+ 4919 4404
+ 5 4925
= 4926 8
= 4925 1
+ 4912 4133
+ 64 4929
+ 4918 4404
+ 230 4931
= 4932 4452
= 4931 1
+ 4652 4133
+ 4109 4935
+ 4917 4404
+ 424 4937
+ 424 1
= 4938 4939
= 4937 1
+ 4651 4133
+ 226 4942
+ 4916 4404
+ 245 4944
= 4945 4455
+ 4916 1
+ 4404 1
+ 121 4948
= 4947 4949
spec 2323 4133 2324
spec 4950 4133 4951
refl 4943
law 4953
subst 4946 4942 4901 4952 4954
+ 4917 1
+ 245 4947
= 4956 4957
+ 4095 5
+ 4959 1
+ 4095 8
= 4960 4961
all 4962
spec 23 226 304
spec 4963 4651 4964
spec 4958 4133 4965
subst 4941 4943 4902 4955 4966
refl 4936
law 4968
subst 4940 4935 4902 4967 4969
+ 4918 1
+ 424 4956
= 4971 4972
+ 427 5
+ 4974 1
= 4975 587
all 4976
spec 23 4109 304
spec 4977 4652 4978
spec 4973 4133 4979
subst 4934 4936 4903 4970 4980
refl 4930
law 4982
subst 4933 4929 4903 4981 4983
+ 4919 1
+ 230 4971
= 4985 4986
spec 4474 4912 4475
spec 4987 4133 4988
subst 4928 4930 4904 4984 4989
refl 4924
law 4991
subst 4927 4923 4904 4990 4992
+ 4920 1
+ 5 4985
= 4994 4995
spec 22 4913 1344
spec 4996 4133 4997
subst 4922 4924 4905 4993 4998
+ 1 4404
= 4909 5000
= 4908 1
* 1272 1280
+ 17 296
+ 51 5004
* 1279 5005
= 5006 1
+ 64 4109
+ 1 5008
+ 5009 4652
+ 230 424
+ 5 5011
+ 5012 4917
= 5013 1
+ 5008 4652
+ 1 5015
+ 5011 4917
+ 5 5017
= 5018 8
+ 5011 1
+ 230 4939
= 5020 5021
spec 4474 4109 4475
spec 5022 4652 5023
refl 5016
law 5025
subst 5019 5015 4913 5024 5026
+ 5012 1
+ 5 5020
= 5028 5029
spec 22 5008 1344
spec 5030 4652 5031
subst 5014 5016 4914 5027 5032
* 1 1280
+ 5034 4705
* 5 5005
* 121 5005
+ 5036 5037
= 5038 1
+ 5009 4705
+ 5012 5037
= 5041 5028
= 5037 1
+ 226 4133
+ 106 5044
+ 121 4455
+ 245 122
= 5046 5047
spec 710 226 711
spec 5048 4133 5049
* 121 5004
+ 1093 5051
= 5052 1
+ 121 5051
= 5054 122
= 5051 1
+ 127 4404
= 5057 5000
= 1112 4109
spec 66 106 304
spec 5059 5 5060
refl 4724
law 5062
subst 5058 129 226 5061 5063
* 121 25
+ 127 1112
= 5065 5066
* 296 8
+ 345 1536
= 5068 5069
all 5070
spec 74 106 304
spec 5071 5 5072
spec 5067 121 5073
subst 5056 4724 5044 5064 5074
refl 4720
law 5076
subst 5055 4716 5044 5075 5077
+ 1 5051
= 5052 5079
refl 4717
law 5081
subst 5080 1090 106 1099 5082
subst 5053 4720 5045 5078 5083
* 121 460
+ 1093 1112
= 5085 5086
spec 5071 51 5072
spec 5087 1279 5088
subst 5043 4717 5045 5084 5089
subst 5043 5045 4652 5050 5090
refl 5040
law 5092
subst 5042 4705 4652 5091 5093
+ 1 5037
= 5038 5095
= 5036 1
* 1 1279
+ 52 5098
* 5 5004
+ 837 5100
= 5101 1
+ 1 5098
+ 5 5100
= 5104 8
* 5 25
+ 230 59
= 5106 5107
spec 74 1 304
spec 73 5 5109
spec 5108 121 5110
refl 5103
law 5112
subst 5105 5098 5008 5111 5113
+ 1 5100
= 5101 5115
refl 5099
law 5117
subst 5116 52 1 887 5118
subst 5102 5103 5009 5114 5119
= 4602 4607
spec 73 51 5109
spec 5121 1279 5122
subst 5097 5099 5009 5120 5123
refl 5035
law 5125
subst 5096 5034 5009 5124 5126
subst 5039 5040 5010 5094 5127
spec 3871 1280 3872
subst 5007 5035 5010 5128 5129
subst 5007 5010 4914 5033 5130
* 1272 4425
* 1279 4876
= 5133 3869
= 4876 1
+ 296 1803
= 5136 1
+ 296 17
+ 51 5138
= 5139 460
spec 497 5 498
refl 1605
law 5142
subst 5140 1604 1279 5141 5143
spec 556 5 557
subst 5137 1605 1280 5144 5145
= 4876 495
= 150 1
subst 5148 1830 305 1831 1850
subst 5147 6 305 5149 4879
subst 5135 4545 1280 5146 5150
refl 5132
law 5152
subst 5134 4425 1280 5151 5153
= 4908 4885
refl 4906
law 5156
subst 5155 107 1272 1607 5157
subst 5002 5132 5003 5154 5158
subst 5002 5003 4914 5131 5159
refl 4907
law 5161
subst 5001 4906 4914 5160 5162
subst 4911 4915 4905 4999 5163
subst 4910 4907 4905 5164 5162
+ 1 64
+ 4903 5166
+ 4404 4404
+ 121 5168
+ 245 5169
+ 424 5170
+ 5 230
+ 5171 5172
= 5173 1
+ 64 4902
+ 1 5175
+ 4109 5176
+ 230 5170
+ 5 5178
+ 424 5179
= 5180 1
+ 4109 5175
+ 1 5182
+ 424 5178
+ 5 5184
= 5185 8
+ 424 4452
= 5187 5021
all 589
spec 34 4109 304
spec 5189 64 5190
spec 5188 4902 5191
refl 5183
law 5193
subst 5186 5182 4904 5192 5194
+ 424 8
+ 5 4939
= 5196 5197
spec 5189 1 5190
spec 5198 5175 5199
subst 5181 5183 4905 5195 5200
+ 4902 5166
+ 4109 5202
+ 5170 5172
+ 424 5204
= 5205 4939
= 5204 1
+ 64 4901
+ 1 5208
+ 226 5209
+ 230 5169
+ 5 5211
+ 245 5212
= 5213 1
+ 226 5208
+ 1 5215
+ 245 5211
+ 5 5217
= 5218 8
+ 245 4452
+ 230 4455
= 5220 5221
+ 4095 1
+ 5 5223
= 4961 5224
all 5225
spec 34 226 304
spec 5226 64 5227
spec 5222 4901 5228
refl 5216
law 5230
subst 5219 5215 5175 5229 5231
+ 5 4455
= 4695 5233
spec 5226 1 5227
spec 5234 5208 5235
subst 5214 5216 5176 5232 5236
+ 4901 5166
+ 226 5238
+ 5169 5172
+ 245 5240
= 5241 4455
= 5240 1
+ 64 4900
+ 1 5244
+ 106 5245
+ 230 5168
+ 5 5247
+ 121 5248
= 5249 1
+ 106 5244
+ 1 5251
+ 121 5247
+ 5 5253
= 5254 8
+ 121 4452
+ 230 122
= 5256 5257
spec 710 64 711
spec 5258 4900 5259
refl 5252
law 5261
subst 5255 5251 5208 5260 5262
spec 720 5244 721
subst 5250 5252 5209 5263 5264
+ 4900 5166
+ 106 5266
+ 5168 5172
+ 121 5268
= 5269 122
= 5268 1
+ 64 4133
+ 1 5272
+ 4133 5273
+ 230 4404
+ 5 5275
+ 4404 5276
= 5277 1
+ 4133 5272
+ 1 5279
+ 4404 5275
+ 5 5281
= 5282 8
+ 4404 4452
+ 230 4948
= 5284 5285
* 296 293
+ 5287 8
+ 5287 1
+ 5 5289
= 5288 5290
all 5291
spec 34 4133 304
spec 5292 64 5293
spec 5286 4133 5294
refl 5280
law 5296
subst 5283 5279 5244 5295 5297
+ 4404 8
+ 5 4948
= 5299 5300
spec 5292 1 5293
spec 5301 5272 5302
subst 5278 5280 5245 5298 5303
+ 4133 5166
+ 4133 5305
+ 4404 5172
+ 4404 5307
= 5308 4948
= 5307 1
+ 4133 64
+ 1 5311
+ 4404 230
+ 5 5313
= 5314 8
= 4948 5000
spec 15 4133 304
spec 5316 64 5317
refl 5312
law 5319
subst 5315 5311 5272 5318 5320
spec 5301 64 5302
subst 5310 5312 5273 5321 5322
refl 5306
law 5324
subst 5309 5305 5273 5323 5325
+ 5168 1
+ 4404 4948
= 5327 5328
+ 5287 5
+ 5330 1
= 5331 5288
all 5332
spec 23 4133 304
spec 5333 4133 5334
spec 5329 5166 5335
subst 5271 5306 5274 5326 5336
subst 5271 5274 5245 5304 5337
refl 5267
law 5339
subst 5270 5266 5245 5338 5340
+ 5169 1
+ 121 5327
= 5342 5343
spec 2323 4900 2324
spec 5344 5166 5345
subst 5243 5267 5246 5341 5346
subst 5243 5246 5209 5265 5347
refl 5239
law 5349
subst 5242 5238 5209 5348 5350
+ 5170 1
+ 245 5342
= 5352 5353
spec 4963 4901 4964
spec 5354 5166 5355
subst 5207 5239 5210 5351 5356
subst 5207 5210 5176 5237 5357
refl 5203
law 5359
subst 5206 5202 5176 5358 5360
+ 5171 1
+ 424 5352
= 5362 5363
spec 4977 4902 4978
spec 5364 5166 5365
subst 5174 5203 5177 5361 5366
subst 5174 5177 4905 5201 5367
+ 4903 4867
+ 5171 4872
= 5370 5362
= 4872 1
* 1 305
* 5 1803
= 5374 1
+ 52 64
+ 837 230
+ 1 230
= 5377 5378
refl 5376
law 5380
subst 5379 52 1 887 5381
spec 5121 5 5122
subst 5375 5376 5166 5382 5383
= 4872 59
refl 4867
law 5386
subst 5385 6 305 5149 5387
subst 5372 5373 5166 5384 5388
refl 5369
law 5390
subst 5371 4867 5166 5389 5391
+ 1 4872
= 4898 5393
* 107 121
+ 4645 5395
= 4897 1
+ 4109 4133
+ 4652 5398
+ 424 4404
+ 4917 5400
= 5401 1
+ 4109 4901
+ 226 5403
+ 245 4939
+ 424 4455
= 5405 5406
spec 5226 4109 5227
spec 5407 4901 5408
+ 4651 5398
+ 226 5410
+ 4916 5400
+ 245 5412
= 5413 4455
= 5412 1
+ 4109 4900
+ 106 5416
+ 121 4939
+ 424 122
= 5418 5419
spec 710 4109 711
spec 5420 4900 5421
+ 4133 5398
+ 106 5423
+ 4404 5400
+ 121 5425
= 5426 122
+ 4404 4939
+ 424 4948
= 5428 5429
spec 5292 4109 5293
spec 5430 4133 5431
refl 5424
law 5433
subst 5427 5423 5416 5432 5434
spec 4950 5398 4951
subst 5415 5424 5417 5435 5436
subst 5415 5417 5403 5422 5437
refl 5411
law 5439
subst 5414 5410 5403 5438 5440
spec 4958 5398 4965
subst 5402 5411 5404 5441 5442
subst 5402 5404 4903 5409 5443
+ 4652 5395
+ 4917 4896
= 5446 4956
= 4896 1
* 1272 121
spec 3871 121 3872
= 4896 4235
refl 5395
law 5452
subst 5451 107 1272 1607 5453
subst 5448 5449 5398 5450 5454
refl 5445
law 5456
subst 5447 5395 5398 5455 5457
+ 1 4896
= 4897 5459
= 4882 1
= 4882 1112
refl 4645
law 5463
subst 5462 4425 1280 5151 5464
subst 5461 4705 4652 5091 5465
refl 5396
law 5467
subst 5460 4645 4652 5466 5468
subst 5397 5445 5399 5458 5469
subst 5397 5399 4903 5444 5470
+ 5396 4867
refl 5472
law 5473
subst 5394 5396 4903 5471 5474
subst 4899 5369 5167 5392 5475
subst 4899 5167 4905 5368 5476
subst 4899 4905 4907 5165 5477
subst 4887 107 17 4895 5478
subst 4875 4425 296 4881 5479
mp 4869 4870 5480
intro 5481
mp 4866 304 5482
intro 5483
gen 5484
mp 110 304 5485
intro 5486
dne 5487
intro 5488
mp 4331 5489 4841
mp 4861 304 5490
intro 5491
gen 5492
mp 243 304 5493
intro 5494
dne 5495
intro 5496
intro 5497
gen 5498
gen 5499
gen 5500
gen 5501
mp 260 4856 5502
intro 5503
imp 126 83
= 107 121
imp 5506 83
all 5507
imp 5508 83
imp 4304 83
+ 227 226
+ 230 229
= 5511 5512
spec 180 1 304
mp 174 5514 304
+ 121 175
= 5516 296
* 106 175
+ 5518 4771
+ 202 4771
= 5519 5520
= 5518 202
* 121 175
= 5523 5518
imp 5524 4225
* 296 175
= 5526 203
= 296 5
imp 5527 5528
all 5529
spec 211 106 304
spec 5530 17 5531
spec 5525 1 5532
= 4346 214
= 4345 213
imp 5534 5535
* 296 150
+ 5537 1
= 5538 8
= 5537 5
imp 5539 5540
all 5541
spec 40 5518 304
spec 5542 202 5543
spec 5536 4771 5544
mp 5521 5545 304
mp 5522 5533 5546
intro 5547
+ 4095 4404
+ 4345 5549
= 5550 1
* 106 5516
+ 245 5552
+ 296 6
* 121 5554
+ 4095 5555
= 5556 1
* 17 5516
+ 4133 5558
* 106 5554
+ 4404 5560
= 5561 1
+ 17 4771
+ 227 5563
+ 213 5549
= 1 5565
= 5565 1
+ 4768 4771
spec 4782 4771 4783
+ 1 5549
= 5565 5570
refl 5520
law 5572
subst 5571 202 4768 4821 5573
subst 5567 5568 5564 5569 5574
subst 5566 5520 5564 5575 5573
+ 227 4444
+ 4133 5577
+ 106 4095
+ 226 5579
+ 4404 5580
= 5581 1
+ 4133 4444
+ 227 5583
+ 4404 5579
+ 226 5585
= 5586 4659
= 5585 1
+ 17 4337
+ 106 4405
= 5590 107
spec 5316 245 5317
refl 5589
law 5593
subst 5591 4337 4771 5592 5594
+ 4404 107
+ 106 4948
= 5596 5597
spec 5292 17 5293
spec 5598 245 5599
subst 5588 5589 5563 5595 5600
refl 5584
law 5602
subst 5587 5583 5563 5601 5603
+ 4404 4659
+ 226 4948
= 5605 5606
spec 5292 227 5293
spec 5607 4444 5608
subst 5582 5584 5564 5604 5609
= 5561 4948
= 5560 1
+ 51 700
* 17 5613
+ 5 296
+ 51 5615
* 106 5616
= 5617 1
+ 227 245
+ 17 5619
spec 4711 245 4712
* 17 700
+ 4498 5622
* 106 5615
+ 1090 5624
= 5625 1
+ 17 5622
+ 106 5624
= 5628 107
= 5624 1
+ 70 245
+ 129 4095
+ 1 4095
= 5632 5633
refl 5631
law 5635
subst 5634 70 227 4728 5636
spec 4519 121 4738
subst 5630 5631 5619 5637 5638
refl 5627
law 5640
subst 5629 5622 5619 5639 5641
+ 1 5624
= 5625 5643
refl 5623
law 5645
subst 5644 4498 17 4746 5646
subst 5626 5627 5620 5642 5647
spec 4753 700 4754
subst 5618 5623 5620 5648 5649
subst 5618 5620 5577 5621 5650
= 5560 4517
= 5554 1
+ 296 305
= 5654 1
+ 51 2276
= 5656 460
spec 497 1 498
refl 728
law 5659
subst 5657 122 700 5658 5660
spec 556 1 557
subst 5655 728 5613 5661 5662
= 5554 495
refl 5516
law 5665
subst 5664 175 460 4570 5666
subst 5653 727 5613 5663 5667
refl 5558
law 5669
subst 5652 5516 5613 5668 5670
subst 5612 5614 5577 5651 5671
refl 5559
law 5673
subst 5611 5558 5577 5672 5674
subst 5562 5578 5564 5610 5675
subst 5562 5564 5520 5576 5676
+ 4095 1112
+ 4404 4517
= 5678 5679
= 1 5554
subst 5681 5516 296 304 5666
subst 5680 296 5516 5682 304
subst 5557 5559 5520 5677 5683
+ 245 4651
+ 229 5685
= 1 5556
+ 229 4651
+ 245 5688
+ 248 1
+ 4095 5690
+ 248 5223
= 5691 5692
+ 4184 8
+ 4184 1
+ 5 5695
= 5694 5696
all 5697
spec 34 245 304
spec 5698 229 5699
spec 5693 4651 5700
= 5556 5223
= 5555 1
* 106 5613
* 121 5616
= 5705 1
+ 229 4133
+ 106 5707
+ 121 5690
+ 248 122
= 5709 5710
spec 710 229 711
spec 5711 4133 5712
* 106 700
+ 1090 5714
* 121 5615
+ 1093 5716
= 5717 1
+ 106 5714
+ 121 5716
= 5720 122
= 5716 1
+ 4517 4133
+ 4733 4404
= 5724 5000
spec 5059 1 5060
refl 5723
law 5727
subst 5725 4517 229 5726 5728
spec 5071 1 5072
spec 4735 121 5730
subst 5722 5723 5707 5729 5731
refl 5719
law 5733
subst 5721 5714 5707 5732 5734
+ 1 5716
= 5717 5736
refl 5715
law 5738
subst 5737 1090 106 1099 5739
subst 5718 5719 5708 5735 5740
spec 5087 700 5088
subst 5706 5715 5708 5741 5742
subst 5706 5708 5688 5713 5743
= 5555 1112
refl 5552
law 5746
subst 5745 5516 5613 5668 5747
subst 5703 5704 5688 5744 5748
refl 5553
law 5750
subst 5702 5552 5688 5749 5751
subst 5557 5689 5686 5701 5752
subst 5687 5553 5686 5753 5751
+ 229 106
+ 5755 4771
+ 248 121
+ 5757 5549
= 5758 1
+ 229 4775
+ 121 5549
+ 248 5761
= 5762 5690
+ 121 5223
+ 4095 122
= 5764 5765
spec 710 245 711
spec 5766 4133 5767
refl 5760
law 5769
subst 5763 4775 5685 5768 5770
+ 5757 1
= 5772 5710
+ 426 5
+ 5774 1
+ 426 8
= 5775 5776
all 5777
spec 23 229 304
spec 5778 106 5779
spec 5773 4771 5780
subst 5759 5760 5686 5771 5781
= 5550 5570
= 4345 1
* 121 305
= 5785 1
+ 106 229
spec 701 229 702
+ 1093 4733
= 5789 1
+ 106 4517
+ 121 4733
= 5792 122
refl 5791
law 5794
subst 5793 4517 229 5726 5795
+ 1 4733
= 5789 5797
refl 4752
law 5799
subst 5798 1090 106 1099 5800
subst 5790 5791 5787 5796 5801
spec 5087 1 5088
subst 5786 4752 5787 5802 5803
subst 5786 5787 5755 5788 5804
= 4345 1112
refl 5518
law 5807
subst 5806 175 460 4570 5808
subst 5784 4751 5755 5805 5809
refl 5519
law 5811
subst 5783 5518 5755 5810 5812
subst 5551 5756 5686 5782 5813
subst 5551 5686 5553 5754 5814
subst 5551 5553 5520 5684 5815
mp 5521 5548 5816
intro 5817
= 495 293
= 1 6
subst 4113 5 175 304 4115
refl 175
law 5822
subst 5820 175 5 5821 5823
subst 5819 5 175 5824 304
mp 5517 5818 5825
mp 224 304 5826
intro 5827
gen 5828
mp 178 5515 5829
intro 5830
dne 5831
intro 5832
= 106 121
= 121 1
= 121 122
= 1 5
refl 1
law 5838
subst 5837 1 0 304 5839
= 1 1625
refl 1623
law 5842
subst 5841 1623 106 1629 5843
subst 5836 0 1 5840 5844
subst 5835 107 121 304 5845
mp 5834 304 5846
intro 5847
mp 174 5833 5848
mp 37 304 5849
intro 5850
gen 5851
mp 5508 304 5852
intro 5853
dne 5854
intro 5855
+ 226 245
= 5857 1
+ 249 248
= 1 5859
+ 249 1
+ 1 249
= 5861 5862
spec 15 230 304
spec 5863 229 5864
refl 5512
law 5866
subst 5860 5512 231 5865 5867
subst 4103 231 5512 5868 304
= 1 246
= 4455 4508
spec 15 226 304
spec 5871 227 5872
refl 228
law 5874
subst 5870 228 5511 5873 5875
subst 5858 228 5512 5869 5876
mp 5513 5856 5877
intro 5878
subst 4888 17 106 304 4894
mp 224 304 5880
intro 5881
mp 5510 5879 5882
intro 5883
= 495 5
imp 5885 83
all 5886
imp 5887 83
imp 5888 83
= 8 296
imp 5890 83
all 5891
imp 5892 83
imp 5889 5893
spec 188 106 304
spec 5894 17 5895
mp 5505 5896 304
mp 5509 5884 5897
mp 98 304 5898
intro 5899
+ 296 175
= 5901 121
+ 4095 426
+ 202 5903
+ 5518 5903
= 5904 5905
= 202 5518
= 5518 5523
imp 5908 5834
= 5523 203
= 121 5
imp 5910 5911
all 5912
spec 211 17 304
spec 5913 106 5914
spec 5909 1 5915
= 214 4346
= 213 4345
imp 5917 5918
= 4378 8
= 4369 5
imp 5920 5921
all 5922
spec 40 202 304
spec 5923 5518 5924
spec 5919 5903 5925
mp 5906 5926 304
mp 5907 5916 5927
subst 4888 17 106 5928 4894
intro 5929
+ 4184 446
+ 213 5931
= 5932 1
* 17 5901
+ 4095 5934
+ 293 6
* 106 5936
+ 4184 5937
= 5938 1
* 106 5901
+ 426 5940
* 121 5936
+ 446 5942
= 5943 1
+ 426 5579
+ 229 5945
+ 4345 5931
= 1 5947
= 5947 1
+ 426 4095
+ 5755 5950
+ 446 4184
+ 5757 5952
= 5953 1
+ 106 5950
+ 229 5955
+ 121 5952
+ 248 5957
= 5958 5690
spec 1325 4095 1326
refl 5956
law 5961
subst 5959 5955 5945 5960 5962
spec 5773 5950 5780
subst 5954 5956 5946 5963 5964
+ 5755 5903
+ 5757 5931
= 5967 5772
+ 1 4184
= 5695 5969
spec 15 4095 304
spec 5970 426 5971
refl 5966
law 5973
subst 5968 5903 5950 5972 5974
+ 1 5931
= 5947 5976
refl 5905
law 5978
subst 5977 5518 5755 5810 5979
subst 5949 5966 5951 5975 5980
subst 5949 5951 5946 5965 5981
subst 5948 5905 5946 5982 5979
+ 229 5579
+ 426 5984
+ 446 5690
+ 248 487
= 5986 5987
spec 1389 229 1390
spec 5988 5579 5989
= 5943 487
= 5942 1
+ 51 496
* 106 5993
+ 5 293
+ 51 5995
* 121 5996
= 5997 1
+ 229 4095
+ 106 5999
spec 5711 4095 5712
* 106 496
+ 1090 6002
* 121 5995
+ 1093 6004
= 6005 1
+ 106 6002
+ 121 6004
= 6008 122
= 6004 1
+ 4517 4095
+ 4733 4184
= 6012 5969
refl 6011
law 6014
subst 6013 4517 229 5726 6015
spec 4735 296 5730
subst 6010 6011 5999 6016 6017
refl 6007
law 6019
subst 6009 6002 5999 6018 6020
+ 1 6004
= 6005 6022
refl 6003
law 6024
subst 6023 1090 106 1099 6025
subst 6006 6007 6000 6021 6026
spec 5087 496 5088
subst 5998 6003 6000 6027 6028
subst 5998 6000 5984 6001 6029
= 5942 1112
= 5936 1
+ 293 305
= 6033 1
+ 51 2618
= 6035 460
spec 2230 1 2231
refl 555
law 6038
subst 6036 495 496 6037 6039
+ 293 460
+ 51 507
= 6041 6042
spec 2095 51 2096
spec 6043 1 6044
subst 6034 555 5993 6040 6045
= 5936 507
refl 5901
law 6048
subst 6047 175 460 4570 6049
subst 6032 554 5993 6046 6050
refl 5940
law 6052
subst 6031 5901 5993 6051 6053
subst 5992 5994 5984 6030 6054
refl 5941
law 6056
subst 5991 5940 5984 6055 6057
subst 5944 5985 5946 5990 6058
subst 5944 5946 5905 5983 6059
+ 4184 4517
+ 446 1112
= 6061 6062
= 1 5936
subst 6064 5901 121 304 6049
subst 6063 121 5901 6065 304
subst 5939 5941 5905 6060 6066
+ 17 5950
+ 227 6068
= 1 5938
+ 17 426
+ 227 6071
+ 4095 6072
+ 106 446
+ 226 6074
+ 4184 6075
= 6076 1
+ 4095 6071
+ 227 6078
+ 4184 6074
+ 226 6080
= 6081 4659
= 6080 1
+ 17 5903
+ 106 5931
= 6085 107
refl 6084
law 6087
subst 6086 5903 5950 5972 6088
+ 4184 107
+ 106 5695
= 6090 6091
* 296 383
+ 6093 8
+ 6093 1
+ 5 6095
= 6094 6096
all 6097
spec 34 4095 304
spec 6098 17 6099
spec 6092 426 6100
subst 6083 6084 6068 6089 6101
refl 6079
law 6103
subst 6082 6078 6068 6102 6104
+ 4184 4659
+ 226 5695
= 6106 6107
spec 6098 227 6099
spec 6108 6071 6109
subst 6077 6079 6069 6105 6110
= 5938 5695
= 5937 1
* 17 5993
* 106 5996
= 6115 1
+ 227 426
+ 17 6117
spec 4711 426 4712
* 17 496
+ 4498 6120
* 106 5995
+ 1090 6122
= 6123 1
+ 17 6120
+ 106 6122
= 6126 107
= 6122 1
+ 70 426
+ 129 446
= 6130 951
refl 6129
law 6132
subst 6131 70 227 4728 6133
spec 4519 296 4738
subst 6128 6129 6117 6134 6135
refl 6125
law 6137
subst 6127 6120 6117 6136 6138
+ 1 6122
= 6123 6140
refl 6121
law 6142
subst 6141 4498 17 4746 6143
subst 6124 6125 6118 6139 6144
spec 4753 496 4754
subst 6116 6121 6118 6145 6146
subst 6116 6118 6072 6119 6147
= 5937 4517
refl 5934
law 6150
subst 6149 5901 5993 6051 6151
subst 6113 6114 6072 6148 6152
refl 5935
law 6154
subst 6112 5934 6072 6153 6155
subst 5939 6073 6069 6111 6156
subst 6070 5935 6069 6157 6155
+ 4768 5950
spec 4782 5950 4783
+ 4768 5903
+ 4770 5931
= 6162 4781
refl 6161
law 6164
subst 6163 5903 5950 5972 6165
= 5932 5976
refl 5904
law 6168
subst 6167 202 4768 4821 6169
subst 5933 6161 6159 6166 6170
subst 5933 6159 6069 6160 6171
subst 5933 6069 5935 6158 6172
subst 5933 5935 5905 6067 6173
mp 5906 5930 6174
intro 6175
= 507 296
subst 6177 5 175 5824 304
mp 5902 6176 6178
mp 224 304 6179
intro 6180
gen 6181
mp 178 5515 6182
intro 6183
dne 6184
intro 6185
= 296 1
= 296 495
+ 296 0
= 1 6189
refl 1625
law 6191
subst 6190 1625 121 3991 6192
subst 6188 0 1 5840 6193
subst 6187 122 106 304 6194
mp 4225 304 6195
intro 6196
mp 174 6186 6197
mp 37 304 6198
intro 6199
gen 6200
mp 125 304 6201
intro 6202
dne 6203
mp 98 304 6204
intro 6205
mp 5505 5900 6206
intro 6207
dne 6208
intro 6209
intro 6210
gen 6211
gen 6212
gen 6213
gen 6214
mp 238 5504 6215
intro 6216
imp 111 83
imp 4309 4291
spec 104 17 304
spec 6219 5 6220
imp 5522 224
spec 5913 5 5914
spec 6222 1 6223
+ 215 1
= 6225 213
imp 6226 83
all 6227
imp 6228 83
= 4378 5
imp 6230 83
all 6231
imp 6232 83
= 8 4369
imp 6234 83
all 6235
imp 6236 83
imp 6237 4793
imp 6233 6238
spec 196 202 304
spec 6239 203 6240
mp 219 6241 304
= 7 6
imp 6243 83
all 6244
imp 6245 83
= 25 106
imp 6247 83
all 6248
imp 6249 83
+ 4372 1
= 6251 4733
imp 6252 83
all 6253
imp 6254 83
imp 168 6255
imp 5509 6256
= 122 296
imp 6258 83
all 6259
imp 6260 83
= 128 345
imp 6262 83
all 6263
imp 6264 83
imp 102 6265
imp 6261 6266
all 6267
= 495 106
imp 6269 83
all 6270
imp 6271 83
+ 339 1
= 6273 129
imp 6274 83
all 6275
imp 6276 83
imp 102 6277
imp 6272 6278
all 6279
all 6280
spec 138 5 304
spec 6281 17 6282
spec 6268 175 6283
spec 6257 175 6284
imp 4291 83
= 8 121
imp 6287 83
all 6288
imp 6289 83
imp 6286 6290
spec 188 17 304
spec 6291 5 6292
mp 6218 6293 304
mp 6250 6285 6294
spec 86 175 304
mp 6246 6295 6296
mp 6229 6242 6297
mp 204 6224 6298
mp 37 6221 6299
mp 111 304 6300
intro 6301
mp 111 304 304
intro 6303
mp 6218 6302 6304
intro 6305
dne 6306
intro 6307
gen 6308
gen 6309
gen 6310
mp 223 6217 6311
intro 6312
= 203 202
imp 5907 4304
imp 5509 6315
= 5518 203
= 106 5
imp 6317 6318
imp 4287 6319
all 6320
spec 208 5 304
spec 6321 17 6322
spec 6316 1 6323
mp 6250 6324 6294
= 1 213
subst 6326 202 203 304 4819
mp 6314 6325 6327
subst 4113 5 17 6328 4115
mp 37 304 6329
intro 6330
imp 126 6222
imp 4361 5912
all 6333
spec 208 17 304
spec 6334 5 6335
spec 6332 1 6336
mp 111 6337 304
mp 204 6338 304
mp 37 304 6339
intro 6340
mp 6218 6331 6341
intro 6342
dne 6343
intro 6344
gen 6345
gen 6346
gen 6347
mp 212 6313 6348
intro 6349
= 4867 0
subst 5835 107 17 304 5845
intro 6352
+ 64 1
= 6354 0
= 4452 0
imp 6356 173
spec 200 64 304
spec 6357 1 6358
+ 230 5
= 6360 1
= 1 4872
mulS 1 5
law 6363
subst 6362 4867 6354 6364 5387
subst 6361 4867 0 304 6365
mp 6355 6359 6366
mp 173 6353 6367
intro 6368
+ 213 4867
+ 213 0
= 6370 6371
= 5393 4556
= 4872 0
imp 6373 6374
* 17 239
+ 1 6376
= 6377 13
= 6376 5
imp 6378 6379
all 6380
spec 46 4867 304
spec 6381 0 6382
spec 6375 213 6383
+ 4369 4872
= 6385 1
* 107 6
* 1604 150
= 6388 1
= 4372 1
+ 4369 0
= 1 6391
add0 213
law 6393
refl 6371
law 6395
subst 6392 6371 213 6394 6396
= 1 4369
refl 213
law 6399
subst 6398 213 215 304 6400
subst 6390 213 6371 6397 6401
* 1 150
= 6388 6403
refl 6387
law 6405
subst 6404 107 17 304 6406
subst 6389 215 6371 6402 6407
+ 64 4770
+ 1 6409
= 1 6388
* 1272 305
* 1279 1803
= 6413 1
+ 5166 4770
+ 5172 1
+ 5 4452
= 6416 6417
spec 22 64 1344
spec 6418 4770 6419
+ 5373 4794
* 121 1803
+ 5374 6422
= 6423 1
+ 5166 4794
+ 5172 6422
= 6426 6416
= 6422 1
+ 106 226
spec 701 226 702
+ 1093 127
= 6431 1
+ 121 127
= 6433 122
refl 4803
law 6435
subst 6434 129 226 5061 6436
+ 1 127
= 6431 6438
refl 4800
law 6440
subst 6439 1090 106 1099 6441
subst 6432 4803 6429 6437 6442
spec 5087 5 5088
subst 6428 4800 6429 6443 6444
subst 6428 6429 4770 6430 6445
refl 6425
law 6447
subst 6427 4794 4770 6446 6448
+ 1 6422
= 6423 6450
refl 6421
law 6452
subst 6451 5373 5166 5384 6453
subst 6424 6425 6415 6449 6454
spec 3871 305 3872
subst 6414 6421 6415 6455 6456
subst 6414 6415 6410 6420 6457
* 1272 6
* 1279 150
= 6460 3869
refl 6459
law 6462
subst 6461 6 305 5149 6463
subst 6404 107 1272 1607 6406
subst 6389 6459 6412 6464 6465
subst 6389 6412 6410 6458 6466
subst 6411 6387 6410 6467 6406
+ 4770 5166
+ 245 121
+ 6470 5172
= 6471 1
+ 64 106
+ 1 6473
+ 226 6474
+ 230 121
+ 5 6476
+ 245 6477
= 6478 1
+ 226 6473
+ 1 6480
+ 245 6476
+ 5 6482
= 6483 8
spec 5222 106 5228
refl 6481
law 6486
subst 6484 6480 6409 6485 6487
spec 5234 6473 5235
subst 6479 6481 6410 6488 6489
+ 106 5166
+ 226 6491
+ 121 5172
+ 245 6493
= 6494 4455
= 6493 1
+ 106 64
+ 1 6497
+ 121 230
+ 5 6499
= 6500 8
spec 701 64 702
refl 6498
law 6503
subst 6501 6497 6473 6502 6504
spec 720 64 721
subst 6496 6498 6474 6505 6506
refl 6492
law 6508
subst 6495 6491 6474 6507 6509
+ 6470 1
= 6511 5047
spec 4963 106 4964
spec 6512 5166 6513
subst 6472 6492 6475 6510 6514
subst 6472 6475 6410 6490 6515
+ 4770 4867
+ 6470 4872
= 6518 6511
refl 6517
law 6520
subst 6519 4867 5166 5389 6521
= 6385 5393
= 4369 1
= 4369 1112
subst 6525 6 305 5149 6400
subst 6524 4794 4770 6446 6526
refl 6370
law 6528
subst 6523 213 4770 6527 6529
subst 6386 6517 6469 6522 6530
subst 6386 6469 6410 6516 6531
subst 6386 6410 6387 6468 6532
subst 6386 6387 6371 6408 6533
mp 6372 6384 6534
mp 6351 6369 6535
mp 224 304 6536
intro 6537
gen 6538
mp 110 304 6539
intro 6540
dne 6541
intro 6542
intro 6543
gen 6544
gen 6545
gen 6546
mp 209 6350 6547
intro 6548
+ 5 175
= 6550 0
= 175 0
imp 6551 6552
imp 199 6553
all 6554
= 4556 0
= 0 0
imp 6556 6557
ind 199
refl 0
law 6560
intro 6561
mp 6558 6559 6562
= 9 0
nz 8
law 6565
s 18
= 6567 1
+ 17 6
= 1 6569
addS 5 1
law 6571
refl 6550
law 6573
subst 6570 6550 9 6572 6574
subst 6568 6550 0 304 6575
mp 6564 6566 6576
intro 6577
dne 6578
intro 6579
intro 6580
gen 6581
mp 6555 6563 6582
gen 6583
mp 201 6549 6584
intro 6585
= 151 17
imp 6587 83
all 6588
imp 6589 83
spec 163 5 304
= 240 17
imp 6592 83
all 6593
imp 6594 83
imp 102 4089
imp 6595 6596
= 4126 17
imp 6598 83
all 6599
imp 6600 83
imp 102 4308
imp 6601 6602
all 6603
spec 119 6 304
spec 6604 1 6605
spec 6597 5 6606
mp 169 4094 304
mp 168 6607 6608
mp 186 6609 304
mp 6590 6591 6610
intro 6611
dne 6612
intro 6613
intro 6614
gen 6615
gen 6616
mp 197 6586 6617
intro 6618
= 4126 106
imp 6620 83
all 6621
imp 6622 83
spec 6621 1 304
+ 121 17
= 1 6625
refl 140
law 6627
subst 6626 140 17 304 6628
subst 4888 17 140 6629 4894
= 4829 122
subst 4426 4330 1273 4572 4428
subst 4831 1273 4330 6632 4838
subst 6631 175 5 5821 6633
subst 4831 140 17 6630 6634
mp 6592 6624 6635
intro 6636
mp 6623 304 6637
intro 6638
gen 6639
mp 178 5515 6640
intro 6641
dne 6642
mp 6595 304 6643
intro 6644
= 106 107
= 1 1623
add0 17
law 6648
refl 1837
law 6650
subst 6647 1837 17 6649 6651
subst 6646 0 1 5840 6652
subst 4309 25 5 304 6653
mp 37 304 6654
intro 6655
dne 6656
mp 6595 304 6657
intro 6658
mp 174 6645 6659
intro 6660
dne 6661
mp 6595 304 6662
intro 6663
gen 6664
mp 101 304 6665
intro 6666
dne 6667
intro 6668
intro 6669
gen 6670
gen 6671
mp 193 6619 6672
intro 6673
imp 168 83
= 8 150
imp 6676 83
all 6677
imp 6678 83
imp 6675 6679
all 6680
imp 188 6681
all 6682
imp 91 83
imp 198 83
all 6685
imp 6686 83
imp 6684 6687
all 6688
ind 188
spec 91 1 304
mp 91 304 6691
intro 6692
dne 6693
intro 6694
gen 6695
mp 6689 6690 6696
= 25 239
imp 6698 83
all 6699
imp 6700 83
= 8 4125
imp 6702 83
all 6703
imp 6704 83
= 8 106
imp 6706 83
all 6707
imp 6708 83
spec 157 1 304
spec 156 17 6710
imp 115 83
spec 6291 1 304
= 4126 6
imp 6714 83
all 6715
imp 6716 83
imp 4291 6717
spec 157 17 304
spec 6718 1 6719
mp 115 6720 304
subst 4308 175 5 5821 6721
mp 6595 304 6722
intro 6723
mp 6712 6713 6724
mp 6709 6711 6725
subst 6705 175 5 5821 6726
mp 6701 304 6727
intro 6728
gen 6729
mp 178 5515 6730
intro 6731
dne 6732
mp 6679 304 6733
intro 6734
= 8 239
imp 6736 83
all 6737
imp 6738 83
spec 91 6 304
subst 6739 0 1 5840 6740
mp 6679 304 6741
intro 6742
mp 174 6735 6743
intro 6744
dne 6745
intro 6746
gen 6747
intro 6748
gen 6749
mp 6683 6697 6750
mp 189 6674 6751
intro 6752
imp 6552 83
= 6 175
imp 6755 83
all 6756
imp 6757 83
imp 6754 6758
imp 180 6759
all 6760
imp 6557 83
= 0 175
imp 6763 83
all 6764
imp 6765 83
imp 6762 6766
ind 180
mp 6557 304 6561
intro 6769
dne 6770
intro 6771
mp 6767 6768 6772
= 175 175
spec 6756 1 304
mp 6774 6775 5823
intro 6776
intro 6777
intro 6778
gen 6779
mp 6761 6773 6780
mp 181 6753 6781
intro 6782
mp 168 6607 304
spec 104 1 304
spec 103 5 6785
mp 5837 6786 4116
mp 186 6784 6787
mp 6590 6591 6788
intro 6789
intro 6790
gen 6791
gen 6792
mp 172 6783 6793
intro 6794
nz 1
law 6796
= 6550 1835
+ 1 6
= 6799 4556
= 6 0
imp 6800 6801
+ 1 150
= 6803 13
= 150 5
imp 6804 6805
all 6806
spec 46 175 304
spec 6807 0 6808
spec 6802 5 6809
= 6569 1
+ 150 5
= 6812 1
= 1 1837
refl 1835
law 6815
subst 6814 1835 5 1841 6816
subst 6813 5 1835 6817 304
= 1 6812
= 6812 13
refl 7
law 6821
subst 6820 6 305 5149 6822
subst 6813 306 1809 1824 6823
subst 6819 7 1809 6824 6822
+ 5 460
+ 17 305
= 6827 1
+ 17 460
= 6829 1820
spec 4492 51 4493
spec 6830 1 6831
subst 6828 975 1809 1818 6832
= 6569 25
subst 6834 175 460 4570 6574
subst 6811 6826 1809 6833 6835
subst 6811 1809 7 6825 6836
subst 6811 7 1835 6818 6837
mp 6798 6810 6838
mp 6552 6797 6839
mp 83 304 6840
intro 6841
gen 6842
mp 161 304 6843
intro 6844
dne 6845
intro 6846
gen 6847
mp 164 6795 6848
intro 6849
= 240 150
imp 6851 83
all 6852
imp 6853 83
spec 6852 1 304
+ 239 5
= 6856 175
= 1 140
refl 25
law 6859
subst 6858 25 5 304 6860
subst 4113 5 25 6861 4115
= 6856 1
+ 51 42
s 25
s 140
= 1 6866
= 6866 1
+ 42 51
+ 5 106
+ 6870 51
= 6871 1
+ 1 1803
= 6826 975
spec 34 1 304
spec 33 51 6875
spec 6874 17 6876
+ 1 1832
+ 5 1618
= 6879 8
spec 4797 51 4798
refl 6878
law 6882
subst 6880 1832 1803 6881 6883
+ 6870 1
= 6885 4490
spec 22 17 1344
spec 6886 51 6887
subst 6872 6878 6873 6884 6888
subst 6872 6873 6864 6877 6889
s 42
= 1 6871
+ 42 0
s 6893
+ 6870 0
s 6895
= 6896 175
add0 42
law 6898
refl 6894
law 6900
subst 6897 6893 42 6899 6901
addS 42 0
law 6903
subst 6872 6894 6891 6902 6904
refl 6869
law 6906
subst 6892 6869 6891 6905 6907
= 6866 175
spec 4797 1 4798
refl 6865
law 6911
subst 6909 25 42 6910 6912
subst 6868 6891 6869 6908 6913
subst 6868 6869 6864 6890 6914
subst 6867 6865 6864 6915 6912
+ 1598 5
= 6917 1
+ 51 140
= 6919 460
refl 1820
law 6921
subst 6920 25 42 6910 6922
= 1599 1603
spec 977 17 978
spec 6924 1 6925
subst 6918 1820 6864 6923 6926
= 6856 13
= 239 1
= 1 1618
= 1618 1
= 1624 175
refl 1838
law 6933
subst 6932 1837 17 6649 6934
addS 17 0
law 6936
subst 6931 1838 150 6935 6937
refl 1832
law 6939
subst 6930 1832 150 6938 6940
subst 6929 1832 1803 6881 6941
refl 151
law 6943
subst 6928 150 1803 6942 6944
subst 6863 1819 6864 6927 6945
subst 6863 6864 6865 6916 6946
subst 6857 25 5 6862 6947
mp 152 6855 6948
intro 6949
mp 6854 304 6950
intro 6951
gen 6952
mp 101 304 6953
intro 6954
dne 6955
intro 6956
gen 6957
gen 6958
mp 158 6850 6959
intro 6960
spec 124 1 304
+ 107 5
= 6963 18
= 4679 107
= 1604 106
imp 6965 6966
+ 5138 1
= 6968 8
= 5138 5
imp 6969 6970
all 6971
spec 40 107 304
spec 6972 17 6973
spec 6967 5 6974
+ 1604 17
= 6976 1
+ 1 6870
+ 6625 5
= 1 6979
= 6979 1
+ 17 121
+ 6982 5
= 6983 1
+ 5 1272
spec 4492 1 4493
spec 32 106 6986
+ 17 1604
= 6988 25
refl 4490
law 6990
subst 6989 107 1272 1607 6991
+ 6982 1
+ 17 122
= 6993 6994
spec 4460 106 4461
spec 6995 1 6996
subst 6984 4490 6985 6992 6997
subst 6984 6985 6978 6987 6998
= 6979 13
spec 701 5 702
refl 141
law 7002
subst 7000 140 6870 7001 7003
subst 6981 6885 6978 6999 7004
subst 6980 141 6978 7005 7003
+ 1272 5
+ 1279 17
= 7008 1
+ 1 140
+ 5 6625
= 7011 8
refl 7010
law 7013
subst 7012 140 6870 7001 7014
spec 1343 5 1345
subst 7009 7010 6978 7015 7016
= 6976 42
refl 6963
law 7019
subst 7018 107 1272 1607 7020
subst 6977 7007 6978 7017 7021
subst 6977 6978 141 7006 7022
subst 6977 141 18 304 7023
mp 6964 6975 7024
mp 108 6962 7025
intro 7026
mp 126 304 7027
intro 7028
gen 7029
mp 144 304 7030
intro 7031
dne 7032
intro 7033
gen 7034
gen 7035
gen 7036
mp 149 6961 7037
intro 7038
* 296 106
+ 7040 1
= 7041 127
imp 7042 83
all 7043
imp 7044 83
* 293 121
+ 7046 1
= 7047 7040
imp 7048 83
all 7049
imp 7050 83
+ 226 1112
+ 7040 7052
= 7053 127
spec 7049 7052 304
+ 245 64
+ 7046 7056
= 7057 229
+ 293 17
= 1 7059
refl 2276
law 7061
subst 7060 2276 121 304 7062
subst 1766 121 2276 7063 1772
* 7059 5
+ 245 7065
+ 7046 7066
* 7059 1
= 7067 7068
= 7067 1
+ 226 4095
+ 4235 7071
+ 64 7072
* 2276 107
* 7059 1604
= 1 7075
= 7075 1
* 5615 1272
+ 17 293
* 7079 1279
= 7080 1
+ 4235 4095
+ 4485 7082
+ 230 245
+ 425 4184
+ 7084 7085
= 7086 1
+ 226 7082
+ 64 7088
+ 245 7085
+ 230 7090
= 7091 4452
+ 425 1
+ 245 7093
+ 425 4455
= 7094 7095
spec 5226 4235 5227
spec 7096 4095 7097
refl 7089
law 7099
subst 7092 7088 7072 7098 7100
+ 7084 1
= 7102 5221
spec 4474 226 4475
spec 7103 7082 7104
subst 7087 7089 7073 7101 7105
* 296 1272
+ 4496 7107
* 293 1279
+ 4499 7109
= 7110 1
+ 4485 7107
+ 7084 7109
= 7113 7102
= 7109 1
+ 1536 7040
+ 340 7046
= 7117 1
+ 4235 7040
+ 425 7046
= 7120 7093
spec 1173 106 1174
refl 7119
law 7123
subst 7121 7040 4095 7122 7124
+ 1 7046
= 7117 7126
spec 1173 1 1174
refl 7116
law 7129
subst 7127 1536 4235 7128 7130
subst 7118 7119 7082 7125 7131
* 293 8
+ 340 1172
= 7133 7134
* 383 8
* 383 5
+ 7137 1181
= 7136 7138
all 7139
spec 74 296 304
spec 7140 1 7141
spec 7135 106 7142
subst 7115 7116 7082 7132 7143
refl 7112
law 7145
subst 7114 7107 7082 7144 7146
+ 1 7109
= 7110 7148
refl 7108
law 7150
subst 7149 4496 4485 4524 7151
subst 7111 7112 7083 7147 7152
* 7079 1
+ 70 1172
= 7154 7155
* 140 1
+ 4517 59
= 7157 7158
all 7159
spec 80 5 304
spec 7160 296 7161
spec 7156 1272 7162
subst 7081 7108 7083 7153 7163
subst 7081 7083 7073 7106 7164
* 5615 107
* 7079 1604
= 7167 7154
refl 7166
law 7169
subst 7168 107 1272 1607 7170
* 1 1604
= 7075 7172
spec 2230 5 2231
refl 7074
law 7175
subst 7173 2276 5615 7174 7176
subst 7077 7166 7078 7171 7177
subst 7077 7078 7073 7165 7178
subst 7076 7074 7073 7179 7176
+ 4235 226
+ 64 7181
+ 4095 7182
+ 425 245
+ 230 7184
+ 4184 7185
= 7186 1
+ 4095 7181
+ 64 7188
+ 4184 7184
+ 230 7190
= 7191 4452
= 7190 1
+ 4095 226
+ 4235 7194
+ 4184 245
+ 425 7196
= 7197 7093
spec 5970 226 5971
refl 7195
law 7200
subst 7198 7194 7071 7199 7201
+ 4184 7093
+ 425 5695
= 7203 7204
spec 6098 4235 6099
spec 7205 226 7206
subst 7193 7195 7072 7202 7207
refl 7189
law 7209
subst 7192 7188 7072 7208 7210
+ 4184 4452
+ 230 5695
= 7212 7213
spec 6098 64 6099
spec 7214 7181 7215
subst 7187 7189 7073 7211 7216
+ 226 2277
+ 4095 7218
+ 4184 7066
= 7220 5695
= 7066 1
+ 64 4235
+ 226 7223
+ 230 425
+ 245 7225
= 7226 1
+ 226 4235
+ 64 7228
+ 245 425
+ 230 7230
= 7231 4452
spec 5871 4235 5872
refl 7229
law 7234
subst 7232 7228 7181 7233 7235
spec 5222 4235 5228
subst 7227 7229 7182 7236 7237
= 7066 4455
= 7065 1
* 5615 1
* 7079 5
= 7242 1
+ 59 1536
+ 69 340
= 7245 1
+ 64 1536
+ 230 340
= 7248 4452
refl 7247
law 7250
subst 7249 1536 4235 7128 7251
+ 1 340
= 7245 7253
refl 7244
law 7255
subst 7254 59 64 4512 7256
subst 7246 7247 7223 7252 7257
spec 7156 1 7162
subst 7243 7244 7223 7258 7259
= 7065 64
refl 2277
law 7262
subst 7261 2276 5615 7174 7263
subst 7240 7241 7223 7260 7264
refl 7218
law 7266
subst 7239 2277 7223 7265 7267
subst 7222 7224 7182 7238 7268
refl 7219
law 7270
subst 7221 7218 7182 7269 7271
+ 1 7066
= 7067 7273
+ 7040 7218
refl 7275
law 7276
subst 7274 7040 4095 7122 7277
subst 7070 7219 7183 7272 7278
subst 7070 7183 7073 7217 7279
subst 7070 7073 7074 7180 7280
subst 7069 107 17 4895 7281
subst 7058 2276 121 7064 7282
mp 7054 7055 7283
intro 7284
mp 7051 304 7285
intro 7286
gen 7287
mp 110 304 7288
intro 7289
dne 7290
mp 7045 304 7291
intro 7292
gen 7293
mp 125 304 7294
intro 7295
dne 7296
intro 7297
intro 7298
gen 7299
gen 7300
gen 7301
gen 7302
mp 139 7039 7303
intro 7304
= 718 17
spec 6270 8 304
+ 296 18
= 7308 1
= 7308 13
= 1 5138
refl 1604
law 7312
subst 7311 1604 106 304 7313
subst 4315 106 1604 7314 4317
+ 1 1279
+ 5138 5
= 1 7317
= 7317 1
+ 5004 5
= 7320 1
+ 5 700
spec 32 121 6986
+ 17 2276
= 7324 25
refl 719
law 7326
subst 7325 122 700 5658 7327
+ 5004 1
+ 17 495
= 7329 7330
spec 4460 121 4461
spec 7331 1 7332
subst 7321 719 7322 7328 7333
subst 7321 7322 7316 7323 7334
= 7317 13
refl 4679
law 7337
subst 7336 1604 1279 5141 7338
subst 7319 1342 7316 7335 7339
subst 7318 4679 7316 7340 7338
+ 121 13
+ 5 17
+ 296 7343
= 7344 1
+ 1 1604
+ 5 5138
= 7347 8
refl 7346
law 7349
subst 7348 1604 1279 5141 7350
spec 547 5 548
subst 7345 7346 7316 7351 7352
= 7308 495
refl 718
law 7355
subst 7354 8 13 1815 7356
subst 7309 7342 7316 7353 7357
subst 7309 7316 4679 7341 7358
subst 7310 1604 106 7315 7359
subst 7309 107 17 4895 7360
mp 7306 7307 7361
intro 7362
mp 6272 304 7363
intro 7364
gen 7365
mp 110 304 7366
intro 7367
dne 7368
mp 4287 304 7369
intro 7370
gen 7371
mp 110 304 7372
intro 7373
dne 7374
intro 7375
intro 7376
gen 7377
gen 7378
gen 7379
mp 120 7305 7380
intro 7381
= 1835 1
spec 100 0 304
= 1837 1
subst 7385 5 1 304 1841
mp 7383 7384 7386
intro 7387
intro 7388
gen 7389
gen 7390
mp 105 7382 7391
intro 7392
= 4551 175
spec 94 51 304
subst 5820 175 460 4570 5823
subst 4555 460 175 7396 4553
mp 7394 7395 7397
intro 7398
gen 7399
mp 97 7393 7400
intro 7401
spec 89 1 304
spec 3 1 304
mp 3 7403 7404
intro 7405
gen 7406
mp 92 7402 7407
intro 7408
= 4556 1
spec 84 0 304
mp 7410 7411 4560
intro 7412
gen 7413
mp 87 7409 7414
intro 7415
+ 106 17
* 7417 5
= 7418 1
* 1 18
* 5 7417
= 7421 1
+ 227 64
+ 226 230
= 7424 1
+ 70 64
+ 129 230
+ 129 1
= 7427 7428
spec 66 1 304
spec 65 5 7430
refl 7426
law 7432
subst 7429 64 59 7431 7433
= 7424 5378
spec 65 17 7430
refl 7423
law 7437
subst 7435 227 70 7436 7438
subst 7425 7426 77 7434 7439
* 5 107
+ 226 59
= 7441 7442
spec 73 17 5109
spec 7443 5 7444
subst 7422 7423 77 7440 7445
* 7417 1
* 1 7417
= 7447 7448
spec 66 18 304
spec 7449 1 7450
subst 7419 7420 77 7446 7451
gen 7452
gen 7453
gen 7454
mp 81 7416 7455
intro 7456
* 17 6550
+ 69 202
= 7458 7459
imp 72 7460
all 7461
* 5 4556
* 5 0
+ 59 7464
= 7463 7465
ind 72
* 17 1835
= 7468 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 7472 7473
* 17 0
= 1 7475
mul0 5
law 7477
refl 7464
law 7479
subst 7476 7464 0 7478 7480
refl 7471
law 7482
subst 7474 0 7464 7481 7483
= 1 7472
add0 59
law 7486
subst 7485 7471 59 7487 7483
subst 7470 7471 7465 7484 7488
= 7468 70
refl 7463
law 7491
subst 7490 4556 1 4560 7492
subst 7469 59 7465 7489 7493
mp 7466 7467 7494
* 106 6569
= 7496 1
* 17 9
* 106 6567
= 7499 1
+ 68 17
* 106 18
+ 7502 106
= 7503 1
+ 71 17
* 106 17
+ 7506 129
+ 7507 106
= 7508 1
+ 70 17
+ 69 7510
+ 129 106
+ 7506 7512
+ 7506 1
= 7513 7514
mulS 17 1
law 7516
subst 6326 202 7510 7517 4819
refl 7511
law 7519
subst 7515 7510 202 7518 7520
+ 7507 1
+ 7506 7428
= 7522 7523
* 121 106
+ 7525 5
+ 7526 1
+ 7525 8
= 7527 7528
all 7529
spec 23 69 304
spec 7530 70 7531
spec 7524 17 7532
subst 7509 7511 7459 7521 7533
= 7503 1272
refl 7501
law 7536
subst 7535 68 71 304 7537
subst 7504 7505 7459 7534 7538
mulS 17 8
law 7540
subst 7500 7501 7459 7539 7541
= 7496 4517
refl 7458
law 7544
subst 7543 6550 9 6572 7545
subst 7497 7498 7459 7542 7546
intro 7547
gen 7548
mp 7462 7495 7549
gen 7550
gen 7551
mp 75 7457 7552
intro 7553
* 175 5
= 203 7555
imp 65 7556
all 7557
= 779 48
ind 65
= 7464 1
* 0 5
= 1 7562
spec 49 1 304
refl 48
law 7565
subst 7563 48 0 7564 7566
mul0 1
law 7568
subst 7561 0 48 7567 7569
mp 7559 7560 7570
+ 59 5
+ 69 17
= 7573 1
* 6 17
= 1 7575
spec 62 1 304
spec 61 5 7577
refl 7555
law 7579
subst 7576 7555 4582 7578 7580
= 7573 42
refl 7572
law 7583
subst 7582 59 64 304 7584
subst 7574 4582 7555 7581 7585
mulS 5 1
law 7587
subst 4601 7572 7555 7586 7588
intro 7589
gen 7590
mp 7558 7571 7591
gen 7592
mp 67 7554 7593
intro 7594
* 6 175
+ 203 175
= 7596 7597
imp 61 7598
all 7599
* 175 0
+ 779 0
= 7601 7602
ind 61
* 6 0
= 7605 1
= 0 1
+ 7464 0
= 1 7608
add0 779
law 7610
refl 7602
law 7612
subst 7609 7602 779 7611 7613
= 1 7464
refl 779
law 7616
subst 7615 779 0 7569 7617
subst 7607 779 7602 7614 7618
mul0 175
law 7620
subst 7606 0 7602 7619 7621
mp 7603 7604 7622
* 150 6
= 7624 1
+ 58 6
* 150 5
+ 7627 150
= 7628 1
+ 60 6
+ 69 5
+ 7631 150
= 7632 1
+ 60 5
s 7634
+ 7631 17
s 7636
= 7637 1
+ 7572 1
s 7639
+ 7573 5
s 7641
= 7642 1
+ 7572 175
+ 7573 6
= 7645 6799
= 1 215
subst 7647 203 7572 7588 4627
refl 7644
law 7649
subst 7646 7572 203 7648 7650
= 1 7645
addS 7572 1
law 7653
subst 7652 7644 7640 7654 7650
subst 7643 7644 7597 7651 7655
= 7637 175
+ 7631 1
+ 7473 5
= 7658 7659
+ 7506 5
+ 7661 1
+ 7514 5
= 7662 7663
all 7664
spec 29 59 304
spec 7665 1 7666
spec 7660 5 7667
refl 7635
law 7669
subst 7657 7634 7639 7668 7670
subst 7638 7640 7597 7656 7671
addS 60 5
law 7673
subst 7633 7635 7597 7672 7674
= 7628 6803
refl 7626
law 7677
subst 7676 58 60 304 7678
subst 7629 7630 7597 7675 7679
mulS 6 1
law 7681
subst 7625 7626 7597 7680 7682
intro 7683
gen 7684
mp 7600 7623 7685
gen 7686
mp 63 7595 7687
intro 7688
* 51 175
= 7690 175
imp 56 7691
all 7692
* 51 0
= 7694 0
ind 56
mul0 51
law 7697
mp 7695 7696 7698
* 51 6
= 7700 1
+ 55 51
* 51 5
+ 7703 51
= 7704 1
+ 55 0
s 7706
+ 7703 0
s 7708
= 7709 1
s 55
s 7703
= 7712 175
refl 7711
law 7714
subst 7713 55 1 304 7715
= 7709 175
add0 55
law 7718
refl 7707
law 7720
subst 7717 7706 55 7719 7721
subst 7710 7711 175 7716 7722
addS 55 0
law 7724
subst 7705 7707 175 7723 7725
mulS 51 1
law 7727
subst 7701 7702 175 7726 7728
intro 7729
gen 7730
mp 7693 7699 7731
mp 57 7689 7732
intro 7733
= 837 1
+ 779 1
+ 7464 5
= 7737 1
= 7737 13
refl 7736
law 7740
subst 7739 779 0 7569 7741
subst 7738 2 1 7404 7742
mulS 1 0
law 7744
subst 7735 7736 1 7743 7745
gen 7746
mp 54 7734 7747
intro 7748
* 0 175
= 7750 0
imp 49 7751
all 7752
* 0 0
= 7754 0
ind 49
mul0 0
law 7757
mp 7755 7756 7758
* 0 6
= 7760 1
+ 48 0
+ 7562 0
= 7763 1
add0 48
law 7765
subst 7764 48 0 304 7766
mulS 0 1
law 7768
subst 7761 7762 0 7767 7769
intro 7770
gen 7771
mp 7753 7759 7772
mp 50 7749 7773
intro 7774
= 107 25
imp 7776 224
= 122 8
imp 7778 5911
all 7779
spec 40 17 304
spec 7780 5 7781
spec 7777 1 7782
= 140 1
= 6870 1
spec 14 5 4552
subst 7785 13 8 7786 304
subst 7784 42 8 7787 6910
mp 36 7783 7788
intro 7789
gen 7790
gen 7791
gen 7792
mp 47 7775 7793
intro 7794
+ 17 175
= 7796 6550
imp 7797 37
imp 38 7798
all 7799
= 1835 4556
imp 7801 98
ind 38
subst 7385 4556 1 4560 304
subst 4084 1835 1 7804 6817
intro 7805
mp 7802 7803 7806
= 6865 9
inj 25 8
law 7809
+ 106 6
= 7811 1
subst 7812 6550 9 6572 304
= 1 7811
addS 17 1
law 7815
refl 7796
law 7817
subst 7814 7796 6865 7816 7818
subst 6868 7796 9 7813 7819
mp 7808 7810 7820
mp 36 304 7821
intro 7822
intro 7823
gen 7824
mp 7800 7807 7825
gen 7826
gen 7827
mp 41 7795 7828
intro 7829
+ 106 18
= 7831 1
+ 7417 5
= 7833 1
+ 7343 1
+ 17 106
+ 7836 1
+ 17 107
= 7837 7838
spec 4460 17 4461
spec 7839 1 7840
= 7833 13
spec 4797 5 4798
refl 19
law 7844
subst 7842 18 7343 7843 7845
subst 7834 7835 31 7841 7846
= 1 7833
+ 7417 1
+ 106 25
= 7849 7850
spec 4681 5 4682
spec 7851 1 7852
subst 7848 19 20 7853 7845
subst 7832 19 31 7847 7854
gen 7855
gen 7856
gen 7857
mp 35 7830 7858
intro 7859
+ 17 13
+ 140 17
= 1 7862
spec 4681 1 4682
spec 4459 5 7864
refl 26
law 7866
subst 7863 26 7861 7865 7867
= 7831 107
refl 20
law 7870
subst 7869 8 13 1815 7871
subst 7832 7861 26 7868 7872
subst 7834 20 26 7873 7853
gen 7874
gen 7875
gen 7876
mp 30 7860 7877
intro 7878
+ 18 175
+ 17 6550
= 7880 7881
imp 21 7882
all 7883
+ 8 0
+ 5 4556
= 7885 7886
ind 21
+ 18 0
= 7889 1
= 18 25
= 1 1835
refl 4556
law 7893
subst 7892 4556 1 4560 7894
refl 8
law 7896
subst 7891 1 4556 7895 7897
add0 8
law 7899
subst 7890 8 7886 7898 7900
mp 7887 7888 7901
+ 7417 6
= 7903 1
s 19
s 7833
= 7906 1
s 20
s 7831
= 7909 1
+ 17 9
+ 106 6567
= 7912 107
refl 7911
law 7914
subst 7913 9 6550 6575 7915
= 1 7912
addS 17 8
law 7918
subst 7917 7911 7908 7919 7915
subst 7910 7911 7881 7916 7920
= 7906 175
refl 7905
law 7923
subst 7922 19 20 304 7924
subst 7907 7908 7881 7921 7925
addS 18 1
law 7927
subst 7904 7905 7881 7926 7928
intro 7929
gen 7930
mp 7884 7902 7931
gen 7932
gen 7933
mp 24 7879 7934
intro 7935
+ 175 5
= 6550 7937
imp 14 7938
all 7939
= 4556 2
ind 14
= 1 312
refl 2
law 7944
subst 7943 2 1 7404 7945
subst 7383 1 2 7946 4560
mp 7941 7942 7947
s 13
+ 6 17
= 1 7950
spec 11 1 304
spec 10 5 7952
refl 7937
law 7954
subst 7951 7937 7949 7953 7955
= 6567 175
refl 9
law 7958
subst 7957 8 13 304 7959
subst 6568 7949 7937 7956 7960
subst 6811 9 7937 7961 6572
intro 7962
gen 7963
mp 7940 7948 7964
gen 7965
mp 16 7936 7966
intro 7967
+ 6 175
s 6550
= 7969 7970
imp 10 7971
all 7972
+ 175 0
= 7974 4557
ind 10
+ 6 0
= 7977 1
subst 6755 1 4556 7895 5823
add0 175
law 7980
subst 7978 175 4557 7979 7981
mp 7975 7976 7982
+ 150 6
= 7984 1
s 7
s 6812
= 7987 1
s 9
s 6567
= 7990 175
refl 7989
law 7992
subst 7991 9 6550 6575 7993
= 7987 175
refl 7986
law 7996
subst 7995 7 9 304 7997
subst 7988 7989 7970 7994 7998
addS 6 1
law 8000
subst 7985 7986 7970 7999 8001
intro 8002
gen 8003
mp 7973 7983 8004
gen 8005
mp 12 7968 8006
intro 8007
+ 0 175
= 8009 175
imp 3 8010
all 8011
+ 0 0
= 8013 0
ind 3
add0 0
law 8016
mp 8014 8015 8017
+ 0 6
= 8019 1
s 2
= 313 175
refl 8021
law 8023
subst 8022 2 1 304 8024
addS 0 1
law 8026
subst 8020 8021 175 8025 8027
intro 8028
gen 8029
mp 8012 8018 8030
mp 4 8008 8031"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 1 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 3 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (0 + n1)) + n6) = (0 + n0)) → False)) → False) → (((n2 + ((n1 * n4) + (n0 * n5))) = (n3 + ((n0 * n4) + (n1 * n5)))) → (((((∀ n6 : Nat, ((((n0 + n3) + n6) = (n1 + n2)) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ (0 + n3)) + n6) = (0 + n2)) → False)) → False)) → ((((∀ n6 : Nat, ((((Nat.succ (0 + n3)) + n6) = (0 + n2)) → False)) → False) → ((∀ n6 : Nat, ((((n0 + n3) + n6) = (n1 + n2)) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (0 + n1)) + n6) = (0 + n0))) → (((n2 + ((n1 * n4) + (n0 * n5))) = (n3 + ((n0 * n4) + (n1 * n5)))) → (((∃ n6 : Nat, (((n0 + n3) + n6) = (n1 + n2))) → (∃ n6 : Nat, (((Nat.succ (0 + n3)) + n6) = (0 + n2)))) ∧ ((∃ n6 : Nat, (((Nat.succ (0 + n3)) + n6) = (0 + n2))) → (∃ n6 : Nat, (((n0 + n3) + n6) = (n1 + n2))))))))))))) :=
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
