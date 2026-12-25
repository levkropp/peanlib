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
  peanis_table% "v n3
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 9 1
= 10 3
imp 11 5
all 12
imp 13 5
+ 9 3
= 2 15
imp 16 5
all 17
imp 18 5
+ 0 3
= 10 20
imp 21 5
all 22
imp 23 5
imp 24 5
imp 19 25
imp 26 5
imp 14 27
imp 8 28
all 29
all 30
all 31"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 8 18
bot
imp 76 77
all 78
imp 79 77
all 80
all 81
v n3
+ 83 1
= 84 17
imp 85 77
all 86
imp 87 77
= 25 5
imp 89 77
all 90
imp 91 77
= 84 5
imp 93 77
all 94
imp 95 77
imp 92 96
imp 88 97
all 98
all 99
all 100
= 84 18
imp 102 77
all 103
imp 104 77
+ 83 5
= 25 106
imp 107 77
all 108
imp 109 77
imp 110 77
imp 105 111
imp 112 77
imp 92 113
imp 96 114
all 115
all 116
all 117
v n4
+ 119 1
= 120 5
imp 121 77
all 122
imp 123 77
= 120 106
imp 125 77
all 126
imp 127 77
+ 119 5
= 84 129
imp 130 77
all 131
imp 132 77
imp 133 77
imp 128 134
imp 135 77
imp 96 136
imp 124 137
v n5
+ 139 1
= 140 5
imp 141 77
all 142
imp 143 77
= 140 18
imp 145 77
all 146
imp 147 77
+ 139 5
= 25 149
imp 150 77
all 151
imp 152 77
imp 153 77
imp 148 154
imp 155 77
imp 92 156
imp 144 157
all 158
hyp
spec 117 17 160
spec 159 5 161
spec 138 1 162
gen 163
gen 164
gen 165
intro 166
= 120 17
imp 168 77
all 169
imp 170 77
imp 92 124
imp 171 172
= 140 17
imp 174 77
all 175
imp 176 77
imp 92 144
imp 177 178
all 179
spec 100 17 160
spec 180 1 181
spec 173 8 182
mp 96 183 160
= 8 106
imp 185 77
all 186
imp 187 77
spec 81 5 160
spec 188 1 189
mp 80 184 190
mp 105 160 191
all 173
spec 100 5 160
spec 193 1 194
spec 98 25 195
mp 92 196 160
= 8 129
imp 198 77
all 199
imp 200 77
spec 81 17 160
spec 201 1 202
mp 188 197 203
mp 110 192 204
intro 205
intro 206
intro 207
gen 208
gen 209
gen 210
mp 118 167 211
intro 212
= 140 83
imp 214 77
all 215
imp 216 77
+ 119 8
= 218 17
spec 215 8 160
+ 139 18
= 221 1
= 1 83
= 1 129
refl 84
law 225
subst 224 84 17 160 226
refl 17
law 228
subst 223 17 84 227 229
= 221 13
= 1 119
+ 139 17
= 1 233
refl 129
law 235
subst 234 129 83 160 236
refl 83
law 238
subst 232 83 129 237 239
+ 5 119
+ 1 241
+ 129 1
+ 233 5
= 1 244
= 244 1
+ 241 1
+ 17 139
+ 248 5
= 249 1
+ 1 119
+ 5 251
+ 83 8
+ 5 84
= 253 254
all 255
spec 34 5 160
spec 256 1 257
spec 32 119 258
+ 5 120
+ 17 149
= 261 25
+ 1 139
= 140 263
spec 15 119 160
spec 264 1 265
refl 260
law 267
subst 262 120 251 266 268
+ 248 1
+ 17 140
= 270 271
+ 106 1
= 273 253
all 274
spec 23 5 160
spec 275 119 276
spec 272 1 277
subst 250 260 252 269 278
subst 250 252 242 259 279
= 244 13
spec 264 5 265
refl 243
law 283
subst 281 129 241 282 284
subst 246 247 242 280 285
subst 245 243 242 286 284
+ 119 13
+ 5 17
+ 139 289
= 290 1
+ 1 129
+ 5 233
= 293 8
refl 292
law 295
subst 294 129 241 282 296
+ 139 8
+ 5 140
= 298 299
v n6
+ 301 8
+ 301 1
+ 5 303
= 302 304
all 305
spec 34 119 160
spec 306 1 307
spec 300 5 308
subst 291 292 242 297 309
= 221 140
+ 1 17
= 25 312
spec 15 5 160
spec 313 1 314
refl 218
law 316
subst 311 8 13 315 317
subst 222 288 242 310 318
subst 222 242 243 287 319
subst 231 129 83 240 320
subst 222 84 17 230 321
mp 219 220 322
intro 323
mp 217 160 324
intro 325
gen 326
mp 87 160 327
intro 328
dne 329
mp 171 160 330
intro 331
gen 332
mp 87 160 333
intro 334
dne 335
intro 336
intro 337
gen 338
gen 339
gen 340
mp 101 213 341
intro 342
= 13 8
spec 78 5 160
spec 15 1 160
spec 14 5 346
mp 344 345 347
intro 348
gen 349
gen 350
mp 82 343 351
intro 352
s 1
* 57 354
* 5 354
* 17 356
= 355 357
imp 72 358
all 359
* 47 0
* 1 0
* 5 362
= 361 363
ind 72
* 57 0
= 366 1
= 0 1
* 5 0
* 17 0
= 370 58
= 1 369
mul0 1
law 373
refl 362
law 375
subst 372 362 0 374 376
refl 369
law 378
subst 371 0 362 377 379
= 1 370
mul0 5
law 382
subst 381 369 0 383 379
subst 368 369 363 380 384
mul0 47
law 386
subst 367 0 363 385 387
mp 364 365 388
* 83 17
* 390 6
= 391 1
+ 70 57
* 390 5
+ 394 390
= 395 1
+ 71 57
* 83 57
+ 398 390
= 399 1
+ 47 5
* 17 401
+ 57 17
* 83 403
* 83 1
= 404 405
* 17 6
= 1 407
mulS 5 1
law 409
refl 356
law 411
subst 408 356 401 410 412
refl 402
law 414
subst 406 401 356 413 415
= 1 404
+ 57 1
* 83 418
+ 398 405
= 419 420
* 119 8
* 119 5
* 119 1
+ 423 424
= 422 425
all 426
spec 62 17 160
spec 427 47 428
spec 421 5 429
subst 417 402 397 430 415
subst 400 402 357 416 431
+ 1 390
= 395 433
refl 393
law 435
subst 434 70 71 160 436
subst 396 397 357 432 437
mulS 57 1
law 439
subst 392 393 357 438 440
intro 441
gen 442
mp 360 389 443
gen 444
gen 445
mp 75 353 446
intro 447
+ 83 17
* 449 5
= 450 1
* 1 18
* 5 449
= 453 1
* 1 17
+ 455 52
* 5 83
* 5 17
+ 457 458
= 459 1
+ 58 52
* 83 5
+ 462 458
+ 462 1
= 463 464
spec 54 1 160
spec 53 5 466
refl 461
law 468
subst 465 52 47 467 469
+ 1 458
= 459 471
spec 53 17 466
refl 456
law 474
subst 472 455 58 473 475
subst 460 461 65 470 476
* 5 84
+ 457 47
= 478 479
spec 62 1 160
spec 61 17 481
spec 480 5 482
subst 454 456 65 477 483
* 449 1
* 1 449
= 485 486
spec 54 18 160
spec 487 1 488
subst 451 452 65 484 489
gen 490
gen 491
gen 492
mp 69 448 493
intro 494
+ 5 354
* 17 496
* 17 354
+ 57 498
= 497 499
imp 60 500
all 501
+ 1 0
* 5 503
+ 47 369
= 504 505
ind 60
+ 5 0
* 17 508
= 509 1
= 57 1
+ 47 0
+ 57 0
= 513 418
refl 512
law 515
subst 514 0 369 384 516
= 1 513
add0 47
law 519
subst 518 512 47 520 516
subst 511 512 505 517 521
= 509 58
add0 1
law 524
refl 504
law 526
subst 523 503 1 525 527
subst 510 47 505 522 528
mp 506 507 529
+ 17 6
* 83 531
= 532 1
* 17 9
s 18
* 83 535
= 536 1
+ 56 17
* 83 18
+ 539 83
= 540 1
+ 59 17
+ 390 462
+ 543 83
= 544 1
+ 58 17
+ 57 546
+ 462 83
+ 390 548
+ 390 1
= 549 550
* 83 6
= 1 552
mulS 17 1
law 554
refl 498
law 556
subst 553 498 546 555 557
refl 547
law 559
subst 551 546 498 558 560
+ 543 1
+ 390 464
= 562 563
* 119 83
+ 565 5
+ 566 1
+ 565 8
= 567 568
all 569
spec 23 57 160
spec 570 58 571
spec 564 17 572
subst 545 547 499 561 573
+ 1 83
= 540 575
refl 538
law 577
subst 576 56 59 160 578
subst 541 542 499 574 579
mulS 17 8
law 581
subst 537 538 499 580 582
= 532 405
addS 5 1
law 585
refl 497
law 587
subst 584 496 9 586 588
subst 533 534 499 583 589
intro 590
gen 591
mp 502 530 592
gen 593
gen 594
mp 63 495 595
intro 596
* 354 5
= 356 598
imp 53 599
all 600
= 362 36
ind 53
= 369 1
* 0 5
= 1 605
spec 37 1 160
refl 36
law 608
subst 606 36 0 607 609
subst 604 0 36 610 374
mp 602 603 611
= 407 1
= 403 1
+ 52 5
* 6 17
= 1 616
spec 50 1 160
spec 49 5 618
refl 598
law 620
subst 617 598 615 619 621
= 403 312
refl 401
law 624
subst 623 47 52 160 625
subst 614 615 598 622 626
subst 613 401 598 627 410
intro 628
gen 629
mp 601 612 630
gen 631
mp 55 597 632
intro 633
* 6 354
+ 356 354
= 635 636
imp 49 637
all 638
* 354 0
+ 362 0
= 640 641
ind 49
* 6 0
= 644 1
+ 369 0
= 1 646
add0 362
law 648
refl 641
law 650
subst 647 641 362 649 651
subst 368 362 641 652 377
mul0 354
law 654
subst 645 0 641 653 655
mp 642 643 656
s 17
* 658 6
= 659 1
+ 46 6
* 658 5
+ 662 658
= 663 1
+ 48 6
+ 57 5
+ 666 658
= 667 1
+ 48 5
s 669
+ 666 17
s 671
= 672 1
+ 401 1
s 674
+ 403 5
s 676
= 677 1
+ 401 354
+ 403 6
+ 1 6
= 680 681
refl 679
law 683
subst 682 401 356 413 684
= 1 680
addS 401 1
law 687
subst 686 679 675 688 684
subst 678 679 636 685 689
= 672 354
+ 666 1
+ 418 5
= 692 693
+ 390 5
+ 695 1
+ 550 5
= 696 697
all 698
spec 29 47 160
spec 699 1 700
spec 694 5 701
refl 670
law 703
subst 691 669 674 702 704
subst 673 675 636 690 705
addS 48 5
law 707
subst 668 670 636 706 708
+ 1 658
= 663 710
refl 661
law 712
subst 711 46 48 160 713
subst 664 665 636 709 714
mulS 6 1
law 716
subst 660 661 636 715 717
intro 718
gen 719
mp 639 657 720
gen 721
mp 51 634 722
intro 723
* 39 354
= 725 354
imp 44 726
all 727
* 39 0
= 729 0
ind 44
mul0 39
law 732
mp 730 731 733
* 39 6
= 735 1
+ 43 39
* 39 5
+ 738 39
= 739 1
+ 43 0
s 741
+ 738 0
s 743
= 744 1
s 43
s 738
= 747 354
refl 746
law 749
subst 748 43 1 160 750
= 744 354
add0 43
law 753
refl 742
law 755
subst 752 741 43 754 756
subst 745 746 354 751 757
addS 43 0
law 759
subst 740 742 354 758 760
mulS 39 1
law 762
subst 736 737 354 761 763
intro 764
gen 765
mp 728 734 766
mp 45 724 767
intro 768
* 5 39
= 770 1
+ 362 1
+ 369 5
= 773 1
spec 3 1 160
= 773 13
refl 772
law 777
subst 776 362 0 374 778
subst 774 2 1 775 779
mulS 1 0
law 781
subst 771 772 1 780 782
gen 783
mp 42 769 784
intro 785
* 0 354
= 787 0
imp 37 788
all 789
* 0 0
= 791 0
ind 37
mul0 0
law 794
mp 792 793 795
* 0 6
= 797 1
+ 36 0
+ 605 0
= 800 1
add0 36
law 802
subst 801 36 0 160 803
mulS 0 1
law 805
subst 798 799 0 804 806
intro 807
gen 808
mp 790 796 809
mp 38 786 810
intro 811
+ 83 18
= 813 1
+ 449 5
= 815 1
+ 289 1
+ 17 83
+ 818 1
+ 17 84
= 819 820
spec 275 17 276
spec 821 1 822
= 815 13
= 84 575
spec 15 17 160
spec 825 5 826
refl 19
law 828
subst 824 18 289 827 829
subst 816 817 31 823 830
= 1 815
+ 449 1
+ 83 25
= 833 834
= 243 218
all 836
spec 23 17 160
spec 837 5 838
spec 835 1 839
subst 832 19 20 840 829
subst 814 19 31 831 841
gen 842
gen 843
gen 844
mp 35 812 845
intro 846
+ 17 13
+ 106 17
= 1 849
spec 837 1 838
spec 274 5 851
refl 26
law 853
subst 850 26 848 852 854
= 813 84
refl 20
law 857
subst 856 8 13 315 858
subst 814 848 26 855 859
subst 816 20 26 860 840
gen 861
gen 862
gen 863
mp 30 847 864
intro 865
+ 18 354
+ 17 496
= 867 868
imp 21 869
all 870
+ 8 0
+ 5 503
= 872 873
ind 21
+ 18 0
= 876 1
= 18 25
= 1 508
refl 503
law 880
subst 879 503 1 525 881
refl 8
law 883
subst 878 1 503 882 884
add0 8
law 886
subst 877 8 873 885 887
mp 874 875 888
+ 449 6
= 890 1
s 19
s 815
= 893 1
s 20
s 813
= 896 1
+ 17 9
+ 83 535
= 899 84
= 1 531
refl 496
law 902
subst 901 496 9 586 903
refl 898
law 905
subst 900 9 496 904 906
= 1 899
addS 17 8
law 909
subst 908 898 895 910 906
subst 897 898 868 907 911
= 893 354
refl 892
law 914
subst 913 19 20 160 915
subst 894 895 868 912 916
addS 18 1
law 918
subst 891 892 868 917 919
intro 920
gen 921
mp 871 889 922
gen 923
gen 924
mp 24 866 925
intro 926
+ 354 5
= 496 928
imp 14 929
all 930
= 503 2
ind 14
= 508 1
+ 0 5
= 1 935
refl 2
law 937
subst 936 2 1 775 938
subst 934 1 2 939 525
mp 932 933 940
= 531 1
= 535 1
s 13
+ 6 17
= 1 945
spec 11 1 160
spec 10 5 947
refl 928
law 949
subst 946 928 944 948 950
= 535 354
refl 9
law 953
subst 952 8 13 160 954
subst 943 944 928 951 955
subst 942 9 928 956 586
intro 957
gen 958
mp 931 941 959
gen 960
mp 16 927 961
intro 962
+ 6 354
s 496
= 964 965
imp 10 966
all 967
+ 354 0
s 503
= 969 970
ind 10
+ 6 0
= 973 1
= 6 354
refl 354
law 976
subst 975 1 503 882 977
add0 354
law 979
subst 974 354 970 978 980
mp 971 972 981
+ 658 6
= 983 1
s 7
+ 658 5
s 986
= 987 1
s 9
s 535
= 990 354
refl 989
law 992
subst 991 9 496 904 993
= 987 354
refl 985
law 996
subst 995 7 9 160 997
subst 988 989 965 994 998
addS 6 1
law 1000
subst 984 985 965 999 1001
intro 1002
gen 1003
mp 968 982 1004
gen 1005
mp 12 963 1006
intro 1007
+ 0 354
= 1009 354
imp 3 1010
all 1011
+ 0 0
= 1013 0
ind 3
add0 0
law 1016
mp 1014 1015 1017
+ 0 6
= 1019 1
s 2
s 935
= 1022 354
refl 1021
law 1024
subst 1023 2 1 160 1025
addS 0 1
law 1027
subst 1020 1021 354 1026 1028
intro 1029
gen 1030
mp 1012 1018 1031
mp 4 1008 1032"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → ((((∀ n3 : Nat, (((n0 + n3) = (n1 + n2)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = (n0 + n2)) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = n2)) → ((∃ n3 : Nat, ((n1 + n3) = n2)) → ((∃ n3 : Nat, ((n0 + n3) = (n1 + n2))) ∧ (∃ n3 : Nat, ((n1 + n3) = (n0 + n2))))))))) :=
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
