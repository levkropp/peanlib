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
  peanis_table% "v n2
* 0 0
v n0
+ 1 2
v n1
* 4 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
+ 0 2
= 11 4
imp 12 7
all 13
imp 14 7
imp 10 15
all 16
all 17"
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
= 2 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 6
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
imp 135 134
imp 97 156
all 157
all 158
imp 152 93
imp 97 160
all 161
all 162
* 17 17
s 164
+ 165 1
* 5 5
= 166 167
imp 168 83
all 169
imp 170 83
imp 134 171
all 172
all 173
= 1 5
imp 175 83
= 7 17
imp 177 83
all 178
imp 179 83
s 167
+ 181 1
= 182 164
imp 183 83
all 184
imp 185 83
+ 167 1
= 187 164
imp 188 83
all 189
imp 190 83
* 1 1
= 192 167
= 166 5
imp 194 83
all 195
imp 196 83
= 167 1
imp 198 83
imp 197 199
hyp
spec 137 192 201
spec 200 167 202
mp 186 203 201
mp 193 204 201
intro 205
+ 164 1
= 207 167
imp 208 83
all 209
imp 210 83
= 207 5
imp 212 83
all 213
imp 214 83
= 8 164
imp 216 83
all 217
imp 218 83
imp 219 198
imp 215 220
spec 162 192 201
spec 221 167 222
mp 191 223 201
mp 211 224 201
mp 193 206 225
intro 226
= 187 181
imp 228 83
all 229
imp 230 83
= 207 165
imp 232 83
all 233
imp 234 83
imp 197 215
imp 235 236
* 101 101
+ 238 1
= 239 17
imp 240 83
all 241
imp 242 83
= 239 5
imp 244 83
all 245
imp 246 83
imp 97 247
imp 243 248
all 249
s 192
spec 114 192 201
spec 250 251 252
spec 237 167 253
spec 91 192 201
mp 231 254 255
mp 186 256 201
mp 191 227 257
intro 258
spec 173 1 201
spec 172 5 260
mp 180 261 201
mp 186 259 262
intro 263
spec 158 1 201
spec 157 5 265
mp 152 266 201
mp 176 267 201
mp 180 264 268
intro 269
= 17 1
imp 271 110
spec 99 5 201
spec 272 1 273
refl 1
law 275
subst 175 1 5 201 276
mp 93 274 277
mp 97 201 278
intro 279
mp 176 270 280
intro 281
imp 110 83
= 8 101
imp 284 83
all 285
imp 286 83
imp 283 287
spec 154 5 201
spec 288 1 289
mp 148 290 201
mp 152 282 291
intro 292
dne 293
intro 294
gen 295
gen 296
intro 297
s 238
+ 299 1
= 300 164
imp 301 83
all 302
imp 303 83
v n4
* 305 305
s 306
+ 307 1
= 308 167
imp 309 83
all 310
imp 311 83
= 1 17
s 101
+ 314 5
= 1 315
refl 117
law 317
subst 316 117 5 201 318
refl 5
law 320
subst 313 5 117 319 321
s 51
* 323 17
* 324 141
+ 325 192
* 323 1
+ 326 327
+ 165 328
* 117 117
= 329 330
* 315 315
= 300 332
imp 333 83
spec 334 328 201
* 323 101
* 336 6
+ 337 167
* 323 5
+ 338 339
+ 299 340
= 341 1
* 1 17
+ 17 164
+ 17 344
+ 343 345
+ 343 346
+ 192 347
+ 1 348
+ 1 349
+ 51 350
= 1 332
= 332 1
+ 51 42
* 354 354
+ 5 101
+ 51 356
* 357 357
= 358 1
+ 343 344
+ 343 360
+ 192 361
+ 1 362
+ 354 363
* 5 101
+ 101 238
+ 365 366
+ 365 367
+ 167 368
+ 5 369
+ 357 370
= 371 1
+ 42 363
+ 51 373
+ 356 370
+ 51 375
+ 51 1
= 376 377
= 375 1
+ 17 363
+ 1 380
+ 101 370
+ 5 382
= 383 8
= 382 1
+ 17 362
+ 1 386
+ 101 369
+ 5 388
= 389 8
= 388 1
+ 17 361
+ 192 392
+ 101 368
+ 167 394
= 395 187
= 394 1
+ 17 360
+ 343 398
+ 101 367
+ 365 400
+ 365 1
= 401 402
+ 101 402
+ 365 102
= 404 405
+ 305 8
+ 305 1
+ 5 408
= 407 409
all 410
spec 34 17 201
spec 411 343 412
spec 406 344 413
refl 399
law 415
subst 403 398 346 414 416
spec 406 360 413
subst 397 399 347 417 418
refl 393
law 420
subst 396 392 347 419 421
+ 101 187
+ 167 102
= 423 424
spec 411 192 412
spec 425 361 426
subst 391 393 348 422 427
refl 387
law 429
subst 390 386 348 428 430
+ 101 8
+ 5 102
= 432 433
spec 411 1 412
spec 434 362 435
subst 385 387 349 431 436
refl 381
law 438
subst 384 380 349 437 439
+ 356 1
= 441 433
spec 23 1 201
spec 22 17 443
spec 442 363 444
subst 379 381 350 440 445
refl 374
law 447
subst 378 373 350 446 448
+ 357 1
+ 51 441
= 450 451
+ 51 5
+ 453 1
+ 51 8
= 454 455
all 456
spec 23 51 201
spec 457 42 458
spec 452 363 459
subst 372 374 351 449 460
* 51 354
* 42 354
+ 462 463
* 51 357
* 356 357
+ 465 466
= 467 1
+ 354 463
+ 357 466
= 470 450
= 466 1
+ 192 343
+ 1 473
+ 474 360
+ 167 365
+ 5 476
+ 477 367
= 478 1
+ 473 360
+ 1 480
+ 476 367
+ 5 482
= 483 8
+ 476 1
+ 167 402
= 485 486
+ 164 5
+ 488 1
+ 164 8
= 489 490
all 491
spec 23 192 201
spec 492 343 493
spec 487 360 494
refl 481
law 496
subst 484 480 362 495 497
+ 477 1
+ 5 485
= 499 500
spec 22 473 443
spec 501 360 502
subst 479 481 363 498 503
* 1 354
* 17 354
+ 505 506
* 5 357
* 101 357
+ 508 509
= 510 1
+ 474 506
+ 477 509
= 513 499
= 509 1
+ 343 164
+ 17 516
spec 406 164 413
* 17 51
* 17 42
+ 519 520
* 101 51
* 101 356
+ 522 523
= 524 1
+ 17 520
+ 101 523
= 527 102
= 523 1
+ 70 164
* 101 5
+ 531 238
+ 1 238
= 532 533
* 101 1
* 1 101
= 535 536
spec 66 17 201
spec 537 1 538
refl 530
law 540
subst 534 70 343 539 541
* 101 8
+ 531 535
= 543 544
* 305 8
* 305 5
* 305 1
+ 547 548
= 546 549
all 550
spec 74 17 201
spec 551 1 552
spec 545 17 553
subst 529 530 516 542 554
refl 526
law 556
subst 528 520 516 555 557
+ 1 523
= 524 559
spec 53 17 201
refl 521
law 562
subst 560 519 17 561 563
subst 525 526 517 558 564
* 101 377
+ 522 535
= 566 567
spec 551 51 552
spec 568 42 569
subst 515 521 517 565 570
subst 515 517 360 518 571
refl 512
law 573
subst 514 506 360 572 574
+ 1 509
= 510 576
= 508 1
* 1 42
+ 52 579
* 5 51
* 5 356
+ 581 582
= 583 1
+ 1 579
+ 5 582
= 586 8
* 5 8
+ 167 59
= 588 589
spec 74 1 201
spec 73 1 591
spec 590 17 592
refl 585
law 594
subst 587 579 473 593 595
+ 1 582
= 583 597
spec 53 1 201
refl 580
law 600
subst 598 52 1 599 601
subst 584 585 474 596 602
* 5 377
+ 581 59
= 604 605
spec 73 51 591
spec 606 42 607
subst 578 580 474 603 608
refl 507
law 610
subst 577 505 474 609 611
subst 511 512 475 575 612
* 356 1
+ 59 535
= 614 615
spec 80 1 201
spec 79 17 617
spec 616 354 618
subst 472 507 475 613 619
subst 472 475 363 504 620
refl 469
law 622
subst 471 463 363 621 623
+ 1 466
= 467 625
= 465 1
* 51 51
* 51 42
+ 628 629
* 51 356
+ 628 631
= 632 1
+ 51 629
+ 51 631
= 635 377
= 631 1
* 51 17
+ 55 638
* 51 5
* 51 101
+ 640 641
= 642 1
+ 1 638
+ 5 641
= 645 8
spec 56 17 201
refl 644
law 648
subst 646 638 17 647 649
+ 1 641
= 642 651
spec 56 1 201
refl 639
law 654
subst 652 55 1 653 655
subst 643 644 42 650 656
* 51 8
+ 640 55
= 658 659
all 660
spec 74 51 201
spec 661 1 662
spec 660 17 663
subst 637 639 42 657 664
refl 634
law 666
subst 636 629 42 665 667
+ 1 631
= 632 669
spec 56 51 201
refl 630
law 672
subst 670 628 51 671 673
subst 633 634 354 668 674
* 51 377
+ 628 55
= 676 677
spec 661 51 662
spec 678 42 679
subst 627 630 354 675 680
refl 464
law 682
subst 626 462 354 681 683
subst 468 469 364 624 684
* 357 1
+ 55 614
= 686 687
* 453 1
+ 55 59
= 689 690
all 691
spec 80 51 201
spec 692 42 693
spec 688 354 694
subst 359 464 364 685 695
subst 359 364 351 461 696
* 354 117
* 357 315
= 699 686
= 315 1
+ 51 17
+ 702 1
+ 51 101
+ 704 5
= 705 1
+ 51 25
+ 101 5
+ 51 708
= 709 377
+ 1 101
= 102 711
spec 15 17 201
spec 712 1 713
refl 707
law 715
subst 710 25 42 714 716
+ 704 1
+ 51 102
= 718 719
spec 457 17 458
spec 720 1 721
subst 706 707 354 717 722
= 315 13
= 314 1
+ 17 51
spec 712 51 713
+ 101 51
= 1 728
= 728 1
+ 17 0
s 731
+ 101 0
s 733
= 734 141
add0 17
law 736
refl 732
law 738
subst 735 731 17 737 739
addS 17 0
law 741
subst 730 732 116 740 742
refl 726
law 744
subst 729 726 116 743 745
subst 725 726 702 727 746
subst 724 116 702 747 318
subst 701 703 354 723 748
refl 698
law 750
subst 700 117 354 749 751
* 1 315
= 332 753
refl 330
law 755
subst 754 117 354 749 756
subst 353 698 355 752 757
subst 353 355 351 697 758
subst 352 330 351 759 756
+ 51 164
+ 17 17
+ 343 762
+ 343 763
+ 192 764
+ 1 765
+ 1 766
+ 761 767
+ 51 238
+ 101 101
+ 365 770
+ 365 771
+ 167 772
+ 5 773
+ 5 774
+ 769 775
= 776 1
+ 164 767
+ 51 778
+ 238 775
+ 51 780
= 781 377
= 780 1
+ 164 766
+ 1 784
+ 238 774
+ 5 786
= 787 8
= 786 1
+ 164 765
+ 1 790
+ 238 773
+ 5 792
= 793 8
= 792 1
+ 164 764
+ 192 796
+ 238 772
+ 167 798
= 799 187
= 798 1
+ 164 763
+ 343 802
+ 238 771
+ 365 804
= 805 402
= 804 1
+ 164 762
+ 343 808
+ 238 770
+ 365 810
= 811 402
= 810 1
+ 164 17
+ 17 814
+ 238 101
+ 101 816
= 817 102
= 239 533
spec 15 164 201
spec 819 17 820
refl 815
law 822
subst 818 814 344 821 823
+ 238 102
+ 101 239
= 825 826
+ 306 8
+ 306 1
+ 5 829
= 828 830
all 831
spec 34 164 201
spec 832 17 833
spec 827 17 834
subst 813 815 345 824 835
refl 809
law 837
subst 812 808 345 836 838
+ 238 402
+ 365 239
= 840 841
spec 832 343 833
spec 842 762 843
subst 807 809 346 839 844
refl 803
law 846
subst 806 802 346 845 847
spec 842 763 843
subst 801 803 347 848 849
refl 797
law 851
subst 800 796 347 850 852
+ 238 187
+ 167 239
= 854 855
spec 832 192 833
spec 856 764 857
subst 795 797 348 853 858
refl 791
law 860
subst 794 790 348 859 861
+ 238 8
+ 5 239
= 863 864
spec 832 1 833
spec 865 765 866
subst 789 791 349 862 867
refl 785
law 869
subst 788 784 349 868 870
spec 865 766 866
subst 783 785 350 871 872
refl 779
law 874
subst 782 778 350 873 875
+ 769 1
+ 51 239
= 877 878
spec 457 164 458
spec 879 767 880
subst 777 779 351 876 881
+ 761 328
+ 769 340
= 884 877
= 340 1
+ 1 1
+ 765 887
+ 5 5
+ 773 889
= 890 1
+ 1 764
+ 1 892
+ 192 893
+ 5 772
+ 5 895
+ 167 896
= 897 1
+ 192 892
+ 1 899
+ 167 895
+ 5 901
= 902 8
+ 167 8
+ 5 187
= 904 905
+ 5 207
= 490 907
all 908
spec 34 192 201
spec 909 1 910
spec 906 764 911
refl 900
law 913
subst 903 899 766 912 914
spec 906 892 911
subst 898 900 767 915 916
+ 764 887
+ 192 918
+ 772 889
+ 167 920
= 921 187
= 920 1
+ 1 763
+ 1 924
+ 343 925
+ 5 771
+ 5 927
+ 365 928
= 929 1
+ 343 924
+ 1 931
+ 365 927
+ 5 933
= 934 8
+ 365 8
+ 5 402
= 936 937
* 17 305
+ 939 8
+ 939 1
+ 5 941
= 940 942
all 943
spec 34 343 201
spec 944 1 945
spec 938 763 946
refl 932
law 948
subst 935 931 892 947 949
spec 938 924 946
subst 930 932 893 950 951
+ 763 887
+ 343 953
+ 771 889
+ 365 955
= 956 402
= 955 1
+ 1 762
+ 1 959
+ 343 960
+ 5 770
+ 5 962
+ 365 963
= 964 1
+ 343 959
+ 1 966
+ 365 962
+ 5 968
= 969 8
spec 938 762 946
refl 967
law 972
subst 970 966 924 971 973
spec 938 959 946
subst 965 967 925 974 975
+ 762 887
+ 343 977
+ 770 889
+ 365 979
= 980 402
= 979 1
+ 1 42
+ 17 983
+ 5 356
+ 101 985
= 986 1
+ 17 42
+ 1 988
+ 101 356
+ 5 990
= 991 8
spec 434 17 435
refl 989
law 994
subst 992 988 959 993 995
spec 434 42 435
subst 987 989 960 996 997
+ 17 887
+ 17 999
+ 101 889
+ 101 1001
= 1002 102
= 1001 1
+ 1 25
+ 5 708
= 1006 8
refl 1005
law 1008
subst 1007 25 42 714 1009
spec 434 1 435
subst 1004 1005 983 1010 1011
refl 1000
law 1013
subst 1003 999 983 1012 1014
+ 770 1
+ 101 102
= 1016 1017
+ 305 5
+ 1019 1
= 1020 407
all 1021
spec 23 17 201
spec 1022 17 1023
spec 1018 887 1024
subst 982 1000 984 1015 1025
subst 982 984 960 998 1026
refl 978
law 1028
subst 981 977 960 1027 1029
+ 771 1
+ 365 1016
= 1031 1032
+ 939 5
+ 1034 1
= 1035 940
all 1036
spec 23 343 201
spec 1037 762 1038
spec 1033 887 1039
subst 958 978 961 1030 1040
subst 958 961 925 976 1041
refl 954
law 1043
subst 957 953 925 1042 1044
+ 772 1
+ 365 1031
= 1046 1047
spec 1037 763 1038
spec 1048 887 1049
subst 923 954 926 1045 1050
subst 923 926 893 952 1051
refl 919
law 1053
subst 922 918 893 1052 1054
+ 773 1
+ 167 1046
= 1056 1057
spec 492 764 493
spec 1058 887 1059
subst 891 919 894 1055 1060
subst 891 894 767 917 1061
+ 765 327
+ 773 339
= 1064 1056
= 339 1
+ 51 51
* 1067 1
* 1067 5
= 1069 1
+ 55 55
+ 640 640
= 1072 1
+ 1 55
+ 5 640
= 1075 8
refl 1074
law 1077
subst 1076 55 1 653 1078
+ 1 640
= 1072 1080
refl 1071
law 1082
subst 1081 55 1 653 1083
subst 1073 1074 887 1079 1084
= 1068 1071
spec 692 51 693
spec 1086 1 1087
subst 1070 1071 887 1085 1088
= 339 64
= 1 1067
= 1067 1
+ 51 0
s 1093
= 1094 141
add0 51
law 1096
refl 1094
law 1098
subst 1095 1093 51 1097 1099
addS 51 0
law 1101
subst 1092 1094 323 1100 1102
refl 1067
law 1104
subst 1091 1067 323 1103 1105
refl 327
law 1107
subst 1090 323 1067 1106 1108
subst 1066 1068 887 1089 1109
refl 1063
law 1111
subst 1065 327 887 1110 1112
+ 1 339
= 340 1114
= 338 1
+ 764 192
+ 772 167
= 1118 1
+ 192 763
+ 343 1120
+ 365 187
= 1122 486
spec 944 192 945
spec 1123 763 1124
+ 763 192
+ 343 1126
+ 771 167
+ 365 1128
= 1129 402
= 1128 1
+ 192 762
+ 343 1132
spec 1123 762 1124
+ 762 192
+ 343 1135
+ 770 167
+ 365 1137
= 1138 402
= 1137 1
+ 192 17
+ 17 1141
spec 425 17 426
+ 17 192
+ 17 1144
+ 101 167
+ 101 1146
= 1147 102
spec 712 192 713
refl 1145
law 1150
subst 1148 1144 1141 1149 1151
spec 1018 192 1024
subst 1140 1145 1142 1152 1153
subst 1140 1142 1132 1143 1154
refl 1136
law 1156
subst 1139 1135 1132 1155 1157
spec 1033 192 1039
subst 1131 1136 1133 1158 1159
subst 1131 1133 1120 1134 1160
refl 1127
law 1162
subst 1130 1126 1120 1161 1163
spec 1048 192 1049
subst 1119 1127 1121 1164 1165
subst 1119 1121 765 1125 1166
+ 1 167
= 338 1168
= 337 1
* 762 377
* 770 453
= 1172 1
+ 343 17
+ 1174 1174
+ 365 101
+ 1176 1176
= 1177 1
+ 17 1174
+ 343 1179
+ 101 1176
+ 365 1181
= 1182 402
spec 406 17 413
refl 1180
law 1185
subst 1183 1179 763 1184 1186
+ 1176 1
= 1188 405
spec 1037 17 1038
spec 1189 1174 1190
subst 1178 1180 764 1187 1191
* 17 377
+ 1193 1193
* 101 453
+ 1195 1195
= 1196 1
+ 1174 1193
+ 1176 1195
= 1199 1188
= 1195 1
+ 17 343
spec 712 343 713
+ 519 70
+ 522 531
= 1205 1
+ 17 70
+ 101 531
= 1208 102
refl 1207
law 1210
subst 1209 70 343 539 1211
+ 1 531
= 1205 1213
refl 1204
law 1215
subst 1214 519 17 561 1216
subst 1206 1207 1202 1212 1217
spec 568 1 569
subst 1201 1204 1202 1218 1219
subst 1201 1202 1174 1203 1220
refl 1198
law 1222
subst 1200 1193 1174 1221 1223
+ 1 1195
= 1196 1225
refl 1194
law 1227
subst 1226 1193 1174 1221 1228
subst 1197 1198 1175 1224 1229
* 770 1
+ 535 535
= 1231 1232
* 1019 1
+ 548 59
= 1234 1235
all 1236
spec 80 17 201
spec 1237 17 1238
spec 1233 377 1239
subst 1173 1194 1175 1230 1240
subst 1173 1175 764 1192 1241
* 762 141
* 770 6
= 1244 1231
= 6 1
+ 1 51
spec 15 1 201
spec 14 51 1248
+ 5 51
= 1 1250
= 1250 1
+ 1 0
s 1253
+ 5 0
s 1255
= 1256 141
add0 1
law 1258
refl 1254
law 1260
subst 1257 1253 1 1259 1261
addS 1 0
law 1263
subst 1252 1254 141 1262 1264
refl 1247
law 1266
subst 1251 1247 141 1265 1267
subst 1246 1247 377 1249 1268
refl 1243
law 1270
subst 1245 141 377 1269 1271
* 1 6
= 337 1273
= 336 1
* 1067 17
* 1067 101
= 1277 1
+ 638 638
+ 641 641
= 1280 1
+ 17 638
+ 101 641
= 1283 102
refl 1282
law 1285
subst 1284 638 17 647 1286
= 1280 651
refl 1279
law 1289
subst 1288 638 17 647 1290
subst 1281 1282 762 1287 1291
spec 1086 17 1087
subst 1278 1279 762 1292 1293
= 336 536
refl 324
law 1296
subst 1295 323 1067 1106 1297
subst 1275 1276 762 1294 1298
refl 325
law 1300
subst 1274 324 762 1299 1301
subst 1170 1243 1171 1272 1302
subst 1170 1171 764 1242 1303
refl 326
law 1305
subst 1169 325 764 1304 1306
subst 1116 1117 765 1167 1307
refl 328
law 1309
subst 1115 326 765 1308 1310
subst 886 1063 888 1113 1311
subst 886 888 767 1062 1312
refl 883
law 1314
subst 885 328 767 1313 1315
+ 1 340
= 341 1317
= 299 1
+ 164 51
spec 819 51 820
+ 238 51
= 1 1322
= 1322 1
+ 164 0
s 1325
+ 238 0
s 1327
= 1328 141
add0 164
law 1330
refl 1326
law 1332
subst 1329 1325 164 1331 1333
addS 164 0
law 1335
subst 1324 1326 165 1334 1336
refl 1320
law 1338
subst 1323 1320 165 1337 1339
subst 1319 1320 761 1321 1340
refl 329
law 1342
subst 1318 165 761 1341 1343
subst 342 883 768 1316 1344
subst 342 768 351 882 1345
subst 342 351 330 760 1346
mp 331 335 1347
intro 1348
subst 312 117 5 322 1349
mp 304 201 1350
intro 1351
gen 1352
mp 133 201 1353
intro 1354
dne 1355
intro 1356
gen 1357
gen 1358
mp 174 298 1359
intro 1360
= 117 17
imp 1362 83
all 1363
imp 1364 83
spec 129 5 201
+ 314 1
= 1367 17
imp 1368 83
all 1369
imp 1370 83
= 1367 5
imp 1372 83
all 1373
imp 1374 83
imp 97 1375
imp 1371 1376
s 305
+ 1378 1
= 1379 17
imp 1380 83
all 1381
imp 1382 83
= 1379 5
imp 1384 83
all 1385
imp 1386 83
imp 97 1387
imp 1383 1388
all 1389
spec 114 6 201
spec 1390 1 1391
spec 1377 5 1392
imp 271 83
imp 1394 1375
imp 110 1395
spec 158 5 201
spec 1396 1 1397
mp 97 1398 201
mp 135 1399 201
mp 134 1393 1400
mp 152 1401 201
mp 1365 1366 1402
intro 1403
dne 1404
intro 1405
intro 1406
gen 1407
gen 1408
mp 163 1361 1409
intro 1410
spec 146 1 201
mp 140 1412 201
= 1379 101
imp 1414 83
all 1415
imp 1416 83
spec 1415 1 201
+ 1378 5
= 1419 1
= 1 101
+ 305 17
= 1 1422
refl 708
law 1424
subst 1423 708 17 201 1425
refl 17
law 1427
subst 1421 17 708 1426 1428
= 1419 408
subst 313 5 141 201 321
+ 51 711
+ 101 141
+ 305 6
= 1 1434
= 1434 1
+ 101 377
+ 305 453
= 1438 1
+ 51 1019
= 1440 377
+ 1 305
= 408 1442
spec 15 101 201
spec 1443 1 1444
refl 719
law 1446
subst 1441 102 711 1445 1447
+ 305 377
+ 51 408
= 1449 1450
v n5
+ 1452 8
+ 1452 1
+ 5 1454
= 1453 1455
all 1456
spec 34 101 201
spec 1457 51 1458
spec 1451 1 1459
subst 1439 719 1432 1448 1460
= 1434 408
refl 1433
law 1463
subst 1462 141 377 1269 1464
subst 1436 1437 1432 1461 1465
subst 1435 1433 1432 1466 1464
+ 51 305
+ 1468 5
= 1469 1
+ 1468 1
= 1471 1450
spec 457 101 458
spec 1472 1 1473
subst 1470 719 1432 1448 1474
= 1419 13
= 1378 1
spec 1443 51 1444
+ 305 51
= 1 1479
= 1479 1
+ 305 0
s 1482
= 1483 141
add0 101
law 1485
refl 734
law 1487
subst 1484 733 101 1486 1488
addS 101 0
law 1490
subst 1481 734 314 1489 1491
refl 728
law 1493
subst 1480 728 314 1492 1494
subst 1477 728 704 1478 1495
refl 1367
law 1497
subst 1476 314 704 1496 1498
subst 1420 718 1432 1475 1499
subst 1420 1432 1433 1467 1500
subst 1430 141 5 1431 1501
subst 1420 708 17 1429 1502
mp 1368 1418 1503
intro 1504
mp 1417 201 1505
intro 1506
gen 1507
mp 144 1413 1508
intro 1509
dne 1510
mp 1371 201 1511
intro 1512
= 101 1
= 101 102
subst 175 1 0 201 276
= 1 733
refl 731
law 1518
subst 1517 731 17 737 1519
subst 1515 0 1 1516 1520
subst 1514 25 5 201 1521
mp 37 201 1522
intro 1523
dne 1524
mp 1371 201 1525
intro 1526
mp 140 1513 1527
intro 1528
dne 1529
mp 1371 201 1530
intro 1531
gen 1532
mp 96 201 1533
intro 1534
dne 1535
intro 1536
intro 1537
gen 1538
gen 1539
mp 159 1411 1540
intro 1541
imp 134 83
= 8 116
imp 1544 83
all 1545
imp 1546 83
imp 1543 1547
all 1548
imp 154 1549
all 1550
imp 86 83
= 8 0
imp 1553 83
all 1554
imp 1555 83
imp 1552 1556
all 1557
ind 154
spec 86 1 201
mp 86 201 1560
intro 1561
dne 1562
intro 1563
gen 1564
mp 1558 1559 1565
= 25 314
imp 1567 83
all 1568
imp 1569 83
= 8 1378
imp 1571 83
all 1572
imp 1573 83
spec 123 1 201
spec 122 17 1575
= 408 5
imp 1577 83
all 1578
imp 1579 83
imp 1580 83
= 8 305
imp 1582 83
all 1583
imp 1584 83
imp 1581 1585
spec 1586 1 201
= 1379 6
imp 1588 83
all 1589
imp 1590 83
imp 1580 1591
spec 123 17 201
spec 1592 1 1593
mp 110 1594 201
subst 1387 141 5 1431 1595
mp 1371 201 1596
intro 1597
mp 283 1587 1598
mp 287 1576 1599
subst 1574 141 5 1431 1600
mp 1570 201 1601
intro 1602
gen 1603
mp 144 1413 1604
intro 1605
dne 1606
mp 1547 201 1607
intro 1608
= 8 314
imp 1610 83
all 1611
imp 1612 83
spec 86 6 201
subst 1613 0 1 1516 1614
mp 1547 201 1615
intro 1616
mp 140 1609 1617
intro 1618
dne 1619
intro 1620
gen 1621
intro 1622
gen 1623
mp 1551 1566 1624
mp 155 1542 1625
intro 1626
= 141 0
imp 1628 83
= 6 141
imp 1630 83
all 1631
imp 1632 83
imp 1629 1633
imp 146 1634
all 1635
= 0 0
imp 1637 83
= 0 141
imp 1639 83
all 1640
imp 1641 83
imp 1638 1642
ind 146
refl 0
law 1645
mp 1637 201 1646
intro 1647
dne 1648
intro 1649
mp 1643 1644 1650
= 141 141
spec 1631 1 201
refl 141
law 1654
mp 1652 1653 1655
intro 1656
intro 1657
intro 1658
gen 1659
mp 1636 1651 1660
mp 147 1627 1661
intro 1662
mp 134 1393 201
spec 99 1 201
spec 98 5 1665
subst 313 5 1 201 321
mp 175 1666 1667
mp 152 1664 1668
mp 1365 1366 1669
intro 1670
intro 1671
gen 1672
gen 1673
mp 138 1663 1674
intro 1675
nz 1
law 1677
+ 5 141
= 1679 1255
+ 1 6
= 1681 1253
= 6 0
imp 1682 1683
+ 1 116
= 1685 13
= 116 5
imp 1686 1687
all 1688
spec 46 141 201
spec 1689 0 1690
spec 1684 5 1691
+ 17 6
= 1693 1
+ 116 5
= 1695 1
= 1 731
add0 5
law 1698
refl 1255
law 1700
subst 1697 1255 5 1699 1701
subst 1696 5 1255 1702 201
+ 51 13
= 1 1695
+ 702 5
= 1706 1
+ 51 18
= 1708 377
= 25 42
spec 15 5 201
spec 1710 1 1711
refl 455
law 1713
subst 1709 8 13 1712 1714
= 703 707
spec 457 5 458
spec 1716 1 1717
subst 1707 455 1704 1715 1718
= 1695 13
= 116 1
spec 1710 51 1711
= 1 726
= 726 1
= 732 141
refl 1256
law 1726
subst 1725 1255 5 1699 1727
addS 5 0
law 1729
subst 1724 1256 6 1728 1730
refl 1250
law 1732
subst 1723 1250 6 1731 1733
subst 1721 1250 453 1722 1734
refl 7
law 1736
subst 1720 6 453 1735 1737
subst 1696 454 1704 1719 1738
subst 1705 7 1704 1739 1737
+ 5 377
+ 17 453
= 1742 1
+ 17 377
= 1744 707
all 434
spec 34 5 201
spec 1746 51 1747
spec 1745 1 1748
subst 1743 455 1704 1715 1749
= 1693 25
refl 1679
law 1752
subst 1751 141 377 1269 1753
subst 1694 1741 1704 1750 1754
subst 1694 1704 7 1740 1755
subst 1694 7 1255 1703 1756
mp 1680 1692 1757
mp 1628 1678 1758
mp 83 201 1759
intro 1760
gen 1761
mp 127 201 1762
intro 1763
dne 1764
intro 1765
gen 1766
mp 130 1676 1767
intro 1768
= 1367 116
imp 1770 83
all 1771
imp 1772 83
spec 1771 1 201
= 315 141
= 1 708
refl 25
law 1777
subst 1776 25 5 201 1778
subst 313 5 25 1779 321
s 25
s 708
= 1 1782
= 1782 1
+ 42 51
+ 356 51
= 1786 1
+ 1 702
= 1741 455
spec 34 1 201
spec 33 51 1790
spec 1789 17 1791
+ 1 726
+ 5 728
= 1794 8
refl 1793
law 1796
subst 1795 726 702 727 1797
spec 442 51 444
subst 1787 1793 1788 1798 1799
subst 1787 1788 354 1792 1800
s 42
= 1 1786
+ 42 0
s 1804
+ 356 0
s 1806
= 1807 141
add0 42
law 1809
refl 1805
law 1811
subst 1808 1804 42 1810 1812
addS 42 0
law 1814
subst 1787 1805 1802 1813 1815
refl 1785
law 1817
subst 1803 1785 1802 1816 1818
= 1782 141
refl 1781
law 1821
subst 1820 25 42 714 1822
subst 1784 1802 1785 1819 1823
subst 1784 1785 354 1801 1824
subst 1783 1781 354 1825 1822
subst 701 354 1781 1826 749
subst 1775 25 5 1780 1827
mp 118 1774 1828
intro 1829
mp 1773 201 1830
intro 1831
gen 1832
mp 96 201 1833
intro 1834
dne 1835
intro 1836
gen 1837
gen 1838
mp 124 1769 1839
intro 1840
= 408 17
imp 1842 83
all 1843
imp 1844 83
= 1454 101
imp 1846 83
all 1847
imp 1848 83
= 407 17
spec 1847 8 201
+ 1452 18
= 1852 1
= 1 1019
refl 102
law 1855
subst 1854 102 17 201 1856
subst 1421 17 102 1857 1428
= 1852 13
= 1 305
+ 1452 17
= 1 1861
refl 1019
law 1863
subst 1862 1019 101 201 1864
refl 101
law 1866
subst 1860 101 1019 1865 1867
+ 5 305
+ 1 1869
+ 1861 5
= 1 1871
= 1871 1
+ 1869 1
+ 17 1452
+ 1875 5
= 1876 1
+ 5 1442
spec 1746 1 1747
spec 32 305 1879
+ 1452 5
+ 17 1881
= 1882 25
+ 1 1452
= 1454 1884
spec 15 305 201
spec 1885 1 1886
refl 409
law 1888
subst 1883 408 1442 1887 1889
+ 1875 1
+ 17 1454
= 1891 1892
+ 708 1
= 1894 432
all 1895
spec 23 5 201
spec 1896 305 1897
spec 1893 1 1898
subst 1877 409 1878 1890 1899
subst 1877 1878 1870 1880 1900
= 1871 13
spec 1885 5 1886
refl 1020
law 1904
subst 1902 1019 1869 1903 1905
subst 1873 1874 1870 1901 1906
subst 1872 1020 1870 1907 1905
+ 305 13
+ 5 17
+ 1452 1910
= 1911 1
+ 1 1019
+ 5 1861
= 1914 8
refl 1913
law 1916
subst 1915 1019 1869 1903 1917
v n6
+ 1919 8
+ 1919 1
+ 5 1921
= 1920 1922
all 1923
spec 34 305 201
spec 1924 1 1925
spec 1456 5 1926
subst 1912 1913 1870 1918 1927
= 1852 1454
refl 407
law 1930
subst 1929 8 13 1712 1931
subst 1853 1909 1870 1928 1932
subst 1853 1870 1020 1908 1933
subst 1859 1019 101 1868 1934
subst 1853 102 17 1858 1935
mp 1850 1851 1936
intro 1937
mp 1849 201 1938
intro 1939
gen 1940
mp 105 201 1941
intro 1942
dne 1943
mp 1845 201 1944
intro 1945
gen 1946
mp 105 201 1947
intro 1948
dne 1949
intro 1950
intro 1951
gen 1952
gen 1953
gen 1954
mp 115 1841 1955
intro 1956
= 1255 1
spec 95 0 201
= 731 1
subst 1960 5 1 201 1699
mp 1958 1959 1961
intro 1962
intro 1963
gen 1964
gen 1965
mp 100 1957 1966
intro 1967
= 1247 141
spec 89 51 201
= 1 6
subst 1971 141 377 1269 1655
subst 1252 377 141 1972 1249
mp 1969 1970 1973
intro 1974
gen 1975
mp 92 1968 1976
intro 1977
spec 84 1 201
spec 3 1 201
mp 3 1979 1980
intro 1981
gen 1982
mp 87 1978 1983
intro 1984
+ 101 17
* 1986 5
= 1987 1
* 1 18
* 5 1986
= 1990 1
+ 343 64
* 5 17
+ 365 1993
= 1994 1
+ 70 64
+ 531 1993
+ 531 1
= 1997 1998
spec 66 1 201
spec 65 5 2000
refl 1996
law 2002
subst 1999 64 59 2001 2003
+ 1 1993
= 1994 2005
spec 65 17 2000
refl 1992
law 2008
subst 2006 343 70 2007 2009
subst 1995 1996 77 2004 2010
* 5 102
+ 365 59
= 2012 2013
spec 73 17 591
spec 2014 5 2015
subst 1991 1992 77 2011 2016
* 1986 1
* 1 1986
= 2018 2019
spec 66 18 201
spec 2020 1 2021
subst 1988 1989 77 2017 2022
gen 2023
gen 2024
gen 2025
mp 81 1985 2026
intro 2027
* 17 1679
* 17 141
+ 69 2030
= 2029 2031
imp 72 2032
all 2033
* 5 1253
* 5 0
+ 59 2036
= 2035 2037
ind 72
* 17 1255
= 2040 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2044 2045
* 17 0
= 1 2047
mul0 5
law 2049
refl 2036
law 2051
subst 2048 2036 0 2050 2052
refl 2043
law 2054
subst 2046 0 2036 2053 2055
= 1 2044
add0 59
law 2058
subst 2057 2043 59 2059 2055
subst 2042 2043 2037 2056 2060
= 2040 70
refl 2035
law 2063
subst 2062 1253 1 1259 2064
subst 2041 59 2037 2061 2065
mp 2038 2039 2066
* 101 1693
= 2068 1
* 17 9
s 18
* 101 2071
= 2072 1
+ 68 17
* 101 18
+ 2075 101
= 2076 1
+ 71 17
* 101 17
+ 2079 531
+ 2080 101
= 2081 1
+ 70 17
+ 69 2083
+ 531 101
+ 2079 2085
+ 2079 1
= 2086 2087
* 101 6
= 1 2089
mulS 17 1
law 2091
refl 2030
law 2093
subst 2090 2030 2083 2092 2094
refl 2084
law 2096
subst 2088 2083 2030 2095 2097
+ 2080 1
+ 2079 1998
= 2099 2100
* 305 101
+ 2102 5
+ 2103 1
+ 2102 8
= 2104 2105
all 2106
spec 23 69 201
spec 2107 70 2108
spec 2101 17 2109
subst 2082 2084 2031 2098 2110
= 2076 711
refl 2074
law 2113
subst 2112 68 71 201 2114
subst 2077 2078 2031 2111 2115
mulS 17 8
law 2117
subst 2073 2074 2031 2116 2118
= 2068 535
addS 5 1
law 2121
refl 2029
law 2123
subst 2120 1679 9 2122 2124
subst 2069 2070 2031 2119 2125
intro 2126
gen 2127
mp 2034 2067 2128
gen 2129
gen 2130
mp 75 2028 2131
intro 2132
* 5 141
* 141 5
= 2134 2135
imp 65 2136
all 2137
* 1 0
= 2139 48
ind 65
= 2036 1
* 0 5
= 1 2143
spec 49 1 201
refl 48
law 2146
subst 2144 48 0 2145 2147
mul0 1
law 2149
subst 2142 0 48 2148 2150
mp 2140 2141 2151
* 17 6
= 2153 1
+ 59 5
+ 69 17
= 2156 1
+ 64 5
* 6 17
= 1 2159
spec 62 1 201
spec 61 5 2161
refl 2135
law 2163
subst 2160 2135 2158 2162 2164
= 2156 42
refl 2155
law 2167
subst 2166 59 64 201 2168
subst 2157 2158 2135 2165 2169
mulS 5 1
law 2171
subst 2154 2155 2135 2170 2172
intro 2173
gen 2174
mp 2138 2152 2175
gen 2176
mp 67 2133 2177
intro 2178
* 6 141
+ 2134 141
= 2180 2181
imp 61 2182
all 2183
* 141 0
+ 2139 0
= 2185 2186
ind 61
* 6 0
= 2189 1
= 0 1
+ 2036 0
= 1 2192
add0 2139
law 2194
refl 2186
law 2196
subst 2193 2186 2139 2195 2197
= 1 2036
refl 2139
law 2200
subst 2199 2139 0 2150 2201
subst 2191 2139 2186 2198 2202
mul0 141
law 2204
subst 2190 0 2186 2203 2205
mp 2187 2188 2206
* 116 6
= 2208 1
+ 58 6
* 116 5
+ 2211 116
= 2212 1
+ 60 6
+ 69 5
+ 2215 116
= 2216 1
+ 60 5
s 2218
+ 2215 17
s 2220
= 2221 1
+ 2155 1
s 2223
+ 2156 5
s 2225
= 2226 1
+ 2155 141
+ 2156 6
= 2229 1681
= 1 2153
refl 2134
law 2232
subst 2231 2134 2155 2172 2233
refl 2228
law 2235
subst 2230 2155 2134 2234 2236
= 1 2229
addS 2155 1
law 2239
subst 2238 2228 2224 2240 2236
subst 2227 2228 2181 2237 2241
= 2221 141
+ 2215 1
+ 2045 5
= 2244 2245
+ 2079 5
+ 2247 1
+ 2087 5
= 2248 2249
all 2250
spec 29 59 201
spec 2251 1 2252
spec 2246 5 2253
refl 2219
law 2255
subst 2243 2218 2223 2254 2256
subst 2222 2224 2181 2242 2257
addS 60 5
law 2259
subst 2217 2219 2181 2258 2260
= 2212 1685
refl 2210
law 2263
subst 2262 58 60 201 2264
subst 2213 2214 2181 2261 2265
mulS 6 1
law 2267
subst 2209 2210 2181 2266 2268
intro 2269
gen 2270
mp 2184 2207 2271
gen 2272
mp 63 2179 2273
intro 2274
* 51 141
= 2276 141
imp 56 2277
all 2278
* 51 0
= 2280 0
ind 56
mul0 51
law 2283
mp 2281 2282 2284
* 51 6
= 2286 1
+ 55 51
+ 640 51
= 2289 1
+ 55 0
s 2291
+ 640 0
s 2293
= 2294 1
s 55
s 640
= 2297 141
refl 2296
law 2299
subst 2298 55 1 201 2300
= 2294 141
add0 55
law 2303
refl 2292
law 2305
subst 2302 2291 55 2304 2306
subst 2295 2296 141 2301 2307
addS 55 0
law 2309
subst 2290 2292 141 2308 2310
mulS 51 1
law 2312
subst 2287 2288 141 2311 2313
intro 2314
gen 2315
mp 2279 2285 2316
mp 57 2275 2317
intro 2318
= 581 1
+ 2139 1
+ 2036 5
= 2322 1
= 2322 13
refl 2321
law 2325
subst 2324 2139 0 2150 2326
subst 2323 2 1 1980 2327
mulS 1 0
law 2329
subst 2320 2321 1 2328 2330
gen 2331
mp 54 2319 2332
intro 2333
* 0 141
= 2335 0
imp 49 2336
all 2337
* 0 0
= 2339 0
ind 49
mul0 0
law 2342
mp 2340 2341 2343
* 0 6
= 2345 1
+ 48 0
+ 2143 0
= 2348 1
add0 48
law 2350
subst 2349 48 0 201 2351
mulS 0 1
law 2353
subst 2346 2347 0 2352 2354
intro 2355
gen 2356
mp 2338 2344 2357
mp 50 2334 2358
intro 2359
= 102 25
= 101 17
imp 2361 2362
= 408 8
= 305 5
imp 2364 2365
all 2366
spec 40 17 201
spec 2367 5 2368
spec 2363 1 2369
= 708 1
= 356 1
spec 14 5 1248
subst 2372 13 8 2373 201
subst 2371 42 8 2374 714
mp 36 2370 2375
intro 2376
gen 2377
gen 2378
gen 2379
mp 47 2360 2380
intro 2381
+ 17 141
= 2383 1679
imp 2384 37
imp 38 2385
all 2386
= 1255 1253
imp 2388 93
ind 38
subst 1960 1253 1 1259 201
subst 271 1255 1 2391 1702
intro 2392
mp 2389 2390 2393
= 1781 9
inj 25 8
law 2396
+ 101 6
= 2398 1
subst 2399 1679 9 2122 201
= 1 2398
addS 17 1
law 2402
refl 2383
law 2404
subst 2401 2383 1781 2403 2405
subst 1784 2383 9 2400 2406
mp 2395 2397 2407
mp 36 201 2408
intro 2409
intro 2410
gen 2411
mp 2387 2394 2412
gen 2413
gen 2414
mp 41 2382 2415
intro 2416
+ 101 18
= 2418 1
+ 1986 5
= 2420 1
+ 1910 1
+ 17 101
+ 2423 1
+ 17 102
= 2424 2425
spec 1896 17 1897
spec 2426 1 2427
= 2420 13
spec 712 5 713
refl 19
law 2431
subst 2429 18 1910 2430 2432
subst 2421 2422 31 2428 2433
= 1 2420
+ 1986 1
+ 101 25
= 2436 2437
spec 1022 5 1023
spec 2438 1 2439
subst 2435 19 20 2440 2432
subst 2419 19 31 2434 2441
gen 2442
gen 2443
gen 2444
mp 35 2417 2445
intro 2446
+ 17 13
+ 708 17
= 1 2449
spec 1022 1 1023
spec 1895 5 2451
refl 26
law 2453
subst 2450 26 2448 2452 2454
= 2418 102
refl 20
law 2457
subst 2456 8 13 1712 2458
subst 2419 2448 26 2455 2459
subst 2421 20 26 2460 2440
gen 2461
gen 2462
gen 2463
mp 30 2447 2464
intro 2465
+ 18 141
+ 17 1679
= 2467 2468
imp 21 2469
all 2470
+ 8 0
+ 5 1253
= 2472 2473
ind 21
+ 18 0
= 2476 1
= 18 25
= 1 1255
refl 1253
law 2480
subst 2479 1253 1 1259 2481
refl 8
law 2483
subst 2478 1 1253 2482 2484
add0 8
law 2486
subst 2477 8 2473 2485 2487
mp 2474 2475 2488
+ 1986 6
= 2490 1
s 19
s 2420
= 2493 1
s 20
s 2418
= 2496 1
+ 17 9
+ 101 2071
= 2499 102
= 1 1693
subst 2501 1679 9 2122 1753
refl 2498
law 2503
subst 2500 9 1679 2502 2504
= 1 2499
addS 17 8
law 2507
subst 2506 2498 2495 2508 2504
subst 2497 2498 2468 2505 2509
= 2493 141
refl 2492
law 2512
subst 2511 19 20 201 2513
subst 2494 2495 2468 2510 2514
addS 18 1
law 2516
subst 2491 2492 2468 2515 2517
intro 2518
gen 2519
mp 2471 2489 2520
gen 2521
gen 2522
mp 24 2466 2523
intro 2524
+ 141 5
= 1679 2526
imp 14 2527
all 2528
= 1253 2
ind 14
+ 0 5
= 1 2532
refl 2
law 2534
subst 2533 2 1 1980 2535
subst 1958 1 2 2536 1259
mp 2530 2531 2537
= 2071 1
s 13
+ 6 17
= 1 2541
spec 11 1 201
spec 10 5 2543
refl 2526
law 2545
subst 2542 2526 2540 2544 2546
= 2071 141
refl 9
law 2549
subst 2548 8 13 201 2550
subst 2539 2540 2526 2547 2551
subst 1694 9 2526 2552 2122
intro 2553
gen 2554
mp 2529 2538 2555
gen 2556
mp 16 2525 2557
intro 2558
+ 6 141
s 1679
= 2560 2561
imp 10 2562
all 2563
+ 141 0
= 2565 1254
ind 10
+ 6 0
= 2568 1
subst 1630 1 1253 2482 1655
add0 141
law 2571
subst 2569 141 1254 2570 2572
mp 2566 2567 2573
+ 116 6
= 2575 1
s 7
s 1695
= 2578 1
s 9
s 2071
= 2581 141
refl 2580
law 2583
subst 2582 9 1679 2502 2584
= 2578 141
refl 2577
law 2587
subst 2586 7 9 201 2588
subst 2579 2580 2561 2585 2589
addS 6 1
law 2591
subst 2576 2577 2561 2590 2592
intro 2593
gen 2594
mp 2564 2574 2595
gen 2596
mp 12 2559 2597
intro 2598
+ 0 141
= 2600 141
imp 3 2601
all 2602
+ 0 0
= 2604 0
ind 3
add0 0
law 2607
mp 2605 2606 2608
+ 0 6
= 2610 1
s 2
s 2532
= 2613 141
refl 2612
law 2615
subst 2614 2 1 201 2616
addS 0 1
law 2618
subst 2611 2612 141 2617 2619
intro 2620
gen 2621
mp 2603 2609 2622
mp 4 2599 2623"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((n0 * n0) + n2) = (n1 * n1))) → (∃ n2 : Nat, ((n0 + n2) = n1))))) :=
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
