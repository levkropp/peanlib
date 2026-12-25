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
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
* 0 0
s 10
+ 11 2
* 4 4
= 12 13
imp 14 6
all 15
imp 16 6
imp 9 17
imp 17 9
imp 19 6
imp 18 20
imp 21 6
all 22
all 23"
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
+ 164 1
= 175 167
imp 176 83
all 177
imp 178 83
imp 179 97
all 180
all 181
imp 171 134
hyp
s 101
+ 185 1
= 186 5
imp 187 83
all 188
imp 189 83
* 101 101
s 191
+ 192 1
= 193 167
imp 194 83
all 195
imp 196 83
imp 190 197
spec 173 5 184
spec 198 1 199
mp 134 200 184
intro 201
mp 172 184 202
= 17 1
imp 204 83
imp 205 190
imp 110 206
spec 158 5 184
spec 207 1 208
mp 97 209 184
mp 135 210 184
intro 211
* 1 1
= 167 213
= 193 5
imp 215 83
all 216
imp 217 83
= 164 1
imp 219 83
imp 218 220
spec 137 167 184
spec 221 213 222
mp 171 223 184
= 213 167
= 1 17
refl 5
law 227
subst 226 5 1 184 228
refl 213
law 230
subst 225 1 5 229 231
mp 214 224 232
intro 233
mp 135 212 234
intro 235
+ 191 1
= 237 167
imp 238 83
all 239
imp 240 83
imp 241 110
spec 181 5 184
spec 242 1 243
mp 179 244 184
mp 97 236 245
intro 246
= 175 165
imp 248 83
all 249
imp 250 83
= 237 192
imp 252 83
all 253
imp 254 83
= 237 5
imp 256 83
all 257
imp 258 83
imp 218 259
imp 255 260
v n4
* 262 262
+ 263 1
= 264 17
imp 265 83
all 266
imp 267 83
= 264 5
imp 269 83
all 270
imp 271 83
imp 97 272
imp 268 273
all 274
s 167
spec 114 167 184
spec 275 276 277
spec 261 213 278
spec 91 167 184
mp 251 279 280
mp 171 281 184
mp 179 247 282
intro 283
mp 183 203 284
intro 285
gen 286
gen 287
intro 288
= 1 5
imp 290 83
= 7 17
imp 292 83
all 293
imp 294 83
+ 276 1
= 296 164
imp 297 83
all 298
imp 299 83
+ 167 1
= 301 164
imp 302 83
all 303
imp 304 83
= 166 5
imp 306 83
all 307
imp 308 83
= 167 1
imp 310 83
imp 309 311
spec 137 213 184
spec 312 167 313
mp 300 314 184
mp 225 315 184
intro 316
= 175 5
imp 318 83
all 319
imp 320 83
= 8 164
imp 322 83
all 323
imp 324 83
imp 325 310
imp 321 326
spec 162 213 184
spec 327 167 328
mp 305 329 184
mp 179 330 184
mp 225 317 331
intro 332
= 301 276
imp 334 83
all 335
imp 336 83
imp 309 321
imp 251 338
= 237 17
imp 340 83
all 341
imp 342 83
imp 97 259
imp 343 344
all 345
s 213
spec 114 213 184
spec 346 347 348
spec 339 167 349
spec 91 213 184
mp 337 350 351
mp 300 352 184
mp 305 333 353
intro 354
spec 173 1 184
spec 172 5 356
mp 295 357 184
mp 300 355 358
intro 359
spec 158 1 184
spec 157 5 361
mp 152 362 184
mp 291 363 184
mp 295 360 364
intro 365
imp 204 110
spec 99 5 184
spec 367 1 368
refl 1
law 370
subst 290 1 5 184 371
mp 93 369 372
mp 97 184 373
intro 374
mp 291 366 375
intro 376
imp 110 83
= 8 101
imp 379 83
all 380
imp 381 83
imp 378 382
spec 154 5 184
spec 383 1 384
mp 148 385 184
mp 152 377 386
intro 387
dne 388
intro 389
gen 390
gen 391
mp 182 289 392
intro 393
= 193 164
imp 395 83
all 396
imp 397 83
s 263
+ 399 1
= 400 167
imp 401 83
all 402
imp 403 83
+ 185 5
= 1 405
refl 117
law 407
subst 406 117 5 184 408
subst 226 5 117 409 228
s 51
* 411 17
* 412 141
+ 413 213
* 411 1
+ 414 415
+ 165 416
* 117 117
= 417 418
* 405 405
= 193 420
imp 421 83
spec 422 416 184
* 411 101
* 424 6
+ 425 167
* 411 5
+ 426 427
+ 192 428
= 429 1
* 1 17
+ 17 164
+ 17 432
+ 431 433
+ 431 434
+ 213 435
+ 1 436
+ 1 437
+ 51 438
= 1 420
= 420 1
+ 51 42
* 442 442
+ 5 101
+ 51 444
* 445 445
= 446 1
+ 431 432
+ 431 448
+ 213 449
+ 1 450
+ 442 451
* 5 101
+ 101 191
+ 453 454
+ 453 455
+ 167 456
+ 5 457
+ 445 458
= 459 1
+ 42 451
+ 51 461
+ 444 458
+ 51 463
+ 51 1
= 464 465
= 463 1
+ 17 451
+ 1 468
+ 101 458
+ 5 470
= 471 8
= 470 1
+ 17 450
+ 1 474
+ 101 457
+ 5 476
= 477 8
= 476 1
+ 17 449
+ 213 480
+ 101 456
+ 167 482
= 483 301
= 482 1
+ 17 448
+ 431 486
+ 101 455
+ 453 488
+ 453 1
= 489 490
+ 101 490
+ 453 102
= 492 493
+ 262 8
+ 262 1
+ 5 496
= 495 497
all 498
spec 34 17 184
spec 499 431 500
spec 494 432 501
refl 487
law 503
subst 491 486 434 502 504
spec 494 448 501
subst 485 487 435 505 506
refl 481
law 508
subst 484 480 435 507 509
+ 101 301
+ 167 102
= 511 512
spec 499 213 500
spec 513 449 514
subst 479 481 436 510 515
refl 475
law 517
subst 478 474 436 516 518
+ 101 8
+ 5 102
= 520 521
spec 499 1 500
spec 522 450 523
subst 473 475 437 519 524
refl 469
law 526
subst 472 468 437 525 527
+ 444 1
= 529 521
spec 23 1 184
spec 22 17 531
spec 530 451 532
subst 467 469 438 528 533
refl 462
law 535
subst 466 461 438 534 536
+ 445 1
+ 51 529
= 538 539
+ 51 5
+ 541 1
+ 51 8
= 542 543
all 544
spec 23 51 184
spec 545 42 546
spec 540 451 547
subst 460 462 439 537 548
* 51 442
* 42 442
+ 550 551
* 51 445
* 444 445
+ 553 554
= 555 1
+ 442 551
+ 445 554
= 558 538
= 554 1
+ 213 431
+ 1 561
+ 562 448
+ 167 453
+ 5 564
+ 565 455
= 566 1
+ 561 448
+ 1 568
+ 564 455
+ 5 570
= 571 8
+ 564 1
+ 167 490
= 573 574
+ 164 5
+ 576 1
+ 164 8
= 577 578
all 579
spec 23 213 184
spec 580 431 581
spec 575 448 582
refl 569
law 584
subst 572 568 450 583 585
+ 565 1
+ 5 573
= 587 588
spec 22 561 531
spec 589 448 590
subst 567 569 451 586 591
* 1 442
* 17 442
+ 593 594
* 5 445
* 101 445
+ 596 597
= 598 1
+ 562 594
+ 565 597
= 601 587
= 597 1
+ 431 164
+ 17 604
spec 494 164 501
* 17 51
* 17 42
+ 607 608
* 101 51
* 101 444
+ 610 611
= 612 1
+ 17 608
+ 101 611
= 615 102
= 611 1
+ 70 164
* 101 5
+ 619 191
+ 1 191
= 620 621
* 101 1
* 1 101
= 623 624
spec 66 17 184
spec 625 1 626
refl 618
law 628
subst 622 70 431 627 629
* 101 8
+ 619 623
= 631 632
* 262 8
* 262 5
* 262 1
+ 635 636
= 634 637
all 638
spec 74 17 184
spec 639 1 640
spec 633 17 641
subst 617 618 604 630 642
refl 614
law 644
subst 616 608 604 643 645
+ 1 611
= 612 647
spec 53 17 184
refl 609
law 650
subst 648 607 17 649 651
subst 613 614 605 646 652
* 101 465
+ 610 623
= 654 655
spec 639 51 640
spec 656 42 657
subst 603 609 605 653 658
subst 603 605 448 606 659
refl 600
law 661
subst 602 594 448 660 662
+ 1 597
= 598 664
= 596 1
* 1 42
+ 52 667
* 5 51
* 5 444
+ 669 670
= 671 1
+ 1 667
+ 5 670
= 674 8
* 5 8
+ 167 59
= 676 677
spec 74 1 184
spec 73 1 679
spec 678 17 680
refl 673
law 682
subst 675 667 561 681 683
+ 1 670
= 671 685
spec 53 1 184
refl 668
law 688
subst 686 52 1 687 689
subst 672 673 562 684 690
* 5 465
+ 669 59
= 692 693
spec 73 51 679
spec 694 42 695
subst 666 668 562 691 696
refl 595
law 698
subst 665 593 562 697 699
subst 599 600 563 663 700
* 444 1
+ 59 623
= 702 703
spec 80 1 184
spec 79 17 705
spec 704 442 706
subst 560 595 563 701 707
subst 560 563 451 592 708
refl 557
law 710
subst 559 551 451 709 711
+ 1 554
= 555 713
= 553 1
* 51 51
* 51 42
+ 716 717
* 51 444
+ 716 719
= 720 1
+ 51 717
+ 51 719
= 723 465
= 719 1
* 51 17
+ 55 726
* 51 5
* 51 101
+ 728 729
= 730 1
+ 1 726
+ 5 729
= 733 8
spec 56 17 184
refl 732
law 736
subst 734 726 17 735 737
+ 1 729
= 730 739
spec 56 1 184
refl 727
law 742
subst 740 55 1 741 743
subst 731 732 42 738 744
* 51 8
+ 728 55
= 746 747
all 748
spec 74 51 184
spec 749 1 750
spec 748 17 751
subst 725 727 42 745 752
refl 722
law 754
subst 724 717 42 753 755
+ 1 719
= 720 757
spec 56 51 184
refl 718
law 760
subst 758 716 51 759 761
subst 721 722 442 756 762
* 51 465
+ 716 55
= 764 765
spec 749 51 750
spec 766 42 767
subst 715 718 442 763 768
refl 552
law 770
subst 714 550 442 769 771
subst 556 557 452 712 772
* 445 1
+ 55 702
= 774 775
* 541 1
+ 55 59
= 777 778
all 779
spec 80 51 184
spec 780 42 781
spec 776 442 782
subst 447 552 452 773 783
subst 447 452 439 549 784
* 442 117
* 445 405
= 787 774
= 405 1
+ 51 17
+ 790 1
+ 51 101
+ 792 5
= 793 1
+ 51 25
+ 101 5
+ 51 796
= 797 465
+ 1 101
= 102 799
spec 15 17 184
spec 800 1 801
refl 795
law 803
subst 798 25 42 802 804
+ 792 1
+ 51 102
= 806 807
spec 545 17 546
spec 808 1 809
subst 794 795 442 805 810
= 405 13
= 185 1
+ 17 51
spec 800 51 801
+ 101 51
= 1 816
= 816 1
+ 17 0
s 819
+ 101 0
s 821
= 822 141
add0 17
law 824
refl 820
law 826
subst 823 819 17 825 827
addS 17 0
law 829
subst 818 820 116 828 830
refl 814
law 832
subst 817 814 116 831 833
subst 813 814 790 815 834
subst 812 116 790 835 408
subst 789 791 442 811 836
refl 786
law 838
subst 788 117 442 837 839
* 1 405
= 420 841
refl 418
law 843
subst 842 117 442 837 844
subst 441 786 443 840 845
subst 441 443 439 785 846
subst 440 418 439 847 844
+ 51 164
+ 17 17
+ 431 850
+ 431 851
+ 213 852
+ 1 853
+ 1 854
+ 849 855
+ 51 191
+ 101 101
+ 453 858
+ 453 859
+ 167 860
+ 5 861
+ 5 862
+ 857 863
= 864 1
+ 164 855
+ 51 866
+ 191 863
+ 51 868
= 869 465
= 868 1
+ 164 854
+ 1 872
+ 191 862
+ 5 874
= 875 8
= 874 1
+ 164 853
+ 1 878
+ 191 861
+ 5 880
= 881 8
= 880 1
+ 164 852
+ 213 884
+ 191 860
+ 167 886
= 887 301
= 886 1
+ 164 851
+ 431 890
+ 191 859
+ 453 892
= 893 490
= 892 1
+ 164 850
+ 431 896
+ 191 858
+ 453 898
= 899 490
= 898 1
+ 164 17
+ 17 902
+ 191 101
+ 101 904
= 905 102
= 237 621
spec 15 164 184
spec 907 17 908
refl 903
law 910
subst 906 902 432 909 911
+ 191 102
+ 101 237
= 913 914
+ 263 8
+ 5 264
= 916 917
all 918
spec 34 164 184
spec 919 17 920
spec 915 17 921
subst 901 903 433 912 922
refl 897
law 924
subst 900 896 433 923 925
+ 191 490
+ 453 237
= 927 928
spec 919 431 920
spec 929 850 930
subst 895 897 434 926 931
refl 891
law 933
subst 894 890 434 932 934
spec 929 851 930
subst 889 891 435 935 936
refl 885
law 938
subst 888 884 435 937 939
+ 191 301
+ 167 237
= 941 942
spec 919 213 920
spec 943 852 944
subst 883 885 436 940 945
refl 879
law 947
subst 882 878 436 946 948
+ 191 8
+ 5 237
= 950 951
spec 919 1 920
spec 952 853 953
subst 877 879 437 949 954
refl 873
law 956
subst 876 872 437 955 957
spec 952 854 953
subst 871 873 438 958 959
refl 867
law 961
subst 870 866 438 960 962
+ 857 1
+ 51 237
= 964 965
spec 545 164 546
spec 966 855 967
subst 865 867 439 963 968
+ 849 416
+ 857 428
= 971 964
= 428 1
+ 1 1
+ 853 974
+ 5 5
+ 861 976
= 977 1
+ 1 852
+ 1 979
+ 213 980
+ 5 860
+ 5 982
+ 167 983
= 984 1
+ 213 979
+ 1 986
+ 167 982
+ 5 988
= 989 8
+ 167 8
+ 5 301
= 991 992
+ 5 175
= 578 994
all 995
spec 34 213 184
spec 996 1 997
spec 993 852 998
refl 987
law 1000
subst 990 986 854 999 1001
spec 993 979 998
subst 985 987 855 1002 1003
+ 852 974
+ 213 1005
+ 860 976
+ 167 1007
= 1008 301
= 1007 1
+ 1 851
+ 1 1011
+ 431 1012
+ 5 859
+ 5 1014
+ 453 1015
= 1016 1
+ 431 1011
+ 1 1018
+ 453 1014
+ 5 1020
= 1021 8
+ 453 8
+ 5 490
= 1023 1024
* 17 262
+ 1026 8
+ 1026 1
+ 5 1028
= 1027 1029
all 1030
spec 34 431 184
spec 1031 1 1032
spec 1025 851 1033
refl 1019
law 1035
subst 1022 1018 979 1034 1036
spec 1025 1011 1033
subst 1017 1019 980 1037 1038
+ 851 974
+ 431 1040
+ 859 976
+ 453 1042
= 1043 490
= 1042 1
+ 1 850
+ 1 1046
+ 431 1047
+ 5 858
+ 5 1049
+ 453 1050
= 1051 1
+ 431 1046
+ 1 1053
+ 453 1049
+ 5 1055
= 1056 8
spec 1025 850 1033
refl 1054
law 1059
subst 1057 1053 1011 1058 1060
spec 1025 1046 1033
subst 1052 1054 1012 1061 1062
+ 850 974
+ 431 1064
+ 858 976
+ 453 1066
= 1067 490
= 1066 1
+ 1 42
+ 17 1070
+ 5 444
+ 101 1072
= 1073 1
+ 17 42
+ 1 1075
+ 101 444
+ 5 1077
= 1078 8
spec 522 17 523
refl 1076
law 1081
subst 1079 1075 1046 1080 1082
spec 522 42 523
subst 1074 1076 1047 1083 1084
+ 17 974
+ 17 1086
+ 101 976
+ 101 1088
= 1089 102
= 1088 1
+ 1 25
+ 5 796
= 1093 8
refl 1092
law 1095
subst 1094 25 42 802 1096
spec 522 1 523
subst 1091 1092 1070 1097 1098
refl 1087
law 1100
subst 1090 1086 1070 1099 1101
+ 858 1
+ 101 102
= 1103 1104
+ 262 5
+ 1106 1
= 1107 495
all 1108
spec 23 17 184
spec 1109 17 1110
spec 1105 974 1111
subst 1069 1087 1071 1102 1112
subst 1069 1071 1047 1085 1113
refl 1065
law 1115
subst 1068 1064 1047 1114 1116
+ 859 1
+ 453 1103
= 1118 1119
+ 1026 5
+ 1121 1
= 1122 1027
all 1123
spec 23 431 184
spec 1124 850 1125
spec 1120 974 1126
subst 1045 1065 1048 1117 1127
subst 1045 1048 1012 1063 1128
refl 1041
law 1130
subst 1044 1040 1012 1129 1131
+ 860 1
+ 453 1118
= 1133 1134
spec 1124 851 1125
spec 1135 974 1136
subst 1010 1041 1013 1132 1137
subst 1010 1013 980 1039 1138
refl 1006
law 1140
subst 1009 1005 980 1139 1141
+ 861 1
+ 167 1133
= 1143 1144
spec 580 852 581
spec 1145 974 1146
subst 978 1006 981 1142 1147
subst 978 981 855 1004 1148
+ 853 415
+ 861 427
= 1151 1143
= 427 1
+ 51 51
* 1154 1
* 1154 5
= 1156 1
+ 55 55
+ 728 728
= 1159 1
+ 1 55
+ 5 728
= 1162 8
refl 1161
law 1164
subst 1163 55 1 741 1165
+ 1 728
= 1159 1167
refl 1158
law 1169
subst 1168 55 1 741 1170
subst 1160 1161 974 1166 1171
= 1155 1158
spec 780 51 781
spec 1173 1 1174
subst 1157 1158 974 1172 1175
= 427 64
= 1 1154
= 1154 1
+ 51 0
s 1180
= 1181 141
add0 51
law 1183
refl 1181
law 1185
subst 1182 1180 51 1184 1186
addS 51 0
law 1188
subst 1179 1181 411 1187 1189
refl 1154
law 1191
subst 1178 1154 411 1190 1192
refl 415
law 1194
subst 1177 411 1154 1193 1195
subst 1153 1155 974 1176 1196
refl 1150
law 1198
subst 1152 415 974 1197 1199
+ 1 427
= 428 1201
= 426 1
+ 852 213
+ 860 167
= 1205 1
+ 213 851
+ 431 1207
+ 453 301
= 1209 574
spec 1031 213 1032
spec 1210 851 1211
+ 851 213
+ 431 1213
+ 859 167
+ 453 1215
= 1216 490
= 1215 1
+ 213 850
+ 431 1219
spec 1210 850 1211
+ 850 213
+ 431 1222
+ 858 167
+ 453 1224
= 1225 490
= 1224 1
+ 213 17
+ 17 1228
spec 513 17 514
+ 17 213
+ 17 1231
+ 101 167
+ 101 1233
= 1234 102
spec 800 213 801
refl 1232
law 1237
subst 1235 1231 1228 1236 1238
spec 1105 213 1111
subst 1227 1232 1229 1239 1240
subst 1227 1229 1219 1230 1241
refl 1223
law 1243
subst 1226 1222 1219 1242 1244
spec 1120 213 1126
subst 1218 1223 1220 1245 1246
subst 1218 1220 1207 1221 1247
refl 1214
law 1249
subst 1217 1213 1207 1248 1250
spec 1135 213 1136
subst 1206 1214 1208 1251 1252
subst 1206 1208 853 1212 1253
+ 1 167
= 426 1255
= 425 1
* 850 465
* 858 541
= 1259 1
+ 431 17
+ 1261 1261
+ 453 101
+ 1263 1263
= 1264 1
+ 17 1261
+ 431 1266
+ 101 1263
+ 453 1268
= 1269 490
spec 494 17 501
refl 1267
law 1272
subst 1270 1266 851 1271 1273
+ 1263 1
= 1275 493
spec 1124 17 1125
spec 1276 1261 1277
subst 1265 1267 852 1274 1278
* 17 465
+ 1280 1280
* 101 541
+ 1282 1282
= 1283 1
+ 1261 1280
+ 1263 1282
= 1286 1275
= 1282 1
+ 17 431
spec 800 431 801
+ 607 70
+ 610 619
= 1292 1
+ 17 70
+ 101 619
= 1295 102
refl 1294
law 1297
subst 1296 70 431 627 1298
+ 1 619
= 1292 1300
refl 1291
law 1302
subst 1301 607 17 649 1303
subst 1293 1294 1289 1299 1304
spec 656 1 657
subst 1288 1291 1289 1305 1306
subst 1288 1289 1261 1290 1307
refl 1285
law 1309
subst 1287 1280 1261 1308 1310
+ 1 1282
= 1283 1312
refl 1281
law 1314
subst 1313 1280 1261 1308 1315
subst 1284 1285 1262 1311 1316
* 858 1
+ 623 623
= 1318 1319
* 1106 1
+ 636 59
= 1321 1322
all 1323
spec 80 17 184
spec 1324 17 1325
spec 1320 465 1326
subst 1260 1281 1262 1317 1327
subst 1260 1262 852 1279 1328
* 850 141
* 858 6
= 1331 1318
= 6 1
+ 1 51
spec 15 1 184
spec 14 51 1335
+ 5 51
= 1 1337
= 1337 1
+ 1 0
s 1340
+ 5 0
s 1342
= 1343 141
add0 1
law 1345
refl 1341
law 1347
subst 1344 1340 1 1346 1348
addS 1 0
law 1350
subst 1339 1341 141 1349 1351
refl 1334
law 1353
subst 1338 1334 141 1352 1354
subst 1333 1334 465 1336 1355
refl 1330
law 1357
subst 1332 141 465 1356 1358
* 1 6
= 425 1360
= 424 1
* 1154 17
* 1154 101
= 1364 1
+ 726 726
+ 729 729
= 1367 1
+ 17 726
+ 101 729
= 1370 102
refl 1369
law 1372
subst 1371 726 17 735 1373
= 1367 739
refl 1366
law 1376
subst 1375 726 17 735 1377
subst 1368 1369 850 1374 1378
spec 1173 17 1174
subst 1365 1366 850 1379 1380
= 424 624
refl 412
law 1383
subst 1382 411 1154 1193 1384
subst 1362 1363 850 1381 1385
refl 413
law 1387
subst 1361 412 850 1386 1388
subst 1257 1330 1258 1359 1389
subst 1257 1258 852 1329 1390
refl 414
law 1392
subst 1256 413 852 1391 1393
subst 1203 1204 853 1254 1394
refl 416
law 1396
subst 1202 414 853 1395 1397
subst 973 1150 975 1200 1398
subst 973 975 855 1149 1399
refl 970
law 1401
subst 972 416 855 1400 1402
+ 1 428
= 429 1404
= 192 1
+ 164 51
spec 907 51 908
+ 191 51
= 1 1409
= 1409 1
+ 164 0
s 1412
+ 191 0
s 1414
= 1415 141
add0 164
law 1417
refl 1413
law 1419
subst 1416 1412 164 1418 1420
addS 164 0
law 1422
subst 1411 1413 165 1421 1423
refl 1407
law 1425
subst 1410 1407 165 1424 1426
subst 1406 1407 849 1408 1427
refl 417
law 1429
subst 1405 165 849 1428 1430
subst 430 970 856 1403 1431
subst 430 856 439 969 1432
subst 430 439 418 848 1433
mp 419 423 1434
intro 1435
subst 404 117 5 410 1436
mp 398 184 1437
intro 1438
gen 1439
mp 133 184 1440
intro 1441
dne 1442
intro 1443
gen 1444
gen 1445
mp 174 394 1446
intro 1447
= 117 17
imp 1449 83
all 1450
imp 1451 83
spec 129 5 184
= 186 17
imp 1454 83
all 1455
imp 1456 83
imp 97 190
imp 1457 1458
s 262
+ 1460 1
= 1461 17
imp 1462 83
all 1463
imp 1464 83
= 1461 5
imp 1466 83
all 1467
imp 1468 83
imp 97 1469
imp 1465 1470
all 1471
spec 114 6 184
spec 1472 1 1473
spec 1459 5 1474
mp 134 1475 211
mp 152 1476 184
mp 1452 1453 1477
intro 1478
dne 1479
intro 1480
intro 1481
gen 1482
gen 1483
mp 163 1448 1484
intro 1485
spec 146 1 184
mp 140 1487 184
= 1461 101
imp 1489 83
all 1490
imp 1491 83
spec 1490 1 184
+ 1460 5
= 1494 1
= 1 101
+ 262 17
= 1 1497
refl 796
law 1499
subst 1498 796 17 184 1500
refl 17
law 1502
subst 1496 17 796 1501 1503
= 1494 496
subst 226 5 141 184 228
+ 51 799
+ 101 141
+ 262 6
= 1 1509
= 1509 1
+ 101 465
+ 262 541
= 1513 1
+ 51 1106
= 1515 465
+ 1 262
= 496 1517
spec 15 101 184
spec 1518 1 1519
refl 807
law 1521
subst 1516 102 799 1520 1522
+ 262 465
+ 51 496
= 1524 1525
v n5
+ 1527 8
+ 1527 1
+ 5 1529
= 1528 1530
all 1531
spec 34 101 184
spec 1532 51 1533
spec 1526 1 1534
subst 1514 807 1507 1523 1535
= 1509 496
refl 1508
law 1538
subst 1537 141 465 1356 1539
subst 1511 1512 1507 1536 1540
subst 1510 1508 1507 1541 1539
+ 51 262
+ 1543 5
= 1544 1
+ 1543 1
= 1546 1525
spec 545 101 546
spec 1547 1 1548
subst 1545 807 1507 1523 1549
= 1494 13
= 1460 1
spec 1518 51 1519
+ 262 51
= 1 1554
= 1554 1
+ 262 0
s 1557
= 1558 141
add0 101
law 1560
refl 822
law 1562
subst 1559 821 101 1561 1563
addS 101 0
law 1565
subst 1556 822 185 1564 1566
refl 816
law 1568
subst 1555 816 185 1567 1569
subst 1552 816 792 1553 1570
refl 186
law 1572
subst 1551 185 792 1571 1573
subst 1495 806 1507 1550 1574
subst 1495 1507 1508 1542 1575
subst 1505 141 5 1506 1576
subst 1495 796 17 1504 1577
mp 1454 1493 1578
intro 1579
mp 1492 184 1580
intro 1581
gen 1582
mp 144 1488 1583
intro 1584
dne 1585
mp 1457 184 1586
intro 1587
= 101 1
= 101 102
subst 290 1 0 184 371
= 1 821
refl 819
law 1593
subst 1592 819 17 825 1594
subst 1590 0 1 1591 1595
subst 1589 25 5 184 1596
mp 37 184 1597
intro 1598
dne 1599
mp 1457 184 1600
intro 1601
mp 140 1588 1602
intro 1603
dne 1604
mp 1457 184 1605
intro 1606
gen 1607
mp 96 184 1608
intro 1609
dne 1610
intro 1611
intro 1612
gen 1613
gen 1614
mp 159 1486 1615
intro 1616
imp 134 83
= 8 116
imp 1619 83
all 1620
imp 1621 83
imp 1618 1622
all 1623
imp 154 1624
all 1625
imp 86 83
= 8 0
imp 1628 83
all 1629
imp 1630 83
imp 1627 1631
all 1632
ind 154
spec 86 1 184
mp 86 184 1635
intro 1636
dne 1637
intro 1638
gen 1639
mp 1633 1634 1640
= 25 185
imp 1642 83
all 1643
imp 1644 83
= 8 1460
imp 1646 83
all 1647
imp 1648 83
spec 123 1 184
spec 122 17 1650
= 496 5
imp 1652 83
all 1653
imp 1654 83
imp 1655 83
= 8 262
imp 1657 83
all 1658
imp 1659 83
imp 1656 1660
spec 1661 1 184
= 1461 6
imp 1663 83
all 1664
imp 1665 83
imp 1655 1666
spec 123 17 184
spec 1667 1 1668
mp 110 1669 184
subst 1469 141 5 1506 1670
mp 1457 184 1671
intro 1672
mp 378 1662 1673
mp 382 1651 1674
subst 1649 141 5 1506 1675
mp 1645 184 1676
intro 1677
gen 1678
mp 144 1488 1679
intro 1680
dne 1681
mp 1622 184 1682
intro 1683
= 8 185
imp 1685 83
all 1686
imp 1687 83
spec 86 6 184
subst 1688 0 1 1591 1689
mp 1622 184 1690
intro 1691
mp 140 1684 1692
intro 1693
dne 1694
intro 1695
gen 1696
intro 1697
gen 1698
mp 1626 1641 1699
mp 155 1617 1700
intro 1701
= 141 0
imp 1703 83
= 6 141
imp 1705 83
all 1706
imp 1707 83
imp 1704 1708
imp 146 1709
all 1710
= 0 0
imp 1712 83
= 0 141
imp 1714 83
all 1715
imp 1716 83
imp 1713 1717
ind 146
refl 0
law 1720
mp 1712 184 1721
intro 1722
dne 1723
intro 1724
mp 1718 1719 1725
= 141 141
spec 1706 1 184
refl 141
law 1729
mp 1727 1728 1730
intro 1731
intro 1732
intro 1733
gen 1734
mp 1711 1726 1735
mp 147 1702 1736
intro 1737
mp 134 1475 184
spec 99 1 184
spec 98 5 1740
mp 290 1741 229
mp 152 1739 1742
mp 1452 1453 1743
intro 1744
intro 1745
gen 1746
gen 1747
mp 138 1738 1748
intro 1749
nz 1
law 1751
+ 5 141
= 1753 1342
+ 1 6
= 1755 1340
= 6 0
imp 1756 1757
+ 1 116
= 1759 13
= 116 5
imp 1760 1761
all 1762
spec 46 141 184
spec 1763 0 1764
spec 1758 5 1765
+ 17 6
= 1767 1
+ 116 5
= 1769 1
= 1 819
add0 5
law 1772
refl 1342
law 1774
subst 1771 1342 5 1773 1775
subst 1770 5 1342 1776 184
+ 51 13
= 1 1769
+ 790 5
= 1780 1
+ 51 18
= 1782 465
= 25 42
spec 15 5 184
spec 1784 1 1785
refl 543
law 1787
subst 1783 8 13 1786 1788
= 791 795
spec 545 5 546
spec 1790 1 1791
subst 1781 543 1778 1789 1792
= 1769 13
= 116 1
spec 1784 51 1785
= 1 814
= 814 1
= 820 141
refl 1343
law 1800
subst 1799 1342 5 1773 1801
addS 5 0
law 1803
subst 1798 1343 6 1802 1804
refl 1337
law 1806
subst 1797 1337 6 1805 1807
subst 1795 1337 541 1796 1808
refl 7
law 1810
subst 1794 6 541 1809 1811
subst 1770 542 1778 1793 1812
subst 1779 7 1778 1813 1811
+ 5 465
+ 17 541
= 1816 1
+ 17 465
= 1818 795
all 522
spec 34 5 184
spec 1820 51 1821
spec 1819 1 1822
subst 1817 543 1778 1789 1823
= 1767 25
refl 1753
law 1826
subst 1825 141 465 1356 1827
subst 1768 1815 1778 1824 1828
subst 1768 1778 7 1814 1829
subst 1768 7 1342 1777 1830
mp 1754 1766 1831
mp 1703 1752 1832
mp 83 184 1833
intro 1834
gen 1835
mp 127 184 1836
intro 1837
dne 1838
intro 1839
gen 1840
mp 130 1750 1841
intro 1842
= 186 116
imp 1844 83
all 1845
imp 1846 83
spec 1845 1 184
= 405 141
= 1 796
refl 25
law 1851
subst 1850 25 5 184 1852
subst 226 5 25 1853 228
s 25
s 796
= 1 1856
= 1856 1
+ 42 51
+ 444 51
= 1860 1
+ 1 790
= 1815 543
spec 34 1 184
spec 33 51 1864
spec 1863 17 1865
+ 1 814
+ 5 816
= 1868 8
refl 1867
law 1870
subst 1869 814 790 815 1871
spec 530 51 532
subst 1861 1867 1862 1872 1873
subst 1861 1862 442 1866 1874
s 42
= 1 1860
+ 42 0
s 1878
+ 444 0
s 1880
= 1881 141
add0 42
law 1883
refl 1879
law 1885
subst 1882 1878 42 1884 1886
addS 42 0
law 1888
subst 1861 1879 1876 1887 1889
refl 1859
law 1891
subst 1877 1859 1876 1890 1892
= 1856 141
refl 1855
law 1895
subst 1894 25 42 802 1896
subst 1858 1876 1859 1893 1897
subst 1858 1859 442 1875 1898
subst 1857 1855 442 1899 1896
subst 789 442 1855 1900 837
subst 1849 25 5 1854 1901
mp 118 1848 1902
intro 1903
mp 1847 184 1904
intro 1905
gen 1906
mp 96 184 1907
intro 1908
dne 1909
intro 1910
gen 1911
gen 1912
mp 124 1843 1913
intro 1914
= 496 17
imp 1916 83
all 1917
imp 1918 83
= 1529 101
imp 1920 83
all 1921
imp 1922 83
= 495 17
spec 1921 8 184
+ 1527 18
= 1926 1
= 1 1106
refl 102
law 1929
subst 1928 102 17 184 1930
subst 1496 17 102 1931 1503
= 1926 13
= 1 262
+ 1527 17
= 1 1935
refl 1106
law 1937
subst 1936 1106 101 184 1938
refl 101
law 1940
subst 1934 101 1106 1939 1941
+ 5 262
+ 1 1943
+ 1935 5
= 1 1945
= 1945 1
+ 1943 1
+ 17 1527
+ 1949 5
= 1950 1
+ 5 1517
spec 1820 1 1821
spec 32 262 1953
+ 1527 5
+ 17 1955
= 1956 25
+ 1 1527
= 1529 1958
spec 15 262 184
spec 1959 1 1960
refl 497
law 1962
subst 1957 496 1517 1961 1963
+ 1949 1
+ 17 1529
= 1965 1966
+ 796 1
= 1968 520
all 1969
spec 23 5 184
spec 1970 262 1971
spec 1967 1 1972
subst 1951 497 1952 1964 1973
subst 1951 1952 1944 1954 1974
= 1945 13
spec 1959 5 1960
refl 1107
law 1978
subst 1976 1106 1943 1977 1979
subst 1947 1948 1944 1975 1980
subst 1946 1107 1944 1981 1979
+ 262 13
+ 5 17
+ 1527 1984
= 1985 1
+ 1 1106
+ 5 1935
= 1988 8
refl 1987
law 1990
subst 1989 1106 1943 1977 1991
v n6
+ 1993 8
+ 1993 1
+ 5 1995
= 1994 1996
all 1997
spec 34 262 184
spec 1998 1 1999
spec 1531 5 2000
subst 1986 1987 1944 1992 2001
= 1926 1529
refl 495
law 2004
subst 2003 8 13 1786 2005
subst 1927 1983 1944 2002 2006
subst 1927 1944 1107 1982 2007
subst 1933 1106 101 1942 2008
subst 1927 102 17 1932 2009
mp 1924 1925 2010
intro 2011
mp 1923 184 2012
intro 2013
gen 2014
mp 105 184 2015
intro 2016
dne 2017
mp 1919 184 2018
intro 2019
gen 2020
mp 105 184 2021
intro 2022
dne 2023
intro 2024
intro 2025
gen 2026
gen 2027
gen 2028
mp 115 1915 2029
intro 2030
= 1342 1
spec 95 0 184
= 819 1
subst 2034 5 1 184 1773
mp 2032 2033 2035
intro 2036
intro 2037
gen 2038
gen 2039
mp 100 2031 2040
intro 2041
= 1334 141
spec 89 51 184
= 1 6
subst 2045 141 465 1356 1730
subst 1339 465 141 2046 1336
mp 2043 2044 2047
intro 2048
gen 2049
mp 92 2042 2050
intro 2051
spec 84 1 184
spec 3 1 184
mp 3 2053 2054
intro 2055
gen 2056
mp 87 2052 2057
intro 2058
+ 101 17
* 2060 5
= 2061 1
* 1 18
* 5 2060
= 2064 1
+ 431 64
* 5 17
+ 453 2067
= 2068 1
+ 70 64
+ 619 2067
+ 619 1
= 2071 2072
spec 66 1 184
spec 65 5 2074
refl 2070
law 2076
subst 2073 64 59 2075 2077
+ 1 2067
= 2068 2079
spec 65 17 2074
refl 2066
law 2082
subst 2080 431 70 2081 2083
subst 2069 2070 77 2078 2084
* 5 102
+ 453 59
= 2086 2087
spec 73 17 679
spec 2088 5 2089
subst 2065 2066 77 2085 2090
* 2060 1
* 1 2060
= 2092 2093
spec 66 18 184
spec 2094 1 2095
subst 2062 2063 77 2091 2096
gen 2097
gen 2098
gen 2099
mp 81 2059 2100
intro 2101
* 17 1753
* 17 141
+ 69 2104
= 2103 2105
imp 72 2106
all 2107
* 5 1340
* 5 0
+ 59 2110
= 2109 2111
ind 72
* 17 1342
= 2114 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2118 2119
* 17 0
= 1 2121
mul0 5
law 2123
refl 2110
law 2125
subst 2122 2110 0 2124 2126
refl 2117
law 2128
subst 2120 0 2110 2127 2129
= 1 2118
add0 59
law 2132
subst 2131 2117 59 2133 2129
subst 2116 2117 2111 2130 2134
= 2114 70
refl 2109
law 2137
subst 2136 1340 1 1346 2138
subst 2115 59 2111 2135 2139
mp 2112 2113 2140
* 101 1767
= 2142 1
* 17 9
s 18
* 101 2145
= 2146 1
+ 68 17
* 101 18
+ 2149 101
= 2150 1
+ 71 17
* 101 17
+ 2153 619
+ 2154 101
= 2155 1
+ 70 17
+ 69 2157
+ 619 101
+ 2153 2159
+ 2153 1
= 2160 2161
* 101 6
= 1 2163
mulS 17 1
law 2165
refl 2104
law 2167
subst 2164 2104 2157 2166 2168
refl 2158
law 2170
subst 2162 2157 2104 2169 2171
+ 2154 1
+ 2153 2072
= 2173 2174
* 262 101
+ 2176 5
+ 2177 1
+ 2176 8
= 2178 2179
all 2180
spec 23 69 184
spec 2181 70 2182
spec 2175 17 2183
subst 2156 2158 2105 2172 2184
= 2150 799
refl 2148
law 2187
subst 2186 68 71 184 2188
subst 2151 2152 2105 2185 2189
mulS 17 8
law 2191
subst 2147 2148 2105 2190 2192
= 2142 623
addS 5 1
law 2195
refl 2103
law 2197
subst 2194 1753 9 2196 2198
subst 2143 2144 2105 2193 2199
intro 2200
gen 2201
mp 2108 2141 2202
gen 2203
gen 2204
mp 75 2102 2205
intro 2206
* 5 141
* 141 5
= 2208 2209
imp 65 2210
all 2211
* 1 0
= 2213 48
ind 65
= 2110 1
* 0 5
= 1 2217
spec 49 1 184
refl 48
law 2220
subst 2218 48 0 2219 2221
mul0 1
law 2223
subst 2216 0 48 2222 2224
mp 2214 2215 2225
* 17 6
= 2227 1
+ 59 5
+ 69 17
= 2230 1
+ 64 5
* 6 17
= 1 2233
spec 62 1 184
spec 61 5 2235
refl 2209
law 2237
subst 2234 2209 2232 2236 2238
= 2230 42
refl 2229
law 2241
subst 2240 59 64 184 2242
subst 2231 2232 2209 2239 2243
mulS 5 1
law 2245
subst 2228 2229 2209 2244 2246
intro 2247
gen 2248
mp 2212 2226 2249
gen 2250
mp 67 2207 2251
intro 2252
* 6 141
+ 2208 141
= 2254 2255
imp 61 2256
all 2257
* 141 0
+ 2213 0
= 2259 2260
ind 61
* 6 0
= 2263 1
= 0 1
+ 2110 0
= 1 2266
add0 2213
law 2268
refl 2260
law 2270
subst 2267 2260 2213 2269 2271
= 1 2110
refl 2213
law 2274
subst 2273 2213 0 2224 2275
subst 2265 2213 2260 2272 2276
mul0 141
law 2278
subst 2264 0 2260 2277 2279
mp 2261 2262 2280
* 116 6
= 2282 1
+ 58 6
* 116 5
+ 2285 116
= 2286 1
+ 60 6
+ 69 5
+ 2289 116
= 2290 1
+ 60 5
s 2292
+ 2289 17
s 2294
= 2295 1
+ 2229 1
s 2297
+ 2230 5
s 2299
= 2300 1
+ 2229 141
+ 2230 6
= 2303 1755
= 1 2227
refl 2208
law 2306
subst 2305 2208 2229 2246 2307
refl 2302
law 2309
subst 2304 2229 2208 2308 2310
= 1 2303
addS 2229 1
law 2313
subst 2312 2302 2298 2314 2310
subst 2301 2302 2255 2311 2315
= 2295 141
+ 2289 1
+ 2119 5
= 2318 2319
+ 2153 5
+ 2321 1
+ 2161 5
= 2322 2323
all 2324
spec 29 59 184
spec 2325 1 2326
spec 2320 5 2327
refl 2293
law 2329
subst 2317 2292 2297 2328 2330
subst 2296 2298 2255 2316 2331
addS 60 5
law 2333
subst 2291 2293 2255 2332 2334
= 2286 1759
refl 2284
law 2337
subst 2336 58 60 184 2338
subst 2287 2288 2255 2335 2339
mulS 6 1
law 2341
subst 2283 2284 2255 2340 2342
intro 2343
gen 2344
mp 2258 2281 2345
gen 2346
mp 63 2253 2347
intro 2348
* 51 141
= 2350 141
imp 56 2351
all 2352
* 51 0
= 2354 0
ind 56
mul0 51
law 2357
mp 2355 2356 2358
* 51 6
= 2360 1
+ 55 51
+ 728 51
= 2363 1
+ 55 0
s 2365
+ 728 0
s 2367
= 2368 1
s 55
s 728
= 2371 141
refl 2370
law 2373
subst 2372 55 1 184 2374
= 2368 141
add0 55
law 2377
refl 2366
law 2379
subst 2376 2365 55 2378 2380
subst 2369 2370 141 2375 2381
addS 55 0
law 2383
subst 2364 2366 141 2382 2384
mulS 51 1
law 2386
subst 2361 2362 141 2385 2387
intro 2388
gen 2389
mp 2353 2359 2390
mp 57 2349 2391
intro 2392
= 669 1
+ 2213 1
+ 2110 5
= 2396 1
= 2396 13
refl 2395
law 2399
subst 2398 2213 0 2224 2400
subst 2397 2 1 2054 2401
mulS 1 0
law 2403
subst 2394 2395 1 2402 2404
gen 2405
mp 54 2393 2406
intro 2407
* 0 141
= 2409 0
imp 49 2410
all 2411
* 0 0
= 2413 0
ind 49
mul0 0
law 2416
mp 2414 2415 2417
* 0 6
= 2419 1
+ 48 0
+ 2217 0
= 2422 1
add0 48
law 2424
subst 2423 48 0 184 2425
mulS 0 1
law 2427
subst 2420 2421 0 2426 2428
intro 2429
gen 2430
mp 2412 2418 2431
mp 50 2408 2432
intro 2433
= 102 25
= 101 17
imp 2435 2436
= 496 8
= 262 5
imp 2438 2439
all 2440
spec 40 17 184
spec 2441 5 2442
spec 2437 1 2443
= 796 1
= 444 1
spec 14 5 1335
subst 2446 13 8 2447 184
subst 2445 42 8 2448 802
mp 36 2444 2449
intro 2450
gen 2451
gen 2452
gen 2453
mp 47 2434 2454
intro 2455
+ 17 141
= 2457 1753
imp 2458 37
imp 38 2459
all 2460
= 1342 1340
imp 2462 93
ind 38
subst 2034 1340 1 1346 184
subst 204 1342 1 2465 1776
intro 2466
mp 2463 2464 2467
= 1855 9
inj 25 8
law 2470
+ 101 6
= 2472 1
subst 2473 1753 9 2196 184
= 1 2472
addS 17 1
law 2476
refl 2457
law 2478
subst 2475 2457 1855 2477 2479
subst 1858 2457 9 2474 2480
mp 2469 2471 2481
mp 36 184 2482
intro 2483
intro 2484
gen 2485
mp 2461 2468 2486
gen 2487
gen 2488
mp 41 2456 2489
intro 2490
+ 101 18
= 2492 1
+ 2060 5
= 2494 1
+ 1984 1
+ 17 101
+ 2497 1
+ 17 102
= 2498 2499
spec 1970 17 1971
spec 2500 1 2501
= 2494 13
spec 800 5 801
refl 19
law 2505
subst 2503 18 1984 2504 2506
subst 2495 2496 31 2502 2507
= 1 2494
+ 2060 1
+ 101 25
= 2510 2511
spec 1109 5 1110
spec 2512 1 2513
subst 2509 19 20 2514 2506
subst 2493 19 31 2508 2515
gen 2516
gen 2517
gen 2518
mp 35 2491 2519
intro 2520
+ 17 13
+ 796 17
= 1 2523
spec 1109 1 1110
spec 1969 5 2525
refl 26
law 2527
subst 2524 26 2522 2526 2528
= 2492 102
refl 20
law 2531
subst 2530 8 13 1786 2532
subst 2493 2522 26 2529 2533
subst 2495 20 26 2534 2514
gen 2535
gen 2536
gen 2537
mp 30 2521 2538
intro 2539
+ 18 141
+ 17 1753
= 2541 2542
imp 21 2543
all 2544
+ 8 0
+ 5 1340
= 2546 2547
ind 21
+ 18 0
= 2550 1
= 18 25
= 1 1342
refl 1340
law 2554
subst 2553 1340 1 1346 2555
refl 8
law 2557
subst 2552 1 1340 2556 2558
add0 8
law 2560
subst 2551 8 2547 2559 2561
mp 2548 2549 2562
+ 2060 6
= 2564 1
s 19
s 2494
= 2567 1
s 20
s 2492
= 2570 1
+ 17 9
+ 101 2145
= 2573 102
= 1 1767
subst 2575 1753 9 2196 1827
refl 2572
law 2577
subst 2574 9 1753 2576 2578
= 1 2573
addS 17 8
law 2581
subst 2580 2572 2569 2582 2578
subst 2571 2572 2542 2579 2583
= 2567 141
refl 2566
law 2586
subst 2585 19 20 184 2587
subst 2568 2569 2542 2584 2588
addS 18 1
law 2590
subst 2565 2566 2542 2589 2591
intro 2592
gen 2593
mp 2545 2563 2594
gen 2595
gen 2596
mp 24 2540 2597
intro 2598
+ 141 5
= 1753 2600
imp 14 2601
all 2602
= 1340 2
ind 14
+ 0 5
= 1 2606
refl 2
law 2608
subst 2607 2 1 2054 2609
subst 2032 1 2 2610 1346
mp 2604 2605 2611
= 2145 1
s 13
+ 6 17
= 1 2615
spec 11 1 184
spec 10 5 2617
refl 2600
law 2619
subst 2616 2600 2614 2618 2620
= 2145 141
refl 9
law 2623
subst 2622 8 13 184 2624
subst 2613 2614 2600 2621 2625
subst 1768 9 2600 2626 2196
intro 2627
gen 2628
mp 2603 2612 2629
gen 2630
mp 16 2599 2631
intro 2632
+ 6 141
s 1753
= 2634 2635
imp 10 2636
all 2637
+ 141 0
= 2639 1341
ind 10
+ 6 0
= 2642 1
subst 1705 1 1340 2556 1730
add0 141
law 2645
subst 2643 141 1341 2644 2646
mp 2640 2641 2647
+ 116 6
= 2649 1
s 7
s 1769
= 2652 1
s 9
s 2145
= 2655 141
refl 2654
law 2657
subst 2656 9 1753 2576 2658
= 2652 141
refl 2651
law 2661
subst 2660 7 9 184 2662
subst 2653 2654 2635 2659 2663
addS 6 1
law 2665
subst 2650 2651 2635 2664 2666
intro 2667
gen 2668
mp 2638 2648 2669
gen 2670
mp 12 2633 2671
intro 2672
+ 0 141
= 2674 141
imp 3 2675
all 2676
+ 0 0
= 2678 0
ind 3
add0 0
law 2681
mp 2679 2680 2682
+ 0 6
= 2684 1
s 2
s 2606
= 2687 141
refl 2686
law 2689
subst 2688 2 1 184 2690
addS 0 1
law 2692
subst 2685 2686 141 2691 2693
intro 2694
gen 2695
mp 2677 2683 2696
mp 4 2673 2697"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (n0 * n0)) + n2) = (n1 * n1)) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ (n0 * n0)) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ (n0 * n0)) + n2) = (n1 * n1)))) ∧ ((∃ n2 : Nat, (((Nat.succ (n0 * n0)) + n2) = (n1 * n1))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))) :=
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
