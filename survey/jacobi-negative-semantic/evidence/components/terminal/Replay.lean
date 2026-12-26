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
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
z
s 82
s 83
+ 84 2
= 85 14
imp 86 10
all 87
imp 88 10
* 6 2
= 90 0
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 14
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
= 6 84
imp 104 10
= 6 82
= 2 82
imp 106 107
imp 106 10
* 4 6
+ 82 110
+ 83 14
* 4 2
+ 112 113
= 111 114
imp 115 10
all 116
imp 117 10
imp 118 10
all 119
imp 120 10
* 0 2
= 122 6
imp 123 10
all 124
imp 125 10
imp 126 106
imp 126 10
* 14 14
v n5
* 130 6
+ 129 131
* 130 2
+ 0 133
= 132 134
imp 135 10
all 136
imp 137 10
imp 138 10
all 139
imp 140 10
imp 141 10
all 142
imp 143 10
= 6 83
imp 144 145
imp 144 10
imp 147 104
imp 148 10
imp 146 149
imp 150 10
imp 128 151
imp 152 10
imp 127 153
imp 154 10
imp 155 10
imp 121 156
imp 157 10
imp 158 10
all 159
imp 160 10
imp 109 161
imp 162 10
imp 108 163
imp 164 10
s 84
s 166
s 167
s 168
s 169
s 170
= 171 82
= 83 6
imp 172 173
+ 83 2
= 175 171
imp 176 10
all 177
imp 178 10
= 85 171
imp 180 10
all 181
imp 182 10
* 171 2
+ 184 83
= 185 14
imp 186 10
all 187
imp 188 10
imp 189 10
imp 183 190
imp 191 10
imp 179 192
imp 193 10
imp 174 194
imp 195 10
imp 196 10
= 168 6
imp 172 198
+ 169 2
= 200 171
imp 201 10
all 202
imp 203 10
+ 184 168
= 205 14
imp 206 10
all 207
imp 208 10
imp 209 10
imp 204 210
imp 211 10
imp 179 212
imp 213 10
imp 199 214
imp 215 10
imp 197 216
imp 217 95
imp 217 10
= 2 84
imp 219 220
imp 221 10
imp 218 222
imp 223 10
imp 165 224
imp 105 225
imp 103 226
all 227
all 228
+ 84 110
+ 82 14
+ 231 113
= 230 232
imp 233 10
all 234
imp 235 10
imp 236 10
all 237
imp 238 10
imp 239 156
imp 240 10
imp 241 10
all 242
imp 243 10
imp 109 244
imp 245 10
imp 108 246
imp 247 10
= 170 6
imp 172 249
+ 171 2
= 251 171
imp 252 10
all 253
imp 254 10
+ 184 170
= 256 14
imp 257 10
all 258
imp 259 10
imp 260 10
imp 255 261
imp 262 10
imp 179 263
imp 264 10
imp 250 265
imp 266 10
imp 197 267
imp 268 95
imp 268 10
imp 270 220
imp 271 10
imp 269 272
imp 273 10
imp 248 274
imp 105 275
imp 103 276
all 277
all 278
+ 84 14
+ 280 113
= 111 281
imp 282 10
all 283
imp 284 10
imp 285 10
all 286
imp 287 10
imp 288 156
imp 289 10
imp 290 10
all 291
imp 292 10
imp 109 293
imp 294 10
imp 108 295
imp 296 10
= 166 6
imp 172 298
+ 167 2
= 300 171
imp 301 10
all 302
imp 303 10
+ 184 166
= 305 14
imp 306 10
all 307
imp 308 10
imp 309 10
imp 304 310
imp 311 10
imp 179 312
imp 313 10
imp 299 314
imp 315 10
imp 197 316
imp 317 95
imp 317 10
imp 319 220
imp 320 10
imp 318 321
imp 322 10
imp 297 323
imp 105 324
imp 103 325
all 326
all 327
= 85 6
imp 329 10
all 330
imp 331 10
= 90 14
imp 333 10
all 334
imp 335 10
= 2 6
imp 96 337
imp 336 338
all 339
imp 340 10
imp 332 341
imp 342 10
imp 220 10
imp 344 10
imp 343 345
imp 346 10
imp 49 347
imp 30 348
all 349
all 350
* 83 6
s 352
= 85 353
imp 354 10
all 355
imp 356 10
* 2 353
+ 358 83
= 14 359
imp 360 10
all 361
imp 362 10
imp 363 10
imp 357 364
imp 365 10
s 130
+ 367 2
s 26
* 369 6
s 370
= 368 371
imp 372 10
all 373
imp 374 10
* 2 371
+ 376 130
= 14 377
imp 378 10
all 379
imp 380 10
imp 381 10
imp 375 382
imp 383 10
= 32 33
imp 385 10
all 386
imp 387 10
* 1 4
s 389
= 25 390
imp 391 10
all 392
imp 393 10
* 2 390
+ 395 14
= 130 396
imp 397 10
all 398
imp 399 10
imp 400 10
imp 394 401
imp 402 10
v n10
* 1 404
s 405
= 32 406
imp 407 10
all 408
imp 409 10
v n11
* 2 406
+ 412 6
= 411 413
imp 414 10
all 415
imp 416 10
imp 417 10
imp 410 418
imp 419 10
* 14 6
s 421
+ 422 2
s 1
* 424 4
s 425
= 423 426
imp 427 10
all 428
imp 429 10
* 2 426
+ 431 421
= 130 432
imp 433 10
all 434
imp 435 10
imp 436 10
imp 430 437
imp 438 10
imp 439 10
imp 420 440
imp 441 10
imp 442 10
imp 403 443
imp 444 10
imp 445 10
all 446
imp 447 10
imp 448 10
all 449
imp 450 10
imp 388 451
all 452
imp 453 10
imp 384 454
imp 455 10
imp 456 10
imp 366 457
imp 458 10
imp 459 10
all 460
imp 461 10
imp 462 10
all 463
imp 464 10
+ 5 2
= 466 371
imp 467 10
all 468
imp 469 10
+ 376 4
= 14 471
imp 472 10
all 473
imp 474 10
imp 475 10
imp 470 476
imp 477 10
* 5 411
s 479
= 32 480
imp 481 10
all 482
imp 483 10
v n12
* 2 480
+ 486 6
= 485 487
imp 488 10
all 489
imp 490 10
imp 491 10
imp 484 492
imp 493 10
imp 107 106
imp 107 10
* 0 6
+ 82 497
+ 112 122
= 498 499
imp 500 10
all 501
imp 502 10
imp 503 10
all 504
imp 505 10
* 14 2
= 507 6
imp 508 10
all 509
imp 510 10
= 14 82
imp 511 512
imp 511 10
+ 129 110
+ 0 113
= 515 516
imp 517 10
all 518
imp 519 10
imp 520 10
all 521
imp 522 10
imp 523 10
all 524
imp 525 10
= 14 83
imp 526 527
imp 526 10
= 14 84
imp 529 530
imp 531 10
imp 528 532
imp 533 10
imp 514 534
imp 535 10
imp 513 536
imp 537 10
imp 538 10
imp 506 539
imp 540 10
imp 541 10
all 542
imp 543 10
imp 496 544
imp 545 10
imp 495 546
imp 547 10
imp 548 10
imp 494 549
imp 550 10
imp 551 10
all 552
imp 553 10
imp 554 440
imp 555 10
imp 556 10
imp 403 557
imp 558 10
imp 559 10
all 560
imp 561 10
imp 562 10
all 563
imp 564 10
imp 388 565
all 566
imp 567 10
imp 478 568
imp 569 10
imp 570 10
imp 366 571
imp 572 10
imp 573 10
all 574
imp 575 10
imp 576 10
all 577
imp 578 10
= 83 14
imp 172 580
= 185 0
imp 582 10
all 583
imp 584 10
imp 585 10
imp 183 586
imp 587 10
imp 179 588
imp 589 10
imp 581 590
imp 591 10
imp 592 10
= 168 14
imp 172 594
= 205 0
imp 596 10
all 597
imp 598 10
imp 599 10
imp 204 600
imp 601 10
imp 179 602
imp 603 10
imp 595 604
imp 605 10
imp 593 606
imp 607 95
imp 607 10
imp 609 220
imp 610 10
imp 608 611
imp 612 10
* 166 6
+ 0 614
* 166 2
+ 14 616
= 615 617
imp 618 10
all 619
imp 620 10
imp 621 10
all 622
imp 623 10
imp 613 624
imp 579 625
imp 465 626
imp 351 627
all 628
all 629
all 630
all 631
all 632
all 633
+ 84 497
+ 231 122
= 635 636
imp 637 10
all 638
imp 639 10
imp 640 10
all 641
imp 642 10
imp 643 539
imp 644 10
imp 645 10
all 646
imp 647 10
imp 496 648
imp 649 10
imp 495 650
imp 651 10
imp 652 10
imp 494 653
imp 654 10
imp 655 10
all 656
imp 657 10
imp 658 440
imp 659 10
imp 660 10
imp 403 661
imp 662 10
imp 663 10
all 664
imp 665 10
imp 666 10
all 667
imp 668 10
imp 388 669
all 670
imp 671 10
imp 478 672
imp 673 10
imp 674 10
imp 366 675
imp 676 10
imp 677 10
all 678
imp 679 10
imp 680 10
all 681
imp 682 10
= 170 14
imp 172 684
= 256 0
imp 686 10
all 687
imp 688 10
imp 689 10
imp 255 690
imp 691 10
imp 179 692
imp 693 10
imp 685 694
imp 695 10
imp 593 696
imp 697 95
imp 697 10
imp 699 220
imp 700 10
imp 698 701
imp 702 10
imp 703 624
imp 683 704
imp 465 705
imp 351 706
all 707
all 708
all 709
all 710
all 711
all 712
+ 280 122
= 498 714
imp 715 10
all 716
imp 717 10
imp 718 10
all 719
imp 720 10
imp 721 539
imp 722 10
imp 723 10
all 724
imp 725 10
imp 496 726
imp 727 10
imp 495 728
imp 729 10
imp 730 10
imp 494 731
imp 732 10
imp 733 10
all 734
imp 735 10
imp 736 440
imp 737 10
imp 738 10
imp 403 739
imp 740 10
imp 741 10
all 742
imp 743 10
imp 744 10
all 745
imp 746 10
imp 388 747
all 748
imp 749 10
imp 478 750
imp 751 10
imp 752 10
imp 366 753
imp 754 10
imp 755 10
all 756
imp 757 10
imp 758 10
all 759
imp 760 10
= 166 14
imp 172 762
= 305 0
imp 764 10
all 765
imp 766 10
imp 767 10
imp 304 768
imp 769 10
imp 179 770
imp 771 10
imp 763 772
imp 773 10
imp 593 774
imp 775 95
imp 775 10
imp 777 220
imp 778 10
imp 776 779
imp 780 10
imp 781 624
imp 761 782
imp 465 783
imp 351 784
all 785
all 786
all 787
all 788
all 789
all 790
imp 791 10
imp 713 792
imp 793 10
imp 794 10
imp 634 795
imp 796 10
imp 797 10
imp 328 798
imp 799 10
imp 800 10
imp 279 801
imp 802 10
imp 803 10
imp 229 804
imp 805 10
imp 806 10
imp 81 807
imp 808 10
= 85 411
imp 810 10
all 811
imp 812 10
= 90 485
imp 814 10
all 815
imp 816 10
= 2 411
imp 96 818
imp 817 819
all 820
imp 821 10
imp 813 822
imp 823 10
* 485 6
+ 411 825
+ 404 33
* 485 2
+ 827 828
= 826 829
imp 830 10
all 831
imp 832 10
imp 833 10
all 834
imp 835 10
v n9
+ 837 825
+ 40 26
+ 839 828
= 838 840
imp 841 10
all 842
imp 843 10
imp 844 10
all 845
imp 846 10
* 411 837
* 404 40
+ 848 849
+ 850 825
* 411 40
* 404 837
+ 852 853
+ 854 130
+ 855 828
= 851 856
imp 857 10
all 858
imp 859 10
imp 860 10
all 861
imp 862 10
* 411 2
= 864 26
imp 865 10
all 866
imp 867 10
imp 868 512
imp 868 10
v n13
* 871 6
+ 129 872
* 871 2
+ 40 874
= 873 875
imp 876 10
all 877
imp 878 10
imp 879 10
all 880
imp 881 10
imp 882 10
all 883
imp 884 10
imp 885 527
imp 885 10
imp 887 530
imp 888 10
imp 886 889
imp 890 10
imp 870 891
imp 892 10
imp 869 893
imp 894 10
= 864 130
imp 896 10
all 897
imp 898 10
imp 899 106
imp 899 10
+ 33 874
= 873 902
imp 903 10
all 904
imp 905 10
imp 906 10
all 907
imp 908 10
imp 909 10
all 910
imp 911 10
imp 912 145
imp 912 10
imp 914 104
imp 915 10
imp 913 916
imp 917 10
imp 901 918
imp 919 10
imp 900 920
imp 921 10
= 864 4
imp 923 10
all 924
imp 925 10
imp 926 107
imp 926 10
+ 26 874
= 873 929
imp 930 10
all 931
imp 932 10
imp 933 10
all 934
imp 935 10
imp 936 10
all 937
imp 938 10
imp 939 95
imp 939 10
imp 941 220
imp 942 10
imp 940 943
imp 944 10
imp 928 945
imp 946 10
imp 927 947
imp 948 10
+ 14 614
* 4 0
+ 951 616
= 950 952
imp 953 10
all 954
imp 955 10
imp 956 10
all 957
imp 958 10
imp 949 959
imp 922 960
imp 895 961
imp 863 962
imp 847 963
imp 836 964
imp 824 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
all 973
all 974
all 975
all 976
= 122 14
imp 978 10
all 979
imp 980 10
imp 981 107
imp 981 10
+ 4 133
= 132 984
imp 985 10
all 986
imp 987 10
imp 988 10
all 989
imp 990 10
imp 991 10
all 992
imp 993 10
imp 994 95
imp 994 10
imp 996 220
imp 997 10
imp 995 998
imp 999 10
imp 983 1000
imp 1001 10
imp 982 1002
imp 1003 10
imp 107 981
imp 982 10
imp 1005 1006
imp 1007 10
imp 1004 1008
all 1009
all 1010
all 1011
* 26 6
+ 130 1013
* 26 2
+ 4 1015
= 1014 1016
imp 1017 10
all 1018
imp 1019 10
imp 1020 10
all 1021
imp 1022 10
= 133 4
imp 1024 10
all 1025
imp 1026 10
imp 1027 106
imp 1027 10
* 33 6
+ 129 1030
* 33 2
+ 26 1032
= 1031 1033
imp 1034 10
all 1035
imp 1036 10
imp 1037 10
all 1038
imp 1039 10
imp 1040 10
all 1041
imp 1042 10
imp 1043 145
imp 1043 10
imp 1045 104
imp 1046 10
imp 1044 1047
imp 1048 10
imp 1029 1049
imp 1050 10
imp 1028 1051
imp 1052 10
= 133 0
imp 1054 10
all 1055
imp 1056 10
imp 1057 107
imp 1057 10
+ 130 1032
= 1031 1060
imp 1061 10
all 1062
imp 1063 10
imp 1064 10
all 1065
imp 1066 10
imp 1067 10
all 1068
imp 1069 10
imp 1070 95
imp 1070 10
imp 1072 220
imp 1073 10
imp 1071 1074
imp 1075 10
imp 1059 1076
imp 1077 10
imp 1058 1078
imp 1079 10
= 6 2
imp 1080 1081
imp 1053 1082
imp 1023 1083
all 1084
all 1085
all 1086
all 1087
all 1088
imp 1089 10
imp 1012 1090
imp 1091 10
imp 1092 10
imp 977 1093
imp 1094 10
imp 49 343
imp 30 1096
all 1097
all 1098
v n18
+ 1100 497
v n17
+ 1102 14
+ 1103 122
= 1101 1104
imp 1105 10
all 1106
imp 1107 10
imp 1108 10
all 1109
imp 1110 10
imp 1111 539
imp 1112 10
imp 1113 10
all 1114
imp 1115 10
imp 496 1116
imp 1117 10
imp 495 1118
imp 1119 10
imp 1120 10
imp 494 1121
imp 1122 10
imp 1123 10
all 1124
imp 1125 10
imp 1126 440
imp 1127 10
imp 1128 10
imp 403 1129
imp 1130 10
imp 1131 10
all 1132
imp 1133 10
imp 1134 10
all 1135
imp 1136 10
imp 388 1137
all 1138
imp 1139 10
imp 384 1140
imp 1141 10
imp 1142 10
imp 366 1143
imp 1144 10
imp 1145 10
all 1146
imp 1147 10
imp 1148 10
all 1149
imp 1150 10
v n16
+ 1152 497
v n15
+ 1154 14
+ 1155 122
= 1153 1156
imp 1157 10
all 1158
imp 1159 10
imp 1160 10
all 1161
imp 1162 10
imp 1163 539
imp 1164 10
imp 1165 10
all 1166
imp 1167 10
imp 496 1168
imp 1169 10
imp 495 1170
imp 1171 10
imp 1172 10
imp 494 1173
imp 1174 10
imp 1175 10
all 1176
imp 1177 10
imp 1178 440
imp 1179 10
imp 1180 10
imp 403 1181
imp 1182 10
imp 1183 10
all 1184
imp 1185 10
imp 1186 10
all 1187
imp 1188 10
imp 388 1189
all 1190
imp 1191 10
imp 478 1192
imp 1193 10
imp 1194 10
imp 366 1195
imp 1196 10
imp 1197 10
all 1198
imp 1199 10
imp 1200 10
all 1201
imp 1202 10
= 3 371
imp 1204 10
all 1205
imp 1206 10
+ 376 0
= 14 1208
imp 1209 10
all 1210
imp 1211 10
imp 1212 10
imp 1207 1213
imp 1214 10
* 1100 1152
* 1102 1154
+ 1216 1217
+ 1218 497
* 1100 1154
* 1102 1152
+ 1220 1221
+ 1222 14
+ 1223 122
= 1219 1224
imp 1225 10
all 1226
imp 1227 10
imp 1228 10
all 1229
imp 1230 10
imp 1231 539
imp 1232 10
imp 1233 10
all 1234
imp 1235 10
imp 496 1236
imp 1237 10
imp 495 1238
imp 1239 10
imp 1240 10
imp 494 1241
imp 1242 10
imp 1243 10
all 1244
imp 1245 10
imp 1246 440
imp 1247 10
imp 1248 10
imp 403 1249
imp 1250 10
imp 1251 10
all 1252
imp 1253 10
imp 1254 10
all 1255
imp 1256 10
imp 388 1257
all 1258
imp 1259 10
imp 1215 1260
imp 1261 10
imp 1262 10
imp 366 1263
imp 1264 10
imp 1265 10
all 1266
imp 1267 10
imp 1268 10
all 1269
imp 1270 10
imp 1271 959
imp 1203 1272
imp 1151 1273
imp 1099 1274
all 1275
all 1276
all 1277
all 1278
all 1279
all 1280
all 1281
all 1282
all 1283
all 1284
= 85 26
imp 1286 10
all 1287
imp 1288 10
= 90 33
imp 1290 10
all 1291
imp 1292 10
= 2 26
imp 96 1294
imp 1293 1295
all 1296
imp 1297 10
imp 1289 1298
imp 1299 10
= 130 84
imp 1301 10
= 130 82
imp 1303 512
imp 1303 10
* 40 6
+ 33 1306
+ 26 14
* 40 2
+ 1308 1309
= 1307 1310
imp 1311 10
all 1312
imp 1313 10
imp 1314 10
all 1315
imp 1316 10
= 1032 6
imp 1318 10
all 1319
imp 1320 10
= 0 82
imp 1321 1322
imp 1321 10
* 837 6
+ 129 1325
* 837 2
+ 0 1327
= 1326 1328
imp 1329 10
all 1330
imp 1331 10
imp 1332 10
all 1333
imp 1334 10
imp 1335 10
all 1336
imp 1337 10
= 0 83
imp 1338 1339
imp 1338 10
= 0 84
imp 1341 1342
imp 1343 10
imp 1340 1344
imp 1345 10
imp 1324 1346
imp 1347 10
imp 1323 1348
imp 1349 10
imp 1350 10
imp 1317 1351
imp 1352 10
imp 1353 10
all 1354
imp 1355 10
imp 1305 1356
imp 1357 10
imp 1304 1358
imp 1359 10
imp 1303 106
+ 26 1306
+ 33 14
+ 1363 1309
= 1362 1364
imp 1365 10
all 1366
imp 1367 10
imp 1368 10
all 1369
imp 1370 10
imp 1321 512
imp 1338 527
imp 1341 530
imp 1374 10
imp 1373 1375
imp 1376 10
imp 1324 1377
imp 1378 10
imp 1372 1379
imp 1380 10
imp 1381 10
imp 1371 1382
imp 1383 10
imp 1384 10
all 1385
imp 1386 10
imp 1305 1387
imp 1388 10
imp 1361 1389
imp 1390 10
= 83 130
imp 172 1392
= 185 26
imp 1394 10
all 1395
imp 1396 10
imp 1397 10
imp 183 1398
imp 1399 10
imp 179 1400
imp 1401 10
imp 1393 1402
imp 1403 10
imp 1404 10
= 168 130
imp 172 1406
= 205 26
imp 1408 10
all 1409
imp 1410 10
imp 1411 10
imp 204 1412
imp 1413 10
imp 179 1414
imp 1415 10
imp 1407 1416
imp 1417 10
imp 1405 1418
imp 1419 95
imp 1419 10
imp 1421 220
imp 1422 10
imp 1420 1423
imp 1424 10
* 14 4
+ 1426 616
= 615 1427
imp 1428 10
all 1429
imp 1430 10
imp 1431 10
all 1432
imp 1433 10
imp 1425 1434
imp 1391 1435
imp 1360 1436
imp 1302 1437
imp 1300 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
= 25 33
imp 1446 10
all 1447
imp 1448 10
* 24 40
s 1450
= 32 1451
imp 1452 10
all 1453
imp 1454 10
* 2 1451
+ 1456 6
= 837 1457
imp 1458 10
all 1459
imp 1460 10
imp 1461 10
imp 1455 1462
imp 1463 10
imp 1464 347
imp 1449 1465
all 1466
all 1467
+ 369 2
s 33
* 1470 6
s 1471
= 1469 1472
imp 1473 10
all 1474
imp 1475 10
* 2 1472
+ 1477 26
= 14 1478
imp 1479 10
all 1480
imp 1481 10
imp 1482 10
imp 1476 1483
imp 1484 10
= 32 40
imp 1486 10
all 1487
imp 1488 10
* 1 411
s 1490
= 32 1491
imp 1492 10
all 1493
imp 1494 10
* 2 1491
+ 1496 6
= 485 1497
imp 1498 10
all 1499
imp 1500 10
imp 1501 10
imp 1495 1502
imp 1503 10
imp 1504 440
imp 1505 10
imp 1506 10
imp 403 1507
imp 1508 10
imp 1509 10
all 1510
imp 1511 10
imp 1512 10
all 1513
imp 1514 10
imp 1489 1515
all 1516
imp 1517 10
imp 1485 1518
imp 1519 10
imp 1520 10
imp 366 1521
imp 1522 10
imp 1523 10
all 1524
imp 1525 10
imp 1526 10
all 1527
imp 1528 10
= 368 1472
imp 1530 10
all 1531
imp 1532 10
+ 1477 130
= 14 1534
imp 1535 10
all 1536
imp 1537 10
imp 1538 10
imp 1533 1539
imp 1540 10
* 5 485
s 1542
= 32 1543
imp 1544 10
all 1545
imp 1546 10
* 2 1543
+ 1548 6
= 871 1549
imp 1550 10
all 1551
imp 1552 10
imp 1553 10
imp 1547 1554
imp 1555 10
+ 1102 497
+ 1152 14
+ 1558 122
= 1557 1559
imp 1560 10
all 1561
imp 1562 10
imp 1563 10
all 1564
imp 1565 10
imp 1566 539
imp 1567 10
imp 1568 10
all 1569
imp 1570 10
imp 496 1571
imp 1572 10
imp 495 1573
imp 1574 10
imp 1575 10
imp 1556 1576
imp 1577 10
imp 1578 10
all 1579
imp 1580 10
imp 1581 440
imp 1582 10
imp 1583 10
imp 403 1584
imp 1585 10
imp 1586 10
all 1587
imp 1588 10
imp 1589 10
all 1590
imp 1591 10
imp 1489 1592
all 1593
imp 1594 10
imp 1541 1595
imp 1596 10
imp 1597 10
imp 366 1598
imp 1599 10
imp 1600 10
all 1601
imp 1602 10
imp 1603 10
all 1604
imp 1605 10
= 466 1472
imp 1607 10
all 1608
imp 1609 10
+ 1477 4
= 14 1611
imp 1612 10
all 1613
imp 1614 10
imp 1615 10
imp 1610 1616
imp 1617 10
= 1153 1104
imp 1619 10
all 1620
imp 1621 10
imp 1622 10
all 1623
imp 1624 10
imp 1625 539
imp 1626 10
imp 1627 10
all 1628
imp 1629 10
imp 496 1630
imp 1631 10
imp 495 1632
imp 1633 10
imp 1634 10
imp 1556 1635
imp 1636 10
imp 1637 10
all 1638
imp 1639 10
imp 1640 440
imp 1641 10
imp 1642 10
imp 403 1643
imp 1644 10
imp 1645 10
all 1646
imp 1647 10
imp 1648 10
all 1649
imp 1650 10
imp 1489 1651
all 1652
imp 1653 10
imp 1618 1654
imp 1655 10
imp 1656 10
imp 366 1657
imp 1658 10
imp 1659 10
all 1660
imp 1661 10
imp 1662 10
all 1663
imp 1664 10
= 83 0
imp 172 1666
= 185 4
imp 1668 10
all 1669
imp 1670 10
imp 1671 10
imp 183 1672
imp 1673 10
imp 179 1674
imp 1675 10
imp 1667 1676
imp 1677 10
imp 1678 10
= 168 0
imp 172 1680
= 205 4
imp 1682 10
all 1683
imp 1684 10
imp 1685 10
imp 204 1686
imp 1687 10
imp 179 1688
imp 1689 10
imp 1681 1690
imp 1691 10
imp 1679 1692
imp 1693 95
imp 1693 10
imp 1695 220
imp 1696 10
imp 1694 1697
imp 1698 10
imp 1699 1434
imp 1665 1700
imp 1606 1701
imp 1529 1702
imp 1468 1703
all 1704
all 1705
all 1706
all 1707
all 1708
all 1709
all 1710
all 1711
all 1712
imp 1713 10
imp 1445 1714
imp 1715 10
imp 1716 10
imp 81 1717
imp 1718 10
imp 1285 1719
imp 1095 1720
imp 809 1721"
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
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 5
imp 217 89
all 218
imp 219 89
imp 220 197
all 221
* 112 1
= 223 17
imp 224 89
all 225
imp 226 89
imp 227 191
imp 227 89
* 17 17
v n5
* 231 5
+ 230 232
* 231 1
+ 127 234
= 233 235
imp 236 89
all 237
imp 238 89
imp 239 89
all 240
imp 241 89
imp 242 89
all 243
imp 244 89
= 1 51
imp 245 246
imp 245 89
s 51
= 1 249
imp 248 250
imp 251 89
imp 247 252
imp 253 89
imp 229 254
imp 255 89
imp 228 256
imp 257 89
imp 258 89
all 259
imp 260 89
all 261
all 262
* 127 5
+ 112 264
* 127 1
+ 17 266
= 265 267
imp 268 89
all 269
imp 270 89
imp 271 89
all 272
imp 273 89
+ 17 264
+ 112 266
= 275 276
imp 277 89
all 278
imp 279 89
imp 280 89
all 281
imp 282 89
imp 274 283
all 284
all 285
all 286
* 127 112
+ 288 17
+ 289 264
= 290 267
imp 291 89
all 292
imp 293 89
imp 294 89
all 295
imp 296 89
all 297
all 298
all 299
= 112 0
imp 301 191
imp 301 89
v n6
* 304 5
+ 231 305
* 304 1
+ 133 307
= 306 308
imp 309 89
all 310
imp 311 89
imp 312 89
all 313
imp 314 89
= 234 5
imp 316 89
all 317
imp 318 89
= 5 0
imp 319 320
imp 319 89
v n7
* 323 5
+ 230 324
* 323 1
+ 112 326
= 325 327
imp 328 89
all 329
imp 330 89
imp 331 89
all 332
imp 333 89
imp 334 89
all 335
imp 336 89
= 5 51
imp 337 338
imp 337 89
= 5 249
imp 340 341
imp 342 89
imp 339 343
imp 344 89
imp 322 345
imp 346 89
imp 321 347
imp 348 89
imp 349 89
imp 315 350
imp 351 89
imp 352 89
all 353
imp 354 89
imp 303 355
imp 356 89
imp 302 357
imp 358 89
imp 359 89
all 360
imp 361 89
all 362
all 363
all 364
+ 249 1
= 366 5
imp 367 89
all 368
imp 369 89
= 59 17
imp 371 89
all 372
imp 373 89
imp 246 89
= 1 5
imp 375 376
imp 374 377
all 378
imp 379 89
imp 370 380
imp 381 89
imp 382 220
all 383
v n11
= 366 385
imp 386 89
all 387
imp 388 89
v n12
= 59 390
imp 391 89
all 392
imp 393 89
= 1 385
imp 375 395
imp 394 396
all 397
imp 398 89
imp 389 399
imp 400 89
* 390 5
+ 385 402
v n10
+ 404 323
* 390 1
+ 405 406
= 403 407
imp 408 89
all 409
imp 410 89
imp 411 89
all 412
imp 413 89
v n9
+ 415 402
v n8
+ 417 304
+ 418 406
= 416 419
imp 420 89
all 421
imp 422 89
imp 423 89
all 424
imp 425 89
* 385 415
* 404 417
+ 427 428
+ 429 402
* 385 417
* 404 415
+ 431 432
+ 433 231
+ 434 406
= 430 435
imp 436 89
all 437
imp 438 89
imp 439 89
all 440
imp 441 89
* 385 1
= 443 304
imp 444 89
all 445
imp 446 89
= 17 0
imp 447 448
imp 447 89
v n13
* 451 5
+ 230 452
* 451 1
+ 417 454
= 453 455
imp 456 89
all 457
imp 458 89
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
= 17 51
imp 465 466
imp 465 89
= 17 249
imp 468 469
imp 470 89
imp 467 471
imp 472 89
imp 450 473
imp 474 89
imp 449 475
imp 476 89
= 443 231
imp 478 89
all 479
imp 480 89
imp 481 320
imp 481 89
+ 323 454
= 453 484
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 491 89
all 492
imp 493 89
imp 494 338
imp 494 89
imp 496 341
imp 497 89
imp 495 498
imp 499 89
imp 483 500
imp 501 89
imp 482 502
imp 503 89
= 443 127
imp 505 89
all 506
imp 507 89
imp 508 191
imp 508 89
+ 304 454
= 453 511
imp 512 89
all 513
imp 514 89
imp 515 89
all 516
imp 517 89
imp 518 89
all 519
imp 520 89
imp 521 246
imp 521 89
imp 523 250
imp 524 89
imp 522 525
imp 526 89
imp 510 527
imp 528 89
imp 509 529
imp 530 89
s 249
* 532 5
+ 17 533
* 532 1
+ 288 535
= 534 536
imp 537 89
all 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 531 543
imp 504 544
imp 477 545
imp 442 546
imp 426 547
imp 414 548
imp 401 549
all 550
all 551
all 552
all 553
all 554
all 555
all 556
all 557
all 558
all 559
all 560
imp 191 227
imp 228 89
imp 562 563
imp 564 89
imp 258 565
all 566
all 567
all 568
+ 127 307
= 306 570
imp 571 89
all 572
imp 573 89
imp 574 89
all 575
imp 576 89
= 234 127
imp 578 89
all 579
imp 580 89
imp 581 320
imp 581 89
+ 304 326
= 325 584
imp 585 89
all 586
imp 587 89
imp 588 89
all 589
imp 590 89
imp 591 89
all 592
imp 593 89
imp 594 338
imp 594 89
imp 596 341
imp 597 89
imp 595 598
imp 599 89
imp 583 600
imp 601 89
imp 582 602
imp 603 89
= 234 112
imp 605 89
all 606
imp 607 89
imp 608 191
imp 608 89
+ 231 326
= 325 611
imp 612 89
all 613
imp 614 89
imp 615 89
all 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 621 246
imp 621 89
imp 623 250
imp 624 89
imp 622 625
imp 626 89
imp 610 627
imp 628 89
imp 609 629
imp 630 89
imp 631 104
imp 604 632
imp 577 633
all 634
all 635
all 636
all 637
all 638
imp 639 89
imp 569 640
imp 641 89
imp 642 89
imp 561 643
imp 644 89
= 366 417
imp 646 89
all 647
imp 648 89
= 59 415
imp 650 89
all 651
imp 652 89
= 1 417
imp 375 654
imp 653 655
all 656
imp 657 89
imp 649 658
imp 659 89
= 323 0
imp 661 448
imp 661 89
* 404 5
+ 415 664
+ 417 17
* 404 1
+ 666 667
= 665 668
imp 669 89
all 670
imp 671 89
imp 672 89
all 673
imp 674 89
* 415 1
= 676 5
imp 677 89
all 678
imp 679 89
imp 680 301
imp 680 89
* 385 5
+ 230 683
+ 112 443
= 684 685
imp 686 89
all 687
imp 688 89
imp 689 89
all 690
imp 691 89
imp 692 89
all 693
imp 694 89
= 112 51
imp 695 696
imp 695 89
= 112 249
imp 698 699
imp 700 89
imp 697 701
imp 702 89
imp 682 703
imp 704 89
imp 681 705
imp 706 89
imp 707 89
imp 675 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 663 713
imp 714 89
imp 662 715
imp 716 89
imp 661 320
+ 323 664
+ 304 17
+ 720 667
= 719 721
imp 722 89
all 723
imp 724 89
imp 725 89
all 726
imp 727 89
imp 680 448
imp 695 466
imp 698 469
imp 731 89
imp 730 732
imp 733 89
imp 682 734
imp 735 89
imp 729 736
imp 737 89
imp 738 89
imp 728 739
imp 740 89
imp 741 89
all 742
imp 743 89
imp 663 744
imp 745 89
imp 718 746
imp 747 89
imp 661 191
* 415 323
* 417 304
+ 750 751
+ 752 664
* 415 304
* 417 323
+ 754 755
+ 756 17
+ 757 667
= 753 758
imp 759 89
all 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 680 320
imp 695 338
imp 698 341
imp 768 89
imp 767 769
imp 770 89
imp 682 771
imp 772 89
imp 766 773
imp 774 89
imp 775 89
imp 765 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 663 781
imp 782 89
imp 749 783
imp 784 89
imp 785 543
imp 748 786
imp 717 787
imp 660 788
imp 645 789
all 790
all 791
all 792
all 793
all 794
all 795
all 796
all 797
s 112
+ 799 1
s 127
* 801 5
s 802
= 800 803
imp 804 89
all 805
imp 806 89
* 1 803
+ 808 112
= 17 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 807 814
imp 815 89
= 169 304
imp 817 89
all 818
imp 819 89
* 168 323
s 821
= 7 822
imp 823 89
all 824
imp 825 89
* 1 822
+ 827 5
= 417 828
imp 829 89
all 830
imp 831 89
imp 832 89
imp 826 833
imp 834 89
* 168 112
s 836
= 7 837
imp 838 89
all 839
imp 840 89
* 1 837
+ 842 5
= 127 843
imp 844 89
all 845
imp 846 89
imp 847 89
imp 841 848
imp 849 89
imp 835 850
imp 820 851
all 852
all 853
imp 854 89
imp 816 855
imp 856 89
imp 857 89
all 858
imp 859 89
imp 860 89
all 861
imp 862 89
all 863
all 864
all 865
all 866
= 366 17
imp 868 89
all 869
imp 870 89
= 59 112
imp 872 89
all 873
imp 874 89
= 1 17
imp 375 876
imp 875 877
all 878
imp 879 89
imp 871 880
imp 881 89
imp 341 89
imp 320 191
imp 320 89
+ 0 264
+ 51 17
+ 887 266
= 886 888
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
= 223 5
imp 896 89
all 897
imp 898 89
imp 899 320
imp 899 89
+ 112 234
= 233 902
imp 903 89
all 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
imp 912 338
imp 912 89
imp 914 341
imp 915 89
imp 913 916
imp 917 89
imp 901 918
imp 919 89
imp 900 920
imp 921 89
imp 922 89
imp 895 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 885 928
imp 929 89
imp 884 930
imp 931 89
s 532
s 933
s 934
s 935
s 936
= 937 0
= 51 5
imp 938 939
= 216 937
imp 941 89
all 942
imp 943 89
= 366 937
imp 945 89
all 946
imp 947 89
* 937 1
+ 949 51
= 950 17
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
imp 944 957
imp 958 89
imp 940 959
imp 960 89
imp 961 89
= 934 5
imp 938 963
+ 935 1
= 965 937
imp 966 89
all 967
imp 968 89
+ 949 934
= 970 17
imp 971 89
all 972
imp 973 89
imp 974 89
imp 969 975
imp 976 89
imp 944 977
imp 978 89
imp 964 979
imp 980 89
imp 962 981
imp 982 246
imp 982 89
imp 984 250
imp 985 89
imp 983 986
imp 987 89
imp 932 988
imp 883 989
imp 882 990
all 991
all 992
+ 249 264
+ 0 17
+ 995 266
= 994 996
imp 997 89
all 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 1003 923
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 885 1008
imp 1009 89
imp 884 1010
imp 1011 89
= 936 5
imp 938 1013
+ 937 1
= 1015 937
imp 1016 89
all 1017
imp 1018 89
+ 949 936
= 1020 17
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
imp 1019 1025
imp 1026 89
imp 944 1027
imp 1028 89
imp 1014 1029
imp 1030 89
imp 962 1031
imp 1032 246
imp 1032 89
imp 1034 250
imp 1035 89
imp 1033 1036
imp 1037 89
imp 1012 1038
imp 883 1039
imp 882 1040
all 1041
all 1042
+ 249 17
+ 1044 266
= 886 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 923
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 885 1057
imp 1058 89
imp 884 1059
imp 1060 89
= 532 5
imp 938 1062
+ 933 1
= 1064 937
imp 1065 89
all 1066
imp 1067 89
+ 949 532
= 1069 17
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
imp 944 1076
imp 1077 89
imp 1063 1078
imp 1079 89
imp 962 1080
imp 1081 246
imp 1081 89
imp 1083 250
imp 1084 89
imp 1082 1085
imp 1086 89
imp 1061 1087
imp 883 1088
imp 882 1089
all 1090
all 1091
imp 250 89
imp 1093 89
imp 382 1094
imp 1095 89
imp 835 1096
imp 820 1097
all 1098
all 1099
* 51 5
s 1101
= 366 1102
imp 1103 89
all 1104
imp 1105 89
* 1 1102
+ 1107 51
= 17 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1106 1113
imp 1114 89
s 231
+ 1116 1
s 304
* 1118 5
s 1119
= 1117 1120
imp 1121 89
all 1122
imp 1123 89
* 1 1120
+ 1125 231
= 17 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 1124 1131
imp 1132 89
= 7 323
imp 1134 89
all 1135
imp 1136 89
* 799 127
s 1138
= 169 1139
imp 1140 89
all 1141
imp 1142 89
* 1 1139
+ 1144 17
= 231 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1143 1150
imp 1151 89
* 799 404
s 1153
= 7 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 5
= 385 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
s 69
+ 1168 1
s 799
* 1170 127
s 1171
= 1169 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 69
= 231 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1167 1186
imp 1187 89
imp 1188 89
imp 1152 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1137 1197
all 1198
imp 1199 89
imp 1133 1200
imp 1201 89
imp 1202 89
imp 1115 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
+ 801 1
= 1212 1120
imp 1213 89
all 1214
imp 1215 89
+ 1125 127
= 17 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
imp 1216 1222
imp 1223 89
* 801 385
s 1225
= 7 1226
imp 1227 89
all 1228
imp 1229 89
* 1 1226
+ 1231 5
= 390 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1230 1237
imp 1238 89
imp 191 320
+ 0 148
+ 887 223
= 1241 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
= 70 5
imp 1250 89
all 1251
imp 1252 89
imp 1253 448
imp 1253 89
+ 230 264
= 1256 276
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 466
imp 1266 89
imp 1268 469
imp 1269 89
imp 1267 1270
imp 1271 89
imp 1255 1272
imp 1273 89
imp 1254 1274
imp 1275 89
imp 1276 89
imp 1249 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 192 1282
imp 1283 89
imp 1240 1284
imp 1285 89
imp 1286 89
imp 1239 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 1186
imp 1293 89
imp 1294 89
imp 1152 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1137 1303
all 1304
imp 1305 89
imp 1224 1306
imp 1307 89
imp 1308 89
imp 1115 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
= 51 17
imp 938 1318
= 950 112
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 948 1324
imp 1325 89
imp 944 1326
imp 1327 89
imp 1319 1328
imp 1329 89
imp 1330 89
= 934 17
imp 938 1332
= 970 112
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 969 1338
imp 1339 89
imp 944 1340
imp 1341 89
imp 1333 1342
imp 1343 89
imp 1331 1344
imp 1345 246
imp 1345 89
imp 1347 250
imp 1348 89
imp 1346 1349
imp 1350 89
+ 112 533
+ 17 535
= 1352 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1351 1360
imp 1317 1361
imp 1211 1362
imp 1100 1363
all 1364
all 1365
all 1366
all 1367
all 1368
all 1369
+ 249 148
+ 995 223
= 1371 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 1277
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 192 1384
imp 1385 89
imp 1240 1386
imp 1387 89
imp 1388 89
imp 1239 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 1186
imp 1395 89
imp 1396 89
imp 1152 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1137 1405
all 1406
imp 1407 89
imp 1224 1408
imp 1409 89
imp 1410 89
imp 1115 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
= 936 17
imp 938 1420
= 1020 112
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1019 1426
imp 1427 89
imp 944 1428
imp 1429 89
imp 1421 1430
imp 1431 89
imp 1331 1432
imp 1433 246
imp 1433 89
imp 1435 250
imp 1436 89
imp 1434 1437
imp 1438 89
imp 1439 1360
imp 1419 1440
imp 1211 1441
imp 1100 1442
all 1443
all 1444
all 1445
all 1446
all 1447
all 1448
+ 1044 223
= 1241 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 1277
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 192 1462
imp 1463 89
imp 1240 1464
imp 1465 89
imp 1466 89
imp 1239 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 1186
imp 1473 89
imp 1474 89
imp 1152 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1137 1483
all 1484
imp 1485 89
imp 1224 1486
imp 1487 89
imp 1488 89
imp 1115 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
= 532 17
imp 938 1498
= 1069 112
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1068 1504
imp 1505 89
imp 944 1506
imp 1507 89
imp 1499 1508
imp 1509 89
imp 1331 1510
imp 1511 246
imp 1511 89
imp 1513 250
imp 1514 89
imp 1512 1515
imp 1516 89
imp 1517 1360
imp 1497 1518
imp 1211 1519
imp 1100 1520
all 1521
all 1522
all 1523
all 1524
all 1525
all 1526
imp 1527 89
imp 1449 1528
imp 1529 89
imp 1530 89
imp 1370 1531
imp 1532 89
imp 1533 89
imp 1092 1534
imp 1535 89
imp 1536 89
imp 1043 1537
imp 1538 89
imp 1539 89
imp 993 1540
imp 1541 89
imp 1542 89
imp 867 1543
imp 1544 89
= 366 304
imp 1546 89
all 1547
imp 1548 89
= 59 323
imp 1550 89
all 1551
imp 1552 89
= 1 304
imp 375 1554
imp 1553 1555
all 1556
imp 1557 89
imp 1549 1558
imp 1559 89
= 231 249
imp 1561 89
= 231 0
imp 1563 448
imp 1563 89
* 417 5
+ 323 1566
* 417 1
+ 720 1568
= 1567 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
= 326 5
imp 1577 89
all 1578
imp 1579 89
imp 1580 301
imp 1580 89
* 415 5
+ 230 1583
+ 112 676
= 1584 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 696
imp 1595 89
imp 1597 699
imp 1598 89
imp 1596 1599
imp 1600 89
imp 1582 1601
imp 1602 89
imp 1581 1603
imp 1604 89
imp 1605 89
imp 1576 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1565 1611
imp 1612 89
imp 1564 1613
imp 1614 89
imp 1563 320
+ 304 1566
+ 323 17
+ 1618 1568
= 1617 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1580 448
imp 1595 466
imp 1597 469
imp 1629 89
imp 1628 1630
imp 1631 89
imp 1582 1632
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1636 89
imp 1626 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1565 1642
imp 1643 89
imp 1616 1644
imp 1645 89
= 51 231
imp 938 1647
= 950 304
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 948 1653
imp 1654 89
imp 944 1655
imp 1656 89
imp 1648 1657
imp 1658 89
imp 1659 89
= 934 231
imp 938 1661
= 970 304
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 969 1667
imp 1668 89
imp 944 1669
imp 1670 89
imp 1662 1671
imp 1672 89
imp 1660 1673
imp 1674 246
imp 1674 89
imp 1676 250
imp 1677 89
imp 1675 1678
imp 1679 89
* 17 127
+ 1681 535
= 1352 1682
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1680 1689
imp 1646 1690
imp 1615 1691
imp 1562 1692
imp 1560 1693
imp 645 1694
imp 1545 1695
all 1696
all 1697
all 1698
all 1699
all 1700
all 1701
= 7 0
imp 1703 89
all 1704
imp 1705 89
* 801 323
s 1707
= 7 1708
imp 1709 89
all 1710
imp 1711 89
* 1 1708
+ 1713 5
= 417 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1712 1719
imp 1720 89
+ 390 148
+ 385 17
+ 1723 223
= 1722 1724
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 1277
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 192 1736
imp 1737 89
imp 1240 1738
imp 1739 89
imp 1740 89
imp 1721 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 1186
imp 1747 89
imp 1748 89
imp 1152 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1706 1757
all 1758
imp 1759 89
imp 1115 1760
imp 1761 89
imp 1762 89
imp 1115 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
all 1771
all 1772
all 1773
all 1774
= 216 6
imp 1776 89
all 1777
imp 1778 89
all 1779
= 7 799
imp 1781 89
all 1782
imp 1783 89
* 799 1
+ 1785 5
= 1786 17
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1784 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
all 1796
all 1797
* 837 1
+ 1799 5
= 1800 127
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 841 1805
imp 1806 89
imp 1807 850
all 1808
all 1809
all 1810
all 1811
imp 850 89
all 1813
imp 1814 89
all 1815
all 1816
all 1817
= 216 17
imp 1819 89
all 1820
imp 1821 89
= 216 69
imp 1823 89
all 1824
imp 1825 89
imp 220 1826
imp 1822 1827
all 1828
all 1829
= 223 69
imp 1831 89
all 1832
imp 1833 89
imp 227 1834
all 1835
all 1836
all 1837
imp 173 108
all 1839
all 1840
= 25 69
imp 1842 89
all 1843
imp 1844 89
imp 220 1845
all 1846
all 1847
= 8 112
imp 1849 89
all 1850
imp 1851 89
imp 1852 374
imp 220 1853
all 1854
imp 121 89
imp 1855 1856
imp 1857 89
imp 1858 89
imp 220 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
all 1864
all 1865
* 5 5
* 5 1867
s 1868
= 58 1869
imp 1870 89
all 1871
imp 1872 89
imp 220 1873
all 1874
* 112 17
* 1876 59
* 148 70
= 1877 1878
all 1879
all 1880
all 1881
all 1882
= 216 127
imp 1884 89
all 1885
imp 1886 89
= 8 127
imp 1888 89
all 1889
imp 1890 89
= 59 231
imp 1892 89
all 1893
imp 1894 89
imp 1891 1895
imp 220 1896
all 1897
= 25 112
imp 1899 89
all 1900
imp 1901 89
= 7 17
imp 1903 89
all 1904
imp 1905 89
* 168 231
s 1907
* 1908 5
* 799 231
s 1910
* 1911 1
s 1912
= 1909 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1906 1920
imp 1902 1921
imp 1898 1922
imp 1887 1923
all 1924
all 1925
all 1926
all 1927
s 70
* 5 1929
+ 1930 1
* 17 1931
s 1932
* 1168 1929
= 1933 1934
all 1935
all 1936
all 1937
imp 204 875
imp 220 1939
all 1940
= 7 112
imp 1942 89
all 1943
imp 1944 89
* 6 127
s 1946
* 1947 1
* 1139 17
s 1949
= 1948 1950
imp 1951 89
all 1952
imp 1953 89
imp 1945 1954
all 1955
imp 1956 89
all 1957
imp 1958 89
imp 1941 1959
imp 1822 1960
all 1961
all 1962
s 1785
+ 1876 5
* 1964 1965
+ 17 1966
* 1 1965
+ 1968 17
* 1969 799
+ 1970 5
= 1967 1971
all 1972
all 1973
all 1974
all 1975
* 1139 1
= 1977 5
imp 1978 89
all 1979
imp 1980 89
+ 231 5
= 1982 1145
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1143 1987
imp 1988 89
imp 1981 1989
imp 1152 1990
all 1991
all 1992
all 1993
all 1994
all 1995
= 216 112
imp 1997 89
all 1998
imp 1999 89
= 59 127
imp 2001 89
all 2002
imp 2003 89
imp 1852 2004
imp 220 2005
all 2006
= 5 1145
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 1143 2012
imp 2013 89
= 169 231
imp 2015 89
all 2016
imp 2017 89
* 168 304
s 2019
= 7 2020
imp 2021 89
all 2022
imp 2023 89
* 1 2020
+ 2025 5
= 323 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2024 2031
imp 2032 89
= 112 2026
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2024 2038
imp 2039 89
imp 2033 2040
imp 2018 2041
all 2042
all 2043
imp 2044 89
imp 2014 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 1852 2050
imp 2007 2051
imp 2000 2052
all 2053
all 2054
all 2055
all 2056
imp 850 1891
all 2058
all 2059
all 2060
all 2061
imp 200 1906
all 2063
all 2064
= 1212 1116
imp 2066 89
all 2067
imp 2068 89
+ 802 112
= 2070 231
* 801 1
+ 2072 17
= 2073 231
imp 2074 204
imp 2071 2075
imp 2069 2076
all 2077
all 2078
all 2079
all 2080
all 2081
all 2082
= 169 799
imp 2084 89
all 2085
imp 2086 89
+ 1785 17
= 2088 127
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2087 2093
imp 2094 89
= 1786 127
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 1784 2100
imp 2101 89
imp 2102 104
imp 2095 2103
all 2104
all 2105
all 2106
all 2107
imp 850 1807
all 2109
all 2110
all 2111
all 2112
= 7 1139
imp 2114 89
all 2115
imp 2116 89
+ 1144 5
= 231 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2117 2123
imp 2124 89
imp 2125 104
imp 1152 2126
all 2127
all 2128
all 2129
all 2130
all 2131
= 128 5
imp 2133 89
all 2134
imp 2135 89
* 168 127
s 2137
= 7 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 5
= 112 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
imp 2033 2151
imp 2018 2152
all 2153
all 2154
imp 2155 89
all 2156
imp 2157 89
imp 2136 2158
imp 1855 2159
imp 220 2160
all 2161
all 2162
all 2163
all 2164
* 1116 5
s 2166
= 1212 2167
imp 2168 89
all 2169
imp 2170 89
* 1 2167
+ 2172 127
= 17 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2171 2178
imp 2179 89
= 7 304
imp 2181 89
all 2182
imp 2183 89
* 801 404
s 2185
= 7 2186
imp 2187 89
all 2188
imp 2189 89
* 1 2186
+ 2191 5
= 385 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 2190 2197
imp 2198 89
v n15
+ 2200 148
v n14
+ 2202 17
+ 2203 223
= 2201 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 1277
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 192 2216
imp 2217 89
imp 1240 2218
imp 2219 89
imp 2220 89
imp 2199 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 1186
imp 2227 89
imp 2228 89
imp 1152 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2184 2237
all 2238
imp 2239 89
imp 2180 2240
imp 2241 89
imp 2242 89
imp 1115 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
* 801 231
s 2252
= 7 2253
imp 2254 89
all 2255
imp 2256 89
* 1 2253
+ 2258 5
= 304 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2257 2264
imp 2265 89
+ 404 148
+ 415 17
+ 2268 223
= 2267 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 1277
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 192 2281
imp 2282 89
imp 1240 2283
imp 2284 89
imp 2285 89
imp 2266 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
s 288
+ 2292 1
s 1116
* 2294 5
s 2295
= 2293 2296
imp 2297 89
all 2298
imp 2299 89
* 1 2296
+ 2301 288
= 17 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2300 2307
imp 2308 89
= 7 1118
imp 2310 89
all 2311
imp 2312 89
imp 2313 2237
all 2314
imp 2315 89
imp 2309 2316
imp 2317 89
imp 2318 89
imp 1115 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2291 2327
imp 2251 2328
all 2329
all 2330
all 2331
all 2332
all 2333
all 2334
all 2335
= 7 231
imp 2337 89
all 2338
imp 2339 89
* 801 415
s 2341
= 7 2342
imp 2343 89
all 2344
imp 2345 89
* 1 2342
+ 2347 5
= 404 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2346 2353
imp 2354 89
+ 2202 148
+ 451 17
+ 2357 223
= 2356 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 1277
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 192 2370
imp 2371 89
imp 1240 2372
imp 2373 89
imp 2374 89
imp 2355 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 1186
imp 2381 89
imp 2382 89
imp 1152 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2340 2391
all 2392
imp 2393 89
imp 816 2394
imp 2395 89
imp 2396 89
imp 1115 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
all 2408
all 2409
all 2410
all 2411
all 2412
+ 127 232
= 2414 902
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
+ 112 232
+ 17 234
= 2422 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
= 2414 2423
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2430 2437
imp 2421 2438
all 2439
all 2440
all 2441
all 2442
+ 146 232
+ 1876 234
= 2444 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2421 2452
all 2453
all 2454
all 2455
all 2456
imp 835 382
imp 820 2458
all 2459
all 2460
v n18
+ 2462 148
v n17
+ 2464 17
+ 2465 223
= 2463 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 1277
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 192 2478
imp 2479 89
imp 1240 2480
imp 2481 89
imp 2482 89
imp 1239 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 1186
imp 2489 89
imp 2490 89
imp 1152 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 1137 2499
all 2500
imp 2501 89
imp 1133 2502
imp 2503 89
imp 2504 89
imp 1115 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
v n16
+ 2514 148
+ 2200 17
+ 2516 223
= 2515 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 1277
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 192 2529
imp 2530 89
imp 1240 2531
imp 2532 89
imp 2533 89
imp 1239 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 1186
imp 2540 89
imp 2541 89
imp 1152 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 1137 2550
all 2551
imp 2552 89
imp 1224 2553
imp 2554 89
imp 2555 89
imp 1115 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
= 800 1120
imp 2565 89
all 2566
imp 2567 89
+ 1125 112
= 17 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2568 2574
imp 2575 89
* 2462 2514
* 2464 2200
+ 2577 2578
+ 2579 148
* 2462 2200
* 2464 2514
+ 2581 2582
+ 2583 17
+ 2584 223
= 2580 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 1277
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 192 2597
imp 2598 89
imp 1240 2599
imp 2600 89
imp 2601 89
imp 1239 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 1186
imp 2608 89
imp 2609 89
imp 1152 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 1137 2618
all 2619
imp 2620 89
imp 2576 2621
imp 2622 89
imp 2623 89
imp 1115 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 543
imp 2564 2633
imp 2513 2634
imp 2461 2635
all 2636
all 2637
all 2638
all 2639
all 2640
all 2641
all 2642
all 2643
all 2644
all 2645
= 169 323
imp 2647 89
all 2648
imp 2649 89
* 168 417
s 2651
= 7 2652
imp 2653 89
all 2654
imp 2655 89
* 1 2652
+ 2657 5
= 415 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2656 2663
imp 2664 89
imp 2665 1096
imp 2650 2666
all 2667
all 2668
+ 1118 1
s 323
* 2671 5
s 2672
= 2670 2673
imp 2674 89
all 2675
imp 2676 89
* 1 2673
+ 2678 304
= 17 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2677 2684
imp 2685 89
= 7 417
imp 2687 89
all 2688
imp 2689 89
* 799 385
s 2691
= 7 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 5
= 390 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
imp 2705 1186
imp 2706 89
imp 2707 89
imp 1152 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2690 2716
all 2717
imp 2718 89
imp 2686 2719
imp 2720 89
imp 2721 89
imp 1115 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
= 1117 2673
imp 2731 89
all 2732
imp 2733 89
+ 2678 231
= 17 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2734 2740
imp 2741 89
* 801 390
s 2743
= 7 2744
imp 2745 89
all 2746
imp 2747 89
* 1 2744
+ 2749 5
= 451 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2748 2755
imp 2756 89
+ 2464 148
+ 2514 17
+ 2759 223
= 2758 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 1277
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 192 2772
imp 2773 89
imp 1240 2774
imp 2775 89
imp 2776 89
imp 2757 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 1186
imp 2783 89
imp 2784 89
imp 1152 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2690 2793
all 2794
imp 2795 89
imp 2742 2796
imp 2797 89
imp 2798 89
imp 1115 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
= 1212 2673
imp 2808 89
all 2809
imp 2810 89
+ 2678 127
= 17 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2811 2817
imp 2818 89
= 2515 2466
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 1277
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 192 2831
imp 2832 89
imp 1240 2833
imp 2834 89
imp 2835 89
imp 2757 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 1186
imp 2842 89
imp 2843 89
imp 1152 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2690 2852
all 2853
imp 2854 89
imp 2819 2855
imp 2856 89
imp 2857 89
imp 1115 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
= 51 112
imp 938 2867
= 950 127
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 948 2873
imp 2874 89
imp 944 2875
imp 2876 89
imp 2868 2877
imp 2878 89
imp 2879 89
= 934 112
imp 938 2881
= 970 127
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 969 2887
imp 2888 89
imp 944 2889
imp 2890 89
imp 2882 2891
imp 2892 89
imp 2880 2893
imp 2894 246
imp 2894 89
imp 2896 250
imp 2897 89
imp 2895 2898
imp 2899 89
imp 2900 1689
imp 2866 2901
imp 2807 2902
imp 2730 2903
imp 2669 2904
imp 2646 2905
imp 1545 2906
all 2907
all 2908
all 2909
all 2910
all 2911
all 2912
all 2913
all 2914
all 2915
all 1694
all 2917
all 2918
all 2919
all 2920
all 2921
all 2905
all 2923
all 2924
all 2925
all 2926
all 2927
all 2928
all 2929
all 2930
imp 2931 89
imp 2922 2932
imp 2933 89
hyp
mp 867 2935 2935
intro 2936
intro 2937
mp 1544 2935 2938
intro 2939
dne 2940
mp 867 2935 2941
= 366 323
imp 2943 89
all 2944
imp 2945 89
= 59 417
imp 2947 89
all 2948
imp 2949 89
= 1 323
imp 375 2951
imp 2950 2952
all 2953
imp 2954 89
imp 2946 2955
imp 2956 89
= 304 249
imp 2958 89
= 304 0
imp 2960 301
imp 2960 89
+ 417 1583
+ 1618 676
= 2963 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
= 1568 5
imp 2972 89
all 2973
imp 2974 89
= 127 0
imp 2975 2976
imp 2975 89
+ 230 664
+ 112 667
= 2979 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
= 127 51
imp 2990 2991
imp 2990 89
= 127 249
imp 2993 2994
imp 2995 89
imp 2992 2996
imp 2997 89
imp 2978 2998
imp 2999 89
imp 2977 3000
imp 3001 89
imp 3002 89
imp 2971 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 2962 3008
imp 3009 89
imp 2961 3010
imp 3011 89
imp 2960 448
+ 323 1583
+ 666 676
= 3014 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 2975 301
imp 2990 696
imp 2993 699
imp 3025 89
imp 3024 3026
imp 3027 89
imp 2978 3028
imp 3029 89
imp 3023 3030
imp 3031 89
imp 3032 89
imp 3022 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 2962 3038
imp 3039 89
imp 3013 3040
imp 3041 89
= 51 304
imp 938 3043
= 950 323
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 948 3049
imp 3050 89
imp 944 3051
imp 3052 89
imp 3044 3053
imp 3054 89
imp 3055 89
= 934 304
imp 938 3057
= 970 323
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 969 3063
imp 3064 89
imp 944 3065
imp 3066 89
imp 3058 3067
imp 3068 89
imp 3056 3069
imp 3070 246
imp 3070 89
imp 3072 250
imp 3073 89
imp 3071 3074
imp 3075 89
+ 127 533
* 17 231
+ 3078 535
= 3077 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3076 3086
imp 3042 3087
imp 3012 3088
imp 2959 3089
imp 2957 3090
imp 645 3091
imp 1545 3092
= 323 249
imp 3094 89
imp 661 2976
imp 680 1563
= 231 51
imp 695 3098
imp 698 1561
imp 3100 89
imp 3099 3101
imp 3102 89
imp 682 3103
imp 3104 89
imp 3097 3105
imp 3106 89
imp 3107 89
imp 675 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 663 3113
imp 3114 89
imp 3096 3115
imp 3116 89
+ 417 664
+ 2268 667
= 3118 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 739
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 663 3131
imp 3132 89
imp 718 3133
imp 3134 89
= 51 323
imp 938 3136
= 950 417
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 948 3142
imp 3143 89
imp 944 3144
imp 3145 89
imp 3137 3146
imp 3147 89
imp 3148 89
= 934 323
imp 938 3150
= 970 417
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 969 3156
imp 3157 89
imp 944 3158
imp 3159 89
imp 3151 3160
imp 3161 89
imp 3149 3162
imp 3163 246
imp 3163 89
imp 3165 250
imp 3166 89
imp 3164 3167
imp 3168 89
* 17 304
+ 3170 535
= 1352 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3169 3178
imp 3135 3179
imp 3117 3180
imp 3095 3181
imp 660 3182
imp 645 3183
imp 1545 3184
all 3185
= 366 415
imp 3187 89
all 3188
imp 3189 89
= 59 404
imp 3191 89
all 3192
imp 3193 89
= 1 415
imp 375 3195
imp 3194 3196
all 3197
imp 3198 89
imp 3190 3199
imp 3200 89
= 417 249
imp 3202 89
= 417 0
imp 3204 448
imp 3204 89
+ 404 683
+ 2268 443
= 3207 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
= 667 5
imp 3216 89
all 3217
imp 3218 89
imp 3219 301
imp 3219 89
+ 230 402
+ 112 406
= 3222 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 696
imp 3233 89
imp 3235 699
imp 3236 89
imp 3234 3237
imp 3238 89
imp 3221 3239
imp 3240 89
imp 3220 3241
imp 3242 89
imp 3243 89
imp 3215 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3206 3249
imp 3250 89
imp 3205 3251
imp 3252 89
imp 3204 320
+ 415 683
+ 404 17
+ 3256 443
= 3255 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3219 448
imp 3233 466
imp 3235 469
imp 3267 89
imp 3266 3268
imp 3269 89
imp 3221 3270
imp 3271 89
imp 3265 3272
imp 3273 89
imp 3274 89
imp 3264 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3206 3280
imp 3281 89
imp 3254 3282
imp 3283 89
= 51 417
imp 938 3285
= 950 415
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 948 3291
imp 3292 89
imp 944 3293
imp 3294 89
imp 3286 3295
imp 3296 89
imp 3297 89
= 934 417
imp 938 3299
= 970 415
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 969 3305
imp 3306 89
imp 944 3307
imp 3308 89
imp 3300 3309
imp 3310 89
imp 3298 3311
imp 3312 246
imp 3312 89
imp 3314 250
imp 3315 89
imp 3313 3316
imp 3317 89
imp 3318 1689
imp 3284 3319
imp 3253 3320
imp 3203 3321
imp 3201 3322
imp 645 3323
imp 1545 3324
all 3325
all 3326
= 366 404
imp 3328 89
all 3329
imp 3330 89
= 59 385
imp 3332 89
all 3333
imp 3334 89
= 1 404
imp 375 3336
imp 3335 3337
all 3338
imp 3339 89
imp 3331 3340
imp 3341 89
= 415 249
imp 3343 89
= 415 0
imp 3345 448
imp 3345 89
+ 720 406
= 403 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
= 443 5
imp 3356 89
all 3357
imp 3358 89
imp 3359 301
imp 3359 89
+ 112 454
= 453 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 696
imp 3372 89
imp 3374 699
imp 3375 89
imp 3373 3376
imp 3377 89
imp 3361 3378
imp 3379 89
imp 3360 3380
imp 3381 89
imp 3382 89
imp 3355 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3347 3388
imp 3389 89
imp 3346 3390
imp 3391 89
imp 3345 320
+ 304 402
+ 1723 406
= 3394 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3359 448
imp 3372 466
imp 3374 469
imp 3405 89
imp 3404 3406
imp 3407 89
imp 3361 3408
imp 3409 89
imp 3403 3410
imp 3411 89
imp 3412 89
imp 3402 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3347 3418
imp 3419 89
imp 3393 3420
imp 3421 89
= 51 415
imp 938 3423
= 950 404
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 948 3429
imp 3430 89
imp 944 3431
imp 3432 89
imp 3424 3433
imp 3434 89
imp 3435 89
= 934 415
imp 938 3437
= 970 404
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 969 3443
imp 3444 89
imp 944 3445
imp 3446 89
imp 3438 3447
imp 3448 89
imp 3436 3449
imp 3450 246
imp 3450 89
imp 3452 250
imp 3453 89
imp 3451 3454
imp 3455 89
imp 3456 1689
imp 3422 3457
imp 3392 3458
imp 3344 3459
imp 3342 3460
imp 645 3461
imp 1545 3462
all 3463
all 3464
all 3465
= 404 249
imp 3467 89
= 404 0
imp 3469 448
imp 3469 89
+ 323 452
+ 720 454
= 3472 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
= 406 5
imp 3481 89
all 3482
imp 3483 89
imp 3484 301
imp 3484 89
* 2202 5
+ 230 3487
* 2202 1
+ 112 3489
= 3488 3490
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 696
imp 3500 89
imp 3502 699
imp 3503 89
imp 3501 3504
imp 3505 89
imp 3486 3506
imp 3507 89
imp 3485 3508
imp 3509 89
imp 3510 89
imp 3480 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3471 3516
imp 3517 89
imp 3470 3518
imp 3519 89
imp 3469 320
+ 304 452
+ 1618 454
= 3522 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3484 448
imp 3500 466
imp 3502 469
imp 3533 89
imp 3532 3534
imp 3535 89
imp 3486 3536
imp 3537 89
imp 3531 3538
imp 3539 89
imp 3540 89
imp 3530 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3471 3546
imp 3547 89
imp 3521 3548
imp 3549 89
= 51 404
imp 938 3551
= 950 385
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 948 3557
imp 3558 89
imp 944 3559
imp 3560 89
imp 3552 3561
imp 3562 89
imp 3563 89
= 934 404
imp 938 3565
= 970 385
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
imp 969 3571
imp 3572 89
imp 944 3573
imp 3574 89
imp 3566 3575
imp 3576 89
imp 3564 3577
imp 3578 246
imp 3578 89
imp 3580 250
imp 3581 89
imp 3579 3582
imp 3583 89
imp 3584 1689
imp 3550 3585
imp 3520 3586
imp 3468 3587
imp 401 3588
imp 645 3589
imp 1545 3590
all 3591
all 3592
all 3593
all 3594
spec 1701 231 2935
spec 3595 127 3596
spec 3466 112 3597
spec 3327 17 3598
spec 3186 5 3599
spec 3093 1 3600
mp 1545 3601 2935
mp 645 3602 2935
mp 1560 3603 2935
mp 1562 3604 2935
mp 1615 3605 2935
mp 1646 3606 2935
mp 1680 3607 2935
intro 3608
intro 3609
intro 3610
intro 3611
intro 3612
gen 3613
gen 3614
gen 3615
gen 3616
gen 3617
gen 3618
mp 2922 2935 3619
= 169 417
imp 3621 89
all 3622
imp 3623 89
* 168 415
s 3625
= 7 3626
imp 3627 89
all 3628
imp 3629 89
* 1 3626
+ 3631 5
= 404 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3630 3637
imp 3638 89
imp 3639 1096
imp 3624 3640
all 3641
all 3642
+ 2671 1
s 417
* 3645 5
s 3646
= 3644 3647
imp 3648 89
all 3649
imp 3650 89
* 1 3647
+ 3652 323
= 17 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
imp 3651 3658
imp 3659 89
= 7 415
imp 3661 89
all 3662
imp 3663 89
* 799 390
s 3665
= 7 3666
imp 3667 89
all 3668
imp 3669 89
* 1 3666
+ 3671 5
= 451 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 3670 3677
imp 3678 89
imp 3679 1186
imp 3680 89
imp 3681 89
imp 1152 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3664 3690
all 3691
imp 3692 89
imp 3660 3693
imp 3694 89
imp 3695 89
imp 1115 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
= 2670 3647
imp 3705 89
all 3706
imp 3707 89
+ 3652 304
= 17 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 3708 3714
imp 3715 89
* 801 451
s 3717
= 7 3718
imp 3719 89
all 3720
imp 3721 89
* 1 3718
+ 3723 5
= 2202 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3722 3729
imp 3730 89
imp 3731 2483
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 1186
imp 3737 89
imp 3738 89
imp 1152 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3664 3747
all 3748
imp 3749 89
imp 3716 3750
imp 3751 89
imp 3752 89
imp 1115 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
= 1117 3647
imp 3762 89
all 3763
imp 3764 89
+ 3652 231
= 17 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3765 3771
imp 3772 89
+ 2462 17
+ 3774 223
= 2758 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 1277
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 192 3787
imp 3788 89
imp 1240 3789
imp 3790 89
imp 3791 89
imp 3731 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 1186
imp 3798 89
imp 3799 89
imp 1152 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3664 3808
all 3809
imp 3810 89
imp 3773 3811
imp 3812 89
imp 3813 89
imp 1115 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
= 51 127
imp 938 3823
= 950 231
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
imp 948 3829
imp 3830 89
imp 944 3831
imp 3832 89
imp 3824 3833
imp 3834 89
imp 3835 89
= 934 127
imp 938 3837
= 970 231
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 969 3843
imp 3844 89
imp 944 3845
imp 3846 89
imp 3838 3847
imp 3848 89
imp 3836 3849
imp 3850 246
imp 3850 89
imp 3852 250
imp 3853 89
imp 3851 3854
imp 3855 89
imp 3856 3086
imp 3822 3857
imp 3761 3858
imp 3704 3859
imp 3643 3860
imp 2646 3861
imp 1545 3862
= 169 415
imp 3864 89
all 3865
imp 3866 89
* 168 404
s 3868
= 7 3869
imp 3870 89
all 3871
imp 3872 89
* 1 3869
+ 3874 5
= 385 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3873 3880
imp 3881 89
imp 3882 1096
imp 3867 3883
all 3884
all 3885
+ 3645 1
s 415
* 3888 5
s 3889
= 3887 3890
imp 3891 89
all 3892
imp 3893 89
* 1 3890
+ 3895 417
= 17 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 3894 3901
imp 3902 89
= 7 404
imp 3904 89
all 3905
imp 3906 89
* 799 451
s 3908
= 7 3909
imp 3910 89
all 3911
imp 3912 89
* 1 3909
+ 3914 5
= 2202 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3913 3920
imp 3921 89
imp 3922 1186
imp 3923 89
imp 3924 89
imp 1152 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3907 3933
all 3934
imp 3935 89
imp 3903 3936
imp 3937 89
imp 3938 89
imp 1115 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
= 3644 3890
imp 3948 89
all 3949
imp 3950 89
+ 3895 323
= 17 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3951 3957
imp 3958 89
* 801 2202
s 3960
= 7 3961
imp 3962 89
all 3963
imp 3964 89
* 1 3961
+ 3966 5
= 2200 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3965 3972
imp 3973 89
v n19
+ 3975 148
= 3976 3775
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 1277
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 192 3988
imp 3989 89
imp 1240 3990
imp 3991 89
imp 3992 89
imp 3974 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 1186
imp 3999 89
imp 4000 89
imp 1152 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 3907 4009
all 4010
imp 4011 89
imp 3959 4012
imp 4013 89
imp 4014 89
imp 1115 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
= 1212 3890
imp 4024 89
all 4025
imp 4026 89
+ 3895 127
= 17 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4027 4033
imp 4034 89
+ 3975 17
+ 4036 223
= 2463 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 1277
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 192 4049
imp 4050 89
imp 1240 4051
imp 4052 89
imp 4053 89
imp 3974 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 1186
imp 4060 89
imp 4061 89
imp 1152 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 3907 4070
all 4071
imp 4072 89
imp 4035 4073
imp 4074 89
imp 4075 89
imp 1115 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 1680 3178
imp 4084 4085
imp 4023 4086
imp 3947 4087
imp 3886 4088
imp 2646 4089
imp 1545 4090
all 4091
= 169 404
imp 4093 89
all 4094
imp 4095 89
* 168 385
s 4097
= 7 4098
imp 4099 89
all 4100
imp 4101 89
* 1 4098
+ 4103 5
= 390 4104
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 4102 4109
imp 4110 89
imp 4111 1096
imp 4096 4112
all 4113
all 4114
+ 3888 1
s 404
* 4117 5
s 4118
= 4116 4119
imp 4120 89
all 4121
imp 4122 89
* 1 4119
+ 4124 415
= 17 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4123 4130
imp 4131 89
= 7 385
imp 4133 89
all 4134
imp 4135 89
* 799 2202
s 4137
= 7 4138
imp 4139 89
all 4140
imp 4141 89
* 1 4138
+ 4143 5
= 2200 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4142 4149
imp 4150 89
imp 4151 1186
imp 4152 89
imp 4153 89
imp 1152 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4136 4162
all 4163
imp 4164 89
imp 4132 4165
imp 4166 89
imp 4167 89
imp 1115 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
= 1117 4119
imp 4177 89
all 4178
imp 4179 89
+ 4124 231
= 17 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 4180 4186
imp 4187 89
* 801 2200
s 4189
= 7 4190
imp 4191 89
all 4192
imp 4193 89
* 1 4190
+ 4195 5
= 2514 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4194 4201
imp 4202 89
v n20
+ 4204 148
= 4205 4037
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 1277
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 192 4217
imp 4218 89
imp 1240 4219
imp 4220 89
imp 4221 89
imp 4203 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 1186
imp 4228 89
imp 4229 89
imp 1152 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4136 4238
all 4239
imp 4240 89
imp 4188 4241
imp 4242 89
imp 4243 89
imp 1115 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
= 1212 4119
imp 4253 89
all 4254
imp 4255 89
+ 4124 127
= 17 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 4256 4262
imp 4263 89
+ 4204 17
+ 4265 223
= 3976 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 1277
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 192 4278
imp 4279 89
imp 1240 4280
imp 4281 89
imp 4282 89
imp 4203 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 1186
imp 4289 89
imp 4290 89
imp 1152 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4136 4299
all 4300
imp 4301 89
imp 4264 4302
imp 4303 89
imp 4304 89
imp 1115 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 3076 1689
imp 4313 4314
imp 4252 4315
imp 4176 4316
imp 4115 4317
imp 2646 4318
imp 1545 4319
all 4320
all 4321
= 169 385
imp 4323 89
all 4324
imp 4325 89
* 168 390
s 4327
= 7 4328
imp 4329 89
all 4330
imp 4331 89
* 1 4328
+ 4333 5
= 451 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 4332 4339
imp 4340 89
imp 4341 1096
imp 4326 4342
all 4343
all 4344
s 385
* 4346 5
s 4347
= 2670 4348
imp 4349 89
all 4350
imp 4351 89
* 1 4348
+ 4353 304
= 17 4354
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
imp 4352 4359
imp 4360 89
= 7 390
imp 4362 89
all 4363
imp 4364 89
* 799 2200
s 4366
= 7 4367
imp 4368 89
all 4369
imp 4370 89
* 1 4367
+ 4372 5
= 2514 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 4371 4378
imp 4379 89
imp 4380 1186
imp 4381 89
imp 4382 89
imp 1152 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4365 4391
all 4392
imp 4393 89
imp 4361 4394
imp 4395 89
imp 4396 89
imp 1115 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
= 1117 4348
imp 4406 89
all 4407
imp 4408 89
+ 4353 231
= 17 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4409 4415
imp 4416 89
* 801 2514
s 4418
= 7 4419
imp 4420 89
all 4421
imp 4422 89
* 1 4419
+ 4424 5
= 2464 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4423 4430
imp 4431 89
v n21
+ 4433 148
= 4434 4266
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 1277
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 192 4446
imp 4447 89
imp 1240 4448
imp 4449 89
imp 4450 89
imp 4432 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 1186
imp 4457 89
imp 4458 89
imp 1152 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4365 4467
all 4468
imp 4469 89
imp 4417 4470
imp 4471 89
imp 4472 89
imp 1115 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
= 1212 4348
imp 4482 89
all 4483
imp 4484 89
+ 4353 127
= 17 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4485 4491
imp 4492 89
+ 4433 17
+ 4494 223
= 4205 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 1277
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 192 4507
imp 4508 89
imp 1240 4509
imp 4510 89
imp 4511 89
imp 4432 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 1186
imp 4518 89
imp 4519 89
imp 1152 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4365 4528
all 4529
imp 4530 89
imp 4493 4531
imp 4532 89
imp 4533 89
imp 1115 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 2901
imp 4481 4543
imp 4405 4544
imp 4345 4545
imp 2646 4546
imp 1545 4547
all 4548
all 4549
all 4550
* 168 451
s 4552
= 7 4553
imp 4554 89
all 4555
imp 4556 89
* 1 4553
+ 4558 5
= 2202 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4557 4564
imp 4565 89
imp 4566 1096
imp 2650 4567
all 4568
all 4569
* 799 2514
s 4571
= 7 4572
imp 4573 89
all 4574
imp 4575 89
* 1 4572
+ 4577 5
= 2464 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4576 4583
imp 4584 89
imp 4585 1186
imp 4586 89
imp 4587 89
imp 1152 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 2690 4596
all 4597
imp 4598 89
imp 2686 4599
imp 4600 89
imp 4601 89
imp 1115 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
* 801 2464
s 4611
= 7 4612
imp 4613 89
all 4614
imp 4615 89
* 1 4612
+ 4617 5
= 2462 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4616 4623
imp 4624 89
v n22
+ 4626 148
= 4627 4495
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 1277
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 192 4639
imp 4640 89
imp 1240 4641
imp 4642 89
imp 4643 89
imp 4625 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 1186
imp 4650 89
imp 4651 89
imp 1152 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 2690 4660
all 4661
imp 4662 89
imp 2742 4663
imp 4664 89
imp 4665 89
imp 1115 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
+ 4626 17
+ 4675 223
= 4434 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 1277
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 192 4688
imp 4689 89
imp 1240 4690
imp 4691 89
imp 4692 89
imp 4625 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 1186
imp 4699 89
imp 4700 89
imp 1152 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 2690 4709
all 4710
imp 4711 89
imp 2819 4712
imp 4713 89
imp 4714 89
imp 1115 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 2901
imp 4674 4724
imp 4610 4725
imp 4570 4726
imp 2646 4727
imp 1545 4728
all 4729
all 4730
all 4731
all 4732
= 2200 2658
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 2656 4738
imp 4739 89
imp 4740 1096
imp 2650 4741
all 4742
all 4743
= 2462 2698
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 2696 4749
imp 4750 89
imp 4751 1186
imp 4752 89
imp 4753 89
imp 1152 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 2690 4762
all 4763
imp 4764 89
imp 2686 4765
imp 4766 89
imp 4767 89
imp 1115 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
= 3975 2750
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 2748 4781
imp 4782 89
v n23
+ 4784 148
= 4785 4676
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 1277
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 192 4797
imp 4798 89
imp 1240 4799
imp 4800 89
imp 4801 89
imp 4783 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 1186
imp 4808 89
imp 4809 89
imp 1152 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 2690 4818
all 4819
imp 4820 89
imp 2742 4821
imp 4822 89
imp 4823 89
imp 1115 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
+ 4784 17
+ 4833 223
= 4627 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 1277
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 192 4846
imp 4847 89
imp 1240 4848
imp 4849 89
imp 4850 89
imp 4783 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 1186
imp 4857 89
imp 4858 89
imp 1152 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 2690 4867
all 4868
imp 4869 89
imp 2819 4870
imp 4871 89
imp 4872 89
imp 1115 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 2901
imp 4832 4882
imp 4776 4883
imp 4744 4884
imp 2646 4885
imp 1545 4886
all 4887
all 4888
all 4889
all 4890
all 4891
v n24
+ 4893 148
= 4894 4834
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 1277
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 192 4906
imp 4907 89
imp 1240 4908
imp 4909 89
imp 4910 89
imp 2757 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 1186
imp 4917 89
imp 4918 89
imp 1152 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 2690 4927
all 4928
imp 4929 89
imp 2742 4930
imp 4931 89
imp 4932 89
imp 1115 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
+ 4893 17
+ 4942 223
= 4785 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 1277
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 192 4955
imp 4956 89
imp 1240 4957
imp 4958 89
imp 4959 89
imp 2757 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 1186
imp 4966 89
imp 4967 89
imp 1152 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 2690 4976
all 4977
imp 4978 89
imp 2819 4979
imp 4980 89
imp 4981 89
imp 1115 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 2901
imp 4941 4991
imp 2730 4992
imp 2669 4993
imp 2646 4994
imp 1545 4995
all 4996
all 4997
all 4998
all 4999
all 5000
all 5001
v n25
+ 5003 148
= 5004 2760
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 1277
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 192 5016
imp 5017 89
imp 1240 5018
imp 5019 89
imp 5020 89
imp 2757 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 1186
imp 5027 89
imp 5028 89
imp 1152 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 2690 5037
all 5038
imp 5039 89
imp 2742 5040
imp 5041 89
imp 5042 89
imp 1115 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
+ 5003 17
+ 5052 223
= 2515 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 1277
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 192 5065
imp 5066 89
imp 1240 5067
imp 5068 89
imp 5069 89
imp 2757 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 1186
imp 5076 89
imp 5077 89
imp 1152 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 2690 5086
all 5087
imp 5088 89
imp 2819 5089
imp 5090 89
imp 5091 89
imp 1115 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 2901
imp 5051 5101
imp 2730 5102
imp 2669 5103
imp 2646 5104
imp 1545 5105
all 5106
all 5107
all 5108
all 5109
all 5110
all 5111
all 5112
spec 2915 417 2935
spec 5113 323 5114
spec 5002 304 5115
spec 4892 231 5116
spec 4733 127 5117
spec 4551 112 5118
spec 4322 17 5119
spec 4092 5 5120
spec 3863 1 5121
mp 1545 5122 2935
mp 2646 5123 2935
mp 2669 5124 2935
mp 2730 5125 2935
mp 2807 5126 2935
mp 2866 5127 2935
mp 2900 5128 2935
intro 5129
intro 5130
intro 5131
intro 5132
intro 5133
gen 5134
gen 5135
gen 5136
gen 5137
gen 5138
gen 5139
gen 5140
gen 5141
gen 5142
mp 2931 3620 5143
intro 5144
mp 2934 2942 5145
intro 5146
intro 5147
intro 5148
intro 5149
intro 5150
= 800 3647
imp 5152 89
all 5153
imp 5154 89
+ 3652 112
= 17 5156
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
imp 5155 5161
imp 5162 89
imp 3731 1287
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 1186
imp 5169 89
imp 5170 89
imp 1152 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 3664 5179
all 5180
imp 5181 89
imp 5163 5182
imp 5183 89
imp 5184 89
imp 1115 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 3974 1287
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 1186
imp 5201 89
imp 5202 89
imp 1152 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 2340 5211
all 5212
imp 5213 89
imp 816 5214
imp 5215 89
imp 5216 89
imp 1115 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
= 2514 2348
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
imp 2346 5233
imp 5234 89
imp 5235 1287
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 1186
imp 5241 89
imp 5242 89
imp 1152 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 2340 5251
all 5252
imp 5253 89
imp 816 5254
imp 5255 89
imp 5256 89
imp 1115 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
all 5268
imp 2355 1287
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 1186
imp 5275 89
imp 5276 89
imp 1152 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 2340 5285
all 5286
imp 5287 89
imp 816 5288
imp 5289 89
imp 5290 89
imp 1115 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
all 5302
all 5303
= 1241 2358
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 1277
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 192 5316
imp 5317 89
imp 1240 5318
imp 5319 89
imp 5320 89
imp 2355 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 1186
imp 5327 89
imp 5328 89
imp 1152 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 2340 5337
all 5338
imp 5339 89
imp 816 5340
imp 5341 89
imp 5342 89
imp 1115 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
all 5354
all 5355
all 5356
spec 2412 0 2935
spec 5357 51 5358
spec 5304 304 5359
spec 5269 231 5360
spec 5228 127 5361
* 112 231
+ 5363 535
= 3077 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
+ 3078 533
= 5372 5364
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
+ 231 533
* 112 304
+ 5381 535
= 5380 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
+ 5381 533
= 5390 1353
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
= 5380 1353
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5397 5404
imp 5389 5405
* 5 112
+ 304 533
+ 112 535
= 5408 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
= 5408 1353
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 1360 5423
imp 5416 5424
all 5425
* 1 112
= 3077 5409
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
= 3077 1353
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 1360 5441
imp 5434 5442
all 5443
all 5444
spec 2442 532 2935
spec 5445 17 5446
spec 5426 5427 5447
spec 5406 5407 5448
* 0 2462
* 51 2464
+ 5450 5451
+ 5452 148
* 0 2464
* 51 2462
+ 5454 5455
+ 5456 17
+ 5457 223
= 5453 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 1277
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 192 5470
imp 5471 89
imp 1240 5472
imp 5473 89
imp 5474 89
imp 3731 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 1186
imp 5481 89
imp 5482 89
imp 1152 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 3664 5491
all 5492
imp 5493 89
imp 3773 5494
imp 5495 89
imp 5496 89
imp 1115 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 3639 382
imp 3624 5506
all 5507
all 5508
imp 3882 382
imp 3867 5510
all 5511
all 5512
imp 3907 5211
all 5514
imp 5515 89
imp 4035 5516
imp 5517 89
imp 5518 89
imp 1115 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
= 800 3890
imp 5528 89
all 5529
imp 5530 89
+ 3895 112
= 17 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5531 5537
imp 5538 89
* 0 3975
+ 5540 5455
+ 5541 148
* 51 3975
+ 5450 5543
+ 5544 17
+ 5545 223
= 5542 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 1277
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 192 5558
imp 5559 89
imp 1240 5560
imp 5561 89
imp 5562 89
imp 3974 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 1186
imp 5569 89
imp 5570 89
imp 1152 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 3907 5579
all 5580
imp 5581 89
imp 5539 5582
imp 5583 89
imp 5584 89
imp 1115 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
= 534 5382
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5593 5600
imp 4023 5601
imp 5527 5602
imp 5513 5603
imp 4111 382
imp 4096 5605
all 5606
all 5607
imp 4203 1287
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 1186
imp 5614 89
imp 5615 89
imp 1152 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 4136 5624
all 5625
imp 5626 89
imp 4188 5627
imp 5628 89
imp 5629 89
imp 1115 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 4264 4241
imp 5639 89
imp 5640 89
imp 1115 5641
imp 5642 89
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
= 800 4119
imp 5650 89
all 5651
imp 5652 89
+ 4124 112
= 17 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5653 5659
imp 5660 89
* 0 4204
+ 5662 5543
+ 5663 148
* 51 4204
+ 5540 5665
+ 5666 17
+ 5667 223
= 5664 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 1277
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 192 5680
imp 5681 89
imp 1240 5682
imp 5683 89
imp 5684 89
imp 4203 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 1186
imp 5691 89
imp 5692 89
imp 1152 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 4136 5701
all 5702
imp 5703 89
imp 5661 5704
imp 5705 89
imp 5706 89
imp 1115 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 543
imp 5649 5716
imp 5638 5717
imp 5608 5718
all 5719
imp 4341 382
imp 4326 5721
all 5722
all 5723
imp 4432 1287
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 1186
imp 5730 89
imp 5731 89
imp 1152 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 4365 5740
all 5741
imp 5742 89
imp 4417 5743
imp 5744 89
imp 5745 89
imp 1115 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 4493 4470
imp 5755 89
imp 5756 89
imp 1115 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
= 800 4348
imp 5766 89
all 5767
imp 5768 89
+ 4353 112
= 17 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5769 5775
imp 5776 89
* 0 4433
+ 5778 5665
+ 5779 148
* 51 4433
+ 5662 5781
+ 5782 17
+ 5783 223
= 5780 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 1277
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 192 5796
imp 5797 89
imp 1240 5798
imp 5799 89
imp 5800 89
imp 4432 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 1186
imp 5807 89
imp 5808 89
imp 1152 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 4365 5817
all 5818
imp 5819 89
imp 5777 5820
imp 5821 89
imp 5822 89
imp 1115 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 543
imp 5765 5832
imp 5754 5833
imp 5724 5834
all 5835
all 5836
imp 4566 382
imp 820 5838
all 5839
all 5840
imp 4625 1287
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 1186
imp 5847 89
imp 5848 89
imp 1152 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 1137 5857
all 5858
imp 5859 89
imp 1133 5860
imp 5861 89
imp 5862 89
imp 1115 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 1137 4660
all 5872
imp 5873 89
imp 1224 5874
imp 5875 89
imp 5876 89
imp 1115 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
* 0 4626
+ 5886 5781
+ 5887 148
* 51 4626
+ 5778 5889
+ 5890 17
+ 5891 223
= 5888 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 1277
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 192 5904
imp 5905 89
imp 1240 5906
imp 5907 89
imp 5908 89
imp 4625 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 1186
imp 5915 89
imp 5916 89
imp 1152 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 1137 5925
all 5926
imp 5927 89
imp 2576 5928
imp 5929 89
imp 5930 89
imp 1115 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 543
imp 5885 5940
imp 5871 5941
imp 5841 5942
all 5943
all 5944
all 5945
= 2200 828
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 826 5951
imp 5952 89
imp 5953 382
imp 820 5954
all 5955
all 5956
= 3975 1232
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 1230 5962
imp 5963 89
imp 5964 1287
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 1186
imp 5970 89
imp 5971 89
imp 1152 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 1137 5980
all 5981
imp 5982 89
imp 1133 5983
imp 5984 89
imp 5985 89
imp 1115 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5964 4802
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 1186
imp 6000 89
imp 6001 89
imp 1152 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 1137 6010
all 6011
imp 6012 89
imp 1224 6013
imp 6014 89
imp 6015 89
imp 1115 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
* 0 4784
+ 6025 5889
+ 6026 148
* 51 4784
+ 5886 6028
+ 6029 17
+ 6030 223
= 6027 6031
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 1277
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 192 6043
imp 6044 89
imp 1240 6045
imp 6046 89
imp 6047 89
imp 5964 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6053 1186
imp 6054 89
imp 6055 89
imp 1152 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 1137 6064
all 6065
imp 6066 89
imp 2576 6067
imp 6068 89
imp 6069 89
imp 1115 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
all 6076
imp 6077 89
imp 6078 543
imp 6024 6079
imp 5994 6080
imp 5957 6081
all 6082
all 6083
all 6084
all 6085
imp 1133 1306
imp 6087 89
imp 6088 89
imp 1115 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 1239 4911
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 1186
imp 6103 89
imp 6104 89
imp 1152 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 1137 6113
all 6114
imp 6115 89
imp 1224 6116
imp 6117 89
imp 6118 89
imp 1115 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
* 0 4893
+ 6128 6028
+ 6129 148
* 51 4893
+ 6025 6131
+ 6132 17
+ 6133 223
= 6130 6134
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 1277
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 192 6146
imp 6147 89
imp 1240 6148
imp 6149 89
imp 6150 89
imp 1239 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 1186
imp 6157 89
imp 6158 89
imp 1152 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 1137 6167
all 6168
imp 6169 89
imp 2576 6170
imp 6171 89
imp 6172 89
imp 1115 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 543
imp 6127 6182
imp 6097 6183
imp 2461 6184
all 6185
all 6186
all 6187
all 6188
all 6189
= 5004 2517
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 1277
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 192 6202
imp 6203 89
imp 1240 6204
imp 6205 89
imp 6206 89
imp 1239 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 1186
imp 6213 89
imp 6214 89
imp 1152 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 1137 6223
all 6224
imp 6225 89
imp 1224 6226
imp 6227 89
imp 6228 89
imp 1115 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
* 0 5003
* 51 2200
+ 6238 6239
+ 6240 148
* 0 2200
* 51 5003
+ 6242 6243
+ 6244 17
+ 6245 223
= 6241 6246
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 1277
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 192 6258
imp 6259 89
imp 1240 6260
imp 6261 89
imp 6262 89
imp 1239 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 1186
imp 6269 89
imp 6270 89
imp 1152 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 1137 6279
all 6280
imp 6281 89
imp 2576 6282
imp 6283 89
imp 6284 89
imp 1115 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 543
imp 6237 6294
imp 6097 6295
imp 2461 6296
all 6297
all 6298
all 6299
all 6300
all 6301
all 6302
* 0 2514
+ 6304 6239
+ 6305 148
* 51 2514
+ 6242 6307
+ 6308 17
+ 6309 223
= 6306 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 1277
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 192 6322
imp 6323 89
imp 1240 6324
imp 6325 89
imp 6326 89
imp 1239 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 1186
imp 6333 89
imp 6334 89
imp 1152 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 1137 6343
all 6344
imp 6345 89
imp 2576 6346
imp 6347 89
imp 6348 89
imp 1115 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 543
imp 2564 6358
imp 6097 6359
imp 2461 6360
all 6361
all 6362
all 6363
all 6364
all 6365
all 6366
all 6367
= 1241 2466
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 1277
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 192 6380
imp 6381 89
imp 1240 6382
imp 6383 89
imp 6384 89
imp 1239 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 1186
imp 6391 89
imp 6392 89
imp 1152 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 1137 6401
all 6402
imp 6403 89
imp 1133 6404
imp 6405 89
imp 6406 89
imp 1115 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
+ 6304 2578
+ 6416 148
+ 6242 2582
+ 6418 17
+ 6419 223
= 6417 6420
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 1277
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 192 6432
imp 6433 89
imp 1240 6434
imp 6435 89
imp 6436 89
imp 1239 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 1186
imp 6443 89
imp 6444 89
imp 1152 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 1137 6453
all 6454
imp 6455 89
imp 2576 6456
imp 6457 89
imp 6458 89
imp 1115 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 543
imp 2564 6468
imp 6415 6469
imp 2461 6470
all 6471
all 6472
all 6473
all 6474
all 6475
all 6476
all 6477
all 6478
spec 2645 0 2935
spec 6479 51 6480
spec 6368 415 6481
spec 6303 417 6482
spec 6190 323 6483
spec 6086 304 6484
spec 5946 231 6485
spec 5837 1 6486
spec 5720 112 6487
spec 5604 17 6488
= 800 415
imp 6490 89
all 6491
imp 6492 89
imp 1167 1096
imp 6493 6494
spec 4114 5 2935
spec 6495 1 6496
mp 3624 6497 2935
mp 3639 6498 2935
mp 382 2935 2935
intro 6500
intro 6501
mp 1095 6499 6502
intro 6503
dne 6504
intro 6505
intro 6506
gen 6507
gen 6508
mp 5509 6489 6509
mp 5193 6510 2935
mp 3761 6511 2935
= 2670 3890
imp 6513 89
all 6514
imp 6515 89
+ 3895 304
= 17 6517
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 6516 6522
imp 6523 89
+ 415 148
= 6525 5546
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 1277
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 192 6537
imp 6538 89
imp 1240 6539
imp 6540 89
imp 6541 89
imp 3974 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 1186
imp 6548 89
imp 6549 89
imp 1152 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 3907 6558
all 6559
imp 6560 89
imp 6524 6561
imp 6562 89
imp 6563 89
imp 1115 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
* 0 415
* 51 417
+ 6573 6574
* 0 404
* 51 415
+ 6576 6577
= 1 6578
= 6578 1
+ 0 417
spec 3 417 2935
+ 0 6574
+ 0 6577
= 6584 2
spec 56 417 2935
refl 6583
law 6587
subst 6585 6574 417 6586 6588
+ 1 6577
= 6578 6590
spec 49 415 2935
refl 6575
law 6593
subst 6591 6573 0 6592 6594
subst 6580 6583 6581 6589 6595
subst 6580 6581 417 6582 6596
subst 6579 6575 417 6597 6594
= 2463 2269
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 1277
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 192 6610
imp 6611 89
imp 1240 6612
imp 6613 89
imp 6614 89
imp 3974 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 1186
imp 6621 89
imp 6622 89
imp 1152 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 3907 6631
all 6632
imp 6633 89
imp 6524 6634
imp 6635 89
imp 6636 89
imp 1115 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
* 0 417
+ 6646 6577
* 51 404
+ 6573 6648
= 1 6649
= 6649 1
+ 0 415
spec 3 415 2935
+ 0 6648
= 6654 2
spec 56 415 2935
refl 6584
law 6657
subst 6655 6577 415 6656 6658
+ 1 6648
= 6649 6660
spec 49 417 2935
refl 6647
law 6663
subst 6661 6646 0 6662 6664
subst 6651 6584 6652 6659 6665
subst 6651 6652 415 6653 6666
subst 6650 6647 415 6667 6664
subst 6645 415 6647 6668 2935
subst 6572 417 6575 6598 6669
mp 5505 6512 6670
mp 3086 5449 6671
= 534 5409
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
+ 127 535
= 1352 6680
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
+ 1876 533
+ 146 535
= 6688 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6687 6696
+ 146 533
+ 1876 535
= 6698 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 5434 6706
all 6707
all 6708
spec 2456 532 2935
spec 6709 1 6710
spec 6708 5 6711
spec 6697 112 6712
imp 3850 338
imp 3852 341
imp 6715 89
imp 6714 6716
imp 6717 89
imp 1680 1360
imp 5527 6719
imp 3947 6720
imp 3886 6721
imp 4264 5627
imp 6723 89
imp 6724 89
imp 1115 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 3076 1360
imp 6733 6734
imp 4176 6735
imp 4115 6736
all 6737
imp 4417 4394
imp 6739 89
imp 6740 89
imp 1115 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 4493 5743
imp 6750 89
imp 6751 89
imp 1115 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6760 1361
imp 6749 6761
imp 4345 6762
all 6763
all 6764
imp 820 4567
all 6766
all 6767
imp 1137 4596
all 6769
imp 6770 89
imp 1133 6771
imp 6772 89
imp 6773 89
imp 1115 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 1224 5860
imp 6783 89
imp 6784 89
imp 1115 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 1361
imp 6782 6794
imp 6768 6795
all 6796
all 6797
all 6798
imp 5953 1096
imp 820 6800
all 6801
all 6802
= 2462 1160
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 1158 6808
imp 6809 89
imp 6810 1186
imp 6811 89
imp 6812 89
imp 1152 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 1137 6821
all 6822
imp 6823 89
imp 1133 6824
imp 6825 89
imp 6826 89
imp 1115 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 1224 5983
imp 6836 89
imp 6837 89
imp 1115 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 1361
imp 6835 6847
imp 6803 6848
all 6849
all 6850
all 6851
all 6852
mp 1542 2935 2935
intro 6854
intro 6855
mp 1544 2935 6856
intro 6857
dne 6858
mp 1539 2935 2935
intro 6860
intro 6861
mp 1541 6859 6862
intro 6863
dne 6864
mp 1536 2935 2935
intro 6866
intro 6867
mp 1538 6865 6868
intro 6869
dne 6870
mp 1533 2935 2935
intro 6872
intro 6873
mp 1535 6871 6874
intro 6875
dne 6876
mp 1370 2935 2935
intro 6878
intro 6879
mp 1532 6877 6880
intro 6881
dne 6882
spec 1369 323 6883
spec 6853 304 6884
spec 6799 231 6885
spec 6765 127 6886
spec 6738 1 6887
spec 6722 5 6888
mp 3643 6889 2935
mp 3704 6890 2935
mp 5193 6891 2935
mp 6718 6892 2935
mp 6679 6713 6893
mp 5379 6672 6894
mp 5371 2935 6895
intro 6896
gen 6897
mp 5195 5362 6898
intro 6899
dne 6900
intro 6901
intro 6902
intro 6903
intro 6904
intro 6905
intro 6906
intro 6907
gen 6908
gen 6909
gen 6910
gen 6911
gen 6912
gen 6913
gen 6914
gen 6915
gen 6916
mp 2916 5151 6917
intro 6918
* 231 112
+ 6920 305
+ 288 307
= 6921 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
* 304 127
+ 6930 324
* 231 127
+ 6932 326
= 6931 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
* 304 1876
+ 6920 6941
= 6942 6922
imp 6943 89
all 6944
imp 6945 89
spec 6938 69 2935
* 231 69
+ 146 6948
* 231 70
+ 1876 6950
= 6949 6951
spec 6944 70 2935
= 6942 1
* 2414 17
* 304 17
+ 231 6956
* 6957 112
= 6958 1
* 902 17
+ 127 305
* 6961 112
= 6962 1
* 1 3078
* 17 112
+ 6964 6965
* 304 148
+ 288 6967
= 1 6968
= 6968 1
+ 6965 6964
* 112 127
+ 6972 1
+ 1 6972
= 6973 6974
spec 15 6965 2935
spec 6975 6964 6976
+ 6965 6950
+ 6972 6967
= 6979 6973
= 6967 1
* 1 17
* 231 6982
* 304 5407
= 6984 1
* 231 17
* 1 6986
* 304 112
* 5 6988
= 6989 59
* 1 304
= 307 6991
spec 66 231 2935
spec 6992 17 6993
refl 6987
law 6995
subst 6990 6986 3078 6994 6996
* 1 231
* 6998 17
* 5 304
* 7000 1
* 5 307
= 7001 7002
spec 86 1 2935
spec 85 231 7004
spec 7003 17 7005
* 234 17
* 305 112
= 7008 5427
spec 6992 1 6993
refl 7007
law 7011
subst 7009 234 6998 7010 7012
= 1 7008
* 305 1
* 304 59
= 7015 7016
* 324 1
* 323 59
= 7018 7019
all 7020
spec 86 231 2935
spec 7021 1 7022
spec 7017 17 7023
subst 7014 7007 6983 7024 7012
subst 6985 7007 6999 7013 7025
subst 6985 6999 6987 7006 7026
subst 6985 6987 6964 6997 7027
= 6967 307
= 223 5427
spec 66 17 2935
spec 7030 1 7031
refl 6950
law 7033
subst 7029 70 6982 7032 7034
subst 6981 6983 6964 7028 7035
refl 6978
law 7037
subst 6980 6950 6964 7036 7038
+ 1 6967
= 6968 7040
* 1 127
= 266 7042
spec 66 112 2935
spec 7043 17 7044
refl 6951
law 7046
subst 7041 1876 6965 7045 7047
subst 6970 6978 6971 7039 7048
subst 6970 6971 6966 6977 7049
subst 6969 6951 6966 7050 7047
+ 6998 112
* 7052 17
+ 7000 127
* 7054 112
= 7055 1
+ 6999 1876
* 7000 112
+ 7058 288
= 7059 1
+ 6964 1876
* 5 5381
+ 7062 288
+ 7062 1
= 7063 7064
refl 7061
law 7066
subst 7065 1876 6965 7045 7067
+ 1 288
= 7059 7069
= 7058 1
subst 7071 6987 6964 6997 7006
refl 7057
law 7073
subst 7070 6999 6964 7072 7074
subst 7060 7061 6966 7068 7075
* 7054 1
+ 7001 266
= 7077 7078
* 17 323
+ 7080 5
* 7081 1
* 7080 1
+ 7083 59
= 7082 7084
all 7085
spec 80 6998 2935
spec 7086 112 7087
spec 7079 17 7088
subst 7056 7057 6966 7076 7089
= 6962 5427
= 6961 1
+ 112 6998
+ 1 127
= 128 7094
spec 15 112 2935
spec 7095 6998 7096
= 6961 128
refl 902
law 7099
subst 7098 234 6998 7010 7100
subst 7092 7093 7052 7097 7101
refl 6960
law 7103
subst 7091 902 7052 7102 7104
subst 6963 7053 6966 7090 7105
subst 6963 6966 6951 7051 7106
= 6958 5427
refl 6955
law 7109
subst 7108 2414 902 2935 7110
subst 6959 6960 6951 7107 7111
* 5 3078
+ 7113 1681
= 1 6958
* 5 231
+ 7116 127
* 7117 17
+ 3170 231
* 7119 112
= 7120 1
* 7116 17
+ 7122 146
* 3170 112
+ 7124 6920
= 7125 1
+ 7113 146
* 17 5381
+ 7128 6920
+ 7128 1
= 7129 7130
= 234 6998
spec 66 127 2935
spec 7132 17 7133
refl 7127
law 7135
subst 7131 146 1681 7134 7136
+ 1 6920
= 7125 7138
= 7124 1
* 5 6986
* 17 6988
= 7142 70
refl 7141
law 7144
subst 7143 6986 3078 6994 7145
* 3170 1
* 17 307
= 7147 7148
* 148 1
* 112 59
= 7150 7151
all 7152
spec 86 5 2935
spec 7153 231 7154
spec 7149 17 7155
subst 7140 7141 7113 7146 7156
refl 7123
law 7158
subst 7139 7122 7113 7157 7159
subst 7126 7127 7114 7137 7160
* 7119 1
+ 7147 234
= 7162 7163
* 112 323
+ 7165 5
* 7166 1
* 7165 1
+ 7168 59
= 7167 7169
all 7170
spec 80 7116 2935
spec 7171 127 7172
spec 7164 17 7173
subst 7121 7123 7114 7161 7174
= 6957 1
+ 127 7116
+ 231 1
+ 1 231
= 7178 7179
spec 15 127 2935
spec 7180 7116 7181
= 6957 7178
spec 6992 5 6993
refl 2414
law 7185
subst 7183 232 7116 7184 7186
subst 7176 7177 7117 7182 7187
subst 7108 2414 7117 7188 7110
subst 6959 7118 7114 7175 7189
subst 7115 6955 7114 7190 7110
+ 1681 7113
+ 5363 1
+ 1 5363
= 7193 7194
spec 15 1681 2935
spec 7195 7113 7196
+ 1681 6948
+ 5363 6941
= 7199 7193
= 6941 1
* 5 17
* 231 7202
* 304 6965
= 7204 1
* 232 17
* 6956 112
= 7207 5427
refl 7206
law 7209
subst 7208 232 7116 7184 7210
= 1 7207
* 6956 1
* 304 70
= 7213 7214
spec 7021 5 7022
spec 7215 17 7216
subst 7212 7206 7203 7217 7210
subst 7205 7206 7122 7211 7218
subst 7205 7122 7141 7156 7219
subst 7205 7141 7113 7146 7220
= 6941 307
spec 7030 5 7031
refl 6948
law 7224
subst 7222 69 7202 7223 7225
subst 7201 7203 7113 7221 7226
refl 7198
law 7228
subst 7200 6948 7113 7227 7229
+ 1 6941
= 6942 7231
refl 6949
law 7233
subst 7232 146 1681 7134 7234
subst 6954 7198 7192 7230 7235
subst 6954 7192 7114 7197 7236
subst 6954 7114 6955 7191 7237
subst 6954 6955 6951 7112 7238
mp 6952 6953 7239
intro 7240
mp 6946 6947 7241
intro 7242
mp 6940 2935 7243
intro 7244
gen 7245
mp 2417 2935 7246
intro 7247
dne 7248
mp 6929 2935 7249
intro 7250
gen 7251
mp 2420 2935 7252
intro 7253
dne 7254
intro 7255
gen 7256
gen 7257
gen 7258
gen 7259
mp 2457 6919 7260
intro 7261
+ 112 307
= 306 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
+ 304 324
+ 127 326
= 7271 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
+ 231 324
= 7280 7272
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
+ 231 1568
= 1567 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
+ 304 676
= 2963 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
* 417 133
+ 323 7303
= 7304 7287
imp 7305 89
all 7306
imp 7307 89
spec 7300 135 2935
* 323 135
+ 304 7310
* 323 25
+ 127 7312
= 7311 7313
spec 7306 25 2935
= 7304 1
* 323 112
+ 304 7317
+ 7318 324
* 417 127
+ 323 7320
* 417 17
+ 7321 7322
= 7323 1
* 323 17
+ 231 7325
+ 7326 324
* 417 112
+ 304 7328
+ 7329 7322
= 7330 1
+ 7280 7325
+ 304 7322
+ 7333 7328
= 7334 1
+ 7272 7325
+ 231 1566
+ 7337 7328
= 7338 1
* 1 323
+ 7080 127
+ 7340 7341
* 417 135
+ 231 7343
= 1 7344
= 7344 1
+ 7340 7080
+ 127 7347
* 5 417
* 112 417
+ 7349 7350
+ 231 7351
= 7352 1
+ 127 7080
+ 7340 7354
+ 231 7350
+ 7349 7356
+ 7349 1
= 7357 7358
spec 7180 7080 7181
refl 7355
law 7361
subst 7359 7354 7341 7360 7362
+ 231 7358
+ 7349 7178
= 7364 7365
+ 304 8
+ 304 1
+ 5 7368
= 7367 7369
all 7370
spec 34 127 2935
spec 7371 7340 7372
spec 7366 7080 7373
subst 7353 7355 7342 7363 7374
= 7344 7178
= 7343 1
* 323 42
+ 5 112
* 417 7379
= 7380 1
+ 326 7325
+ 1566 7328
= 7383 1
+ 7340 7325
+ 7349 7328
= 7386 7358
* 1 417
= 1568 7388
spec 66 323 2935
spec 7389 17 7390
refl 7385
law 7392
subst 7387 7325 7080 7391 7393
+ 1 7328
= 7383 7395
spec 7389 1 7390
refl 7382
law 7398
subst 7396 326 7340 7397 7399
subst 7384 7385 7347 7394 7400
* 417 8
+ 1566 1568
= 7402 7403
* 415 8
+ 1583 676
= 7405 7406
all 7407
spec 74 323 2935
spec 7408 1 7409
spec 7404 17 7410
subst 7381 7382 7347 7401 7411
= 7343 1568
+ 1 112
= 113 7414
spec 15 17 2935
spec 7415 1 7416
refl 7312
law 7418
subst 7413 25 42 7417 7419
subst 7377 7378 7347 7412 7420
refl 7313
law 7422
subst 7376 7312 7347 7421 7423
subst 7346 7348 7342 7375 7424
subst 7345 7313 7342 7425 7423
+ 7340 127
+ 7427 7080
+ 7349 231
+ 7429 7350
= 7430 1
+ 7429 1
= 7432 7365
* 17 415
+ 7434 5
+ 7435 1
+ 7434 8
= 7436 7437
all 7438
spec 23 7340 2935
spec 7439 127 7440
spec 7433 7080 7441
subst 7431 7355 7342 7363 7442
+ 7427 7325
+ 7429 7328
= 7445 7432
refl 7444
law 7447
subst 7446 7325 7080 7391 7448
= 7338 7395
= 7337 1
+ 127 7340
spec 7180 7340 7181
= 7337 7178
refl 7272
law 7455
subst 7454 326 7340 7397 7456
subst 7451 7452 7427 7453 7457
refl 7336
law 7459
subst 7450 7272 7427 7458 7460
subst 7339 7444 7428 7449 7461
subst 7339 7428 7342 7443 7462
subst 7339 7342 7313 7426 7463
= 7334 7395
refl 7332
law 7466
subst 7465 7280 7272 2935 7467
subst 7335 7336 7313 7464 7468
* 5 323
+ 7080 231
+ 7470 7471
= 1 7334
+ 7470 231
+ 7474 7080
* 17 417
+ 7476 304
+ 7477 7350
= 7478 1
+ 231 7080
+ 7470 7480
+ 304 7350
+ 7476 7482
+ 7476 1
= 7483 7484
+ 1 304
= 7368 7486
spec 15 231 2935
spec 7487 7080 7488
refl 7481
law 7490
subst 7485 7480 7471 7489 7491
+ 7477 1
+ 7476 7368
= 7493 7494
* 112 415
+ 7496 5
+ 7497 1
+ 7496 8
= 7498 7499
all 7500
spec 23 7470 2935
spec 7501 231 7502
spec 7495 7080 7503
subst 7479 7481 7472 7492 7504
+ 7474 7325
+ 7477 7328
= 7507 7493
refl 7506
law 7509
subst 7508 7325 7080 7391 7510
= 7333 1
+ 231 7470
spec 7487 7470 7488
= 7333 7368
spec 7389 5 7390
refl 7280
law 7517
subst 7515 324 7470 7516 7518
subst 7512 7513 7474 7514 7519
subst 7465 7280 7474 7520 7467
subst 7335 7506 7475 7511 7521
subst 7335 7475 7472 7505 7522
subst 7473 7332 7472 7523 7467
+ 7471 7470
+ 7350 304
+ 7526 7476
= 7527 1
+ 7080 7474
+ 7350 7484
+ 7350 1
+ 7476 7531
= 7530 7532
* 127 415
+ 7534 8
+ 7534 1
+ 5 7536
= 7535 7537
all 7538
spec 34 7080 2935
spec 7539 7470 7540
spec 7533 231 7541
+ 7080 7513
+ 304 7476
+ 7350 7544
= 7545 7531
refl 7543
law 7547
subst 7546 7513 7474 7514 7548
+ 7526 1
+ 7350 7368
= 7550 7551
+ 7534 5
+ 7553 1
= 7554 7535
all 7555
spec 23 7080 2935
spec 7556 231 7557
spec 7552 7470 7558
subst 7528 7543 7529 7549 7559
subst 7528 7529 7472 7542 7560
+ 7471 324
+ 7526 7322
= 7563 7550
refl 7562
law 7565
subst 7564 324 7470 7516 7566
+ 1 7322
= 7330 7568
= 7329 1
= 7329 7368
refl 7326
law 7572
subst 7571 7325 7080 7391 7573
subst 7570 7480 7471 7489 7574
refl 7327
law 7576
subst 7569 7326 7471 7575 7577
subst 7331 7562 7525 7567 7578
subst 7331 7525 7472 7561 7579
subst 7331 7472 7332 7524 7580
subst 7331 7332 7313 7469 7581
= 7323 7568
refl 7319
law 7584
subst 7583 7318 7326 2935 7585
subst 7324 7327 7313 7582 7586
+ 7165 304
+ 7470 7588
= 1 7323
+ 7588 7470
* 127 417
+ 7592 323
+ 7593 7476
= 7594 1
+ 7470 304
+ 7165 7596
+ 7592 7484
+ 7592 1
+ 7476 7599
= 7598 7600
* 231 415
+ 7602 8
+ 7602 1
+ 5 7604
= 7603 7605
all 7606
spec 34 7165 2935
spec 7607 7470 7608
spec 7601 304 7609
+ 304 7470
+ 7165 7611
+ 323 7476
+ 7592 7613
= 7614 7599
+ 323 1
+ 1 323
= 7616 7617
spec 15 304 2935
spec 7618 7470 7619
refl 7612
law 7621
subst 7615 7611 7596 7620 7622
+ 7593 1
+ 7592 7616
= 7624 7625
+ 7602 5
+ 7627 1
= 7628 7603
all 7629
spec 23 7165 2935
spec 7630 304 7631
spec 7626 7470 7632
subst 7595 7612 7597 7623 7633
subst 7595 7597 7589 7610 7634
+ 7588 324
+ 7593 7322
= 7637 7624
refl 7636
law 7639
subst 7638 324 7470 7516 7640
= 7321 1
+ 304 7165
spec 7618 7165 7619
= 7321 7616
spec 7389 112 7390
refl 7318
law 7647
subst 7645 7317 7165 7646 7648
subst 7642 7643 7588 7644 7649
subst 7583 7318 7588 7650 7585
subst 7324 7636 7591 7641 7651
subst 7324 7591 7589 7635 7652
subst 7590 7319 7589 7653 7585
+ 7470 7165
+ 304 7655
+ 7476 7592
+ 323 7657
= 7658 1
+ 7470 7643
+ 323 7592
+ 7476 7661
= 7662 7484
refl 7660
law 7664
subst 7663 7643 7588 7644 7665
+ 323 7484
+ 7476 7616
= 7667 7668
+ 417 8
+ 417 1
+ 5 7671
= 7670 7672
all 7673
spec 34 304 2935
spec 7674 7470 7675
spec 7669 7165 7676
subst 7659 7660 7589 7666 7677
= 7304 7616
= 7303 1
* 323 7379
+ 17 127
* 417 7682
= 7683 1
+ 324 7317
+ 7322 7320
= 7686 1
+ 7470 7317
+ 7476 7320
= 7689 7484
refl 7688
law 7691
subst 7690 7317 7165 7646 7692
+ 1 7320
= 7686 7694
refl 7685
law 7696
subst 7695 324 7470 7516 7697
subst 7687 7688 7655 7693 7698
* 417 25
+ 7322 1568
= 7700 7701
spec 7408 5 7409
spec 7702 112 7703
subst 7684 7685 7655 7699 7704
= 7303 1568
spec 7095 5 7096
refl 7310
law 7708
subst 7706 135 7379 7707 7709
subst 7680 7681 7655 7705 7710
refl 7311
law 7712
subst 7679 7310 7655 7711 7713
subst 7316 7656 7589 7678 7714
subst 7316 7589 7319 7654 7715
subst 7316 7319 7313 7587 7716
mp 7314 7315 7717
intro 7718
mp 7308 7309 7719
intro 7720
mp 7302 2935 7721
intro 7722
gen 7723
mp 7283 2935 7724
intro 7725
dne 7726
mp 7294 2935 7727
intro 7728
gen 7729
mp 7286 2935 7730
intro 7731
dne 7732
mp 7279 2935 7733
intro 7734
gen 7735
mp 2417 2935 7736
intro 7737
dne 7738
mp 7270 2935 7739
intro 7740
gen 7741
mp 2420 2935 7742
intro 7743
dne 7744
intro 7745
intro 7746
gen 7747
gen 7748
gen 7749
gen 7750
mp 2443 7262 7751
intro 7752
s 801
* 7754 5
s 7755
= 800 7756
imp 7757 89
all 7758
imp 7759 89
* 1 7756
+ 7761 112
= 17 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 7760 7767
imp 7768 89
= 7 1116
imp 7770 89
all 7771
imp 7772 89
imp 7773 2391
all 7774
imp 7775 89
imp 7769 7776
imp 7777 89
imp 7778 89
imp 1115 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 2408 7790
all 7791
= 800 1102
imp 7793 89
all 7794
imp 7795 89
+ 1107 112
= 17 7797
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
imp 7796 7802
imp 7803 89
* 801 417
s 7805
= 7 7806
imp 7807 89
all 7808
imp 7809 89
* 1 7806
+ 7811 5
= 415 7812
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
imp 7810 7817
imp 7818 89
+ 451 148
+ 390 17
+ 7821 223
= 7820 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 1277
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 192 7834
imp 7835 89
imp 1240 7836
imp 7837 89
imp 7838 89
imp 7819 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7844 1186
imp 7845 89
imp 7846 89
imp 1152 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 1706 7855
all 7856
imp 7857 89
imp 7804 7858
imp 7859 89
imp 7860 89
imp 1115 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
ind 2408
spec 7870 51 2935
= 415 1714
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 1712 7879
imp 7880 89
imp 7881 7839
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 1186
imp 7887 89
imp 7888 89
imp 1152 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 1706 7897
all 7898
imp 7899 89
imp 1115 7900
imp 7901 89
imp 7902 89
imp 1115 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 1721 2375
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 1186
imp 7917 89
imp 7918 89
imp 1152 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 1706 7927
all 7928
imp 7929 89
imp 1115 7930
imp 7931 89
imp 7932 89
imp 1115 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
all 7941
= 2201 1724
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 1277
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 192 7954
imp 7955 89
imp 1240 7956
imp 7957 89
imp 7958 89
imp 1721 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 1186
imp 7965 89
imp 7966 89
imp 1152 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 1706 7975
all 7976
imp 7977 89
imp 1115 7978
imp 7979 89
imp 7980 89
imp 1115 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
all 7989
all 7990
spec 1774 112 2935
spec 7991 17 7992
spec 7942 5 7993
spec 7911 1 7994
mp 1771 7874 7995
intro 7996
mp 7872 7873 7997
= 800 2296
imp 7999 89
all 8000
imp 8001 89
+ 2301 112
= 17 8003
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
imp 8002 8008
imp 8009 89
imp 8010 2316
imp 8011 89
imp 8012 89
imp 1115 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 2291 89
all 8025
imp 2125 89
all 8027
= 7 1908
imp 8029 89
all 8030
imp 8031 89
* 1 1908
+ 8033 5
= 304 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8032 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
= 323 843
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
imp 841 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
all 8054
spec 1817 112 2935
spec 8055 17 8056
spec 8044 5 8057
* 1116 304
s 8059
= 7 8060
imp 8061 89
all 8062
imp 8063 89
* 1 8060
+ 8065 5
= 323 8066
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 8064 8071
imp 8072 89
+ 385 148
+ 3256 223
= 8074 8075
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8082 1277
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 192 8087
imp 8088 89
imp 1240 8089
imp 8090 89
imp 8091 89
imp 8073 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
+ 404 264
+ 2268 266
= 8101 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8109 923
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 885 8114
imp 8115 89
imp 884 8116
imp 8117 89
imp 8118 89
all 8119
imp 448 191
imp 448 89
+ 385 232
+ 133 234
= 8123 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
= 266 5
imp 8132 89
all 8133
imp 8134 89
imp 8135 320
imp 8135 89
+ 230 305
= 8138 7263
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 338
imp 8148 89
imp 8150 341
imp 8151 89
imp 8149 8152
imp 8153 89
imp 8137 8154
imp 8155 89
imp 8136 8156
imp 8157 89
imp 8158 89
imp 8131 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8122 8164
imp 8165 89
imp 8121 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
spec 364 1 2935
spec 363 304 8172
spec 8171 231 8173
* 1118 323
s 8175
= 7 8176
imp 8177 89
all 8178
imp 8179 89
* 1 8176
+ 8181 5
= 417 8182
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
imp 8180 8187
imp 8188 89
imp 8189 1741
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
spec 8195 1 2935
= 169 2253
imp 8199 89
all 8200
imp 8201 89
+ 2258 17
= 304 8203
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
imp 8202 8208
imp 8209 89
imp 8210 8119
imp 8211 89
spec 8095 5 2935
mp 8210 2935 2935
mp 8118 8214 2935
intro 8215
mp 8212 8213 8216
intro 8217
mp 8097 8198 8218
intro 8219
mp 8197 2935 8220
intro 8221
gen 8222
mp 8120 8174 8223
intro 8224
dne 8225
mp 8100 2935 8226
intro 8227
gen 8228
mp 8028 8058 8229
intro 8230
dne 8231
s 1118
* 8233 5
s 8234
= 800 8235
imp 8236 89
all 8237
imp 8238 89
* 1 8235
+ 8240 112
= 17 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8239 8246
imp 8247 89
= 7 2671
imp 8249 89
all 8250
imp 8251 89
imp 8252 2550
all 8253
imp 8254 89
imp 8248 8255
imp 8256 89
imp 8257 89
imp 1115 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
spec 8267 59 2935
imp 1133 2553
imp 8271 89
imp 8272 89
imp 1115 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
s 6920
+ 8282 1
= 8283 8235
imp 8284 89
all 8285
imp 8286 89
+ 8240 6920
= 17 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8287 8293
imp 8294 89
imp 8295 8255
imp 8296 89
imp 8297 89
imp 1115 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8097 8306
imp 8281 8307
imp 2819 2796
imp 8309 89
imp 8310 89
imp 1115 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
s 2671
* 8320 5
s 8321
= 2293 8322
imp 8323 89
all 8324
imp 8325 89
* 1 8322
+ 8327 288
= 17 8328
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 8326 8333
imp 8334 89
= 7 3645
imp 8336 89
all 8337
imp 8338 89
imp 8339 2793
all 8340
imp 8341 89
imp 8335 8342
imp 8343 89
imp 8344 89
imp 1115 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8194 8353
imp 8319 8354
all 8355
imp 2184 3747
all 8357
imp 8358 89
imp 2180 8359
imp 8360 89
imp 8361 89
imp 1115 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 2313 3747
all 8371
imp 8372 89
imp 2309 8373
imp 8374 89
imp 8375 89
imp 1115 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 7844 8384
imp 8370 8385
all 8386
all 8387
= 2200 2192
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 2190 8393
imp 8394 89
imp 8395 3993
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 1186
imp 8401 89
imp 8402 89
imp 1152 8403
imp 8404 89
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 2184 8411
all 8412
imp 8413 89
imp 2180 8414
imp 8415 89
imp 8416 89
imp 1115 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
= 404 2259
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 2257 8430
imp 8431 89
imp 8432 2375
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 2313 8411
all 8438
imp 8439 89
imp 2309 8440
imp 8441 89
imp 8442 89
imp 1115 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8437 8451
imp 8425 8452
all 8453
all 8454
all 8455
imp 2199 4222
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 1186
imp 8462 89
imp 8463 89
imp 1152 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 2184 8472
all 8473
imp 8474 89
imp 2180 8475
imp 8476 89
imp 8477 89
imp 1115 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 2266 2221
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 2313 8472
all 8492
imp 8493 89
imp 2309 8494
imp 8495 89
imp 8496 89
imp 1115 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8491 8505
imp 8486 8506
all 8507
all 8508
all 8509
all 8510
= 4434 2204
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 1277
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
imp 192 8523
imp 8524 89
imp 1240 8525
imp 8526 89
imp 8527 89
imp 2199 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 8533 1186
imp 8534 89
imp 8535 89
imp 1152 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 2184 8544
all 8545
imp 8546 89
imp 2180 8547
imp 8548 89
imp 8549 89
imp 1115 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
= 2515 2269
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 1277
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 192 8570
imp 8571 89
imp 1240 8572
imp 8573 89
imp 8574 89
imp 2266 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 2313 8544
all 8581
imp 8582 89
imp 2309 8583
imp 8584 89
imp 8585 89
imp 1115 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8580 8594
imp 8558 8595
all 8596
all 8597
all 8598
all 8599
all 8600
spec 2335 304 2935
spec 8601 231 8602
spec 8511 127 8603
spec 8456 112 8604
spec 8388 17 8605
spec 8356 5 8606
spec 8308 1 8607
mp 2251 8608 2935
mp 2291 8609 2935
mp 2327 8270 8610
intro 8611
mp 8269 2935 8612
intro 8613
gen 8614
mp 8026 8232 8615
intro 8616
dne 8617
mp 8024 2935 8618
intro 8619
gen 8620
mp 2407 2935 8621
intro 8622
dne 8623
intro 8624
gen 8625
mp 7792 7998 8626
gen 8627
gen 8628
gen 8629
gen 8630
mp 2413 7753 8631
intro 8632
s 6932
+ 8634 1
= 8635 8235
imp 8636 89
all 8637
imp 8638 89
+ 8240 6932
= 17 8640
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
imp 8639 8645
imp 8646 89
imp 8647 8255
imp 8648 89
imp 8649 89
imp 1115 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
* 304 231
s 8659
+ 8660 1
= 8661 8322
imp 8662 89
all 8663
imp 8664 89
+ 8327 8659
= 17 8666
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 8665 8671
imp 8672 89
imp 8673 8342
imp 8674 89
imp 8675 89
imp 1115 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
= 169 3888
imp 8685 89
all 8686
imp 8687 89
imp 8041 850
imp 8688 8689
all 8690
all 8691
imp 8692 89
imp 8673 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
s 3645
* 8701 5
s 8702
= 800 8703
imp 8704 89
all 8705
imp 8706 89
* 1 8703
+ 8708 112
= 17 8709
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 8707 8714
imp 8715 89
= 169 4117
imp 8717 89
all 8718
imp 8719 89
imp 2033 850
imp 8720 8721
all 8722
all 8723
imp 8724 89
imp 8716 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
= 415 828
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
imp 826 8738
imp 8739 89
imp 8740 850
imp 820 8741
all 8742
all 8743
imp 8744 89
imp 816 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
all 8753
all 8754
spec 866 5 2935
spec 8755 1 8756
spec 864 801 8757
spec 8733 1876 8758
* 323 304
s 8760
+ 8761 1
= 8762 8703
imp 8763 89
all 8764
imp 8765 89
+ 8708 8760
= 17 8767
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8766 8772
imp 8773 89
= 7 3888
imp 8775 89
all 8776
imp 8777 89
imp 8778 3747
all 8779
imp 8780 89
imp 8774 8781
imp 8782 89
imp 8783 89
imp 1115 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
s 755
+ 8793 1
s 3888
* 8795 5
s 8796
= 8794 8797
imp 8798 89
all 8799
imp 8800 89
* 1 8797
+ 8802 755
= 17 8803
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 8801 8808
imp 8809 89
= 7 4117
imp 8811 89
all 8812
imp 8813 89
imp 8814 4009
all 8815
imp 8816 89
imp 8810 8817
imp 8818 89
imp 8819 89
imp 1115 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
= 112 1108
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 1106 8833
imp 8834 89
= 112 8767
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 8766 8840
imp 8841 89
= 304 1145
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
imp 1143 8847
imp 8848 89
= 304 1178
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
imp 1176 8854
imp 8855 89
imp 8856 89
imp 3736 8857
imp 8858 89
imp 8859 89
imp 8849 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8778 8868
all 8869
imp 8870 89
imp 8842 8871
imp 8872 89
imp 8873 89
imp 8835 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
spec 8826 5 2935
spec 8877 1 2935
* 51 112
s 8882
= 366 8883
imp 8884 89
all 8885
imp 8886 89
* 1 8883
+ 8888 51
= 127 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 8887 8894
imp 8895 89
= 216 2671
imp 8897 89
all 8898
imp 8899 89
= 216 3645
imp 8901 89
all 8902
imp 8903 89
* 51 127
s 8905
= 7 8906
imp 8907 89
all 8908
imp 8909 89
* 1 8906
+ 8911 5
= 231 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 8910 8917
imp 8918 89
* 51 17
s 8920
= 7 8921
imp 8922 89
all 8923
imp 8924 89
* 1 8921
+ 8926 5
= 112 8927
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 8925 8932
imp 8933 89
imp 8919 8934
imp 8904 8935
spec 8691 0 2935
spec 8936 51 8937
spec 1779 304 2935
mp 8900 8938 8939
mp 8896 8940 2935
mp 1115 2935 8941
mp 8673 2935 2935
imp 2951 89
* 799 304
s 8945
= 169 8946
imp 8947 89
all 8948
imp 8949 89
* 1 8946
+ 8951 17
= 323 8952
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 8950 8957
imp 8958 89
* 1170 304
s 8960
= 1169 8961
imp 8962 89
all 8963
imp 8964 89
* 1 8961
+ 8966 69
= 323 8967
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 8965 8972
imp 8973 89
imp 8974 89
imp 2782 8975
imp 8976 89
imp 8977 89
imp 8959 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
all 8984
* 799 323
s 8986
= 169 8987
imp 8988 89
all 8989
imp 8990 89
* 1 8987
+ 8992 17
= 417 8993
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
imp 8991 8998
imp 8999 89
* 1170 323
s 9001
= 1169 9002
imp 9003 89
all 9004
imp 9005 89
* 1 9002
+ 9007 69
= 417 9008
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 9006 9013
imp 9014 89
imp 9015 89
imp 3736 9016
imp 9017 89
imp 9018 89
imp 9000 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 3664 9027
spec 9028 1 2935
mp 2690 9029 2935
* 1116 451
s 9031
= 7 9032
imp 9033 89
all 9034
imp 9035 89
* 1 9032
+ 9037 5
= 2202 9038
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 9036 9043
imp 9044 89
imp 9045 2483
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
* 7754 231
s 9051
= 1169 9052
imp 9053 89
all 9054
imp 9055 89
* 1 9052
+ 9057 69
= 304 9058
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 9056 9063
imp 9064 89
imp 9065 89
imp 9050 9066
imp 9067 89
imp 9068 89
imp 8210 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
= 169 8060
imp 9078 89
all 9079
imp 9080 89
+ 8065 17
= 323 9082
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
imp 9081 9087
imp 9088 89
* 1118 2202
s 9090
= 7 9091
imp 9092 89
all 9093
imp 9094 89
* 1 9091
+ 9096 5
= 2200 9097
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 9095 9102
imp 9103 89
imp 9104 3993
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
* 2294 304
s 9110
= 1169 9111
imp 9112 89
all 9113
imp 9114 89
* 1 9111
+ 9116 69
= 323 9117
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
imp 9115 9122
imp 9123 89
imp 9124 89
imp 9109 9125
imp 9126 89
imp 9127 89
imp 9089 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
= 800 2253
imp 9137 89
all 9138
imp 9139 89
+ 2258 112
= 304 9141
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 9140 9146
imp 9147 89
s 148
+ 9149 1
= 9150 9052
imp 9151 89
all 9152
imp 9153 89
+ 9057 148
= 304 9155
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
imp 9154 9160
imp 9161 89
imp 9162 89
imp 9050 9163
imp 9164 89
imp 9165 89
imp 9148 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
spec 9134 5 2935
spec 9169 1 2935
= 800 4117
imp 9174 89
all 9175
imp 9176 89
= 1212 4346
imp 9178 89
all 9179
imp 9180 89
imp 1721 2266
imp 9181 9182
s 390
= 169 9184
imp 9185 89
all 9186
imp 9187 89
imp 2665 2033
imp 9188 9189
all 9190
spec 9191 17 2935
spec 9183 5 9192
mp 9177 9193 2935
mp 8959 9194 2935
mp 1152 2935 9195
mp 2782 2935 2935
+ 1170 1
= 9198 4117
imp 9199 89
all 9200
imp 9201 89
+ 7754 1
= 9203 4346
imp 9204 89
all 9205
imp 9206 89
* 7754 323
s 9208
= 7 9209
imp 9210 89
all 9211
imp 9212 89
* 1 9209
+ 9214 5
= 417 9215
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
imp 9213 9220
imp 9221 89
= 7 9052
imp 9223 89
all 9224
imp 9225 89
+ 9057 5
= 304 9227
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 9226 9232
imp 9233 89
imp 9222 9234
imp 9207 9235
spec 9191 168 2935
spec 9236 59 9237
= 800 404
imp 9239 89
all 9240
imp 9241 89
= 1212 5
imp 9243 89
all 9244
imp 9245 89
= 9203 6
imp 9247 89
all 9248
imp 9249 89
imp 9246 9250
spec 175 168 2935
spec 9251 415 9252
mp 9242 9253 2935
mp 9202 9238 9254
mp 8974 9255 2935
mp 1185 9197 9256
intro 9257
mp 2784 9196 9258
intro 9259
mp 2787 9173 9260
intro 9261
mp 9171 9172 9262
intro 9263
intro 9264
mp 8974 2935 2935
intro 9266
intro 9267
mp 8976 2935 9268
intro 9269
dne 9270
mp 8974 9265 9271
intro 9272
intro 9197
intro 9274
mp 8976 2935 9275
intro 9276
dne 9277
mp 2782 9273 9278
intro 9279
mp 8977 2935 2935
intro 9281
intro 9282
mp 8979 2935 9283
intro 9284
dne 9285
mp 8977 9280 9286
intro 9287
mp 8959 2935 2935
intro 9289
intro 9290
mp 8979 2935 9291
intro 9292
dne 9293
mp 8959 9288 9294
intro 9295
mp 8980 9296 2935
mp 9136 2935 9297
intro 9298
gen 9299
mp 8982 2935 9300
intro 9301
dne 9302
mp 9077 2935 9303
intro 9304
gen 9305
mp 8985 9030 9306
intro 9307
dne 9308
intro 9309
= 8 417
imp 9311 89
all 9312
imp 9313 89
spec 210 1 2935
spec 209 323 9315
spec 1840 1 2935
spec 1839 323 9317
mp 8339 9318 2935
mp 9314 9316 9319
mp 8944 9320 2935
mp 2690 9310 9321
mp 2793 2935 9322
intro 9323
= 169 1911
imp 9325 89
all 9326
imp 9327 89
* 1 1911
+ 9329 17
= 304 9330
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
imp 9328 9335
imp 9336 89
* 1170 231
s 9338
= 1169 9339
imp 9340 89
all 9341
imp 9342 89
* 1 9339
+ 9344 69
= 304 9345
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
imp 9343 9350
imp 9351 89
imp 9352 89
imp 3736 9353
imp 9354 89
imp 9355 89
imp 9337 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
refl 1
law 9365
subst 376 1 323 2935 9366
* 3888 112
s 9368
= 3887 9369
imp 9370 89
all 9371
imp 9372 89
* 1 9369
+ 9374 417
= 127 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 9373 9380
imp 9381 89
* 4117 385
s 9383
= 7 9384
imp 9385 89
all 9386
imp 9387 89
* 1 9384
+ 9389 5
= 390 9390
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
imp 9388 9395
imp 9396 89
imp 9397 2534
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
s 1566
+ 9403 1
* 8795 112
s 9405
= 9404 9406
imp 9407 89
all 9408
imp 9409 89
* 1 9406
+ 9411 1566
= 127 9412
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 9410 9417
imp 9418 89
imp 9419 89
imp 9402 9420
imp 9421 89
imp 9422 89
imp 9382 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
* 4117 127
s 9429
= 169 9430
imp 9431 89
all 9432
imp 9433 89
* 1 9430
+ 9435 17
= 231 9436
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 9434 9441
imp 9442 89
* 4346 390
s 9444
= 7 9445
imp 9446 89
all 9447
imp 9448 89
* 1 9445
+ 9450 5
= 451 9451
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
imp 9449 9456
imp 9457 89
imp 9458 2777
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
s 4117
* 9464 127
s 9465
= 1169 9466
imp 9467 89
all 9468
imp 9469 89
* 1 9466
+ 9471 69
= 231 9472
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
imp 9470 9477
imp 9478 89
imp 9479 89
imp 9463 9480
imp 9481 89
imp 9482 89
imp 9443 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
spec 9489 304 2935
* 3645 17
s 9491
= 3644 9492
imp 9493 89
all 9494
imp 9495 89
* 1 9492
+ 9497 323
= 112 9498
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 9496 9503
imp 9504 89
* 3888 404
s 9506
= 7 9507
imp 9508 89
all 9509
imp 9510 89
* 1 9507
+ 9512 5
= 385 9513
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
imp 9511 9518
imp 9519 89
imp 191 2960
imp 1253 661
= 323 51
imp 1266 9523
imp 1268 3094
imp 9525 89
imp 9524 9526
imp 9527 89
imp 1255 9528
imp 9529 89
imp 9522 9530
imp 9531 89
imp 9532 89
imp 2211 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 192 9538
imp 9539 89
imp 9521 9540
imp 9541 89
imp 9542 89
imp 9520 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
* 8701 17
s 9549
= 8762 9550
imp 9551 89
all 9552
imp 9553 89
* 1 9550
+ 9555 8760
= 112 9556
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
imp 9554 9561
imp 9562 89
imp 9563 89
imp 9548 9564
imp 9565 89
imp 9566 89
imp 9505 9567
imp 9568 89
spec 9426 231 2935
* 3645 127
s 9571
= 3644 9572
imp 9573 89
all 9574
imp 9575 89
* 1 9572
+ 9577 323
= 231 9578
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 9576 9583
imp 9584 89
= 3887 3645
imp 9586 89
all 9587
imp 9588 89
= 4116 3888
imp 9590 89
all 9591
imp 9592 89
* 3888 231
s 9594
= 7 9595
imp 9596 89
all 9597
imp 9598 89
* 1 9595
+ 9600 5
= 304 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9599 9606
imp 9607 89
= 7 9369
imp 9609 89
all 9610
imp 9611 89
+ 9374 5
= 127 9613
imp 9614 89
all 9615
imp 9616 89
imp 9617 89
imp 9612 9618
imp 9619 89
imp 9608 9620
imp 9593 9621
= 231 2144
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 2142 9627
imp 9628 89
imp 2033 9629
imp 8720 9630
all 9631
spec 9632 323 2935
spec 9622 304 9633
spec 92 2671 2935
mp 9589 9634 9635
mp 9585 9636 2935
mp 9505 2935 9637
mp 9548 2935 2935
mp 9563 9639 2935
intro 9640
mp 9566 9638 9641
intro 9642
mp 9569 9570 9643
intro 9644
mp 9428 9490 9645
intro 9646
subst 9364 323 1 9367 9647
mp 2793 2935 9648
intro 9649
mp 8944 9324 9650
intro 9651
dne 9652
intro 9653
gen 9654
mp 8341 8943 9655
intro 9656
mp 8675 8942 9657
intro 9658
mp 8678 8881 9659
intro 9660
mp 8879 8880 9661
intro 9662
intro 9663
mp 8692 2935 2935
intro 9665
intro 9666
mp 8694 2935 9667
intro 9668
dne 9669
mp 8692 9664 9670
intro 9671
intro 8943
intro 9673
mp 8694 2935 9674
intro 9675
dne 9676
mp 8673 9672 9677
intro 9678
mp 8695 9679 2935
mp 8828 2935 9680
intro 9681
gen 9682
mp 8697 2935 9683
intro 9684
dne 9685
mp 8792 2935 9686
intro 9687
gen 9688
mp 8700 8759 9689
intro 9690
dne 9691
intro 9692
mp 2239 2935 2935
intro 9694
intro 9695
mp 2241 2935 9696
intro 9697
dne 9698
mp 2239 9693 9699
intro 9700
mp 2180 2935 2935
intro 9702
intro 9703
mp 2241 2935 9704
intro 9705
dne 9706
mp 2180 9701 9707
intro 9708
mp 2242 2935 2935
intro 9710
intro 9711
mp 2244 2935 9712
intro 9713
dne 9714
mp 2242 9709 9715
intro 9716
mp 1115 2935 2935
intro 9718
intro 9719
mp 2244 2935 9720
intro 9721
dne 9722
mp 1115 9717 9723
intro 9724
mp 2245 9725 2935
mp 8684 2935 9726
intro 9727
gen 9728
mp 2247 2935 9729
intro 9730
dne 9731
mp 8658 2935 9732
intro 9733
gen 9734
mp 2250 2935 9735
intro 9736
dne 9737
intro 9738
intro 9739
gen 9740
gen 9741
gen 9742
gen 9743
gen 9744
gen 9745
gen 9746
mp 2336 8633 9747
intro 9748
imp 1891 374
imp 220 9750
all 9751
+ 231 17
+ 9753 1
= 9754 5
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 9752 9759
imp 9760 89
imp 9761 89
imp 220 9762
imp 9763 89
imp 9764 89
all 9765
+ 304 112
+ 9767 1
= 9768 5
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 1855 9773
imp 9774 89
imp 9775 89
imp 220 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
spec 1865 113 2935
spec 9781 5 9782
imp 2665 850
imp 2650 9784
all 9785
all 9786
imp 9787 89
imp 2180 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 835 2151
imp 820 9797
all 9798
all 9799
imp 9800 89
all 9801
= 7178 5
imp 9803 89
all 9804
imp 9805 89
= 8 231
imp 9807 89
all 9808
imp 9809 89
imp 9810 374
imp 220 9811
all 9812
= 7368 5
imp 9814 89
all 9815
imp 9816 89
imp 2665 2151
imp 2650 9818
all 9819
all 9820
imp 9821 89
all 9822
imp 9823 89
imp 9817 9824
imp 9813 9825
imp 220 9826
= 7616 5
imp 9828 89
all 9829
imp 9830 89
imp 3639 2151
imp 2018 9832
all 9833
all 9834
imp 9835 89
all 9836
imp 9837 89
imp 9831 9838
imp 1855 9839
imp 220 9840
all 9841
= 7671 5
imp 9843 89
all 9844
imp 9845 89
= 385 2026
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 2024 9851
imp 9852 89
imp 9853 2151
imp 2018 9854
all 9855
all 9856
imp 9857 89
all 9858
imp 9859 89
imp 9846 9860
imp 1855 9861
imp 220 9862
all 9863
all 9864
spec 2164 127 2935
spec 9865 112 9866
spec 9842 17 9867
spec 9827 1 9868
mp 220 9869 2935
mp 9752 9870 2935
= 7178 9753
imp 9872 89
all 9873
imp 9874 89
= 7368 9767
imp 9876 89
all 9877
imp 9878 89
imp 9772 9817
imp 9879 9880
= 7616 17
imp 9882 89
all 9883
imp 9884 89
imp 108 9831
imp 9885 9886
all 9887
+ 127 5
spec 125 127 2935
spec 9888 9889 9890
spec 9881 1 9891
= 9889 9889
spec 9873 5 2935
refl 9889
law 9895
mp 9893 9894 9896
intro 9897
mp 9875 9892 9898
mp 9758 9899 2935
mp 9806 9871 9900
imp 3639 850
imp 3624 9902
all 9903
all 9904
imp 9905 89
imp 1133 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
* 1116 112
s 9915
= 1212 9916
imp 9917 89
all 9918
imp 9919 89
* 1 9916
+ 9921 127
= 5 9922
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
imp 9920 9927
imp 9928 89
= 127 8034
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
imp 8032 9934
imp 9935 89
= 112 8034
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
imp 8032 9941
imp 9942 89
imp 9936 9943
imp 2650 9944
all 9945
all 9946
imp 9947 89
imp 9929 9948
imp 9949 89
imp 9950 89
all 9951
imp 9810 875
imp 220 9953
all 9954
= 8 304
imp 9956 89
all 9957
imp 9958 89
imp 9959 2004
imp 220 9960
all 9961
* 1118 127
s 9963
= 169 9964
imp 9965 89
all 9966
imp 9967 89
* 1 9964
+ 9969 17
= 5 9970
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
imp 9968 9975
imp 9976 89
= 231 2026
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
imp 2024 9982
imp 9983 89
imp 9984 2040
imp 3624 9985
all 9986
all 9987
imp 9988 89
imp 9977 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 1852 9994
imp 9962 9995
imp 2000 9996
imp 1852 1895
imp 220 9998
all 9999
= 5 9330
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
imp 9328 10005
imp 10006 89
= 304 828
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
imp 826 10012
imp 10013 89
= 112 828
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
imp 826 10019
imp 10020 89
imp 10014 10021
imp 2018 10022
all 10023
all 10024
imp 10025 89
imp 10007 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 1891 10031
imp 10000 10032
imp 1887 10033
all 10034
spec 2056 1 2935
spec 2055 5 10036
spec 10035 112 10037
spec 9997 17 10038
mp 1822 10039 2935
mp 9955 10040 2935
= 9768 17
imp 10042 89
all 10043
imp 10044 89
= 113 9767
imp 10046 89
all 10047
imp 10048 89
+ 323 127
= 128 10050
imp 10051 89
all 10052
imp 10053 89
+ 10050 1
= 10055 5
imp 10056 89
all 10057
imp 10058 89
imp 10059 2136
imp 10054 10060
= 7178 17
imp 10062 89
all 10063
imp 10064 89
imp 108 9806
imp 10065 10066
all 10067
spec 125 17 2935
spec 10068 9753 10069
spec 10061 5 10070
+ 17 231
= 10072 9753
spec 10047 231 2935
spec 7415 231 7416
mp 10073 10074 10075
intro 10076
mp 10049 10071 10077
mp 10045 10078 2935
mp 117 10041 10079
imp 3882 850
imp 3867 10081
all 10082
all 10083
imp 10084 89
imp 2686 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
spec 10091 1 2935
imp 2665 9943
imp 2650 10095
all 10096
all 10097
imp 10098 89
imp 9929 10099
imp 10100 89
spec 9909 17 2935
mp 9929 2935 2935
= 800 417
imp 10104 89
all 10105
imp 10106 89
= 7 8946
imp 10108 89
all 10109
imp 10110 89
+ 8951 5
= 231 10112
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
imp 10111 10117
imp 10118 89
= 127 10112
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
imp 10111 10124
imp 10125 89
imp 10119 10126
imp 10107 10127
= 231 828
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 826 10133
imp 10134 89
imp 10014 10135
imp 3867 10136
all 10137
spec 10138 5 2935
spec 10128 1 10139
mp 2650 10140 2935
* 799 415
s 10142
= 7 10143
imp 10144 89
all 10145
imp 10146 89
* 1 10143
+ 10148 5
= 404 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 10147 10154
imp 10155 89
imp 10156 10119
imp 10107 10157
imp 3882 10014
imp 3867 10159
all 10160
spec 10161 5 2935
spec 10158 1 10162
mp 2650 10163 2935
mp 2665 10164 2935
mp 9936 10141 10165
intro 10166
intro 10167
gen 10168
gen 10169
mp 10098 10103 10170
intro 10171
mp 10101 10102 10172
intro 10173
mp 9911 10094 10174
intro 10175
intro 10176
mp 9947 2935 2935
intro 10178
intro 10179
mp 9949 2935 10180
intro 10181
dne 10182
mp 9947 10177 10183
intro 10184
intro 10103
intro 10186
mp 9949 2935 10187
intro 10188
dne 10189
mp 9929 10185 10190
intro 10191
mp 9950 10192 2935
mp 10093 2935 10193
intro 10194
gen 10195
mp 9952 10080 10196
intro 10197
dne 10198
mp 9914 2935 10199
intro 10200
gen 10201
mp 9802 9901 10202
intro 10203
dne 10204
intro 10205
mp 9758 2935 2935
intro 10207
intro 10208
mp 9760 2935 10209
intro 10210
dne 10211
mp 9758 10206 10212
intro 10213
mp 9752 2935 2935
intro 10215
intro 10216
mp 9760 2935 10217
intro 10218
dne 10219
mp 9752 10214 10220
intro 10221
mp 9761 2935 2935
intro 10223
intro 10224
mp 9763 2935 10225
intro 10226
dne 10227
mp 9761 10222 10228
intro 10229
mp 220 2935 2935
intro 10231
intro 10232
mp 9763 2935 10233
intro 10234
dne 10235
mp 220 10230 10236
intro 10237
mp 9764 10238 2935
mp 9796 2935 10239
intro 10240
gen 10241
mp 9766 9783 10242
intro 10243
dne 10244
gen 10245
gen 10246
gen 10247
gen 10248
mp 867 9749 10249
intro 10250
= 169 127
imp 10252 89
all 10253
imp 10254 89
imp 835 9943
imp 10255 10256
all 10257
all 10258
imp 10259 89
all 10260
imp 10261 89
imp 1852 10262
all 10263
= 25 17
imp 10265 89
all 10266
imp 10267 89
spec 10263 5 2935
spec 92 5 2935
mp 10268 10269 10270
intro 10271
= 169 801
imp 10273 89
all 10274
imp 10275 89
imp 10276 10256
all 10277
all 10278
imp 10279 89
all 10280
imp 10281 89
imp 1945 10282
imp 10263 10283
all 10284
= 2 17
imp 10286 89
all 10287
imp 10288 89
= 169 0
imp 10290 89
all 10291
imp 10292 89
imp 10293 2152
all 10294
all 10295
imp 10296 89
all 10297
imp 10298 89
imp 10289 10299
ind 10263
= 0 843
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 841 10306
imp 10307 89
imp 8041 10308
imp 10293 10309
all 10310
all 10311
spec 10297 0 2935
= 169 17
imp 10314 89
all 10315
imp 10316 89
spec 181 5 2935
= 800 0
imp 10319 89
all 10320
imp 10321 89
= 800 5
imp 10323 89
all 10324
imp 10325 89
imp 97 10326
imp 10322 10327
= 1212 17
imp 10329 89
all 10330
imp 10331 89
imp 108 9246
imp 10332 10333
all 10334
spec 125 6 2935
spec 10335 0 10336
spec 10328 5 10337
mp 10293 10338 2935
spec 97 5 2935
mp 10289 10339 10340
mp 10317 10318 10341
intro 10342
dne 10343
intro 10344
intro 10345
gen 10346
gen 10347
mp 10312 10313 10348
intro 10349
intro 10350
mp 10300 10301 10351
mp 1852 2935 2935
= 169 1116
imp 10354 89
all 10355
imp 10356 89
imp 2665 2040
imp 10357 10358
all 10359
all 10360
imp 10361 89
all 10362
imp 10363 89
= 323 10112
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
imp 10111 10369
imp 10370 89
imp 10371 89
all 10372
imp 835 89
all 10374
imp 10375 89
= 415 843
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 841 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
all 10386
spec 1817 231 2935
spec 10387 127 10388
spec 10376 5 10389
= 169 1118
imp 10391 89
all 10392
imp 10393 89
imp 3639 10021
imp 10394 10395
all 10396
all 10397
imp 10398 89
all 10399
imp 10400 89
= 5 8203
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
imp 8202 10406
imp 10407 89
imp 10135 10021
imp 820 10409
all 10410
all 10411
imp 10412 89
imp 10408 10413
imp 10414 89
imp 10415 89
all 10416
= 216 231
imp 10418 89
all 10419
imp 10420 89
= 59 304
imp 10422 89
all 10423
imp 10424 89
imp 9810 10425
imp 220 10426
all 10427
= 5 9082
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
imp 9081 10433
imp 10434 89
= 304 2658
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
imp 2656 10440
imp 10441 89
= 112 2658
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
imp 2656 10447
imp 10448 89
imp 10442 10449
imp 2650 10450
all 10451
all 10452
imp 10453 89
imp 10435 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
imp 9810 10459
imp 10428 10460
imp 10421 10461
= 216 304
imp 10463 89
all 10464
imp 10465 89
imp 1852 1553
imp 220 10467
all 10468
= 5 8993
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 8991 10474
imp 10475 89
= 323 3632
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
imp 3630 10481
imp 10482 89
= 112 3632
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 3630 10488
imp 10489 89
imp 10483 10490
imp 2018 10491
all 10492
all 10493
imp 10494 89
imp 10476 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 9959 10500
imp 10469 10501
imp 10466 10502
all 10503
= 417 2026
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 2024 10509
imp 10510 89
imp 10511 2040
imp 2018 10512
all 10513
all 10514
imp 10515 89
imp 2014 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 1852 10521
imp 2007 10522
imp 2000 10523
all 10524
all 10525
spec 2056 5 2935
spec 10526 112 10527
spec 10504 17 10528
spec 10462 1 10529
mp 1887 10530 2935
= 8 323
imp 10532 89
all 10533
imp 10534 89
imp 10535 10425
imp 220 10536
spec 10537 1 2935
mp 220 10538 2935
= 128 304
imp 10540 89
all 10541
imp 10542 89
= 25 231
imp 10544 89
all 10545
imp 10546 89
imp 9806 108
imp 10547 10548
spec 125 1 2935
spec 124 112 10550
spec 10549 231 10551
mp 1891 10552 2935
mp 10543 10553 2935
mp 9959 10539 10554
intro 10555
intro 10556
gen 10557
mp 1898 10531 10558
= 7616 127
imp 10560 89
all 10561
imp 10562 89
= 25 417
imp 10564 89
all 10565
imp 10566 89
imp 9846 108
imp 10567 10568
spec 124 304 10550
spec 10569 112 10570
imp 1721 9314
= 8 415
imp 10573 89
all 10574
imp 10575 89
imp 2665 10576
all 10577
= 404 843
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
imp 841 10583
imp 10584 89
= 8 404
imp 10586 89
all 10587
imp 10588 89
imp 10585 10589
all 10590
all 10591
spec 2061 304 2935
spec 10592 231 10593
spec 10578 17 10594
spec 10572 1 10595
mp 10371 10596 2935
mp 10535 10571 10597
mp 10563 10598 2935
mp 1891 10559 10599
= 169 2671
imp 10601 89
all 10602
imp 10603 89
imp 3882 10449
imp 10604 10605
all 10606
all 10607
imp 10608 89
all 10609
imp 10610 89
spec 10609 1 2935
= 5 231
imp 10613 89
= 800 323
imp 10615 89
all 10616
imp 10617 89
* 799 417
s 10619
= 7 10620
imp 10621 89
all 10622
imp 10623 89
* 1 10620
+ 10625 5
= 304 10626
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
imp 10624 10631
imp 10632 89
= 127 10626
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
imp 10624 10638
imp 10639 89
imp 10633 10640
imp 10618 10641
= 231 3632
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 3630 10647
imp 10648 89
imp 10483 10649
imp 3624 10650
all 10651
spec 10652 5 2935
spec 10642 1 10653
mp 820 10654 2935
imp 1167 10633
imp 10618 10656
imp 4111 10483
imp 3624 10658
all 10659
spec 10660 5 2935
spec 10657 1 10661
mp 820 10662 2935
mp 3639 10663 2935
mp 10135 10655 10664
intro 10665
= 25 304
imp 10667 89
all 10668
imp 10669 89
= 17 1
imp 10671 89
imp 10672 10326
imp 121 10673
spec 210 5 2935
spec 10674 231 10675
= 800 6
imp 10677 89
all 10678
imp 10679 89
imp 10680 121
spec 1840 5 2935
spec 10681 231 10682
mp 10394 10683 2935
mp 10670 10676 10684
mp 10614 10685 2935
mp 820 10666 10686
mp 10021 2935 10687
intro 10688
* 6 417
s 10690
= 169 10691
imp 10692 89
all 10693
imp 10694 89
* 1 10691
+ 10696 17
= 127 10697
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 10695 10702
imp 10703 89
refl 5
law 10705
subst 876 5 231 2935 10706
* 1118 415
s 10708
= 7 10709
imp 10710 89
all 10711
imp 10712 89
* 1 10709
+ 10714 5
= 404 10715
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 10713 10720
imp 10721 89
* 2671 417
s 10723
= 7 10724
imp 10725 89
all 10726
imp 10727 89
* 1 10724
+ 10729 5
= 127 10730
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 10728 10735
imp 10736 89
= 1212 10709
imp 10738 89
all 10739
imp 10740 89
+ 10714 127
= 404 10742
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
imp 10741 10747
imp 10748 89
* 2671 404
s 10750
= 1117 10751
imp 10752 89
all 10753
imp 10754 89
* 1 10751
+ 10756 231
= 385 10757
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
imp 10755 10762
imp 10763 89
= 7 10751
imp 10765 89
all 10766
imp 10767 89
+ 10756 5
= 385 10769
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
imp 10768 10774
imp 10775 89
= 127 1
imp 10776 10777
imp 10764 10778
* 3645 385
s 10780
= 169 10781
imp 10782 89
all 10783
imp 10784 89
* 1 10781
+ 10786 17
= 390 10787
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
imp 10785 10792
imp 10793 89
= 7 10781
imp 10795 89
all 10796
imp 10797 89
+ 10786 5
= 390 10799
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
imp 10798 10804
imp 10805 89
imp 10806 104
imp 10794 10807
all 10808
= 169 3666
imp 10810 89
all 10811
imp 10812 89
+ 3671 17
= 451 10814
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
imp 10813 10819
imp 10820 89
imp 3679 104
imp 10821 10822
all 10823
all 10824
= 2202 1145
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
imp 1143 10830
imp 10831 89
= 2202 2118
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 2117 10837
imp 10838 89
imp 10839 104
imp 10832 10840
all 10841
all 10842
all 10843
spec 2131 415 2935
spec 10844 417 10845
spec 10825 231 10846
spec 10809 112 10847
spec 10779 1 10848
mp 10749 10849 2935
mp 10722 10850 2935
subst 10737 112 1 10851 2935
intro 10852
* 6 404
s 10854
= 169 10855
imp 10856 89
all 10857
imp 10858 89
* 1 10855
+ 10860 17
= 385 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 10859 10866
imp 10867 89
refl 231
law 10869
subst 1554 231 5 10707 10870
subst 10868 5 231 10871 2935
mp 10722 10853 10872
subst 10704 231 5 10707 10873
mp 10021 2935 10874
intro 10875
mp 10614 10689 10876
intro 10877
dne 10878
intro 10879
intro 10880
gen 10881
gen 10882
mp 10398 10612 10883
intro 10884
intro 10885
mp 10412 2935 2935
intro 10887
intro 10888
mp 10414 2935 10889
intro 10890
dne 10891
mp 10412 10886 10892
intro 10893
mp 10408 2935 2935
intro 10895
intro 10896
mp 10414 2935 10897
intro 10898
dne 10899
mp 10408 10894 10900
intro 10901
mp 10415 10902 2935
mp 10611 2935 10903
intro 10904
gen 10905
mp 10417 10600 10906
intro 10907
dne 10908
mp 10401 2935 10909
intro 10910
gen 10911
mp 10373 10390 10912
intro 10913
dne 10914
mp 10364 2935 10915
intro 10916
gen 10917
mp 10261 10353 10918
intro 10919
dne 10920
intro 10921
= 25 168
imp 10923 89
all 10924
imp 10925 89
imp 186 108
imp 10926 10927
spec 124 193 10550
spec 10928 17 10929
spec 102 1 2935
mp 102 10930 10931
mp 1945 10932 2935
mp 1852 10922 10933
intro 10934
intro 10935
gen 10936
mp 10285 10352 10937
mp 10264 10272 10938
intro 10939
intro 10940
intro 10941
gen 10942
gen 10943
gen 10944
gen 10945
mp 2165 10251 10946
intro 10947
+ 1977 5
= 10949 231
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 2117 10954
imp 10955 89
+ 1977 17
= 10957 231
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 1143 10962
imp 10963 89
* 2253 1
+ 10965 112
= 10966 304
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
imp 9140 10971
imp 10972 89
+ 10965 5
= 10974 304
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
imp 2257 10979
imp 10980 89
imp 10981 10671
imp 10973 10982
* 8060 1
+ 10984 17
= 10985 323
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 9081 10990
imp 10991 89
+ 10984 5
= 10993 323
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 8064 10998
imp 10999 89
imp 11000 104
imp 10992 11001
all 11002
= 2088 417
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
imp 2087 11008
imp 11009 89
= 1786 417
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
imp 1784 11015
imp 11016 89
imp 11017 104
imp 11010 11018
all 11019
all 11020
spec 2107 127 2935
spec 11021 836 11022
spec 11003 5 11023
spec 10983 1 11024
imp 2266 10981
* 2020 1
+ 11027 5
= 11028 323
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
imp 2024 11033
imp 11034 89
imp 2033 11035
all 11036
= 417 843
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
imp 841 11042
imp 11043 89
= 1800 417
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
imp 841 11049
imp 11050 89
imp 11044 11051
all 11052
all 11053
spec 2112 127 2935
spec 11054 112 11055
spec 11037 17 11056
spec 11026 5 11057
mp 1152 11058 2935
mp 10964 11025 11059
spec 11026 1 11057
mp 2125 11061 2935
mp 10956 11060 11062
intro 11063
intro 11064
gen 11065
gen 11066
gen 11067
gen 11068
gen 11069
mp 2132 10948 11070
intro 11071
mp 841 2935 2935
intro 11073
intro 11074
mp 849 2935 11075
intro 11076
dne 11077
mp 841 2935 11078
mp 847 2935 2935
intro 11080
intro 11081
mp 849 2935 11082
intro 11083
dne 11084
spec 10959 1 2935
* 1139 5
+ 11087 17
= 11088 1
= 1 231
refl 127
law 11091
subst 11090 127 843 2935 11092
= 11088 42
= 1977 1144
spec 66 837 2935
spec 11095 1 11096
refl 1800
law 11098
subst 11094 1799 842 11097 11099
subst 11089 843 127 11093 11100
mp 1801 11086 11101
intro 11102
mp 10961 2935 11103
intro 11104
gen 11105
mp 846 11085 11106
intro 11107
dne 11108
mp 1804 11079 11109
intro 11110
intro 11111
gen 11112
gen 11113
gen 11114
gen 11115
mp 2113 11072 11116
intro 11117
imp 2074 89
all 11119
= 112 17
+ 802 17
= 2070 11122
= 7094 7414
= 127 112
imp 11124 11125
= 7179 13
= 231 5
imp 11127 11128
all 11129
spec 46 112 2935
spec 11130 17 11131
spec 11126 802 11132
* 1116 17
+ 11134 127
= 11135 1
= 304 1
* 1116 1
+ 11138 112
+ 11134 112
= 11139 11140
imp 1852 10671
imp 121 11142
spec 214 5 2935
spec 11143 1 11144
= 800 1116
imp 11146 89
all 11147
imp 11148 89
= 1212 1118
imp 11150 89
all 11151
imp 11152 89
+ 2166 112
= 11154 304
+ 11138 127
= 11156 304
imp 11157 204
imp 11155 11158
imp 11153 11159
= 1117 2671
imp 11161 89
all 11162
imp 11163 89
+ 1119 127
= 11165 323
* 1118 1
+ 11167 231
= 11168 323
imp 11169 204
imp 11166 11170
imp 11164 11171
all 11172
= 2670 3645
imp 11174 89
all 11175
imp 11176 89
+ 2672 231
= 11178 417
* 2671 1
+ 11180 17
= 11181 417
imp 11182 204
imp 11179 11183
imp 11177 11184
all 11185
all 11186
= 1212 3888
imp 11188 89
all 11189
imp 11190 89
+ 3646 112
= 11192 415
* 3645 1
+ 11194 17
= 11195 415
imp 11196 204
imp 11193 11197
imp 11191 11198
all 11199
all 11200
all 11201
= 2070 404
= 2073 404
imp 11204 204
imp 11203 11205
imp 2069 11206
all 11207
all 11208
all 11209
all 11210
spec 2082 231 2935
spec 11211 127 11212
spec 11202 17 11213
spec 11187 112 11214
spec 11173 1 11215
spec 11160 5 11216
mp 11149 11217 2935
mp 2074 11218 2935
mp 2071 11219 2935
mp 108 11145 11220
= 1117 1118
imp 11222 89
all 11223
imp 11224 89
= 11135 304
= 11139 304
imp 11227 1852
imp 11226 11228
imp 11225 11229
= 2670 2671
imp 11231 89
all 11232
imp 11233 89
+ 1119 231
= 11235 323
+ 11167 127
= 11237 323
imp 11238 204
imp 11236 11239
imp 11234 11240
all 11241
= 3644 3645
imp 11243 89
all 11244
imp 11245 89
+ 2672 304
= 11247 417
imp 11248 11183
imp 11246 11249
all 11250
all 11251
spec 11202 112 11213
spec 11252 17 11253
spec 11242 5 11254
spec 11230 1 11255
mp 2069 11256 2935
mp 2071 11257 2935
mp 2074 11258 2935
mp 204 11221 11259
subst 876 5 1 11260 10706
subst 376 1 5 11261 9366
refl 11122
law 11263
subst 11141 5 1 11262 11264
= 1 11154
refl 2073
law 11267
subst 11266 2073 231 2935 11268
subst 11137 2073 11122 11265 11269
subst 11136 231 11122 11270 2935
mp 11123 11133 11271
mp 11121 2935 11272
intro 11273
gen 11274
mp 11120 2935 11275
intro 11276
dne 11277
mp 37 2935 11278
intro 11279
gen 11280
mp 2091 2935 11281
intro 11282
dne 11283
intro 11284
mp 2099 2935 2935
intro 11286
intro 11287
mp 2101 2935 11288
intro 11289
dne 11290
mp 2099 11285 11291
intro 11292
mp 1784 2935 2935
intro 11294
intro 11295
mp 2101 2935 11296
intro 11297
dne 11298
mp 1784 11293 11299
intro 11300
mp 2102 11301 2935
intro 11302
mp 2092 2935 2935
intro 11304
intro 11305
mp 2094 2935 11306
intro 11307
dne 11308
mp 2092 11303 11309
intro 11310
mp 2087 2935 2935
intro 11312
intro 11313
mp 2094 2935 11314
intro 11315
dne 11316
mp 2087 11311 11317
intro 11318
mp 2095 11319 2935
intro 11320
intro 11321
gen 11322
gen 11323
gen 11324
gen 11325
mp 2108 11118 11326
intro 11327
s 11135
+ 11329 1
= 11330 11135
imp 11331 89
all 11332
imp 11333 89
spec 181 2070 2935
+ 11154 1
= 11336 11135
imp 11337 89
all 11338
imp 11339 89
= 11330 11154
imp 11341 89
all 11342
imp 11343 89
* 1118 112
+ 11345 231
s 11346
+ 11347 1
* 1118 17
+ 11349 127
= 11348 11350
imp 11351 89
all 11352
imp 11353 89
+ 11350 1
= 11355 5
imp 11356 89
all 11357
imp 11358 89
= 11348 5
imp 11360 89
all 11361
imp 11362 89
imp 11359 11363
imp 11354 11364
* 2671 127
+ 11366 304
s 11367
+ 11368 1
= 11369 17
imp 11370 89
all 11371
imp 11372 89
= 11369 5
imp 11374 89
all 11375
imp 11376 89
imp 108 11377
imp 11373 11378
all 11379
s 2070
spec 125 11381 2935
spec 11380 2073 11382
spec 11365 2070 11383
+ 11134 1116
+ 11385 1
= 11386 11154
imp 11387 89
all 11388
imp 11389 89
= 11330 11385
imp 11391 89
all 11392
imp 11393 89
+ 11345 1118
= 11348 11395
imp 11396 89
all 11397
imp 11398 89
+ 11395 1
= 11400 5
imp 11401 89
all 11402
imp 11403 89
imp 11404 11363
imp 11399 11405
+ 802 801
spec 11380 11407 11382
spec 11406 2073 11408
+ 11134 801
+ 11410 1
= 11411 11385
imp 11412 89
all 11413
imp 11414 89
= 11330 11410
imp 11416 89
all 11417
imp 11418 89
+ 11345 1116
= 11348 11420
imp 11421 89
all 11422
imp 11423 89
+ 11420 1
= 11425 5
imp 11426 89
all 11427
imp 11428 89
imp 11429 11363
imp 11424 11430
+ 802 799
spec 11380 11432 11382
spec 11431 11407 11433
= 11381 11432
= 11329 1
imp 11436 11363
spec 110 11381 2935
spec 11437 11432 11438
= 1 11410
addS 802 112
law 11441
refl 11432
law 11443
subst 11440 11432 11381 11442 11444
mp 11435 11439 11445
mp 11419 11434 11446
+ 11134 1
= 11448 11134
imp 11449 89
all 11450
imp 11451 89
+ 11345 1
= 11453 11345
imp 11454 89
all 11455
imp 11456 89
= 1117 5
imp 11458 89
all 11459
imp 11460 89
+ 11345 5
= 11425 11462
imp 11463 89
all 11464
imp 11465 89
imp 11461 11466
imp 11457 11467
+ 11366 1
= 11469 11366
imp 11470 89
all 11471
imp 11472 89
+ 11366 17
+ 11474 1
+ 11366 5
= 11475 11476
imp 11477 89
all 11478
imp 11479 89
imp 108 11480
imp 11473 11481
all 11482
* 3645 231
+ 11484 1
= 11485 112
imp 11486 89
all 11487
imp 11488 89
+ 11484 17
+ 11490 1
= 11491 135
imp 11492 89
all 11493
imp 11494 89
imp 108 11495
imp 11489 11496
all 11497
all 11498
spec 144 802 2935
spec 11499 802 11500
spec 11483 799 11501
spec 11468 801 11502
spec 92 802 2935
mp 11452 11503 11504
mp 2069 11505 2935
mp 11415 11447 11506
mp 11394 11409 11507
+ 2166 1
= 11509 11154
imp 11510 89
all 11511
imp 11512 89
= 11386 2166
imp 11514 89
all 11515
imp 11516 89
= 11400 11349
imp 11518 89
all 11519
imp 11520 89
+ 11349 1
= 11522 5
imp 11523 89
all 11524
imp 11525 89
imp 11526 11404
imp 11521 11527
+ 11366 2671
+ 11529 1
= 11530 17
imp 11531 89
all 11532
imp 11533 89
= 11530 5
imp 11535 89
all 11536
imp 11537 89
imp 108 11538
imp 11534 11539
all 11540
spec 125 11407 2935
spec 11541 2072 11542
spec 11528 2073 11543
* 1116 168
+ 11545 1
= 11546 2166
imp 11547 89
all 11548
imp 11549 89
= 11386 11545
imp 11551 89
all 11552
imp 11553 89
* 1118 799
= 11400 11555
imp 11556 89
all 11557
imp 11558 89
+ 11555 1
= 11560 5
imp 11561 89
all 11562
imp 11563 89
imp 11564 11404
imp 11559 11565
* 801 6
spec 11541 11567 11542
spec 11566 2072 11568
= 11407 11567
= 11385 1
imp 11571 11404
spec 110 11407 2935
spec 11572 11567 11573
= 1 11545
mulS 801 5
law 11576
refl 11567
law 11578
subst 11575 11567 11407 11577 11579
mp 11570 11574 11580
mp 11554 11569 11581
= 1117 1116
imp 11583 89
all 11584
imp 11585 89
= 2670 1118
imp 11587 89
all 11588
imp 11589 89
= 11560 1119
imp 11591 89
all 11592
imp 11593 89
imp 10326 11594
imp 11590 11595
= 3644 2671
imp 11597 89
all 11598
imp 11599 89
* 2671 17
+ 11601 1
= 11602 2672
imp 11603 89
all 11604
imp 11605 89
imp 108 11606
imp 11600 11607
all 11608
= 3887 112
imp 11610 89
all 11611
imp 11612 89
+ 9491 1
= 11614 148
imp 11615 89
all 11616
imp 11617 89
imp 108 11618
imp 11613 11619
all 11620
all 11621
spec 157 801 2935
spec 11622 801 11623
spec 11609 6 11624
spec 11596 1 11625
spec 92 801 2935
mp 11586 11626 11627
mp 186 11628 2935
mp 11550 11582 11629
mp 11517 11544 11630
= 2073 2073
spec 11511 17 2935
mp 11632 11633 11268
intro 11634
mp 11513 11631 11635
mp 11390 11508 11636
mp 11344 11384 11637
= 2073 2070
= 11154 1
imp 11640 11359
spec 110 2073 2935
spec 11641 2070 11642
= 1 11135
refl 2070
law 11645
subst 11644 2070 231 2935 11646
subst 11640 231 2070 11647 2935
mp 11639 11643 11648
mp 11340 11638 11649
mp 11334 11335 11650
intro 11651
imp 204 89
spec 2064 1 2935
spec 2063 5 11654
mp 11653 11655 2935
mp 186 11652 11656
intro 11657
dne 11658
intro 11659
intro 11660
intro 11661
gen 11662
gen 11663
gen 11664
gen 11665
gen 11666
gen 11667
mp 2083 11328 11668
intro 11669
imp 376 89
spec 209 5 9315
imp 1856 1852
spec 206 5 2935
spec 11673 1 11674
mp 200 11675 2935
mp 204 11672 11676
imp 10671 121
spec 110 5 2935
spec 11678 1 11679
subst 376 1 5 2935 9366
mp 104 11680 11681
mp 108 2935 11682
intro 11683
mp 11671 11677 11684
intro 11685
gen 11686
gen 11687
mp 2065 11670 11688
intro 11689
+ 5 842
= 11691 127
spec 10545 842 2935
* 5 1139
+ 17 11694
= 11695 1
= 25 42
spec 15 5 2935
spec 11697 842 11698
subst 11696 843 127 11093 11699
mp 11692 11693 11700
intro 11701
mp 10547 2935 11702
intro 11703
gen 11704
mp 846 11085 11705
intro 11706
dne 11707
intro 11708
gen 11709
gen 11710
gen 11711
gen 11712
mp 2062 11690 11713
intro 11714
= 7 127
imp 11716 89
all 11717
imp 11718 89
* 6 231
s 11720
* 11721 1
* 2253 17
s 11723
= 11722 11724
imp 11725 89
all 11726
imp 11727 89
imp 11719 11728
all 11729
imp 11730 89
all 11731
imp 204 1895
imp 220 11733
all 11734
* 6 304
s 11736
* 11737 1
* 8946 17
s 11739
= 11738 11740
imp 11741 89
all 11742
imp 11743 89
imp 1945 11744
all 11745
imp 11746 89
all 11747
imp 11748 89
imp 11735 11749
imp 1887 11750
spec 1962 17 2935
spec 11751 5 11752
mp 2000 11753 2935
mp 2007 11754 2935
= 5 9141
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
imp 9140 11760
imp 11761 89
imp 835 10021
imp 820 11763
all 11764
all 11765
imp 11766 89
imp 11762 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
s 11087
* 1138 231
+ 11774 17
* 11773 11775
+ 231 11776
= 11777 1145
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 1143 11782
imp 11783 89
* 8060 112
s 11785
* 8059 323
+ 11787 127
* 11786 11788
+ 323 11789
= 11790 2026
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
imp 2024 11795
imp 11796 89
imp 2033 11797
imp 2018 11798
all 11799
all 11800
imp 11801 89
imp 11784 11802
imp 11803 89
s 1799
* 836 127
+ 11806 5
* 11805 11807
+ 127 11808
spec 11770 11809 2935
= 25 1138
imp 11811 89
all 11812
imp 11813 89
imp 121 10680
spec 175 5 2935
spec 11815 836 11816
= 128 1138
imp 11818 89
all 11819
imp 11820 89
= 25 127
imp 11822 89
all 11823
imp 11824 89
= 113 231
imp 11826 89
all 11827
imp 11828 89
imp 9806 121
imp 11829 11830
= 128 17
imp 11832 89
all 11833
imp 11834 89
imp 108 2136
imp 11835 11836
all 11837
spec 125 5 2935
spec 11838 112 11839
spec 11831 836 11840
mp 11825 11841 2935
+ 8905 1
= 11843 1138
imp 11844 89
all 11845
imp 11846 89
= 128 8905
imp 11848 89
all 11849
imp 11850 89
* 51 231
= 7178 11852
imp 11853 89
all 11854
imp 11855 89
+ 11852 1
= 11857 5
imp 11858 89
all 11859
imp 11860 89
imp 11861 9806
imp 11856 11862
= 7368 17
imp 11864 89
all 11865
imp 11866 89
imp 108 9817
imp 11867 11868
all 11869
spec 125 112 2935
spec 11870 8882 11871
spec 11863 836 11872
= 112 8882
imp 10777 9806
spec 110 112 2935
spec 11875 8882 11876
= 1 8905
spec 56 112 2935
refl 8882
law 11880
subst 11878 8882 112 11879 11881
mp 11874 11877 11882
mp 11851 11873 11883
= 128 127
imp 11885 89
all 11886
imp 11887 89
= 216 799
imp 11889 89
all 11890
imp 11891 89
= 216 801
imp 11893 89
all 11894
imp 11895 89
= 11857 802
imp 11897 89
all 11898
imp 11899 89
imp 9806 11900
imp 11896 11901
= 216 1116
imp 11903 89
all 11904
imp 11905 89
+ 8920 1
= 11907 2166
imp 11908 89
all 11909
imp 11910 89
imp 108 11911
imp 11906 11912
all 11913
= 11907 148
imp 11915 89
all 11916
imp 11917 89
imp 108 11918
imp 2000 11919
all 11920
all 11921
spec 157 51 2935
spec 11922 168 11923
spec 11914 112 11924
spec 11902 112 11925
spec 1779 17 2935
mp 11892 11926 11927
spec 92 112 2935
mp 11888 11928 11929
mp 11847 11884 11930
mp 11821 11842 11931
mp 11814 11817 11932
mp 1143 2935 11933
* 1 11807
+ 11935 127
* 11936 837
+ 11937 5
= 11809 11938
spec 11779 11936 2935
s 1977
* 11941 11775
+ 231 11942
* 1 11775
+ 11944 231
* 11945 1139
+ 11946 17
= 11943 11947
s 10965
* 2252 304
+ 11950 5
* 11949 11951
+ 304 11952
* 1 11951
+ 11954 304
* 11955 2253
+ 11956 5
= 11953 11957
all 11958
s 10984
* 8059 17
+ 11961 5
* 11960 11962
+ 17 11963
* 1 11962
+ 11965 17
* 11966 8060
+ 11967 5
= 11964 11968
all 11969
all 11970
spec 1975 836 2935
spec 11971 127 11972
spec 11959 5 11973
spec 11948 1 11974
mp 11939 11940 11975
intro 11976
mp 11781 11934 11977
intro 11978
mp 11784 2935 11979
= 11027 11789
imp 11981 89
all 11982
imp 11983 89
* 8987 1
= 11985 5
imp 11986 89
all 11987
imp 11988 89
+ 417 5
= 11990 8993
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 8991 11995
imp 11996 89
imp 11989 11997
imp 9000 11998
+ 11950 112
* 11724 12000
= 169 7806
imp 12002 89
all 12003
imp 12004 89
+ 7811 17
= 415 12006
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 12005 12011
imp 12012 89
* 7806 1
= 12014 5
imp 12015 89
all 12016
imp 12017 89
+ 415 5
= 12019 12006
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
imp 12005 12024
imp 12025 89
imp 12018 12026
imp 12013 12027
all 12028
= 169 10143
imp 12030 89
all 12031
imp 12032 89
+ 10148 17
= 404 12034
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
imp 12033 12039
imp 12040 89
* 10143 1
= 12042 5
imp 12043 89
all 12044
imp 12045 89
+ 404 5
= 12047 12034
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
imp 12033 12052
imp 12053 89
imp 12046 12054
imp 12041 12055
all 12056
all 12057
= 385 1145
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
imp 1143 12063
imp 12064 89
+ 385 5
= 12066 1145
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
imp 1143 12071
imp 12072 89
imp 1981 12073
imp 12065 12074
all 12075
all 12076
all 12077
spec 1995 304 2935
spec 12078 231 12079
spec 12058 5 12080
spec 12029 1 12081
spec 11999 12001 12082
mp 2033 12083 2935
= 11027 11786
imp 12085 89
all 12086
imp 12087 89
* 8176 127
s 12089
= 11985 12090
imp 12091 89
all 12092
imp 12093 89
* 12090 5
= 11985 12095
imp 12096 89
all 12097
imp 12098 89
imp 12094 12099
= 12014 17
imp 12101 89
all 12102
imp 12103 89
= 12014 69
imp 12105 89
all 12106
imp 12107 89
imp 12104 12108
all 12109
spec 1837 11721 2935
spec 12110 11724 12111
spec 12100 12000 12112
* 6 323
s 12114
* 12115 1
= 12116 12090
imp 12117 89
all 12118
imp 12119 89
imp 2184 12120
spec 12121 5 2935
mp 2018 12122 2935
mp 12088 12113 12123
mp 11984 12084 12124
intro 12125
intro 12126
gen 12127
gen 12128
mp 11801 11980 12129
intro 12130
mp 11804 11810 12131
intro 12132
mp 11772 2935 12133
intro 12134
gen 12135
mp 11732 11755 12136
intro 12137
dne 12138
intro 12139
intro 12140
intro 12141
gen 12142
gen 12143
gen 12144
gen 12145
mp 2057 11715 12146
intro 12147
mp 1143 2935 2935
intro 12149
intro 12150
mp 1151 2935 12151
intro 12152
dne 12153
mp 1143 2935 12154
mp 1149 2935 2935
intro 12156
intro 12157
mp 1151 2935 12158
intro 12159
dne 12160
= 720 9141
imp 12162 89
all 12163
imp 12164 89
= 10965 17
imp 12166 89
all 12167
+ 323 112
+ 8065 127
= 12169 12170
imp 12171 89
all 12172
imp 12173 89
* 8 2253
+ 12175 112
= 720 12176
spec 12172 8 2935
* 18 8060
+ 12179 127
= 7414 12180
* 5 2253
+ 12182 112
refl 304
law 12184
subst 2951 304 12183 2935 12185
* 17 8060
+ 12187 127
+ 12188 1
= 12189 12180
= 1 112
* 8060 5
= 1 12192
refl 10965
law 12194
subst 12193 10965 17 2935 12195
refl 17
law 12197
subst 12191 17 10965 12196 12198
+ 12188 12192
= 12200 1
* 127 231
* 1 12202
* 5 12202
+ 7116 112
+ 12204 12205
+ 5 12206
+ 6998 12207
+ 12203 12208
+ 1 12209
= 1 12180
= 12180 1
+ 12204 7116
+ 5 12213
+ 6998 12214
+ 12203 12215
+ 1 12216
+ 12217 112
* 231 304
* 5 12219
* 17 12219
+ 12221 3170
+ 17 12222
+ 7000 12223
+ 12220 12224
+ 5 12225
+ 12226 127
= 12227 1
+ 12216 112
+ 1 12229
+ 12225 127
+ 5 12231
= 12232 8
= 12231 1
+ 12215 112
+ 12203 12235
+ 12224 127
+ 12220 12237
+ 12220 1
= 12238 12239
= 12237 1
+ 12214 112
+ 6998 12242
+ 12223 127
+ 7000 12244
+ 7000 1
= 12245 12246
= 12244 1
+ 12213 112
+ 5 12249
+ 12222 127
+ 17 12251
= 12252 25
+ 12222 1
+ 3170 1
+ 12221 12255
= 12254 12256
* 304 323
* 112 12258
+ 12259 5
+ 12260 1
+ 12259 8
= 12261 12262
all 12263
spec 23 12204 2935
spec 12264 7116 12265
spec 12257 112 12266
refl 12250
law 12268
subst 12253 12249 12206 12267 12269
+ 12223 1
+ 17 12254
= 12271 12272
+ 112 8
= 159 12274
all 12275
spec 23 5 2935
spec 12276 12213 12277
spec 12273 112 12278
subst 12248 12250 12207 12270 12279
refl 12243
law 12281
subst 12247 12242 12207 12280 12282
+ 12224 1
+ 7000 12271
= 12284 12285
+ 7081 1
+ 7080 8
= 12287 12288
all 12289
spec 23 6998 2935
spec 12290 12214 12291
spec 12286 112 12292
subst 12241 12243 12208 12283 12293
refl 12236
law 12295
subst 12240 12235 12208 12294 12296
+ 12225 1
+ 12220 12284
= 12298 12299
* 17 12258
+ 12301 5
+ 12302 1
+ 12301 8
= 12303 12304
all 12305
spec 23 12203 2935
spec 12306 12215 12307
spec 12300 112 12308
subst 12234 12236 12209 12297 12309
refl 12230
law 12311
subst 12233 12229 12209 12310 12312
+ 12226 1
+ 5 12298
= 12314 12315
spec 23 1 2935
spec 22 12216 12317
spec 12316 112 12318
subst 12228 12230 12210 12313 12319
= 12180 7094
= 12179 1
+ 12202 231
+ 51 12323
* 13 12324
+ 5 17
+ 12219 304
+ 51 12327
* 12326 12328
= 12329 1
+ 12203 6998
+ 1 12331
+ 12332 12214
+ 12220 7000
+ 5 12334
+ 12335 12223
= 12336 1
+ 12331 12214
+ 1 12338
+ 12334 12223
+ 5 12340
= 12341 8
+ 12334 1
+ 12220 12246
= 12343 12344
spec 12306 6998 12307
spec 12345 12214 12346
refl 12339
law 12348
subst 12342 12338 12216 12347 12349
+ 12335 1
+ 5 12343
= 12351 12352
spec 22 12331 12317
spec 12353 12214 12354
subst 12337 12339 12217 12350 12355
* 1 12324
* 5 12324
+ 12357 12358
* 5 12328
* 17 12328
+ 12360 12361
= 12362 1
+ 12332 12358
+ 12335 12361
= 12365 12351
= 12361 1
* 5 51
* 5 12323
+ 12368 12369
* 17 51
* 17 12327
+ 12371 12372
= 12373 1
+ 5 12369
+ 17 12372
= 12376 25
+ 12219 1
* 17 12378
+ 12221 70
= 12379 12380
* 112 8
+ 148 223
= 12382 12383
all 12384
spec 74 5 2935
spec 12385 12202 12386
spec 12381 231 12387
refl 12375
law 12389
subst 12377 12369 12213 12388 12390
+ 1 12372
= 12373 12392
spec 53 5 2935
refl 12370
law 12395
subst 12393 12368 5 12394 12396
subst 12374 12375 12214 12391 12397
* 17 216
+ 12371 70
= 12399 12400
spec 12385 51 12386
spec 12401 12323 12402
subst 12367 12370 12214 12398 12403
refl 12364
law 12405
subst 12366 12358 12214 12404 12406
+ 1 12361
= 12362 12408
= 12360 1
* 1 12323
+ 52 12411
* 5 12327
+ 12368 12413
= 12414 1
+ 1 12411
+ 5 12413
= 12417 8
* 5 12378
+ 12220 59
= 12419 12420
spec 74 1 2935
spec 73 12202 12422
spec 12421 231 12423
refl 12416
law 12425
subst 12418 12411 12331 12424 12426
+ 1 12413
= 12414 12428
spec 53 1 2935
refl 12412
law 12431
subst 12429 52 1 12430 12432
subst 12415 12416 12332 12427 12433
* 5 216
+ 12368 59
= 12435 12436
spec 73 51 12422
spec 12437 12323 12438
subst 12410 12412 12332 12434 12439
refl 12359
law 12441
subst 12409 12357 12332 12440 12442
subst 12363 12364 12333 12407 12443
* 12326 1
+ 59 70
= 12445 12446
spec 80 1 2935
spec 79 5 12448
spec 12447 12324 12449
subst 12330 12359 12333 12444 12450
subst 12330 12333 12217 12356 12451
* 13 2253
* 12326 8060
= 12454 12445
= 8060 1
+ 12323 51
+ 12327 51
= 12458 1
+ 51 231
+ 12202 12460
+ 12219 216
+ 51 12378
= 12462 12463
+ 12258 8
+ 12258 1
+ 5 12466
= 12465 12467
all 12468
spec 34 12202 2935
spec 12469 51 12470
spec 12464 231 12471
+ 231 51
+ 12202 12473
+ 304 51
+ 12219 12475
= 12476 12378
spec 7487 51 7488
refl 12474
law 12479
subst 12477 12473 12460 12478 12480
+ 12327 1
+ 12219 7368
= 12482 12483
+ 12258 5
+ 12485 1
= 12486 12465
all 12487
spec 23 12202 2935
spec 12488 231 12489
spec 12484 51 12490
subst 12459 12474 12461 12481 12491
subst 12459 12461 12324 12472 12492
s 12323
= 1 12458
+ 12323 0
s 12496
+ 12327 0
s 12498
= 12499 193
add0 12323
law 12501
refl 12497
law 12503
subst 12500 12496 12323 12502 12504
addS 12323 0
law 12506
subst 12459 12497 12494 12505 12507
refl 12457
law 12509
subst 12495 12457 12494 12508 12510
= 8060 193
= 8059 1
+ 51 127
* 12514 231
* 12460 304
= 12516 1
+ 231 12202
spec 7487 12202 7488
+ 11852 12202
* 51 304
+ 12521 12219
+ 1 12219
= 12522 12523
spec 56 231 2935
refl 12520
law 12526
subst 12524 11852 231 12525 12527
* 12460 1
+ 55 234
= 12529 12530
+ 51 5
* 12532 1
+ 55 59
= 12533 12534
all 12535
spec 80 51 2935
spec 12536 127 12537
spec 12531 231 12538
subst 12517 12520 12518 12528 12539
subst 12517 12518 12323 12519 12540
= 8059 6991
= 1116 1
+ 127 51
spec 7180 51 7181
= 1 12473
= 12473 1
+ 127 0
s 12548
+ 231 0
s 12550
= 12551 193
add0 127
law 12553
refl 12549
law 12555
subst 12552 12548 127 12554 12556
addS 127 0
law 12558
subst 12547 12549 801 12557 12559
refl 12544
law 12561
subst 12546 12544 801 12560 12562
subst 12543 12544 12514 12545 12563
refl 2252
law 12565
subst 12542 801 12514 12564 12566
subst 12513 12515 12323 12541 12567
refl 2253
law 12569
subst 12512 2252 12323 12568 12570
subst 12456 12494 12457 12511 12571
subst 12456 12457 12324 12493 12572
refl 12453
law 12574
subst 12455 2253 12324 12573 12575
= 12179 8065
spec 11697 1 11698
refl 12175
law 12579
subst 12577 8 13 12578 12580
subst 12322 12453 12325 12576 12581
subst 12322 12325 12217 12452 12582
refl 12176
law 12584
subst 12321 12175 12217 12583 12585
subst 12212 12218 12210 12320 12586
subst 12211 12176 12210 12587 12585
+ 12207 12332
+ 3170 127
+ 12221 12590
+ 17 12591
+ 12592 12335
= 12593 1
+ 6998 12206
+ 12203 12595
+ 1 12596
+ 5 12597
+ 7000 12591
+ 12220 12599
+ 5 12600
+ 17 12601
= 12602 1
+ 5 12596
+ 1 12604
+ 17 12600
+ 5 12606
= 12607 8
= 12606 1
+ 5 12595
+ 12203 12610
+ 17 12599
+ 12220 12612
= 12613 12239
+ 17 12246
+ 7000 25
= 12615 12616
+ 5 113
= 12274 12618
all 12619
spec 34 5 2935
spec 12620 6998 12621
spec 12617 12206 12622
refl 12611
law 12624
subst 12614 12610 12208 12623 12625
+ 17 12239
+ 12220 25
= 12627 12628
spec 12620 12203 12621
spec 12629 12595 12630
subst 12609 12611 12209 12626 12631
refl 12605
law 12633
subst 12608 12604 12209 12632 12634
spec 12620 1 12621
spec 32 12596 12636
subst 12603 12605 12210 12635 12637
+ 12206 12332
+ 5 12639
+ 12591 12335
+ 17 12641
= 12642 25
= 12641 1
+ 6998 12205
+ 12203 12645
+ 1 12646
+ 12204 12647
+ 7000 12590
+ 12220 12649
+ 5 12650
+ 12221 12651
= 12652 1
+ 12204 12646
+ 1 12654
+ 12221 12650
+ 5 12656
= 12657 8
= 12656 1
+ 12204 12645
+ 12203 12660
+ 12221 12649
+ 12220 12662
= 12663 12239
+ 12221 12246
+ 12221 1
+ 7000 12666
= 12665 12667
+ 12259 1
+ 5 12669
= 12262 12670
all 12671
spec 34 12204 2935
spec 12672 6998 12673
spec 12668 12205 12674
refl 12661
law 12676
subst 12664 12660 12595 12675 12677
+ 12221 12239
+ 12220 12666
= 12679 12680
spec 12672 12203 12673
spec 12681 12645 12682
subst 12659 12661 12596 12678 12683
refl 12655
law 12685
subst 12658 12654 12596 12684 12686
+ 12221 8
+ 5 12666
= 12688 12689
spec 12672 1 12673
spec 12690 12646 12691
subst 12653 12655 12597 12687 12692
+ 12205 12332
+ 12204 12694
+ 12590 12335
+ 12221 12696
= 12697 12666
= 12696 1
+ 12203 7052
+ 1 12700
+ 7116 12701
+ 12220 7054
+ 5 12703
+ 3170 12704
= 12705 1
+ 7116 12700
+ 1 12707
+ 3170 12703
+ 5 12709
= 12710 8
= 12709 1
+ 7116 7052
+ 12203 12713
+ 3170 7054
+ 12220 12715
= 12716 12239
+ 3170 12246
+ 7000 12255
= 12718 12719
+ 7165 8
+ 7165 1
+ 5 12722
= 12721 12723
all 12724
spec 34 7116 2935
spec 12725 6998 12726
spec 12720 112 12727
refl 12714
law 12729
subst 12717 12713 12645 12728 12730
+ 3170 12239
+ 12220 12255
= 12732 12733
spec 12725 12203 12726
spec 12734 7052 12735
subst 12712 12714 12646 12731 12736
refl 12708
law 12738
subst 12711 12707 12646 12737 12739
+ 3170 8
+ 5 12255
= 12741 12742
spec 12725 1 12726
spec 12743 12700 12744
subst 12706 12708 12647 12740 12745
+ 112 12332
+ 7116 12747
+ 127 12335
+ 3170 12749
= 12750 12255
= 12749 1
+ 112 12331
+ 1 12753
+ 127 12334
+ 5 12755
= 12756 8
= 12755 1
+ 12203 7093
+ 127 7000
+ 12220 12760
= 12761 12239
refl 12759
law 12763
subst 12762 7093 7052 7097 12764
+ 127 12239
+ 12220 128
= 12766 12767
+ 231 8
+ 5 7178
= 12769 12770
all 12771
spec 34 112 2935
spec 12772 12203 12773
spec 12768 6998 12774
subst 12758 12759 12700 12765 12775
refl 12754
law 12777
subst 12757 12753 12700 12776 12778
+ 127 8
+ 5 128
= 12780 12781
spec 12772 1 12773
spec 12782 12331 12783
subst 12752 12754 12701 12779 12784
refl 12748
law 12786
subst 12751 12747 12701 12785 12787
+ 12590 1
+ 3170 128
= 12789 12790
+ 7166 1
= 12792 12721
all 12793
spec 23 7116 2935
spec 12794 112 12795
spec 12791 12332 12796
subst 12699 12748 12702 12788 12797
subst 12699 12702 12647 12746 12798
refl 12695
law 12800
subst 12698 12694 12647 12799 12801
+ 12591 1
+ 12221 12789
= 12803 12804
spec 12264 12205 12265
spec 12805 12332 12806
subst 12644 12695 12648 12802 12807
subst 12644 12648 12597 12693 12808
refl 12640
law 12810
subst 12643 12639 12597 12809 12811
+ 12592 1
+ 17 12803
= 12813 12814
spec 12276 12206 12277
spec 12815 12332 12816
subst 12594 12640 12598 12812 12817
subst 12594 12598 12210 12638 12818
+ 12207 10965
+ 12592 12192
= 12821 12813
= 12192 1
* 12324 1
* 12328 5
= 12825 1
* 12323 1
+ 55 12827
* 12327 5
+ 1101 12829
= 12830 1
+ 1 12827
+ 5 12829
= 12833 8
= 12829 1
* 12202 1
+ 12836 234
* 12219 5
+ 12838 305
= 12839 1
+ 12203 234
+ 12220 305
= 12842 12239
refl 12841
law 12844
subst 12843 234 6998 7010 12845
+ 1 305
= 12839 12847
= 12838 1
* 127 6998
* 231 7000
= 12851 1
* 7042 231
* 7116 1
* 5 234
= 12854 12855
spec 85 127 7004
spec 12856 231 12857
* 266 231
* 232 304
= 12860 6991
spec 7132 1 7133
refl 12859
law 12863
subst 12861 266 7042 12862 12864
= 1 12860
* 232 1
* 231 59
= 12867 12868
all 7017
spec 86 127 2935
spec 12870 1 12871
spec 12869 231 12872
subst 12866 12859 12850 12873 12864
subst 12852 12859 12853 12865 12874
subst 12852 12853 12203 12858 12875
* 127 234
* 231 305
= 12878 234
refl 12877
law 12880
subst 12879 234 6998 7010 12881
* 12219 1
* 231 307
= 12883 12884
spec 12870 231 12871
spec 12885 1 12886
subst 12849 12877 12850 12882 12887
subst 12849 12850 12203 12876 12888
refl 12837
law 12890
subst 12848 12836 12203 12889 12891
subst 12840 12841 12331 12846 12892
* 12327 1
+ 12883 307
= 12894 12895
* 12485 1
* 12258 1
+ 12898 59
= 12897 12899
all 12900
spec 80 12202 2935
spec 12901 231 12902
spec 12896 1 12903
subst 12835 12837 12331 12893 12904
refl 12832
law 12906
subst 12834 12827 12331 12905 12907
+ 1 12829
= 12830 12909
spec 56 1 2935
refl 12828
law 12912
subst 12910 55 1 12911 12913
subst 12831 12832 12332 12908 12914
* 12328 1
+ 55 12894
= 12916 12917
spec 12536 12323 12537
spec 12918 1 12919
subst 12826 12828 12332 12915 12920
= 12192 64
subst 12922 2253 12324 12573 12195
subst 12823 12824 12332 12921 12923
refl 12820
law 12925
subst 12822 10965 12332 12924 12926
+ 1 12192
= 12200 12928
= 12188 1
= 12188 7094
= 12187 1
= 12187 70
refl 12182
law 12934
subst 12933 2253 12324 12573 12935
subst 12932 12358 12214 12404 12936
refl 12183
law 12938
subst 12931 12182 12214 12937 12939
subst 12930 12242 12207 12280 12940
+ 12183 10965
refl 12942
law 12943
subst 12929 12183 12207 12941 12944
subst 12201 12820 12589 12927 12945
subst 12201 12589 12210 12819 12946
subst 12201 12210 12176 12588 12947
subst 12190 10965 17 12199 12948
subst 12181 12183 304 12186 12949
mp 12177 12178 12950
intro 12951
mp 12174 2935 12952
intro 12953
gen 12954
mp 12168 2935 12955
intro 12956
dne 12957
mp 12165 2935 12958
intro 12959
gen 12960
mp 1148 12161 12961
intro 12962
dne 12963
mp 1986 12155 12964
intro 12965
intro 12966
intro 12967
gen 12968
gen 12969
gen 12970
gen 12971
gen 12972
mp 1996 12148 12973
intro 12974
* 803 289
+ 112 12976
= 12977 1
* 1 5407
* 1 6965
* 112 112
* 17 12981
* 1 12982
+ 17 6965
+ 5 12984
+ 12983 12985
+ 12980 12986
+ 12979 12987
+ 64 12988
* 5 289
+ 12990 112
* 12991 801
+ 12992 17
= 1 12993
= 12993 1
+ 12983 12984
+ 12980 12996
+ 12979 12997
+ 64 12998
+ 12999 5
* 5 1681
* 5 6972
* 127 127
* 112 13003
* 5 13004
+ 112 6972
+ 13005 13006
+ 13002 13007
+ 13001 13008
+ 7202 13009
+ 13010 17
= 13011 1
+ 12998 5
+ 64 13013
+ 13009 17
+ 7202 13015
+ 7202 1
= 13016 13017
= 13015 1
+ 12997 5
+ 12979 13020
+ 13008 17
+ 13001 13022
+ 13001 1
= 13023 13024
= 13022 1
+ 12996 5
+ 12980 13027
+ 13007 17
+ 13002 13029
+ 13002 1
= 13030 13031
= 13029 1
+ 12984 5
+ 12983 13034
+ 13006 17
+ 13005 13036
+ 13005 1
= 13037 13038
= 13036 1
+ 5 6965
+ 17 13041
+ 112 25
+ 17 113
= 13043 13044
all 12782
spec 34 17 2935
spec 13046 5 13047
spec 13045 6965 13048
+ 6965 5
+ 17 13050
+ 6972 17
+ 112 13052
= 13053 113
spec 6975 5 6976
refl 13051
law 13056
subst 13054 13050 13041 13055 13057
+ 13006 1
+ 112 6973
= 13059 13060
+ 9889 1
= 13062 12780
all 13063
spec 23 17 2935
spec 13064 6965 13065
spec 13061 5 13066
subst 13040 13051 13042 13058 13067
subst 13040 13042 12985 13049 13068
refl 13035
law 13070
subst 13039 13034 12985 13069 13071
+ 13007 1
+ 13005 13059
= 13073 13074
* 231 231
* 127 13076
* 17 13077
+ 13078 5
+ 13079 1
+ 13078 8
= 13080 13081
all 13082
spec 23 12983 2935
spec 13083 12984 13084
spec 13075 5 13085
subst 13033 13035 12986 13072 13086
refl 13028
law 13088
subst 13032 13027 12986 13087 13089
+ 13008 1
+ 13002 13073
= 13091 13092
* 17 12202
+ 13094 5
+ 13095 1
+ 13094 8
= 13096 13097
all 13098
spec 23 12980 2935
spec 13099 12996 13100
spec 13093 5 13101
subst 13026 13028 12987 13090 13102
refl 13021
law 13104
subst 13025 13020 12987 13103 13105
+ 13009 1
+ 13001 13091
= 13107 13108
* 17 5363
+ 13110 5
+ 13111 1
+ 13110 8
= 13112 13113
all 13114
spec 23 12979 2935
spec 13115 12997 13116
spec 13109 5 13117
subst 13019 13021 12988 13106 13118
refl 13014
law 13120
subst 13018 13013 12988 13119 13121
+ 13010 1
+ 7202 13107
= 13123 13124
+ 13050 1
+ 6965 8
= 13126 13127
all 13128
spec 23 64 2935
spec 13129 12998 13130
spec 13125 5 13131
subst 13012 13014 12989 13122 13132
= 12993 42
= 12992 1
+ 12980 17
+ 64 13136
+ 51 112
* 13137 13138
+ 13002 112
+ 7202 13140
* 13141 12514
= 13142 1
+ 64 12979
+ 13144 12997
+ 7202 13001
+ 13146 1
+ 7202 13024
= 13147 13148
spec 13129 12979 13130
spec 13149 12997 13150
* 64 13138
* 13136 13138
+ 13152 13153
* 7202 12514
* 13140 12514
+ 13155 13156
= 13157 1
+ 13144 13153
+ 13146 13156
= 13160 13147
= 13156 1
+ 12980 12983
+ 13163 12984
+ 13002 13005
+ 13165 1
+ 13002 13038
= 13166 13167
spec 13099 12983 13100
spec 13168 12984 13169
* 12980 13138
* 17 13138
+ 13171 13172
* 13002 12514
* 112 12514
+ 13174 13175
= 13176 1
+ 13163 13172
+ 13165 13175
= 13179 13166
= 13175 1
+ 12371 6965
* 112 51
+ 13183 6972
= 13184 6974
spec 53 17 2935
refl 13182
law 13187
subst 13185 12371 17 13186 13188
* 112 216
+ 13183 223
= 13190 13191
* 127 8
+ 264 266
= 13193 13194
all 13195
spec 74 17 2935
spec 13196 51 13197
spec 13192 112 13198
subst 13181 13182 12984 13189 13199
refl 13178
law 13201
subst 13180 13172 12984 13200 13202
+ 1 13175
= 13176 13204
= 13174 1
* 12980 51
* 12980 112
+ 13207 13208
* 13002 51
* 13002 127
+ 13210 13211
= 13212 1
+ 12980 13208
+ 13002 13211
= 13215 13031
= 13211 1
* 6965 112
* 1 13218
* 6972 127
* 5 13220
= 13221 59
* 6972 1
* 112 266
= 13223 13224
* 264 1
* 127 59
= 13226 13227
all 13228
spec 86 17 2935
spec 13229 112 13230
spec 13225 112 13231
refl 13219
law 13233
subst 13222 13218 12982 13232 13234
* 13002 1
* 5 13223
= 13236 13237
spec 85 6965 7004
spec 13238 112 13239
subst 13217 13219 12983 13235 13240
refl 13214
law 13242
subst 13216 13208 12983 13241 13243
+ 1 13211
= 13212 13245
spec 53 12980 2935
refl 13209
law 13248
subst 13246 13207 12980 13247 13249
subst 13213 13214 13163 13244 13250
* 13002 216
+ 13210 13236
= 13252 13253
* 13094 8
* 13094 5
* 13094 1
+ 13256 13257
= 13255 13258
all 13259
spec 74 12980 2935
spec 13260 51 13261
spec 13254 112 13262
subst 13206 13209 13163 13251 13263
refl 13173
law 13265
subst 13205 13171 13163 13264 13266
subst 13177 13178 13164 13203 13267
* 13140 1
+ 13236 223
= 13269 13270
* 13095 1
+ 13257 59
= 13272 13273
all 13274
spec 80 12980 2935
spec 13275 17 13276
spec 13271 13138 13277
subst 13162 13173 13164 13268 13278
subst 13162 13164 12997 13170 13279
refl 13159
law 13281
subst 13161 13153 12997 13280 13282
+ 1 13156
= 13157 13284
= 13155 1
* 64 51
* 64 112
+ 13287 13288
* 7202 51
* 7202 127
+ 13290 13291
= 13292 1
+ 64 13288
+ 7202 13291
= 13295 13017
* 7202 1
* 5 70
= 13297 13298
spec 85 5 7004
spec 13299 112 13300
refl 13294
law 13302
subst 13296 13288 12979 13301 13303
+ 1 13291
= 13292 13305
spec 53 64 2935
refl 13289
law 13308
subst 13306 13287 64 13307 13309
subst 13293 13294 13144 13304 13310
* 7202 216
+ 13290 13297
= 13312 13313
* 6965 8
* 6965 5
* 6965 1
+ 13316 13317
= 13315 13318
all 13319
spec 74 64 2935
spec 13320 51 13321
spec 13314 112 13322
subst 13286 13289 13144 13311 13323
refl 13154
law 13325
subst 13285 13152 13144 13324 13326
subst 13158 13159 13145 13283 13327
* 13141 1
+ 13297 13269
= 13329 13330
* 13050 1
+ 13317 59
= 13332 13333
all 13334
spec 80 64 2935
spec 13335 13136 13336
spec 13331 13138 13337
subst 13143 13154 13145 13328 13338
subst 13143 13145 12999 13151 13339
* 13137 799
* 13141 801
= 13342 13329
= 801 1
+ 112 51
spec 7095 51 7096
= 1 12544
= 12544 1
+ 112 0
s 13349
= 12549 193
add0 112
law 13352
refl 13350
law 13354
subst 13351 13349 112 13353 13355
addS 112 0
law 13357
subst 13348 13350 799 13356 13358
refl 13345
law 13360
subst 13347 13345 799 13359 13361
subst 13344 13345 13138 13346 13362
refl 13341
law 13364
subst 13343 799 13138 13363 13365
* 1 801
= 12992 13367
= 12991 1
+ 64 12980
+ 13370 17
+ 7202 13002
+ 13372 1
+ 7202 13031
= 13373 13374
spec 13129 12980 13130
spec 13375 17 13376
= 12991 7414
= 12990 1
* 1 13041
* 5 25
+ 7202 59
= 13381 13382
spec 73 5 12422
spec 13383 6965 13384
= 12990 59
= 289 1
= 289 42
refl 1965
law 13389
subst 13388 1876 6965 7045 13390
subst 13387 13050 13041 13055 13391
refl 1968
law 13393
subst 13386 1965 13041 13392 13394
subst 13379 13380 13370 13385 13395
refl 1969
law 13397
subst 13378 1968 13370 13396 13398
subst 13369 13371 13137 13377 13399
refl 1970
law 13401
subst 13368 1969 13137 13400 13402
subst 13135 13341 13139 13366 13403
subst 13135 13139 12999 13340 13404
refl 1971
law 13406
subst 13134 1970 12999 13405 13407
subst 12995 13000 12989 13133 13408
subst 12994 1971 12989 13409 13407
+ 12983 13041
+ 12980 13411
+ 12979 13412
+ 64 13413
+ 17 13414
+ 17 6972
+ 13005 13416
+ 13002 13417
+ 13001 13418
+ 7202 13419
+ 112 13420
= 13421 1
+ 17 13413
+ 64 13423
+ 112 13419
+ 7202 13425
= 13426 13017
= 13425 1
+ 17 13412
+ 12979 13429
+ 112 13418
+ 13001 13431
= 13432 13024
= 13431 1
+ 17 13411
+ 12980 13435
+ 112 13417
+ 13002 13437
= 13438 13031
= 13437 1
+ 12983 13042
+ 112 13416
+ 13005 13442
= 13443 13038
refl 13441
law 13445
subst 13444 13042 12985 13049 13446
+ 112 13038
+ 13005 113
= 13448 13449
spec 13046 12983 13047
spec 13450 13041 13451
subst 13440 13441 12986 13447 13452
refl 13436
law 13454
subst 13439 13435 12986 13453 13455
+ 112 13031
+ 13002 113
= 13457 13458
spec 13046 12980 13047
spec 13459 13411 13460
subst 13434 13436 12987 13456 13461
refl 13430
law 13463
subst 13433 13429 12987 13462 13464
+ 112 13024
+ 13001 113
= 13466 13467
spec 13046 12979 13047
spec 13468 13412 13469
subst 13428 13430 12988 13465 13470
refl 13424
law 13472
subst 13427 13423 12988 13471 13473
+ 112 13017
+ 7202 113
= 13475 13476
spec 13046 64 13047
spec 13477 13413 13478
subst 13422 13424 12989 13474 13479
= 12977 113
= 12976 1
+ 1 5427
+ 51 13483
* 13484 13041
* 5 127
+ 5 13486
+ 51 13487
* 13488 13416
= 13489 1
+ 12979 13163
+ 64 13491
+ 13041 13492
+ 13001 13165
+ 7202 13494
+ 13416 13495
= 13496 1
+ 12983 6965
+ 12980 13498
+ 12979 13499
+ 64 13500
+ 5 13501
+ 13005 6972
+ 13002 13503
+ 13001 13504
+ 7202 13505
+ 17 13506
= 13507 1
+ 5 13500
+ 64 13509
+ 17 13505
+ 7202 13511
= 13512 13017
= 13511 1
+ 5 13499
+ 12979 13515
+ 17 13504
+ 13001 13517
= 13518 13024
= 13517 1
+ 5 13498
+ 12980 13521
+ 17 13503
+ 13002 13523
= 13524 13031
+ 17 13038
+ 13005 25
= 13526 13527
spec 12620 12983 12621
spec 13528 6965 13529
refl 13522
law 13531
subst 13525 13521 13411 13530 13532
+ 17 13031
+ 13002 25
= 13534 13535
spec 12620 12980 12621
spec 13536 13498 13537
subst 13520 13522 13412 13533 13538
refl 13516
law 13540
subst 13519 13515 13412 13539 13541
+ 17 13024
+ 13001 25
= 13543 13544
spec 12620 12979 12621
spec 13545 13499 13546
subst 13514 13516 13413 13542 13547
refl 13510
law 13549
subst 13513 13509 13413 13548 13550
+ 17 13017
+ 7202 25
= 13552 13553
spec 12620 64 12621
spec 13554 13500 13555
subst 13508 13510 13414 13551 13556
+ 6965 13492
+ 5 13558
+ 6972 13495
+ 17 13560
= 13561 25
= 13560 1
+ 6965 13491
+ 64 13564
+ 6972 13494
+ 7202 13566
= 13567 13017
= 13566 1
+ 6965 13163
+ 12979 13570
+ 6972 13165
+ 13001 13572
= 13573 13024
= 13572 1
+ 6965 12983
+ 12980 13576
+ 6972 13005
+ 13002 13578
= 13579 13031
spec 6975 12983 6976
refl 13577
law 13582
subst 13580 13576 13498 13581 13583
+ 6972 13031
+ 13002 6973
= 13585 13586
+ 12202 8
+ 12202 1
+ 5 13589
= 13588 13590
all 13591
spec 34 6965 2935
spec 13592 12980 13593
spec 13587 12983 13594
subst 13575 13577 13499 13584 13595
refl 13571
law 13597
subst 13574 13570 13499 13596 13598
+ 6972 13024
+ 13001 6973
= 13600 13601
spec 13592 12979 13593
spec 13602 13163 13603
subst 13569 13571 13500 13599 13604
refl 13565
law 13606
subst 13568 13564 13500 13605 13607
+ 6972 13017
+ 7202 6973
= 13609 13610
spec 13592 64 13593
spec 13611 13491 13612
subst 13563 13565 13501 13608 13613
refl 13559
law 13615
subst 13562 13558 13501 13614 13616
+ 13416 1
+ 17 6973
= 13618 13619
spec 12276 6965 12277
spec 13620 13492 13621
subst 13497 13559 13502 13617 13622
subst 13497 13502 13414 13557 13623
* 51 13041
* 13483 13041
+ 13625 13626
* 51 13416
* 13487 13416
+ 13628 13629
= 13630 1
+ 13041 13626
+ 13416 13629
= 13633 13618
= 13629 1
+ 12979 12983
+ 13370 13636
+ 13001 13005
+ 13372 13638
= 13639 1
+ 12980 13636
+ 64 13641
+ 13002 13638
+ 7202 13643
= 13644 13017
+ 13002 13024
+ 13001 13031
= 13646 13647
+ 13094 1
+ 5 13649
= 13097 13650
all 13651
spec 34 12980 2935
spec 13652 12979 13653
spec 13648 12983 13654
refl 13642
law 13656
subst 13645 13641 13491 13655 13657
spec 13375 13636 13376
subst 13640 13642 13492 13658 13659
* 5427 13041
+ 13380 13661
* 5 13416
* 13486 13416
+ 13663 13664
= 13665 1
+ 13370 13661
+ 13372 13664
= 13668 13373
= 13664 1
* 5427 5
* 5427 6965
+ 13671 13672
* 13486 17
* 13486 6972
+ 13674 13675
= 13676 1
+ 12979 13672
+ 13001 13675
= 13679 13024
= 13675 1
* 112 6965
* 1 13682
* 127 6972
* 5 13684
= 13685 59
= 13684 1
* 1876 112
* 288 127
= 13689 7042
refl 13688
law 13691
subst 13690 1876 6965 7045 13692
= 1 13689
* 288 1
* 127 223
= 13695 13696
all 12869
spec 86 112 2935
spec 13698 17 13699
spec 13697 112 13700
subst 13694 13688 13682 13701 13692
subst 13687 13688 13218 13693 13702
subst 13687 13218 12982 13232 13703
refl 13683
law 13705
subst 13686 13682 12982 13704 13706
* 13486 1
* 5 266
= 13708 13709
spec 85 112 7004
spec 13710 6965 13711
subst 13681 13683 12983 13707 13712
refl 13678
law 13714
subst 13680 13672 12983 13713 13715
+ 1 13675
= 13676 13717
= 13674 1
* 1 148
* 5 146
= 13721 59
spec 7043 5 7044
refl 13720
law 13724
subst 13722 148 5407 13723 13725
spec 13710 5 13711
subst 13719 13720 12979 13726 13727
refl 13673
law 13729
subst 13718 13671 12979 13728 13730
subst 13677 13678 13636 13716 13731
* 13486 25
+ 13674 13708
= 13733 13734
* 3078 8
* 3078 5
* 3078 1
+ 13737 13738
= 13736 13739
all 13740
spec 74 5427 2935
spec 13741 5 13742
spec 13735 6965 13743
subst 13670 13673 13636 13732 13744
refl 13667
law 13746
subst 13669 13661 13636 13745 13747
+ 1 13664
= 13665 13749
refl 13662
law 13751
subst 13750 13380 13370 13385 13752
subst 13666 13667 13637 13748 13753
* 13487 1
+ 59 13708
= 13755 13756
spec 79 5427 12448
spec 13757 13041 13758
subst 13635 13662 13637 13754 13759
subst 13635 13637 13492 13660 13760
refl 13632
law 13762
subst 13634 13626 13492 13761 13763
+ 1 13629
= 13630 13765
= 13628 1
* 51 6965
+ 1101 13768
* 51 6972
+ 8920 13770
= 13771 1
+ 5 13768
+ 17 13770
= 13774 25
spec 56 6965 2935
refl 13773
law 13777
subst 13775 13768 6965 13776 13778
+ 1 13770
= 13771 13780
spec 56 5 2935
refl 13769
law 13783
subst 13781 1101 5 13782 13784
subst 13772 13773 13041 13779 13785
* 51 25
+ 8920 55
= 13787 13788
* 51 8
+ 1101 55
= 13790 13791
all 13792
spec 74 51 2935
spec 13793 5 13794
spec 13789 6965 13795
subst 13767 13769 13041 13786 13796
refl 13627
law 13798
subst 13766 13625 13041 13797 13799
subst 13631 13632 13493 13764 13800
* 13488 1
+ 55 13755
= 13802 13803
spec 12536 13483 12537
spec 13804 13041 13805
subst 13490 13627 13493 13801 13806
subst 13490 13493 13414 13624 13807
* 13484 1965
* 13488 289
= 13810 13802
refl 13809
law 13812
subst 13811 1965 13041 13392 13813
* 1 289
= 12976 13815
= 803 1
+ 13483 51
+ 13487 51
= 13819 1
+ 51 5427
+ 1 13821
+ 5 216
+ 51 8
= 13823 13824
spec 34 1 2935
spec 33 51 13826
spec 13825 5427 13827
+ 5427 51
+ 1 13829
+ 13486 51
+ 5 13831
= 13832 8
+ 13486 1
+ 1 13486
= 13834 13835
spec 15 5427 2935
spec 13836 51 13837
refl 13830
law 13839
subst 13833 13829 13821 13838 13840
+ 13487 1
+ 5 13834
= 13842 13843
spec 22 5427 12317
spec 13844 51 13845
subst 13820 13830 13822 13841 13846
subst 13820 13822 13484 13828 13847
s 13483
= 1 13819
+ 13483 0
s 13851
+ 13487 0
s 13853
= 13854 193
add0 13483
law 13856
refl 13852
law 13858
subst 13855 13851 13483 13857 13859
addS 13483 0
law 13861
subst 13820 13852 13849 13860 13862
refl 13818
law 13864
subst 13850 13818 13849 13863 13865
= 803 193
= 802 1
* 13138 1
* 12514 5
= 13870 1
+ 55 223
+ 1101 264
= 13873 1
+ 1 223
+ 5 264
= 13876 8
spec 7043 1 7044
refl 13875
law 13879
subst 13877 223 5427 13878 13880
+ 1 264
= 13873 13882
refl 13872
law 13884
subst 13883 55 1 12911 13885
subst 13874 13875 13483 13881 13886
* 12514 1
+ 55 266
= 13888 13889
spec 12536 112 12537
spec 13890 1 13891
subst 13871 13872 13483 13887 13892
= 802 64
refl 1785
law 13895
subst 13894 799 13138 13363 13896
subst 13868 13869 13483 13893 13897
refl 1964
law 13899
subst 13867 1785 13483 13898 13900
subst 13817 13849 13818 13866 13901
subst 13817 13818 13484 13848 13902
refl 1966
law 13904
subst 13816 1964 13484 13903 13905
subst 13482 13809 13485 13814 13906
subst 13482 13485 13414 13808 13907
refl 1967
law 13909
subst 13481 1966 13414 13908 13910
subst 12978 13415 12989 13480 13911
subst 12978 12989 1971 13410 13912
gen 13913
gen 13914
gen 13915
gen 13916
mp 1976 12975 13917
intro 13918
imp 1945 11728
all 13920
imp 13921 89
all 13922
imp 13923 89
imp 204 13924
all 13925
spec 13925 1 2935
spec 92 1 2935
mp 92 13927 13928
intro 13929
imp 1784 11728
all 13931
imp 13932 89
all 13933
imp 13934 89
imp 1906 13935
imp 13925 13936
all 13937
imp 1706 1954
all 13939
imp 13940 89
all 13941
imp 13942 89
imp 97 13943
ind 13925
* 6 112
s 13946
* 13947 1
* 837 0
s 13949
= 13948 13950
imp 13951 89
all 13952
imp 13953 89
imp 1706 13954
all 13955
spec 13941 0 2935
spec 181 1 2935
imp 97 186
imp 10293 13959
= 800 17
imp 13961 89
all 13962
imp 13963 89
imp 108 10326
imp 13964 13965
all 13966
spec 125 193 2935
spec 13967 0 13968
spec 13960 1 13969
mp 1706 13970 2935
spec 97 1 2935
mp 97 13971 13972
mp 180 13958 13973
intro 13974
dne 13975
intro 13976
gen 13977
mp 13956 13957 13978
intro 13979
intro 13980
mp 13944 13945 13981
spec 10928 5 10929
mp 102 13983 10931
mp 1906 13984 2935
mp 204 2935 13985
= 7 801
imp 13987 89
all 13988
imp 13989 89
* 8060 17
s 13991
= 11738 13992
imp 13993 89
all 13994
imp 13995 89
imp 13990 13996
all 13997
imp 13998 89
all 13999
imp 14000 89
* 1911 5
= 14002 11949
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
all 14007
= 169 112
imp 14009 89
all 14010
imp 14011 89
= 113 112
imp 14013 89
all 14014
imp 14015 89
* 2020 5
= 14017 11960
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
all 14022
imp 14023 89
imp 11719 14024
imp 11888 14025
imp 10428 14026
imp 10421 14027
imp 9959 1553
imp 220 14029
all 14030
* 822 5
s 11985
= 14032 14033
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
imp 1906 14040
imp 10547 14041
imp 14031 14042
imp 10466 14043
all 14044
= 216 323
imp 14046 89
all 14047
imp 14048 89
imp 1891 2950
imp 220 14050
all 14051
* 2652 5
* 10620 1
s 14054
= 14053 14055
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
all 14060
imp 14061 89
imp 1906 14062
imp 1902 14063
imp 14052 14064
imp 14049 14065
all 14066
all 14067
spec 1927 112 2935
spec 14068 17 14069
spec 14045 17 14070
spec 14028 5 14071
mp 1887 14072 2935
mp 1898 14073 2935
spec 92 17 2935
mp 14016 14074 14075
mp 14012 14076 2935
* 8176 17
s 14078
= 12116 14079
imp 14080 89
all 14081
imp 14082 89
imp 7773 14083
all 14084
imp 14085 89
all 14086
imp 14087 89
* 10691 1
* 10724 17
s 14090
= 14089 14091
imp 14092 89
all 14093
imp 14094 89
imp 2313 14095
all 14096
imp 14097 89
all 14098
imp 14099 89
* 127 14079
+ 14101 17
* 8176 14102
s 14103
= 12116 14104
imp 14105 89
all 14106
imp 14107 89
imp 7773 14108
all 14109
* 17 11949
+ 14111 1
spec 14098 14112 2935
* 2652 1
= 14114 5
imp 14115 89
all 14116
imp 14117 89
s 12192
* 11786 14119
* 112 14119
+ 14121 5
* 8060 14122
s 14123
= 1 14104
* 8176 1
s 14126
* 127 14127
+ 14128 1
* 8176 14129
s 14130
* 12090 14127
= 14131 14132
* 10724 1
s 14134
* 5 14135
+ 14136 1
* 10724 14137
s 14138
* 10724 5
s 14140
* 14141 14135
= 14139 14142
all 14143
spec 1937 8060 2935
spec 14144 112 14145
spec 14133 5 14146
refl 14124
law 14148
subst 14125 14124 14120 14147 14149
= 1 127
imp 14151 89
* 12090 14079
= 12116 14153
imp 14154 89
all 14155
imp 14156 89
* 10724 231
s 14158
= 14114 14159
imp 14160 89
all 14161
imp 14162 89
* 14159 5
= 14114 14164
imp 14165 89
all 14166
imp 14167 89
imp 14163 14168
= 12042 17
imp 14170 89
all 14171
imp 14172 89
= 12042 69
imp 14174 89
all 14175
imp 14176 89
imp 14173 14177
all 14178
* 193 304
s 14180
spec 1837 14181 2935
spec 14179 11786 14182
spec 14169 14119 14183
= 14089 14159
imp 14185 89
all 14186
imp 14187 89
imp 2184 14188
spec 14189 1 2935
spec 209 127 9315
spec 1839 127 9317
mp 7773 14192 2935
mp 9810 14191 14193
mp 14152 14194 2935
mp 2340 14190 14195
mp 12120 14184 14196
mp 14157 2935 14197
intro 14198
* 10724 112
s 14200
* 14159 14201
= 14089 14202
imp 14203 89
all 14204
imp 14205 89
subst 376 1 127 2935 9366
* 1118 417
s 14208
* 14209 1
= 14210 5
imp 14211 89
all 14212
imp 14213 89
* 14119 11786
= 1 14153
* 12090 1
* 1 12090
= 14217 14218
spec 66 11786 2935
spec 14219 14119 14220
refl 14120
law 14222
subst 14216 14120 14215 14221 14223
* 1116 323
s 14225
* 14226 1
= 14227 14079
imp 14228 89
all 14229
imp 14230 89
= 14210 14201
imp 14232 89
all 14233
imp 14234 89
* 14201 5
= 14210 14236
imp 14237 89
all 14238
imp 14239 89
imp 14235 14240
* 2671 415
s 14242
* 14243 1
= 14244 17
imp 14245 89
all 14246
imp 14247 89
= 14244 69
imp 14249 89
all 14250
imp 14251 89
imp 14248 14252
all 14253
* 801 304
s 14255
spec 1837 14256 2935
spec 14254 14119 14257
spec 14241 11786 14258
* 14256 17
= 14260 14119
spec 14229 17 2935
mp 14261 14262 2935
intro 14263
mp 14231 14259 14264
subst 14214 14215 14120 14224 14265
subst 14206 127 1 14207 14266
mp 14157 2935 14267
intro 14268
mp 14152 14199 14269
intro 14270
dne 14271
subst 14118 14120 14124 14150 14272
intro 14273
gen 14274
mp 14110 14113 14275
intro 14276
mp 14100 2935 14277
intro 14278
gen 14279
mp 14005 2935 14280
intro 14281
dne 14282
mp 14088 2935 14283
intro 14284
gen 14285
mp 14008 14077 14286
intro 14287
dne 14288
mp 14001 2935 14289
intro 14290
gen 14291
mp 13923 13986 14292
intro 14293
dne 14294
intro 14295
intro 14296
gen 14297
mp 13938 13982 14298
mp 13926 13930 14299
intro 14300
intro 14301
gen 14302
gen 14303
mp 1963 13919 14304
intro 14305
* 17 9149
+ 14307 5
* 112 14308
s 14309
= 14310 1
* 5 230
* 1 14312
+ 6982 7202
+ 14313 14314
+ 51 14315
s 1876
* 14317 9149
= 1 14318
= 14318 1
+ 51 7202
+ 51 6982
* 14321 14322
+ 51 6965
+ 51 5407
* 14324 14325
= 14326 1
+ 14313 7202
+ 14322 14328
* 5 12982
+ 14330 6965
+ 14325 14331
= 14332 1
+ 6982 14328
+ 51 14334
+ 5407 14331
+ 51 14336
= 14337 216
+ 14330 1
+ 5407 14339
+ 5407 1
+ 14330 14341
= 14340 14342
+ 1681 8
+ 1681 1
+ 5 14345
= 14344 14346
all 14347
spec 34 6982 2935
spec 14348 14313 14349
spec 14343 7202 14350
refl 14335
law 14352
subst 14338 14334 14315 14351 14353
+ 14325 1
+ 51 14341
= 14355 14356
+ 12532 1
= 14358 13824
all 14359
spec 23 51 2935
spec 14360 6982 14361
spec 14357 14328 14362
subst 14333 14335 14316 14354 14363
* 51 14322
* 7202 14322
+ 14365 14366
* 51 14325
* 6965 14325
+ 14368 14369
= 14370 1
+ 14322 14366
+ 14325 14369
= 14373 14355
= 14369 1
+ 7202 14313
+ 6965 1
+ 1 6965
= 14377 14378
spec 15 7202 2935
spec 14379 14313 14380
* 7202 6982
+ 13290 14382
* 6965 51
* 6965 5407
+ 14384 14385
= 14386 1
+ 7202 14382
+ 6965 14385
= 14389 14377
= 14385 1
* 1 230
* 5 14392
* 5 12981
* 17 14394
= 14395 1
* 64 230
spec 13299 230 13300
* 59 230
* 69 12981
* 1 12981
= 14400 14401
= 70 6982
spec 66 5 2935
spec 14403 1 14404
refl 14399
law 14406
subst 14402 59 64 14405 14407
= 1 14400
spec 7153 1 7154
spec 84 230 14410
subst 14409 14399 14393 14411 14407
subst 14396 14399 14397 14408 14412
subst 14396 14397 14313 14398 14413
* 17 6982
* 5 14415
* 112 5407
* 17 14417
= 14418 70
= 14417 1
* 6982 17
* 5407 1
* 5 223
= 14422 14423
spec 85 17 7004
spec 14424 17 14425
* 70 17
* 148 112
= 14428 5427
refl 14427
law 14430
subst 14429 70 6982 7032 14431
= 1 14428
spec 13229 1 13230
spec 7152 17 14434
subst 14433 14427 14415 14435 14431
subst 14420 14427 14421 14432 14436
subst 14420 14421 14392 14426 14437
refl 14416
law 14439
subst 14419 14415 14392 14438 14440
* 17 223
= 13317 14442
spec 7153 17 7154
spec 14443 6982 14444
subst 14391 14416 14393 14441 14445
subst 14391 14393 14313 14414 14446
refl 14388
law 14448
subst 14390 14382 14313 14447 14449
+ 1 14385
= 14386 14451
spec 53 7202 2935
refl 14383
law 14454
subst 14452 13290 7202 14453 14455
subst 14387 14388 14376 14450 14456
* 6965 216
+ 14384 13317
= 14458 14459
* 6972 8
* 6972 5
+ 14462 13223
= 14461 14463
all 14464
spec 74 7202 2935
spec 14465 51 14466
spec 14460 6982 14467
subst 14375 14383 14376 14457 14468
subst 14375 14376 14328 14381 14469
refl 14372
law 14471
subst 14374 14366 14328 14470 14472
+ 1 14369
= 14370 14474
= 14368 1
* 51 51
* 51 6982
+ 14477 14478
* 51 5407
+ 14477 14480
= 14481 1
+ 51 14478
+ 51 14480
= 14484 216
spec 56 6982 2935
refl 14483
law 14487
subst 14485 14478 6982 14486 14488
+ 1 14480
= 14481 14490
spec 56 51 2935
refl 14479
law 14493
subst 14491 14477 51 14492 14494
subst 14482 14483 14322 14489 14495
* 51 216
+ 14477 55
= 14497 14498
spec 13793 51 13794
spec 14499 6982 14500
subst 14476 14479 14322 14496 14501
refl 14367
law 14503
subst 14475 14365 14322 14502 14504
subst 14371 14372 14329 14473 14505
* 14324 1
+ 55 13317
= 14507 14508
spec 12536 7202 12537
spec 14509 14322 14510
subst 14327 14367 14329 14506 14511
subst 14327 14329 14316 14364 14512
* 14321 1929
* 14324 9149
= 14515 14507
= 9149 1
+ 6982 51
+ 1 5407
= 14341 14519
spec 15 6982 2935
spec 14520 51 14521
s 6982
+ 5407 51
= 1 14524
= 14524 1
+ 6982 0
s 14527
+ 5407 0
s 14529
= 14530 193
add0 6982
law 14532
refl 14528
law 14534
subst 14531 14527 6982 14533 14535
addS 6982 0
law 14537
subst 14526 14528 14523 14536 14538
refl 14518
law 14540
subst 14525 14518 14523 14539 14541
= 9149 193
refl 1929
law 14544
subst 14543 70 6982 7032 14545
subst 14517 14523 14518 14542 14546
subst 14517 14518 14322 14522 14547
refl 14514
law 14549
subst 14516 1929 14322 14548 14550
* 1 9149
= 14318 14552
= 14317 1
+ 7202 51
spec 14379 51 14380
s 7202
+ 6965 51
= 1 14558
= 14558 1
+ 7202 0
s 14561
+ 6965 0
s 14563
= 14564 193
add0 7202
law 14566
refl 14562
law 14568
subst 14565 14561 7202 14567 14569
addS 7202 0
law 14571
subst 14560 14562 14557 14570 14572
refl 14555
law 14574
subst 14559 14555 14557 14573 14575
= 14317 193
refl 1168
law 14578
subst 14577 69 7202 7223 14579
subst 14554 14557 14555 14576 14580
subst 14554 14555 14321 14556 14581
refl 1934
law 14583
subst 14553 1168 14321 14582 14584
subst 14320 14514 14323 14551 14585
subst 14320 14323 14316 14513 14586
subst 14319 1934 14316 14587 14584
+ 14315 51
+ 5407 6965
+ 14330 14590
+ 14591 51
= 14592 1
+ 51 14314
+ 14313 14594
+ 14330 216
+ 51 14339
= 14596 14597
* 17 13004
+ 14599 8
+ 14599 1
+ 5 14601
= 14600 14602
all 14603
spec 34 14313 2935
spec 14604 51 14605
spec 14598 14314 14606
+ 14314 51
+ 14313 14608
+ 14590 51
+ 14330 14610
= 14611 14339
= 14610 1
+ 6982 14321
+ 5407 216
= 14615 14356
spec 14348 51 14349
spec 14616 7202 14617
+ 6982 14555
+ 5407 14558
= 14620 14341
refl 14619
law 14622
subst 14621 14555 14321 14556 14623
+ 14590 1
+ 5407 14377
= 14625 14626
+ 1681 5
+ 14628 1
= 14629 14344
all 14630
spec 23 6982 2935
spec 14631 7202 14632
spec 14627 51 14633
subst 14613 14619 14614 14624 14634
subst 14613 14614 14594 14618 14635
refl 14609
law 14637
subst 14612 14608 14594 14636 14638
+ 14591 1
+ 14330 14625
= 14640 14641
+ 14599 5
+ 14643 1
= 14644 14600
all 14645
spec 23 14313 2935
spec 14646 14314 14647
spec 14642 51 14648
subst 14593 14609 14595 14639 14649
subst 14593 14595 14316 14607 14650
s 14315
= 1 14592
+ 14315 0
s 14654
+ 14591 0
s 14656
= 14657 193
add0 14315
law 14659
refl 14655
law 14661
subst 14658 14654 14315 14660 14662
addS 14315 0
law 14664
subst 14593 14655 14652 14663 14665
refl 14589
law 14667
subst 14653 14589 14652 14666 14668
= 14310 193
= 14309 1
* 1 7202
+ 14672 5
+ 1 14673
* 17 14674
* 5 6965
+ 14676 17
+ 5 14677
* 112 14678
= 14679 1
* 17 14673
+ 70 14681
* 112 14677
+ 148 14683
= 14684 1
+ 6982 14681
+ 5407 14683
= 14687 14341
= 14683 1
* 17 14672
+ 14690 69
* 112 14676
+ 14692 1876
= 14693 1
+ 14313 69
+ 14330 1876
= 14696 14339
refl 14695
law 14698
subst 14697 69 7202 7223 14699
+ 1 1876
= 14693 14701
= 14692 1
* 17 7202
* 1 14704
* 5 13682
= 14706 59
= 13682 1
* 7202 17
spec 14443 17 14444
* 69 17
= 13688 5427
refl 14711
law 14713
subst 14712 69 7202 7223 14714
= 1 13688
* 1876 1
* 112 70
= 14717 14718
spec 13229 5 13230
spec 14719 17 14720
subst 14716 14711 14704 14721 14714
subst 14708 14711 14709 14715 14722
subst 14708 14709 14312 14710 14723
refl 14705
law 14725
subst 14707 14704 14312 14724 14726
* 6982 7202
spec 14424 7202 14425
* 70 7202
* 148 6965
= 14731 12980
refl 14730
law 14733
subst 14732 70 6982 7032 14734
= 1 14731
spec 7152 7202 14434
subst 14736 14730 14690 14737 14734
subst 14703 14730 14728 14735 14738
subst 14703 14728 14705 14729 14739
subst 14703 14705 14313 14727 14740
refl 14691
law 14742
subst 14702 14690 14313 14741 14743
subst 14694 14695 14328 14700 14744
+ 14676 1
* 112 14746
+ 14692 223
= 14747 14748
spec 13196 14672 13197
spec 14749 5 14750
subst 14689 14691 14328 14745 14751
refl 14686
law 14753
subst 14688 14681 14328 14752 14754
+ 1 14683
= 14684 14756
refl 14682
law 14758
subst 14757 70 6982 7032 14759
subst 14685 14686 14334 14755 14760
spec 13196 1 13197
spec 12384 14673 14762
subst 14680 14682 14334 14761 14763
subst 14680 14334 14315 14351 14764
= 14309 223
= 14308 1
+ 14673 1
+ 14677 5
= 14769 1
+ 14672 13
+ 14676 8
+ 5 14746
= 14772 14773
* 17 6972
+ 14775 8
+ 14775 1
+ 5 14777
= 14776 14778
all 14779
spec 34 14672 2935
spec 14780 1 14781
spec 14774 5 14782
+ 14672 8
+ 14676 18
= 14785 14746
refl 14784
law 14787
subst 14786 8 13 12578 14788
+ 14677 1
+ 14676 25
= 14790 14791
+ 14775 5
+ 14793 1
= 14794 14776
all 14795
spec 23 14672 2935
spec 14796 5 14797
spec 14792 1 14798
subst 14770 14784 14771 14789 14799
subst 14770 14771 14674 14783 14800
= 14308 13
= 14307 1
* 5 14322
* 17 14325
= 14805 1
+ 5 14672
spec 11697 14672 11698
* 5 6982
+ 12368 14809
* 17 5407
+ 12371 14811
= 14812 1
+ 5 14809
+ 17 14811
= 14815 25
= 14811 1
* 64 17
spec 13299 17 13300
* 59 17
* 69 112
= 14821 5427
refl 14820
law 14823
subst 14822 59 64 14405 14824
= 1 14821
spec 84 17 14410
subst 14826 14820 14809 14827 14824
subst 14817 14820 14818 14825 14828
subst 14817 14818 14672 14819 14829
refl 14814
law 14831
subst 14816 14809 14672 14830 14832
+ 1 14811
= 14812 14834
refl 14810
law 14836
subst 14835 12368 5 12394 14837
subst 14813 14814 14807 14833 14838
spec 12401 6982 12402
subst 14806 14810 14807 14839 14840
subst 14806 14807 14673 14808 14841
= 14307 70
refl 1930
law 14844
subst 14843 1929 14322 14548 14845
subst 14803 14804 14673 14842 14846
refl 1931
law 14848
subst 14802 1930 14673 14847 14849
subst 14767 14768 14674 14801 14850
refl 1932
law 14852
subst 14766 1931 14674 14851 14853
subst 14671 14675 14315 14765 14854
refl 1933
law 14856
subst 14670 1932 14315 14855 14857
subst 14311 14652 14589 14669 14858
subst 14311 14589 14316 14651 14859
subst 14311 14316 1934 14588 14860
gen 14861
gen 14862
gen 14863
mp 1938 14306 14864
intro 14865
* 8946 5
* 14256 1
s 14868
= 14867 14869
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
= 58 231
imp 14877 89
all 14878
spec 10427 193 2935
spec 1779 1 2935
mp 1779 14880 14881
= 113 127
imp 14883 89
all 14884
imp 14885 89
imp 2136 186
imp 10255 14887
spec 13967 17 13968
spec 14888 112 14889
+ 193 5
= 14891 17
spec 1943 5 2935
+ 6 17
= 14894 1
+ 51 13
+ 168 5
= 1 14897
= 14897 1
+ 887 5
= 14900 1
+ 51 18
= 14902 216
refl 13824
law 14904
subst 14903 8 13 12578 14905
+ 887 1
+ 51 25
= 14907 14908
spec 14360 5 14361
spec 14909 1 14910
subst 14901 13824 14896 14906 14911
= 14897 13
= 168 1
+ 5 51
spec 11697 51 11698
+ 17 51
= 1 14917
= 14917 1
+ 5 0
s 14920
+ 17 0
s 14922
= 14923 193
add0 5
law 14925
refl 14921
law 14927
subst 14924 14920 5 14926 14928
addS 5 0
law 14930
subst 14919 14921 6 14929 14931
refl 14915
law 14933
subst 14918 14915 6 14932 14934
subst 14914 14915 12532 14916 14935
refl 7
law 14937
subst 14913 6 12532 14936 14938
subst 14899 14358 14896 14912 14939
subst 14898 7 14896 14940 14938
+ 216 5
spec 14360 1 14361
spec 14359 5 14943
= 14894 42
= 6 1
+ 1 51
spec 15 1 2935
spec 14 51 14948
= 1 14915
= 14915 1
+ 1 0
s 14952
= 14921 193
add0 1
law 14955
refl 14953
law 14957
subst 14954 14952 1 14956 14958
addS 1 0
law 14960
subst 14951 14953 193 14959 14961
refl 14947
law 14963
subst 14950 14947 193 14962 14964
subst 14946 14947 216 14949 14965
refl 14891
law 14967
subst 14945 193 216 14966 14968
subst 14895 14942 14896 14944 14969
subst 14895 14896 7 14941 14970
subst 14895 7 17 2935 14971
mp 14892 14893 14972
intro 14973
mp 1945 14890 14974
mp 14886 14975 2935
mp 11719 14882 14976
* 1708 5
s 14227
= 14978 14979
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
* 8946 1
* 8945 8945
* 8945 14988
s 14989
= 14987 14990
imp 14991 89
all 14992
= 216 8945
imp 14994 89
all 14995
imp 14996 89
spec 1874 1907 2935
= 216 802
imp 14999 89
all 15000
imp 15001 89
imp 220 15002
imp 11896 15003
spec 1829 168 2935
spec 15004 231 15005
mp 11892 15006 11927
mp 10466 15007 2935
mp 14997 14998 15008
* 1116 417
s 15010
* 15011 5
s 14210
= 15012 15013
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
* 801 17
* 801 1707
* 15021 15022
+ 15023 5
* 1708 15024
= 15025 14979
imp 15026 89
all 15027
imp 15028 89
* 799 5
* 799 8945
* 15030 15031
+ 15032 1
spec 15018 15033 2935
* 8946 15033
* 14256 15032
s 15036
= 15035 15037
spec 15027 15032 2935
= 15025 1
* 8946 15032
+ 15041 14987
* 1708 15023
+ 15043 14978
= 15044 1
+ 15041 14990
* 1707 1707
* 1707 15047
s 15048
+ 15043 15049
= 15050 1
* 2019 15032
s 15052
+ 15041 15053
* 8986 15023
s 15055
+ 15043 15056
= 15057 1
+ 8946 2019
* 15059 15032
s 15060
+ 1708 8986
* 15062 15023
s 15063
* 1 15023
s 15065
= 15064 15066
= 1 14226
= 14226 1
+ 799 168
* 15070 304
s 15071
+ 801 799
* 15073 323
s 15074
= 15075 1
+ 8945 2019
s 15077
= 1 15062
+ 1708 1
+ 1707 1
s 15081
= 15080 15082
spec 11 8945 2935
spec 15083 2019 15084
refl 15059
law 15086
subst 15079 15059 15078 15085 15087
= 15075 193
* 15073 1
+ 2072 1785
= 15090 15091
+ 1116 5
* 15093 1
+ 11138 59
= 15094 15095
all 15096
spec 80 799 2935
spec 15097 168 15098
spec 15092 304 15099
refl 15072
law 15101
subst 15089 15071 15077 15100 15102
subst 15076 15078 15059 15088 15103
s 7340
= 14226 15105
+ 799 17
s 15107
= 1 15073
addS 799 17
law 15110
refl 15070
law 15112
subst 15109 15070 15108 15111 15113
= 1116 193
+ 801 112
= 1 15116
refl 15107
law 15118
subst 15117 15107 127 2935 15119
refl 801
law 15121
subst 15115 127 15107 15120 15122
subst 12543 15108 15070 15114 15123
refl 14256
law 15125
subst 15106 801 15070 15124 15126
subst 15069 15072 15059 15104 15127
subst 15068 14256 15059 15128 15126
refl 15061
law 15130
subst 15067 15059 14256 15129 15131
+ 15041 15052
s 15133
+ 15043 15055
s 15135
= 15136 193
= 1 15063
* 15062 1
* 1708 1
* 8986 1
+ 15140 15141
= 15139 15142
+ 15011 5
* 15144 1
* 15011 1
+ 15146 59
= 15145 15147
all 15148
spec 80 8946 2935
spec 15149 2019 15150
spec 15143 15032 15151
refl 15060
law 15153
subst 15138 15060 15133 15152 15154
refl 15134
law 15156
subst 15137 15133 15060 15155 15157
addS 15041 15052
law 15159
subst 15058 15134 15061 15158 15160
subst 15058 15061 15037 15132 15161
+ 15043 193
= 15050 15163
= 1 15055
= 15055 1
* 168 15030
* 304 15031
* 15167 15168
* 323 15022
* 1 15170
= 15171 15048
* 799 15021
= 1 15173
= 15173 1
* 168 5
* 799 15176
* 799 17
* 801 15178
= 15179 2072
refl 15177
law 15181
subst 15180 15176 304 2935 15182
+ 14676 5407
+ 7202 15184
+ 5 15185
= 1 15179
= 15179 1
+ 5 7202
* 13138 15189
* 12514 12984
= 15191 1
+ 15189 15184
+ 12984 1
+ 17 14377
= 15194 15195
spec 12276 7202 12277
spec 15196 15184 15197
* 51 15189
* 112 15189
+ 15199 15200
* 51 12984
* 127 12984
+ 15202 15203
= 15204 1
+ 15189 15200
+ 12984 15203
= 15207 15194
= 15203 1
+ 5407 14676
+ 1 1681
= 14345 15211
spec 15 5407 2935
spec 15212 14676 15213
* 112 7202
+ 148 15215
* 127 6965
+ 146 15217
= 15218 1
+ 5407 15215
+ 1681 15217
= 15221 14345
= 15217 1
* 5 1876
* 17 288
= 15225 70
refl 15224
law 15227
subst 15226 1876 6965 7045 15228
* 5407 17
* 1681 1
* 17 266
= 15231 15232
spec 7153 112 7154
spec 15233 17 15234
* 148 17
* 146 112
= 15237 5427
refl 15236
law 15239
subst 15238 148 5407 13723 15240
= 1 15237
* 146 1
* 127 70
= 15243 15244
spec 13698 5 13699
spec 15245 17 15246
subst 15242 15236 15215 15247 15240
subst 15223 15236 15230 15241 15248
subst 15223 15230 15224 15235 15249
subst 15223 15224 14676 15229 15250
refl 15220
law 15252
subst 15222 15215 14676 15251 15253
+ 1 15217
= 15218 15255
refl 15216
law 15257
subst 15256 148 5407 13723 15258
subst 15219 15220 15210 15254 15259
* 127 25
+ 146 266
= 15261 15262
* 231 8
+ 232 234
= 15264 15265
all 15266
spec 74 112 2935
spec 15267 5 15268
spec 15263 7202 15269
subst 15209 15216 15210 15260 15270
subst 15209 15210 15184 15214 15271
refl 15206
law 15273
subst 15208 15200 15184 15272 15274
+ 1 15203
= 15204 15276
= 15202 1
* 51 7202
+ 1101 15279
+ 8920 13768
= 15281 1
+ 5 15279
+ 17 13768
= 15284 25
spec 56 7202 2935
refl 15283
law 15287
subst 15285 15279 7202 15286 15288
+ 1 13768
= 15281 15290
refl 15280
law 15292
subst 15291 1101 5 13782 15293
subst 15282 15283 15189 15289 15294
spec 13789 7202 13795
subst 15278 15280 15189 15295 15296
refl 15201
law 15298
subst 15277 15199 15189 15297 15299
subst 15205 15206 15193 15275 15300
spec 13890 15189 13891
subst 15192 15201 15193 15301 15302
subst 15192 15193 15186 15198 15303
* 13138 15176
* 12514 15178
= 15306 13888
= 15178 1
* 887 5
* 13138 17
= 15310 1
+ 1101 69
+ 8920 1876
= 15313 1
+ 5 69
+ 17 1876
= 15316 25
refl 15315
law 15318
subst 15317 69 7202 7223 15319
= 15313 14701
refl 15312
law 15322
subst 15321 1101 5 13782 15323
subst 15314 15315 15189 15320 15324
= 13869 13872
spec 12536 17 12537
spec 15326 5 15327
subst 15311 15312 15189 15325 15328
= 15178 6982
= 799 1
spec 7415 51 7416
= 1 13345
= 13345 1
= 13350 193
add0 17
law 15336
refl 14923
law 15338
subst 15335 14922 17 15337 15339
addS 17 0
law 15341
subst 15334 14923 168 15340 15342
refl 14917
law 15344
subst 15333 14917 168 15343 15345
subst 15331 14917 887 15332 15346
refl 15176
law 15348
subst 15330 168 887 15347 15349
subst 15308 15309 15189 15329 15350
refl 15305
law 15352
subst 15307 15176 15189 15351 15353
* 1 15178
= 15179 15355
subst 15356 799 13138 13363 15182
subst 15188 15305 15190 15354 15357
subst 15188 15190 15186 15304 15358
subst 15187 15177 15186 15359 15182
+ 5 5407
* 887 15361
+ 17 1681
* 13138 15363
= 15364 1
+ 7202 14676
+ 15361 15366
+ 6965 14775
+ 15363 15368
= 15369 1
+ 5407 15366
+ 5 15371
+ 1681 15368
+ 17 15373
= 15374 25
= 15373 1
+ 7202 15210
+ 1681 14775
+ 6965 15378
= 15379 14377
refl 15377
law 15381
subst 15380 15210 15184 15214 15382
+ 1681 14377
+ 6965 14345
= 15384 15385
+ 5363 8
+ 5 7193
= 15387 15388
all 15389
spec 34 5407 2935
spec 15390 7202 15391
spec 15386 14676 15392
subst 15376 15377 15185 15383 15393
refl 15372
law 15395
subst 15375 15371 15185 15394 15396
+ 15363 1
+ 17 14345
= 15398 15399
spec 12276 5407 12277
spec 15400 15366 15401
subst 15370 15372 15186 15397 15402
* 51 15361
* 17 15361
+ 15404 15405
* 51 15363
* 112 15363
+ 15407 15408
= 15409 1
+ 15361 15405
+ 15363 15408
= 15412 15398
= 15408 1
+ 69 14811
* 112 1681
+ 1876 15416
= 15417 1
+ 7202 14811
+ 6965 15416
= 15420 14377
= 15416 1
* 7202 112
spec 14443 112 14444
* 1876 127
= 15425 7042
refl 14821
law 15427
subst 15426 69 7202 7223 15428
= 1 15425
spec 14719 112 14720
subst 15430 14821 14811 15431 15428
subst 15422 14821 15423 15429 15432
subst 15422 15423 14676 15424 15433
refl 15419
law 15435
subst 15421 14811 14676 15434 15436
+ 1 15416
= 15417 15438
refl 15415
law 15440
subst 15439 69 7202 7223 15441
subst 15418 15419 15366 15437 15442
* 112 25
+ 1876 223
= 15444 15445
spec 13196 5 13197
spec 15446 5407 15447
subst 15414 15415 15366 15443 15448
refl 15411
law 15450
subst 15413 15405 15366 15449 15451
+ 1 15408
= 15409 15453
= 15407 1
+ 1101 14480
* 51 1681
+ 8920 15457
= 15458 1
+ 5 14480
+ 17 15457
= 15461 25
spec 56 5407 2935
refl 15460
law 15464
subst 15462 14480 5407 15463 15465
+ 1 15457
= 15458 15467
refl 15456
law 15469
subst 15468 1101 5 13782 15470
subst 15459 15460 15361 15466 15471
spec 13789 5407 13795
subst 15455 15456 15361 15472 15473
refl 15406
law 15475
subst 15454 15404 15361 15474 15476
subst 15410 15411 15367 15452 15477
spec 15326 15361 15327
subst 15365 15406 15367 15478 15479
subst 15365 15367 15186 15403 15480
* 887 15030
* 13138 15021
= 15483 13869
= 15021 1
* 13138 5
* 12514 17
= 15487 1
+ 1101 148
+ 8920 146
= 15490 1
+ 5 148
+ 17 146
= 15493 25
refl 15492
law 15495
subst 15494 148 5407 13723 15496
+ 1 146
= 15490 15498
refl 15489
law 15500
subst 15499 1101 5 13782 15501
subst 15491 15492 15361 15497 15502
spec 13890 5 13891
subst 15488 15489 15361 15503 15504
= 15021 6982
refl 15030
law 15507
subst 15506 799 13138 13363 15508
subst 15485 15486 15361 15505 15509
refl 15482
law 15511
subst 15484 15030 15361 15510 15512
* 1 15021
= 15173 15514
refl 15167
law 15516
subst 15515 168 887 15347 15517
subst 15175 15482 15362 15513 15518
subst 15175 15362 15186 15481 15519
subst 15175 15186 15177 15360 15520
subst 15175 15177 8945 15183 15521
subst 15174 15167 8945 15522 15517
* 1707 1
= 15524 15048
= 1 15170
= 15170 1
* 304 799
* 15528 8945
* 323 801
* 15530 1707
* 1 1707
= 15531 15532
= 326 7340
spec 66 304 2935
spec 15534 799 15535
refl 15529
law 15537
subst 15533 15528 8945 15536 15538
= 1 15531
* 15530 1
* 323 2072
= 15541 15542
* 1566 1
* 417 59
= 15544 15545
all 15546
spec 86 304 2935
spec 15547 799 15548
spec 15543 8945 15549
subst 15540 15529 15168 15550 15538
subst 15527 15529 14988 15539 15551
refl 15168
law 15553
subst 15526 15168 14988 15552 15554
refl 14989
law 15556
subst 15525 14988 15168 15555 15557
subst 15172 8945 15167 15523 15558
* 15021 1
* 8986 15560
* 15173 326
= 15561 15562
* 7805 59
* 802 1568
= 15564 15565
all 15566
* 11134 59
* 2166 70
= 15568 15569
all 15570
all 15571
spec 1882 168 2935
spec 15572 304 15573
spec 15567 15030 15574
spec 15563 15031 15575
subst 15166 15169 14989 15559 15576
refl 15052
law 15578
subst 15165 15052 14989 15577 15579
refl 15046
law 15581
subst 15164 14989 15052 15580 15582
subst 15051 15054 15037 15162 15583
+ 15043 1
= 15044 15585
refl 15042
law 15587
subst 15586 14987 14990 2935 15588
subst 15045 15046 15037 15584 15589
+ 15023 1
* 1708 15591
+ 15043 15140
= 15592 15593
* 15011 8
+ 15012 15146
= 15595 15596
all 15597
spec 74 8946 2935
spec 15598 15032 15599
spec 15594 1 15600
subst 15040 15042 15037 15590 15601
mp 15038 15039 15602
intro 15603
mp 15029 15034 15604
intro 15605
mp 15020 2935 15606
intro 15607
gen 15608
mp 14993 15009 15609
intro 15610
dne 15611
mp 14986 2935 15612
intro 15613
gen 15614
mp 14879 14977 15615
intro 15616
dne 15617
mp 14876 2935 15618
intro 15619
gen 15620
mp 1905 2935 15621
intro 15622
dne 15623
intro 15624
intro 15625
intro 15626
intro 15627
gen 15628
gen 15629
gen 15630
gen 15631
mp 1928 14866 15632
intro 15633
* 288 69
= 15635 1
* 112 83
* 112 69
* 127 15638
= 15639 1
* 112 13298
* 146 148
= 1 15642
spec 15245 70 15246
refl 1878
law 15645
subst 15643 1878 15641 15644 15646
= 15639 266
= 15638 1
* 17 148
= 1 15650
= 15650 1
= 15650 70
refl 13298
law 15654
subst 15653 70 6982 7032 15655
subst 15652 14809 14672 14830 15656
subst 15651 13298 14672 15657 15655
* 17 64
= 15215 1
* 1 69
= 15224 59
refl 15661
law 15663
subst 15662 69 7202 7223 15664
* 6982 5
spec 14424 5 14425
* 70 5
= 15236 6982
refl 15668
law 15670
subst 15669 70 6982 7032 15671
= 1 15236
spec 7152 5 14434
subst 15673 15668 15659 15674 15671
subst 15660 15668 15666 15672 15675
subst 15660 15666 15661 15667 15676
subst 15660 15661 14672 15665 15677
= 15638 223
refl 83
law 15680
subst 15679 59 64 14405 15681
subst 15649 15659 14672 15678 15682
subst 15649 14672 13298 15658 15683
refl 15637
law 15685
subst 15648 83 13298 15684 15686
subst 15640 15641 1878 15647 15687
spec 13697 59 13700
subst 15636 15637 1878 15688 15689
gen 15690
gen 15691
gen 15692
gen 15693
mp 1883 15634 15694
intro 15695
spec 221 1 2935
mp 220 15697 2935
* 168 1
* 17 230
s 15700
= 15699 15701
imp 15702 89
all 15703
imp 15704 89
s 59
* 6 15706
= 15707 1869
spec 15703 15706 2935
s 64
* 193 15710
* 1 1
* 1 15712
s 15713
= 15711 15714
subst 876 5 193 2935 10706
s 6
* 6 5
s 15718
* 15717 15719
= 15720 1
+ 15712 15713
+ 15712 15722
+ 15712 15723
+ 1 15724
+ 1 15725
+ 1 15726
+ 51 15727
+ 51 15728
* 193 193
* 193 15730
s 15731
* 6 6
* 6 15733
s 15734
= 1 15735
= 15735 1
+ 15728 51
+ 1867 1868
+ 1867 15739
+ 1867 15740
+ 5 15741
+ 5 15742
+ 5 15743
+ 51 15744
+ 15745 51
= 15746 1
+ 15727 51
+ 51 15748
+ 15744 51
+ 51 15750
= 15751 216
= 15750 1
+ 51 15726
+ 1 15754
spec 13825 15726 13827
+ 15726 51
+ 1 15757
+ 15743 51
+ 5 15759
= 15760 8
= 15759 1
+ 51 15725
+ 1 15763
spec 13825 15725 13827
+ 15725 51
+ 1 15766
+ 15742 51
+ 5 15768
= 15769 8
= 15768 1
+ 51 15724
+ 1 15772
spec 13825 15724 13827
+ 15724 51
+ 1 15775
+ 15741 51
+ 5 15777
= 15778 8
= 15777 1
+ 51 15723
+ 15712 15781
+ 1867 216
+ 1867 1
+ 51 15784
= 15783 15785
+ 230 8
+ 230 1
+ 5 15788
= 15787 15789
all 15790
spec 34 15712 2935
spec 15791 51 15792
spec 15786 15723 15793
+ 15723 51
+ 15712 15795
+ 15740 51
+ 1867 15797
= 15798 15784
= 15797 1
+ 51 15722
+ 15712 15801
spec 15786 15722 15793
+ 15722 51
+ 15712 15804
+ 15739 51
+ 1867 15806
= 15807 15784
= 15806 1
+ 51 15713
+ 15712 15810
spec 15786 15713 15793
+ 15713 51
+ 15712 15813
+ 1868 51
+ 1867 15815
= 15816 15784
+ 1868 1
+ 1 1868
= 15818 15819
spec 15 15713 2935
spec 15820 51 15821
refl 15814
law 15823
subst 15817 15813 15810 15822 15824
+ 15739 1
+ 1867 15818
= 15826 15827
+ 230 5
+ 15829 1
= 15830 15787
all 15831
spec 23 15712 2935
spec 15832 15713 15833
spec 15828 51 15834
subst 15809 15814 15811 15825 15835
subst 15809 15811 15801 15812 15836
refl 15805
law 15838
subst 15808 15804 15801 15837 15839
+ 15740 1
+ 1867 15826
= 15841 15842
spec 15832 15722 15833
spec 15843 51 15844
subst 15800 15805 15802 15840 15845
subst 15800 15802 15781 15803 15846
refl 15796
law 15848
subst 15799 15795 15781 15847 15849
+ 15741 1
+ 1867 15841
= 15851 15852
spec 15832 15723 15833
spec 15853 51 15854
subst 15780 15796 15782 15850 15855
subst 15780 15782 15772 15794 15856
refl 15776
law 15858
subst 15779 15775 15772 15857 15859
+ 15742 1
+ 5 15851
= 15861 15862
spec 22 15724 12317
spec 15863 51 15864
subst 15771 15776 15773 15860 15865
subst 15771 15773 15763 15774 15866
refl 15767
law 15868
subst 15770 15766 15763 15867 15869
+ 15743 1
+ 5 15861
= 15871 15872
spec 22 15725 12317
spec 15873 51 15874
subst 15762 15767 15764 15870 15875
subst 15762 15764 15754 15765 15876
refl 15758
law 15878
subst 15761 15757 15754 15877 15879
+ 15744 1
+ 5 15871
= 15881 15882
spec 22 15726 12317
spec 15883 51 15884
subst 15753 15758 15755 15880 15885
subst 15753 15755 15728 15756 15886
refl 15749
law 15888
subst 15752 15748 15728 15887 15889
+ 15745 1
+ 51 15881
= 15891 15892
spec 14360 15727 14361
spec 15893 51 15894
subst 15747 15749 15729 15890 15895
s 15728
= 1 15746
+ 15728 0
s 15899
+ 15745 0
s 15901
= 15902 193
add0 15728
law 15904
refl 15900
law 15906
subst 15903 15899 15728 15905 15907
addS 15728 0
law 15909
subst 15747 15900 15897 15908 15910
refl 15738
law 15912
subst 15898 15738 15897 15911 15913
= 15735 193
= 15734 1
+ 1 15712
+ 1 15917
+ 51 15918
* 216 15919
+ 5 1867
+ 5 15921
+ 51 15922
* 12532 15923
= 15924 1
+ 1 15723
+ 15919 15926
+ 5 15740
+ 15923 15928
= 15929 1
+ 15918 15926
+ 51 15931
+ 15922 15928
+ 51 15933
= 15934 216
= 15933 1
+ 15917 15926
+ 1 15937
+ 15921 15928
+ 5 15939
= 15940 8
= 15939 1
+ 15712 15926
+ 1 15943
+ 1867 15928
+ 5 15945
= 15946 8
+ 1867 8
+ 5 15784
= 15948 15949
spec 15791 1 15792
spec 15950 15723 15951
refl 15944
law 15953
subst 15947 15943 15725 15952 15954
+ 15921 1
= 15956 15949
spec 22 15712 12317
spec 15957 15926 15958
subst 15942 15944 15726 15955 15959
refl 15938
law 15961
subst 15941 15937 15726 15960 15962
+ 15922 1
+ 5 15956
= 15964 15965
spec 22 15917 12317
spec 15966 15926 15967
subst 15936 15938 15727 15963 15968
refl 15932
law 15970
subst 15935 15931 15727 15969 15971
+ 15923 1
+ 51 15964
= 15973 15974
spec 14360 15918 14361
spec 15975 15926 15976
subst 15930 15932 15728 15972 15977
* 51 15919
* 1 15919
+ 15979 15980
* 51 15923
* 5 15923
+ 15982 15983
= 15984 1
+ 15919 15980
+ 15923 15983
= 15987 15973
= 15983 1
* 1 15918
+ 52 15990
* 5 15922
+ 12368 15992
= 15993 1
+ 1 15990
+ 5 15992
= 15996 8
= 15992 1
* 1 15917
+ 15712 15999
* 5 15921
+ 1867 16001
= 16002 15784
* 5 8
+ 1867 59
= 16004 16005
spec 73 1 12422
spec 16006 15712 16007
refl 16000
law 16009
subst 16003 15999 15722 16008 16010
spec 16006 15917 16007
subst 15998 16000 15723 16011 16012
refl 15995
law 16014
subst 15997 15990 15723 16013 16015
+ 1 15992
= 15993 16017
refl 15991
law 16019
subst 16018 52 1 12430 16020
subst 15994 15995 15926 16016 16021
spec 12437 15918 12438
subst 15989 15991 15926 16022 16023
refl 15986
law 16025
subst 15988 15980 15926 16024 16026
+ 1 15983
= 15984 16028
= 15982 1
* 51 15918
+ 14477 16031
* 51 15922
+ 14477 16033
= 16034 1
+ 51 16031
+ 51 16033
= 16037 216
= 16033 1
* 51 15917
+ 55 16040
* 51 15921
+ 1101 16042
= 16043 1
+ 1 16040
+ 5 16042
= 16046 8
= 16042 1
* 51 15712
+ 55 16049
* 51 1867
+ 1101 16051
= 16052 1
+ 1 16049
+ 5 16051
= 16055 8
spec 56 15712 2935
refl 16054
law 16058
subst 16056 16049 15712 16057 16059
+ 1 16051
= 16052 16061
refl 16050
law 16063
subst 16062 55 1 12911 16064
subst 16053 16054 15917 16060 16065
spec 13793 1 13794
spec 13792 15712 16067
subst 16048 16050 15917 16066 16068
refl 16045
law 16070
subst 16047 16040 15917 16069 16071
+ 1 16042
= 16043 16073
refl 16041
law 16075
subst 16074 55 1 12911 16076
subst 16044 16045 15918 16072 16077
spec 13792 15917 16067
subst 16039 16041 15918 16078 16079
refl 16036
law 16081
subst 16038 16031 15918 16080 16082
+ 1 16033
= 16034 16084
refl 16032
law 16086
subst 16085 14477 51 14492 16087
subst 16035 16036 15919 16083 16088
spec 14499 15918 14500
subst 16030 16032 15919 16089 16090
refl 15981
law 16092
subst 16029 15979 15919 16091 16093
subst 15985 15986 15927 16027 16094
spec 12536 1 12537
spec 12535 15919 16096
subst 15925 15981 15927 16095 16097
subst 15925 15927 15728 15978 16098
* 216 15730
* 12532 15733
= 16101 12533
= 15733 1
* 216 216
* 12532 12532
= 16105 1
+ 216 15917
spec 14359 15917 14943
* 1 216
+ 14497 16109
* 51 12532
* 5 12532
+ 16111 16112
= 16113 1
+ 216 16109
+ 12532 16112
= 16116 14358
= 16112 1
+ 52 15712
+ 12368 1867
+ 1 1867
= 16120 16121
refl 16119
law 16123
subst 16122 52 1 12430 16124
spec 12437 1 12438
subst 16118 16119 15917 16125 16126
refl 16115
law 16128
subst 16117 16109 15917 16127 16129
+ 1 16112
= 16113 16131
= 16111 1
+ 14477 1101
= 16134 1
+ 51 55
+ 51 1101
= 16137 216
refl 16136
law 16139
subst 16138 55 1 12911 16140
+ 1 1101
= 16134 16142
refl 14498
law 16144
subst 16143 14477 51 14492 16145
subst 16135 16136 216 16141 16146
spec 14499 1 14500
subst 16133 14498 216 16147 16148
refl 16110
law 16150
subst 16132 14497 216 16149 16151
subst 16114 16115 16107 16130 16152
spec 12535 216 16096
subst 16106 16110 16107 16153 16154
subst 16106 16107 15919 16108 16155
* 216 193
* 12532 6
= 16158 12533
refl 16157
law 16160
subst 16159 193 216 14966 16161
* 1 6
= 15733 16163
refl 15730
law 16165
subst 16164 193 216 14966 16166
subst 16103 16157 16104 16162 16167
subst 16103 16104 15919 16156 16168
refl 16100
law 16170
subst 16102 15730 15919 16169 16171
* 1 15733
= 15734 16173
refl 15731
law 16175
subst 16174 193 216 14966 16176
subst 15916 16100 15920 16172 16177
subst 15916 15920 15728 16099 16178
refl 15732
law 16180
subst 15915 15731 15728 16179 16181
subst 15737 15897 15738 15914 16182
subst 15737 15738 15729 15896 16183
subst 15736 15732 15729 16184 16181
+ 51 216
+ 51 15917
* 16186 16187
+ 51 12532
+ 51 15921
* 16189 16190
= 16191 1
+ 1 15926
+ 51 16193
+ 16187 16194
+ 5 15928
+ 51 16196
+ 16190 16197
= 16198 1
+ 15917 16194
+ 51 16200
+ 15921 16197
+ 51 16202
= 16203 216
= 16202 1
+ 15712 16194
+ 1 16206
+ 1867 16197
+ 5 16208
= 16209 8
= 16208 1
+ 15712 16193
+ 51 16212
+ 1867 16196
+ 51 16214
= 16215 216
= 16214 1
spec 15950 15926 15951
subst 16217 15944 15726 15955 16218
refl 16213
law 16220
subst 16216 16212 15726 16219 16221
spec 15786 16193 15793
subst 16211 16213 15754 16222 16223
refl 16207
law 16225
subst 16210 16206 15754 16224 16226
spec 15957 16194 15958
subst 16205 16207 15755 16227 16228
subst 16205 15755 15728 15756 16229
refl 16201
law 16231
subst 16204 16200 15728 16230 16232
+ 16190 1
+ 51 15956
= 16234 16235
spec 14360 15917 14361
spec 16236 16194 16237
subst 16199 16201 15729 16233 16238
* 51 16187
* 216 16187
+ 16240 16241
* 51 16190
* 12532 16190
+ 16243 16244
= 16245 1
+ 16187 16241
+ 16190 16244
= 16248 16234
= 16244 1
+ 1 15722
+ 16187 16251
+ 5 15739
+ 16190 16253
= 16254 1
+ 15917 16251
+ 51 16256
+ 15921 16253
+ 51 16258
= 16259 216
= 16258 1
+ 15712 16251
+ 1 16262
+ 1867 16253
+ 5 16264
= 16265 8
spec 15950 15722 15951
refl 16263
law 16268
subst 16266 16262 15926 16267 16269
spec 15957 16251 15958
subst 16261 16263 16193 16270 16271
refl 16257
law 16273
subst 16260 16256 16193 16272 16274
spec 16236 16251 16237
subst 16255 16257 16194 16275 16276
* 1 16187
+ 16240 16278
* 5 16190
+ 16243 16280
= 16281 1
+ 16187 16278
+ 16190 16280
= 16284 16234
= 16280 1
+ 52 15999
+ 12368 16001
= 16288 1
+ 1 15999
+ 5 16001
= 16291 8
refl 16290
law 16293
subst 16292 15999 15722 16008 16294
+ 1 16001
= 16288 16296
refl 16287
law 16298
subst 16297 52 1 12430 16299
subst 16289 16290 16251 16295 16300
spec 12437 15917 12438
subst 16286 16287 16251 16301 16302
refl 16283
law 16304
subst 16285 16278 16251 16303 16305
+ 1 16280
= 16281 16307
= 16243 1
+ 14477 16040
+ 14477 16042
= 16311 1
+ 51 16040
+ 51 16042
= 16314 216
refl 16313
law 16316
subst 16315 16040 15917 16069 16317
= 16311 16073
refl 16310
law 16320
subst 16319 14477 51 14492 16321
subst 16312 16313 16187 16318 16322
spec 14499 15917 14500
subst 16309 16310 16187 16323 16324
refl 16279
law 16326
subst 16308 16240 16187 16325 16327
subst 16282 16283 16252 16306 16328
spec 12535 16187 16096
subst 16250 16279 16252 16329 16330
subst 16250 16252 16194 16277 16331
refl 16247
law 16333
subst 16249 16241 16194 16332 16334
+ 1 16244
= 16245 16336
refl 16242
law 16338
subst 16337 16240 16187 16325 16339
subst 16246 16247 16195 16335 16340
* 16189 1
+ 55 12533
= 16342 16343
spec 12536 216 12537
spec 16344 16187 16345
subst 16192 16242 16195 16341 16346
subst 16192 16195 15729 16239 16347
* 193 1
s 16349
* 16186 16350
* 16189 15719
= 16352 16342
= 15719 1
+ 15917 51
+ 15921 51
= 16356 1
+ 51 15712
+ 1 16358
spec 13825 15712 13827
+ 15712 51
+ 1 16361
+ 1867 51
+ 5 16363
= 16364 8
= 15784 16121
spec 15 15712 2935
spec 16366 51 16367
refl 16362
law 16369
subst 16365 16361 16358 16368 16370
spec 15957 51 15958
subst 16357 16362 16359 16371 16372
subst 16357 16359 16187 16360 16373
s 15917
= 1 16356
+ 15917 0
s 16377
+ 15921 0
s 16379
= 16380 193
add0 15917
law 16382
refl 16378
law 16384
subst 16381 16377 15917 16383 16385
addS 15917 0
law 16387
subst 16357 16378 16375 16386 16388
refl 16355
law 16390
subst 16376 16355 16375 16389 16391
= 15719 193
= 15718 1
* 216 1
* 12532 5
= 16396 1
+ 55 15712
+ 1101 1867
= 16399 16121
refl 16398
law 16401
subst 16400 55 1 12911 16402
spec 12535 1 16096
subst 16397 16398 15917 16403 16404
= 15718 64
refl 16349
law 16407
subst 16406 193 216 14966 16408
subst 16394 16395 15917 16405 16409
refl 16350
law 16411
subst 16393 16349 15917 16410 16412
subst 16354 16375 16355 16392 16413
subst 16354 16355 16187 16374 16414
refl 16351
law 16416
subst 16353 16350 16187 16415 16417
* 1 15719
= 15720 16419
s 193
= 15717 1
+ 216 51
+ 12532 51
= 16424 1
+ 51 14947
+ 51 14915
= 16427 216
refl 16426
law 16429
subst 16428 14947 216 14949 16430
spec 14359 51 14943
subst 16425 16426 16186 16431 16432
s 216
= 1 16424
+ 216 0
s 16436
+ 12532 0
s 16438
= 16439 193
add0 216
law 16441
refl 16437
law 16443
subst 16440 16436 216 16442 16444
addS 216 0
law 16446
subst 16425 16437 16434 16445 16447
refl 16423
law 16449
subst 16435 16423 16434 16448 16450
= 15717 193
refl 16421
law 16453
subst 16452 193 216 14966 16454
subst 16422 16434 16423 16451 16455
subst 16422 16423 16186 16433 16456
* 16421 16350
refl 16458
law 16459
subst 16420 16421 16186 16457 16460
subst 15721 16351 16188 16418 16461
subst 15721 16188 15729 16348 16462
subst 15721 15729 15732 16185 16463
subst 15715 193 5 15716 16464
mp 15708 15709 16465
intro 16466
mp 15705 2935 16467
intro 16468
gen 16469
mp 196 15698 16470
intro 16471
dne 16472
intro 16473
gen 16474
mp 1875 15696 16475
intro 16476
= 8 799
imp 16478 89
all 16479
imp 16480 89
imp 16481 374
imp 220 16482
all 16483
imp 16484 1856
imp 16485 89
imp 16486 89
imp 220 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 1864 16492
all 16493
= 8 0
imp 16495 89
all 16496
imp 16497 89
imp 16498 374
imp 220 16499
all 16500
imp 16501 200
imp 16502 89
imp 16503 89
imp 220 16504
imp 16505 89
imp 16506 89
all 16507
imp 16508 89
ind 1864
= 59 168
imp 16511 89
all 16512
imp 16513 89
imp 16498 16514
imp 220 16515
all 16516
imp 102 89
imp 16517 16518
imp 16519 89
imp 16520 89
imp 1779 16521
imp 16522 89
spec 16507 193 2935
mp 1779 2935 14881
= 216 0
imp 16526 89
all 16527
imp 16528 89
spec 181 0 2935
imp 108 220
imp 1822 16531
all 16532
spec 125 51 2935
spec 16533 1 16534
spec 16532 0 16535
mp 220 16536 2935
mp 16498 16537 2935
mp 16529 16530 16538
intro 16539
dne 16540
intro 16541
intro 16542
gen 16543
mp 16517 2935 16544
mp 102 16545 10931
intro 16546
mp 16520 16525 16547
intro 16548
mp 16523 16524 16549
intro 16550
mp 16509 16510 16551
= 8 801
imp 16553 89
all 16554
imp 16555 89
imp 16556 374
imp 220 16557
all 16558
imp 2136 89
imp 16559 16560
imp 16561 89
imp 16562 89
imp 220 16563
imp 16564 89
imp 16565 89
all 16566
imp 16567 89
* 5 168
= 216 16569
imp 16570 89
all 16571
imp 16572 89
* 17 799
= 59 16574
imp 16575 89
all 16576
imp 16577 89
imp 16481 16578
imp 220 16579
all 16580
= 113 16569
imp 16582 89
all 16583
imp 16584 89
imp 16585 89
imp 16581 16586
imp 16587 89
imp 16588 89
imp 16573 16589
imp 16590 89
spec 16566 16163 2935
= 216 168
imp 16593 89
all 16594
imp 16595 89
spec 1829 1 2935
spec 1828 6 16597
mp 220 16598 2935
spec 1779 5 2935
mp 16596 16599 16600
mp 16573 2935 16601
= 1 168
imp 16603 89
= 70 112
imp 16605 89
all 16606
imp 16607 89
= 70 148
imp 16609 89
all 16610
imp 16611 89
imp 16608 16612
spec 1837 1 2935
spec 1836 5 16614
spec 16613 168 16615
imp 1891 875
imp 220 16617
spec 16618 1 2935
mp 220 16619 2935
spec 1839 17 9317
spec 209 168 9315
mp 16481 16622 2935
mp 16604 16623 2935
mp 1784 16621 16624
mp 1852 16620 16625
mp 374 16616 16626
mp 16578 2935 16627
intro 16628
= 64 16569
spec 16576 5 2935
= 6982 16574
subst 376 1 168 2935 9366
* 1 799
= 1785 16634
spec 66 168 2935
spec 16635 5 16636
subst 16632 168 1 16633 16637
mp 16630 16631 16638
intro 16639
mp 16578 2935 16640
intro 16641
mp 16604 16629 16642
intro 16643
dne 16644
intro 16645
intro 16646
gen 16647
mp 16581 2935 16648
= 8 16569
imp 16650 89
all 16651
imp 16652 89
spec 10068 1 10069
spec 11837 16163 16654
mp 121 16655 2935
spec 1847 1 2935
spec 1846 6 16657
mp 16596 16658 16600
mp 16653 16656 16659
mp 16585 16649 16660
intro 16661
mp 16588 16602 16662
intro 16663
mp 16591 16592 16664
intro 16665
intro 16666
mp 121 2935 2935
intro 16668
intro 16669
mp 1857 2935 16670
intro 16671
dne 16672
mp 121 16667 16673
intro 16674
mp 1855 2935 2935
intro 16676
intro 16677
mp 1857 2935 16678
intro 16679
dne 16680
mp 1855 16675 16681
intro 16682
mp 1858 2935 2935
intro 16684
intro 16685
mp 1860 2935 16686
intro 16687
dne 16688
mp 1858 16683 16689
intro 16690
mp 1860 2935 10233
intro 16692
dne 16693
mp 220 16691 16694
intro 16695
mp 1861 16696 2935
mp 16568 2935 16697
intro 16698
gen 16699
mp 1863 2935 16700
intro 16701
dne 16702
intro 16703
gen 16704
mp 16494 16552 16705
gen 16706
mp 1866 16477 16707
intro 16708
+ 12371 1
= 16710 69
imp 16711 89
all 16712
imp 16713 89
= 25 12371
imp 16715 89
all 16716
imp 16717 89
= 113 13183
imp 16719 89
all 16720
imp 16721 89
+ 13183 1
= 16723 5
imp 16724 89
all 16725
imp 16726 89
imp 16727 121
imp 16722 16728
spec 11838 12368 11839
spec 16729 59 16730
= 5 12368
spec 11678 12368 11679
= 1 12371
refl 12368
law 16735
subst 16734 12368 5 12394 16736
mp 16732 16733 16737
mp 16718 16731 16738
= 16723 148
imp 16740 89
all 16741
imp 16742 89
imp 220 16743
imp 14016 16744
= 147 264
imp 16746 89
all 16747
imp 16748 89
imp 108 16749
imp 11888 16750
all 16751
= 7178 112
imp 16753 89
all 16754
imp 16755 89
+ 6986 1
= 16757 148
imp 16758 89
all 16759
imp 16760 89
imp 108 16761
imp 16756 16762
all 16763
all 16764
spec 157 5 2935
spec 16765 5 16766
spec 16752 51 16767
spec 16745 1 16768
mp 10268 16769 10270
mp 220 16770 2935
mp 16714 16739 16771
intro 16772
gen 16773
gen 16774
mp 1848 16709 16775
intro 16776
+ 14917 1
= 16778 14915
imp 16779 89
all 16780
imp 16781 89
= 13062 18
imp 16783 89
all 16784
imp 16785 89
imp 16786 11835
all 16787
spec 166 5 2935
spec 16788 1 16789
spec 164 51 16790
= 169 14915
imp 16792 89
all 16793
imp 16794 89
= 16778 168
imp 16796 89
all 16797
imp 16798 89
+ 13345 1
= 16800 799
imp 16801 89
all 16802
imp 16803 89
= 16800 5
imp 16805 89
all 16806
imp 16807 89
imp 10326 16808
imp 16804 16809
+ 12544 1
= 16811 17
imp 16812 89
all 16813
imp 16814 89
= 16811 5
imp 16816 89
all 16817
imp 16818 89
imp 108 16819
imp 16815 16820
all 16821
spec 125 14915 2935
spec 16822 6 16823
spec 16810 14947 16824
= 14915 6
imp 14919 16808
spec 110 14915 2935
spec 16827 6 16828
refl 6
law 16830
subst 16603 6 12532 14936 16831
subst 14919 12532 6 16832 14916
mp 16826 16829 16833
mp 16799 16825 16834
= 7 14915
imp 16836 89
all 16837
imp 16838 89
= 800 168
imp 16840 89
all 16841
imp 16842 89
imp 186 10326
imp 16843 16844
spec 10335 193 10336
spec 16845 14947 16846
mp 173 16847 2935
= 193 14947
imp 14946 186
spec 110 193 2935
spec 16850 14947 16851
subst 14950 14947 216 14949 14964
subst 14946 216 14947 16853 14966
mp 16849 16852 16854
mp 16839 16848 16855
mp 16795 16835 16856
mp 16782 16791 16857
intro 16858
gen 16859
gen 16860
mp 1841 16777 16861
intro 16862
= 266 1876
imp 16864 89
all 16865
imp 16866 89
* 112 64
= 16868 69
spec 16865 64 2935
* 127 7202
= 16871 1
* 223 5
* 264 17
= 16874 6982
refl 16873
law 16876
subst 16875 223 17 2935 16877
= 1 16874
spec 13698 1 13699
spec 13228 5 16880
subst 16879 16873 16868 16881 16877
subst 16872 16873 69 16878 16882
mp 16869 16870 16883
intro 16884
mp 16867 2935 16885
intro 16886
gen 16887
mp 226 2935 16888
intro 16889
dne 16890
intro 16891
gen 16892
gen 16893
gen 16894
mp 1838 16863 16895
intro 16896
+ 14477 1
= 16898 69
imp 16899 89
all 16900
imp 16901 89
= 216 14477
imp 16903 89
all 16904
imp 16905 89
= 16898 5
imp 16907 89
all 16908
imp 16909 89
imp 16910 220
imp 16906 16911
spec 16533 14477 16534
spec 16912 59 16913
= 51 14477
= 51 1
imp 16916 220
spec 110 51 2935
spec 16917 14477 16918
= 1 14477
refl 14477
law 16921
subst 16920 14477 51 14492 16922
mp 16915 16919 16923
mp 16906 16914 16924
= 16898 148
imp 16926 89
all 16927
imp 16928 89
imp 220 16929
imp 2000 16930
= 11907 264
imp 16932 89
all 16933
imp 16934 89
imp 108 16935
imp 1887 16936
all 16937
spec 11922 5 11923
spec 16938 51 16939
spec 16931 1 16940
mp 1822 16941 2935
mp 220 16942 2935
mp 16902 16925 16943
intro 16944
intro 16945
gen 16946
gen 16947
mp 1830 16897 16948
intro 16949
imp 1807 89
all 16951
= 10949 17
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
imp 2117 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
* 193 5
spec 1797 16963 2935
spec 16962 17 16964
imp 8028 89
spec 8027 1 2935
imp 10956 2125
* 1908 1
+ 16969 5
= 16970 304
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
imp 8032 16975
imp 16976 89
imp 16977 8041
all 16978
= 1800 323
imp 16980 89
all 16981
imp 16982 89
imp 16983 89
imp 841 16984
imp 16985 89
imp 16986 8051
all 16987
all 16988
spec 1811 112 2935
spec 16989 17 16990
spec 16979 5 16991
spec 16968 1 16992
mp 1807 16993 2935
mp 850 16967 16994
intro 16995
mp 16966 2935 16996
intro 16997
gen 16998
mp 16952 16965 16999
intro 17000
dne 17001
gen 17002
gen 17003
gen 17004
mp 1818 16950 17005
intro 17006
mp 1806 2935 11075
intro 17008
dne 17009
mp 841 2935 17010
mp 1804 2935 2935
intro 17012
intro 17013
mp 1806 2935 17014
intro 17015
dne 17016
spec 1147 1 2935
= 231 1
= 1 11088
subst 17020 1800 127 2935 11099
subst 17019 1800 843 11100 17021
mp 844 17018 17022
intro 17023
mp 1149 2935 17024
intro 17025
gen 17026
mp 1803 17017 17027
intro 17028
dne 17029
mp 847 17011 17030
intro 17031
intro 17032
gen 17033
gen 17034
gen 17035
gen 17036
mp 1812 17007 17037
intro 17038
= 1786 168
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
imp 1784 17044
imp 17045 89
imp 17046 89
all 17047
imp 17048 89
imp 1796 17049
all 17050
= 7 168
imp 17052 89
all 17053
imp 17054 89
+ 15699 5
= 17056 0
imp 17057 89
all 17058
imp 17059 89
imp 17060 89
imp 17055 17061
imp 17062 89
imp 17063 89
all 17064
imp 17065 89
ind 1796
+ 58 0
= 17068 0
imp 17069 89
all 17070
imp 17071 89
imp 17072 89
imp 1779 17073
imp 17074 89
spec 17064 0 2935
* 193 0
+ 17077 0
= 17078 0
spec 17070 0 2935
* 6 0
+ 17081 0
= 17082 1
mul0 193
law 17084
add0 17077
law 17086
subst 17083 17077 0 17085 17087
mp 17079 17080 17088
intro 17089
mp 17072 16525 17090
intro 17091
mp 17075 17076 17092
intro 17093
mp 17066 17067 17094
+ 2072 5
= 17096 799
imp 17097 89
all 17098
imp 17099 89
imp 17100 89
imp 13990 17101
imp 17102 89
imp 17103 89
all 17104
imp 17105 89
mp 1790 2935 2935
intro 17107
intro 17108
mp 1792 2935 17109
intro 17110
dne 17111
+ 11138 5
= 17113 801
imp 17114 89
all 17115
imp 17116 89
imp 17117 89
imp 7773 17118
imp 17119 89
imp 17120 89
all 17121
imp 17122 89
= 6 799
imp 17124 89
s 168
+ 17126 1
= 17127 801
imp 17128 89
all 17129
imp 17130 89
+ 2072 168
= 17132 799
imp 17133 89
all 17134
imp 17135 89
imp 17136 89
imp 17131 17137
imp 17138 89
spec 17121 6 2935
imp 14914 89
= 9198 5
imp 17142 89
all 17143
imp 17144 89
imp 17141 17145
imp 10326 17146
spec 210 6 2935
spec 17147 799 17148
mp 10276 17149 2935
mp 17125 17150 2935
mp 17131 2935 17151
+ 1785 6
= 17153 168
spec 17134 1 2935
+ 802 168
= 17156 1
s 1786
s 11122
= 17159 193
refl 17158
law 17161
subst 17160 1786 17 2935 17162
addS 1785 5
law 17164
subst 17157 17158 168 17163 17165
mp 17154 17155 17166
intro 17167
mp 17136 17152 17168
intro 17169
mp 17139 17140 17170
intro 17171
mp 17123 2935 17172
intro 17173
+ 2072 0
= 17175 799
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
imp 11896 17180
imp 17181 89
spec 17121 0 2935
spec 1779 112 2935
mp 11896 2935 17184
* 799 193
+ 17186 0
= 17187 168
spec 17177 193 2935
+ 11567 0
= 17190 1
+ 1785 799
= 11407 1
+ 64 1
+ 64 168
= 17194 17195
= 1 801
subst 16603 6 799 2935 16831
refl 799
law 17199
subst 17197 799 6 17198 17200
+ 58 6
refl 17202
law 17203
subst 17196 6 799 17201 17204
subst 17193 17153 168 17166 17205
mulS 799 1
law 17207
add0 17186
law 17209
subst 17191 17186 17192 17208 17210
subst 17191 17192 168 17206 17211
mp 17188 17189 17212
intro 17213
mp 17179 17185 17214
intro 17215
mp 17182 17183 17216
intro 17217
mp 17123 2935 17218
intro 17219
mp 17125 17174 17220
intro 17221
dne 17222
mp 17123 2935 17223
intro 17224
gen 17225
mp 1789 17112 17226
intro 17227
dne 17228
intro 17229
mp 1792 2935 11296
intro 17231
dne 17232
mp 1784 17230 17233
mp 17106 2935 17234
intro 17235
gen 17236
mp 1795 2935 17237
intro 17238
dne 17239
intro 17240
gen 17241
mp 17051 17095 17242
gen 17243
mp 1798 17039 17244
intro 17245
imp 97 1779
spec 175 0 2935
spec 17247 1 17248
mp 97 17249 13972
gen 17250
mp 1780 17246 17251
intro 17252
= 51 1108
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
imp 1106 17258
imp 17259 89
= 51 1145
imp 17261 89
all 17262
imp 17263 89
imp 17264 89
imp 1143 17265
imp 17266 89
= 7 14256
imp 17268 89
all 17269
imp 17270 89
* 1 14256
+ 17272 5
= 323 17273
imp 17274 89
all 17275
imp 17276 89
imp 17277 89
imp 17271 17278
imp 17279 89
imp 17280 8092
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
= 51 1178
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
imp 1176 17290
imp 17291 89
imp 17292 89
imp 17285 17293
imp 17294 89
imp 17295 89
imp 17267 17296
imp 17297 89
imp 17298 89
all 17299
imp 17300 89
imp 17301 89
all 17302
imp 17303 89
imp 1706 17304
all 17305
imp 17306 89
imp 17260 17307
imp 17308 89
imp 17309 89
imp 17260 17310
imp 17311 89
imp 17312 89
all 17313
imp 17314 89
spec 1769 51 2935
s 14477
= 366 17317
imp 17318 89
all 17319
imp 17320 89
* 1 17317
+ 17322 51
= 51 17323
imp 17324 89
all 17325
imp 17326 89
imp 17327 89
imp 17321 17328
imp 17329 89
* 799 51
s 17331
= 169 17332
imp 17333 89
all 17334
imp 17335 89
* 1 17332
+ 17337 17
= 51 17338
imp 17339 89
all 17340
imp 17341 89
imp 17342 89
imp 17336 17343
imp 17344 89
* 1170 51
s 17346
= 1169 17347
imp 17348 89
all 17349
imp 17350 89
* 1 17347
+ 17352 69
= 51 17353
imp 17354 89
all 17355
imp 17356 89
imp 17357 89
imp 17351 17358
imp 17359 89
imp 17360 89
imp 2291 17361
imp 17362 89
imp 17363 89
imp 17345 17364
imp 17365 89
imp 17366 89
all 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
imp 1706 17372
all 17373
imp 17374 89
imp 17330 17375
imp 17376 89
imp 17377 89
imp 17330 17378
imp 17379 89
spec 17313 51 2935
= 249 17317
= 249 1
imp 17383 370
spec 110 249 2935
spec 17384 17317 17385
+ 51 51
= 1 17317
= 17317 1
= 1 17387
= 17387 1
+ 51 0
s 17392
= 17393 193
add0 51
law 17395
refl 17393
law 17397
subst 17394 17392 51 17396 17398
addS 51 0
law 17400
subst 17391 17393 249 17399 17401
refl 17387
law 17403
subst 17390 17387 249 17402 17404
= 17317 193
refl 17317
law 17407
subst 17406 14477 51 14492 17408
subst 17389 249 17387 17405 17409
subst 17388 17317 17387 17410 17408
subst 17383 17387 17317 17411 17405
mp 17382 17386 17412
mp 17321 2935 17413
* 0 17317
+ 17415 51
= 51 17416
spec 17325 0 2935
= 1 17416
= 17416 1
+ 0 51
spec 3 51 2935
= 17416 14947
= 17415 1
* 0 17387
spec 49 17387 2935
= 17415 48
refl 17415
law 17428
subst 17427 17317 17387 17410 17429
subst 17424 17425 0 17426 17430
refl 17416
law 17432
subst 17423 17415 0 17431 17433
subst 17420 17421 51 17422 17434
subst 17419 17416 51 17435 17433
mp 17417 17418 17436
intro 17437
mp 17327 17414 17438
intro 17439
mp 17330 2935 17440
mp 17374 17441 13978
intro 17442
mp 17377 17441 17443
intro 17444
mp 17380 17381 17445
intro 17446
mp 17315 17316 17447
intro 17448
gen 17449
gen 17450
gen 17451
gen 17452
mp 1775 17253 17453
intro 17454
imp 2960 191
+ 0 1583
+ 887 676
= 17457 17458
imp 17459 89
all 17460
imp 17461 89
imp 17462 89
all 17463
imp 17464 89
imp 2975 320
imp 2990 338
imp 2993 341
imp 17468 89
imp 17467 17469
imp 17470 89
imp 2978 17471
imp 17472 89
imp 17466 17473
imp 17474 89
imp 17475 89
imp 17465 17476
imp 17477 89
imp 17478 89
all 17479
imp 17480 89
imp 2962 17481
imp 17482 89
imp 17456 17483
imp 17484 89
imp 17485 89
all 17486
+ 0 664
+ 133 667
= 17488 17489
imp 17490 89
all 17491
imp 17492 89
imp 17493 89
all 17494
imp 17495 89
imp 17496 776
imp 17497 89
imp 17498 89
all 17499
imp 17500 89
imp 663 17501
imp 17502 89
imp 749 17503
imp 17504 89
imp 17505 89
all 17506
imp 17507 89
imp 3204 191
+ 231 683
+ 133 443
= 17510 17511
imp 17512 89
all 17513
imp 17514 89
imp 17515 89
all 17516
imp 17517 89
imp 3219 320
imp 3233 338
imp 3235 341
imp 17521 89
imp 17520 17522
imp 17523 89
imp 3221 17524
imp 17525 89
imp 17519 17526
imp 17527 89
imp 17528 89
imp 17518 17529
imp 17530 89
imp 17531 89
all 17532
imp 17533 89
imp 3206 17534
imp 17535 89
imp 17509 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
all 17541
spec 364 231 2935
spec 17542 0 17543
spec 17508 51 17544
= 7042 1681
refl 5407
law 17547
subst 17546 5 1 11681 17548
* 51 323
+ 6646 17550
+ 17551 1583
* 0 323
+ 17553 6574
+ 17554 17
+ 17555 676
= 17552 17556
imp 17557 89
all 17558
imp 17559 89
imp 17560 89
all 17561
imp 17562 89
imp 17563 3033
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 2962 17568
imp 17569 89
imp 3013 17570
imp 17571 89
+ 887 667
= 17488 17573
imp 17574 89
all 17575
imp 17576 89
imp 17577 89
all 17578
imp 17579 89
imp 17580 739
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
imp 663 17585
imp 17586 89
imp 718 17587
imp 17588 89
+ 6575 664
+ 6647 17
+ 17591 667
= 17590 17592
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 17599 776
imp 17600 89
imp 17601 89
all 17602
imp 17603 89
imp 663 17604
imp 17605 89
imp 749 17606
imp 17607 89
imp 17608 5600
imp 3117 17609
imp 17589 17610
imp 660 17611
imp 645 17612
+ 0 683
+ 887 443
= 17614 17615
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
all 17620
imp 17621 89
imp 17622 3244
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
imp 3206 17627
imp 17628 89
imp 3205 17629
imp 17630 89
imp 3215 3275
imp 17632 89
imp 17633 89
all 17634
imp 17635 89
imp 3206 17636
imp 17637 89
imp 3254 17638
imp 17639 89
+ 6578 683
+ 6649 17
+ 17642 443
= 17641 17643
imp 17644 89
all 17645
imp 17646 89
imp 17647 89
all 17648
imp 17649 89
imp 17650 17529
imp 17651 89
imp 17652 89
all 17653
imp 17654 89
imp 3206 17655
imp 17656 89
imp 17509 17657
imp 17658 89
imp 17659 543
imp 17640 17660
imp 17631 17661
imp 3201 17662
imp 645 17663
all 17664
+ 0 402
+ 887 406
= 17666 17667
imp 17668 89
all 17669
imp 17670 89
imp 17671 89
all 17672
imp 17673 89
imp 17674 3383
imp 17675 89
imp 17676 89
all 17677
imp 17678 89
imp 3347 17679
imp 17680 89
imp 3346 17681
imp 17682 89
+ 3256 406
= 403 17684
imp 17685 89
all 17686
imp 17687 89
imp 17688 89
all 17689
imp 17690 89
imp 17691 3413
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
imp 3347 17696
imp 17697 89
imp 3393 17698
imp 17699 89
imp 3345 191
* 0 385
+ 17702 6648
+ 17703 402
* 51 385
+ 6576 17705
+ 17706 17
+ 17707 406
= 17704 17708
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 3359 320
imp 3372 338
imp 3374 341
imp 17718 89
imp 17717 17719
imp 17720 89
imp 3361 17721
imp 17722 89
imp 17716 17723
imp 17724 89
imp 17725 89
imp 17715 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 3347 17731
imp 17732 89
imp 17701 17733
imp 17734 89
imp 17735 543
imp 17700 17736
imp 17683 17737
imp 3342 17738
imp 645 17739
all 17740
all 17741
+ 0 452
+ 887 454
= 17743 17744
imp 17745 89
all 17746
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
imp 17751 3511
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
imp 3471 17756
imp 17757 89
imp 3470 17758
imp 17759 89
+ 390 452
= 17761 3473
imp 17762 89
all 17763
imp 17764 89
imp 17765 89
all 17766
imp 17767 89
imp 17768 3541
imp 17769 89
imp 17770 89
all 17771
imp 17772 89
imp 3471 17773
imp 17774 89
imp 3521 17775
imp 17776 89
imp 3469 191
* 0 390
+ 17779 12521
+ 17780 452
* 0 304
* 51 390
+ 17782 17783
+ 17784 17
+ 17785 454
= 17781 17786
imp 17787 89
all 17788
imp 17789 89
imp 17790 89
all 17791
imp 17792 89
imp 3484 320
imp 3500 338
imp 3502 341
imp 17796 89
imp 17795 17797
imp 17798 89
imp 3486 17799
imp 17800 89
imp 17794 17801
imp 17802 89
imp 17803 89
imp 17793 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
imp 3471 17809
imp 17810 89
imp 17778 17811
imp 17812 89
imp 17813 543
imp 17777 17814
imp 17760 17815
imp 401 17816
imp 645 17817
all 17818
all 17819
all 17820
= 366 390
imp 17822 89
all 17823
imp 17824 89
= 59 451
imp 17826 89
all 17827
imp 17828 89
= 1 390
imp 375 17830
imp 17829 17831
all 17832
imp 17833 89
imp 17825 17834
imp 17835 89
= 385 0
imp 17837 448
imp 17837 89
+ 0 3487
+ 887 3489
= 17840 17841
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
all 17846
imp 17847 89
= 454 5
imp 17849 89
all 17850
imp 17851 89
imp 17852 301
imp 17852 89
* 2200 5
+ 230 17855
* 2200 1
+ 112 17857
= 17856 17858
imp 17859 89
all 17860
imp 17861 89
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
all 17866
imp 17867 89
imp 17868 696
imp 17868 89
imp 17870 699
imp 17871 89
imp 17869 17872
imp 17873 89
imp 17854 17874
imp 17875 89
imp 17853 17876
imp 17877 89
imp 17878 89
imp 17848 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 17839 17884
imp 17885 89
imp 17838 17886
imp 17887 89
imp 17837 320
+ 323 3487
+ 720 3489
= 17890 17891
imp 17892 89
all 17893
imp 17894 89
imp 17895 89
all 17896
imp 17897 89
imp 17852 448
imp 17868 466
imp 17870 469
imp 17901 89
imp 17900 17902
imp 17903 89
imp 17854 17904
imp 17905 89
imp 17899 17906
imp 17907 89
imp 17908 89
imp 17898 17909
imp 17910 89
imp 17911 89
all 17912
imp 17913 89
imp 17839 17914
imp 17915 89
imp 17889 17916
imp 17917 89
imp 17837 191
+ 17553 12521
+ 17920 3487
+ 17782 17550
+ 17922 17
+ 17923 3489
= 17921 17924
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
imp 17852 320
imp 17868 338
imp 17870 341
imp 17934 89
imp 17933 17935
imp 17936 89
imp 17854 17937
imp 17938 89
imp 17932 17939
imp 17940 89
imp 17941 89
imp 17931 17942
imp 17943 89
imp 17944 89
all 17945
imp 17946 89
imp 17839 17947
imp 17948 89
imp 17919 17949
imp 17950 89
imp 17951 543
imp 17918 17952
imp 17888 17953
imp 17836 17954
imp 645 17955
all 17956
all 17957
all 17958
all 17959
= 366 451
imp 17961 89
all 17962
imp 17963 89
= 59 2202
imp 17965 89
all 17966
imp 17967 89
= 1 451
imp 375 17969
imp 17968 17970
all 17971
imp 17972 89
imp 17964 17973
imp 17974 89
= 390 0
imp 17976 448
imp 17976 89
+ 0 17855
+ 666 17857
= 17979 17980
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
= 3489 5
imp 17988 89
all 17989
imp 17990 89
imp 17991 301
imp 17991 89
* 2514 5
+ 230 17994
* 2514 1
+ 112 17996
= 17995 17997
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
all 18005
imp 18006 89
imp 18007 696
imp 18007 89
imp 18009 699
imp 18010 89
imp 18008 18011
imp 18012 89
imp 17993 18013
imp 18014 89
imp 17992 18015
imp 18016 89
imp 18017 89
imp 17987 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
imp 17978 18023
imp 18024 89
imp 17977 18025
imp 18026 89
imp 17976 320
+ 323 17855
+ 720 17857
= 18029 18030
imp 18031 89
all 18032
imp 18033 89
imp 18034 89
all 18035
imp 18036 89
imp 17991 448
imp 18007 466
imp 18009 469
imp 18040 89
imp 18039 18041
imp 18042 89
imp 17993 18043
imp 18044 89
imp 18038 18045
imp 18046 89
imp 18047 89
imp 18037 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 17978 18053
imp 18054 89
imp 18028 18055
imp 18056 89
imp 17976 191
+ 17553 751
+ 18059 17855
+ 17782 755
+ 18061 17
+ 18062 17857
= 18060 18063
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
imp 17991 320
imp 18007 338
imp 18009 341
imp 18073 89
imp 18072 18074
imp 18075 89
imp 17993 18076
imp 18077 89
imp 18071 18078
imp 18079 89
imp 18080 89
imp 18070 18081
imp 18082 89
imp 18083 89
all 18084
imp 18085 89
imp 17978 18086
imp 18087 89
imp 18058 18088
imp 18089 89
imp 18090 543
imp 18057 18091
imp 18027 18092
imp 17975 18093
imp 645 18094
all 18095
all 18096
all 18097
all 18098
all 18099
= 366 2202
imp 18101 89
all 18102
imp 18103 89
= 59 2200
imp 18105 89
all 18106
imp 18107 89
= 1 2202
imp 375 18109
imp 18108 18110
all 18111
imp 18112 89
imp 18104 18113
imp 18114 89
= 451 0
imp 18116 448
imp 18116 89
+ 415 17994
+ 666 17996
= 18119 18120
imp 18121 89
all 18122
imp 18123 89
imp 18124 89
all 18125
imp 18126 89
= 17857 5
imp 18128 89
all 18129
imp 18130 89
imp 18131 301
imp 18131 89
* 2464 5
+ 230 18134
* 2464 1
+ 112 18136
= 18135 18137
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
all 18142
imp 18143 89
imp 18144 89
all 18145
imp 18146 89
imp 18147 696
imp 18147 89
imp 18149 699
imp 18150 89
imp 18148 18151
imp 18152 89
imp 18133 18153
imp 18154 89
imp 18132 18155
imp 18156 89
imp 18157 89
imp 18127 18158
imp 18159 89
imp 18160 89
all 18161
imp 18162 89
imp 18118 18163
imp 18164 89
imp 18117 18165
imp 18166 89
imp 18116 320
+ 323 17994
+ 720 17996
= 18169 18170
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
all 18175
imp 18176 89
imp 18131 448
imp 18147 466
imp 18149 469
imp 18180 89
imp 18179 18181
imp 18182 89
imp 18133 18183
imp 18184 89
imp 18178 18185
imp 18186 89
imp 18187 89
imp 18177 18188
imp 18189 89
imp 18190 89
all 18191
imp 18192 89
imp 18118 18193
imp 18194 89
imp 18168 18195
imp 18196 89
imp 18116 191
+ 752 17994
+ 757 17996
= 18199 18200
imp 18201 89
all 18202
imp 18203 89
imp 18204 89
all 18205
imp 18206 89
imp 18131 320
imp 18147 338
imp 18149 341
imp 18210 89
imp 18209 18211
imp 18212 89
imp 18133 18213
imp 18214 89
imp 18208 18215
imp 18216 89
imp 18217 89
imp 18207 18218
imp 18219 89
imp 18220 89
all 18221
imp 18222 89
imp 18118 18223
imp 18224 89
imp 18198 18225
imp 18226 89
imp 18227 543
imp 18197 18228
imp 18167 18229
imp 18115 18230
imp 645 18231
all 18232
all 18233
all 18234
all 18235
all 18236
all 18237
spec 797 304 2935
spec 18238 0 18239
spec 18100 51 18240
spec 17960 231 18241
spec 17821 127 18242
spec 17742 1 18243
spec 17665 112 18244
spec 17613 17 18245
mp 645 18246 2935
mp 2957 18247 2935
mp 17485 18248 2935
mp 3012 18249 2935
imp 661 301
+ 112 664
= 18252 17592
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
all 18257
imp 18258 89
imp 680 2976
imp 695 2991
imp 698 2994
imp 18262 89
imp 18261 18263
imp 18264 89
imp 682 18265
imp 18266 89
imp 18260 18267
imp 18268 89
imp 18269 89
imp 18259 18270
imp 18271 89
imp 18272 89
all 18273
imp 18274 89
imp 663 18275
imp 18276 89
imp 18251 18277
imp 18278 89
* 0 231
+ 18280 8905
+ 17782 11852
= 1 18282
= 18282 1
+ 0 127
spec 3 127 2935
+ 0 8905
+ 0 11852
= 18288 2
spec 56 127 2935
refl 18287
law 18291
subst 18289 8905 127 18290 18292
+ 1 11852
= 18282 18294
spec 49 231 2935
refl 18281
law 18297
subst 18295 18280 0 18296 18298
subst 18284 18287 18285 18293 18299
subst 18284 18285 127 18286 18300
subst 18283 18281 127 18301 18298
+ 112 17
+ 18303 667
= 3118 18304
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
all 18309
imp 18310 89
imp 18311 18270
imp 18312 89
imp 18313 89
all 18314
imp 18315 89
imp 663 18316
imp 18317 89
imp 18251 18318
imp 18319 89
* 0 127
+ 18321 11852
+ 18280 12521
= 1 18323
= 18323 1
+ 0 231
spec 3 231 2935
+ 0 12521
= 18328 2
refl 18288
law 18330
subst 18329 11852 231 12525 18331
+ 1 12521
= 18323 18333
spec 49 127 2935
refl 18322
law 18336
subst 18334 18321 0 18335 18337
subst 18325 18288 18326 18332 18338
subst 18325 18326 231 18327 18339
subst 18324 18322 231 18340 18337
subst 18320 231 18322 18341 2935
subst 18279 127 18281 18302 18342
mp 17572 18250 18343
subst 5600 17 17 12198 18344
subst 5404 5427 5407 17549 18345
intro 18346
imp 3070 338
imp 3072 341
imp 18349 89
imp 18348 18350
mp 18349 2935 2935
intro 18352
intro 18353
mp 18351 2935 18354
intro 18355
dne 18356
mp 3072 18357 2935
subst 876 5 249 18358 10706
mp 3073 2935 2935
intro 18360
intro 18361
mp 3075 2935 18362
intro 18363
dne 18364
mp 3072 18365 2935
subst 104 249 5 18359 18366
mp 376 2935 18367
intro 18368
mp 18348 2935 2935
intro 18370
intro 18371
mp 18351 2935 18372
intro 18373
dne 18374
mp 3070 18375 2935
subst 876 5 51 18376 10706
mp 3071 2935 2935
intro 18378
intro 18379
mp 3075 2935 18380
intro 18381
dne 18382
mp 3070 18383 2935
subst 104 51 5 18377 18384
mp 376 2935 18385
intro 18386
mp 3072 18369 18387
intro 18388
dne 18389
mp 376 18347 18390
intro 18391
imp 17580 776
imp 18393 89
imp 18394 89
all 18395
imp 18396 89
imp 663 18397
imp 18398 89
imp 749 18399
imp 18400 89
imp 18401 3169
imp 3095 18402
imp 660 18403
mp 993 2935 2935
intro 18405
intro 18406
mp 1541 6859 18407
intro 18408
dne 18409
spec 992 304 18410
spec 18404 1 18411
mp 2957 18412 2935
mp 2959 18413 2935
mp 17485 18414 2935
mp 3076 18392 18415
mp 5371 2935 18416
intro 18417
gen 18418
mp 17487 17545 18419
intro 18420
dne 18421
intro 18422
intro 18423
intro 18424
intro 18425
intro 18426
intro 18427
intro 18428
gen 18429
gen 18430
gen 18431
gen 18432
gen 18433
gen 18434
mp 1702 17455 18435
intro 18436
mp 714 2935 2935
intro 18438
intro 18439
mp 716 2935 18440
intro 18441
dne 18442
mp 663 18443 2935
+ 6932 535
= 1352 18445
imp 18446 89
all 18447
imp 18448 89
imp 18449 89
all 18450
imp 18451 89
+ 417 683
+ 1618 443
= 18453 18454
imp 18455 89
all 18456
imp 18457 89
imp 18458 89
all 18459
imp 18460 89
imp 18461 3244
imp 18462 89
imp 18463 89
all 18464
imp 18465 89
imp 3206 18466
imp 18467 89
imp 3205 18468
mp 18467 2935 2935
intro 18470
intro 18471
mp 18469 2935 18472
intro 18473
dne 18474
mp 3206 18475 2935
+ 8659 535
= 3077 18477
imp 18478 89
all 18479
imp 18480 89
imp 18481 89
all 18482
imp 18483 89
+ 433 17
+ 18485 406
= 430 18486
imp 18487 89
all 18488
imp 18489 89
imp 18490 89
all 18491
imp 18492 89
imp 18493 3383
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
imp 3347 18498
imp 18499 89
imp 3346 18500
mp 18499 2935 2935
intro 18502
intro 18503
mp 18501 2935 18504
intro 18505
dne 18506
mp 3347 18507 2935
+ 8760 535
= 5380 18509
imp 18510 89
all 18511
imp 18512 89
imp 18513 89
all 18514
imp 18515 89
= 443 17
imp 18517 89
all 18518
imp 18519 89
imp 18520 2976
imp 18520 89
+ 127 454
= 453 18523
imp 18524 89
all 18525
imp 18526 89
imp 18527 89
all 18528
imp 18529 89
imp 18530 89
all 18531
imp 18532 89
imp 18533 2991
imp 18533 89
imp 18535 2994
imp 18536 89
imp 18534 18537
imp 18538 89
imp 18522 18539
imp 18540 89
imp 18521 18541
imp 18542 89
= 443 112
imp 18544 89
all 18545
imp 18546 89
imp 18547 1563
imp 18547 89
+ 231 454
= 453 18550
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
all 18558
imp 18559 89
imp 18560 3098
imp 18560 89
imp 18562 1561
imp 18563 89
imp 18561 18564
imp 18565 89
imp 18549 18566
imp 18567 89
imp 18548 18568
imp 18569 89
+ 417 112
+ 18571 406
= 416 18572
imp 18573 89
all 18574
imp 18575 89
imp 18576 89
all 18577
imp 18578 89
+ 404 127
+ 18580 406
= 403 18581
imp 18582 89
all 18583
imp 18584 89
imp 18585 89
all 18586
imp 18587 89
+ 385 231
+ 18589 454
= 17761 18590
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
all 18595
imp 18596 89
+ 404 452
+ 415 127
+ 18599 454
= 18598 18600
imp 18601 89
all 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
* 390 404
+ 18608 427
+ 18609 452
* 390 415
* 385 404
+ 18611 18612
+ 18613 112
+ 18614 454
= 18610 18615
imp 18616 89
all 18617
imp 18618 89
imp 18619 89
all 18620
imp 18621 89
= 406 127
imp 18623 89
all 18624
imp 18625 89
imp 18626 2960
imp 18626 89
+ 304 3489
= 3488 18629
imp 18630 89
all 18631
imp 18632 89
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
= 304 51
imp 18639 18640
imp 18639 89
imp 18642 2958
imp 18643 89
imp 18641 18644
imp 18645 89
imp 18628 18646
imp 18647 89
imp 18627 18648
imp 18649 89
= 406 112
imp 18651 89
all 18652
imp 18653 89
imp 18654 1563
imp 18654 89
+ 231 3489
= 3488 18657
imp 18658 89
all 18659
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
imp 18664 89
all 18665
imp 18666 89
imp 18667 3098
imp 18667 89
imp 18669 1561
imp 18670 89
imp 18668 18671
imp 18672 89
imp 18656 18673
imp 18674 89
imp 18655 18675
imp 18676 89
= 406 17
imp 18678 89
all 18679
imp 18680 89
imp 18681 191
imp 18681 89
+ 127 3489
= 3488 18684
imp 18685 89
all 18686
imp 18687 89
imp 18688 89
all 18689
imp 18690 89
imp 18691 89
all 18692
imp 18693 89
imp 18694 246
imp 18694 89
imp 18696 250
imp 18697 89
imp 18695 18698
imp 18699 89
imp 18683 18700
imp 18701 89
imp 18682 18702
imp 18703 89
+ 755 535
= 534 18705
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 18704 18712
imp 18677 18713
imp 18650 18714
imp 18622 18715
imp 18607 18716
imp 18597 18717
imp 17836 18718
+ 451 3487
+ 390 304
+ 18721 3489
= 18720 18722
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
+ 385 3487
+ 404 231
+ 18731 3489
= 18730 18732
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
all 18737
imp 18738 89
* 451 385
+ 18740 18608
+ 18741 3487
* 451 404
* 390 385
+ 18743 18744
+ 18745 127
+ 18746 3489
= 18742 18747
imp 18748 89
all 18749
imp 18750 89
imp 18751 89
all 18752
imp 18753 89
= 454 231
imp 18755 89
all 18756
imp 18757 89
imp 18758 661
imp 18758 89
+ 323 17857
= 17856 18761
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
all 18769
imp 18770 89
imp 18771 9523
imp 18771 89
imp 18773 3094
imp 18774 89
imp 18772 18775
imp 18776 89
imp 18760 18777
imp 18778 89
imp 18759 18779
imp 18780 89
= 454 127
imp 18782 89
all 18783
imp 18784 89
imp 18785 320
imp 18785 89
+ 304 17857
= 17856 18788
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
all 18793
imp 18794 89
imp 18795 89
all 18796
imp 18797 89
imp 18798 338
imp 18798 89
imp 18800 341
imp 18801 89
imp 18799 18802
imp 18803 89
imp 18787 18804
imp 18805 89
imp 18786 18806
imp 18807 89
= 454 112
imp 18809 89
all 18810
imp 18811 89
imp 18812 191
imp 18812 89
+ 231 17857
= 17856 18815
imp 18816 89
all 18817
imp 18818 89
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
all 18823
imp 18824 89
imp 18825 246
imp 18825 89
imp 18827 250
imp 18828 89
imp 18826 18829
imp 18830 89
imp 18814 18831
imp 18832 89
imp 18813 18833
imp 18834 89
* 415 112
+ 18836 535
= 534 18837
imp 18838 89
all 18839
imp 18840 89
imp 18841 89
all 18842
imp 18843 89
imp 18835 18844
imp 18808 18845
imp 18781 18846
imp 18754 18847
imp 18739 18848
imp 18729 18849
imp 17975 18850
all 18851
+ 2202 17855
+ 451 323
+ 18854 17857
= 18853 18855
imp 18856 89
all 18857
imp 18858 89
imp 18859 89
all 18860
imp 18861 89
+ 390 17855
+ 385 304
+ 18864 17857
= 18863 18865
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
* 2202 390
+ 18873 18740
+ 18874 17855
* 2202 385
* 451 390
+ 18876 18877
+ 18878 231
+ 18879 17857
= 18875 18880
imp 18881 89
all 18882
imp 18883 89
imp 18884 89
all 18885
imp 18886 89
= 3489 304
imp 18888 89
all 18889
imp 18890 89
imp 18891 448
imp 18891 89
+ 417 17996
= 17995 18894
imp 18895 89
all 18896
imp 18897 89
imp 18898 89
all 18899
imp 18900 89
imp 18901 89
all 18902
imp 18903 89
imp 18904 466
imp 18904 89
imp 18906 469
imp 18907 89
imp 18905 18908
imp 18909 89
imp 18893 18910
imp 18911 89
imp 18892 18912
imp 18913 89
= 3489 231
imp 18915 89
all 18916
imp 18917 89
imp 18918 320
imp 18918 89
+ 323 17996
= 17995 18921
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
all 18929
imp 18930 89
imp 18931 338
imp 18931 89
imp 18933 341
imp 18934 89
imp 18932 18935
imp 18936 89
imp 18920 18937
imp 18938 89
imp 18919 18939
imp 18940 89
= 3489 127
imp 18942 89
all 18943
imp 18944 89
imp 18945 191
imp 18945 89
+ 304 17996
= 17995 18948
imp 18949 89
all 18950
imp 18951 89
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
all 18956
imp 18957 89
imp 18958 246
imp 18958 89
imp 18960 250
imp 18961 89
imp 18959 18962
imp 18963 89
imp 18947 18964
imp 18965 89
imp 18946 18966
imp 18967 89
imp 18968 543
imp 18941 18969
imp 18914 18970
imp 18887 18971
imp 18872 18972
imp 18862 18973
imp 18115 18974
all 18975
all 18976
= 366 2200
imp 18978 89
all 18979
imp 18980 89
= 59 2514
imp 18982 89
all 18983
imp 18984 89
= 1 2200
imp 375 18986
imp 18985 18987
all 18988
imp 18989 89
imp 18981 18990
imp 18991 89
+ 2200 17994
+ 2202 417
+ 18994 17996
= 18993 18995
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
+ 451 17994
+ 390 323
+ 19004 17996
= 19003 19005
imp 19006 89
all 19007
imp 19008 89
imp 19009 89
all 19010
imp 19011 89
* 2200 451
+ 19013 18873
+ 19014 17994
* 2200 390
* 2202 451
+ 19016 19017
+ 19018 231
+ 19019 17996
= 19015 19020
imp 19021 89
all 19022
imp 19023 89
imp 19024 89
all 19025
imp 19026 89
= 17857 323
imp 19028 89
all 19029
imp 19030 89
imp 19031 448
imp 19031 89
+ 415 18136
= 18135 19034
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
imp 19041 89
all 19042
imp 19043 89
imp 19044 466
imp 19044 89
imp 19046 469
imp 19047 89
imp 19045 19048
imp 19049 89
imp 19033 19050
imp 19051 89
imp 19032 19052
imp 19053 89
= 17857 304
imp 19055 89
all 19056
imp 19057 89
imp 19058 320
imp 19058 89
+ 417 18136
= 18135 19061
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
imp 19068 89
all 19069
imp 19070 89
imp 19071 338
imp 19071 89
imp 19073 341
imp 19074 89
imp 19072 19075
imp 19076 89
imp 19060 19077
imp 19078 89
imp 19059 19079
imp 19080 89
= 17857 127
imp 19082 89
all 19083
imp 19084 89
imp 19085 191
imp 19085 89
+ 304 18136
= 18135 19088
imp 19089 89
all 19090
imp 19091 89
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
all 19096
imp 19097 89
imp 19098 246
imp 19098 89
imp 19100 250
imp 19101 89
imp 19099 19102
imp 19103 89
imp 19087 19104
imp 19105 89
imp 19086 19106
imp 19107 89
imp 19108 543
imp 19081 19109
imp 19054 19110
imp 19027 19111
imp 19012 19112
imp 19002 19113
imp 18992 19114
all 19115
all 19116
all 19117
= 366 2514
imp 19119 89
all 19120
imp 19121 89
= 59 2464
imp 19123 89
all 19124
imp 19125 89
= 1 2514
imp 375 19127
imp 19126 19128
all 19129
imp 19130 89
imp 19122 19131
imp 19132 89
+ 2514 18134
+ 2200 415
+ 19135 18136
= 19134 19136
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
all 19141
imp 19142 89
+ 2202 18134
+ 451 304
+ 19145 18136
= 19144 19146
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
* 2514 2202
+ 19154 19013
+ 19155 18134
* 2514 451
* 2200 2202
+ 19157 19158
+ 19159 231
+ 19160 18136
= 19156 19161
imp 19162 89
all 19163
imp 19164 89
imp 19165 89
all 19166
imp 19167 89
= 17996 417
imp 19169 89
all 19170
imp 19171 89
imp 19172 448
imp 19172 89
* 2462 5
+ 230 19175
* 2462 1
+ 404 19177
= 19176 19178
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
all 19186
imp 19187 89
imp 19188 466
imp 19188 89
imp 19190 469
imp 19191 89
imp 19189 19192
imp 19193 89
imp 19174 19194
imp 19195 89
imp 19173 19196
imp 19197 89
= 17996 231
imp 19199 89
all 19200
imp 19201 89
imp 19202 320
imp 19202 89
+ 323 19177
= 19176 19205
imp 19206 89
all 19207
imp 19208 89
imp 19209 89
all 19210
imp 19211 89
imp 19212 89
all 19213
imp 19214 89
imp 19215 338
imp 19215 89
imp 19217 341
imp 19218 89
imp 19216 19219
imp 19220 89
imp 19204 19221
imp 19222 89
imp 19203 19223
imp 19224 89
= 17996 127
imp 19226 89
all 19227
imp 19228 89
imp 19229 191
imp 19229 89
+ 304 19177
= 19176 19232
imp 19233 89
all 19234
imp 19235 89
imp 19236 89
all 19237
imp 19238 89
imp 19239 89
all 19240
imp 19241 89
imp 19242 246
imp 19242 89
imp 19244 250
imp 19245 89
imp 19243 19246
imp 19247 89
imp 19231 19248
imp 19249 89
imp 19230 19250
imp 19251 89
imp 19252 543
imp 19225 19253
imp 19198 19254
imp 19168 19255
imp 19153 19256
imp 19143 19257
imp 19133 19258
all 19259
all 19260
all 19261
all 19262
= 366 2464
imp 19264 89
all 19265
imp 19266 89
= 59 2462
imp 19268 89
all 19269
imp 19270 89
= 1 2464
imp 375 19272
imp 19271 19273
all 19274
imp 19275 89
imp 19267 19276
imp 19277 89
+ 2464 19175
+ 2514 323
+ 19280 19177
= 19279 19281
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
all 19286
imp 19287 89
+ 2200 19175
+ 2202 304
+ 19290 19177
= 19289 19291
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
all 19296
imp 19297 89
+ 2578 19154
+ 19299 19175
* 2464 2202
* 2514 2200
+ 19301 19302
+ 19303 231
+ 19304 19177
= 19300 19305
imp 19306 89
all 19307
imp 19308 89
imp 19309 89
all 19310
imp 19311 89
= 18136 304
imp 19313 89
all 19314
imp 19315 89
imp 19316 448
imp 19316 89
* 3975 5
+ 230 19319
* 3975 1
+ 417 19321
= 19320 19322
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
all 19330
imp 19331 89
imp 19332 466
imp 19332 89
imp 19334 469
imp 19335 89
imp 19333 19336
imp 19337 89
imp 19318 19338
imp 19339 89
imp 19317 19340
imp 19341 89
= 18136 231
imp 19343 89
all 19344
imp 19345 89
imp 19346 320
imp 19346 89
+ 323 19321
= 19320 19349
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
all 19354
imp 19355 89
imp 19356 89
all 19357
imp 19358 89
imp 19359 338
imp 19359 89
imp 19361 341
imp 19362 89
imp 19360 19363
imp 19364 89
imp 19348 19365
imp 19366 89
imp 19347 19367
imp 19368 89
= 18136 127
imp 19370 89
all 19371
imp 19372 89
imp 19373 191
imp 19373 89
+ 304 19321
= 19320 19376
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
all 19384
imp 19385 89
imp 19386 246
imp 19386 89
imp 19388 250
imp 19389 89
imp 19387 19390
imp 19391 89
imp 19375 19392
imp 19393 89
imp 19374 19394
imp 19395 89
imp 19396 543
imp 19369 19397
imp 19342 19398
imp 19312 19399
imp 19298 19400
imp 19288 19401
imp 19278 19402
all 19403
all 19404
all 19405
all 19406
all 19407
= 366 2462
imp 19409 89
all 19410
imp 19411 89
= 59 3975
imp 19413 89
all 19414
imp 19415 89
= 1 2462
imp 375 19417
imp 19416 19418
all 19419
imp 19420 89
imp 19412 19421
imp 19422 89
+ 2462 19319
+ 2464 323
+ 19425 19321
= 19424 19426
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
+ 2514 19319
+ 418 19321
= 19434 19435
imp 19436 89
all 19437
imp 19438 89
imp 19439 89
all 19440
imp 19441 89
* 2464 417
+ 2577 19443
+ 19444 19319
* 2462 417
+ 19446 2582
+ 19447 231
+ 19448 19321
= 19445 19449
imp 19450 89
all 19451
imp 19452 89
imp 19453 89
all 19454
imp 19455 89
= 19177 304
imp 19457 89
all 19458
imp 19459 89
imp 19460 448
imp 19460 89
* 4204 5
+ 230 19463
* 4204 1
+ 417 19465
= 19464 19466
imp 19467 89
all 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
all 19474
imp 19475 89
imp 19476 466
imp 19476 89
imp 19478 469
imp 19479 89
imp 19477 19480
imp 19481 89
imp 19462 19482
imp 19483 89
imp 19461 19484
imp 19485 89
= 19177 231
imp 19487 89
all 19488
imp 19489 89
imp 19490 320
imp 19490 89
+ 323 19465
= 19464 19493
imp 19494 89
all 19495
imp 19496 89
imp 19497 89
all 19498
imp 19499 89
imp 19500 89
all 19501
imp 19502 89
imp 19503 338
imp 19503 89
imp 19505 341
imp 19506 89
imp 19504 19507
imp 19508 89
imp 19492 19509
imp 19510 89
imp 19491 19511
imp 19512 89
= 19177 127
imp 19514 89
all 19515
imp 19516 89
imp 19517 191
imp 19517 89
+ 304 19465
= 19464 19520
imp 19521 89
all 19522
imp 19523 89
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
all 19528
imp 19529 89
imp 19530 246
imp 19530 89
imp 19532 250
imp 19533 89
imp 19531 19534
imp 19535 89
imp 19519 19536
imp 19537 89
imp 19518 19538
imp 19539 89
imp 19540 543
imp 19513 19541
imp 19486 19542
imp 19456 19543
imp 19442 19544
imp 19433 19545
imp 19423 19546
all 19547
all 19548
all 19549
all 19550
all 19551
all 19552
= 366 3975
imp 19554 89
all 19555
imp 19556 89
= 59 4204
imp 19558 89
all 19559
imp 19560 89
= 1 3975
imp 375 19562
imp 19561 19563
all 19564
imp 19565 89
imp 19557 19566
imp 19567 89
+ 3975 19463
+ 2462 323
+ 19570 19465
= 19569 19571
imp 19572 89
all 19573
imp 19574 89
imp 19575 89
all 19576
imp 19577 89
+ 415 19463
+ 418 19465
= 19579 19580
imp 19581 89
all 19582
imp 19583 89
imp 19584 89
all 19585
imp 19586 89
* 3975 415
+ 19588 19446
+ 19589 19463
* 3975 417
* 2462 415
+ 19591 19592
+ 19593 231
+ 19594 19465
= 19590 19595
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
all 19600
imp 19601 89
= 19321 304
imp 19603 89
all 19604
imp 19605 89
imp 19606 448
imp 19606 89
* 4433 5
+ 230 19609
* 4433 1
+ 417 19611
= 19610 19612
imp 19613 89
all 19614
imp 19615 89
imp 19616 89
all 19617
imp 19618 89
imp 19619 89
all 19620
imp 19621 89
imp 19622 466
imp 19622 89
imp 19624 469
imp 19625 89
imp 19623 19626
imp 19627 89
imp 19608 19628
imp 19629 89
imp 19607 19630
imp 19631 89
= 19321 231
imp 19633 89
all 19634
imp 19635 89
imp 19636 320
imp 19636 89
+ 323 19611
= 19610 19639
imp 19640 89
all 19641
imp 19642 89
imp 19643 89
all 19644
imp 19645 89
imp 19646 89
all 19647
imp 19648 89
imp 19649 338
imp 19649 89
imp 19651 341
imp 19652 89
imp 19650 19653
imp 19654 89
imp 19638 19655
imp 19656 89
imp 19637 19657
imp 19658 89
= 19321 127
imp 19660 89
all 19661
imp 19662 89
imp 19663 191
imp 19663 89
+ 304 19611
= 19610 19666
imp 19667 89
all 19668
imp 19669 89
imp 19670 89
all 19671
imp 19672 89
imp 19673 89
all 19674
imp 19675 89
imp 19676 246
imp 19676 89
imp 19678 250
imp 19679 89
imp 19677 19680
imp 19681 89
imp 19665 19682
imp 19683 89
imp 19664 19684
imp 19685 89
imp 19686 543
imp 19659 19687
imp 19632 19688
imp 19602 19689
imp 19587 19690
imp 19578 19691
imp 19568 19692
all 19693
all 19694
all 19695
all 19696
all 19697
all 19698
all 19699
= 366 4204
imp 19701 89
all 19702
imp 19703 89
= 59 4433
imp 19705 89
all 19706
imp 19707 89
= 1 4204
imp 375 19709
imp 19708 19710
all 19711
imp 19712 89
imp 19704 19713
imp 19714 89
+ 4204 19609
+ 405 19611
= 19716 19717
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
all 19722
imp 19723 89
+ 415 19609
+ 418 19611
= 19725 19726
imp 19727 89
all 19728
imp 19729 89
imp 19730 89
all 19731
imp 19732 89
* 4204 415
+ 19734 428
+ 19735 19609
* 4204 417
+ 19737 432
+ 19738 231
+ 19739 19611
= 19736 19740
imp 19741 89
all 19742
imp 19743 89
imp 19744 89
all 19745
imp 19746 89
= 19465 304
imp 19748 89
all 19749
imp 19750 89
imp 19751 448
imp 19751 89
* 4626 5
+ 230 19754
* 4626 1
+ 417 19756
= 19755 19757
imp 19758 89
all 19759
imp 19760 89
imp 19761 89
all 19762
imp 19763 89
imp 19764 89
all 19765
imp 19766 89
imp 19767 466
imp 19767 89
imp 19769 469
imp 19770 89
imp 19768 19771
imp 19772 89
imp 19753 19773
imp 19774 89
imp 19752 19775
imp 19776 89
= 19465 231
imp 19778 89
all 19779
imp 19780 89
imp 19781 320
imp 19781 89
+ 323 19756
= 19755 19784
imp 19785 89
all 19786
imp 19787 89
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
all 19792
imp 19793 89
imp 19794 338
imp 19794 89
imp 19796 341
imp 19797 89
imp 19795 19798
imp 19799 89
imp 19783 19800
imp 19801 89
imp 19782 19802
imp 19803 89
= 19465 127
imp 19805 89
all 19806
imp 19807 89
imp 19808 191
imp 19808 89
+ 304 19756
= 19755 19811
imp 19812 89
all 19813
imp 19814 89
imp 19815 89
all 19816
imp 19817 89
imp 19818 89
all 19819
imp 19820 89
imp 19821 246
imp 19821 89
imp 19823 250
imp 19824 89
imp 19822 19825
imp 19826 89
imp 19810 19827
imp 19828 89
imp 19809 19829
imp 19830 89
imp 19831 543
imp 19804 19832
imp 19777 19833
imp 19747 19834
imp 19733 19835
imp 19724 19836
imp 19715 19837
all 19838
all 19839
all 19840
all 19841
all 19842
all 19843
all 19844
all 19845
= 366 4433
imp 19847 89
all 19848
imp 19849 89
= 59 4626
imp 19851 89
all 19852
imp 19853 89
= 1 4433
imp 375 19855
imp 19854 19856
all 19857
imp 19858 89
imp 19850 19859
imp 19860 89
+ 385 19754
+ 405 19756
= 19862 19863
imp 19864 89
all 19865
imp 19866 89
imp 19867 89
all 19868
imp 19869 89
+ 415 19754
+ 418 19756
= 19871 19872
imp 19873 89
all 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
+ 429 19754
+ 434 19756
= 19880 19881
imp 19882 89
all 19883
imp 19884 89
imp 19885 89
all 19886
imp 19887 89
= 19611 304
imp 19889 89
all 19890
imp 19891 89
imp 19892 448
imp 19892 89
* 4784 5
+ 230 19895
* 4784 1
+ 417 19897
= 19896 19898
imp 19899 89
all 19900
imp 19901 89
imp 19902 89
all 19903
imp 19904 89
imp 19905 89
all 19906
imp 19907 89
imp 19908 466
imp 19908 89
imp 19910 469
imp 19911 89
imp 19909 19912
imp 19913 89
imp 19894 19914
imp 19915 89
imp 19893 19916
imp 19917 89
= 19611 231
imp 19919 89
all 19920
imp 19921 89
imp 19922 320
imp 19922 89
+ 323 19897
= 19896 19925
imp 19926 89
all 19927
imp 19928 89
imp 19929 89
all 19930
imp 19931 89
imp 19932 89
all 19933
imp 19934 89
imp 19935 338
imp 19935 89
imp 19937 341
imp 19938 89
imp 19936 19939
imp 19940 89
imp 19924 19941
imp 19942 89
imp 19923 19943
imp 19944 89
= 19611 127
imp 19946 89
all 19947
imp 19948 89
imp 19949 191
imp 19949 89
+ 304 19897
= 19896 19952
imp 19953 89
all 19954
imp 19955 89
imp 19956 89
all 19957
imp 19958 89
imp 19959 89
all 19960
imp 19961 89
imp 19962 246
imp 19962 89
imp 19964 250
imp 19965 89
imp 19963 19966
imp 19967 89
imp 19951 19968
imp 19969 89
imp 19950 19970
imp 19971 89
imp 19972 543
imp 19945 19973
imp 19918 19974
imp 19888 19975
imp 19879 19976
imp 19870 19977
imp 19861 19978
all 19979
all 19980
all 19981
all 19982
all 19983
all 19984
all 19985
all 19986
all 19987
spec 560 404 2935
spec 19988 415 19989
spec 19846 417 19990
spec 19700 323 19991
spec 19553 304 19992
spec 19408 17 19993
spec 19263 5 19994
spec 19118 1 19995
spec 18977 231 19996
spec 18852 127 19997
spec 18719 112 19998
mp 401 19999 2935
mp 18588 20000 2935
mp 18579 20001 2935
mp 18493 20002 2935
mp 18570 20003 2935
mp 18543 20004 2935
mp 3382 20005 2935
intro 20006
mp 561 2935 2935
intro 20008
intro 20009
mp 644 2935 20010
intro 20011
dne 20012
mp 561 20007 20013
intro 20014
mp 3382 2935 2935
intro 20016
intro 20017
mp 18494 2935 20018
intro 20019
dne 20020
mp 3382 20015 20021
intro 20022
mp 18493 2935 2935
intro 20024
intro 20025
mp 18494 2935 20026
intro 20027
dne 20028
mp 18493 20023 20029
intro 20030
mp 18495 20031 2935
mp 18516 2935 20032
intro 20033
gen 20034
mp 18497 18508 20035
intro 20036
dne 20037
intro 20038
mp 3243 2935 2935
intro 20040
intro 20041
mp 18462 2935 20042
intro 20043
dne 20044
mp 3243 20039 20045
intro 20046
mp 18461 2935 2935
intro 20048
intro 20049
mp 18462 2935 20050
intro 20051
dne 20052
mp 18461 20047 20053
intro 20054
mp 18463 20055 2935
mp 18484 2935 20056
intro 20057
gen 20058
mp 18465 18476 20059
intro 20060
dne 20061
intro 20062
mp 707 2935 2935
intro 20064
intro 20065
mp 709 2935 20066
intro 20067
dne 20068
mp 707 20063 20069
intro 20070
mp 675 2935 2935
intro 20072
intro 20073
mp 709 2935 20074
intro 20075
dne 20076
mp 675 20071 20077
intro 20078
mp 710 20079 2935
mp 18452 2935 20080
intro 20081
gen 20082
mp 712 18444 20083
intro 20084
dne 20085
intro 20086
= 7671 0
imp 20088 89
all 20089
imp 20090 89
= 216 417
imp 20092 89
all 20093
imp 20094 89
= 216 415
imp 20096 89
all 20097
imp 20098 89
+ 415 1
= 20100 5
imp 20101 89
all 20102
imp 20103 89
imp 20104 220
imp 20099 20105
spec 16533 323 16534
spec 20106 0 20107
spec 383 323 2935
mp 660 20109 2935
mp 20095 20108 20110
= 417 1
imp 20112 20104
spec 110 323 2935
spec 20113 0 20114
mp 661 20115 2935
mp 20091 20111 20116
mp 16529 16530 20117
intro 20118
mp 663 20087 20119
intro 20120
intro 20121
intro 20122
intro 20123
intro 20124
gen 20125
gen 20126
gen 20127
gen 20128
gen 20129
gen 20130
gen 20131
gen 20132
mp 798 18437 20133
intro 20134
= 216 249
imp 20136 89
all 20137
imp 20138 89
imp 370 220
imp 20139 20140
spec 16533 249 16534
spec 20141 1 20142
spec 102 51 2935
mp 20139 20143 20144
mp 370 2935 2935
intro 20146
intro 20147
mp 381 2935 20148
intro 20149
dne 20150
mp 370 20145 20151
intro 20152
gen 20153
mp 384 20135 20154
intro 20155
= 112 193
imp 20157 89
all 20158
spec 221 17 2935
= 0 17
imp 20161 89
= 2 112
imp 20163 89
all 20164
imp 20165 89
= 0 1
imp 20167 89
imp 20168 220
imp 97 20169
spec 210 0 2935
spec 20170 17 20171
spec 97 17 2935
mp 20166 20172 20173
refl 0
law 20175
subst 191 0 17 2935 20176
mp 448 2935 20177
intro 20178
mp 20162 20174 20179
mp 2000 20160 20180
imp 2976 191
imp 2976 89
+ 9753 326
= 7271 20184
imp 20185 89
all 20186
imp 20187 89
imp 20188 89
all 20189
imp 20190 89
= 307 5
imp 20192 89
all 20193
imp 20194 89
imp 20195 320
imp 20195 89
+ 230 1566
+ 112 1568
= 20198 20199
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
all 20204
imp 20205 89
imp 20206 89
all 20207
imp 20208 89
imp 20209 338
imp 20209 89
imp 20211 341
imp 20212 89
imp 20210 20213
imp 20214 89
imp 20197 20215
imp 20216 89
imp 20196 20217
imp 20218 89
imp 20219 89
imp 20191 20220
imp 20221 89
imp 20222 89
all 20223
imp 20224 89
imp 20183 20225
imp 20226 89
imp 20182 20227
imp 20228 89
imp 20229 89
all 20230
imp 20231 89
+ 127 6965
= 234 20233
imp 20234 89
all 20235
imp 20236 89
imp 20237 191
imp 20237 89
+ 304 12202
+ 20240 326
= 325 20241
imp 20242 89
all 20243
imp 20244 89
imp 20245 89
all 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
imp 20251 246
imp 20251 89
imp 20253 250
imp 20254 89
imp 20252 20255
imp 20256 89
imp 20239 20257
imp 20258 89
imp 20238 20259
imp 20260 89
imp 20261 89
all 20262
= 307 17
imp 20264 89
all 20265
imp 20266 89
imp 20267 191
imp 20267 89
+ 127 1568
= 20198 20270
imp 20271 89
all 20272
imp 20273 89
imp 20274 89
all 20275
imp 20276 89
imp 20277 89
all 20278
imp 20279 89
imp 20280 246
imp 20280 89
imp 20282 250
imp 20283 89
imp 20281 20284
imp 20285 89
imp 20269 20286
imp 20287 89
imp 20268 20288
imp 20289 89
imp 20290 89
all 20291
imp 20292 89
+ 17 64
spec 262 112 2935
spec 20293 20294 20295
imp 1563 191
imp 1580 320
imp 1595 338
imp 1597 341
imp 20300 89
imp 20299 20301
imp 20302 89
imp 1582 20303
imp 20304 89
imp 20298 20305
imp 20306 89
imp 20307 89
imp 1576 20308
imp 20309 89
imp 20310 89
all 20311
imp 20312 89
imp 1565 20313
imp 20314 89
imp 20297 20315
imp 20316 89
imp 20317 89
all 20318
imp 20319 89
spec 20318 1 2935
mp 2976 2935 2935
intro 20322
dne 20323
intro 20324
mp 20182 2935 20325
+ 231 6972
+ 127 20327
+ 20328 307
= 306 20329
imp 20330 89
all 20331
imp 20332 89
imp 20333 89
all 20334
imp 20335 89
imp 20336 20262
imp 20337 89
+ 112 7202
spec 20223 20339 2935
+ 17 326
= 7271 20341
imp 20342 89
all 20343
imp 20344 89
imp 20345 89
all 20346
imp 20347 89
+ 146 112
+ 17 20339
+ 5427 127
+ 112 20233
= 20351 20352
subst 11090 127 6 2935 11092
+ 836 127
= 20355 1
+ 17 112
+ 7202 20357
= 1 20352
= 20352 1
+ 7202 112
+ 17 20361
+ 112 14377
+ 6965 113
= 20363 20364
spec 13046 7202 13047
spec 20365 112 20366
= 20352 113
spec 7095 7202 7096
refl 20350
law 20370
subst 20368 20339 20361 20369 20371
subst 20360 20362 20358 20367 20372
subst 20359 20350 20358 20373 20371
+ 7202 17
+ 20375 112
+ 6965 112
+ 20377 1
= 20378 20364
+ 6972 5
+ 20380 1
+ 6972 8
= 20381 20382
all 20383
spec 23 7202 2935
spec 20384 17 20385
spec 20379 112 20386
= 20355 7094
* 6 17
= 836 1
* 12532 17
* 887 112
= 20392 1
+ 17 7202
spec 7415 7202 7416
+ 8920 7202
+ 8882 6965
= 20397 14378
spec 56 17 2935
refl 20396
law 20400
subst 20398 8920 17 20399 20401
* 887 1
+ 55 70
= 20403 20404
spec 12536 5 12537
spec 20405 17 20406
subst 20393 20396 20394 20402 20407
subst 20393 20394 20375 20395 20408
= 836 5427
refl 20389
law 20411
subst 20410 6 12532 14936 20412
subst 20390 20391 20375 20409 20413
+ 20389 112
refl 20415
law 20416
subst 20388 20389 20375 20414 20417
subst 20356 20376 20358 20387 20418
subst 20356 20358 20350 20374 20419
subst 20353 6 127 20354 20420
+ 17 324
* 323 231
+ 20423 304
+ 20424 326
= 20422 20425
imp 20426 89
all 20427
imp 20428 89
imp 20429 89
all 20430
imp 20431 89
refl 112
law 20433
+ 6930 231
+ 20435 305
+ 231 307
= 20436 20437
imp 20438 89
all 20439
imp 20440 89
imp 20441 89
all 20442
imp 20443 89
+ 20424 324
= 20445 20341
imp 20446 89
all 20447
imp 20448 89
imp 20449 89
all 20450
imp 20451 89
imp 20452 20432
+ 112 1566
+ 17 1568
= 20454 20455
imp 20456 89
all 20457
imp 20458 89
imp 20459 89
all 20460
imp 20461 89
+ 17 1566
= 20463 20199
imp 20464 89
all 20465
imp 20466 89
imp 20467 89
all 20468
imp 20469 89
imp 20462 20470
all 20471
spec 286 127 2935
spec 20472 20349 20473
spec 20453 112 20474
+ 20423 17
+ 20476 324
= 20477 20341
imp 20478 89
all 20479
imp 20480 89
imp 20481 89
all 20482
imp 20483 89
+ 7328 17
+ 20485 1566
= 20486 20455
imp 20487 89
all 20488
imp 20489 89
imp 20490 89
all 20491
imp 20492 89
all 20493
spec 299 127 2935
spec 20494 17 20495
spec 20484 112 20496
mp 20444 20475 20497
subst 20432 112 112 20434 20498
subst 20348 20349 20350 20421 20499
mp 20336 2935 20500
mp 20261 20501 2935
intro 20502
mp 20338 20340 20503
intro 20504
intro 20505
mp 20226 20326 20506
intro 20507
mp 20229 20321 20508
intro 20509
mp 20320 2935 20510
intro 20511
gen 20512
mp 20263 20296 20513
intro 20514
dne 20515
mp 20232 2935 20516
intro 20517
gen 20518
mp 20159 20181 20519
intro 20520
dne 20521
mp 362 2935 20522
intro 20523
= 0 0
imp 448 20525
+ 18303 234
= 2414 20527
imp 20528 89
all 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
imp 8135 20525
= 0 51
imp 8148 20536
= 0 249
imp 8150 20538
imp 20539 89
imp 20537 20540
imp 20541 89
imp 8137 20542
imp 20543 89
imp 20535 20544
imp 20545 89
imp 20546 89
imp 20534 20547
imp 20548 89
imp 20549 89
all 20550
imp 20551 89
imp 8122 20552
imp 20553 89
imp 20526 20554
imp 20555 89
spec 360 0 2935
intro 20176
mp 20526 2935 20558
mp 448 2935 2935
intro 20560
dne 20561
intro 20562
mp 20553 20559 20563
intro 20564
mp 20556 20557 20565
intro 20566
mp 362 2935 20567
intro 20568
mp 8122 20524 20569
intro 20570
dne 20571
gen 20572
gen 20573
gen 20574
mp 365 20156 20575
intro 20576
* 112 0
+ 1965 20578
+ 5 223
= 20579 20580
imp 20581 89
all 20582
imp 20583 89
spec 295 0 2935
+ 69 1
* 17 0
+ 20586 20587
+ 1 69
= 20588 20589
spec 20582 5 2935
= 20579 1
+ 1 7202
+ 5 1876
= 1 20594
= 20594 8
refl 20589
law 20597
subst 20596 69 7202 7223 20598
subst 20595 20589 20593 20599 20598
+ 20593 0
add0 20593
law 20602
+ 20593 20587
+ 13041 20578
+ 13041 1
= 20605 20606
mul0 17
law 20608
refl 20604
law 20610
subst 20607 20587 0 20609 20611
+ 1 20578
= 20579 20613
= 1965 1
spec 14379 1 14380
= 1965 13
refl 20586
law 20618
subst 20617 69 7202 7223 20619
subst 20615 13017 20593 20616 20620
refl 20588
law 20622
subst 20614 20586 20593 20621 20623
subst 20592 20604 20601 20612 20624
subst 20592 20601 20593 20603 20625
subst 20592 20593 20589 20600 20626
mp 20590 20591 20627
intro 20628
mp 20584 20585 20629
intro 20630
gen 20631
gen 20632
gen 20633
mp 300 20577 20634
intro 20635
= 2422 235
imp 20637 89
all 20638
imp 20639 89
imp 20640 89
all 20641
imp 20642 89
= 6961 20437
imp 20644 89
all 20645
imp 20646 89
imp 20647 89
all 20648
imp 20649 89
spec 20648 1 2935
= 267 265
spec 20638 5 2935
+ 127 6986
= 1 20654
refl 265
law 20656
subst 20655 265 267 2935 20657
mp 20652 20653 20658
intro 20659
mp 20640 20651 20660
intro 20661
mp 20650 2935 20662
intro 20663
gen 20664
mp 270 2935 20665
intro 20666
dne 20667
mp 20643 2935 20668
intro 20669
gen 20670
mp 273 2935 20671
intro 20672
dne 20673
intro 20674
gen 20675
gen 20676
gen 20677
mp 287 20636 20678
intro 20679
= 249 0
imp 1253 20681
= 249 51
imp 1266 20683
= 249 249
imp 1268 20685
imp 20686 89
imp 20684 20687
imp 20688 89
imp 1255 20689
imp 20690 89
imp 20682 20691
imp 20692 89
spec 259 249 2935
mp 1253 2935 2935
intro 20695
dne 20696
intro 20697
mp 20682 2935 20698
mp 1266 2935 2935
intro 20700
dne 20701
intro 20702
mp 20684 2935 20703
refl 249
law 20705
intro 20706
mp 20686 20704 20707
intro 20708
intro 20709
mp 20690 20699 20710
intro 20711
mp 20693 20694 20712
intro 20713
mp 261 2935 20714
intro 20715
= 51 0
imp 1253 20717
= 51 51
imp 1266 20719
= 51 249
imp 1268 20721
imp 20722 89
imp 20720 20723
imp 20724 89
imp 1255 20725
imp 20726 89
imp 20718 20727
imp 20728 89
spec 259 51 2935
mp 20718 2935 20698
refl 51
law 20732
intro 20733
mp 20720 2935 20734
mp 20722 20735 20703
intro 20736
intro 20737
mp 20726 20731 20738
intro 20739
mp 20729 20730 20740
intro 20741
mp 261 2935 20742
intro 20743
mp 1268 20716 20744
intro 20745
dne 20746
mp 261 2935 20747
intro 20748
imp 1253 20525
imp 1266 20536
imp 1268 20538
imp 20752 89
imp 20751 20753
imp 20754 89
imp 1255 20755
imp 20756 89
imp 20750 20757
imp 20758 89
spec 259 0 2935
mp 20750 2935 20558
mp 20756 20761 20698
intro 20762
mp 20759 20760 20763
intro 20764
mp 261 2935 20765
intro 20766
mp 1255 20749 20767
intro 20768
dne 20769
gen 20770
gen 20771
mp 263 20680 20772
intro 20773
spec 198 1 2935
imp 220 20168
spec 189 0 2935
spec 20776 1 20777
mp 220 20778 2935
subst 376 1 0 2935 9366
mp 20167 20779 20780
intro 20781
mp 192 20775 20782
intro 20783
gen 20784
mp 222 20774 20785
intro 20786
spec 10335 1 10336
spec 13966 5 20788
spec 10674 1 10675
mp 108 20790 2935
mp 187 20791 2935
mp 186 20789 20792
mp 204 20793 2935
mp 10317 10318 20794
intro 20795
dne 20796
intro 20797
intro 20798
gen 20799
gen 20800
mp 215 20787 20801
intro 20802
mp 192 20775 2935
= 1212 112
imp 20805 89
all 20806
imp 20807 89
spec 20806 1 2935
+ 801 5
= 20810 1
= 1 133
refl 135
law 20813
subst 20812 135 17 2935 20814
subst 12191 17 135 20815 12198
= 20810 128
+ 51 7414
+ 112 193
+ 127 6
= 1 20820
= 20820 1
+ 112 216
+ 127 12532
= 20824 1
+ 51 113
+ 51 9889
= 20827 216
spec 7095 1 7096
refl 20826
law 20830
subst 20828 113 7414 20829 20831
+ 127 216
+ 51 128
= 20833 20834
spec 12772 51 12773
spec 20835 1 20836
subst 20825 20826 20818 20832 20837
= 20820 128
refl 20819
law 20840
subst 20839 193 216 14966 20841
subst 20822 20823 20818 20838 20842
subst 20821 20819 20818 20843 20841
+ 13138 1
+ 12514 5
= 20846 1
+ 12514 1
= 20848 20834
spec 14360 112 14361
spec 20849 1 20850
subst 20847 20826 20818 20832 20851
= 20810 13
refl 800
law 20854
subst 20853 799 13138 13363 20855
subst 20811 20845 20818 20852 20856
subst 20811 20818 20819 20844 20857
subst 20817 193 5 15716 20858
subst 20811 135 17 20816 20859
mp 13961 20809 20860
intro 20861
mp 20808 2935 20862
intro 20863
gen 20864
mp 196 20804 20865
intro 20866
dne 20867
mp 13964 2935 20868
intro 20869
= 112 1
= 112 113
= 1 13349
refl 14922
law 20874
subst 20873 14922 17 15337 20875
subst 20872 0 1 20780 20876
subst 20871 25 5 2935 20877
mp 37 2935 20878
intro 20879
dne 20880
mp 13964 2935 20881
intro 20882
mp 192 20870 20883
intro 20884
dne 20885
mp 13964 2935 20886
intro 20887
gen 20888
mp 107 2935 20889
intro 20890
dne 20891
intro 20892
intro 20893
gen 20894
gen 20895
mp 211 20803 20896
intro 20897
imp 186 89
= 8 168
imp 20900 89
all 20901
imp 20902 89
imp 20899 20903
all 20904
imp 206 20905
all 20906
imp 97 89
imp 20908 16498
all 20909
ind 206
mp 97 2935 13972
intro 20912
dne 20913
intro 20914
gen 20915
mp 20910 20911 20916
= 25 799
imp 20918 89
all 20919
imp 20920 89
spec 175 1 2935
spec 174 17 20922
imp 16560 1891
spec 20924 1 2935
= 1212 6
imp 20926 89
all 20927
imp 20928 89
imp 2136 20929
spec 175 17 2935
spec 20930 1 20931
mp 121 20932 2935
subst 9246 193 5 15716 20933
mp 13964 2935 20934
intro 20935
mp 1856 20925 20936
mp 1852 20923 20937
subst 16556 193 5 15716 20938
mp 20921 2935 20939
intro 20940
gen 20941
mp 196 20804 20942
intro 20943
dne 20944
mp 20903 2935 20945
intro 20946
spec 97 6 2935
subst 16481 0 1 20780 20948
mp 20903 2935 20949
intro 20950
mp 192 20947 20951
intro 20952
dne 20953
intro 20954
gen 20955
intro 20956
gen 20957
mp 20907 20917 20958
mp 207 20898 20959
intro 20960
= 193 0
imp 20962 89
= 6 193
imp 20964 89
all 20965
imp 20966 89
imp 20963 20967
imp 198 20968
all 20969
imp 20525 89
= 0 193
imp 20972 89
all 20973
imp 20974 89
imp 20971 20975
ind 198
mp 20525 2935 20176
intro 20978
dne 20979
intro 20980
mp 20976 20977 20981
= 193 193
spec 20965 1 2935
refl 193
law 20985
mp 20983 20984 20986
intro 20987
intro 20988
intro 20989
gen 20990
mp 20970 20982 20991
mp 199 20961 20992
intro 20993
mp 186 20789 2935
spec 110 1 2935
spec 109 5 20996
subst 876 5 1 2935 10706
mp 376 20997 20998
mp 204 20995 20999
mp 10317 10318 21000
intro 21001
intro 21002
gen 21003
gen 21004
mp 190 20994 21005
intro 21006
nz 1
law 21008
+ 5 193
= 21010 14920
+ 1 6
= 21012 14952
= 6 0
imp 21013 21014
+ 1 168
= 21016 13
= 168 5
imp 21017 21018
all 21019
spec 46 193 2935
spec 21020 0 21021
spec 21015 5 21022
+ 17 6
= 21024 1
= 1 14922
refl 14920
law 21027
subst 21026 14920 5 14926 21028
subst 14899 5 14920 21029 2935
+ 17 12532
= 21031 1
+ 17 216
= 21033 14908
spec 12620 51 12621
spec 21034 1 21035
subst 21032 13824 14896 14906 21036
= 21024 25
refl 21010
law 21039
subst 21038 193 216 14966 21040
subst 21025 13823 14896 21037 21041
subst 21025 14896 7 14941 21042
subst 21025 7 14920 21030 21043
mp 21011 21023 21044
mp 20962 21009 21045
mp 89 2935 21046
intro 21047
gen 21048
mp 179 2935 21049
intro 21050
dne 21051
intro 21052
gen 21053
mp 182 21007 21054
intro 21055
spec 16841 1 2935
+ 799 5
= 21058 193
= 1 135
refl 25
law 21061
subst 21060 25 5 2935 21062
subst 876 5 25 21063 10706
= 21058 1
+ 51 42
s 25
s 135
= 1 21068
= 21068 1
+ 42 51
+ 7379 51
= 21072 1
+ 1 887
spec 13825 17 13827
+ 1 14917
+ 5 13345
= 21077 8
refl 21076
law 21079
subst 21078 14917 887 15332 21080
+ 7379 1
= 21082 12618
spec 22 17 12317
spec 21083 51 21084
subst 21073 21076 21074 21081 21085
subst 21073 21074 21066 21075 21086
s 42
= 1 21072
+ 42 0
s 21090
+ 7379 0
s 21092
= 21093 193
add0 42
law 21095
refl 21091
law 21097
subst 21094 21090 42 21096 21098
addS 42 0
law 21100
subst 21073 21091 21088 21099 21101
refl 21071
law 21103
subst 21089 21071 21088 21102 21104
= 21068 193
refl 21067
law 21107
subst 21106 25 42 7417 21108
subst 21070 21088 21071 21105 21109
subst 21070 21071 21066 21087 21110
subst 21069 21067 21066 21111 21108
+ 13138 5
= 21113 1
+ 51 135
= 21115 216
refl 14908
law 21117
subst 21116 25 42 7417 21118
= 20845 20826
spec 14360 17 14361
spec 21120 1 21121
subst 21114 14908 21066 21119 21122
= 21058 13
refl 169
law 21125
subst 21124 168 887 15347 21126
subst 21065 14907 21066 21123 21127
subst 21065 21066 21067 21112 21128
subst 21059 25 5 21064 21129
mp 170 21057 21130
intro 21131
mp 16843 2935 21132
intro 21133
gen 21134
mp 107 2935 21135
intro 21136
dne 21137
intro 21138
gen 21139
gen 21140
mp 176 21056 21141
intro 21142
spec 130 1 2935
+ 113 5
= 21145 18
= 13062 113
= 9889 112
imp 21147 21148
= 9754 8
= 9753 5
imp 21150 21151
all 21152
spec 40 113 2935
spec 21153 17 21154
spec 21149 5 21155
+ 9889 17
= 21157 1
+ 1 7379
+ 133 5
= 1 21160
= 21160 1
+ 7682 5
= 21163 1
+ 5 7414
spec 32 112 12636
+ 17 9889
= 21167 25
refl 12618
law 21169
subst 21168 113 7414 20829 21170
+ 7682 1
+ 17 128
= 21172 21173
spec 12276 112 12277
spec 21174 1 21175
subst 21164 12618 21165 21171 21176
subst 21164 21165 21159 21166 21177
= 21160 13
refl 159
law 21180
subst 21179 135 7379 7707 21181
subst 21162 21082 21159 21178 21182
subst 21161 159 21159 21183 21181
+ 7414 5
+ 5 127
+ 21186 17
= 21187 1
+ 1 135
+ 5 133
= 21190 8
refl 21189
law 21192
subst 21191 135 7379 7707 21193
+ 21186 1
= 21195 12781
spec 22 112 12317
spec 21196 5 21197
subst 21188 21189 21159 21194 21198
= 21157 42
refl 21145
law 21201
subst 21200 113 7414 20829 21202
subst 21158 21185 21159 21199 21203
subst 21158 21159 159 21184 21204
subst 21158 159 18 2935 21205
mp 21146 21156 21206
mp 114 21144 21207
intro 21208
mp 132 2935 21209
intro 21210
gen 21211
mp 162 2935 21212
intro 21213
dne 21214
intro 21215
gen 21216
gen 21217
gen 21218
mp 167 21143 21219
intro 21220
+ 6920 1
= 21222 146
imp 21223 89
all 21224
imp 21225 89
+ 6930 1
= 21227 6920
imp 21228 89
all 21229
imp 21230 89
+ 5407 266
+ 6920 21232
= 21233 146
spec 21229 21232 2935
+ 1681 64
+ 6930 21236
= 21237 5427
= 1 720
refl 1982
law 21240
subst 21239 1982 127 2935 21241
subst 11090 127 1982 21242 11092
* 720 5
+ 1681 21244
+ 6930 21245
* 720 1
= 21246 21247
= 1 9889
refl 113
law 21250
subst 21249 113 17 2935 21251
subst 12191 17 113 21252 12198
= 21246 1
+ 5407 5363
+ 6998 21255
+ 64 21256
* 1982 113
* 720 9889
= 1 21259
= 21259 1
+ 5 231
* 21262 7414
+ 17 304
* 21264 21186
= 21265 1
+ 64 5407
+ 6998 5363
+ 21267 21268
+ 7202 1681
* 127 304
+ 7000 21271
+ 21270 21272
= 21273 1
+ 5407 21268
+ 64 21275
+ 1681 21272
+ 7202 21277
= 21278 13017
+ 1681 12246
+ 7000 14345
= 21280 21281
spec 15390 6998 15391
spec 21282 5363 21283
refl 21276
law 21285
subst 21279 21275 21256 21284 21286
+ 21270 1
+ 7202 14345
= 21288 21289
spec 13129 5407 13130
spec 21290 21268 21291
subst 21274 21276 21257 21287 21292
* 5 7414
* 231 7414
+ 21294 21295
* 17 21186
* 304 21186
+ 21297 21298
= 21299 1
+ 21267 21295
+ 21270 21298
= 21302 21288
= 21298 1
+ 234 6920
+ 305 6930
= 21306 1
+ 6998 6920
+ 7000 6930
= 21309 12246
spec 6992 112 6993
refl 21308
law 21312
subst 21310 6920 5363 21311 21313
+ 1 6930
= 21306 21315
refl 21305
law 21317
subst 21316 234 6998 7010 21318
subst 21307 21308 21268 21314 21319
* 304 8
+ 305 307
= 21321 21322
* 323 8
+ 324 326
= 21324 21325
all 21326
spec 74 231 2935
spec 21327 1 21328
spec 21323 112 21329
subst 21304 21305 21268 21320 21330
refl 21301
law 21332
subst 21303 21295 21268 21331 21333
+ 1 21298
= 21299 21335
= 21297 1
+ 59 5407
+ 69 1681
= 21339 15211
refl 21338
law 21341
subst 21340 59 64 14405 21342
spec 12385 1 12386
spec 72 112 21344
subst 21337 21338 21267 21343 21345
refl 21296
law 21347
subst 21336 21294 21267 21346 21348
subst 21300 21301 21269 21334 21349
* 21264 1
+ 70 307
= 21351 21352
* 135 1
+ 223 59
= 21354 21355
all 21356
spec 80 5 2935
spec 21357 231 21358
spec 21353 7414 21359
subst 21266 21296 21269 21350 21360
subst 21266 21269 21257 21293 21361
* 21262 113
* 21264 9889
= 21364 21351
refl 21363
law 21366
subst 21365 113 7414 20829 21367
* 1 9889
= 21259 21369
spec 7487 5 7488
refl 21258
law 21372
subst 21370 1982 21262 21371 21373
subst 21261 21363 21263 21368 21374
subst 21261 21263 21257 21362 21375
subst 21260 21258 21257 21376 21373
+ 6998 5407
+ 64 21378
+ 5363 21379
+ 7000 1681
+ 7202 21381
+ 21271 21382
= 21383 1
+ 5363 21378
+ 64 21385
+ 21271 21381
+ 7202 21387
= 21388 13017
= 21387 1
+ 5363 5407
+ 6998 21391
+ 21271 1681
+ 7000 21393
= 21394 12246
+ 21271 1
+ 1 21271
= 21396 21397
spec 15 5363 2935
spec 21398 5407 21399
refl 21392
law 21401
subst 21395 21391 21255 21400 21402
+ 21271 12246
+ 7000 21396
= 21404 21405
* 231 323
+ 21407 8
+ 21407 1
+ 5 21409
= 21408 21410
all 21411
spec 34 5363 2935
spec 21412 6998 21413
spec 21406 5407 21414
subst 21390 21392 21256 21403 21415
refl 21386
law 21417
subst 21389 21385 21256 21416 21418
+ 21271 13017
+ 7202 21396
= 21420 21421
spec 21412 64 21413
spec 21422 21378 21423
subst 21384 21386 21257 21419 21424
* 1982 1
+ 5407 21426
+ 5363 21427
+ 21271 21245
= 21429 21396
= 21245 1
+ 64 6998
+ 5407 21432
+ 7202 7000
+ 1681 21434
= 21435 1
+ 5407 6998
+ 64 21437
+ 1681 7000
+ 7202 21439
= 21440 13017
spec 15212 6998 15213
refl 21438
law 21443
subst 21441 21437 21378 21442 21444
+ 1681 13017
= 21446 21289
spec 15390 64 15391
spec 21447 6998 21448
subst 21436 21438 21379 21445 21449
= 21245 14345
= 21244 1
* 21262 1
* 21264 5
= 21454 1
+ 59 234
+ 69 305
= 21457 1
+ 64 234
+ 7202 305
= 21460 13017
refl 21459
law 21462
subst 21461 234 6998 7010 21463
= 21457 12847
refl 21456
law 21466
subst 21465 59 64 14405 21467
subst 21458 21459 21432 21464 21468
spec 21353 1 21359
subst 21455 21456 21432 21469 21470
= 21244 64
refl 21426
law 21473
subst 21472 1982 21262 21371 21474
subst 21452 21453 21432 21471 21475
refl 21427
law 21477
subst 21451 21426 21432 21476 21478
subst 21431 21433 21379 21450 21479
refl 21428
law 21481
subst 21430 21427 21379 21480 21482
+ 1 21245
= 21246 21484
+ 6920 21427
refl 21486
law 21487
subst 21485 6920 5363 21311 21488
subst 21254 21428 21380 21483 21489
subst 21254 21380 21257 21425 21490
subst 21254 21257 21258 21377 21491
subst 21248 113 17 21253 21492
subst 21238 1982 127 21243 21493
mp 21234 21235 21494
intro 21495
mp 21231 2935 21496
intro 21497
gen 21498
mp 116 2935 21499
intro 21500
dne 21501
mp 21226 2935 21502
intro 21503
gen 21504
mp 131 2935 21505
intro 21506
dne 21507
intro 21508
intro 21509
gen 21510
gen 21511
gen 21512
gen 21513
mp 158 21221 21514
intro 21515
+ 231 112
+ 21517 1
= 21518 133
imp 21519 89
all 21520
imp 21521 89
+ 304 127
+ 21523 1
= 21524 21517
imp 21525 89
all 21526
imp 21527 89
+ 21517 8
= 21529 133
spec 21526 8 2935
+ 21523 18
= 21532 7414
+ 720 1
= 21532 21534
= 21532 1
+ 112 231
+ 5 21537
+ 1 21538
+ 1982 113
+ 720 9889
= 1 21541
= 21541 1
+ 21262 7414
+ 21264 21186
= 21545 1
+ 1 21537
+ 5 21547
spec 32 21537 12636
+ 231 7414
+ 5 21550
+ 304 21186
+ 17 21552
= 21553 25
= 21552 1
+ 1 21517
+ 5 21523
= 21557 8
spec 7487 112 7488
refl 21556
law 21560
subst 21558 21517 21537 21559 21561
+ 323 8
+ 5 7616
= 21563 21564
all 21565
spec 34 231 2935
spec 21566 1 21567
spec 7370 112 21568
subst 21555 21556 21547 21562 21569
refl 21551
law 21571
subst 21554 21550 21547 21570 21572
+ 21264 1
+ 17 7368
= 21574 21575
spec 12276 231 12277
spec 21576 7414 21577
subst 21546 21551 21548 21573 21578
subst 21546 21548 21539 21549 21579
+ 21262 113
+ 21264 9889
= 21582 21574
refl 21581
law 21584
subst 21583 113 7414 20829 21585
+ 1 9889
= 21541 21587
refl 21540
law 21589
subst 21588 1982 21262 21371 21590
subst 21543 21581 21544 21586 21591
subst 21543 21544 21539 21580 21592
subst 21542 21540 21539 21593 21590
+ 21537 13
+ 127 304
+ 21596 12326
= 21597 1
+ 1 21262
+ 112 21599
+ 5 21264
+ 127 21601
= 21602 1
+ 112 21262
+ 1 21604
+ 127 21264
+ 5 21606
= 21607 8
+ 127 25
= 21609 21173
spec 12772 5 12773
spec 21610 231 21611
refl 21605
law 21613
subst 21608 21604 21538 21612 21614
spec 12782 21262 12783
subst 21603 21605 21539 21615 21616
+ 231 13
+ 112 21618
+ 304 12326
+ 127 21620
= 21621 128
= 21620 1
+ 1 1982
+ 5 720
= 21625 8
refl 21624
law 21627
subst 21626 1982 21262 21371 21628
spec 7370 5 21568
subst 21623 21624 21599 21629 21630
refl 21619
law 21632
subst 21622 21618 21599 21631 21633
+ 21596 1
+ 127 7368
= 21635 21636
+ 1982 1
= 21638 12769
all 21639
spec 23 112 2935
spec 21640 231 21641
spec 21637 13 21642
subst 21598 21619 21600 21634 21643
subst 21598 21600 21539 21617 21644
+ 21537 8
+ 21596 18
= 21647 21635
refl 21646
law 21649
subst 21648 8 13 12578 21650
+ 1 18
= 21532 21652
refl 21529
law 21654
subst 21653 21517 21537 21559 21655
subst 21536 21646 21595 21651 21656
subst 21536 21595 21539 21645 21657
subst 21536 21539 21540 21594 21658
subst 21535 113 17 21253 21659
subst 21533 1982 127 21243 21660
mp 21530 21531 21661
intro 21662
mp 21528 2935 21663
intro 21664
gen 21665
mp 116 2935 21666
intro 21667
dne 21668
mp 21522 2935 21669
intro 21670
gen 21671
mp 131 2935 21672
intro 21673
dne 21674
intro 21675
intro 21676
gen 21677
gen 21678
gen 21679
gen 21680
mp 145 21516 21681
intro 21682
= 12780 17
spec 16754 8 2935
+ 231 18
= 21686 1
= 21686 13
= 1 9753
subst 21689 9889 112 2935 9896
subst 14151 112 9889 21690 20434
+ 1 21186
+ 9753 5
= 1 21693
= 21693 1
+ 10072 5
= 21696 1
+ 5 7094
spec 32 127 12636
+ 17 1982
= 21700 25
spec 7180 1 7181
refl 12781
law 21703
subst 21701 128 7094 21702 21704
+ 10072 1
+ 17 7178
= 21706 21707
spec 12276 127 12277
spec 21708 1 21709
subst 21697 12781 21698 21705 21710
subst 21697 21698 21692 21699 21711
= 21693 13
spec 7180 5 7181
refl 13062
law 21715
subst 21713 9889 21186 21714 21716
subst 21695 21195 21692 21712 21717
subst 21694 13062 21692 21718 21716
+ 127 13
+ 231 12326
= 21721 1
+ 5 9753
= 21723 8
refl 21587
law 21725
subst 21724 9889 21186 21714 21726
spec 7371 1 7372
spec 12771 5 21728
subst 21722 21587 21692 21727 21729
= 21686 7178
refl 12780
law 21732
subst 21731 8 13 12578 21733
subst 21687 21720 21692 21730 21734
subst 21687 21692 13062 21719 21735
subst 21688 9889 112 21691 21736
subst 21687 113 17 21253 21737
mp 21684 21685 21738
intro 21739
mp 16756 2935 21740
intro 21741
gen 21742
mp 116 2935 21743
intro 21744
dne 21745
mp 11835 2935 21746
intro 21747
gen 21748
mp 116 2935 21749
intro 21750
dne 21751
intro 21752
intro 21753
gen 21754
gen 21755
gen 21756
mp 126 21683 21757
intro 21758
= 14920 1
spec 106 0 2935
= 14922 1
subst 21762 5 1 2935 14926
mp 21760 21761 21763
intro 21764
intro 21765
gen 21766
gen 21767
mp 111 21759 21768
intro 21769
= 14947 193
spec 100 51 2935
= 1 6
subst 21773 193 216 14966 20986
subst 14951 216 193 21774 14949
mp 21771 21772 21775
intro 21776
gen 21777
mp 103 21770 21778
intro 21779
spec 95 1 2935
spec 3 1 2935
mp 3 21781 21782
intro 21783
gen 21784
mp 98 21780 21785
intro 21786
= 14952 1
spec 90 0 2935
mp 21788 21789 14956
intro 21790
gen 21791
mp 93 21787 21792
intro 21793
* 69 193
* 5 193
* 17 21796
= 21795 21797
imp 84 21798
all 21799
* 59 0
* 1 0
* 5 21802
= 21801 21803
ind 84
* 69 0
= 21806 1
* 5 0
= 20587 70
= 1 21808
mul0 1
law 21811
refl 21802
law 21813
subst 21810 21802 0 21812 21814
refl 21808
law 21816
subst 21809 0 21802 21815 21817
= 1 20587
mul0 5
law 21820
subst 21819 21808 0 21821 21817
subst 20167 21808 21803 21818 21822
mul0 59
law 21824
subst 21807 0 21803 21823 21825
mp 21804 21805 21826
* 1876 6
= 21828 1
+ 82 69
* 1876 5
+ 21831 1876
= 21832 1
+ 83 69
+ 15638 1876
= 21835 1
+ 59 5
* 17 21837
+ 69 17
* 112 21839
= 21840 223
* 17 6
= 1 21842
mulS 5 1
law 21844
refl 21796
law 21846
subst 21843 21796 21837 21845 21847
refl 21838
law 21849
subst 21841 21837 21796 21848 21850
= 1 21840
* 112 20586
+ 15638 223
= 21853 21854
spec 13196 59 13197
spec 21855 5 21856
subst 21852 21838 21834 21857 21850
subst 21836 21838 21797 21851 21858
= 21832 14701
refl 21830
law 21861
subst 21860 82 83 2935 21862
subst 21833 21834 21797 21859 21863
mulS 69 1
law 21865
subst 21829 21830 21797 21864 21866
intro 21867
gen 21868
mp 21800 21827 21869
gen 21870
gen 21871
mp 87 21794 21872
intro 21873
* 18303 5
= 21875 1
* 1 18
* 5 18303
= 21878 1
+ 6982 64
+ 5407 7202
= 21881 1
+ 70 64
+ 148 7202
+ 148 1
= 21884 21885
spec 66 1 2935
spec 65 5 21887
refl 21883
law 21889
subst 21886 64 59 21888 21890
= 21881 20593
spec 65 17 21887
refl 21880
law 21894
subst 21892 6982 70 21893 21895
subst 21882 21883 77 21891 21896
* 5 113
+ 5407 59
= 21898 21899
spec 73 17 12422
spec 21900 5 21901
subst 21879 21880 77 21897 21902
* 18303 1
* 1 18303
= 21904 21905
spec 66 18 2935
spec 21906 1 21907
subst 21876 21877 77 21903 21908
gen 21909
gen 21910
gen 21911
mp 81 21874 21912
intro 21913
* 17 21010
* 17 193
+ 69 21916
= 21915 21917
imp 72 21918
all 21919
* 5 14952
+ 59 21808
= 21921 21922
ind 72
* 17 14920
= 21925 1
= 69 1
+ 59 0
+ 69 0
= 21929 20586
refl 21928
law 21931
subst 21930 0 21808 21822 21932
= 1 21929
add0 59
law 21935
subst 21934 21928 59 21936 21932
subst 21927 21928 21922 21933 21937
= 21925 70
refl 21921
law 21940
subst 21939 14952 1 14956 21941
subst 21926 59 21922 21938 21942
mp 21923 21924 21943
* 112 21024
= 21945 1
* 17 9
s 18
* 112 21948
= 21949 1
+ 68 17
* 112 18
+ 21952 112
= 21953 1
+ 71 17
+ 1876 148
+ 21956 112
= 21957 1
+ 70 17
+ 69 21959
+ 148 112
+ 1876 21961
+ 1876 1
= 21962 21963
* 112 6
= 1 21965
mulS 17 1
law 21967
refl 21916
law 21969
subst 21966 21916 21959 21968 21970
refl 21960
law 21972
subst 21964 21959 21916 21971 21973
+ 21956 1
+ 1876 21885
= 21975 21976
+ 288 5
+ 21978 1
+ 288 8
= 21979 21980
all 21981
spec 23 69 2935
spec 21982 70 21983
spec 21977 17 21984
subst 21958 21960 21917 21974 21985
= 21953 7414
refl 21951
law 21988
subst 21987 68 71 2935 21989
subst 21954 21955 21917 21986 21990
mulS 17 8
law 21992
subst 21950 21951 21917 21991 21993
= 21945 223
addS 5 1
law 21996
refl 21915
law 21998
subst 21995 21010 9 21997 21999
subst 21946 21947 21917 21994 22000
intro 22001
gen 22002
mp 21920 21944 22003
gen 22004
gen 22005
mp 75 21914 22006
intro 22007
= 21796 16963
imp 65 22009
all 22010
= 21802 48
ind 65
= 21808 1
* 0 5
= 1 22015
spec 49 1 2935
refl 48
law 22018
subst 22016 48 0 22017 22019
subst 22014 0 48 22020 21812
mp 22012 22013 22021
= 21842 1
= 21839 1
+ 64 5
= 1 20389
spec 62 1 2935
spec 61 5 22027
refl 16963
law 22029
subst 22026 16963 22025 22028 22030
= 21839 42
refl 21837
law 22033
subst 22032 59 64 2935 22034
subst 22024 22025 16963 22031 22035
subst 22023 21837 16963 22036 21845
intro 22037
gen 22038
mp 22011 22022 22039
gen 22040
mp 67 22008 22041
intro 22042
* 6 193
+ 21796 193
= 22044 22045
imp 61 22046
all 22047
+ 21802 0
= 17077 22049
ind 61
= 17081 1
+ 21808 0
= 1 22053
add0 21802
law 22055
refl 22049
law 22057
subst 22054 22049 21802 22056 22058
subst 20167 21802 22049 22059 21815
subst 22052 0 22049 22060 17085
mp 22050 22051 22061
* 168 6
= 22063 1
+ 15176 168
= 22065 1
+ 60 6
+ 69 5
+ 22068 168
= 22069 1
+ 60 5
s 22071
+ 22068 17
s 22073
= 22074 1
+ 21837 1
s 22076
+ 21839 5
s 22078
= 22079 1
+ 21837 193
+ 21839 6
= 22082 21012
refl 22081
law 22084
subst 22083 21837 21796 21848 22085
= 1 22082
addS 21837 1
law 22088
subst 22087 22081 22077 22089 22085
subst 22080 22081 22045 22086 22090
= 22074 193
+ 22068 1
+ 20586 5
= 22093 22094
+ 1965 1
+ 21963 5
= 22096 22097
all 22098
spec 29 59 2935
spec 22099 1 22100
spec 22095 5 22101
refl 22072
law 22103
subst 22092 22071 22076 22102 22104
subst 22075 22077 22045 22091 22105
addS 60 5
law 22107
subst 22070 22072 22045 22106 22108
= 22065 21016
subst 22110 58 60 2935 17204
subst 22066 22067 22045 22109 22111
mulS 6 1
law 22113
subst 22064 17202 22045 22112 22114
intro 22115
gen 22116
mp 22048 22062 22117
gen 22118
mp 63 22043 22119
intro 22120
* 51 193
= 22122 193
imp 56 22123
all 22124
* 51 0
= 22126 0
ind 56
mul0 51
law 22129
mp 22127 22128 22130
* 51 6
= 22132 1
+ 55 51
+ 1101 51
= 22135 1
+ 55 0
s 22137
+ 1101 0
s 22139
= 22140 1
s 55
= 1102 193
refl 22142
law 22144
subst 22143 55 1 2935 22145
= 22140 193
add0 55
law 22148
refl 22138
law 22150
subst 22147 22137 55 22149 22151
subst 22141 22142 193 22146 22152
addS 55 0
law 22154
subst 22136 22138 193 22153 22155
mulS 51 1
law 22157
subst 22133 22134 193 22156 22158
intro 22159
gen 22160
mp 22125 22131 22161
mp 57 22121 22162
intro 22163
= 12368 1
+ 21802 1
+ 21808 5
= 22167 1
= 22167 13
refl 22166
law 22170
subst 22169 21802 0 21812 22171
subst 22168 2 1 21782 22172
mulS 1 0
law 22174
subst 22165 22166 1 22173 22175
gen 22176
mp 54 22164 22177
intro 22178
* 0 193
= 22180 0
imp 49 22181
all 22182
* 0 0
= 22184 0
ind 49
mul0 0
law 22187
mp 22185 22186 22188
* 0 6
= 22190 1
+ 48 0
+ 22015 0
= 22193 1
add0 48
law 22195
subst 22194 48 0 2935 22196
mulS 0 1
law 22198
subst 22191 22192 0 22197 22199
intro 22200
gen 22201
mp 22183 22189 22202
mp 50 22179 22203
intro 22204
= 113 25
imp 22206 11121
= 128 8
= 127 5
imp 22208 22209
all 22210
spec 40 17 2935
spec 22211 5 22212
spec 22207 1 22213
= 135 1
= 7379 1
spec 14 5 14948
subst 22216 13 8 22217 2935
subst 22215 42 8 22218 7417
mp 36 22214 22219
intro 22220
gen 22221
gen 22222
gen 22223
mp 47 22205 22224
intro 22225
+ 17 193
= 22227 21010
imp 22228 37
imp 38 22229
all 22230
= 14920 14952
imp 22232 104
ind 38
subst 21762 14952 1 14956 2935
subst 10671 14920 1 22235 21029
intro 22236
mp 22233 22234 22237
= 21067 9
inj 25 8
law 22240
+ 112 6
= 22242 1
subst 22243 21010 9 21997 2935
= 1 22242
addS 17 1
law 22246
refl 22227
law 22248
subst 22245 22227 21067 22247 22249
subst 21070 22227 9 22244 22250
mp 22239 22241 22251
mp 36 2935 22252
intro 22253
intro 22254
gen 22255
mp 22231 22238 22256
gen 22257
gen 22258
mp 41 22226 22259
intro 22260
+ 112 18
= 22262 1
+ 18303 5
= 22264 1
+ 12326 1
+ 20357 1
= 22267 13044
spec 12276 17 12277
spec 22268 1 22269
= 22264 13
spec 7415 5 7416
refl 19
law 22273
subst 22271 18 12326 22272 22274
subst 22265 22266 31 22270 22275
= 1 22264
+ 18303 1
= 22278 13043
spec 13064 5 13065
spec 22279 1 22280
subst 22277 19 20 22281 22274
subst 22263 19 31 22276 22282
gen 22283
gen 22284
gen 22285
mp 35 22261 22286
intro 22287
+ 17 13
+ 135 17
= 1 22290
spec 13064 1 13065
spec 12275 5 22292
refl 26
law 22294
subst 22291 26 22289 22293 22295
= 22262 113
refl 20
law 22298
subst 22297 8 13 12578 22299
subst 22263 22289 26 22296 22300
subst 22265 20 26 22301 22281
gen 22302
gen 22303
gen 22304
mp 30 22288 22305
intro 22306
+ 18 193
+ 17 21010
= 22308 22309
imp 21 22310
all 22311
+ 8 0
+ 5 14952
= 22313 22314
ind 21
+ 18 0
= 22317 1
= 18 25
= 1 14920
refl 14952
law 22321
subst 22320 14952 1 14956 22322
refl 8
law 22324
subst 22319 1 14952 22323 22325
add0 8
law 22327
subst 22318 8 22314 22326 22328
mp 22315 22316 22329
+ 18303 6
= 22331 1
s 19
s 22264
= 22334 1
s 20
s 22262
= 22337 1
+ 17 9
+ 112 21948
= 22340 113
= 1 21024
subst 22342 21010 9 21997 21040
refl 22339
law 22344
subst 22341 9 21010 22343 22345
= 1 22340
addS 17 8
law 22348
subst 22347 22339 22336 22349 22345
subst 22338 22339 22309 22346 22350
= 22334 193
refl 22333
law 22353
subst 22352 19 20 2935 22354
subst 22335 22336 22309 22351 22355
addS 18 1
law 22357
subst 22332 22333 22309 22356 22358
intro 22359
gen 22360
mp 22312 22330 22361
gen 22362
gen 22363
mp 24 22307 22364
intro 22365
= 21010 14891
imp 14 22367
all 22368
= 14952 2
ind 14
+ 0 5
= 1 22372
refl 2
law 22374
subst 22373 2 1 21782 22375
subst 21760 1 2 22376 14956
mp 22370 22371 22377
= 21948 1
s 13
= 1 14894
spec 11 1 2935
spec 10 5 22382
subst 22381 14891 22380 22383 14968
= 21948 193
refl 9
law 22386
subst 22385 8 13 2935 22387
subst 22379 22380 14891 22384 22388
subst 21025 9 14891 22389 21997
intro 22390
gen 22391
mp 22369 22378 22392
gen 22393
mp 16 22366 22394
intro 22395
+ 6 193
s 21010
= 22397 22398
imp 10 22399
all 22400
+ 193 0
= 22402 14953
ind 10
+ 6 0
= 22405 1
subst 20964 1 14952 22323 20986
add0 193
law 22408
subst 22406 193 14953 22407 22409
mp 22403 22404 22410
+ 168 6
= 22412 1
s 7
s 14897
= 22415 1
s 9
s 21948
= 22418 193
refl 22417
law 22420
subst 22419 9 21010 22343 22421
= 22415 193
refl 22414
law 22424
subst 22423 7 9 2935 22425
subst 22416 22417 22398 22422 22426
addS 6 1
law 22428
subst 22413 22414 22398 22427 22429
intro 22430
gen 22431
mp 22401 22411 22432
gen 22433
mp 12 22396 22434
intro 22435
+ 0 193
= 22437 193
imp 3 22438
all 22439
+ 0 0
= 22441 0
ind 3
add0 0
law 22444
mp 22442 22443 22445
+ 0 6
= 22447 1
s 2
s 22372
= 22450 193
refl 22449
law 22452
subst 22451 2 1 2935 22453
addS 0 1
law 22455
subst 22448 22449 193 22454 22456
intro 22457
gen 22458
mp 22440 22446 22459
mp 4 22436 22460"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
