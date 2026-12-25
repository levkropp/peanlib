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
v n0
* 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
imp 10 7
+ 2 3
= 12 5
imp 13 7
all 14
imp 15 7
s 5
+ 17 3
s 2
= 18 19
imp 20 7
all 21
imp 22 7
* 5 3
v n2
= 24 25
imp 26 7
all 27
imp 28 7
imp 29 7
imp 23 30
imp 16 31
all 32
imp 11 33
all 34
= 12 2
imp 36 7
all 37
imp 38 7
= 18 2
imp 40 7
all 41
imp 42 7
imp 43 30
imp 16 44
all 45
imp 46 7
imp 10 47
imp 48 7
imp 49 7
imp 39 50
imp 51 7
imp 10 52
all 53
* 2 25
+ 55 1
= 18 56
imp 57 7
all 58
imp 59 7
v n3
= 24 61
imp 62 7
all 63
imp 64 7
imp 65 7
imp 60 66
imp 16 67
all 68
* 2 5
+ 70 1
* 71 3
= 72 25
imp 73 7
all 74
imp 75 7
imp 76 7
= 4 25
imp 78 7
all 79
imp 80 7
imp 81 7
s 56
s 83
= 18 84
imp 85 7
all 86
imp 87 7
imp 88 66
imp 16 89
all 90
imp 82 91
imp 77 92
imp 69 93
all 94
all 95
= 12 25
imp 97 7
all 98
imp 99 7
s 25
+ 101 3
* 5 5
= 102 103
imp 104 7
all 105
imp 106 7
= 18 25
imp 108 7
all 109
imp 110 7
imp 111 66
imp 16 112
all 113
* 25 3
= 115 25
imp 116 7
all 117
imp 118 7
= 18 61
imp 120 7
all 121
imp 122 7
imp 123 66
imp 16 124
all 125
imp 126 7
imp 119 127
imp 128 7
imp 129 7
imp 100 130
imp 131 7
imp 114 132
imp 107 133
imp 16 134
imp 100 135
all 136
all 137
imp 114 7
imp 29 139
imp 140 7
imp 141 7
imp 16 142
imp 143 7
= 3 1
imp 145 7
= 3 5
imp 146 147
imp 29 148
all 149
imp 150 7
imp 16 151
imp 152 7
imp 144 153
all 154
all 155
imp 156 7
imp 138 157
imp 158 7
imp 159 7
imp 96 160
imp 161 7
imp 162 7
imp 54 163
imp 164 7
imp 165 7
imp 35 166
imp 167 7"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
imp 178 113
all 221
all 222
s 51
* 224 1
= 225 5
imp 226 89
all 227
imp 228 89
imp 229 89
+ 224 1
= 231 5
imp 232 89
all 233
imp 234 89
s 224
= 7 236
imp 237 89
all 238
imp 239 89
= 59 17
imp 241 89
all 242
imp 243 89
imp 244 89
imp 240 245
imp 235 246
all 247
imp 230 248
all 249
= 231 224
imp 251 89
all 252
imp 253 89
= 7 224
imp 255 89
all 256
imp 257 89
imp 258 245
imp 235 259
all 260
imp 261 89
imp 229 262
imp 263 89
imp 264 89
imp 254 265
imp 266 89
imp 229 267
all 268
* 117 1
= 270 17
imp 271 89
all 272
imp 273 89
= 70 5
imp 275 89
all 276
imp 277 89
= 270 5
imp 279 89
all 280
imp 281 89
imp 278 282
imp 274 283
all 284
all 285
all 286
= 7 17
imp 288 89
all 289
imp 290 89
imp 205 291
all 292
all 293
imp 191 89
imp 295 209
all 296
all 297
* 224 17
+ 299 51
= 7 300
imp 301 89
all 302
imp 303 89
= 59 117
imp 305 89
all 306
imp 307 89
imp 308 89
imp 304 309
imp 235 310
all 311
* 224 5
+ 313 51
* 314 1
= 315 17
imp 316 89
all 317
imp 318 89
imp 319 89
= 225 17
imp 321 89
all 322
imp 323 89
imp 324 89
s 300
s 326
= 7 327
imp 328 89
all 329
imp 330 89
imp 331 309
imp 235 332
all 333
imp 325 334
imp 320 335
imp 312 336
all 337
all 338
= 5 51
imp 340 89
= 1 51
imp 342 89
= 1 5
imp 343 344
imp 244 345
all 346
imp 347 89
imp 235 348
imp 349 89
imp 350 89
imp 192 351
imp 341 352
imp 278 353
all 354
all 355
= 231 17
imp 357 89
all 358
imp 359 89
imp 191 351
imp 360 361
imp 278 362
all 363
all 364
+ 51 1
= 366 5
imp 367 89
all 368
imp 369 89
imp 370 202
all 371
* 0 0
+ 373 1
= 374 0
imp 375 89
all 376
imp 377 89
* 51 51
= 366 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 378 384
imp 385 89
* 5 5
s 387
+ 388 1
* 6 6
= 389 390
imp 391 89
all 392
imp 393 89
all 394
+ 387 1
= 396 387
imp 397 89
all 398
imp 399 89
imp 394 89
imp 400 401
imp 402 89
all 403
= 396 17
imp 405 89
all 406
imp 407 89
= 174 390
imp 409 89
all 410
imp 411 89
imp 412 89
imp 408 413
imp 414 89
s 117
= 396 416
imp 417 89
all 418
imp 419 89
s 416
+ 421 1
= 422 390
imp 423 89
all 424
imp 425 89
imp 426 89
imp 420 427
imp 428 89
imp 429 89
all 430
imp 431 89
imp 415 432
all 433
all 434
imp 415 89
all 436
imp 437 89
all 438
s 132
+ 440 1
= 441 117
imp 442 89
all 443
imp 444 89
= 366 17
imp 446 89
all 447
imp 448 89
s 151
+ 450 1
= 451 153
imp 452 89
all 453
imp 454 89
imp 113 455
imp 449 456
imp 445 457
all 458
all 459
all 460
all 461
= 7 387
imp 463 89
all 464
imp 465 89
imp 235 466
all 467
imp 415 291
imp 360 469
all 470
all 471
all 469
imp 235 473
all 474
imp 344 89
imp 476 89
imp 343 477
imp 478 89
imp 479 89
imp 244 480
imp 481 89
imp 482 89
all 483
imp 484 89
imp 351 485
imp 235 486
all 487
= 48 5
imp 489 89
all 490
imp 491 89
imp 492 196
all 493
= 5 0
imp 495 89
imp 197 496
imp 278 497
all 498
all 499
= 25 69
imp 501 89
all 502
imp 503 89
imp 370 504
all 505
all 506
imp 197 113
imp 278 508
all 509
all 510
imp 291 89
imp 235 512
imp 513 89
imp 514 89
imp 244 515
imp 516 89
imp 517 89
all 518
imp 519 89
imp 351 520
imp 235 521
all 522
* 17 17
+ 524 1
= 525 117
imp 526 89
all 527
imp 528 89
= 396 117
imp 530 89
all 531
imp 532 89
+ 416 1
= 534 390
imp 535 89
all 536
imp 537 89
imp 538 89
imp 533 539
imp 540 89
imp 541 113
imp 529 542
all 543
all 544
all 545
all 542
imp 547 245
imp 235 548
all 549
imp 550 89
imp 235 551
imp 552 89
imp 350 553
imp 553 350
imp 555 89
imp 554 556
imp 557 89
all 558
imp 209 309
imp 235 560
all 561
= 1 17
imp 343 563
imp 308 564
all 565
imp 566 89
imp 360 567
imp 568 89
imp 562 569
imp 412 570
imp 360 571
all 572
all 573
= 174 387
imp 575 89
all 576
imp 577 89
imp 291 309
imp 235 579
all 580
imp 581 569
imp 578 582
imp 235 583
imp 360 584
all 585
all 586
= 70 17
imp 588 89
all 589
imp 590 89
= 7 117
imp 592 89
all 593
imp 594 89
imp 595 309
imp 235 596
all 597
imp 598 89
imp 591 599
imp 600 89
imp 601 89
imp 360 602
imp 603 89
imp 581 604
imp 578 605
imp 235 606
imp 360 607
all 608
all 609
imp 291 245
imp 235 611
all 612
imp 613 89
imp 235 614
imp 615 89
imp 350 616
imp 616 350
imp 618 89
imp 617 619
imp 620 89
all 621
imp 581 89
imp 244 623
imp 624 89
imp 625 89
imp 235 626
imp 627 89
imp 628 350
all 629
all 630
imp 631 89
imp 610 632
imp 633 89
imp 634 89
imp 339 635
imp 636 89
imp 637 89
imp 269 638
imp 639 89
hyp
mp 250 641 641
mp 269 641 641
mp 339 641 641
mp 610 641 641
mp 631 645 641
intro 646
mp 634 644 647
intro 648
mp 637 643 649
intro 650
mp 640 642 651
intro 652
intro 653
spec 621 1 641
mp 618 641 641
intro 656
intro 657
mp 620 655 658
intro 659
dne 660
mp 235 641 641
= 59 132
imp 663 89
all 664
imp 665 89
imp 666 89
imp 595 667
imp 235 668
spec 669 1 641
mp 235 670 641
mp 291 671 641
= 70 117
imp 673 89
all 674
imp 675 89
imp 282 278
imp 676 677
spec 286 1 641
spec 285 5 679
spec 678 17 680
mp 244 681 641
mp 676 682 641
mp 308 672 683
intro 684
intro 685
intro 686
gen 687
mp 613 662 688
intro 689
mp 616 661 690
intro 691
mp 581 641 641
intro 693
intro 694
mp 624 641 695
intro 696
dne 697
mp 581 692 698
intro 699
mp 244 641 641
intro 701
intro 702
mp 624 641 703
intro 704
dne 705
mp 244 700 706
intro 707
mp 625 641 641
intro 709
intro 710
mp 627 641 711
intro 712
dne 713
mp 625 708 714
intro 715
intro 662
intro 717
mp 627 641 718
intro 719
dne 720
mp 235 716 721
intro 722
mp 628 723 641
intro 724
gen 725
gen 726
mp 631 654 727
intro 728
mp 349 641 718
intro 730
dne 731
mp 235 641 732
spec 364 1 641
spec 363 5 734
mp 244 735 641
mp 235 736 641
mp 291 737 641
mp 569 738 641
intro 739
intro 740
intro 741
gen 742
mp 613 733 743
intro 744
intro 745
mp 617 641 746
spec 522 1 641
mp 235 748 641
mp 351 749 641
spec 597 1 641
mp 235 751 641
mp 291 752 641
mp 244 753 641
intro 754
mp 291 641 641
intro 756
intro 757
mp 513 641 758
intro 759
dne 760
mp 291 755 761
intro 762
mp 513 641 718
intro 764
dne 765
mp 235 763 766
intro 767
mp 514 641 641
intro 769
intro 770
mp 516 641 771
intro 772
dne 773
mp 514 768 774
intro 775
mp 516 641 703
intro 777
dne 778
mp 244 776 779
intro 780
mp 517 781 641
mp 89 641 782
intro 783
gen 784
mp 519 750 785
intro 786
dne 787
intro 788
dne 789
intro 790
mp 613 641 641
intro 792
intro 793
mp 615 641 794
intro 795
dne 796
mp 613 791 797
intro 798
mp 615 641 718
intro 800
dne 801
mp 235 799 802
intro 803
mp 616 804 641
intro 805
mp 618 747 806
intro 807
gen 808
mp 622 729 809
intro 810
mp 360 641 641
spec 92 5 641
mp 591 641 813
= 231 117
imp 815 89
all 816
imp 817 89
= 1 117
imp 343 819
imp 666 820
all 821
imp 822 89
imp 818 823
imp 824 89
spec 363 17 734
mp 308 826 641
mp 235 827 641
mp 595 828 641
all 669
= 534 524
imp 831 89
all 832
imp 833 89
= 231 132
imp 835 89
all 836
imp 837 89
= 441 387
imp 839 89
all 840
imp 841 89
v n5
= 59 843
imp 844 89
all 845
imp 846 89
imp 847 89
imp 291 848
imp 235 849
all 850
= 1 132
imp 343 852
imp 847 853
all 854
imp 855 89
imp 838 856
imp 857 89
imp 851 858
imp 842 859
imp 235 860
imp 838 861
spec 586 17 641
spec 862 5 863
mp 818 864 641
mp 360 865 641
mp 834 866 641
mp 830 867 641
mp 825 829 868
intro 869
intro 870
intro 871
gen 872
mp 598 814 873
intro 874
mp 601 812 875
intro 876
intro 877
intro 878
intro 879
intro 880
gen 881
gen 882
mp 610 811 883
intro 884
spec 371 1 641
= 366 224
imp 887 89
all 888
imp 889 89
imp 235 370
imp 890 891
imp 113 370
imp 449 893
all 894
spec 130 51 641
spec 895 224 896
spec 892 1 897
spec 107 51 641
mp 890 898 899
mp 235 900 641
mp 370 886 901
imp 209 667
imp 235 903
all 904
= 441 390
imp 906 89
all 907
imp 908 89
imp 209 848
imp 235 910
all 911
imp 912 858
imp 909 913
imp 838 914
spec 573 17 641
spec 915 1 916
mp 818 917 641
subst 842 5 198 641 641
mp 538 918 919
= 7 132
imp 921 89
all 922
imp 923 89
imp 924 848
imp 235 925
spec 926 1 641
mp 235 927 641
refl 17
law 929
subst 819 17 6 641 930
spec 180 1 641
spec 179 5 932
mp 209 933 641
subst 191 6 17 931 934
mp 595 928 935
intro 936
intro 937
gen 938
mp 905 920 939
mp 825 641 940
intro 941
gen 942
mp 201 902 943
intro 944
dne 945
intro 946
intro 947
intro 948
intro 949
gen 950
gen 951
mp 587 885 952
intro 953
= 396 132
imp 955 89
all 956
imp 957 89
imp 909 89
imp 958 959
imp 960 89
imp 961 113
all 962
imp 963 309
imp 235 964
all 965
imp 966 89
imp 360 967
imp 968 89
imp 569 969
imp 969 569
imp 971 89
imp 970 972
spec 558 5 641
mp 971 641 641
intro 975
intro 976
mp 973 974 977
intro 978
dne 979
= 8 117
imp 981 89
all 982
imp 983 89
imp 984 667
imp 235 985
spec 986 1 641
mp 235 987 641
= 534 5
imp 989 89
all 990
imp 991 89
imp 992 89
imp 993 984
spec 297 5 641
spec 994 1 995
imp 961 89
all 997
spec 438 17 641
= 441 132
imp 1000 89
all 1001
imp 1002 89
spec 186 117 641
* 416 416
+ 1005 1
= 1006 132
imp 1007 89
all 1008
imp 1009 89
= 441 1005
imp 1011 89
all 1012
imp 1013 89
s 843
+ 1015 1
* 440 440
= 1016 1017
imp 1018 89
all 1019
imp 1020 89
+ 1017 1
= 1022 5
imp 1023 89
all 1024
imp 1025 89
= 1016 5
imp 1027 89
all 1028
imp 1029 89
imp 1026 1030
imp 1021 1031
v n6
s 1033
+ 1034 1
= 1035 17
imp 1036 89
all 1037
imp 1038 89
= 1035 5
imp 1040 89
all 1041
imp 1042 89
imp 113 1043
imp 1039 1044
all 1045
* 173 173
spec 130 416 641
spec 1046 1047 1048
spec 1032 117 1049
mp 1014 1050 641
= 1006 387
imp 1052 89
all 1053
imp 1054 89
= 1022 524
imp 1056 89
all 1057
imp 1058 89
= 525 5
imp 1060 89
all 1061
imp 1062 89
imp 1063 1026
imp 1059 1064
* 1015 1015
+ 1066 1
= 1067 17
imp 1068 89
all 1069
imp 1070 89
= 1067 5
imp 1072 89
all 1073
imp 1074 89
imp 113 1075
imp 1071 1076
all 1077
* 1 1
spec 130 1047 641
spec 1078 1079 1080
spec 1065 117 1081
= 441 17
imp 1083 89
all 1084
imp 1085 89
= 441 5
imp 1087 89
all 1088
imp 1089 89
= 1022 69
imp 1091 89
all 1092
imp 1093 89
imp 1090 1094
imp 1086 1095
= 1016 117
imp 1097 89
all 1098
imp 1099 89
* 1015 17
+ 1101 1
= 1102 153
imp 1103 89
all 1104
imp 1105 89
imp 113 1106
imp 1100 1107
all 1108
= 1035 117
imp 1110 89
all 1111
imp 1112 89
* 1034 17
+ 1114 1
= 1115 153
imp 1116 89
all 1117
imp 1118 89
imp 113 1119
imp 1113 1120
all 1121
all 1122
spec 162 173 641
spec 1123 1 1124
spec 1109 173 1125
spec 1096 1 1126
= 534 17
imp 1128 89
all 1129
imp 1130 89
imp 126 1090
imp 445 1132
= 1016 17
imp 1134 89
all 1135
imp 1136 89
imp 113 1030
imp 1137 1138
all 1139
spec 130 173 641
spec 1140 5 1141
spec 1133 1 1142
mp 1131 1143 641
= 396 843
imp 1145 89
all 1146
imp 1147 89
= 1016 390
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 1148 1153
imp 1154 89
imp 1155 126
spec 1156 1 641
mp 961 1157 641
mp 113 1144 1158
mp 992 1127 1159
mp 992 1160 1159
mp 1055 1082 1161
mp 958 641 641
intro 1163
intro 1164
mp 960 641 1165
intro 1166
dne 1167
mp 958 1162 1168
mp 1010 1051 1169
mp 1003 1004 1170
mp 89 641 1171
intro 1172
gen 1173
mp 998 999 1174
intro 1175
dne 1176
intro 1177
mp 295 996 1178
mp 209 988 1179
mp 308 1180 641
intro 1181
intro 1182
intro 1183
gen 1184
mp 966 812 1185
intro 1186
mp 969 980 1187
intro 1188
intro 1189
intro 1190
gen 1191
gen 1192
mp 574 954 1193
intro 1194
imp 541 89
all 1196
spec 438 5 641
= 174 117
imp 1199 89
all 1200
imp 1201 89
imp 992 351
imp 818 1203
imp 282 1204
spec 364 5 641
spec 1205 17 1206
mp 676 1207 641
mp 360 1208 641
= 534 173
imp 1210 89
all 1211
imp 1212 89
imp 191 992
imp 1213 1214
imp 113 1090
imp 1086 1216
all 1217
spec 130 6 641
spec 1218 198 1219
spec 1215 17 1220
= 534 6
imp 1222 89
all 1223
imp 1224 89
imp 126 1225
spec 180 5 641
spec 1226 1 1227
imp 961 126
spec 1229 1 641
mp 541 1230 641
mp 113 1228 1231
mp 178 1221 1232
imp 961 924
spec 474 17 641
mp 818 641 641
intro 1236
intro 1237
mp 824 641 1238
intro 1239
dne 1240
mp 818 1235 1241
spec 1234 1 1242
mp 541 1243 641
mp 595 1233 1244
mp 1202 1209 1245
mp 825 1246 641
mp 89 641 1247
intro 1248
gen 1249
mp 1197 1198 1250
intro 1251
dne 1252
intro 1253
intro 1254
intro 1255
gen 1256
mp 550 733 1257
intro 1258
intro 1259
mp 554 641 1260
imp 1155 113
all 1262
imp 1263 667
imp 235 1264
spec 1265 1 641
= 51 1
imp 1267 89
imp 1268 235
imp 370 1269
spec 215 51 641
spec 1270 1 1271
= 0 1
imp 1273 89
imp 1274 370
imp 102 1275
spec 215 0 641
spec 1276 1 1277
spec 102 1 641
mp 102 1278 1279
= 17 0
imp 1281 89
spec 499 1 641
spec 498 17 1283
= 64 17
spec 306 5 641
* 5 17
= 1287 1
= 1 69
* 1 17
= 70 1290
spec 66 5 641
spec 1291 1 1292
refl 59
law 1294
subst 1289 59 64 1293 1295
subst 1288 59 17 641 1296
mp 1285 1286 1297
intro 1298
mp 308 1284 1299
= 0 17
= 366 117
imp 1302 89
all 1303
imp 1304 89
imp 370 1274
spec 194 0 641
spec 1306 17 1307
spec 892 17 897
mp 890 1309 899
mp 818 1310 641
mp 1305 1308 1311
subst 819 17 0 641 930
mp 1301 1312 1313
intro 1314
mp 1282 1300 1315
refl 0
law 1317
subst 196 0 1 641 1318
mp 196 1316 1319
intro 1320
mp 1274 1280 1321
mp 370 1272 1322
= 5 17
= 17 1
imp 1325 89
imp 992 1326
spec 194 5 641
spec 1327 17 1328
mp 1202 1329 641
refl 1
law 1331
subst 344 1 51 641 1332
spec 53 5 641
subst 588 51 1 1333 1334
subst 1289 59 5 1335 1295
subst 1325 59 17 641 1336
mp 1324 1330 1337
intro 1338
refl 51
law 1340
subst 342 51 1 641 1341
mp 342 1339 1342
intro 1343
mp 1268 1323 1344
mp 235 1266 1345
= 525 132
imp 1347 89
all 1348
imp 1349 89
* 117 117
+ 1351 1
= 1352 843
imp 1353 89
all 1354
imp 1355 89
imp 1356 1156
= 525 1033
imp 1358 89
all 1359
imp 1360 89
= 396 1033
imp 1362 89
all 1363
imp 1364 89
= 1035 390
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1365 1370
imp 1371 89
imp 1372 113
imp 1361 1373
all 1374
spec 545 117 641
spec 1375 5 1376
spec 1357 1 1377
* 117 17
+ 1379 1
= 1380 132
imp 1381 89
all 1382
imp 1383 89
= 525 1379
imp 1385 89
all 1386
imp 1387 89
* 132 117
= 1352 1389
imp 1390 89
all 1391
imp 1392 89
+ 1389 1
= 1394 5
imp 1395 89
all 1396
imp 1397 89
= 1352 5
imp 1399 89
all 1400
imp 1401 89
imp 1398 1402
imp 1393 1403
* 132 132
+ 1405 1
= 1406 17
imp 1407 89
all 1408
imp 1409 89
= 1406 5
imp 1411 89
all 1412
imp 1413 89
imp 113 1414
imp 1410 1415
all 1416
spec 130 387 641
spec 1417 69 1418
spec 1404 117 1419
= 25 17
imp 1421 89
all 1422
imp 1423 89
= 25 117
imp 1425 89
all 1426
imp 1427 89
= 118 132
imp 1429 89
all 1430
imp 1431 89
* 132 5
= 1352 1433
imp 1434 89
all 1435
imp 1436 89
imp 126 1437
imp 1432 1438
= 133 843
imp 1440 89
all 1441
imp 1442 89
* 843 5
= 152 1444
imp 1445 89
all 1446
imp 1447 89
imp 113 1448
imp 1443 1449
all 1450
+ 843 1
= 1452 117
imp 1453 89
all 1454
imp 1455 89
* 843 17
+ 1457 1
= 1458 153
imp 1459 89
all 1460
imp 1461 89
imp 113 1462
imp 1456 1463
all 1464
all 1465
spec 162 5 641
spec 1466 17 1467
spec 1451 5 1468
spec 1439 5 1469
imp 122 89
= 133 5
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
= 8 132
imp 1477 89
all 1478
imp 1479 89
imp 1476 1480
spec 211 17 641
spec 1481 5 1482
mp 1471 1483 641
mp 1428 1470 1484
spec 97 5 641
mp 1424 1485 1486
mp 1388 1420 1487
= 69 117
= 1379 1
imp 1490 1398
spec 115 69 641
spec 1491 117 1492
mp 1489 1493 641
mp 1384 1488 1494
mp 1350 1378 1495
mp 961 1496 641
intro 1497
gen 1498
mp 963 1346 1499
mp 308 1500 1299
mp 89 641 1501
intro 1502
all 1229
spec 1265 5 641
mp 360 1505 641
= 1352 132
imp 1507 89
all 1508
imp 1509 89
= 1406 843
imp 1511 89
all 1512
imp 1513 89
imp 1155 1475
imp 1514 1515
spec 1375 17 1376
spec 1516 1 1517
= 1352 1379
imp 1519 89
all 1520
imp 1521 89
= 1406 1389
imp 1523 89
all 1524
imp 1525 89
imp 1398 1414
imp 1526 1527
* 843 843
+ 1529 1
= 1530 17
imp 1531 89
all 1532
imp 1533 89
= 1530 5
imp 1535 89
all 1536
imp 1537 89
imp 113 1538
imp 1534 1539
all 1540
spec 130 524 641
spec 1541 69 1542
spec 1528 117 1543
= 118 117
imp 1545 89
all 1546
imp 1547 89
= 133 132
imp 1549 89
all 1550
imp 1551 89
= 1406 1433
imp 1553 89
all 1554
imp 1555 89
imp 1475 1556
imp 1552 1557
= 1452 843
imp 1559 89
all 1560
imp 1561 89
= 1458 1444
imp 1563 89
all 1564
imp 1565 89
imp 113 1566
imp 1562 1567
all 1568
+ 1033 1
= 1570 117
imp 1571 89
all 1572
imp 1573 89
* 1033 17
+ 1575 1
= 1576 153
imp 1577 89
all 1578
imp 1579 89
imp 113 1580
imp 1574 1581
all 1582
all 1583
spec 162 17 641
spec 1584 17 1585
spec 1569 17 1586
spec 1558 5 1587
spec 97 17 641
mp 1548 1588 1589
mp 122 1590 641
mp 1522 1544 1591
mp 1384 1592 1494
mp 1510 1518 1593
mp 961 1594 641
intro 1595
gen 1596
mp 1504 1506 1597
mp 676 1598 641
mp 89 641 1599
intro 1600
mp 205 1503 1601
intro 1602
dne 1603
mp 89 641 1604
intro 1605
gen 1606
mp 243 641 1607
intro 1608
dne 1609
intro 1610
mp 291 1611 761
intro 1612
mp 235 1613 766
intro 1614
mp 514 1615 774
intro 1616
mp 244 1617 779
intro 1618
mp 517 1619 641
mp 89 641 1620
intro 1621
gen 1622
mp 519 750 1623
intro 1624
dne 1625
intro 1626
dne 1627
intro 1628
mp 550 641 641
intro 1630
intro 1631
mp 552 641 1632
intro 1633
dne 1634
mp 550 1629 1635
intro 1636
mp 552 641 718
intro 1638
dne 1639
mp 235 1637 1640
intro 1641
mp 553 1642 641
intro 1643
mp 555 1261 1644
intro 1645
gen 1646
mp 559 1195 1647
intro 1648
spec 297 1 641
spec 296 5 1650
= 534 117
imp 1652 89
all 1653
imp 1654 89
spec 186 17 641
+ 390 1
= 1657 117
imp 1658 89
all 1659
imp 1660 89
= 441 1047
imp 1662 89
all 1663
imp 1664 89
+ 1047 1
= 1666 5
imp 1667 89
all 1668
imp 1669 89
imp 1670 1090
imp 1665 1671
* 198 198
spec 1140 1673 1141
spec 1672 17 1674
mp 538 641 641
intro 1676
intro 1677
mp 540 641 1678
intro 1679
dne 1680
mp 538 1675 1681
= 1657 524
imp 1683 89
all 1684
imp 1685 89
= 1666 1351
imp 1687 89
all 1688
imp 1689 89
imp 1402 1670
imp 1690 1691
= 1006 17
imp 1693 89
all 1694
imp 1695 89
= 1006 5
imp 1697 89
all 1698
imp 1699 89
imp 113 1700
imp 1696 1701
all 1702
spec 130 1673 641
spec 1703 387 1704
spec 1692 17 1705
= 1666 153
imp 1707 89
all 1708
imp 1709 89
imp 191 1710
imp 1202 1711
= 534 132
imp 1713 89
all 1714
imp 1715 89
* 416 17
+ 1717 1
= 1718 1433
imp 1719 89
all 1720
imp 1721 89
imp 113 1722
imp 1716 1723
all 1724
* 440 17
+ 1726 1
= 1727 153
imp 1728 89
all 1729
imp 1730 89
imp 113 1731
imp 445 1732
all 1733
all 1734
spec 162 198 641
spec 1735 5 1736
spec 1725 198 1737
spec 1712 5 1738
mp 291 1739 641
mp 291 1740 641
mp 1686 1706 1741
mp 529 1742 641
mp 1661 1682 1743
mp 1655 1656 1744
intro 1745
mp 512 1651 1746
intro 1747
intro 1748
gen 1749
gen 1750
gen 1751
mp 546 1649 1752
intro 1753
spec 487 1 641
mp 235 1755 641
mp 351 1756 641
imp 595 89
imp 235 1758
imp 1759 89
imp 1760 89
imp 308 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
spec 1764 1 641
spec 498 5 1283
mp 244 1768 641
= 0 5
spec 1306 5 1307
spec 892 5 897
mp 890 1772 899
mp 360 1773 641
mp 449 1771 1774
refl 5
law 1776
subst 563 5 0 641 1777
mp 1770 1775 1778
intro 1779
mp 496 1769 1780
mp 196 1781 1319
intro 1782
mp 1274 1280 1783
mp 370 1272 1784
mp 342 641 1342
intro 1786
mp 1268 1785 1787
mp 235 641 1788
spec 215 1 641
spec 214 5 1790
spec 510 1 641
spec 509 5 1792
mp 244 1793 641
mp 496 1794 1780
mp 209 1791 1795
mp 476 1796 641
mp 291 1789 1797
intro 1798
mp 514 701 1799
intro 1800
mp 517 1767 1801
intro 1802
intro 1803
mp 476 641 641
intro 1805
intro 1806
mp 478 641 1807
intro 1808
dne 1809
mp 476 1804 1810
intro 1811
mp 343 641 641
intro 1813
intro 1814
mp 478 641 1815
intro 1816
dne 1817
mp 343 1812 1818
intro 1819
mp 479 641 641
intro 1821
intro 1822
mp 481 641 1823
intro 1824
dne 1825
mp 479 1820 1826
intro 1827
mp 481 641 703
intro 1829
dne 1830
mp 244 1828 1831
intro 1832
mp 482 1833 641
mp 1766 641 1834
intro 1835
gen 1836
mp 484 1757 1837
intro 1838
dne 1839
intro 1840
intro 1841
gen 1842
mp 523 1754 1843
intro 1844
+ 153 1
= 1846 17
imp 1847 89
all 1848
imp 1849 89
= 118 153
imp 1851 89
all 1852
imp 1853 89
= 133 151
imp 1855 89
all 1856
imp 1857 89
= 152 5
imp 1859 89
all 1860
imp 1861 89
imp 1862 1475
imp 1858 1863
= 1452 17
imp 1865 89
all 1866
imp 1867 89
= 1452 5
imp 1869 89
all 1870
imp 1871 89
imp 113 1872
imp 1868 1873
all 1874
spec 130 17 641
spec 1875 70 1876
spec 1864 5 1877
= 133 1433
imp 1879 89
all 1880
imp 1881 89
imp 370 1882
spec 506 17 641
spec 1883 1 1884
mp 196 641 1319
intro 1886
mp 1274 1280 1887
mp 370 1885 1888
mp 1854 1878 1889
= 153 1
imp 1891 1862
spec 115 70 641
spec 1892 5 1893
mp 275 1894 641
mp 1850 1890 1895
intro 1896
* 17 0
mul0 17
law 1899
= 153 270
refl 70
law 1902
subst 1901 1 0 641 1903
subst 1891 1898 0 1900 1904
= 1 153
subst 1906 70 5 641 1903
subst 1325 70 0 1905 1907
mp 495 641 1908
intro 1909
mp 197 1897 1910
mp 122 641 1911
intro 1912
gen 1913
mp 277 641 1914
intro 1915
dne 1916
intro 1917
intro 1918
gen 1919
gen 1920
mp 511 1845 1921
intro 1922
* 17 51
+ 1924 1
= 1925 69
imp 1926 89
all 1927
imp 1928 89
= 25 1924
imp 1930 89
all 1931
imp 1932 89
* 117 51
= 118 1934
imp 1935 89
all 1936
imp 1937 89
+ 1934 1
= 1939 5
imp 1940 89
all 1941
imp 1942 89
imp 1943 126
imp 1938 1944
= 133 17
imp 1946 89
all 1947
imp 1948 89
imp 113 1475
imp 1949 1950
all 1951
* 5 51
spec 130 5 641
spec 1952 1953 1954
spec 1945 59 1955
= 5 1953
imp 1325 126
spec 115 5 641
spec 1958 1953 1959
= 1 1924
refl 1953
law 1962
subst 1961 1953 5 1334 1963
mp 1957 1960 1964
mp 1933 1956 1965
= 1939 153
imp 1967 89
all 1968
imp 1969 89
imp 370 1970
imp 1548 1971
= 152 1433
imp 1973 89
all 1974
imp 1975 89
imp 113 1976
imp 1552 1977
all 1978
spec 1466 5 1467
spec 1979 51 1980
spec 1972 1 1981
mp 1424 1982 1486
mp 370 1983 641
mp 1929 1966 1984
intro 1985
gen 1986
gen 1987
mp 507 1923 1988
intro 1989
spec 493 1 641
subst 244 5 0 641 641
mp 492 1991 1992
mp 196 641 1993
intro 1994
intro 1995
intro 1996
gen 1997
gen 1998
mp 500 1990 1999
intro 2000
spec 49 1 641
* 0 5
= 1 2003
refl 48
law 2005
subst 2004 48 5 641 2006
subst 1325 48 0 2002 2007
mp 495 641 2008
intro 2009
gen 2010
mp 491 641 2011
intro 2012
dne 2013
intro 2014
gen 2015
mp 494 2001 2016
intro 2017
imp 563 89
imp 2019 89
imp 343 2020
imp 2021 89
imp 2022 89
imp 308 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
spec 2026 1 641
mp 476 1813 641
intro 2030
mp 479 701 2031
intro 2032
mp 482 2029 2033
intro 2034
mp 2028 641 2035
intro 2036
dne 2037
intro 2038
intro 2039
gen 2040
mp 347 662 2041
intro 2042
mp 350 641 2043
intro 2044
dne 2045
intro 2046
intro 2047
gen 2048
mp 488 2018 2049
intro 2050
imp 541 595
imp 818 2052
spec 471 5 641
spec 2053 1 2054
mp 360 2055 641
mp 415 2056 641
intro 2057
gen 2058
intro 2059
gen 2060
mp 475 2051 2061
intro 2062
imp 126 89
imp 2064 595
spec 293 5 641
spec 2065 1 2066
= 174 17
imp 2068 89
all 2069
imp 2070 89
spec 186 5 641
= 525 17
imp 2073 89
all 2074
imp 2075 89
= 174 524
imp 2077 89
all 2078
imp 2079 89
= 534 1351
imp 2081 89
all 2082
imp 2083 89
imp 1402 992
imp 2084 2085
spec 1218 387 1219
spec 2086 5 2087
spec 467 5 641
mp 360 2089 641
mp 2080 2088 2090
= 525 387
imp 2092 89
all 2093
imp 2094 89
= 1352 524
imp 2096 89
all 2097
imp 2098 89
imp 1063 1402
imp 2099 2100
spec 1417 1079 1418
spec 2101 5 2102
= 1352 69
imp 2104 89
all 2105
imp 2106 89
imp 126 2107
imp 122 2108
spec 1466 1 1467
spec 160 5 2110
spec 2109 1 2111
mp 113 2112 641
mp 113 2113 641
mp 2095 2103 2114
mp 408 641 641
intro 2116
intro 2117
mp 414 641 2118
intro 2119
dne 2120
mp 408 2115 2121
mp 2076 2091 2122
mp 2071 2072 2123
intro 2124
mp 205 2067 2125
intro 2126
intro 2127
gen 2128
gen 2129
mp 472 2063 2130
intro 2131
* 51 5
s 2133
+ 2134 1
= 2135 387
imp 2136 89
all 2137
imp 2138 89
= 7 2134
imp 2140 89
all 2141
imp 2142 89
* 51 17
s 2144
= 174 2145
imp 2146 89
all 2147
imp 2148 89
+ 2145 1
= 2150 5
imp 2151 89
all 2152
imp 2153 89
imp 2154 191
imp 2149 2155
imp 113 992
imp 1131 2157
all 2158
s 55
spec 130 198 641
spec 2159 2160 2161
spec 2156 1079 2162
= 198 2160
= 6 1
imp 2165 191
spec 115 198 641
spec 2166 2160 2167
= 1 2134
= 2134 1
+ 1 51
spec 15 1 641
spec 14 51 2172
+ 5 51
= 1 2174
= 2174 1
+ 1 0
s 2177
+ 5 0
s 2179
= 2180 198
add0 1
law 2182
refl 2178
law 2184
subst 2181 2177 1 2183 2185
addS 1 0
law 2187
subst 2176 2178 198 2186 2188
refl 2171
law 2190
subst 2175 2171 198 2189 2191
= 2134 198
spec 56 1 641
refl 2160
law 2195
subst 2193 55 1 2194 2196
subst 2170 198 2171 2192 2197
subst 2170 2171 366 2173 2198
subst 2169 2160 366 2199 2196
subst 2165 2171 366 2173 2192
subst 2165 366 2160 2200 2201
mp 2164 2168 2202
mp 2143 2163 2203
= 2150 524
imp 2205 89
all 2206
imp 2207 89
imp 1063 2154
imp 2208 2209
* 51 117
s 2211
+ 2212 1
= 2213 17
imp 2214 89
all 2215
imp 2216 89
= 2213 5
imp 2218 89
all 2219
imp 2220 89
imp 113 2221
imp 2217 2222
all 2223
spec 130 2160 641
spec 2224 1079 2225
spec 2210 1079 2226
= 2150 69
imp 2228 89
all 2229
imp 2230 89
imp 113 2231
imp 449 2232
imp 360 2233
= 2150 153
imp 2235 89
all 2236
imp 2237 89
imp 113 2238
imp 449 2239
imp 818 2240
all 2241
all 2242
spec 461 51 641
spec 2243 1 2244
spec 2242 1 2245
spec 2234 1 2246
mp 235 2247 641
mp 370 2248 901
spec 97 1 641
mp 97 2249 2250
mp 2139 2227 2251
= 1079 1079
= 387 1
imp 2254 1063
spec 115 1079 641
spec 2255 1079 2256
refl 1079
law 2258
mp 2253 2257 2259
mp 400 2252 2260
mp 2139 2204 2261
intro 2262
gen 2263
mp 468 2132 2264
intro 2265
= 451 1726
imp 2267 89
all 2268
imp 2269 89
* 843 117
s 2271
+ 2272 1
* 1015 117
= 2273 2274
imp 2275 89
all 2276
imp 2277 89
+ 2274 1
= 2279 5
imp 2280 89
all 2281
imp 2282 89
= 2273 5
imp 2284 89
all 2285
imp 2286 89
imp 2283 2287
imp 2278 2288
* 1033 132
s 2290
+ 2291 1
= 2292 17
imp 2293 89
all 2294
imp 2295 89
= 2292 5
imp 2297 89
all 2298
imp 2299 89
imp 113 2300
imp 2296 2301
all 2302
* 416 5
s 153
spec 130 2305 641
spec 2303 2304 2306
spec 2289 70 2307
+ 151 51
+ 2309 1
= 2310 1726
imp 2311 89
all 2312
imp 2313 89
= 451 2309
imp 2315 89
all 2316
imp 2317 89
+ 2271 51
= 2273 2319
imp 2320 89
all 2321
imp 2322 89
+ 2319 1
= 2324 5
imp 2325 89
all 2326
imp 2327 89
imp 2328 2287
imp 2323 2329
+ 153 51
spec 2303 2331 2306
spec 2330 2304 2332
= 2305 2331
= 450 1
imp 2335 2287
spec 115 2305 641
spec 2336 2331 2337
* 5 117
+ 51 2339
= 1 2309
= 2309 1
+ 2339 51
* 17 132
+ 2344 1
+ 1 2344
= 2345 2346
spec 15 2339 641
spec 2347 51 2348
= 2309 2171
* 132 1
* 1 132
= 2351 2352
spec 66 117 641
spec 2353 5 2354
refl 2331
law 2356
subst 2350 153 2339 2355 2357
subst 2342 2343 2340 2349 2358
subst 2341 2331 2340 2359 2357
s 2339
+ 2344 51
= 1 2362
= 2362 1
+ 2339 0
s 2365
+ 2344 0
s 2367
= 2368 198
add0 2339
law 2370
refl 2366
law 2372
subst 2369 2365 2339 2371 2373
addS 2339 0
law 2375
subst 2364 2366 2361 2374 2376
refl 2343
law 2378
subst 2363 2343 2361 2377 2379
= 450 198
refl 2305
law 2382
subst 2381 153 2339 2355 2383
subst 2335 2361 2343 2380 2384
subst 2335 2343 2340 2349 2385
subst 2335 2340 2331 2360 2386
mp 2334 2338 2387
mp 2318 2333 2388
+ 151 17
+ 2390 1
= 2391 1726
imp 2392 89
all 2393
imp 2394 89
= 2310 2390
imp 2396 89
all 2397
imp 2398 89
+ 2271 117
= 2324 2400
imp 2401 89
all 2402
imp 2403 89
+ 2400 1
= 2405 5
imp 2406 89
all 2407
imp 2408 89
imp 2409 2328
imp 2404 2410
+ 2290 51
+ 2412 1
= 2413 17
imp 2414 89
all 2415
imp 2416 89
= 2413 5
imp 2418 89
all 2419
imp 2420 89
imp 113 2421
imp 2417 2422
all 2423
+ 153 5
spec 130 2331 641
spec 2424 2425 2426
spec 2411 2304 2427
= 152 151
imp 2429 89
all 2430
imp 2431 89
+ 2271 1
= 2433 2271
imp 2434 89
all 2435
imp 2436 89
+ 2271 5
= 2324 2438
imp 2439 89
all 2440
imp 2441 89
imp 370 2442
imp 2437 2443
+ 2290 1
= 2445 2290
imp 2446 89
all 2447
imp 2448 89
+ 2290 17
+ 2450 1
+ 2290 5
= 2451 2452
imp 2453 89
all 2454
imp 2455 89
imp 113 2456
imp 2449 2457
all 2458
v n7
* 2460 843
+ 2461 1
= 2462 117
imp 2463 89
all 2464
imp 2465 89
+ 2461 17
+ 2467 1
= 2468 140
imp 2469 89
all 2470
imp 2471 89
imp 113 2472
imp 2466 2473
all 2474
all 2475
spec 149 153 641
spec 2476 153 2477
spec 2459 51 2478
spec 2444 5 2479
spec 97 153 641
mp 2432 2480 2481
mp 449 2482 641
mp 2399 2428 2483
= 2425 2304
= 2390 1
imp 2486 2409
spec 115 2425 641
spec 2487 2304 2488
+ 5 2339
= 1 1726
= 1726 1
+ 51 117
* 2493 5
+ 51 132
* 2495 17
= 2496 1
+ 2133 153
+ 2144 151
= 2499 1
+ 5 153
+ 17 151
= 2502 25
refl 2501
law 2504
subst 2503 153 2339 2355 2505
+ 1 151
= 2499 2507
spec 56 5 641
refl 2498
law 2510
subst 2508 2133 5 2509 2511
subst 2500 2501 2490 2506 2512
* 2495 1
+ 55 2351
= 2514 2515
+ 51 5
* 2517 1
+ 55 59
= 2518 2519
all 2520
spec 80 51 641
spec 2521 117 2522
spec 2516 5 2523
subst 2497 2498 2490 2513 2524
= 1726 1290
= 440 1
+ 117 51
+ 1 132
= 133 2529
spec 15 117 641
spec 2530 51 2531
+ 132 51
= 1 2533
= 2533 1
+ 117 0
s 2536
+ 132 0
s 2538
= 2539 198
add0 117
law 2541
refl 2537
law 2543
subst 2540 2536 117 2542 2544
addS 117 0
law 2546
subst 2535 2537 416 2545 2547
refl 2528
law 2549
subst 2534 2528 416 2548 2550
subst 2527 2528 2493 2532 2551
refl 2304
law 2553
subst 2526 416 2493 2552 2554
subst 2492 2494 2490 2525 2555
subst 2491 2304 2490 2556 2554
+ 2339 5
spec 2347 5 2348
= 2390 42
refl 2425
law 2561
subst 2560 153 2339 2355 2562
subst 2486 2558 2490 2559 2563
subst 2486 2490 2304 2557 2564
mp 2485 2489 2565
mp 2395 2484 2566
mp 2314 2389 2567
mp 2270 2308 2568
= 1016 132
imp 2570 89
all 2571
imp 2572 89
= 2279 1433
imp 2574 89
all 2575
imp 2576 89
imp 126 2577
imp 2573 2578
= 1035 843
imp 2580 89
all 2581
imp 2582 89
= 1115 1444
imp 2584 89
all 2585
imp 2586 89
imp 113 2587
imp 2583 2588
all 2589
s 2460
+ 2591 1
= 2592 117
imp 2593 89
all 2594
imp 2595 89
* 2591 17
+ 2597 1
= 2598 153
imp 2599 89
all 2600
imp 2601 89
imp 113 2602
imp 2596 2603
all 2604
all 2605
spec 162 416 641
spec 2606 17 2607
spec 2590 5 2608
spec 2579 1 2609
mp 445 2610 641
mp 113 2611 641
mp 1731 2569 2612
intro 2613
intro 2614
intro 2615
gen 2616
gen 2617
gen 2618
gen 2619
mp 462 2266 2620
intro 2621
= 396 173
imp 2623 89
all 2624
imp 2625 89
s 173
+ 2627 1
= 2628 390
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2626 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 438 2638
all 2639
= 396 0
imp 2641 89
all 2642
imp 2643 89
= 366 390
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2644 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
ind 438
spec 2652 0 641
mp 386 2656 641
intro 2657
mp 2654 2655 2658
= 396 440
imp 2660 89
all 2661
imp 2662 89
s 440
+ 2664 1
= 2665 390
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 541 2675
spec 434 5 641
spec 2676 1 2677
mp 415 2678 641
mp 432 641 2679
intro 2680
gen 2681
mp 437 641 2682
intro 2683
dne 2684
intro 2685
gen 2686
mp 2640 2659 2687
mp 439 2622 2688
intro 2689
= 1657 173
imp 2691 89
all 2692
imp 2693 89
s 6
* 2695 2695
= 2628 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2694 2701
imp 2702 89
spec 430 198 641
* 2627 2627
= 7 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 1670 2710
imp 2711 89
= 8 1047
imp 2713 89
all 2714
imp 2715 89
= 390 1
imp 2716 2717
imp 1670 2718
spec 219 1673 641
spec 2719 6 2720
= 422 5
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
= 8 416
imp 2727 89
all 2728
imp 2729 89
imp 2726 2730
spec 297 6 641
spec 2731 1673 2732
mp 2633 2733 641
mp 2694 2721 2734
mp 412 641 641
intro 2736
intro 2737
mp 414 641 2738
intro 2739
dne 2740
mp 412 2735 2741
spec 403 198 641
subst 2712 1673 6 2742 2743
mp 2703 2704 2744
intro 2745
mp 432 641 2746
intro 2747
spec 430 1 641
= 25 173
imp 2750 89
all 2751
imp 2752 89
imp 126 1063
imp 529 2754
= 1352 17
imp 2756 89
all 2757
imp 2758 89
imp 113 1402
imp 2759 2760
all 2761
spec 130 1079 641
spec 2762 5 2763
spec 2755 6 2764
mp 408 2765 2121
spec 107 5 641
mp 2753 2766 2767
mp 2626 641 2768
mp 2632 2769 641
intro 2770
mp 2635 2749 2771
intro 2772
mp 432 641 2773
intro 2774
mp 2633 2748 2775
intro 2776
dne 2777
intro 2778
gen 2779
gen 2780
mp 435 2690 2781
intro 2782
spec 97 1079 641
mp 400 641 2784
spec 394 1 641
mp 394 2785 2786
intro 2787
gen 2788
mp 404 2783 2789
intro 2790
s 1079
+ 1 1
+ 2792 2793
= 2794 1673
spec 392 2793 641
+ 5 5
+ 388 2797
= 2798 1
+ 1 1079
+ 1 2800
+ 51 2801
= 1 390
* 366 366
* 2517 2517
= 2805 1
+ 366 2800
+ 2517 1
+ 51 8
= 2808 2809
all 2810
spec 23 51 641
spec 2811 1 2812
spec 2810 2800 2813
* 51 366
* 1 366
+ 2815 2816
* 51 2517
* 5 2517
+ 2818 2819
= 2820 1
+ 366 2816
+ 2517 2819
= 2823 2808
= 2819 1
+ 52 1079
+ 1953 387
+ 1 387
= 2827 2828
spec 53 1 641
refl 2826
law 2831
subst 2829 52 1 2830 2832
* 5 366
+ 1953 59
= 2834 2835
spec 74 1 641
spec 73 51 2837
spec 2836 1 2838
subst 2825 2826 2800 2833 2839
refl 2822
law 2841
subst 2824 2816 2800 2840 2842
+ 1 2819
= 2820 2844
= 2818 1
+ 379 55
+ 379 2133
= 2848 1
+ 51 55
+ 51 2133
= 2851 366
refl 2850
law 2853
subst 2852 55 1 2194 2854
+ 1 2133
= 2848 2856
spec 56 51 641
refl 2847
law 2859
subst 2857 379 51 2858 2860
subst 2849 2850 366 2855 2861
= 2815 2847
* 51 8
+ 2133 55
= 2864 2865
all 2866
spec 74 51 641
spec 2867 51 2868
spec 2863 1 2869
subst 2846 2847 366 2862 2870
refl 2817
law 2872
subst 2845 2815 366 2871 2873
subst 2821 2822 2807 2843 2874
spec 2521 1 2522
spec 2520 366 2876
subst 2806 2817 2807 2875 2877
subst 2806 2807 2802 2814 2878
* 366 198
* 2517 6
= 2881 2518
refl 2880
law 2883
subst 2882 198 366 2201 2884
* 1 6
= 390 2886
refl 1673
law 2888
subst 2887 198 366 2201 2889
subst 2717 2880 2804 2885 2890
subst 2717 2804 2802 2879 2891
subst 2803 1673 2802 2892 2889
+ 51 1079
+ 2894 2793
+ 51 387
+ 2896 2797
= 2897 1
+ 1079 2793
+ 51 2899
+ 387 2797
+ 51 2901
= 2902 366
= 2901 1
+ 1079 1
+ 1 2905
+ 387 5
+ 5 2907
= 2908 8
= 396 2828
spec 15 1079 641
spec 2910 1 2911
refl 2906
law 2913
subst 2909 2905 2800 2912 2914
+ 387 8
+ 5 396
= 2916 2917
+ 524 8
+ 5 525
= 2919 2920
all 2921
spec 34 1079 641
spec 2922 1 2923
spec 2918 1 2924
subst 2904 2906 2801 2915 2925
refl 2900
law 2927
subst 2903 2899 2801 2926 2928
+ 2896 1
+ 51 396
= 2930 2931
spec 2811 1079 2812
spec 2932 2793 2933
subst 2898 2900 2802 2929 2934
+ 1 2797
= 2798 2936
= 388 1
+ 1079 51
spec 2910 51 2911
+ 387 51
= 1 2941
= 2941 1
+ 1079 0
s 2944
+ 387 0
s 2946
= 2947 198
add0 1079
law 2949
refl 2945
law 2951
subst 2948 2944 1079 2950 2952
addS 1079 0
law 2954
subst 2943 2945 2792 2953 2955
refl 2939
law 2957
subst 2942 2939 2792 2956 2958
subst 2938 2939 2894 2940 2959
refl 2794
law 2961
subst 2937 2792 2894 2960 2962
subst 2799 2895 2802 2935 2963
subst 2799 2802 1673 2893 2964
mp 2795 2796 2965
intro 2966
gen 2967
mp 395 2791 2968
intro 2969
+ 373 0
= 2971 0
spec 376 0 641
= 2971 1
+ 0 0
add0 0
law 2976
= 2971 2177
mul0 0
law 2979
refl 2971
law 2981
subst 2978 373 0 2980 2982
subst 2974 2975 0 2977 2983
mp 2972 2973 2984
intro 2985
mp 378 641 2986
+ 51 0
= 2988 379
spec 381 0 641
= 2988 1
= 1 379
refl 379
law 2993
subst 2992 379 51 2858 2994
add0 51
law 2996
subst 2991 51 379 2995 2997
mp 2989 2990 2998
intro 2999
mp 383 2987 3000
intro 3001
mp 386 2970 3002
intro 3003
spec 203 1 641
spec 1306 1 1307
mp 370 3006 641
subst 344 1 0 641 1332
mp 1273 3007 3008
intro 3009
mp 197 3005 3010
intro 3011
gen 3012
mp 372 3004 3013
intro 3014
= 17 51
imp 3016 89
imp 1326 351
imp 3017 3018
imp 282 3019
spec 355 5 641
spec 3020 1 3021
mp 278 3022 641
= 51 5
imp 235 1268
spec 194 51 641
spec 3025 5 3026
mp 360 3027 641
subst 563 5 51 641 1777
mp 3024 3028 3029
intro 3030
mp 341 3023 3031
spec 1327 1 1328
mp 191 3033 641
mp 192 3032 3034
intro 3035
intro 3036
intro 3037
gen 3038
gen 3039
mp 365 3015 3040
intro 3041
mp 347 641 641
intro 3043
intro 3044
mp 349 641 3045
intro 3046
dne 3047
spec 346 5 3048
mp 278 3049 641
mp 341 3050 641
mp 109 641 3051
intro 3052
intro 3053
intro 3054
intro 3055
gen 3056
gen 3057
mp 356 3042 3058
intro 3059
imp 304 89
= 1 314
imp 3062 89
= 225 117
imp 3064 89
all 3065
imp 3066 89
imp 278 229
imp 324 3068
all 3069
spec 286 224 641
spec 3070 1 3071
spec 3069 17 3072
* 224 6
= 3074 1
spec 227 6 641
* 224 173
= 3077 1
s 314
+ 326 1
= 3080 5
imp 3081 89
all 3082
imp 3083 89
= 8 326
imp 3085 89
all 3086
imp 3087 89
spec 219 1 641
spec 218 3079 3089
spec 222 1 641
spec 221 3079 3091
mp 331 3092 641
mp 3088 3090 3093
= 314 1
imp 3095 89
+ 300 1
= 3097 5
imp 3098 89
all 3099
imp 3100 89
* 224 117
+ 3102 51
+ 3103 1
= 3104 5
imp 3105 89
all 3106
imp 3107 89
= 300 1
imp 3109 89
s 3103
+ 3111 1
= 3112 5
imp 3113 89
all 3114
imp 3115 89
imp 3110 3116
imp 3108 3117
spec 215 314 641
spec 3118 1 3119
spec 296 314 1650
mp 3061 3121 641
mp 3101 3120 3122
= 1 300
refl 314
law 3125
subst 3124 314 1 641 3126
mp 3062 641 3127
intro 3128
mp 3096 3123 3129
mp 3084 3094 3130
subst 344 1 3079 3131 1332
+ 51 2797
+ 51 3133
= 1 326
= 326 1
+ 3133 51
+ 17 17
+ 51 3138
+ 3139 51
= 3140 1
+ 2797 51
+ 51 3142
+ 3138 51
+ 51 3144
= 3145 366
= 3144 1
+ 5 2517
+ 17 366
+ 51 25
= 3149 3150
+ 117 8
+ 5 118
= 3152 3153
all 3154
spec 34 5 641
spec 3155 51 3156
spec 3151 5 3157
+ 5 2174
+ 17 51
+ 17 3160
= 3161 25
= 25 42
spec 15 5 641
spec 3163 51 3164
refl 3159
law 3166
subst 3162 2174 2517 3165 3167
+ 3138 1
+ 17 25
= 3169 3170
= 164 3152
all 3172
spec 23 5 641
spec 3173 5 3174
spec 3171 51 3175
subst 3147 3159 3148 3168 3176
subst 3147 3148 3133 3158 3177
refl 3143
law 3179
subst 3146 3142 3133 3178 3180
+ 3139 1
+ 51 3169
= 3182 3183
spec 2811 2797 2812
spec 3184 51 3185
subst 3141 3143 3134 3181 3186
s 3133
= 1 3140
+ 3133 0
s 3190
+ 3139 0
s 3192
= 3193 198
add0 3133
law 3195
refl 3191
law 3197
subst 3194 3190 3133 3196 3198
addS 3133 0
law 3200
subst 3141 3191 3188 3199 3201
refl 3137
law 3203
subst 3189 3137 3188 3202 3204
= 326 198
= 300 2171
= 299 1
+ 51 51
* 3209 5
* 3209 17
= 3211 1
+ 2133 2133
+ 2144 2144
= 3214 1
+ 5 2133
+ 17 2144
= 3217 25
refl 3216
law 3219
subst 3218 2133 5 2509 3220
+ 1 2144
= 3214 3222
refl 3213
law 3224
subst 3223 2133 5 2509 3225
subst 3215 3216 2797 3221 3226
* 3209 1
+ 55 55
= 3228 3229
spec 2521 51 2522
spec 3230 5 3231
subst 3212 3213 2797 3227 3232
= 299 1290
= 1 3209
= 3209 1
s 2988
= 3237 198
refl 3237
law 3239
subst 3238 2988 51 2997 3240
addS 51 0
law 3242
subst 3236 3237 224 3241 3243
refl 3209
law 3245
subst 3235 3209 224 3244 3246
refl 313
law 3248
subst 3234 224 3209 3247 3249
subst 3208 3210 2797 3233 3250
subst 3207 313 2797 3251 3126
subst 3109 3142 3133 3178 3252
refl 3079
law 3254
subst 3206 314 3133 3253 3255
subst 3136 3188 3137 3205 3256
subst 3136 3137 3134 3187 3257
subst 3135 3079 3134 3258 3255
* 3209 2517
+ 51 17
* 3209 3261
= 3262 1
+ 2517 2517
+ 3261 3261
= 3265 1
+ 51 3148
+ 17 3261
+ 51 3268
= 3269 366
refl 3267
law 3271
subst 3270 3148 3133 3158 3272
+ 3261 1
= 3274 3150
spec 2811 5 2812
spec 3275 2517 3276
subst 3266 3267 3134 3273 3277
+ 2818 2818
* 51 3261
+ 3280 3280
= 3281 1
+ 2517 2818
+ 3261 3280
= 3284 3274
= 3280 1
+ 379 2144
= 3287 1
+ 51 2144
= 3289 366
refl 2851
law 3291
subst 3290 2133 5 2509 3292
= 3287 3222
refl 2848
law 3295
subst 3294 379 51 2858 3296
subst 3288 2851 2517 3293 3297
spec 2863 5 2869
subst 3286 2848 2517 3298 3299
refl 3283
law 3301
subst 3285 2818 2517 3300 3302
+ 1 3280
= 3281 3304
refl 3279
law 3306
subst 3305 2818 2517 3300 3307
subst 3282 3283 3264 3303 3308
spec 3230 2517 3231
subst 3263 3279 3264 3309 3310
subst 3263 3264 3134 3278 3311
* 3209 6
* 3209 173
= 3314 3228
= 173 1
= 1 3160
= 3160 1
+ 17 0
s 3319
= 3320 198
add0 5
law 3322
refl 2180
law 3324
subst 3321 2179 5 3323 3325
addS 5 0
law 3327
subst 3318 2180 6 3326 3328
refl 2174
law 3330
subst 3317 2174 6 3329 3331
subst 3316 2174 2517 3165 3332
refl 3313
law 3334
subst 3315 6 2517 3333 3335
* 1 173
= 3077 3337
refl 3074
law 3339
subst 3338 224 3209 3247 3340
subst 3078 3313 3260 3336 3341
subst 3078 3260 3134 3312 3342
subst 3078 3134 3079 3259 3343
subst 3078 3079 1 3132 3344
mp 3075 3076 3345
intro 3346
mp 229 3073 3347
mp 308 3348 641
mp 3067 641 3349
intro 3350
mp 309 641 3351
intro 3352
subst 344 1 314 641 1332
subst 667 314 1 3354 641
mp 309 641 3355
intro 3356
mp 3063 3353 3357
intro 3358
dne 3359
mp 309 641 3360
intro 3361
= 7 3103
imp 3363 89
all 3364
imp 3365 89
imp 3366 667
imp 235 3367
spec 3368 1 641
mp 235 3369 641
mp 304 3370 641
mp 309 641 3371
intro 3372
mp 3061 3362 3373
intro 3374
dne 3375
intro 3376
intro 3377
gen 3378
intro 3379
intro 3380
intro 3381
gen 3382
gen 3383
mp 339 3060 3384
intro 3385
imp 209 89
spec 293 1 641
spec 292 5 3388
mp 3387 3389 641
mp 191 641 3390
intro 3391
dne 3392
intro 3393
gen 3394
gen 3395
mp 298 3386 3396
intro 3397
imp 2064 984
spec 211 5 641
spec 3399 1 3400
mp 205 3401 641
mp 209 1791 3402
spec 1958 1 1959
subst 344 1 5 641 1332
mp 109 3404 3405
mp 113 641 3406
intro 3407
mp 476 3403 3408
intro 3409
gen 3410
gen 3411
mp 294 3398 3412
intro 3413
= 2351 17
imp 3415 89
all 3416
imp 3417 89
* 843 1
= 3419 117
imp 3420 89
all 3421
imp 3422 89
* 132 59
= 3424 17
spec 3421 59 641
* 843 69
= 3427 1
* 1433 1
* 1457 5
= 3430 1
= 3430 64
refl 3429
law 3433
subst 3432 1433 117 641 3434
subst 3431 270 17 641 3435
= 1 3430
* 1457 1
* 843 70
= 3438 3439
* 1033 5
* 3441 1
* 1033 59
= 3442 3443
all 3444
spec 86 132 641
spec 3445 5 3446
spec 3440 1 3447
subst 3437 3429 3424 3448 3434
subst 3428 3429 17 3436 3449
mp 3425 3426 3450
intro 3451
mp 3423 641 3452
intro 3453
gen 3454
mp 273 641 3455
intro 3456
dne 3457
mp 3418 641 3458
intro 3459
gen 3460
mp 273 641 3461
intro 3462
dne 3463
intro 3464
intro 3465
gen 3466
gen 3467
gen 3468
mp 287 3414 3469
intro 3470
spec 97 224 641
mp 254 641 3472
mp 229 641 641
spec 186 1 641
= 174 224
imp 3476 89
all 3477
imp 3478 89
imp 235 191
imp 3479 3480
spec 2159 224 2161
spec 3481 1 3482
mp 258 3483 641
mp 235 3484 641
mp 185 3475 3485
intro 3486
dne 3487
intro 3488
intro 3489
gen 3490
mp 261 3474 3491
intro 3492
mp 264 3473 3493
intro 3494
intro 3495
gen 3496
mp 269 3471 3497
intro 3498
= 8 224
imp 3500 89
all 3501
imp 3502 89
spec 218 224 3089
spec 221 224 3091
mp 240 3505 641
mp 3503 3504 3506
mp 235 3507 641
subst 344 1 224 3508 1332
subst 309 224 1 3509 641
intro 3510
intro 3511
gen 3512
intro 3513
gen 3514
mp 250 3499 3515
intro 3516
+ 3160 1
= 3518 2174
imp 3519 89
all 3520
imp 3521 89
+ 132 5
+ 3523 1
= 3524 18
imp 3525 89
all 3526
imp 3527 89
imp 3528 1949
all 3529
spec 171 5 641
spec 3530 1 3531
spec 169 51 3532
= 174 2174
imp 3534 89
all 3535
imp 3536 89
= 3518 173
imp 3538 89
all 3539
imp 3540 89
+ 2528 1
= 3542 416
imp 3543 89
all 3544
imp 3545 89
= 3542 5
imp 3547 89
all 3548
imp 3549 89
imp 992 3550
imp 3546 3551
+ 2533 1
= 3553 17
imp 3554 89
all 3555
imp 3556 89
= 3553 5
imp 3558 89
all 3559
imp 3560 89
imp 113 3561
imp 3557 3562
all 3563
spec 130 2174 641
spec 3564 6 3565
spec 3552 2171 3566
= 2174 6
imp 3318 3550
spec 115 2174 641
spec 3569 6 3570
= 1 173
refl 6
law 3573
subst 3572 6 2517 3333 3574
subst 3318 2517 6 3575 3165
mp 3568 3571 3576
mp 3541 3567 3577
= 7 2174
imp 3579 89
all 3580
imp 3581 89
spec 1215 2171 1220
mp 178 3583 641
= 198 2171
spec 2166 2171 2167
subst 2175 2171 366 2173 2191
subst 2165 366 2171 3587 2201
mp 3585 3586 3588
mp 3582 3584 3589
mp 3537 3578 3590
mp 3522 3533 3591
intro 3592
gen 3593
gen 3594
mp 223 3517 3595
intro 3596
spec 1218 1 1219
spec 2158 5 3598
imp 1326 992
imp 126 3600
spec 215 5 641
spec 3601 1 3602
mp 113 3603 641
mp 192 3604 641
mp 191 3599 3605
mp 209 3606 641
mp 2071 2072 3607
intro 3608
dne 3609
intro 3610
intro 3611
gen 3612
gen 3613
mp 220 3597 3614
intro 3615
mp 197 3005 641
spec 443 1 641
+ 440 5
= 3619 1
= 1 138
refl 140
law 3622
subst 3621 140 17 641 3623
subst 819 17 140 3624 930
= 3619 133
subst 563 5 198 641 1777
+ 1 117
+ 51 3628
+ 117 198
+ 132 6
= 1 3631
= 3631 1
+ 117 366
+ 132 2517
= 3635 1
+ 51 118
+ 51 3523
= 3638 366
spec 2530 1 2531
refl 3637
law 3641
subst 3639 118 3628 3640 3642
+ 132 366
+ 51 133
= 3644 3645
+ 843 8
+ 5 1452
= 3647 3648
all 3649
spec 34 117 641
spec 3650 51 3651
spec 3646 1 3652
subst 3636 3637 3629 3643 3653
= 3631 133
refl 3630
law 3656
subst 3655 198 366 2201 3657
subst 3633 3634 3629 3654 3658
subst 3632 3630 3629 3659 3657
+ 2493 1
+ 2495 5
= 3662 1
+ 2495 1
= 3664 3645
spec 2811 117 2812
spec 3665 1 3666
subst 3663 3637 3629 3643 3667
= 3619 13
refl 534
law 3670
subst 3669 416 2493 2552 3671
subst 3620 3661 3629 3668 3672
subst 3620 3629 3630 3660 3673
subst 3626 198 5 3627 3674
subst 3620 140 17 3625 3675
mp 1128 3618 3676
intro 3677
mp 445 641 3678
intro 3679
gen 3680
mp 201 3617 3681
intro 3682
dne 3683
mp 1131 641 3684
intro 3685
= 117 1
= 117 118
= 1 2536
add0 17
law 3690
refl 3319
law 3692
subst 3689 3319 17 3691 3693
subst 3688 0 1 3008 3694
subst 3687 25 5 641 3695
mp 37 641 3696
intro 3697
dne 3698
mp 1131 641 3699
intro 3700
mp 197 3686 3701
intro 3702
dne 3703
mp 1131 641 3704
intro 3705
gen 3706
mp 112 641 3707
intro 3708
dne 3709
intro 3710
intro 3711
gen 3712
gen 3713
mp 216 3616 3714
intro 3715
= 8 173
imp 3717 89
all 3718
imp 3719 89
imp 295 3720
all 3721
imp 211 3722
all 3723
imp 102 89
= 8 0
imp 3726 89
all 3727
imp 3728 89
imp 3725 3729
all 3730
ind 211
mp 102 641 1279
intro 3733
dne 3734
intro 3735
gen 3736
mp 3731 3732 3737
= 25 416
imp 3739 89
all 3740
imp 3741 89
= 8 440
imp 3743 89
all 3744
imp 3745 89
spec 179 17 932
spec 1481 1 641
= 441 6
imp 3749 89
all 3750
imp 3751 89
imp 1475 3752
spec 180 17 641
spec 3753 1 3754
mp 126 3755 641
subst 1090 198 5 3627 3756
mp 1131 641 3757
intro 3758
mp 2064 3748 3759
mp 984 3747 3760
subst 3746 198 5 3627 3761
mp 3742 641 3762
intro 3763
gen 3764
mp 201 3617 3765
intro 3766
dne 3767
mp 3720 641 3768
intro 3769
spec 102 6 641
subst 2730 0 1 3008 3771
mp 3720 641 3772
intro 3773
mp 197 3770 3774
intro 3775
dne 3776
intro 3777
gen 3778
intro 3779
gen 3780
mp 3724 3738 3781
mp 212 3716 3782
intro 3783
= 198 0
imp 3785 89
= 6 198
imp 3787 89
all 3788
imp 3789 89
imp 3786 3790
imp 203 3791
all 3792
= 0 0
imp 3794 89
= 0 198
imp 3796 89
all 3797
imp 3798 89
imp 3795 3799
ind 203
mp 3794 641 1318
intro 3802
dne 3803
intro 3804
mp 3800 3801 3805
= 198 198
spec 3788 1 641
refl 198
law 3809
mp 3807 3808 3810
intro 3811
intro 3812
intro 3813
gen 3814
mp 3793 3806 3815
mp 204 3784 3816
intro 3817
mp 191 3599 641
spec 115 1 641
spec 114 5 3820
subst 563 5 1 641 1777
mp 344 3821 3822
mp 209 3819 3823
mp 2071 2072 3824
intro 3825
intro 3826
gen 3827
gen 3828
mp 195 3818 3829
intro 3830
nz 1
law 3832
+ 5 198
= 3834 2179
+ 1 6
= 3836 2177
= 6 0
imp 3837 3838
+ 1 173
= 3840 13
= 173 5
imp 3841 3842
all 3843
spec 46 198 641
spec 3844 0 3845
spec 3839 5 3846
+ 17 6
= 3848 1
+ 173 5
= 3850 1
= 1 3319
refl 2179
law 3853
subst 3852 2179 5 3323 3854
subst 3851 5 2179 3855 641
+ 51 13
= 1 3850
+ 3261 5
= 3859 1
+ 51 18
= 3861 366
spec 3163 1 3164
refl 2809
law 3864
subst 3862 8 13 3863 3865
spec 3275 1 3276
subst 3860 2809 3857 3866 3867
= 3850 13
refl 7
law 3870
subst 3869 6 2517 3333 3871
subst 3851 2808 3857 3868 3872
subst 3858 7 3857 3873 3871
+ 5 366
+ 17 2517
= 3876 1
spec 3151 1 3157
subst 3877 2809 3857 3866 3878
= 3848 25
refl 3834
law 3881
subst 3880 198 366 2201 3882
subst 3849 3875 3857 3879 3883
subst 3849 3857 7 3874 3884
subst 3849 7 2179 3856 3885
mp 3835 3847 3886
mp 3785 3833 3887
mp 89 641 3888
intro 3889
gen 3890
mp 184 641 3891
intro 3892
dne 3893
intro 3894
gen 3895
mp 187 3831 3896
intro 3897
spec 1211 1 641
+ 416 5
= 3900 198
= 1 140
refl 25
law 3903
subst 3902 25 5 641 3904
subst 563 5 25 3905 1777
= 3900 1
+ 51 42
s 25
s 140
= 1 3910
= 3910 1
+ 42 51
+ 5 117
+ 3914 51
= 3915 1
+ 1 3261
= 3875 2809
spec 34 1 641
spec 33 51 3919
spec 3918 17 3920
+ 1 3160
+ 5 2528
= 3923 8
= 118 3628
spec 15 17 641
spec 3925 51 3926
refl 3922
law 3928
subst 3924 3160 3261 3927 3929
+ 3914 1
= 3931 3153
spec 23 1 641
spec 22 17 3933
spec 3932 51 3934
subst 3916 3922 3917 3930 3935
subst 3916 3917 3908 3921 3936
s 42
= 1 3915
+ 42 0
s 3940
+ 3914 0
s 3942
= 3943 198
add0 42
law 3945
refl 3941
law 3947
subst 3944 3940 42 3946 3948
addS 42 0
law 3950
subst 3916 3941 3938 3949 3951
refl 3913
law 3953
subst 3939 3913 3938 3952 3954
= 3910 198
spec 3925 1 3926
refl 3909
law 3958
subst 3956 25 42 3957 3959
subst 3912 3938 3913 3955 3960
subst 3912 3913 3908 3937 3961
subst 3911 3909 3908 3962 3959
+ 2493 5
= 3964 1
+ 51 140
= 3966 366
refl 3150
law 3968
subst 3967 25 42 3957 3969
= 3661 3637
spec 2811 17 2812
spec 3971 1 3972
subst 3965 3150 3908 3970 3973
= 3900 13
= 416 1
= 1 2528
= 2528 1
= 2537 198
refl 3320
law 3980
subst 3979 3319 17 3691 3981
addS 17 0
law 3983
subst 3978 3320 173 3982 3984
refl 3160
law 3986
subst 3977 3160 173 3985 3987
subst 3976 3160 3261 3927 3988
refl 174
law 3990
subst 3975 173 3261 3989 3991
subst 3907 3274 3908 3974 3992
subst 3907 3908 3909 3963 3993
subst 3901 25 5 3906 3994
mp 175 3899 3995
intro 3996
mp 1213 641 3997
intro 3998
gen 3999
mp 112 641 4000
intro 4001
dne 4002
intro 4003
gen 4004
gen 4005
mp 181 3898 4006
intro 4007
spec 135 1 641
+ 118 5
= 4010 18
= 3524 118
= 3523 117
imp 4012 4013
+ 843 17
+ 4015 1
= 4016 8
= 4015 5
imp 4017 4018
all 4019
spec 40 118 641
spec 4020 17 4021
spec 4014 5 4022
+ 3523 17
= 4024 1
+ 1 3914
+ 138 5
= 1 4027
= 4027 1
+ 17 132
+ 4030 5
= 4031 1
+ 5 3628
spec 3155 1 3156
spec 32 117 4034
+ 17 3523
= 4036 25
refl 3153
law 4038
subst 4037 118 3628 3640 4039
+ 4030 1
+ 17 133
= 4041 4042
spec 3173 117 3174
spec 4043 1 4044
subst 4032 3153 4033 4040 4045
subst 4032 4033 4026 4035 4046
= 4027 13
spec 2530 5 2531
refl 164
law 4050
subst 4048 140 3914 4049 4051
subst 4029 3931 4026 4047 4052
subst 4028 164 4026 4053 4051
+ 3628 5
+ 5 132
+ 4056 17
= 4057 1
+ 1 140
+ 5 138
= 4060 8
refl 4059
law 4062
subst 4061 140 3914 4049 4063
+ 4056 1
+ 5 133
= 4065 4066
spec 22 117 3933
spec 4067 5 4068
subst 4058 4059 4026 4064 4069
= 4024 42
refl 4010
law 4072
subst 4071 118 3628 3640 4073
subst 4025 4055 4026 4070 4074
subst 4025 4026 164 4054 4075
subst 4025 164 18 641 4076
mp 4011 4023 4077
mp 119 4009 4078
intro 4079
mp 137 641 4080
intro 4081
gen 4082
mp 167 641 4083
intro 4084
dne 4085
intro 4086
gen 4087
gen 4088
gen 4089
mp 172 4008 4090
intro 4091
= 2433 151
imp 4093 89
all 4094
imp 4095 89
= 2445 2271
imp 4097 89
all 4098
imp 4099 89
+ 2339 2351
+ 2271 4101
= 4102 151
spec 4098 4101 641
+ 2344 64
+ 2290 4105
* 1 117
= 4106 4107
+ 843 5
= 1 843
+ 1033 17
= 1 4111
refl 4109
law 4113
subst 4112 4109 132 641 4114
refl 132
law 4116
subst 4110 132 4109 4115 4117
* 4111 5
+ 2344 4119
+ 2290 4120
* 4111 1
= 4121 4122
= 1 3523
refl 118
law 4125
subst 4124 118 17 641 4126
subst 819 17 118 4127 930
= 4121 1
* 1 843
* 117 843
+ 2339 4131
+ 4130 4132
+ 64 4133
* 4109 118
* 4111 3523
= 1 4136
= 4136 1
+ 5 843
* 4139 3628
+ 17 1033
* 4141 4056
= 4142 1
+ 64 2339
+ 4130 4131
+ 4144 4145
+ 1287 2344
* 5 1033
* 132 1033
+ 4148 4149
+ 4147 4150
= 4151 1
+ 2339 4145
+ 64 4153
+ 2344 4150
+ 1287 4155
+ 1287 1
= 4156 4157
+ 4148 1
+ 2344 4159
+ 4148 2345
= 4160 4161
+ 4131 8
+ 4131 1
+ 5 4164
= 4163 4165
all 4166
spec 34 2339 641
spec 4167 4130 4168
spec 4162 4131 4169
refl 4154
law 4171
subst 4158 4153 4133 4170 4172
+ 4147 1
+ 1287 2345
= 4174 4175
* 17 117
+ 4177 5
+ 4178 1
+ 4177 8
= 4179 4180
all 4181
spec 23 64 641
spec 4182 2339 4183
spec 4176 4145 4184
subst 4152 4154 4134 4173 4185
* 5 3628
* 843 3628
+ 4187 4188
* 17 4056
* 1033 4056
+ 4190 4191
= 4192 1
+ 4144 4188
+ 4147 4191
= 4195 4174
= 4191 1
+ 3419 2271
+ 3441 2290
= 4199 1
+ 4130 2271
+ 4148 2290
= 4202 4159
* 1033 1
* 1 1033
= 4204 4205
spec 66 843 641
spec 4206 117 4207
refl 4201
law 4209
subst 4203 2271 4131 4208 4210
+ 1 2290
= 4199 4212
spec 4206 1 4207
refl 4198
law 4215
subst 4213 3419 4130 4214 4216
subst 4200 4201 4145 4211 4217
* 1033 8
+ 3441 4204
= 4219 4220
* 2460 8
* 2460 5
* 2460 1
+ 4223 4224
= 4222 4225
all 4226
spec 74 843 641
spec 4227 1 4228
spec 4221 117 4229
subst 4197 4198 4145 4218 4230
refl 4194
law 4232
subst 4196 4188 4145 4231 4233
+ 1 4191
= 4192 4235
= 4190 1
+ 59 2339
+ 69 2344
= 4239 2346
refl 4238
law 4241
subst 4240 59 64 1293 4242
* 117 8
+ 153 270
= 4244 4245
all 4246
spec 74 5 641
spec 4247 1 4248
spec 72 117 4249
subst 4237 4238 4144 4243 4250
refl 4189
law 4252
subst 4236 4187 4144 4251 4253
subst 4193 4194 4146 4234 4254
* 4141 1
+ 70 4204
= 4256 4257
* 140 1
+ 270 59
= 4259 4260
all 4261
spec 80 5 641
spec 4262 843 4263
spec 4258 3628 4264
subst 4143 4189 4146 4255 4265
subst 4143 4146 4134 4186 4266
* 4139 118
* 4141 3523
= 4269 4256
refl 4268
law 4271
subst 4270 118 3628 3640 4272
* 1 3523
= 4136 4274
+ 1 1033
= 1570 4276
spec 15 843 641
spec 4277 5 4278
refl 4135
law 4280
subst 4275 4109 4139 4279 4281
subst 4138 4268 4140 4273 4282
subst 4138 4140 4134 4267 4283
subst 4137 4135 4134 4284 4281
+ 4130 2339
+ 64 4286
+ 4131 4287
+ 4148 2344
+ 1287 4289
+ 4149 4290
= 4291 1
+ 4131 4286
+ 64 4293
+ 4149 4289
+ 1287 4295
= 4296 4157
= 4295 1
+ 4131 2339
+ 4130 4299
+ 4149 2344
+ 4148 4301
= 4302 4159
+ 4149 1
+ 1 4149
= 4304 4305
spec 15 4131 641
spec 4306 2339 4307
refl 4300
law 4309
subst 4303 4299 4132 4308 4310
+ 4149 4159
+ 4148 4304
= 4312 4313
* 843 2460
+ 4315 8
+ 4315 1
+ 5 4317
= 4316 4318
all 4319
spec 34 4131 641
spec 4320 4130 4321
spec 4314 2339 4322
subst 4298 4300 4133 4311 4323
refl 4294
law 4325
subst 4297 4293 4133 4324 4326
+ 4149 4157
+ 1287 4304
= 4328 4329
spec 4320 64 4321
spec 4330 4286 4331
subst 4292 4294 4134 4327 4332
* 4109 1
+ 2339 4334
+ 4131 4335
+ 4149 4120
= 4337 4304
= 4120 1
+ 64 4130
+ 2339 4340
+ 1287 4148
+ 2344 4342
= 4343 1
+ 2339 4130
+ 64 4345
+ 2344 4148
+ 1287 4347
= 4348 4157
spec 2347 4130 2348
refl 4346
law 4351
subst 4349 4345 4286 4350 4352
+ 2344 4157
= 4354 4175
spec 4167 64 4168
spec 4355 4130 4356
subst 4344 4346 4287 4353 4357
= 4120 2345
= 4119 1
* 4139 1
* 4141 5
= 4362 1
+ 59 3419
+ 69 3441
= 4365 1
+ 64 3419
+ 1287 3441
= 4368 4157
refl 4367
law 4370
subst 4369 3419 4130 4214 4371
+ 1 3441
= 4365 4373
refl 4364
law 4375
subst 4374 59 64 1293 4376
subst 4366 4367 4340 4372 4377
spec 4258 1 4264
subst 4363 4364 4340 4378 4379
= 4119 64
refl 4334
law 4382
subst 4381 4109 4139 4279 4383
subst 4360 4361 4340 4380 4384
refl 4335
law 4386
subst 4359 4334 4340 4385 4387
subst 4339 4341 4287 4358 4388
refl 4336
law 4390
subst 4338 4335 4287 4389 4391
+ 1 4120
= 4121 4393
+ 2271 4335
refl 4395
law 4396
subst 4394 2271 4131 4208 4397
subst 4129 4336 4288 4392 4398
subst 4129 4288 4134 4333 4399
subst 4129 4134 4135 4285 4400
subst 4123 118 17 4128 4401
subst 4108 4109 132 4118 4402
mp 4103 4104 4403
intro 4404
mp 4100 641 4405
intro 4406
gen 4407
mp 121 641 4408
intro 4409
dne 4410
mp 4096 641 4411
intro 4412
gen 4413
mp 136 641 4414
intro 4415
dne 4416
intro 4417
intro 4418
gen 4419
gen 4420
gen 4421
gen 4422
mp 163 4092 4423
intro 4424
+ 843 117
+ 4426 1
= 4427 138
imp 4428 89
all 4429
imp 4430 89
+ 1033 132
+ 4432 1
= 4433 4426
imp 4434 89
all 4435
imp 4436 89
+ 4426 8
= 4438 138
spec 4435 8 641
+ 4432 18
= 4441 3628
+ 4111 1
= 4441 4443
= 4441 1
+ 117 843
+ 5 4446
+ 1 4447
+ 4109 118
+ 4111 3523
= 1 4450
= 4450 1
+ 4139 3628
+ 4141 4056
= 4454 1
+ 1 4446
+ 5 4456
spec 32 4446 4034
+ 843 3628
+ 5 4459
+ 1033 4056
+ 17 4461
= 4462 25
= 4461 1
+ 1 4426
+ 5 4432
= 4466 8
spec 4277 117 4278
refl 4465
law 4469
subst 4467 4426 4446 4468 4470
+ 1033 8
+ 5 1570
= 4472 4473
+ 2460 8
+ 2460 1
+ 5 4476
= 4475 4477
all 4478
spec 34 843 641
spec 4479 1 4480
spec 4474 117 4481
subst 4464 4465 4456 4471 4482
refl 4460
law 4484
subst 4463 4459 4456 4483 4485
+ 4141 1
+ 17 1570
= 4487 4488
spec 3173 843 3174
spec 4489 3628 4490
subst 4455 4460 4457 4486 4491
subst 4455 4457 4448 4458 4492
+ 4139 118
+ 4141 3523
= 4495 4487
refl 4494
law 4497
subst 4496 118 3628 3640 4498
+ 1 3523
= 4450 4500
refl 4449
law 4502
subst 4501 4109 4139 4279 4503
subst 4452 4494 4453 4499 4504
subst 4452 4453 4448 4493 4505
subst 4451 4449 4448 4506 4503
+ 4446 13
+ 132 1033
+ 5 17
+ 4509 4510
= 4511 1
+ 1 4139
+ 117 4513
+ 5 4141
+ 132 4515
= 4516 1
+ 117 4139
+ 1 4518
+ 132 4141
+ 5 4520
= 4521 8
+ 132 25
= 4523 4042
spec 3650 5 3651
spec 4524 843 4525
refl 4519
law 4527
subst 4522 4518 4447 4526 4528
+ 132 8
= 4530 4066
spec 3650 1 3651
spec 4531 4139 4532
subst 4517 4519 4448 4529 4533
+ 843 13
+ 117 4535
+ 1033 4510
+ 132 4537
= 4538 133
= 4537 1
+ 1 4109
+ 5 4111
= 4542 8
refl 4541
law 4544
subst 4543 4109 4139 4279 4545
spec 4474 5 4481
subst 4540 4541 4513 4546 4547
refl 4536
law 4549
subst 4539 4535 4513 4548 4550
+ 4509 1
+ 132 1570
= 4552 4553
+ 4109 1
= 4555 3647
all 4556
spec 23 117 641
spec 4557 843 4558
spec 4554 13 4559
subst 4512 4536 4514 4551 4560
subst 4512 4514 4448 4534 4561
+ 4446 8
+ 4509 18
= 4564 4552
refl 4563
law 4566
subst 4565 8 13 3863 4567
+ 1 18
= 4441 4569
refl 4438
law 4571
subst 4570 4426 4446 4468 4572
subst 4445 4563 4508 4568 4573
subst 4445 4508 4448 4562 4574
subst 4445 4448 4449 4507 4575
subst 4444 118 17 4128 4576
subst 4442 4109 132 4118 4577
mp 4439 4440 4578
intro 4579
mp 4437 641 4580
intro 4581
gen 4582
mp 121 641 4583
intro 4584
dne 4585
mp 4431 641 4586
intro 4587
gen 4588
mp 136 641 4589
intro 4590
dne 4591
intro 4592
intro 4593
gen 4594
gen 4595
gen 4596
gen 4597
mp 150 4425 4598
intro 4599
= 4530 17
spec 1454 8 641
+ 843 18
= 4603 1
= 4603 13
= 1 4015
refl 3523
law 4607
subst 4606 3523 117 641 4608
refl 117
law 4610
subst 852 117 3523 4609 4611
+ 1 4056
+ 4015 5
= 1 4614
= 4614 1
+ 17 843
+ 4617 5
= 4618 1
+ 5 2529
spec 32 132 4034
+ 17 4109
= 4622 25
+ 1 843
= 1452 4624
spec 15 132 641
spec 4625 1 4626
refl 4066
law 4628
subst 4623 133 2529 4627 4629
+ 4617 1
+ 17 1452
= 4631 4632
spec 3173 132 3174
spec 4633 1 4634
subst 4619 4066 4620 4630 4635
subst 4619 4620 4613 4621 4636
= 4614 13
spec 4625 5 4626
refl 3524
law 4640
subst 4638 3523 4056 4639 4641
subst 4616 4065 4613 4637 4642
subst 4615 3524 4613 4643 4641
+ 132 13
+ 843 4510
= 4646 1
+ 5 4015
= 4648 8
refl 4500
law 4650
subst 4649 3523 4056 4639 4651
all 4474
spec 34 132 641
spec 4653 1 4654
spec 3649 5 4655
subst 4647 4500 4613 4652 4656
= 4603 1452
refl 4530
law 4659
subst 4658 8 13 3863 4660
subst 4604 4645 4613 4657 4661
subst 4604 4613 3524 4644 4662
subst 4605 3523 117 4612 4663
subst 4604 118 17 4128 4664
mp 4601 4602 4665
intro 4666
mp 1456 641 4667
intro 4668
gen 4669
mp 121 641 4670
intro 4671
dne 4672
mp 1949 641 4673
intro 4674
gen 4675
mp 121 641 4676
intro 4677
dne 4678
intro 4679
intro 4680
gen 4681
gen 4682
gen 4683
mp 131 4600 4684
intro 4685
= 2179 1
spec 111 0 641
= 3319 1
subst 4689 5 1 641 3323
mp 4687 4688 4690
intro 4691
intro 4692
gen 4693
gen 4694
mp 116 4686 4695
intro 4696
= 2171 198
spec 105 51 641
= 1 6
subst 4700 198 366 2201 3810
subst 2176 366 198 4701 2173
mp 4698 4699 4702
intro 4703
gen 4704
mp 108 4697 4705
intro 4706
spec 100 1 641
spec 3 1 641
mp 3 4708 4709
intro 4710
gen 4711
mp 103 4707 4712
intro 4713
= 2177 1
spec 95 0 641
mp 4715 4716 2183
intro 4717
gen 4718
mp 98 4714 4719
intro 4720
spec 90 51 641
mp 53 4722 2830
intro 4723
gen 4724
mp 93 4721 4725
intro 4726
* 69 198
* 5 198
* 17 4729
= 4728 4730
imp 84 4731
all 4732
* 59 0
* 1 0
* 5 4735
= 4734 4736
ind 84
* 69 0
= 4739 1
* 5 0
= 1898 70
= 1 4741
mul0 1
law 4744
refl 4735
law 4746
subst 4743 4735 0 4745 4747
refl 4741
law 4749
subst 4742 0 4735 4748 4750
= 1 1898
mul0 5
law 4753
subst 4752 4741 0 4754 4750
subst 1273 4741 4736 4751 4755
mul0 59
law 4757
subst 4740 0 4736 4756 4758
mp 4737 4738 4759
* 1379 6
= 4761 1
+ 82 69
* 1379 5
+ 4764 1379
= 4765 1
+ 83 69
* 117 69
+ 4768 1379
= 4769 1
+ 59 5
* 17 4771
+ 69 17
* 117 4773
= 4774 270
* 17 6
= 1 4776
mulS 5 1
law 4778
refl 4729
law 4780
subst 4777 4729 4771 4779 4781
refl 4772
law 4783
subst 4775 4771 4729 4782 4784
= 1 4774
+ 69 1
* 117 4787
+ 4768 270
= 4788 4789
* 132 8
+ 1433 2351
= 4791 4792
all 4793
spec 74 17 641
spec 4794 59 4795
spec 4790 5 4796
subst 4786 4772 4767 4797 4784
subst 4770 4772 4730 4785 4798
+ 1 1379
= 4765 4800
refl 4763
law 4802
subst 4801 82 83 641 4803
subst 4766 4767 4730 4799 4804
mulS 69 1
law 4806
subst 4762 4763 4730 4805 4807
intro 4808
gen 4809
mp 4733 4760 4810
gen 4811
gen 4812
mp 87 4727 4813
intro 4814
+ 117 17
* 4816 5
= 4817 1
* 1 18
* 5 4816
= 4820 1
+ 1290 64
+ 2339 1287
= 4823 1
+ 70 64
+ 153 1287
= 4826 1846
spec 66 1 641
spec 65 5 4828
refl 4825
law 4830
subst 4827 64 59 4829 4831
+ 1 1287
= 4823 4833
spec 65 17 4828
refl 4822
law 4836
subst 4834 1290 70 4835 4837
subst 4824 4825 77 4832 4838
* 5 118
+ 2339 59
= 4840 4841
spec 73 17 2837
spec 4842 5 4843
subst 4821 4822 77 4839 4844
* 4816 1
* 1 4816
= 4846 4847
spec 66 18 641
spec 4848 1 4849
subst 4818 4819 77 4845 4850
gen 4851
gen 4852
gen 4853
mp 81 4815 4854
intro 4855
* 17 3834
* 17 198
+ 69 4858
= 4857 4859
imp 72 4860
all 4861
* 5 2177
+ 59 4741
= 4863 4864
ind 72
* 17 2179
= 4867 1
= 69 1
+ 59 0
+ 69 0
= 4871 4787
refl 4870
law 4873
subst 4872 0 4741 4755 4874
= 1 4871
add0 59
law 4877
subst 4876 4870 59 4878 4874
subst 4869 4870 4864 4875 4879
= 4867 70
refl 4863
law 4882
subst 4881 2177 1 2183 4883
subst 4868 59 4864 4880 4884
mp 4865 4866 4885
* 117 3848
= 4887 1
* 17 9
s 18
* 117 4890
= 4891 1
+ 68 17
* 117 18
+ 4894 117
= 4895 1
+ 71 17
+ 1379 153
+ 4898 117
= 4899 1
+ 70 17
+ 69 4901
+ 153 117
+ 1379 4903
= 4904 1380
* 117 6
= 1 4906
mulS 17 1
law 4908
refl 4858
law 4910
subst 4907 4858 4901 4909 4911
refl 4902
law 4913
subst 4905 4901 4858 4912 4914
+ 4898 1
+ 1379 1846
= 4916 4917
+ 1389 5
+ 4919 1
+ 1389 8
= 4920 4921
all 4922
spec 23 69 641
spec 4923 70 4924
spec 4918 17 4925
subst 4900 4902 4859 4915 4926
= 4895 3628
refl 4893
law 4929
subst 4928 68 71 641 4930
subst 4896 4897 4859 4927 4931
mulS 17 8
law 4933
subst 4892 4893 4859 4932 4934
= 4887 270
addS 5 1
law 4937
refl 4857
law 4939
subst 4936 3834 9 4938 4940
subst 4888 4889 4859 4935 4941
intro 4942
gen 4943
mp 4862 4886 4944
gen 4945
gen 4946
mp 75 4856 4947
intro 4948
* 198 5
= 4729 4950
imp 65 4951
all 4952
= 4735 48
ind 65
= 4741 1
subst 2004 48 0 2002 2006
subst 4956 0 48 4957 4745
mp 4954 4955 4958
= 4776 1
= 4773 1
+ 64 5
* 6 17
= 1 4963
spec 62 1 641
spec 61 5 4965
refl 4950
law 4967
subst 4964 4950 4962 4966 4968
= 4773 42
refl 4771
law 4971
subst 4970 59 64 641 4972
subst 4961 4962 4950 4969 4973
subst 4960 4771 4950 4974 4779
intro 4975
gen 4976
mp 4953 4959 4977
gen 4978
mp 67 4949 4979
intro 4980
* 6 198
+ 4729 198
= 4982 4983
imp 61 4984
all 4985
* 198 0
+ 4735 0
= 4987 4988
ind 61
* 6 0
= 4991 1
+ 4741 0
= 1 4993
add0 4735
law 4995
refl 4988
law 4997
subst 4994 4988 4735 4996 4998
subst 1273 4735 4988 4999 4748
mul0 198
law 5001
subst 4992 0 4988 5000 5002
mp 4989 4990 5003
* 173 6
= 5005 1
+ 58 6
* 173 5
+ 5008 173
= 5009 1
+ 60 6
+ 69 5
+ 5012 173
= 5013 1
+ 60 5
s 5015
+ 5012 17
s 5017
= 5018 1
+ 4771 1
s 5020
+ 4773 5
s 5022
= 5023 1
+ 4771 198
+ 4773 6
= 5026 3836
refl 5025
law 5028
subst 5027 4771 4729 4782 5029
= 1 5026
addS 4771 1
law 5032
subst 5031 5025 5021 5033 5029
subst 5024 5025 4983 5030 5034
= 5018 198
+ 5012 1
+ 4787 5
= 5037 5038
+ 1379 5
+ 5040 1
+ 1380 5
= 5041 5042
all 5043
spec 29 59 641
spec 5044 1 5045
spec 5039 5 5046
refl 5016
law 5048
subst 5036 5015 5020 5047 5049
subst 5019 5021 4983 5035 5050
addS 60 5
law 5052
subst 5014 5016 4983 5051 5053
= 5009 3840
refl 5007
law 5056
subst 5055 58 60 641 5057
subst 5010 5011 4983 5054 5058
mulS 6 1
law 5060
subst 5006 5007 4983 5059 5061
intro 5062
gen 5063
mp 4986 5004 5064
gen 5065
mp 63 4981 5066
intro 5067
* 51 198
= 5069 198
imp 56 5070
all 5071
* 51 0
= 5073 0
ind 56
mul0 51
law 5076
mp 5074 5075 5077
* 51 6
= 5079 1
+ 55 51
+ 2133 51
= 5082 1
+ 55 0
s 5084
+ 2133 0
s 5086
= 5087 1
subst 2193 55 1 641 2196
= 5087 198
add0 55
law 5091
refl 5085
law 5093
subst 5090 5084 55 5092 5094
subst 5088 2160 198 5089 5095
addS 55 0
law 5097
subst 5083 5085 198 5096 5098
mulS 51 1
law 5100
subst 5080 5081 198 5099 5101
intro 5102
gen 5103
mp 5072 5078 5104
mp 57 5068 5105
intro 5106
= 1953 1
+ 4735 1
+ 4741 5
= 5110 1
= 5110 13
refl 5109
law 5113
subst 5112 4735 0 4745 5114
subst 5111 2 1 4709 5115
mulS 1 0
law 5117
subst 5108 5109 1 5116 5118
gen 5119
mp 54 5107 5120
intro 5121
* 0 198
= 5123 0
imp 49 5124
all 5125
= 373 0
ind 49
mp 5127 5128 2980
* 0 6
= 5130 1
+ 48 0
+ 2003 0
= 5133 1
add0 48
law 5135
subst 5134 48 0 641 5136
mulS 0 1
law 5138
subst 5131 5132 0 5137 5139
intro 5140
gen 5141
mp 5126 5129 5142
mp 50 5122 5143
intro 5144
= 118 25
= 117 17
imp 5146 5147
= 133 8
= 132 5
imp 5149 5150
all 5151
spec 40 17 641
spec 5152 5 5153
spec 5148 1 5154
= 140 1
= 3914 1
spec 14 5 2172
subst 5157 13 8 5158 641
subst 5156 42 8 5159 3957
mp 36 5155 5160
intro 5161
gen 5162
gen 5163
gen 5164
mp 47 5145 5165
intro 5166
+ 17 198
= 5168 3834
imp 5169 37
imp 38 5170
all 5171
= 2179 2177
imp 5173 109
ind 38
subst 4689 2177 1 2183 641
subst 1325 2179 1 5176 3855
intro 5177
mp 5174 5175 5178
= 3909 9
inj 25 8
law 5181
+ 117 6
= 5183 1
subst 5184 3834 9 4938 641
= 1 5183
addS 17 1
law 5187
refl 5168
law 5189
subst 5186 5168 3909 5188 5190
subst 3912 5168 9 5185 5191
mp 5180 5182 5192
mp 36 641 5193
intro 5194
intro 5195
gen 5196
mp 5172 5179 5197
gen 5198
gen 5199
mp 41 5167 5200
intro 5201
+ 117 18
= 5203 1
+ 4816 5
= 5205 1
+ 4510 1
+ 17 117
+ 5208 1
+ 17 118
= 5209 5210
spec 3173 17 3174
spec 5211 1 5212
= 5205 13
spec 3925 5 3926
refl 19
law 5216
subst 5214 18 4510 5215 5217
subst 5206 5207 31 5213 5218
= 1 5205
+ 4816 1
+ 117 25
= 5221 5222
= 3524 4530
all 5224
spec 23 17 641
spec 5225 5 5226
spec 5223 1 5227
subst 5220 19 20 5228 5217
subst 5204 19 31 5219 5229
gen 5230
gen 5231
gen 5232
mp 35 5202 5233
intro 5234
+ 17 13
+ 140 17
= 1 5237
spec 5225 1 5226
spec 3172 5 5239
refl 26
law 5241
subst 5238 26 5236 5240 5242
= 5203 118
refl 20
law 5245
subst 5244 8 13 3863 5246
subst 5204 5236 26 5243 5247
subst 5206 20 26 5248 5228
gen 5249
gen 5250
gen 5251
mp 30 5235 5252
intro 5253
+ 18 198
+ 17 3834
= 5255 5256
imp 21 5257
all 5258
+ 8 0
+ 5 2177
= 5260 5261
ind 21
+ 18 0
= 5264 1
= 18 25
= 1 2179
refl 2177
law 5268
subst 5267 2177 1 2183 5269
refl 8
law 5271
subst 5266 1 2177 5270 5272
add0 8
law 5274
subst 5265 8 5261 5273 5275
mp 5262 5263 5276
+ 4816 6
= 5278 1
s 19
s 5205
= 5281 1
s 20
s 5203
= 5284 1
+ 17 9
+ 117 4890
= 5287 118
= 1 3848
subst 5289 3834 9 4938 3882
refl 5286
law 5291
subst 5288 9 3834 5290 5292
= 1 5287
addS 17 8
law 5295
subst 5294 5286 5283 5296 5292
subst 5285 5286 5256 5293 5297
= 5281 198
refl 5280
law 5300
subst 5299 19 20 641 5301
subst 5282 5283 5256 5298 5302
addS 18 1
law 5304
subst 5279 5280 5256 5303 5305
intro 5306
gen 5307
mp 5259 5277 5308
gen 5309
gen 5310
mp 24 5254 5311
intro 5312
+ 198 5
= 3834 5314
imp 14 5315
all 5316
= 2177 2
ind 14
+ 0 5
= 1 5320
refl 2
law 5322
subst 5321 2 1 4709 5323
subst 4687 1 2 5324 2183
mp 5318 5319 5325
= 4890 1
s 13
+ 6 17
= 1 5329
spec 11 1 641
spec 10 5 5331
refl 5314
law 5333
subst 5330 5314 5328 5332 5334
= 4890 198
refl 9
law 5337
subst 5336 8 13 641 5338
subst 5327 5328 5314 5335 5339
subst 3849 9 5314 5340 4938
intro 5341
gen 5342
mp 5317 5326 5343
gen 5344
mp 16 5313 5345
intro 5346
+ 6 198
s 3834
= 5348 5349
imp 10 5350
all 5351
+ 198 0
= 5353 2178
ind 10
+ 6 0
= 5356 1
subst 3787 1 2177 5270 3810
add0 198
law 5359
subst 5357 198 2178 5358 5360
mp 5354 5355 5361
+ 173 6
= 5363 1
s 7
s 3850
= 5366 1
s 9
s 4890
= 5369 198
refl 5368
law 5371
subst 5370 9 3834 5290 5372
= 5366 198
refl 5365
law 5375
subst 5374 7 9 641 5376
subst 5367 5368 5349 5373 5377
addS 6 1
law 5379
subst 5364 5365 5349 5378 5380
intro 5381
gen 5382
mp 5352 5362 5383
gen 5384
mp 12 5347 5385
intro 5386
+ 0 198
= 5388 198
imp 3 5389
all 5390
= 2975 0
ind 3
mp 5392 5393 2977
+ 0 6
= 5395 1
s 2
s 5320
= 5398 198
refl 5397
law 5400
subst 5399 2 1 641 5401
addS 0 1
law 5403
subst 5396 5397 198 5402 5404
intro 5405
gen 5406
mp 5391 5394 5407
mp 4 5387 5408"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 4 result4 bodyOk)))))
theorem exportedNegative :
    (((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))))))) :=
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
