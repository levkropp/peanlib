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
z
s 1
= 0 2
v n1
= 4 2
imp 3 5
bot
imp 3 7
s 2
v n0
+ 9 10
= 11 0
imp 12 7
all 13
imp 14 7
* 0 10
v n3
= 16 17
imp 18 7
all 19
imp 20 7
= 11 4
imp 22 7
all 23
imp 24 7
s 4
+ 26 10
= 27 17
imp 28 7
all 29
imp 30 7
* 4 10
v n4
= 32 33
imp 34 7
all 35
imp 36 7
imp 37 7
imp 31 38
imp 25 39
all 40
imp 41 7
imp 21 42
imp 43 7
imp 44 7
imp 15 45
imp 46 7
imp 8 47
imp 48 7
imp 6 49
imp 50 7
= 10 2
imp 3 52
= 32 17
imp 54 7
all 55
imp 56 7
= 27 0
imp 58 7
all 59
imp 60 7
imp 61 38
imp 25 62
all 63
imp 64 7
imp 57 65
imp 66 7
imp 67 7
imp 25 68
imp 69 7
imp 8 70
imp 71 7
imp 53 72
imp 73 7
= 4 10
imp 74 75
imp 51 76
all 77
all 78
all 79"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
s 17
+ 117 1
= 118 6
imp 119 89
all 120
imp 121 89
imp 98 122
all 123
all 124
= 7 5
imp 126 89
all 127
imp 128 89
imp 129 89
all 130
= 1 0
imp 132 89
s 1
= 5 134
imp 135 89
all 136
imp 137 89
imp 133 138
all 139
imp 98 89
= 8 17
imp 142 89
all 143
imp 144 89
imp 141 145
all 146
all 147
imp 94 89
= 118 5
imp 150 89
all 151
imp 152 89
imp 149 153
imp 98 154
all 155
all 156
imp 145 94
imp 98 158
all 159
all 160
= 7 17
imp 162 89
all 163
imp 164 89
imp 141 165
all 166
all 167
imp 153 89
imp 169 145
all 170
all 171
s 51
+ 173 1
= 174 17
imp 175 89
all 176
imp 177 89
= 70 102
imp 179 89
all 180
imp 181 89
= 174 5
imp 183 89
all 184
imp 185 89
= 7 102
imp 187 89
all 188
imp 189 89
v n4
= 59 191
imp 192 89
all 193
imp 194 89
imp 195 89
imp 190 196
imp 186 197
all 198
imp 199 89
imp 182 200
imp 201 89
imp 202 89
imp 178 203
imp 204 89
= 59 102
imp 206 89
all 207
imp 208 89
imp 165 196
imp 186 210
all 211
imp 212 89
imp 209 213
imp 214 89
imp 215 89
imp 186 216
imp 217 89
imp 218 94
imp 205 219
all 220
all 221
all 222
= 17 51
imp 224 89
hyp
= 174 102
imp 227 89
all 228
imp 229 89
* 102 1
= 231 191
imp 232 89
all 233
imp 234 89
= 7 191
imp 236 89
all 237
imp 238 89
v n5
= 59 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 239 245
imp 186 246
all 247
imp 248 89
imp 235 249
imp 250 89
imp 251 89
imp 230 252
imp 253 89
imp 165 245
imp 186 255
all 256
imp 257 89
imp 195 258
imp 259 89
imp 260 89
imp 186 261
imp 262 89
= 17 1
imp 263 264
imp 254 265
= 70 240
imp 267 89
all 268
imp 269 89
v n6
= 59 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 190 276
imp 186 277
all 278
imp 279 89
imp 270 280
imp 281 89
imp 282 89
imp 178 283
imp 284 89
imp 165 276
imp 186 286
all 287
imp 288 89
imp 244 289
imp 290 89
imp 291 89
imp 186 292
imp 293 89
imp 294 94
imp 285 295
all 296
spec 222 17 226
spec 297 5 298
spec 266 1 299
= 5 51
imp 224 301
imp 225 205
imp 303 89
imp 302 304
mp 303 226 226
intro 306
intro 307
mp 305 226 308
intro 309
dne 310
mp 225 311 226
mp 205 300 312
= 1 51
imp 224 314
imp 225 218
imp 316 89
imp 315 317
mp 316 226 226
intro 319
intro 320
mp 318 226 321
intro 322
dne 323
mp 225 324 226
mp 218 313 325
mp 94 226 326
intro 327
= 1 5
mp 315 226 226
intro 330
intro 331
mp 318 226 332
intro 333
dne 334
mp 224 335 226
refl 1
law 337
subst 329 1 51 336 338
mp 302 226 226
intro 340
intro 341
mp 305 226 342
intro 343
dne 344
mp 224 345 226
subst 264 51 1 339 346
mp 94 226 347
intro 348
mp 225 328 349
intro 350
dne 351
intro 352
intro 353
gen 354
gen 355
gen 356
intro 357
imp 165 89
= 8 102
imp 360 89
all 361
imp 362 89
imp 363 264
imp 111 364
spec 160 5 226
spec 365 1 366
spec 171 1 226
spec 170 5 368
mp 359 369 226
mp 98 367 370
s 102
+ 372 1
= 373 5
imp 374 89
all 375
imp 376 89
imp 377 89
imp 378 363
spec 171 5 226
spec 379 1 380
mp 169 381 226
mp 145 371 382
mp 94 226 383
intro 384
mp 202 226 226
intro 386
intro 387
mp 204 226 388
intro 389
dne 390
mp 199 226 226
intro 392
intro 393
mp 201 391 394
intro 395
dne 396
spec 198 1 397
mp 186 226 226
intro 399
intro 400
mp 217 226 401
intro 402
dne 403
mp 186 398 404
mp 165 405 226
mp 215 226 226
intro 407
intro 408
mp 217 226 409
intro 410
dne 411
mp 209 226 226
intro 413
intro 414
mp 214 412 415
intro 416
dne 417
mp 209 406 418
intro 419
dne 420
mp 94 226 421
intro 422
mp 359 385 423
intro 424
dne 425
mp 94 226 426
intro 427
mp 212 226 226
intro 429
intro 430
mp 214 412 431
intro 432
dne 433
spec 211 5 434
mp 178 226 226
intro 436
intro 437
mp 204 226 438
intro 439
dne 440
mp 178 435 441
mp 153 442 226
mp 182 226 226
intro 444
intro 445
mp 201 391 446
intro 447
dne 448
mp 182 443 449
intro 450
dne 451
mp 94 226 452
intro 453
mp 169 428 454
intro 455
dne 456
intro 457
intro 458
gen 459
gen 460
gen 461
mp 223 358 462
intro 463
imp 145 89
spec 167 1 226
spec 166 5 466
mp 465 467 226
mp 153 226 468
intro 469
dne 470
intro 471
gen 472
gen 473
mp 172 464 474
intro 475
imp 329 89
spec 156 1 226
spec 155 5 478
imp 111 89
imp 480 363
spec 147 5 226
spec 481 1 482
mp 141 483 226
mp 145 479 484
imp 264 111
spec 100 5 226
spec 486 1 487
subst 329 1 5 226 338
mp 94 488 489
mp 98 226 490
intro 491
mp 477 485 492
intro 493
gen 494
gen 495
mp 168 476 496
intro 497
= 118 17
imp 499 89
all 500
imp 501 89
spec 130 5 226
= 373 17
imp 504 89
all 505
imp 506 89
imp 98 377
imp 507 508
s 191
+ 510 1
= 511 17
imp 512 89
all 513
imp 514 89
= 511 5
imp 516 89
all 517
imp 518 89
imp 98 519
imp 515 520
all 521
spec 115 6 226
spec 522 1 523
spec 509 5 524
imp 264 89
imp 526 377
imp 111 527
spec 156 5 226
spec 528 1 529
mp 98 530 226
mp 149 531 226
mp 153 525 532
mp 145 533 226
mp 502 503 534
intro 535
dne 536
intro 537
intro 538
gen 539
gen 540
mp 161 498 541
intro 542
spec 139 1 226
mp 133 544 226
= 511 102
imp 546 89
all 547
imp 548 89
spec 547 1 226
+ 510 5
= 551 1
+ 102 5
= 1 102
+ 191 17
= 1 555
refl 553
law 557
subst 556 553 17 226 558
refl 17
law 560
subst 554 17 553 559 561
+ 191 1
= 551 563
= 1 17
refl 5
law 566
subst 565 5 134 226 567
+ 1 102
+ 51 569
+ 102 134
+ 191 6
= 1 572
= 572 1
+ 51 1
+ 102 575
+ 51 5
+ 191 577
= 578 1
+ 51 103
+ 191 5
+ 51 581
= 582 575
+ 1 191
= 563 584
spec 15 102 226
spec 585 1 586
refl 580
law 588
subst 583 103 569 587 589
+ 191 575
+ 51 563
= 591 592
+ 240 8
+ 240 1
+ 5 595
= 594 596
all 597
spec 34 102 226
spec 598 51 599
spec 593 1 600
subst 579 580 570 590 601
= 572 563
= 6 1
+ 1 51
spec 15 1 226
spec 14 51 606
+ 5 51
= 1 608
= 608 1
+ 1 0
s 611
+ 5 0
s 613
= 614 134
add0 1
law 616
refl 612
law 618
subst 615 611 1 617 619
addS 1 0
law 621
subst 610 612 134 620 622
refl 605
law 624
subst 609 605 134 623 625
subst 604 605 575 607 626
refl 571
law 628
subst 603 134 575 627 629
subst 574 576 570 602 630
subst 573 571 570 631 629
+ 51 102
+ 633 1
+ 51 191
+ 635 5
= 636 1
+ 635 1
= 638 592
+ 577 1
+ 51 8
= 640 641
all 642
spec 23 51 226
spec 643 102 644
spec 639 1 645
subst 637 580 570 590 646
= 551 13
= 510 1
+ 102 51
spec 585 51 586
+ 191 51
= 1 652
= 652 1
+ 102 0
s 655
+ 191 0
s 657
= 658 134
add0 102
law 660
refl 656
law 662
subst 659 655 102 661 663
addS 102 0
law 665
subst 654 656 372 664 666
refl 650
law 668
subst 653 650 372 667 669
subst 649 650 633 651 670
refl 373
law 672
subst 648 372 633 671 673
subst 552 634 570 647 674
subst 552 570 571 632 675
subst 564 134 5 568 676
subst 552 553 17 562 677
mp 504 550 678
intro 679
mp 549 226 680
intro 681
gen 682
mp 137 545 683
intro 684
dne 685
mp 507 226 686
intro 687
= 102 1
= 102 103
subst 329 1 0 226 338
= 1 655
+ 17 0
add0 17
law 694
refl 693
law 696
subst 692 693 17 695 697
subst 690 0 1 691 698
subst 689 25 5 226 699
mp 37 226 700
intro 701
dne 702
mp 507 226 703
intro 704
mp 133 688 705
intro 706
dne 707
mp 507 226 708
intro 709
gen 710
mp 97 226 711
intro 712
dne 713
intro 714
intro 715
gen 716
gen 717
mp 157 543 718
intro 719
= 8 117
imp 721 89
all 722
imp 723 89
imp 169 724
all 725
imp 147 726
all 727
imp 92 89
= 8 0
imp 730 89
all 731
imp 732 89
imp 729 733
all 734
ind 147
spec 92 1 226
mp 92 226 737
intro 738
dne 739
intro 740
gen 741
mp 735 736 742
= 25 372
imp 744 89
all 745
imp 746 89
= 8 510
imp 748 89
all 749
imp 750 89
spec 124 1 226
spec 123 17 752
= 563 5
imp 754 89
all 755
imp 756 89
imp 757 89
= 8 191
imp 759 89
all 760
imp 761 89
imp 758 762
spec 763 1 226
= 511 6
imp 765 89
all 766
imp 767 89
imp 757 768
spec 124 17 226
spec 769 1 770
mp 111 771 226
subst 519 134 5 568 772
mp 507 226 773
intro 774
mp 480 764 775
mp 363 753 776
subst 751 134 5 568 777
mp 747 226 778
intro 779
gen 780
mp 137 545 781
intro 782
dne 783
mp 724 226 784
intro 785
= 8 372
imp 787 89
all 788
imp 789 89
spec 92 6 226
subst 790 0 1 691 791
mp 724 226 792
intro 793
mp 133 786 794
intro 795
dne 796
intro 797
gen 798
intro 799
gen 800
mp 728 743 801
mp 148 720 802
intro 803
= 134 0
imp 805 89
= 6 134
imp 807 89
all 808
imp 809 89
imp 806 810
imp 139 811
all 812
= 0 0
imp 814 89
= 0 134
imp 816 89
all 817
imp 818 89
imp 815 819
ind 139
refl 0
law 822
mp 814 226 823
intro 824
dne 825
intro 826
mp 820 821 827
= 134 134
spec 808 1 226
refl 134
law 831
mp 829 830 832
intro 833
intro 834
intro 835
gen 836
mp 813 828 837
mp 140 804 838
intro 839
nz 1
law 841
+ 5 134
= 843 613
+ 1 6
= 845 611
= 6 0
imp 846 847
+ 1 117
= 849 13
= 117 5
imp 850 851
all 852
spec 46 134 226
spec 853 0 854
spec 848 5 855
+ 17 6
= 857 1
+ 117 5
= 859 1
= 1 693
add0 5
law 862
refl 613
law 864
subst 861 613 5 863 865
subst 860 5 613 866 226
+ 51 13
= 1 859
+ 51 17
+ 870 5
= 871 1
+ 51 18
= 873 575
= 25 42
spec 15 5 226
spec 875 1 876
refl 641
law 878
subst 874 8 13 877 879
+ 870 1
+ 51 25
= 881 882
spec 643 5 644
spec 883 1 884
subst 872 641 868 880 885
= 859 13
= 117 1
spec 875 51 876
+ 17 51
= 1 890
= 890 1
s 693
= 893 134
refl 614
law 895
subst 894 613 5 863 896
addS 5 0
law 898
subst 892 614 6 897 899
refl 608
law 901
subst 891 608 6 900 902
subst 888 608 577 889 903
refl 7
law 905
subst 887 6 577 904 906
subst 860 640 868 886 907
subst 869 7 868 908 906
+ 5 575
+ 17 577
= 911 1
+ 17 575
= 913 882
+ 102 8
+ 5 103
= 915 916
all 917
spec 34 5 226
spec 918 51 919
spec 914 1 920
subst 912 641 868 880 921
= 857 25
refl 843
law 924
subst 923 134 575 627 925
subst 858 910 868 922 926
subst 858 868 7 909 927
subst 858 7 613 867 928
mp 844 856 929
mp 805 842 930
mp 89 226 931
intro 932
gen 933
mp 128 226 934
intro 935
dne 936
intro 937
gen 938
mp 131 840 939
intro 940
= 373 117
imp 942 89
all 943
imp 944 89
spec 943 1 226
+ 372 5
= 947 134
= 1 553
refl 25
law 950
subst 949 25 5 226 951
subst 565 5 25 952 567
= 947 1
+ 51 42
s 25
s 553
= 1 957
= 957 1
+ 42 51
+ 5 102
+ 961 51
= 962 1
+ 1 870
= 910 641
spec 34 1 226
spec 33 51 966
spec 965 17 967
+ 1 890
+ 5 650
= 970 8
= 103 569
spec 15 17 226
spec 972 51 973
refl 969
law 975
subst 971 890 870 974 976
+ 961 1
= 978 916
spec 23 1 226
spec 22 17 980
spec 979 51 981
subst 963 969 964 977 982
subst 963 964 955 968 983
s 42
= 1 962
+ 42 0
s 987
+ 961 0
s 989
= 990 134
add0 42
law 992
refl 988
law 994
subst 991 987 42 993 995
addS 42 0
law 997
subst 963 988 985 996 998
refl 960
law 1000
subst 986 960 985 999 1001
= 957 134
spec 972 1 973
refl 956
law 1005
subst 1003 25 42 1004 1006
subst 959 985 960 1002 1007
subst 959 960 955 984 1008
subst 958 956 955 1009 1006
+ 633 5
= 1011 1
+ 51 553
= 1013 575
refl 882
law 1015
subst 1014 25 42 1004 1016
= 634 580
spec 643 17 644
spec 1018 1 1019
subst 1012 882 955 1017 1020
= 947 13
= 372 1
= 1 650
= 650 1
= 656 134
refl 893
law 1027
subst 1026 693 17 695 1028
addS 17 0
law 1030
subst 1025 893 117 1029 1031
refl 890
law 1033
subst 1024 890 117 1032 1034
subst 1023 890 870 974 1035
refl 118
law 1037
subst 1022 117 870 1036 1038
subst 954 881 955 1021 1039
subst 954 955 956 1010 1040
subst 948 25 5 953 1041
mp 119 946 1042
intro 1043
mp 945 226 1044
intro 1045
gen 1046
mp 97 226 1047
intro 1048
dne 1049
intro 1050
gen 1051
gen 1052
mp 125 941 1053
intro 1054
= 563 17
imp 1056 89
all 1057
imp 1058 89
= 595 102
imp 1060 89
all 1061
imp 1062 89
+ 191 8
= 1064 17
spec 1061 8 226
+ 240 18
= 1067 1
= 1 581
refl 103
law 1070
subst 1069 103 17 226 1071
subst 554 17 103 1072 561
= 1067 13
= 1 191
+ 240 17
= 1 1076
refl 581
law 1078
subst 1077 581 102 226 1079
refl 102
law 1081
subst 1075 102 581 1080 1082
+ 5 191
+ 1 1084
+ 581 1
+ 1076 5
= 1 1087
= 1087 1
+ 1084 1
+ 17 240
+ 1091 5
= 1092 1
+ 5 584
spec 918 1 919
spec 32 191 1095
+ 5 563
+ 240 5
+ 17 1098
= 1099 25
+ 1 240
= 595 1101
spec 15 191 226
spec 1102 1 1103
refl 1097
law 1105
subst 1100 563 584 1104 1106
+ 1091 1
+ 17 595
= 1108 1109
+ 553 1
= 1111 915
all 1112
spec 23 5 226
spec 1113 191 1114
spec 1110 1 1115
subst 1093 1097 1094 1107 1116
subst 1093 1094 1085 1096 1117
= 1087 13
spec 1102 5 1103
refl 1086
law 1121
subst 1119 581 1084 1120 1122
subst 1089 1090 1085 1118 1123
subst 1088 1086 1085 1124 1122
+ 191 13
+ 5 17
+ 240 1127
= 1128 1
+ 1 581
+ 5 1076
= 1131 8
refl 1130
law 1133
subst 1132 581 1084 1120 1134
+ 271 8
+ 271 1
+ 5 1137
= 1136 1138
all 1139
spec 34 191 226
spec 1140 1 1141
spec 597 5 1142
subst 1129 1130 1085 1135 1143
= 1067 595
refl 1064
law 1146
subst 1145 8 13 877 1147
subst 1068 1126 1085 1144 1148
subst 1068 1085 1086 1125 1149
subst 1074 581 102 1083 1150
subst 1068 103 17 1073 1151
mp 1065 1066 1152
intro 1153
mp 1063 226 1154
intro 1155
gen 1156
mp 106 226 1157
intro 1158
dne 1159
mp 1059 226 1160
intro 1161
gen 1162
mp 106 226 1163
intro 1164
dne 1165
intro 1166
intro 1167
gen 1168
gen 1169
gen 1170
mp 116 1055 1171
intro 1172
= 613 1
spec 96 0 226
= 693 1
subst 1176 5 1 226 863
mp 1174 1175 1177
intro 1178
intro 1179
gen 1180
gen 1181
mp 101 1173 1182
intro 1183
spec 90 1 226
spec 3 1 226
mp 3 1185 1186
intro 1187
gen 1188
mp 93 1184 1189
intro 1190
* 69 134
* 5 134
* 17 1193
= 1192 1194
imp 84 1195
all 1196
* 59 0
* 1 0
* 5 1199
= 1198 1200
ind 84
* 69 0
= 1203 1
= 0 1
* 5 0
* 17 0
= 1207 70
= 1 1206
mul0 1
law 1210
refl 1199
law 1212
subst 1209 1199 0 1211 1213
refl 1206
law 1215
subst 1208 0 1199 1214 1216
= 1 1207
mul0 5
law 1219
subst 1218 1206 0 1220 1216
subst 1205 1206 1200 1217 1221
mul0 59
law 1223
subst 1204 0 1200 1222 1224
mp 1201 1202 1225
* 102 17
* 1227 6
= 1228 1
+ 82 69
* 1227 5
+ 1231 1227
= 1232 1
+ 83 69
* 102 69
+ 1235 1227
= 1236 1
+ 59 5
* 17 1238
+ 69 17
* 102 1240
= 1241 231
* 17 6
= 1 1243
mulS 5 1
law 1245
refl 1193
law 1247
subst 1244 1193 1238 1246 1248
refl 1239
law 1250
subst 1242 1238 1193 1249 1251
= 1 1241
+ 69 1
* 102 1254
+ 1235 231
= 1255 1256
* 191 8
* 191 5
* 191 1
+ 1259 1260
= 1258 1261
all 1262
spec 74 17 226
spec 1263 59 1264
spec 1257 5 1265
subst 1253 1239 1234 1266 1251
subst 1237 1239 1194 1252 1267
+ 1 1227
= 1232 1269
refl 1230
law 1271
subst 1270 82 83 226 1272
subst 1233 1234 1194 1268 1273
mulS 69 1
law 1275
subst 1229 1230 1194 1274 1276
intro 1277
gen 1278
mp 1197 1226 1279
gen 1280
gen 1281
mp 87 1191 1282
intro 1283
+ 102 17
* 1285 5
= 1286 1
* 1 18
* 5 1285
= 1289 1
* 1 17
+ 1291 64
* 5 102
* 5 17
+ 1293 1294
= 1295 1
+ 70 64
* 102 5
+ 1298 1294
+ 1298 1
= 1299 1300
spec 66 1 226
spec 65 5 1302
refl 1297
law 1304
subst 1301 64 59 1303 1305
+ 1 1294
= 1295 1307
spec 65 17 1302
refl 1292
law 1310
subst 1308 1291 70 1309 1311
subst 1296 1297 77 1306 1312
* 5 103
+ 1293 59
= 1314 1315
spec 74 1 226
spec 73 17 1317
spec 1316 5 1318
subst 1290 1292 77 1313 1319
* 1285 1
* 1 1285
= 1321 1322
spec 66 18 226
spec 1323 1 1324
subst 1287 1288 77 1320 1325
gen 1326
gen 1327
gen 1328
mp 81 1284 1329
intro 1330
* 17 843
* 17 134
+ 69 1333
= 1332 1334
imp 72 1335
all 1336
* 5 611
+ 59 1206
= 1338 1339
ind 72
* 17 613
= 1342 1
= 69 1
+ 59 0
+ 69 0
= 1346 1254
refl 1345
law 1348
subst 1347 0 1206 1221 1349
= 1 1346
add0 59
law 1352
subst 1351 1345 59 1353 1349
subst 1344 1345 1339 1350 1354
= 1342 70
refl 1338
law 1357
subst 1356 611 1 617 1358
subst 1343 59 1339 1355 1359
mp 1340 1341 1360
* 102 857
= 1362 1
* 17 9
s 18
* 102 1365
= 1366 1
+ 68 17
* 102 18
+ 1369 102
= 1370 1
+ 71 17
+ 1227 1298
+ 1373 102
= 1374 1
+ 70 17
+ 69 1376
+ 1298 102
+ 1227 1378
+ 1227 1
= 1379 1380
* 102 6
= 1 1382
mulS 17 1
law 1384
refl 1333
law 1386
subst 1383 1333 1376 1385 1387
refl 1377
law 1389
subst 1381 1376 1333 1388 1390
+ 1373 1
+ 1227 1300
= 1392 1393
* 191 102
+ 1395 5
+ 1396 1
+ 1395 8
= 1397 1398
all 1399
spec 23 69 226
spec 1400 70 1401
spec 1394 17 1402
subst 1375 1377 1334 1391 1403
= 1370 569
refl 1368
law 1406
subst 1405 68 71 226 1407
subst 1371 1372 1334 1404 1408
mulS 17 8
law 1410
subst 1367 1368 1334 1409 1411
= 1362 231
addS 5 1
law 1414
refl 1332
law 1416
subst 1413 843 9 1415 1417
subst 1363 1364 1334 1412 1418
intro 1419
gen 1420
mp 1337 1361 1421
gen 1422
gen 1423
mp 75 1331 1424
intro 1425
* 134 5
= 1193 1427
imp 65 1428
all 1429
= 1199 48
ind 65
= 1206 1
* 0 5
= 1 1434
spec 49 1 226
refl 48
law 1437
subst 1435 48 0 1436 1438
subst 1433 0 48 1439 1211
mp 1431 1432 1440
= 1243 1
= 1240 1
+ 64 5
* 6 17
= 1 1445
spec 62 1 226
spec 61 5 1447
refl 1427
law 1449
subst 1446 1427 1444 1448 1450
= 1240 42
refl 1238
law 1453
subst 1452 59 64 226 1454
subst 1443 1444 1427 1451 1455
subst 1442 1238 1427 1456 1246
intro 1457
gen 1458
mp 1430 1441 1459
gen 1460
mp 67 1426 1461
intro 1462
* 6 134
+ 1193 134
= 1464 1465
imp 61 1466
all 1467
* 134 0
+ 1199 0
= 1469 1470
ind 61
* 6 0
= 1473 1
+ 1206 0
= 1 1475
add0 1199
law 1477
refl 1470
law 1479
subst 1476 1470 1199 1478 1480
subst 1205 1199 1470 1481 1214
mul0 134
law 1483
subst 1474 0 1470 1482 1484
mp 1471 1472 1485
* 117 6
= 1487 1
+ 58 6
* 117 5
+ 1490 117
= 1491 1
+ 60 6
+ 69 5
+ 1494 117
= 1495 1
+ 60 5
s 1497
+ 1494 17
s 1499
= 1500 1
+ 1238 1
s 1502
+ 1240 5
s 1504
= 1505 1
+ 1238 134
+ 1240 6
= 1508 845
refl 1507
law 1510
subst 1509 1238 1193 1249 1511
= 1 1508
addS 1238 1
law 1514
subst 1513 1507 1503 1515 1511
subst 1506 1507 1465 1512 1516
= 1500 134
+ 1494 1
+ 1254 5
= 1519 1520
+ 1227 5
+ 1522 1
+ 1380 5
= 1523 1524
all 1525
spec 29 59 226
spec 1526 1 1527
spec 1521 5 1528
refl 1498
law 1530
subst 1518 1497 1502 1529 1531
subst 1501 1503 1465 1517 1532
addS 60 5
law 1534
subst 1496 1498 1465 1533 1535
= 1491 849
refl 1489
law 1538
subst 1537 58 60 226 1539
subst 1492 1493 1465 1536 1540
mulS 6 1
law 1542
subst 1488 1489 1465 1541 1543
intro 1544
gen 1545
mp 1468 1486 1546
gen 1547
mp 63 1463 1548
intro 1549
* 51 134
= 1551 134
imp 56 1552
all 1553
* 51 0
= 1555 0
ind 56
mul0 51
law 1558
mp 1556 1557 1559
* 51 6
= 1561 1
+ 55 51
* 51 5
+ 1564 51
= 1565 1
+ 55 0
s 1567
+ 1564 0
s 1569
= 1570 1
s 55
s 1564
= 1573 134
refl 1572
law 1575
subst 1574 55 1 226 1576
= 1570 134
add0 55
law 1579
refl 1568
law 1581
subst 1578 1567 55 1580 1582
subst 1571 1572 134 1577 1583
addS 55 0
law 1585
subst 1566 1568 134 1584 1586
mulS 51 1
law 1588
subst 1562 1563 134 1587 1589
intro 1590
gen 1591
mp 1554 1560 1592
mp 57 1550 1593
intro 1594
* 5 51
= 1596 1
+ 1199 1
+ 1206 5
= 1599 1
= 1599 13
refl 1598
law 1602
subst 1601 1199 0 1211 1603
subst 1600 2 1 1186 1604
mulS 1 0
law 1606
subst 1597 1598 1 1605 1607
gen 1608
mp 54 1595 1609
intro 1610
* 0 134
= 1612 0
imp 49 1613
all 1614
* 0 0
= 1616 0
ind 49
mul0 0
law 1619
mp 1617 1618 1620
* 0 6
= 1622 1
+ 48 0
+ 1434 0
= 1625 1
add0 48
law 1627
subst 1626 48 0 226 1628
mulS 0 1
law 1630
subst 1623 1624 0 1629 1631
intro 1632
gen 1633
mp 1615 1621 1634
mp 50 1611 1635
intro 1636
= 103 25
= 102 17
imp 1638 1639
= 563 8
= 191 5
imp 1641 1642
all 1643
spec 40 17 226
spec 1644 5 1645
spec 1640 1 1646
= 553 1
= 961 1
spec 14 5 606
subst 1649 13 8 1650 226
subst 1648 42 8 1651 1004
mp 36 1647 1652
intro 1653
gen 1654
gen 1655
gen 1656
mp 47 1637 1657
intro 1658
+ 17 134
= 1660 843
imp 1661 37
imp 38 1662
all 1663
= 613 611
imp 1665 94
ind 38
subst 1176 611 1 617 226
subst 264 613 1 1668 866
intro 1669
mp 1666 1667 1670
= 956 9
inj 25 8
law 1673
+ 102 6
= 1675 1
subst 1676 843 9 1415 226
= 1 1675
addS 17 1
law 1679
refl 1660
law 1681
subst 1678 1660 956 1680 1682
subst 959 1660 9 1677 1683
mp 1672 1674 1684
mp 36 226 1685
intro 1686
intro 1687
gen 1688
mp 1664 1671 1689
gen 1690
gen 1691
mp 41 1659 1692
intro 1693
+ 102 18
= 1695 1
+ 1285 5
= 1697 1
+ 1127 1
+ 17 102
+ 1700 1
+ 17 103
= 1701 1702
spec 1113 17 1114
spec 1703 1 1704
= 1697 13
spec 972 5 973
refl 19
law 1708
subst 1706 18 1127 1707 1709
subst 1698 1699 31 1705 1710
= 1 1697
+ 1285 1
+ 102 25
= 1713 1714
= 1086 1064
all 1716
spec 23 17 226
spec 1717 5 1718
spec 1715 1 1719
subst 1712 19 20 1720 1709
subst 1696 19 31 1711 1721
gen 1722
gen 1723
gen 1724
mp 35 1694 1725
intro 1726
+ 17 13
+ 553 17
= 1 1729
spec 1717 1 1718
spec 1112 5 1731
refl 26
law 1733
subst 1730 26 1728 1732 1734
= 1695 103
refl 20
law 1737
subst 1736 8 13 877 1738
subst 1696 1728 26 1735 1739
subst 1698 20 26 1740 1720
gen 1741
gen 1742
gen 1743
mp 30 1727 1744
intro 1745
+ 18 134
+ 17 843
= 1747 1748
imp 21 1749
all 1750
+ 8 0
+ 5 611
= 1752 1753
ind 21
+ 18 0
= 1756 1
= 18 25
= 1 613
refl 611
law 1760
subst 1759 611 1 617 1761
refl 8
law 1763
subst 1758 1 611 1762 1764
add0 8
law 1766
subst 1757 8 1753 1765 1767
mp 1754 1755 1768
+ 1285 6
= 1770 1
s 19
s 1697
= 1773 1
s 20
s 1695
= 1776 1
+ 17 9
+ 102 1365
= 1779 103
= 1 857
subst 1781 843 9 1415 925
refl 1778
law 1783
subst 1780 9 843 1782 1784
= 1 1779
addS 17 8
law 1787
subst 1786 1778 1775 1788 1784
subst 1777 1778 1748 1785 1789
= 1773 134
refl 1772
law 1792
subst 1791 19 20 226 1793
subst 1774 1775 1748 1790 1794
addS 18 1
law 1796
subst 1771 1772 1748 1795 1797
intro 1798
gen 1799
mp 1751 1769 1800
gen 1801
gen 1802
mp 24 1746 1803
intro 1804
+ 134 5
= 843 1806
imp 14 1807
all 1808
= 611 2
ind 14
+ 0 5
= 1 1812
refl 2
law 1814
subst 1813 2 1 1186 1815
subst 1174 1 2 1816 617
mp 1810 1811 1817
= 1365 1
s 13
+ 6 17
= 1 1821
spec 11 1 226
spec 10 5 1823
refl 1806
law 1825
subst 1822 1806 1820 1824 1826
= 1365 134
refl 9
law 1829
subst 1828 8 13 226 1830
subst 1819 1820 1806 1827 1831
subst 858 9 1806 1832 1415
intro 1833
gen 1834
mp 1809 1818 1835
gen 1836
mp 16 1805 1837
intro 1838
+ 6 134
s 843
= 1840 1841
imp 10 1842
all 1843
+ 134 0
= 1845 612
ind 10
+ 6 0
= 1848 1
subst 807 1 611 1762 832
add0 134
law 1851
subst 1849 134 612 1850 1852
mp 1846 1847 1853
+ 117 6
= 1855 1
s 7
s 859
= 1858 1
s 9
s 1365
= 1861 134
refl 1860
law 1863
subst 1862 9 843 1782 1864
= 1858 134
refl 1857
law 1867
subst 1866 7 9 226 1868
subst 1859 1860 1841 1865 1869
addS 6 1
law 1871
subst 1856 1857 1841 1870 1872
intro 1873
gen 1874
mp 1844 1854 1875
gen 1876
mp 12 1839 1877
intro 1878
+ 0 134
= 1880 134
imp 3 1881
all 1882
+ 0 0
= 1884 0
ind 3
add0 0
law 1887
mp 1885 1886 1888
+ 0 6
= 1890 1
s 2
s 1812
= 1893 134
refl 1892
law 1895
subst 1894 2 1 226 1896
addS 0 1
law 1898
subst 1891 1892 134 1897 1899
intro 1900
gen 1901
mp 1883 1889 1902
mp 4 1879 1903"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 5 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ ((∃ n3 : Nat, ((n1 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → (n1 = n2)))))) :=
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
