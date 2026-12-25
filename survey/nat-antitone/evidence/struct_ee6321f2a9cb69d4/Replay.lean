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
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
= 4 11
imp 12 7
all 13
imp 14 7
+ 5 3
= 16 11
imp 17 7
all 18
imp 19 7
v n3
+ 21 3
= 22 1
imp 23 7
all 24
imp 25 7
= 11 0
imp 26 27
v n5
+ 29 3
= 30 1
imp 31 7
all 32
imp 33 7
imp 34 27
= 4 21
imp 36 7
all 37
imp 38 7
= 4 29
imp 40 7
all 41
imp 42 7
s 11
= 44 21
* 1 11
s 46
= 4 47
imp 48 7
all 49
imp 50 7
* 3 47
+ 52 1
= 5 53
imp 54 7
all 55
imp 56 7
imp 57 7
imp 51 58
imp 59 7
s 5
+ 61 3
v n6
= 62 63
imp 64 7
all 65
imp 66 7
+ 44 3
* 61 21
s 69
= 68 70
imp 71 7
all 72
imp 73 7
v n4
* 3 70
+ 76 11
= 75 77
imp 78 7
all 79
imp 80 7
imp 81 7
imp 74 82
imp 83 7
v n9
* 11 85
s 86
+ 87 3
s 61
* 89 21
s 90
= 88 91
imp 92 7
all 93
imp 94 7
* 3 91
+ 96 86
= 75 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 84 104
imp 67 105
all 106
all 107
s 21
+ 109 3
s 75
* 111 11
s 112
= 110 113
imp 114 7
all 115
imp 116 7
* 3 113
+ 118 21
= 5 119
imp 120 7
all 121
imp 122 7
imp 123 7
imp 117 124
imp 125 7
imp 126 7
imp 108 127
imp 128 7
imp 129 7
imp 60 130
imp 131 7
imp 132 7
all 133
imp 134 7
imp 135 7
all 136
imp 137 7
v n7
= 68 139
imp 140 7
all 141
imp 142 7
+ 139 3
* 11 29
= 144 145
imp 146 7
all 147
imp 148 7
imp 149 7
imp 143 150
imp 151 7
imp 152 7
imp 138 153
imp 154 7
imp 155 7
imp 45 156
imp 157 7
imp 158 7
all 159
imp 160 7
imp 161 7
all 162
imp 163 7
imp 43 164
imp 39 165
imp 166 7
imp 35 167
imp 168 7
imp 169 7
imp 28 170
imp 171 7
+ 75 3
= 173 1
imp 174 7
all 175
imp 176 7
= 3 0
imp 177 178
imp 34 178
= 4 75
imp 181 7
all 182
imp 183 7
= 44 5
v n10
* 11 186
s 187
+ 188 3
= 189 91
imp 190 7
all 191
imp 192 7
+ 96 187
= 75 194
imp 195 7
all 196
imp 197 7
imp 198 7
imp 193 199
imp 200 7
imp 84 201
imp 67 202
all 203
all 204
imp 205 127
imp 206 7
imp 207 7
imp 60 208
imp 209 7
imp 210 7
all 211
imp 212 7
imp 213 7
all 214
imp 215 7
* 11 63
= 144 217
imp 218 7
all 219
imp 220 7
imp 221 7
imp 143 222
imp 223 7
imp 224 7
imp 216 225
imp 226 7
imp 227 7
imp 185 228
imp 229 7
imp 230 7
all 231
imp 232 7
imp 233 7
all 234
imp 235 7
imp 43 236
imp 184 237
imp 238 7
imp 180 239
imp 240 7
imp 241 7
imp 179 242
imp 243 7
imp 244 20
imp 172 245
all 246
all 247
imp 20 248
imp 15 249
imp 10 250
all 251
all 252
all 253"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 0
* 20 62
= 85 86
all 87
all 88
all 89
= 11 8
bot
imp 91 92
all 93
imp 94 92
all 95
= 5 8
imp 97 92
all 98
imp 99 92
all 100
= 11 9
imp 102 92
all 103
imp 104 92
all 105
= 8 0
= 28 8
imp 108 92
all 109
imp 110 92
imp 107 111
all 112
all 113
v n3
+ 115 0
= 116 20
imp 117 92
all 118
imp 119 92
= 116 8
imp 121 92
all 122
imp 123 92
imp 111 124
imp 120 125
all 126
all 127
all 128
v n4
+ 130 0
= 131 115
imp 132 92
all 133
imp 134 92
+ 130 20
+ 136 0
+ 115 8
= 137 138
imp 139 92
all 140
imp 141 92
imp 111 142
imp 135 143
all 144
all 145
all 146
all 147
* 130 20
+ 149 0
* 115 8
= 150 151
imp 152 92
all 153
imp 154 92
imp 111 155
imp 135 156
all 157
all 158
all 159
all 160
+ 138 0
= 162 21
imp 163 92
all 164
imp 165 92
imp 166 120
all 167
all 168
all 169
s 20
+ 171 0
= 172 9
imp 173 92
all 174
imp 175 92
imp 111 176
all 177
all 178
= 10 8
imp 180 92
all 181
imp 182 92
imp 183 92
all 184
= 172 8
imp 186 92
all 187
imp 188 92
imp 107 92
imp 189 190
all 191
all 192
= 0 1
imp 194 92
s 0
= 8 196
imp 197 92
all 198
imp 199 92
imp 195 200
all 201
imp 111 92
= 11 20
imp 204 92
all 205
imp 206 92
imp 203 207
all 208
all 209
imp 190 189
imp 111 211
all 212
all 213
imp 207 107
imp 111 215
all 216
all 217
s 54
+ 219 0
* 54 8
s 221
= 220 222
imp 223 92
all 224
imp 225 92
* 0 222
+ 227 54
= 20 228
imp 229 92
all 230
imp 231 92
imp 232 92
imp 226 233
imp 234 92
= 172 1
imp 236 92
all 237
imp 238 92
* 171 115
s 240
= 10 241
imp 242 92
all 243
imp 244 92
* 0 241
+ 246 8
= 130 247
imp 248 92
all 249
imp 250 92
imp 251 92
imp 245 252
imp 253 92
v n5
* 8 255
s 256
+ 257 0
s 171
* 259 115
s 260
= 258 261
imp 262 92
all 263
imp 264 92
* 0 261
+ 266 256
= 130 267
imp 268 92
all 269
imp 270 92
imp 271 92
imp 265 272
imp 273 92
imp 254 274
imp 239 275
all 276
all 277
imp 235 92
imp 278 279
imp 280 92
imp 281 92
imp 235 282
imp 283 92
imp 284 92
all 285
imp 286 92
imp 287 92
all 288
imp 289 92
all 290
+ 54 0
= 292 9
imp 293 92
all 294
imp 295 92
all 296
= 292 20
imp 298 92
all 299
imp 300 92
= 292 8
imp 302 92
all 303
imp 304 92
= 292 72
imp 306 92
all 307
imp 308 92
imp 305 309
imp 301 310
all 311
all 312
* 115 0
= 314 20
imp 315 92
all 316
imp 317 92
= 314 72
imp 319 92
all 320
imp 321 92
imp 318 322
all 323
all 324
all 325
imp 176 111
all 327
all 328
= 28 72
imp 330 92
all 331
imp 332 92
imp 305 333
all 334
all 335
= 11 115
imp 337 92
all 338
imp 339 92
= 62 20
imp 341 92
all 342
imp 343 92
imp 340 344
imp 305 345
all 346
imp 124 92
imp 347 348
imp 349 92
imp 350 92
imp 305 351
imp 352 92
imp 353 92
all 354
imp 355 92
all 356
all 357
s 115
= 10 359
imp 360 92
all 361
imp 362 92
* 359 0
+ 364 8
= 365 20
imp 366 92
all 367
imp 368 92
imp 369 92
imp 363 370
imp 371 92
imp 372 92
all 373
imp 374 92
all 375
all 376
* 241 0
+ 378 8
= 379 130
imp 380 92
all 381
imp 382 92
imp 383 92
imp 245 384
imp 385 92
imp 386 254
all 387
all 388
all 389
all 390
imp 254 92
all 392
imp 393 92
all 394
all 395
all 396
imp 305 200
all 398
* 8 8
* 8 400
s 401
= 61 402
imp 403 92
all 404
imp 405 92
imp 305 406
all 407
* 115 20
* 409 62
* 151 73
= 410 411
all 412
all 413
all 414
all 415
= 292 130
imp 417 92
all 418
imp 419 92
= 11 130
imp 421 92
all 422
imp 423 92
= 62 255
imp 425 92
all 426
imp 427 92
imp 424 428
imp 305 429
all 430
= 28 115
imp 432 92
all 433
imp 434 92
= 10 20
imp 436 92
all 437
imp 438 92
* 171 255
s 440
* 441 8
* 359 255
s 443
* 444 0
s 445
= 442 446
imp 447 92
all 448
imp 449 92
imp 450 92
all 451
imp 452 92
imp 439 453
imp 435 454
imp 431 455
imp 420 456
all 457
all 458
all 459
all 460
s 73
* 8 462
+ 463 0
* 20 464
s 465
s 72
* 467 462
= 466 468
all 469
all 470
all 471
= 62 115
imp 473 92
all 474
imp 475 92
imp 207 476
imp 305 477
all 478
= 10 115
imp 480 92
all 481
imp 482 92
* 9 130
s 484
* 485 0
* 359 130
s 487
* 488 20
s 489
= 486 490
imp 491 92
all 492
imp 493 92
imp 483 494
all 495
imp 496 92
all 497
imp 498 92
imp 479 499
imp 301 500
all 501
all 502
s 364
+ 409 8
* 504 505
+ 20 506
* 0 505
+ 508 20
* 509 359
+ 510 8
= 507 511
all 512
all 513
all 514
all 515
= 172 488
imp 517 92
all 518
imp 519 92
* 0 488
+ 521 20
= 255 522
imp 523 92
all 524
imp 525 92
imp 526 92
imp 520 527
imp 528 92
* 488 0
= 530 8
imp 531 92
all 532
imp 533 92
+ 255 8
= 535 522
imp 536 92
all 537
imp 538 92
imp 539 92
imp 520 540
imp 541 92
imp 534 542
imp 529 543
all 544
all 545
all 546
all 547
all 548
= 292 115
imp 550 92
all 551
imp 552 92
= 62 130
imp 554 92
all 555
imp 556 92
imp 340 557
imp 305 558
all 559
= 8 522
imp 561 92
all 562
imp 563 92
imp 564 92
imp 520 565
imp 566 92
= 172 255
imp 568 92
all 569
imp 570 92
v n6
* 171 572
s 573
= 10 574
imp 575 92
all 576
imp 577 92
v n7
* 0 574
+ 580 8
= 579 581
imp 582 92
all 583
imp 584 92
imp 585 92
imp 578 586
imp 587 92
= 115 581
imp 589 92
all 590
imp 591 92
imp 592 92
imp 578 593
imp 594 92
imp 588 595
imp 571 596
all 597
all 598
imp 599 92
imp 567 600
imp 601 92
imp 602 92
all 603
imp 604 92
imp 340 605
imp 560 606
imp 553 607
all 608
all 609
all 610
all 611
imp 254 424
all 613
all 614
all 615
all 616
imp 203 439
all 618
all 619
s 130
+ 621 0
s 255
= 622 623
imp 624 92
all 625
imp 626 92
* 621 8
+ 628 115
= 629 255
* 621 0
+ 631 20
= 632 255
imp 633 207
imp 630 634
imp 627 635
all 636
all 637
all 638
all 639
all 640
all 641
= 172 359
imp 643 92
all 644
imp 645 92
+ 364 20
= 647 130
imp 648 92
all 649
imp 650 92
imp 651 92
imp 646 652
imp 653 92
= 365 130
imp 655 92
all 656
imp 657 92
imp 658 92
imp 363 659
imp 660 92
imp 661 107
imp 654 662
all 663
all 664
all 665
all 666
imp 254 386
all 668
all 669
all 670
all 671
= 10 488
imp 673 92
all 674
imp 675 92
+ 521 8
= 255 677
imp 678 92
all 679
imp 680 92
imp 681 92
imp 676 682
imp 683 92
imp 684 107
imp 529 685
all 686
all 687
all 688
all 689
all 690
= 131 8
imp 692 92
all 693
imp 694 92
* 171 130
s 696
= 10 697
imp 698 92
all 699
imp 700 92
* 0 697
+ 702 8
= 115 703
imp 704 92
all 705
imp 706 92
imp 707 92
imp 701 708
imp 709 92
imp 588 710
imp 571 711
all 712
all 713
imp 714 92
all 715
imp 716 92
imp 695 717
imp 347 718
imp 305 719
all 720
all 721
all 722
all 723
+ 359 0
s 628
= 725 726
imp 727 92
all 728
imp 729 92
* 0 726
+ 731 115
= 20 732
imp 733 92
all 734
imp 735 92
imp 736 92
imp 730 737
imp 738 92
= 172 572
imp 740 92
all 741
imp 742 92
* 171 579
s 744
= 10 745
imp 746 92
all 747
imp 748 92
v n8
* 0 745
+ 751 8
= 750 752
imp 753 92
all 754
imp 755 92
imp 756 92
imp 749 757
imp 758 92
imp 759 254
imp 743 760
all 761
all 762
imp 763 92
imp 739 764
imp 765 92
imp 766 92
all 767
imp 768 92
imp 769 92
all 770
imp 771 92
all 772
all 773
all 774
all 775
* 171 750
s 777
= 10 778
imp 779 92
all 780
imp 781 92
v n9
* 0 778
+ 784 8
= 783 785
imp 786 92
all 787
imp 788 92
imp 789 92
imp 782 790
imp 791 92
imp 792 588
imp 571 793
all 794
all 795
= 172 115
imp 797 92
all 798
imp 799 92
= 255 703
imp 801 92
all 802
imp 803 92
imp 804 92
imp 701 805
imp 806 92
imp 807 588
imp 800 808
imp 796 809
all 810
all 811
all 812
all 813
all 814
all 815
all 816
* 8 579
s 818
+ 819 0
= 820 261
imp 821 92
all 822
imp 823 92
+ 266 818
= 130 825
imp 826 92
all 827
imp 828 92
imp 829 92
imp 824 830
imp 831 92
imp 254 832
imp 743 833
all 834
all 835
imp 739 92
imp 836 837
imp 838 92
imp 839 92
imp 235 840
imp 841 92
imp 842 92
all 843
imp 844 92
imp 845 92
all 846
imp 847 92
s 572
= 172 849
imp 850 92
all 851
imp 852 92
imp 853 833
all 854
all 855
* 115 255
s 857
+ 858 0
s 621
* 860 8
s 861
= 859 862
imp 863 92
all 864
imp 865 92
* 0 862
+ 867 857
= 20 868
imp 869 92
all 870
imp 871 92
imp 872 92
imp 866 873
imp 874 92
imp 875 92
imp 856 876
imp 877 92
imp 878 92
imp 235 879
imp 880 92
imp 881 92
all 882
imp 883 92
imp 884 92
all 885
imp 886 92
imp 848 887
all 888
all 889
all 890
imp 848 92
all 892
imp 893 92
all 894
all 895
imp 189 92
imp 897 207
all 898
all 899
= 220 115
imp 901 92
all 902
imp 903 92
= 220 20
imp 905 92
all 906
imp 907 92
= 116 54
imp 909 92
all 910
imp 911 92
imp 912 194
= 28 54
imp 914 92
all 915
imp 916 92
imp 917 194
= 9 20
* 8 783
s 920
+ 921 0
= 922 261
imp 923 92
all 924
imp 925 92
+ 266 920
= 130 927
imp 928 92
all 929
imp 930 92
imp 931 92
imp 926 932
imp 933 92
imp 254 934
imp 743 935
all 936
all 937
imp 938 837
imp 939 92
imp 940 92
imp 235 941
imp 942 92
imp 943 92
all 944
imp 945 92
imp 946 92
all 947
imp 948 92
= 10 130
imp 950 92
all 951
imp 952 92
= 131 256
imp 954 92
all 955
imp 956 92
imp 957 92
imp 953 958
imp 959 92
imp 960 92
imp 949 961
imp 962 92
imp 963 92
imp 919 964
imp 965 92
imp 966 92
all 967
imp 968 92
imp 969 92
all 970
imp 971 92
imp 908 972
imp 904 973
imp 974 92
imp 918 975
imp 976 92
imp 977 92
imp 913 978
imp 979 92
imp 980 972
imp 908 981
imp 904 982
all 983
all 984
all 985
= 73 8
imp 987 92
all 988
imp 989 92
imp 195 111
imp 990 991
all 992
all 993
* 8 572
s 995
+ 996 0
= 997 261
imp 998 92
all 999
imp 1000 92
+ 266 995
= 130 1002
imp 1003 92
all 1004
imp 1005 92
imp 1006 92
imp 1001 1007
imp 1008 92
imp 254 1009
imp 239 1010
all 1011
all 1012
= 725 222
imp 1014 92
all 1015
imp 1016 92
+ 227 115
= 20 1018
imp 1019 92
all 1020
imp 1021 92
imp 1022 92
imp 1017 1023
imp 1024 92
imp 1025 92
imp 1013 1026
imp 1027 92
imp 1028 92
imp 235 1029
imp 1030 92
imp 1031 92
all 1032
imp 1033 92
imp 1034 92
all 1035
imp 1036 92
= 0 54
imp 1037 1038
all 1039
all 1040
= 725 862
imp 1042 92
all 1043
imp 1044 92
+ 867 115
= 20 1046
imp 1047 92
all 1048
imp 1049 92
imp 1050 92
imp 1045 1051
imp 1052 92
imp 1053 92
imp 856 1054
imp 1055 92
imp 1056 92
imp 235 1057
imp 1058 92
imp 1059 92
all 1060
imp 1061 92
imp 1062 92
all 1063
imp 1064 92
= 172 579
imp 1066 92
all 1067
imp 1068 92
* 8 750
s 1070
+ 1071 0
= 1072 261
imp 1073 92
all 1074
imp 1075 92
+ 266 1070
= 130 1077
imp 1078 92
all 1079
imp 1080 92
imp 1081 92
imp 1076 1082
imp 1083 92
imp 254 1084
imp 1069 1085
all 1086
all 1087
* 623 8
s 1089
= 725 1090
imp 1091 92
all 1092
imp 1093 92
* 0 1090
+ 1095 115
= 20 1096
imp 1097 92
all 1098
imp 1099 92
imp 1100 92
imp 1094 1101
imp 1102 92
imp 1103 92
imp 1088 1104
imp 1105 92
imp 1106 92
imp 235 1107
imp 1108 92
imp 1109 92
all 1110
imp 1111 92
imp 1112 92
all 1113
imp 1114 92
* 0 115
= 8 1116
imp 1117 92
imp 1115 1118
imp 1119 92
imp 1120 92
all 1121
imp 1122 92
imp 1065 1123
all 1124
all 1125
all 1126
= 622 1090
imp 1128 92
all 1129
imp 1130 92
+ 1095 130
= 20 1132
imp 1133 92
all 1134
imp 1135 92
imp 1136 92
imp 1131 1137
imp 1138 92
imp 1139 92
imp 1088 1140
imp 1141 92
imp 1142 92
imp 235 1143
imp 1144 92
imp 1145 92
all 1146
imp 1147 92
imp 1148 92
all 1149
imp 1150 92
imp 1115 107
imp 1151 1152
all 1153
all 1154
all 1155
all 1156
+ 750 572
= 172 1158
imp 1159 92
all 1160
imp 1161 92
imp 1162 935
all 1163
all 1164
* 255 115
s 1166
+ 1167 0
+ 572 130
s 1169
* 1170 8
s 1171
= 1168 1172
imp 1173 92
all 1174
imp 1175 92
* 0 1172
+ 1177 1166
= 20 1178
imp 1179 92
all 1180
imp 1181 92
imp 1182 92
imp 1176 1183
imp 1184 92
imp 1185 92
imp 1165 1186
imp 1187 92
imp 1188 92
imp 235 1189
imp 1190 92
imp 1191 92
all 1192
imp 1193 92
imp 1194 92
all 1195
imp 1196 92
imp 949 1197
all 1198
all 1199
imp 848 1200
all 1201
all 1202
all 1203
= 172 750
imp 1205 92
all 1206
imp 1207 92
imp 1208 935
all 1209
all 1210
* 849 8
s 1212
= 622 1213
imp 1214 92
all 1215
imp 1216 92
* 0 1213
+ 1218 130
= 20 1219
imp 1220 92
all 1221
imp 1222 92
imp 1223 92
imp 1217 1224
imp 1225 92
imp 1226 92
imp 1211 1227
imp 1228 92
imp 1229 92
imp 235 1230
imp 1231 92
imp 1232 92
all 1233
imp 1234 92
imp 1235 92
all 1236
imp 1237 92
imp 1069 935
all 1239
all 1240
imp 1241 1104
imp 1242 92
imp 1243 92
imp 235 1244
imp 1245 92
imp 1246 92
all 1247
imp 1248 92
imp 1249 92
all 1250
imp 1251 92
imp 1252 990
imp 1238 1253
imp 135 1254
all 1255
all 1256
all 1257
all 1258
all 1259
imp 848 305
all 1261
all 1262
imp 305 1263
all 1264
= 292 255
imp 1266 92
all 1267
imp 1268 92
imp 1252 111
imp 1238 1270
imp 135 1271
imp 1269 1272
all 1273
all 1274
all 1275
all 1276
all 1277
imp 980 194
imp 917 1279
all 1280
all 1281
all 1282
imp 912 1279
all 1284
all 1285
all 1286
+ 255 0
= 1288 54
imp 1289 92
all 1290
imp 1291 92
= 20 1
imp 1292 1293
= 131 54
imp 1295 92
all 1296
imp 1297 92
imp 1298 1293
= 220 255
imp 1300 92
all 1301
imp 1302 92
= 220 130
imp 1304 92
all 1305
imp 1306 92
= 9 130
v n11
* 8 1309
s 1310
+ 1311 0
= 1312 261
imp 1313 92
all 1314
imp 1315 92
+ 266 1310
= 130 1317
imp 1318 92
all 1319
imp 1320 92
imp 1321 92
imp 1316 1322
imp 1323 92
imp 254 1324
imp 743 1325
all 1326
all 1327
imp 1328 837
imp 1329 92
imp 1330 92
imp 235 1331
imp 1332 92
imp 1333 92
all 1334
imp 1335 92
imp 1336 92
all 1337
imp 1338 92
= 10 572
imp 1340 92
all 1341
imp 1342 92
+ 572 0
= 1344 818
imp 1345 92
all 1346
imp 1347 92
imp 1348 92
imp 1343 1349
imp 1350 92
imp 1351 92
imp 1339 1352
imp 1353 92
imp 1354 92
imp 1308 1355
imp 1356 92
imp 1357 92
all 1358
imp 1359 92
imp 1360 92
all 1361
imp 1362 92
imp 1307 1363
imp 1303 1364
imp 1365 92
imp 1299 1366
imp 1367 92
imp 1368 92
imp 1294 1369
imp 1370 92
imp 949 953
imp 800 1372
imp 1371 1373
all 1374
all 1375
all 1376
all 1377
all 1378
imp 695 120
imp 949 1380
imp 1371 1381
all 1382
all 1383
all 1384
all 1385
all 1386
imp 949 695
imp 120 1388
imp 1371 1389
imp 1303 1390
all 1391
all 1392
all 1393
all 1394
all 1395
imp 1241 1140
imp 1397 92
imp 1398 92
imp 235 1399
imp 1400 92
imp 1401 92
all 1402
imp 1403 92
imp 1404 92
all 1405
imp 1406 92
imp 1115 111
imp 1407 1408
all 1409
all 1410
all 1411
imp 111 1412
all 1413
all 1414
= 131 255
imp 1416 92
all 1417
imp 1418 92
= 8 1
imp 1292 1420
imp 912 1420
= 9 115
= 10 255
imp 1424 92
all 1425
imp 1426 92
= 1288 818
imp 1428 92
all 1429
imp 1430 92
imp 1431 92
imp 1427 1432
imp 1433 92
imp 1434 92
imp 1339 1435
imp 1436 92
imp 1437 92
imp 1423 1438
imp 1439 92
imp 1440 92
all 1441
imp 1442 92
imp 1443 92
all 1444
imp 1445 92
imp 904 1446
imp 1303 1447
imp 1448 92
imp 1422 1449
imp 1450 92
imp 1451 92
imp 1421 1452
imp 1453 92
imp 1298 194
v n10
* 8 1456
s 1457
+ 1458 0
= 1459 261
imp 1460 92
all 1461
imp 1462 92
+ 266 1457
= 130 1464
imp 1465 92
all 1466
imp 1467 92
imp 1468 92
imp 1463 1469
imp 1470 92
imp 254 1471
imp 743 1472
all 1473
all 1474
imp 1475 837
imp 1476 92
imp 1477 92
imp 235 1478
imp 1479 92
imp 1480 92
all 1481
imp 1482 92
imp 1483 92
all 1484
imp 1485 92
= 1288 995
imp 1487 92
all 1488
imp 1489 92
imp 1490 92
imp 1427 1491
imp 1492 92
imp 1493 92
imp 1486 1494
imp 1495 92
imp 1496 92
imp 919 1497
imp 1498 92
imp 1499 92
all 1500
imp 1501 92
imp 1502 92
all 1503
imp 1504 92
imp 904 1505
imp 1307 1506
imp 1507 92
imp 913 1508
imp 1509 92
imp 1510 92
imp 1455 1511
imp 1512 92
imp 1513 111
imp 1454 1514
imp 1419 1515
imp 1307 1516
all 1517
all 1518
all 1519
all 1520
all 1521
all 1515
all 1523
imp 435 1524
imp 908 1525
all 1526
all 1527
all 1528
= 115 8
= 20 0
+ 115 20
= 1532 11
imp 1531 1533
imp 1530 1534
all 1535
all 1536
all 1537
all 1538
= 196 292
all 1540
* 1 20
+ 1542 0
= 8 1543
imp 107 1544
all 1545
all 1546
all 1547
+ 572 255
= 1549 20
+ 130 115
= 1551 8
* 572 0
+ 1553 130
* 255 0
+ 1555 115
+ 1554 1556
+ 73 8
= 1557 1558
imp 1552 1559
imp 1550 1560
all 1561
all 1562
all 1563
all 1564
all 1565
all 1566
all 1567
imp 1298 1420
imp 1423 1497
imp 1570 92
imp 1571 92
all 1572
imp 1573 92
imp 1574 92
all 1575
imp 1576 92
imp 904 1577
imp 1307 1578
imp 1579 92
imp 1422 1580
imp 1581 92
imp 1582 92
imp 1569 1583
imp 1584 92
imp 1292 194
imp 919 1438
imp 1587 92
imp 1588 92
all 1589
imp 1590 92
imp 1591 92
all 1592
imp 1593 92
imp 904 1594
imp 1303 1595
imp 1596 92
imp 913 1597
imp 1598 92
imp 1599 92
imp 1586 1600
imp 1601 92
imp 1602 111
imp 1585 1603
all 1604
all 1605
imp 120 1606
imp 904 1607
hyp
spec 1528 0 1609
spec 1527 8 1610
spec 1608 20 1611
imp 917 92
imp 348 483
spec 619 8 1609
spec 1614 54 1615
+ 20 54
s 1617
+ 1618 0
= 1619 1617
imp 1620 92
all 1621
imp 1622 92
+ 8 54
spec 184 1624 1609
+ 219 20
+ 1626 0
= 1627 1617
imp 1628 92
all 1629
imp 1630 92
= 1619 1626
imp 1632 92
all 1633
imp 1634 92
+ 115 54
s 1636
+ 1637 0
+ 219 115
= 1638 1639
imp 1640 92
all 1641
imp 1642 92
+ 1639 0
= 1644 8
imp 1645 92
all 1646
imp 1647 92
= 1638 8
imp 1649 92
all 1650
imp 1651 92
imp 1648 1652
imp 1643 1653
+ 130 54
s 1655
+ 1656 0
= 1657 20
imp 1658 92
all 1659
imp 1660 92
= 1657 8
imp 1662 92
all 1663
imp 1664 92
imp 111 1665
imp 1661 1666
all 1667
+ 219 8
s 1624
spec 128 1670 1609
spec 1668 1669 1671
spec 1654 1624 1672
+ 1670 1
= 1674 1669
spec 1633 1 1609
+ 1618 1
= 1677 0
+ 1542 219
+ 221 1679
+ 51 1680
= 0 1626
= 1626 0
* 1 8
+ 1684 1679
+ 51 1685
+ 1542 1
+ 221 1687
+ 51 1688
+ 1686 1689
+ 1685 1688
= 1691 1680
+ 1 1
= 1693 1
* 1 115
+ 1695 219
+ 1542 1696
* 54 20
+ 1695 1
+ 1698 1699
+ 1697 1700
+ 1698 1696
= 1701 1702
+ 51 1697
+ 51 1700
+ 1704 1705
+ 51 1702
= 1706 1707
imp 1703 1708
imp 1694 1709
* 1 130
+ 1711 219
+ 1695 1712
* 54 115
+ 1711 1
+ 1714 1715
+ 1713 1716
= 1717 8
+ 51 1713
+ 51 1716
+ 1719 1720
+ 51 8
= 1721 1722
imp 1718 1723
imp 1694 1724
all 1725
= 1693 20
* 1 255
+ 1728 219
+ 1711 1729
* 54 130
+ 1728 1
+ 1731 1732
+ 1730 1733
= 1734 8
+ 51 1730
+ 51 1733
+ 1736 1737
= 1738 1558
imp 1735 1739
imp 1727 1740
all 1741
all 1742
* 1 572
+ 1744 219
+ 1728 1745
+ 1746 115
= 1747 8
+ 51 1746
+ 51 115
+ 1749 1750
= 1751 1558
imp 1748 1752
imp 1727 1753
all 1754
all 1755
all 1756
+ 51 130
+ 1758 1750
= 1759 1558
imp 1552 1760
imp 1727 1761
all 1762
all 1763
all 1764
all 1765
+ 1 255
= 1767 20
+ 1758 1556
= 1769 1558
imp 1552 1770
imp 1768 1771
all 1772
all 1773
all 1774
all 1775
all 1776
spec 1567 1 1609
spec 1777 1 1778
spec 1766 1685 1779
spec 1757 1688 1780
spec 1743 1 1781
spec 1726 1680 1782
spec 1710 0 1783
spec 3 1 1609
mp 1694 1784 1785
+ 1679 1687
= 1787 1679
+ 1 54
= 1789 54
+ 1696 1699
= 1791 1696
+ 51 1696
+ 58 1699
+ 1793 1794
+ 58 1696
= 1795 1796
imp 1792 1797
imp 1790 1798
+ 1712 1715
= 1800 8
+ 51 1712
+ 58 1715
+ 1802 1803
+ 58 8
= 1804 1805
imp 1801 1806
imp 1790 1807
all 1808
= 1789 20
+ 1729 1732
= 1811 8
+ 51 1729
+ 58 1732
+ 1813 1814
= 1815 1558
imp 1812 1816
imp 1810 1817
all 1818
all 1819
+ 1745 115
= 1821 8
+ 51 1745
+ 58 115
+ 1823 1824
= 1825 1558
imp 1822 1826
imp 1810 1827
all 1828
all 1829
all 1830
+ 1758 1824
= 1832 1558
imp 1552 1833
imp 1810 1834
all 1835
all 1836
all 1837
all 1838
spec 1777 54 1778
spec 1839 1679 1840
spec 1831 1687 1841
spec 1820 54 1842
spec 1809 1679 1843
spec 1799 8 1844
spec 6 54 1609
mp 1790 1845 1846
+ 219 1
= 1848 219
+ 51 219
+ 51 1
+ 1850 1851
= 1852 1850
imp 1849 1853
imp 1694 1854
= 1848 8
= 1852 1722
imp 1856 1857
imp 1694 1858
all 1859
= 1852 1558
imp 1856 1861
imp 1727 1862
all 1863
all 1864
= 1639 8
+ 1850 1750
= 1867 1558
imp 1866 1868
imp 1727 1869
all 1870
all 1871
all 1872
spec 1766 219 1779
spec 1873 1 1874
spec 1865 1 1875
spec 1860 219 1876
spec 1855 20 1877
mp 1694 1878 1785
spec 3 219 1609
mp 1849 1879 1880
mp 1788 1847 1881
mp 1692 1786 1882
= 8 1689
= 219 1686
+ 1684 1697
= 219 1886
+ 1886 0
= 1626 1888
imp 1531 1889
imp 1887 1890
= 219 8
= 115 0
= 1639 11
imp 1893 1894
imp 1892 1895
all 1896
= 1626 11
imp 1531 1898
imp 1892 1899
all 1900
all 1901
spec 1538 219 1609
spec 1902 8 1903
spec 1897 1686 1904
spec 1891 1689 1905
= 219 0
+ 54 54
= 1908 0
+ 1542 54
+ 1684 1910
+ 51 1911
+ 1912 1912
+ 1911 1911
= 1914 1685
+ 1695 54
+ 1542 1916
+ 1917 1917
= 1918 1697
+ 51 1917
+ 1920 1920
= 1921 1704
imp 1919 1922
imp 1694 1923
+ 1711 54
+ 1695 1925
+ 1926 1926
= 1927 8
+ 51 1926
+ 1929 1929
= 1930 1722
imp 1928 1931
imp 1694 1932
all 1933
+ 1728 54
+ 1711 1935
+ 1936 1936
= 1937 8
+ 51 1936
+ 1939 1939
= 1940 1558
imp 1938 1941
imp 1727 1942
all 1943
all 1944
+ 1744 54
+ 1728 1946
+ 1947 115
= 1948 8
+ 51 1947
+ 1950 1750
= 1951 1558
imp 1949 1952
imp 1727 1953
all 1954
all 1955
all 1956
spec 1766 1911 1779
spec 1957 1911 1958
spec 1945 1 1959
spec 1934 1685 1960
spec 1924 0 1961
mp 1694 1962 1785
+ 1910 1910
= 1964 1679
+ 1916 1916
= 1966 1696
+ 51 1916
+ 1968 1968
= 1969 1793
imp 1967 1970
imp 1694 1971
+ 1925 1925
= 1973 8
+ 51 1925
+ 1975 1975
= 1976 1722
imp 1974 1977
imp 1694 1978
all 1979
+ 1935 1935
= 1981 8
+ 51 1935
+ 1983 1983
= 1984 1558
imp 1982 1985
imp 1727 1986
all 1987
all 1988
+ 1946 115
= 1990 8
+ 51 1946
+ 1992 1750
= 1993 1558
imp 1991 1994
imp 1727 1995
all 1996
all 1997
all 1998
spec 1766 1910 1779
spec 1999 1910 2000
spec 1989 1 2001
spec 1980 1679 2002
spec 1972 8 2003
mp 1694 2004 1785
= 1908 219
+ 51 54
+ 2007 2007
= 2008 1850
imp 2006 2009
imp 1694 2010
= 1908 8
= 2008 1722
imp 2012 2013
imp 1694 2014
all 2015
= 2008 1558
imp 2012 2017
imp 1727 2018
all 2019
all 2020
+ 54 115
= 2022 8
+ 2007 1750
= 2024 1558
imp 2023 2025
imp 1727 2026
all 2027
all 2028
all 2029
spec 1766 54 1779
spec 2030 54 2031
spec 2021 1 2032
spec 2016 219 2033
spec 2011 20 2034
mp 1694 2035 1785
+ 54 1
s 2037
= 2038 196
spec 3 54 1609
refl 2038
law 2041
subst 2039 2037 54 2040 2042
addS 54 1
law 2044
subst 1909 2038 219 2043 2045
mp 2006 2036 2046
mp 1965 2005 2047
mp 1915 1963 2048
= 54 1912
+ 1684 1917
= 54 2051
= 54 0
+ 2051 0
= 1908 2054
imp 2053 2055
imp 2052 2056
= 54 8
= 1908 11
imp 2053 2059
imp 2058 2060
all 2061
+ 54 20
= 2063 11
imp 1531 2064
imp 2058 2065
all 2066
all 2067
spec 1538 54 1609
spec 2068 54 2069
spec 2062 1912 2070
spec 2057 1912 2071
= 54 1911
+ 1684 0
= 54 2074
imp 2053 2075
spec 1547 0 1609
spec 1546 54 2077
spec 2076 1911 2078
= 54 1910
= 54 1543
imp 2053 2081
+ 1695 0
= 8 2083
imp 107 2084
all 2085
spec 1547 8 1609
spec 2086 54 2087
spec 2082 1910 2088
= 54 54
= 54 2083
imp 2053 2091
+ 1711 0
= 8 2093
imp 107 2094
all 2095
spec 1547 20 1609
spec 2096 54 2097
spec 2092 54 2098
refl 54
law 2100
mp 2090 2099 2101
mp 2080 2089 2102
mp 2073 2079 2103
mp 2050 2072 2104
mp 2050 2105 2104
subst 1909 1913 1686 2049 2106
spec 1540 54 1609
subst 1907 1908 1686 2107 2108
mp 1885 1906 2109
+ 1684 1700
= 0 2111
= 2111 0
+ 1 8
spec 6 8 1609
+ 1 1688
+ 1 1700
= 2117 5
= 1700 0
+ 8 1
add0 8
law 2121
+ 8 1687
+ 20 1699
= 2124 28
= 1699 0
add0 1
law 2127
= 1699 2
spec 52 20 1609
refl 1687
law 2131
subst 2129 1542 1 2130 2132
subst 2126 1693 1 2128 2133
refl 2123
law 2135
subst 2125 1687 1 2134 2136
+ 0 1699
= 1700 2138
spec 59 8 1609
refl 1688
law 2141
subst 2139 221 8 2140 2142
subst 2119 2123 2120 2137 2143
subst 2119 2120 8 2122 2144
refl 2116
law 2146
subst 2118 1688 8 2145 2147
+ 0 1700
= 2111 2149
spec 52 0 1609
refl 1689
law 2152
subst 2150 51 1 2151 2153
subst 2113 2116 2114 2148 2154
subst 2113 2114 8 2115 2155
subst 2112 1689 8 2156 2153
mp 1884 2110 2157
subst 1683 1690 1681 1883 2158
refl 1669
law 2160
subst 1682 1669 1681 2159 2161
+ 1684 1687
+ 51 2163
+ 1681 2164
+ 1680 2163
= 2166 1680
+ 1542 1699
+ 1702 2168
= 2169 1702
+ 51 2168
+ 1707 2171
= 2172 1707
imp 2170 2173
imp 1694 2174
+ 1714 1712
+ 1695 1715
+ 2176 2177
= 2178 8
+ 51 2176
+ 51 2177
+ 2180 2181
= 2182 1722
imp 2179 2183
imp 1694 2184
all 2185
+ 1731 1729
+ 1711 1732
+ 2187 2188
= 2189 8
+ 51 2187
+ 51 2188
+ 2191 2192
= 2193 1558
imp 2190 2194
imp 1727 2195
all 2196
all 2197
* 54 255
+ 2199 1745
+ 2200 115
= 2201 8
+ 51 2200
+ 2203 1750
= 2204 1558
imp 2202 2205
imp 1727 2206
all 2207
all 2208
all 2209
spec 1766 1680 1779
spec 2210 2163 2211
spec 2198 1 2212
spec 2186 1680 2213
spec 2175 0 2214
mp 1694 2215 1785
= 2037 54
+ 51 1699
+ 1796 2218
= 2219 1796
imp 1792 2220
imp 2217 2221
+ 58 1712
+ 51 1715
+ 2223 2224
= 2225 1805
imp 1801 2226
imp 2217 2227
all 2228
= 2037 20
+ 58 1729
+ 51 1732
+ 2231 2232
= 2233 1558
imp 1812 2234
imp 2230 2235
all 2236
all 2237
+ 58 1745
+ 2239 1750
= 2240 1558
imp 1822 2241
imp 2230 2242
all 2243
all 2244
all 2245
+ 58 130
+ 2247 1750
= 2248 1558
imp 1552 2249
imp 2230 2250
all 2251
all 2252
all 2253
all 2254
+ 54 255
= 2256 20
+ 2247 1556
= 2258 1558
imp 1552 2259
imp 2257 2260
all 2261
all 2262
all 2263
all 2264
all 2265
spec 1567 54 1609
spec 2266 1 2267
spec 2255 1679 2268
spec 2246 1687 2269
spec 2238 54 2270
spec 2229 1679 2271
spec 2222 8 2272
mp 2217 2273 2040
mp 1788 2274 1881
mp 2167 2216 2275
= 1 2164
= 1670 1681
+ 1684 1702
= 1618 2279
= 1 0
+ 2279 0
= 1677 2282
imp 2281 2283
imp 2280 2284
= 1637 8
+ 1637 1
= 2287 11
imp 2281 2288
imp 2286 2289
all 2290
= 1656 8
+ 1656 20
= 2293 11
imp 1531 2294
imp 2292 2295
all 2296
all 2297
spec 1538 1670 1609
spec 2298 1 2299
spec 2291 1681 2300
spec 2285 2164 2301
= 1618 0
+ 54 1624
+ 54 1617
= 2305 0
+ 221 1910
+ 51 2307
+ 1912 2308
+ 1911 2307
= 2310 1680
+ 1698 1916
+ 1917 2312
= 2313 1702
+ 51 2312
+ 1920 2315
= 2316 1707
imp 2314 2317
imp 1694 2318
+ 1714 1925
+ 1926 2320
= 2321 8
+ 51 2320
+ 1929 2323
= 2324 1722
imp 2322 2325
imp 1694 2326
all 2327
+ 1731 1935
+ 1936 2329
= 2330 8
+ 51 2329
+ 1939 2332
= 2333 1558
imp 2331 2334
imp 1727 2335
all 2336
all 2337
spec 1957 2307 1958
spec 2338 1 2339
spec 2328 1680 2340
spec 2319 0 2341
mp 1694 2342 1785
+ 58 1916
+ 1968 2344
= 2345 1796
imp 1967 2346
imp 1790 2347
+ 58 1925
+ 1975 2349
= 2350 1805
imp 1974 2351
imp 1790 2352
all 2353
+ 58 1935
+ 1983 2355
= 2356 1558
imp 1982 2357
imp 1810 2358
all 2359
all 2360
+ 1992 1824
= 2362 1558
imp 1991 2363
imp 1810 2364
all 2365
all 2366
all 2367
spec 1839 1910 1840
spec 2368 1910 2369
spec 2361 54 2370
spec 2354 1679 2371
spec 2348 8 2372
mp 1790 2373 1846
mp 1965 2374 2047
mp 2311 2343 2375
= 1624 2308
= 1617 0
= 2305 2054
imp 2378 2379
imp 2052 2380
= 1636 0
+ 54 1636
= 2383 11
imp 2382 2384
imp 2058 2385
all 2386
spec 2068 1624 2069
spec 2387 1912 2388
spec 2381 2308 2389
mp 2050 2390 2104
+ 1689 1912
+ 1688 1911
= 2393 2307
+ 1700 1917
= 2395 2312
+ 1705 1920
= 2397 2315
imp 2396 2398
imp 1694 2399
+ 1716 1926
= 2401 8
+ 1720 1929
= 2403 1722
imp 2402 2404
imp 1694 2405
all 2406
+ 1733 1936
= 2408 8
+ 1737 1939
= 2410 1558
imp 2409 2411
imp 1727 2412
all 2413
all 2414
+ 1744 1
+ 2199 2416
+ 2417 115
= 2418 8
+ 51 2417
+ 2420 1750
= 2421 1558
imp 2419 2422
imp 1727 2423
all 2424
all 2425
all 2426
spec 1766 1688 1779
spec 2427 1911 2428
spec 2415 1 2429
spec 2407 2307 2430
spec 2400 0 2431
mp 1694 2432 1785
+ 1687 1910
= 2434 1910
+ 1699 1916
= 2436 1916
+ 1794 1968
= 2438 2344
imp 2437 2439
imp 2217 2440
+ 1715 1925
= 2442 8
+ 1803 1975
= 2444 1805
imp 2443 2445
imp 2217 2446
all 2447
+ 1732 1935
= 2449 8
+ 1814 1983
= 2451 1558
imp 2450 2452
imp 2230 2453
all 2454
all 2455
+ 2416 115
= 2457 8
+ 58 2416
+ 2459 1750
= 2460 1558
imp 2458 2461
imp 2230 2462
all 2463
all 2464
all 2465
spec 2255 1687 2268
spec 2466 1910 2467
spec 2456 54 2468
spec 2448 1910 2469
spec 2441 8 2470
mp 2217 2471 2040
+ 1851 2007
= 2473 2007
imp 1790 2474
imp 1694 2475
= 1789 8
= 2473 1722
imp 2477 2478
imp 1694 2479
all 2480
= 2473 1558
imp 2477 2482
imp 1727 2483
all 2484
all 2485
+ 1 115
= 2487 8
+ 1851 1750
= 2489 1558
imp 2488 2490
imp 1727 2491
all 2492
all 2493
all 2494
spec 1766 1 1779
spec 2495 54 2496
spec 2486 1 2497
spec 2481 54 2498
spec 2476 20 2499
mp 1694 2500 1785
mp 1790 2501 1846
mp 2435 2472 2502
mp 2394 2433 2503
= 20 2111
+ 2111 0
= 1617 2506
imp 2053 2507
imp 2505 2508
= 1636 11
imp 2053 2510
imp 1530 2511
all 2512
= 130 8
= 136 11
imp 1531 2515
imp 2514 2516
all 2517
all 2518
spec 1538 8 1609
spec 2519 54 2520
spec 2513 1689 2521
spec 2509 1912 2522
mp 1884 2523 2157
mp 2050 2524 2104
subst 2378 2392 2308 2504 2525
mp 2377 2391 2526
subst 2306 2309 1681 2376 2527
spec 1540 1624 1609
subst 2303 2304 1681 2528 2529
mp 2278 2302 2530
= 1 2163
= 1 2074
imp 2281 2533
spec 1546 1 2077
spec 2534 2163 2535
= 1 1687
= 1 1543
imp 2281 2538
spec 2086 1 2087
spec 2539 1687 2540
= 1 1
= 1 2083
imp 2281 2543
spec 2096 1 2097
spec 2544 1 2545
refl 1
law 2547
mp 2542 2546 2548
mp 2537 2541 2549
mp 2532 2536 2550
mp 2277 2531 2551
subst 1678 2165 1681 2276 2552
subst 1678 1681 1669 2162 2553
mp 1675 1676 2554
intro 2555
mp 1635 1673 2556
= 1644 138
imp 2558 92
all 2559
imp 2560 92
imp 124 2561
imp 904 2562
+ 130 8
= 1627 2564
imp 2565 92
all 2566
imp 2567 92
imp 111 2568
imp 1307 2569
all 2570
= 1627 138
imp 2572 92
all 2573
imp 2574 92
imp 111 2575
imp 904 2576
all 2577
all 2578
spec 147 219 1609
spec 2579 8 2580
spec 2571 8 2581
spec 2563 54 2582
mp 908 2583 1609
mp 917 2584 1609
mp 1631 2557 2585
mp 1623 1625 2586
intro 2587
mp 1613 1616 2588
mp 908 1612 2589
mp 111 2590 1609
intro 2591
intro 2592
intro 2593
gen 2594
gen 2595
gen 2596
intro 2597
* 579 8
+ 2599 255
* 572 8
+ 2601 130
+ 2600 2602
= 2603 0
* 1549 0
+ 2605 1551
+ 579 572
* 2607 8
+ 255 130
+ 2608 2609
= 2610 0
+ 73 1551
+ 151 2609
+ 151 0
= 2613 2614
refl 2612
law 2616
subst 2615 1551 8 1609 2617
+ 67 2609
= 2610 2619
refl 2606
law 2621
subst 2620 1549 20 1609 2622
subst 2611 2612 1558 2618 2623
* 0 255
* 0 572
+ 115 130
+ 2626 2627
+ 2625 2628
= 0 2610
+ 2625 2626
+ 2631 2627
+ 995 818
+ 2633 0
+ 818 0
+ 995 2635
= 2634 2636
* 20 579
+ 2638 8
+ 2639 0
+ 2638 11
= 2640 2641
all 2642
spec 26 2625 1609
spec 2643 2626 2644
spec 2637 2627 2645
+ 2631 1551
+ 2633 2609
= 2648 2634
+ 0 255
= 1288 2650
spec 18 130 1609
spec 2651 115 2652
refl 2647
law 2654
subst 2649 1551 2627 2653 2655
+ 0 2609
= 2610 2657
= 2608 0
+ 255 572
* 2660 0
+ 572 579
* 2662 8
= 2663 0
+ 1555 1553
+ 2601 2599
= 2666 0
+ 2625 1553
+ 995 2599
+ 995 0
= 2669 2670
* 579 0
* 0 579
= 2672 2673
spec 69 572 1609
spec 2674 0 2675
refl 2668
law 2677
subst 2671 1553 2626 2676 2678
+ 0 2599
= 2666 2680
= 1553 2626
spec 69 255 1609
spec 2682 0 2683
refl 2665
law 2685
subst 2681 1555 2625 2684 2686
subst 2667 2668 2631 2679 2687
* 2662 0
+ 1553 2672
= 2689 2690
+ 579 8
* 2692 0
+ 2672 62
= 2693 2694
all 2695
spec 83 255 1609
spec 2696 572 2697
spec 2691 0 2698
subst 2664 2665 2631 2688 2699
= 2608 67
+ 579 0
+ 0 579
= 2702 2703
spec 18 572 1609
spec 2704 255 2705
refl 2605
law 2707
subst 2701 1549 2660 2706 2708
subst 2659 2661 2631 2700 2709
subst 2658 2605 2631 2710 2622
subst 2611 2647 2632 2656 2711
subst 2611 2632 2629 2646 2712
subst 2630 2606 2629 2713 2622
+ 2626 130
+ 2625 115
+ 2715 2716
+ 818 255
+ 995 130
+ 2718 2719
= 2720 0
+ 2625 2627
+ 2626 2722
+ 818 2670
= 2724 2636
* 20 750
+ 2726 11
+ 2726 0
+ 8 2728
= 2727 2729
all 2730
spec 37 2626 1609
spec 2731 2625 2732
spec 2725 2627 2733
+ 130 2716
+ 2626 2735
+ 255 2719
+ 818 2737
= 2738 2635
= 2737 0
+ 2625 1551
+ 995 2609
= 2742 2670
refl 2741
law 2744
subst 2743 1551 2627 2653 2745
+ 255 2670
+ 995 1288
= 2747 2748
+ 572 11
+ 8 1344
= 2750 2751
all 2752
spec 37 130 1609
spec 2753 2625 2754
spec 2749 115 2755
subst 2740 2741 2722 2746 2756
refl 2736
law 2758
subst 2739 2735 2722 2757 2759
+ 2718 0
+ 818 1288
= 2761 2762
+ 2726 8
+ 2764 0
= 2765 2727
all 2766
spec 26 2626 1609
spec 2767 130 2768
spec 2763 2716 2769
subst 2721 2736 2723 2760 2770
subst 2721 2723 2629 2734 2771
+ 2715 1556
+ 2718 2602
= 2774 2761
+ 0 130
= 2602 2776
refl 1556
law 2778
subst 2777 1555 2625 2684 2779
refl 2773
law 2781
subst 2775 1556 2716 2780 2782
+ 0 2602
= 2603 2784
= 2600 2650
refl 1554
law 2787
subst 2786 1553 2626 2676 2788
refl 1557
law 2790
subst 2785 1554 2715 2789 2791
subst 2604 2773 2717 2783 2792
subst 2604 2717 2629 2772 2793
subst 2604 2629 2606 2714 2794
subst 2604 2606 1558 2624 2795
intro 2796
intro 2797
gen 2798
gen 2799
gen 2800
gen 2801
gen 2802
gen 2803
gen 2804
mp 1568 2598 2805
intro 2806
+ 1695 8
= 0 2808
= 2808 0
spec 6 0 1609
= 2808 16
refl 1543
law 2813
subst 2812 1542 1 2130 2814
subst 2810 5 0 2811 2815
subst 2809 1543 0 2816 2814
subst 1531 0 1543 2817 1609
intro 2818
gen 2819
gen 2820
gen 2821
mp 1548 2807 2822
intro 2823
= 9 0
+ 0 54
spec 18 0 1609
spec 17 54 2827
= 0 1624
= 1624 0
s 2
s 2120
= 2832 196
add0 0
law 2834
refl 2831
law 2836
subst 2833 2 0 2835 2837
addS 0 1
law 2839
subst 2830 2831 196 2838 2840
refl 2826
law 2842
subst 2829 2826 196 2841 2843
subst 2825 2826 292 2828 2844
gen 2845
mp 1541 2824 2846
intro 2847
= 1551 0
+ 8 20
+ 20 115
= 2851 28
refl 2850
law 2853
subst 2852 20 0 1609 2854
+ 0 115
= 1551 2856
refl 1532
law 2858
subst 2857 115 8 1609 2859
subst 2849 2850 11 2855 2860
intro 2861
intro 2862
gen 2863
gen 2864
gen 2865
gen 2866
mp 1539 2848 2867
intro 2868
= 1288 572
imp 2870 92
all 2871
imp 2872 92
= 1344 54
imp 2874 92
all 2875
imp 2876 92
imp 2877 1293
= 220 572
imp 2879 92
all 2880
imp 2881 92
v n12
* 8 2883
s 2884
+ 2885 0
= 2886 261
imp 2887 92
all 2888
imp 2889 92
+ 266 2884
= 130 2891
imp 2892 92
all 2893
imp 2894 92
imp 2895 92
imp 2890 2896
imp 2897 92
imp 254 2898
imp 743 2899
all 2900
all 2901
imp 2902 837
imp 2903 92
imp 2904 92
imp 235 2905
imp 2906 92
imp 2907 92
all 2908
imp 2909 92
imp 2910 92
all 2911
imp 2912 92
= 1344 1070
imp 2914 92
all 2915
imp 2916 92
imp 2917 92
imp 1343 2918
imp 2919 92
imp 2920 92
imp 2913 2921
imp 2922 92
imp 2923 92
imp 1308 2924
imp 2925 92
imp 2926 92
all 2927
imp 2928 92
imp 2929 92
all 2930
imp 2931 92
imp 1307 2932
imp 2882 2933
imp 2934 92
imp 1299 2935
imp 2936 92
imp 2937 92
imp 2878 2938
imp 2939 92
imp 919 1355
imp 2941 92
imp 2942 92
all 2943
imp 2944 92
imp 2945 92
all 2946
imp 2947 92
imp 1307 2948
imp 1303 2949
imp 2950 92
imp 1455 2951
imp 2952 92
imp 2953 92
imp 1586 2954
imp 2955 92
imp 2956 124
imp 2940 2957
imp 2873 2958
imp 1303 2959
= 1344 579
imp 2961 92
all 2962
imp 2963 92
= 2702 54
imp 2965 92
all 2966
imp 2967 92
imp 2968 1420
= 220 579
imp 2970 92
all 2971
imp 2972 92
v n13
* 8 2974
s 2975
+ 2976 0
= 2977 261
imp 2978 92
all 2979
imp 2980 92
+ 266 2975
= 130 2982
imp 2983 92
all 2984
imp 2985 92
imp 2986 92
imp 2981 2987
imp 2988 92
imp 254 2989
imp 743 2990
all 2991
all 2992
imp 2993 837
imp 2994 92
imp 2995 92
imp 235 2996
imp 2997 92
imp 2998 92
all 2999
imp 3000 92
imp 3001 92
all 3002
imp 3003 92
= 10 579
imp 3005 92
all 3006
imp 3007 92
= 2702 920
imp 3009 92
all 3010
imp 3011 92
imp 3012 92
imp 3008 3013
imp 3014 92
imp 3015 92
imp 3004 3016
imp 3017 92
imp 3018 92
imp 1423 3019
imp 3020 92
imp 3021 92
all 3022
imp 3023 92
imp 3024 92
all 3025
imp 3026 92
imp 1303 3027
imp 2973 3028
imp 3029 92
imp 1421 3030
imp 3031 92
imp 3032 92
imp 2969 3033
imp 3034 92
imp 2877 194
= 2702 1070
imp 3037 92
all 3038
imp 3039 92
imp 3040 92
imp 3008 3041
imp 3042 92
imp 3043 92
imp 2913 3044
imp 3045 92
imp 3046 92
imp 919 3047
imp 3048 92
imp 3049 92
all 3050
imp 3051 92
imp 3052 92
all 3053
imp 3054 92
imp 1303 3055
imp 2882 3056
imp 3057 92
imp 1586 3058
imp 3059 92
imp 3060 92
imp 3036 3061
imp 3062 92
imp 3063 111
imp 3035 3064
imp 2964 3065
imp 2882 3066
all 3067
= 2702 750
imp 3069 92
all 3070
imp 3071 92
+ 750 0
= 3073 54
imp 3074 92
all 3075
imp 3076 92
imp 3077 1420
= 220 750
imp 3079 92
all 3080
imp 3081 92
v n14
* 8 3083
s 3084
+ 3085 0
= 3086 261
imp 3087 92
all 3088
imp 3089 92
+ 266 3084
= 130 3091
imp 3092 92
all 3093
imp 3094 92
imp 3095 92
imp 3090 3096
imp 3097 92
imp 254 3098
imp 743 3099
all 3100
all 3101
imp 3102 837
imp 3103 92
imp 3104 92
imp 235 3105
imp 3106 92
imp 3107 92
all 3108
imp 3109 92
imp 3110 92
all 3111
imp 3112 92
= 1288 1457
imp 3114 92
all 3115
imp 3116 92
imp 3117 92
imp 1427 3118
imp 3119 92
imp 3120 92
imp 3113 3121
imp 3122 92
imp 3123 92
imp 1423 3124
imp 3125 92
imp 3126 92
all 3127
imp 3128 92
imp 3129 92
all 3130
imp 3131 92
imp 904 3132
imp 3082 3133
imp 3134 92
imp 1422 3135
imp 3136 92
imp 3137 92
imp 3078 3138
imp 3139 92
imp 2968 194
= 1288 920
imp 3142 92
all 3143
imp 3144 92
imp 3145 92
imp 1427 3146
imp 3147 92
imp 3148 92
imp 3004 3149
imp 3150 92
imp 3151 92
imp 919 3152
imp 3153 92
imp 3154 92
all 3155
imp 3156 92
imp 3157 92
all 3158
imp 3159 92
imp 904 3160
imp 2973 3161
imp 3162 92
imp 913 3163
imp 3164 92
imp 3165 92
imp 3141 3166
imp 3167 92
imp 3168 111
imp 3140 3169
imp 3072 3170
imp 2973 3171
all 3172
all 3173
= 131 783
imp 3175 92
all 3176
imp 3177 92
+ 783 0
= 3179 54
imp 3180 92
all 3181
imp 3182 92
imp 3183 1420
= 220 783
imp 3185 92
all 3186
imp 3187 92
v n15
* 8 3189
s 3190
+ 3191 0
= 3192 261
imp 3193 92
all 3194
imp 3195 92
+ 266 3190
= 130 3197
imp 3198 92
all 3199
imp 3200 92
imp 3201 92
imp 3196 3202
imp 3203 92
imp 254 3204
imp 743 3205
all 3206
all 3207
imp 3208 837
imp 3209 92
imp 3210 92
imp 235 3211
imp 3212 92
imp 3213 92
all 3214
imp 3215 92
imp 3216 92
all 3217
imp 3218 92
= 1288 1310
imp 3220 92
all 3221
imp 3222 92
imp 3223 92
imp 1427 3224
imp 3225 92
imp 3226 92
imp 3219 3227
imp 3228 92
imp 3229 92
imp 1423 3230
imp 3231 92
imp 3232 92
all 3233
imp 3234 92
imp 3235 92
all 3236
imp 3237 92
imp 904 3238
imp 3188 3239
imp 3240 92
imp 1422 3241
imp 3242 92
imp 3243 92
imp 3184 3244
imp 3245 92
imp 3246 1514
imp 3178 3247
imp 1307 3248
all 3249
all 3250
all 3251
spec 1521 130 1609
spec 3252 115 3253
spec 3174 20 3254
spec 3068 8 3255
spec 2960 0 3256
mp 1307 3257 1609
mp 1419 3258 1609
mp 1454 3259 1609
mp 1513 3260 1609
intro 3261
intro 3262
gen 3263
gen 3264
intro 3265
intro 3266
gen 3267
gen 3268
gen 3269
mp 1529 2869 3270
intro 3271
imp 1486 92
all 3273
imp 1339 92
all 3275
imp 3276 92
spec 895 130 1609
spec 3277 0 3278
imp 1069 1472
all 3280
all 3281
imp 3282 1104
imp 3283 92
imp 3284 92
imp 235 3285
imp 3286 92
imp 3287 92
all 3288
imp 3289 92
imp 3290 92
all 3291
imp 3292 92
imp 3293 92
all 3294
spec 3277 8 3278
= 1288 20
imp 3297 92
all 3298
imp 3299 92
imp 1069 1325
all 3301
all 3302
imp 3303 1140
imp 3304 92
imp 3305 92
imp 235 3306
imp 3307 92
imp 3308 92
all 3309
imp 3310 92
imp 3311 92
all 3312
imp 3313 92
= 115 1
imp 2968 3315
imp 1292 3315
= 9 255
imp 3318 3019
imp 3319 92
imp 3320 92
all 3321
imp 3322 92
imp 3323 92
all 3324
imp 3325 92
imp 1303 3326
imp 2973 3327
imp 3328 92
imp 3317 3329
imp 3330 92
imp 3331 92
imp 3316 3332
imp 3333 92
= 130 1
imp 3077 3335
imp 2877 3335
= 9 572
= 10 750
imp 3339 92
all 3340
imp 3341 92
= 3073 1457
imp 3343 92
all 3344
imp 3345 92
imp 3346 92
imp 3342 3347
imp 3348 92
imp 3349 92
imp 3113 3350
imp 3351 92
imp 3352 92
imp 3338 3353
imp 3354 92
imp 3355 92
all 3356
imp 3357 92
imp 3358 92
all 3359
imp 3360 92
imp 2882 3361
imp 3082 3362
imp 3363 92
imp 3337 3364
imp 3365 92
imp 3366 92
imp 3336 3367
imp 3368 92
imp 1208 2899
all 3370
all 3371
= 725 1213
imp 3373 92
all 3374
imp 3375 92
+ 1218 115
= 20 3377
imp 3378 92
all 3379
imp 3380 92
imp 3381 92
imp 3376 3382
imp 3383 92
imp 3384 92
imp 3372 3385
imp 3386 92
imp 3387 92
imp 235 3388
imp 3389 92
imp 3390 92
all 3391
imp 3392 92
imp 3393 92
all 3394
imp 3395 92
= 1344 8
imp 3397 92
all 3398
imp 3399 92
= 1288 130
imp 3401 92
all 3402
imp 3403 92
imp 3400 3404
imp 3396 3405
imp 3369 3406
= 255 1
imp 3183 3408
imp 2968 3408
= 9 579
= 10 783
imp 3412 92
all 3413
imp 3414 92
= 3179 1310
imp 3416 92
all 3417
imp 3418 92
imp 3419 92
imp 3415 3420
imp 3421 92
imp 3422 92
imp 3219 3423
imp 3424 92
imp 3425 92
imp 3411 3426
imp 3427 92
imp 3428 92
all 3429
imp 3430 92
imp 3431 92
all 3432
imp 3433 92
imp 2973 3434
imp 3188 3435
imp 3436 92
imp 3410 3437
imp 3438 92
imp 3439 92
imp 3409 3440
imp 3441 92
= 2702 8
imp 3443 92
all 3444
imp 3445 92
= 1344 20
imp 3447 92
all 3448
imp 3449 92
imp 3446 3450
imp 3004 3451
imp 3442 3452
all 3453
+ 1456 0
= 3455 54
imp 3456 92
all 3457
imp 3458 92
imp 3459 1293
imp 3077 1293
= 220 1456
imp 3462 92
all 3463
imp 3464 92
v n16
* 8 3466
s 3467
+ 3468 0
= 3469 261
imp 3470 92
all 3471
imp 3472 92
+ 266 3467
= 130 3474
imp 3475 92
all 3476
imp 3477 92
imp 3478 92
imp 3473 3479
imp 3480 92
imp 254 3481
imp 743 3482
all 3483
all 3484
imp 3485 837
imp 3486 92
imp 3487 92
imp 235 3488
imp 3489 92
imp 3490 92
all 3491
imp 3492 92
imp 3493 92
all 3494
imp 3495 92
= 10 1456
imp 3497 92
all 3498
imp 3499 92
= 3455 2884
imp 3501 92
all 3502
imp 3503 92
imp 3504 92
imp 3500 3505
imp 3506 92
imp 3507 92
imp 3496 3508
imp 3509 92
imp 3510 92
imp 1308 3511
imp 3512 92
imp 3513 92
all 3514
imp 3515 92
imp 3516 92
all 3517
imp 3518 92
imp 3082 3519
imp 3465 3520
imp 3521 92
imp 3461 3522
imp 3523 92
imp 3524 92
imp 3460 3525
imp 3526 92
= 3073 8
imp 3528 92
all 3529
imp 3530 92
imp 3531 120
imp 3113 3532
imp 3527 3533
all 3534
all 3535
+ 1309 0
= 3537 54
imp 3538 92
all 3539
imp 3540 92
imp 3541 1293
= 220 1309
imp 3543 92
all 3544
imp 3545 92
v n17
* 8 3547
s 3548
+ 3549 0
= 3550 261
imp 3551 92
all 3552
imp 3553 92
+ 266 3548
= 130 3555
imp 3556 92
all 3557
imp 3558 92
imp 3559 92
imp 3554 3560
imp 3561 92
imp 254 3562
imp 743 3563
all 3564
all 3565
imp 3566 837
imp 3567 92
imp 3568 92
imp 235 3569
imp 3570 92
imp 3571 92
all 3572
imp 3573 92
imp 3574 92
all 3575
imp 3576 92
= 1344 2975
imp 3578 92
all 3579
imp 3580 92
imp 3581 92
imp 1343 3582
imp 3583 92
imp 3584 92
imp 3577 3585
imp 3586 92
imp 3587 92
imp 1308 3588
imp 3589 92
imp 3590 92
all 3591
imp 3592 92
imp 3593 92
all 3594
imp 3595 92
imp 1307 3596
imp 3546 3597
imp 3598 92
imp 1299 3599
imp 3600 92
imp 3601 92
imp 3542 3602
imp 3603 92
imp 3219 1380
imp 3604 3605
all 3606
all 3607
all 3608
spec 1386 572 1609
spec 3609 130 3610
spec 3536 115 3611
spec 3454 20 3612
spec 3407 8 3613
mp 3334 3614 1609
mp 3314 3615 1609
= 1288 8
imp 3617 92
all 3618
imp 3619 92
imp 111 3400
imp 3450 3621
= 2702 20
imp 3623 92
all 3624
imp 3625 92
imp 111 3446
imp 3626 3627
all 3628
spec 128 130 1609
spec 3629 0 3630
spec 3622 8 3631
= 116 115
imp 3633 92
all 3634
imp 3635 92
imp 1308 3047
imp 3637 92
imp 3638 92
all 3639
imp 3640 92
imp 3641 92
all 3642
imp 3643 92
imp 1303 3644
imp 2882 3645
imp 3646 92
imp 1294 3647
imp 3648 92
imp 3649 92
imp 2878 3650
imp 3651 92
imp 2877 3315
= 3073 920
imp 3654 92
all 3655
imp 3656 92
imp 3657 92
imp 3342 3658
imp 3659 92
imp 3660 92
imp 3004 3661
imp 3662 92
imp 3663 92
imp 3318 3664
imp 3665 92
imp 3666 92
all 3667
imp 3668 92
imp 3669 92
all 3670
imp 3671 92
imp 2882 3672
imp 2973 3673
imp 3674 92
imp 3653 3675
imp 3676 92
imp 3677 92
imp 3316 3678
imp 3679 92
= 131 130
imp 3681 92
all 3682
imp 3683 92
imp 1208 1325
all 3685
all 3686
imp 3687 3385
imp 3688 92
imp 3689 92
imp 235 3690
imp 3691 92
imp 3692 92
all 3693
imp 3694 92
imp 3695 92
all 3696
imp 3697 92
imp 3698 3400
imp 3684 3699
imp 3680 3700
imp 2973 3701
imp 2968 3335
= 3179 1457
imp 3704 92
all 3705
imp 3706 92
imp 3707 92
imp 3415 3708
imp 3709 92
imp 3710 92
imp 3113 3711
imp 3712 92
imp 3713 92
imp 3338 3714
imp 3715 92
imp 3716 92
all 3717
imp 3718 92
imp 3719 92
all 3720
imp 3721 92
imp 2973 3722
imp 3082 3723
imp 3724 92
imp 3703 3725
imp 3726 92
imp 3727 92
imp 3336 3728
imp 3729 92
imp 2913 3446
imp 3300 3731
imp 3730 3732
imp 3082 3733
all 3734
imp 3183 1293
= 3455 1310
imp 3737 92
all 3738
imp 3739 92
imp 3740 92
imp 3500 3741
imp 3742 92
imp 3743 92
imp 3219 3744
imp 3745 92
imp 3746 92
imp 1308 3747
imp 3748 92
imp 3749 92
all 3750
imp 3751 92
imp 3752 92
all 3753
imp 3754 92
imp 3082 3755
imp 3188 3756
imp 3757 92
imp 3461 3758
imp 3759 92
imp 3760 92
imp 3736 3761
imp 3762 92
imp 3004 3531
imp 120 3764
imp 3763 3765
imp 3188 3766
all 3767
all 3768
= 1344 2884
imp 3770 92
all 3771
imp 3772 92
imp 3773 92
imp 1343 3774
imp 3775 92
imp 3776 92
imp 3496 3777
imp 3778 92
imp 3779 92
imp 1308 3780
imp 3781 92
imp 3782 92
all 3783
imp 3784 92
imp 3785 92
all 3786
imp 3787 92
imp 1307 3788
imp 3465 3789
imp 3790 92
imp 1299 3791
imp 3792 92
imp 3793 92
imp 3460 3794
imp 3795 92
imp 3113 695
imp 120 3797
imp 3796 3798
imp 3465 3799
all 3800
all 3801
all 3802
spec 1395 255 1609
spec 3803 130 3804
spec 3769 20 3805
spec 3735 20 3806
spec 3702 0 3807
mp 2882 3808 1609
mp 3652 3809 1609
spec 95 20 1609
mp 3636 3810 3811
mp 3293 3812 1609
mp 3620 3632 3813
imp 3687 1227
imp 3815 92
imp 3816 92
imp 235 3817
imp 3818 92
imp 3819 92
all 3820
imp 3821 92
imp 3822 92
all 3823
imp 3824 92
imp 3396 111
imp 3825 3826
= 172 783
imp 3828 92
all 3829
imp 3830 92
imp 3831 2899
all 3832
all 3833
s 579
* 3835 8
s 3836
= 622 3837
imp 3838 92
all 3839
imp 3840 92
* 0 3837
+ 3842 130
= 20 3843
imp 3844 92
all 3845
imp 3846 92
imp 3847 92
imp 3841 3848
imp 3849 92
imp 3850 92
imp 3834 3851
imp 3852 92
imp 3853 92
imp 235 3854
imp 3855 92
imp 3856 92
all 3857
imp 3858 92
imp 3859 92
all 3860
imp 3861 92
imp 3831 2990
all 3863
all 3864
= 725 3837
imp 3866 92
all 3867
imp 3868 92
+ 3842 115
= 20 3870
imp 3871 92
all 3872
imp 3873 92
imp 3874 92
imp 3869 3875
imp 3876 92
imp 3877 92
imp 3865 3878
imp 3879 92
imp 3880 92
imp 235 3881
imp 3882 92
imp 3883 92
all 3884
imp 3885 92
imp 3886 92
all 3887
imp 3888 92
imp 3889 111
imp 3862 3890
all 3891
imp 1069 2990
all 3893
all 3894
imp 3895 1140
imp 3896 92
imp 3897 92
imp 235 3898
imp 3899 92
imp 3900 92
all 3901
imp 3902 92
imp 3903 92
all 3904
imp 3905 92
imp 1069 3099
all 3907
all 3908
imp 3909 1104
imp 3910 92
imp 3911 92
imp 235 3912
imp 3913 92
imp 3914 92
all 3915
imp 3916 92
imp 3917 92
all 3918
imp 3919 92
imp 3920 111
imp 3906 3921
all 3922
all 3923
imp 3909 1140
imp 3925 92
imp 3926 92
imp 235 3927
imp 3928 92
imp 3929 92
all 3930
imp 3931 92
imp 3932 92
all 3933
imp 3934 92
imp 3935 1408
all 3936
all 3937
all 3938
imp 3446 3939
spec 1414 255 1609
spec 3940 572 3941
mp 2964 3942 1609
spec 3924 20 3943
spec 3892 0 3944
spec 3827 8 3945
mp 3293 3946 1609
mp 3314 3947 1609
mp 207 3814 3948
mp 3300 3616 3949
mp 135 1609 3950
intro 3951
gen 3952
mp 3295 3296 3953
intro 3954
dne 3955
mp 120 1609 3956
intro 3957
gen 3958
mp 3274 3279 3959
intro 3960
dne 3961
intro 3962
intro 3963
intro 3964
intro 3965
gen 3966
gen 3967
gen 3968
gen 3969
gen 3970
mp 1522 3272 3971
intro 3972
= 172 3835
imp 3974 92
all 3975
imp 3976 92
imp 3977 935
all 3978
all 3979
s 623
* 3981 8
s 3982
= 622 3983
imp 3984 92
all 3985
imp 3986 92
* 0 3983
+ 3988 130
= 20 3989
imp 3990 92
all 3991
imp 3992 92
imp 3993 92
imp 3987 3994
imp 3995 92
imp 3996 92
imp 3980 3997
imp 3998 92
imp 3999 92
imp 235 4000
imp 4001 92
imp 4002 92
all 4003
imp 4004 92
imp 4005 92
all 4006
imp 4007 92
imp 3977 1085
all 4009
all 4010
= 725 3983
imp 4012 92
all 4013
imp 4014 92
+ 3988 115
= 20 4016
imp 4017 92
all 4018
imp 4019 92
imp 4020 92
imp 4015 4021
imp 4022 92
imp 4023 92
imp 4011 4024
imp 4025 92
imp 4026 92
imp 235 4027
imp 4028 92
imp 4029 92
all 4030
imp 4031 92
imp 4032 92
all 4033
imp 4034 92
imp 4035 111
imp 4008 4036
all 4037
all 4038
imp 1411 4039
all 4040
imp 239 1085
all 4042
all 4043
= 622 222
imp 4045 92
all 4046
imp 4047 92
+ 227 130
= 20 4049
imp 4050 92
all 4051
imp 4052 92
imp 4053 92
imp 4048 4054
imp 4055 92
imp 4056 92
imp 4044 4057
imp 4058 92
imp 4059 92
imp 235 4060
imp 4061 92
imp 4062 92
all 4063
imp 4064 92
imp 4065 92
all 4066
imp 4067 92
imp 239 833
all 4069
all 4070
imp 4071 1026
imp 4072 92
imp 4073 92
imp 235 4074
imp 4075 92
imp 4076 92
all 4077
imp 4078 92
imp 4079 92
all 4080
imp 4081 92
imp 4082 111
imp 4068 4083
all 4084
all 4085
ind 1411
imp 1531 124
spec 113 8 1609
spec 4088 0 4089
= 0 8
= 0 20
imp 239 935
all 4093
all 4094
imp 4095 1026
imp 4096 92
imp 4097 92
imp 235 4098
imp 4099 92
imp 4100 92
all 4101
imp 4102 92
imp 4103 92
all 4104
imp 4105 92
imp 4106 1038
spec 1040 115 1609
spec 4107 8 4108
mp 4068 4109 1609
refl 8
law 4111
subst 4092 8 54 4110 4112
imp 4044 1026
imp 4114 92
imp 4115 92
imp 235 4116
imp 4117 92
imp 4118 92
all 4119
imp 4120 92
imp 4121 92
all 4122
imp 4123 92
imp 4124 1038
spec 1040 20 1609
spec 4125 0 4126
mp 4082 4127 1609
refl 0
law 4129
subst 4091 0 54 4128 4130
subst 2053 54 0 4131 2101
subst 4091 54 8 4113 4132
mp 107 4090 4133
intro 4134
intro 4135
gen 4136
gen 4137
mp 4086 4087 4138
imp 1208 1472
all 4140
all 4141
imp 4142 3385
imp 4143 92
imp 4144 92
imp 235 4145
imp 4146 92
imp 4147 92
all 4148
imp 4149 92
imp 4150 92
all 4151
imp 4152 92
= 20 2625
imp 4154 92
imp 4153 4155
imp 4156 92
imp 4157 92
all 4158
s 750
= 172 4160
imp 4161 92
all 4162
imp 4163 92
imp 4164 1472
all 4165
all 4166
s 849
* 4168 8
s 4169
= 725 4170
imp 4171 92
all 4172
imp 4173 92
* 0 4170
+ 4175 115
= 20 4176
imp 4177 92
all 4178
imp 4179 92
imp 4180 92
imp 4174 4181
imp 4182 92
imp 4183 92
imp 4167 4184
imp 4185 92
imp 4186 92
imp 235 4187
imp 4188 92
imp 4189 92
all 4190
imp 4191 92
imp 4192 92
all 4193
imp 4194 92
imp 3831 1325
all 4196
all 4197
imp 4198 3878
imp 4199 92
imp 4200 92
imp 235 4201
imp 4202 92
imp 4203 92
all 4204
imp 4205 92
imp 4206 92
all 4207
imp 4208 92
= 8 2626
imp 4210 92
imp 4209 4211
imp 4212 92
imp 4213 92
all 4214
imp 4215 92
imp 4195 4216
imp 853 1325
all 4218
all 4219
imp 4220 1054
imp 4221 92
imp 4222 92
imp 235 4223
imp 4224 92
imp 4225 92
all 4226
imp 4227 92
imp 4228 92
all 4229
imp 4230 92
imp 1069 2899
all 4232
all 4233
imp 4234 1104
imp 4235 92
imp 4236 92
imp 235 4237
imp 4238 92
imp 4239 92
all 4240
imp 4241 92
imp 4242 92
all 4243
imp 4244 92
= 8 2673
imp 4246 92
imp 4245 4247
imp 4248 92
imp 4249 92
all 4250
imp 4251 92
imp 4231 4252
all 4253
spec 1126 130 1609
spec 4254 20 4255
spec 4217 8 4256
mp 4008 4257 1609
imp 3831 1472
all 4259
all 4260
imp 4261 3878
imp 4262 92
imp 4263 92
imp 235 4264
imp 4265 92
imp 4266 92
all 4267
imp 4268 92
imp 4269 92
all 4270
imp 4271 92
imp 4272 4155
imp 4273 92
imp 4274 92
all 4275
imp 4164 935
all 4277
all 4278
= 622 4170
imp 4280 92
all 4281
imp 4282 92
+ 4175 130
= 20 4284
imp 4285 92
all 4286
imp 4287 92
imp 4288 92
imp 4283 4289
imp 4290 92
imp 4291 92
imp 4279 4292
imp 4293 92
imp 4294 92
imp 235 4295
imp 4296 92
imp 4297 92
all 4298
imp 4299 92
imp 4300 92
all 4301
imp 4302 92
s 783
= 172 4304
imp 4305 92
all 4306
imp 4307 92
imp 4308 1472
all 4309
all 4310
s 3835
* 4312 8
s 4313
= 725 4314
imp 4315 92
all 4316
imp 4317 92
* 0 4314
+ 4319 115
= 20 4320
imp 4321 92
all 4322
imp 4323 92
imp 4324 92
imp 4318 4325
imp 4326 92
imp 4327 92
imp 4311 4328
imp 4329 92
imp 4330 92
imp 235 4331
imp 4332 92
imp 4333 92
all 4334
imp 4335 92
imp 4336 92
all 4337
imp 4338 92
= 172 1456
imp 4340 92
all 4341
imp 4342 92
imp 4343 1325
all 4344
all 4345
* 4160 8
s 4347
= 725 4348
imp 4349 92
all 4350
imp 4351 92
* 0 4348
+ 4353 115
= 20 4354
imp 4355 92
all 4356
imp 4357 92
imp 4358 92
imp 4352 4359
imp 4360 92
imp 4361 92
imp 4346 4362
imp 4363 92
imp 4364 92
imp 235 4365
imp 4366 92
imp 4367 92
all 4368
imp 4369 92
imp 4370 92
all 4371
imp 4372 92
imp 4373 4211
imp 4374 92
imp 4375 92
all 4376
imp 4377 92
imp 4339 4378
spec 4254 115 4255
spec 4379 8 4380
mp 4303 4381 1609
+ 2638 0
= 4383 115
imp 4384 92
all 4385
imp 4386 92
= 131 2638
imp 4388 92
all 4389
imp 4390 92
* 115 750
= 1288 4392
imp 4393 92
all 4394
imp 4395 92
+ 4392 0
= 4397 8
imp 4398 92
all 4399
imp 4400 92
imp 4401 3620
imp 4396 4402
all 3622
spec 128 115 1609
spec 4404 995 4405
spec 4403 20 4406
= 115 995
= 130 0
imp 4409 3620
spec 113 115 1609
spec 4410 995 4411
mp 4408 4412 1609
mp 4391 4407 4413
= 2670 115
imp 4415 92
all 4416
imp 4417 92
= 4383 995
imp 4419 92
all 4420
imp 4421 92
= 4397 2638
imp 4423 92
all 4424
imp 4425 92
= 4383 8
imp 4427 92
all 4428
imp 4429 92
imp 4430 4401
imp 4426 4431
* 130 783
+ 4433 0
= 4434 20
imp 4435 92
all 4436
imp 4437 92
= 4434 8
imp 4439 92
all 4440
imp 4441 92
imp 111 4442
imp 4438 4443
all 4444
spec 128 995 1609
spec 4445 2625 4446
spec 4432 20 4447
= 2702 572
imp 4449 92
all 4450
imp 4451 92
= 4397 72
imp 4453 92
all 4454
imp 4455 92
imp 3531 4456
imp 120 4457
= 1288 115
imp 4459 92
all 4460
imp 4461 92
* 255 20
+ 4463 0
= 4464 151
imp 4465 92
all 4466
imp 4467 92
imp 111 4468
imp 4462 4469
all 4470
all 4471
spec 160 8 1609
spec 4472 0 4473
spec 158 572 4474
spec 4458 255 4475
imp 4198 3851
imp 4477 92
imp 4478 92
imp 235 4479
imp 4480 92
imp 4481 92
all 4482
imp 4483 92
imp 4484 92
all 4485
imp 4486 92
imp 4343 2899
all 4488
all 4489
+ 623 0
= 4491 4348
imp 4492 92
all 4493
imp 4494 92
+ 4353 255
= 20 4496
imp 4497 92
all 4498
imp 4499 92
imp 4500 92
imp 4495 4501
imp 4502 92
imp 4503 92
imp 4490 4504
imp 4505 92
imp 4506 92
imp 235 4507
imp 4508 92
imp 4509 92
all 4510
imp 4511 92
imp 4512 92
all 4513
imp 4514 92
imp 4373 124
imp 4515 4516
= 172 1309
imp 4518 92
all 4519
imp 4520 92
imp 4521 2990
all 4522
all 4523
* 4304 8
s 4525
= 622 4526
imp 4527 92
all 4528
imp 4529 92
* 0 4526
+ 4531 130
= 20 4532
imp 4533 92
all 4534
imp 4535 92
imp 4536 92
imp 4530 4537
imp 4538 92
imp 4539 92
imp 4524 4540
imp 4541 92
imp 4542 92
imp 235 4543
imp 4544 92
imp 4545 92
all 4546
imp 4547 92
imp 4548 92
all 4549
imp 4550 92
imp 4521 2899
all 4552
all 4553
= 725 4526
imp 4555 92
all 4556
imp 4557 92
+ 4531 115
= 20 4559
imp 4560 92
all 4561
imp 4562 92
imp 4563 92
imp 4558 4564
imp 4565 92
imp 4566 92
imp 4554 4567
imp 4568 92
imp 4569 92
imp 235 4570
imp 4571 92
imp 4572 92
all 4573
imp 4574 92
imp 4575 92
all 4576
imp 4577 92
imp 4578 111
imp 4551 4579
all 4580
spec 4581 8 1609
spec 4517 0 4582
mp 4487 4583 1609
mp 4272 4584 1609
mp 111 4476 4585
mp 4452 4586 1609
mp 4422 4448 4587
= 2625 20
= 995 0
imp 4590 4430
spec 113 2625 1609
spec 4591 20 4592
= 0 115
refl 20
law 4595
subst 4594 20 2625 1609 4596
mp 4589 4593 4597
mp 4418 4588 4598
mp 4387 4414 4599
intro 4600
mp 4154 1609 1609
intro 4602
intro 4603
mp 4273 1609 4604
intro 4605
dne 4606
mp 4154 4601 4607
intro 4608
mp 4272 1609 1609
intro 4610
intro 4611
mp 4273 1609 4612
intro 4613
dne 4614
mp 4272 4609 4615
intro 4616
mp 4274 4617 1609
mp 135 1609 4618
intro 4619
gen 4620
mp 4276 4382 4621
intro 4622
dne 4623
intro 4624
mp 4156 1609 4604
intro 4626
dne 4627
mp 4154 4625 4628
intro 4629
mp 4153 1609 1609
intro 4631
intro 4632
mp 4156 1609 4633
intro 4634
dne 4635
mp 4153 4630 4636
intro 4637
mp 4157 4638 1609
mp 120 1609 4639
intro 4640
gen 4641
mp 4159 4258 4642
intro 4643
dne 4644
intro 4645
intro 4646
gen 4647
gen 4648
intro 4649
gen 4650
mp 4041 4139 4651
intro 4652
gen 4653
gen 4654
mp 1415 3973 4655
intro 4656
imp 1298 92
imp 3063 3055
imp 1303 4659
imp 2882 4660
= 131 920
imp 4662 92
all 4663
imp 4664 92
imp 4665 92
imp 953 4666
imp 4667 92
imp 4668 92
imp 3004 4669
imp 4670 92
imp 4671 92
imp 919 4672
imp 4673 92
imp 4674 92
all 4675
imp 4676 92
imp 4677 92
all 4678
imp 4679 92
imp 908 4680
imp 2973 4681
imp 4682 92
imp 918 4683
imp 4684 92
imp 4685 92
imp 3141 4686
imp 4687 92
imp 4688 4680
imp 908 4689
imp 2973 4690
all 4691
spec 985 130 1609
spec 4692 115 4693
spec 4661 20 4694
mp 1303 4695 1609
imp 3620 92
imp 4697 1427
spec 619 115 1609
spec 4698 54 4699
mp 4658 4700 1609
mp 1307 4696 4701
mp 1371 4702 1609
= 1344 115
imp 4704 92
all 4705
imp 4706 92
= 2635 115
imp 4708 92
all 4709
imp 4710 92
= 2702 2726
imp 4712 92
all 4713
imp 4714 92
= 2728 8
imp 4716 92
all 4717
imp 4718 92
imp 4719 3446
imp 4715 4720
= 3073 20
imp 4722 92
all 4723
imp 4724 92
imp 111 3531
imp 4725 4726
all 4727
spec 128 255 1609
spec 4728 2626 4729
spec 4721 20 4730
mp 1348 4731 1609
= 4491 1213
imp 4733 92
all 4734
imp 4735 92
+ 1218 255
= 20 4737
imp 4738 92
all 4739
imp 4740 92
imp 4741 92
imp 4736 4742
imp 4743 92
imp 4744 92
imp 3687 4745
imp 4746 92
imp 4747 92
imp 235 4748
imp 4749 92
imp 4750 92
all 4751
imp 4752 92
imp 4753 92
all 4754
imp 4755 92
* 115 783
s 4757
+ 4758 0
= 4759 862
imp 4760 92
all 4761
imp 4762 92
+ 867 4757
= 20 4764
imp 4765 92
all 4766
imp 4767 92
imp 4768 92
imp 4763 4769
imp 4770 92
imp 4771 92
imp 4220 4772
imp 4773 92
imp 4774 92
imp 235 4775
imp 4776 92
imp 4777 92
all 4778
imp 4779 92
imp 4780 92
all 4781
imp 4782 92
= 172 130
imp 4784 92
all 4785
imp 4786 92
= 292 579
imp 4788 92
all 4789
imp 4790 92
= 292 750
imp 4792 92
all 4793
imp 4794 92
= 725 255
imp 4796 92
all 4797
imp 4798 92
imp 3977 2899
all 4800
all 4801
* 130 1456
s 4803
+ 4804 0
= 4805 3983
imp 4806 92
all 4807
imp 4808 92
+ 3988 4803
= 20 4810
imp 4811 92
all 4812
imp 4813 92
imp 4814 92
imp 4809 4815
imp 4816 92
imp 4817 92
imp 4802 4818
imp 4819 92
imp 4820 92
imp 235 4821
imp 4822 92
imp 4823 92
all 4824
imp 4825 92
imp 4826 92
all 4827
imp 4828 92
imp 3834 3878
imp 4830 92
imp 4831 92
imp 235 4832
imp 4833 92
imp 4834 92
all 4835
imp 4836 92
imp 4837 92
all 4838
imp 4839 92
imp 4840 4719
imp 4829 4841
imp 4799 4842
imp 4795 4843
= 292 783
imp 4845 92
all 4846
imp 4847 92
= 622 572
imp 4849 92
all 4850
imp 4851 92
imp 4164 2990
all 4853
all 4854
imp 4855 4292
imp 4856 92
imp 4857 92
imp 235 4858
imp 4859 92
imp 4860 92
all 4861
imp 4862 92
imp 4863 92
all 4864
imp 4865 92
imp 4343 2990
all 4867
all 4868
imp 4869 4362
imp 4870 92
imp 4871 92
imp 235 4872
imp 4873 92
imp 4874 92
all 4875
imp 4876 92
imp 4877 92
all 4878
imp 4879 92
imp 4880 111
imp 4866 4881
imp 4852 4882
imp 4848 4883
all 4884
= 292 1456
imp 4886 92
all 4887
imp 4888 92
= 4491 115
imp 4890 92
all 4891
imp 4892 92
imp 4308 3099
all 4894
all 4895
= 622 4314
imp 4897 92
all 4898
imp 4899 92
+ 4319 130
= 20 4901
imp 4902 92
all 4903
imp 4904 92
imp 4905 92
imp 4900 4906
imp 4907 92
imp 4908 92
imp 4896 4909
imp 4910 92
imp 4911 92
imp 235 4912
imp 4913 92
imp 4914 92
all 4915
imp 4916 92
imp 4917 92
all 4918
imp 4919 92
imp 4920 3921
imp 4893 4921
imp 4889 4922
all 4923
all 4924
= 292 1309
imp 4926 92
all 4927
imp 4928 92
imp 1208 3205
all 4930
all 4931
imp 4932 1227
imp 4933 92
imp 4934 92
imp 235 4935
imp 4936 92
imp 4937 92
all 4938
imp 4939 92
imp 4940 92
all 4941
imp 4942 92
imp 1069 3205
all 4944
all 4945
imp 4946 1104
imp 4947 92
imp 4948 92
imp 235 4949
imp 4950 92
imp 4951 92
all 4952
imp 4953 92
imp 4954 92
all 4955
imp 4956 92
imp 4957 111
imp 4943 4958
imp 135 4959
imp 4929 4960
all 4961
all 4962
all 4963
spec 1277 572 1609
spec 4964 9 4965
spec 4925 115 4966
spec 4885 2626 4967
spec 4844 20 4968
= 292 219
imp 4970 92
all 4971
imp 4972 92
= 220 8
imp 4974 92
all 4975
imp 4976 92
imp 4977 305
imp 4973 4978
imp 111 305
imp 301 4980
all 4981
spec 128 54 1609
spec 4982 219 4983
spec 4979 572 4984
spec 105 54 1609
mp 4973 4985 4986
mp 2973 4987 1609
mp 4791 4969 4988
= 11 255
imp 4990 92
all 4991
imp 4992 92
= 0 171
refl 9
law 4995
subst 4994 9 130 1609 4996
subst 4993 130 9 4997 1609
mp 4787 4989 4998
* 115 1456
s 5000
+ 5001 0
= 5002 3983
imp 5003 92
all 5004
imp 5005 92
+ 3988 5000
= 20 5007
imp 5008 92
all 5009
imp 5010 92
imp 5011 92
imp 5006 5012
imp 5013 92
imp 5014 92
imp 4802 5015
imp 5016 92
imp 5017 92
imp 235 5018
imp 5019 92
imp 5020 92
all 5021
imp 5022 92
imp 5023 92
all 5024
imp 5025 92
imp 4245 5026
imp 853 2990
all 5028
all 5029
* 115 1309
s 5031
+ 5032 0
= 5033 862
imp 5034 92
all 5035
imp 5036 92
+ 867 5031
= 20 5038
imp 5039 92
all 5040
imp 5041 92
imp 5042 92
imp 5037 5043
imp 5044 92
imp 5045 92
imp 5030 5046
imp 5047 92
imp 5048 92
imp 235 5049
imp 5050 92
imp 5051 92
all 5052
imp 5053 92
imp 5054 92
all 5055
imp 5056 92
imp 3004 5057
all 5058
spec 890 572 1609
spec 5059 8 5060
spec 5027 0 5061
mp 1339 5062 1609
mp 4783 4999 5063
mp 4756 5064 1609
mp 4711 4732 5065
intro 5066
mp 1348 1609 1609
intro 5068
intro 5069
mp 1350 1609 5070
intro 5071
dne 5072
mp 1348 5067 5073
intro 5074
mp 1343 1609 1609
intro 5076
intro 5077
mp 1350 1609 5078
intro 5079
dne 5080
mp 1343 5075 5081
intro 5082
mp 1351 1609 1609
intro 5084
intro 5085
mp 1353 1609 5086
intro 5087
dne 5088
mp 1351 5083 5089
intro 5090
mp 1339 1609 1609
intro 5092
intro 5093
mp 1353 1609 5094
intro 5095
dne 5096
mp 1339 5091 5097
intro 5098
mp 1354 1609 1609
intro 5100
intro 5101
mp 1356 1609 5102
intro 5103
dne 5104
mp 1354 5099 5105
intro 5106
mp 1308 1609 1609
intro 5108
intro 5109
mp 1356 1609 5110
intro 5111
dne 5112
mp 1308 5107 5113
intro 5114
mp 1357 5115 1609
mp 4707 1609 5116
intro 5117
gen 5118
mp 1359 1609 5119
intro 5120
dne 5121
mp 3300 1609 5122
intro 5123
gen 5124
mp 1362 4703 5125
intro 5126
dne 5127
mp 695 1609 5128
intro 5129
imp 305 3620
imp 1292 5131
spec 4404 54 4405
spec 5132 0 5133
mp 1298 5134 1609
imp 3293 305
imp 1339 305
all 5137
spec 1264 130 1609
spec 4979 130 4984
mp 4973 5140 4986
mp 1303 5141 1609
mp 1269 5139 5142
spec 5138 8 5143
spec 5136 0 5144
mp 949 5145 1609
mp 305 5135 5146
mp 695 1609 5147
intro 5148
mp 4658 5130 5149
intro 5150
dne 5151
intro 5152
intro 5153
intro 5154
intro 5155
gen 5156
gen 5157
gen 5158
gen 5159
gen 5160
mp 1396 4657 5161
intro 5162
imp 800 92
= 725 8
imp 5165 92
all 5166
imp 5167 92
imp 5168 92
imp 5169 340
spec 899 8 1609
spec 5170 20 5171
spec 184 0 1609
imp 3620 189
imp 571 5174
= 725 20
imp 5176 92
all 5177
imp 5178 92
imp 111 5168
imp 5179 5180
all 5181
spec 128 196 1609
spec 5182 115 5183
spec 5175 0 5184
imp 3318 3047
imp 5186 92
imp 5187 92
all 5188
imp 5189 92
imp 5190 92
all 5191
imp 5192 92
imp 1303 5193
imp 2882 5194
imp 5195 92
imp 3317 5196
imp 5197 92
imp 5198 92
imp 3653 5199
imp 5200 92
= 725 130
imp 5202 92
all 5203
imp 5204 92
imp 3293 1427
imp 5205 5206
imp 5201 5207
imp 3338 3664
imp 5209 92
imp 5210 92
all 5211
imp 5212 92
imp 5213 92
all 5214
imp 5215 92
imp 2882 5216
imp 2973 5217
imp 5218 92
imp 3337 5219
imp 5220 92
imp 5221 92
imp 3703 5222
imp 5223 92
imp 1339 1343
imp 571 5225
imp 5224 5226
all 5227
imp 2968 1293
imp 1308 3714
imp 5230 92
imp 5231 92
all 5232
imp 5233 92
imp 5234 92
all 5235
imp 5236 92
imp 2973 5237
imp 3082 5238
imp 5239 92
imp 5229 5240
imp 5241 92
imp 5242 92
imp 3461 5243
imp 5244 92
imp 2913 3008
imp 800 5246
imp 5245 5247
all 5248
all 5249
= 1344 1310
imp 5251 92
all 5252
imp 5253 92
imp 5254 92
imp 1343 5255
imp 5256 92
imp 5257 92
imp 3219 5258
imp 5259 92
imp 5260 92
imp 1308 5261
imp 5262 92
imp 5263 92
all 5264
imp 5265 92
imp 5266 92
all 5267
imp 5268 92
imp 1307 5269
imp 3188 5270
imp 5271 92
imp 1299 5272
imp 5273 92
imp 5274 92
imp 3736 5275
imp 5276 92
imp 3004 953
imp 800 5278
imp 5277 5279
all 5280
all 5281
all 5282
spec 1378 130 1609
spec 5283 115 5284
spec 5250 20 5285
spec 5228 8 5286
spec 5208 0 5287
mp 1371 5288 1609
mp 800 5289 1609
mp 949 5290 1609
mp 953 5185 5291
mp 695 5292 1609
mp 183 5173 5293
intro 5294
mp 5164 5172 5295
intro 5296
intro 5297
intro 5298
gen 5299
gen 5300
gen 5301
gen 5302
gen 5303
mp 1387 5163 5304
intro 5305
imp 1292 92
= 725 572
imp 5308 92
all 5309
imp 5310 92
= 725 9
imp 5312 92
all 5313
imp 5314 92
= 622 171
imp 5316 92
all 5317
imp 5318 92
= 622 8
imp 5320 92
all 5321
imp 5322 92
imp 189 5323
imp 5319 5324
= 4491 20
imp 5326 92
all 5327
imp 5328 92
= 4491 8
imp 5330 92
all 5331
imp 5332 92
imp 111 5333
imp 5329 5334
all 5335
spec 128 171 1609
spec 5336 196 5337
spec 5325 255 5338
= 622 9
imp 5340 92
all 5341
imp 5342 92
imp 695 5343
spec 178 20 1609
spec 5344 0 5345
= 131 20
imp 5347 92
all 5348
imp 5349 92
+ 849 0
= 5351 3837
imp 5352 92
all 5353
imp 5354 92
+ 3842 572
= 20 5356
imp 5357 92
all 5358
imp 5359 92
imp 5360 92
imp 5355 5361
imp 5362 92
imp 5363 92
imp 3834 5364
imp 5365 92
imp 5366 92
imp 235 5367
imp 5368 92
imp 5369 92
all 5370
imp 5371 92
imp 5372 92
all 5373
imp 5374 92
imp 4245 695
imp 5375 5376
imp 4462 5377
imp 4795 5378
= 1344 130
imp 5380 92
all 5381
imp 5382 92
= 622 4348
imp 5384 92
all 5385
imp 5386 92
+ 4353 130
= 20 5388
imp 5389 92
all 5390
imp 5391 92
imp 5392 92
imp 5387 5393
imp 5394 92
imp 5395 92
imp 4869 5396
imp 5397 92
imp 5398 92
imp 235 5399
imp 5400 92
imp 5401 92
all 5402
imp 5403 92
imp 5404 92
all 5405
imp 5406 92
imp 1208 2990
all 5408
all 5409
imp 5410 3385
imp 5411 92
imp 5412 92
imp 235 5413
imp 5414 92
imp 5415 92
all 5416
imp 5417 92
imp 5418 92
all 5419
imp 5420 92
imp 5421 111
imp 5407 5422
imp 5383 5423
imp 4848 5424
all 5425
= 2702 115
imp 5427 92
all 5428
imp 5429 92
imp 4521 3099
all 5431
all 5432
imp 5433 4540
imp 5434 92
imp 5435 92
imp 235 5436
imp 5437 92
imp 5438 92
all 5439
imp 5440 92
imp 5441 92
all 5442
imp 5443 92
imp 5444 3921
imp 5430 5445
imp 4889 5446
all 5447
all 5448
spec 4964 115 4965
spec 5449 8 5450
spec 5426 20 5451
spec 5379 0 5452
mp 4791 5453 4988
= 4491 9
imp 5455 92
all 5456
imp 5457 92
imp 5458 3620
spec 328 115 1609
spec 5459 8 5460
subst 5333 130 9 4997 1609
mp 5319 5461 5462
mp 5350 5454 5463
mp 4756 5464 1609
mp 1339 5465 1609
mp 124 5346 5466
mp 5315 5339 5467
mp 1343 5468 1609
intro 5469
mp 1348 5470 5073
intro 5471
mp 1343 5472 5081
intro 5473
mp 1351 5474 5089
intro 5475
mp 1339 5476 5097
intro 5477
mp 1354 5478 5105
intro 5479
mp 1308 5480 5113
intro 5481
mp 1357 5482 1609
mp 5311 1609 5483
intro 5484
gen 5485
mp 1359 1609 5486
intro 5487
dne 5488
mp 571 1609 5489
intro 5490
gen 5491
mp 1362 4703 5492
intro 5493
dne 5494
intro 5495
imp 3400 92
imp 5497 1343
spec 619 130 1609
spec 5498 54 5499
mp 5307 5500 1609
mp 1303 5496 5501
mp 953 1609 5502
intro 5503
= 172 20
imp 5505 92
all 5506
imp 5507 92
spec 184 8 1609
imp 695 5168
imp 5205 5510
= 622 20
imp 5512 92
all 5513
imp 5514 92
imp 111 5323
imp 5515 5516
all 5517
spec 128 9 1609
spec 5518 20 5519
spec 5511 8 5520
mp 800 5521 1609
imp 3063 194
imp 1292 5523
imp 4688 194
imp 917 5525
all 5526
spec 1282 130 1609
spec 5527 115 5528
spec 5524 20 5529
mp 1298 5530 1609
mp 1371 5531 1609
subst 4594 20 1 5532 4596
spec 100 8 1609
subst 340 1 20 5533 5534
mp 120 5522 5535
mp 5508 5509 5536
intro 5537
dne 5538
mp 953 1609 5539
intro 5540
mp 4658 5504 5541
intro 5542
dne 5543
mp 953 1609 5544
intro 5545
imp 2877 5523
imp 2968 5525
all 5548
spec 1286 130 1609
spec 5549 115 5550
spec 5547 20 5551
mp 1292 5552 1609
mp 1371 5553 1609
subst 4594 20 1 5554 4596
subst 340 1 20 5555 5534
mp 120 5522 5556
mp 5508 5509 5557
intro 5558
dne 5559
mp 953 1609 5560
intro 5561
mp 5307 5546 5562
intro 5563
dne 5564
intro 5565
intro 5566
intro 5567
gen 5568
gen 5569
gen 5570
gen 5571
gen 5572
mp 1379 5306 5573
intro 5574
mp 913 1609 1609
intro 5576
intro 5577
mp 979 1609 5578
intro 5579
dne 5580
mp 912 5581 1609
intro 5582
intro 5583
gen 5584
gen 5585
gen 5586
mp 1287 5575 5587
intro 5588
mp 977 1609 1609
intro 5590
intro 5591
mp 979 1609 5592
intro 5593
dne 5594
mp 918 1609 1609
intro 5596
intro 5597
mp 976 5595 5598
intro 5599
dne 5600
mp 917 5601 1609
intro 5602
intro 5603
gen 5604
gen 5605
gen 5606
mp 1283 5589 5607
intro 5608
= 314 8
imp 5610 92
all 5611
imp 5612 92
imp 195 124
imp 5613 5614
spec 993 8 1609
spec 5615 0 5616
= 4491 3837
imp 5618 92
all 5619
imp 5620 92
+ 3842 255
= 20 5622
imp 5623 92
all 5624
imp 5625 92
imp 5626 92
imp 5621 5627
imp 5628 92
imp 5629 92
imp 4261 5630
imp 5631 92
imp 5632 92
imp 235 5633
imp 5634 92
imp 5635 92
all 5636
imp 5637 92
imp 5638 92
all 5639
imp 5640 92
imp 4153 5613
imp 5641 5642
imp 3404 5643
= 1344 255
imp 5645 92
all 5646
imp 5647 92
imp 4346 5396
imp 5649 92
imp 5650 92
imp 235 5651
imp 5652 92
imp 5653 92
all 5654
imp 5655 92
imp 5656 92
all 5657
imp 5658 92
imp 4209 990
imp 5659 5660
imp 5648 5661
all 5662
imp 4554 4540
imp 5664 92
imp 5665 92
imp 235 5666
imp 5667 92
imp 5668 92
all 5669
imp 5670 92
imp 5671 92
all 5672
imp 5673 92
imp 4245 990
imp 5674 5675
imp 5430 5676
all 5677
all 5678
imp 5410 1227
imp 5680 92
imp 5681 92
imp 235 5682
imp 5683 92
imp 5684 92
all 5685
imp 5686 92
imp 5687 92
all 5688
imp 5689 92
imp 3895 1104
imp 5691 92
imp 5692 92
imp 235 5693
imp 5694 92
imp 5695 92
all 5696
imp 5697 92
imp 5698 92
all 5699
imp 5700 92
imp 5701 990
imp 5690 5702
imp 135 5703
all 5704
all 5705
all 5706
spec 1259 130 1609
spec 5707 115 5708
spec 5679 20 5709
spec 5663 8 5710
spec 5644 0 5711
mp 135 5712 1609
mp 1238 5713 1609
mp 1252 5714 1609
mp 990 5617 5715
imp 2281 92
imp 305 5717
spec 192 1 1609
spec 5718 0 5719
imp 4153 305
mp 1269 5139 1609
spec 5138 20 5722
spec 5721 0 5723
mp 1252 5724 1609
mp 305 5720 5725
subst 4091 0 1 1609 4130
mp 2281 5726 5727
intro 5728
mp 195 5716 5729
intro 5730
intro 5731
intro 5732
intro 5733
gen 5734
gen 5735
gen 5736
gen 5737
gen 5738
mp 1278 5609 5739
intro 5740
imp 1065 305
all 5742
imp 1262 5743
all 5744
imp 1037 305
all 5746
ind 1262
imp 4082 1038
spec 1040 8 1609
spec 5749 0 5750
mp 1037 5751 1609
subst 4091 0 54 5752 4130
spec 95 54 1609
subst 305 54 0 5753 5754
intro 5755
gen 5756
mp 5747 5748 5757
imp 1211 3385
imp 5759 92
imp 5760 92
imp 235 5761
imp 5762 92
imp 5763 92
all 5764
imp 5765 92
imp 5766 92
all 5767
imp 5768 92
* 0 130
= 8 5770
imp 5771 92
imp 5769 5772
imp 5773 92
imp 5774 92
all 5775
imp 5776 92
imp 4035 5777
imp 853 935
all 5779
all 5780
imp 5781 1054
imp 5782 92
imp 5783 92
imp 235 5784
imp 5785 92
imp 5786 92
all 5787
imp 5788 92
imp 5789 92
all 5790
imp 5791 92
= 8 2625
imp 5793 92
imp 3293 5794
imp 5795 92
imp 5796 92
all 5797
imp 5798 92
imp 5792 5799
all 5800
spec 1126 20 1609
spec 5801 8 5802
spec 5778 0 5803
mp 1065 5804 1609
mp 1117 1609 1609
intro 5806
intro 5807
mp 1119 1609 5808
intro 5809
dne 5810
subst 4092 8 1116 5811 4112
spec 312 0 1609
spec 311 115 5813
imp 5769 305
spec 5815 0 1609
mp 1115 1609 1609
intro 5817
intro 5818
mp 1119 1609 5819
intro 5820
dne 5821
mp 1115 5816 5822
mp 305 5814 5823
mp 420 5824 1609
subst 305 1116 8 5812 5825
mp 301 1609 5826
intro 5827
gen 5828
mp 1122 5805 5829
intro 5830
dne 5831
intro 5832
gen 5833
intro 5834
gen 5835
mp 5745 5758 5836
intro 5837
gen 5838
mp 1265 5741 5839
intro 5840
imp 2913 92
all 5842
imp 5843 92
spec 895 255 1609
spec 5844 0 5845
* 130 0
= 5847 115
imp 5848 92
all 5849
imp 5850 92
= 1555 8
imp 5852 92
all 5853
imp 5854 92
imp 4198 5630
imp 5856 92
imp 5857 92
imp 235 5858
imp 5859 92
imp 5860 92
all 5861
imp 5862 92
imp 5863 92
all 5864
imp 5865 92
* 572 115
s 5867
+ 5868 0
= 5869 3837
imp 5870 92
all 5871
imp 5872 92
+ 3842 5867
= 20 5874
imp 5875 92
all 5876
imp 5877 92
imp 5878 92
imp 5873 5879
imp 5880 92
imp 5881 92
imp 4198 5882
imp 5883 92
imp 5884 92
imp 235 5885
imp 5886 92
imp 5887 92
all 5888
imp 5889 92
imp 5890 92
all 5891
imp 5892 92
* 579 130
s 5894
+ 5895 0
= 5896 4348
imp 5897 92
all 5898
imp 5899 92
+ 4353 5894
= 20 5901
imp 5902 92
all 5903
imp 5904 92
imp 5905 92
imp 5900 5906
imp 5907 92
imp 5908 92
imp 4490 5909
imp 5910 92
imp 5911 92
imp 235 5912
imp 5913 92
imp 5914 92
all 5915
imp 5916 92
imp 5917 92
all 5918
imp 5919 92
imp 4490 4362
imp 5921 92
imp 5922 92
imp 235 5923
imp 5924 92
imp 5925 92
all 5926
imp 5927 92
imp 5928 92
all 5929
imp 5930 92
* 130 8
= 5932 0
imp 5931 5933
imp 5920 5934
imp 4524 4567
imp 5936 92
imp 5937 92
imp 235 5938
imp 5939 92
imp 5940 92
all 5941
imp 5942 92
imp 5943 92
all 5944
imp 5945 92
imp 5946 107
imp 4551 5947
all 5948
imp 3920 107
imp 3935 5950
all 5951
all 5952
spec 1156 572 1609
spec 5953 130 5954
spec 5949 314 5955
spec 5935 20 5956
imp 571 2899
all 5958
all 5959
* 359 8
s 5961
= 5896 5962
imp 5963 92
all 5964
imp 5965 92
* 0 5962
+ 5967 5894
= 20 5968
imp 5969 92
all 5970
imp 5971 92
imp 5972 92
imp 5966 5973
imp 5974 92
imp 5975 92
imp 5960 5976
imp 5977 92
imp 5978 92
imp 235 5979
imp 5980 92
imp 5981 92
all 5982
imp 5983 92
imp 5984 92
all 5985
imp 5986 92
+ 1309 579
= 172 5988
imp 5989 92
all 5990
imp 5991 92
imp 5992 2899
all 5993
all 5994
* 579 115
s 5996
+ 5997 0
+ 783 255
s 5999
* 6000 8
s 6001
= 5998 6002
imp 6003 92
all 6004
imp 6005 92
* 0 6002
+ 6007 5996
= 20 6008
imp 6009 92
all 6010
imp 6011 92
imp 6012 92
imp 6006 6013
imp 6014 92
imp 6015 92
imp 5995 6016
imp 6017 92
imp 6018 92
imp 235 6019
imp 6020 92
imp 6021 92
all 6022
imp 6023 92
imp 6024 92
all 6025
imp 6026 92
imp 4245 6027
+ 2883 572
= 172 6029
imp 6030 92
all 6031
imp 6032 92
imp 6033 2990
all 6034
all 6035
* 750 115
s 6037
+ 6038 0
+ 1456 130
s 6040
* 6041 8
s 6042
= 6039 6043
imp 6044 92
all 6045
imp 6046 92
* 0 6043
+ 6048 6037
= 20 6049
imp 6050 92
all 6051
imp 6052 92
imp 6053 92
imp 6047 6054
imp 6055 92
imp 6056 92
imp 6036 6057
imp 6058 92
imp 6059 92
imp 235 6060
imp 6061 92
imp 6062 92
all 6063
imp 6064 92
imp 6065 92
all 6066
imp 6067 92
imp 3004 6068
all 6069
= 5351 4348
imp 6071 92
all 6072
imp 6073 92
+ 4353 572
= 20 6075
imp 6076 92
all 6077
imp 6078 92
imp 6079 92
imp 6074 6080
imp 6081 92
imp 6082 92
imp 4346 6083
imp 6084 92
imp 6085 92
imp 235 6086
imp 6087 92
imp 6088 92
all 6089
imp 6090 92
imp 6091 92
all 6092
imp 6093 92
+ 2974 572
= 172 6095
imp 6096 92
all 6097
imp 6098 92
imp 6099 3099
all 6100
all 6101
+ 1309 130
s 6103
* 6104 8
s 6105
= 1168 6106
imp 6107 92
all 6108
imp 6109 92
* 0 6106
+ 6111 1166
= 20 6112
imp 6113 92
all 6114
imp 6115 92
imp 6116 92
imp 6110 6117
imp 6118 92
imp 6119 92
imp 6102 6120
imp 6121 92
imp 6122 92
imp 235 6123
imp 6124 92
imp 6125 92
all 6126
imp 6127 92
imp 6128 92
all 6129
imp 6130 92
imp 3113 6131
all 6132
all 6133
imp 4578 6134
imp 1162 3205
all 6136
all 6137
imp 6138 1186
imp 6139 92
imp 6140 92
imp 235 6141
imp 6142 92
imp 6143 92
all 6144
imp 6145 92
imp 6146 92
all 6147
imp 6148 92
imp 3219 6149
all 6150
all 6151
imp 3004 6152
all 6153
spec 1203 572 1609
spec 6154 255 6155
spec 6135 115 6156
mp 6094 6157 1609
spec 6070 8 6158
spec 6028 0 6159
mp 1339 6160 1609
subst 5987 535 130 1609 6161
mp 5893 5957 6162
mp 5866 6163 1609
= 314 314
= 5847 5932
imp 6166 92
spec 6167 0 1609
refl 314
law 6169
mp 6165 6168 6170
intro 6171
subst 5855 314 20 6164 6172
mp 5851 1609 6173
intro 6174
gen 6175
mp 3276 5846 6176
intro 6177
dne 6178
mp 318 1609 6179
intro 6180
gen 6181
mp 134 1609 6182
intro 6183
dne 6184
intro 6185
intro 6186
intro 6187
gen 6188
gen 6189
gen 6190
gen 6191
gen 6192
mp 1260 5841 6193
intro 6194
+ 750 849
= 172 6196
imp 6197 92
all 6198
imp 6199 92
imp 6200 935
all 6201
all 6202
+ 572 621
s 6204
* 6205 8
s 6206
= 1168 6207
imp 6208 92
all 6209
imp 6210 92
* 0 6207
+ 6212 1166
= 20 6213
imp 6214 92
all 6215
imp 6216 92
imp 6217 92
imp 6211 6218
imp 6219 92
imp 6220 92
imp 6203 6221
imp 6222 92
imp 6223 92
imp 235 6224
imp 6225 92
imp 6226 92
all 6227
imp 6228 92
imp 6229 92
all 6230
imp 6231 92
imp 5792 6232
all 6233
imp 1199 6234
all 6235
+ 579 1
= 172 6237
imp 6238 92
all 6239
imp 6240 92
imp 6241 1085
all 6242
all 6243
* 130 115
s 6245
+ 6246 0
+ 255 1
s 6248
* 6249 8
s 6250
= 6247 6251
imp 6252 92
all 6253
imp 6254 92
* 0 6251
+ 6256 6245
= 20 6257
imp 6258 92
all 6259
imp 6260 92
imp 6261 92
imp 6255 6262
imp 6263 92
imp 6264 92
imp 6244 6265
imp 6266 92
imp 6267 92
imp 235 6268
imp 6269 92
imp 6270 92
all 6271
imp 6272 92
imp 6273 92
all 6274
imp 6275 92
imp 4124 6276
all 6277
ind 1199
+ 750 1
= 172 6280
imp 6281 92
all 6282
imp 6283 92
imp 6284 935
all 6285
all 6286
+ 572 1
s 6288
* 6289 8
s 6290
= 725 6291
imp 6292 92
all 6293
imp 6294 92
* 0 6291
+ 6296 115
= 20 6297
imp 6298 92
all 6299
imp 6300 92
imp 6301 92
imp 6295 6302
imp 6303 92
imp 6304 92
imp 6287 6305
imp 6306 92
imp 6307 92
imp 235 6308
imp 6309 92
imp 6310 92
all 6311
imp 6312 92
imp 6313 92
all 6314
imp 6315 92
= 0 72
= 73 20
spec 4107 0 4108
mp 4124 6319 1609
subst 4091 0 54 6320 4130
spec 56 8 1609
subst 6318 54 0 6321 6322
refl 62
law 6324
subst 6317 62 8 6323 6325
imp 571 935
all 6327
all 6328
= 4491 5962
imp 6330 92
all 6331
imp 6332 92
+ 5967 255
= 20 6334
imp 6335 92
all 6336
imp 6337 92
imp 6338 92
imp 6333 6339
imp 6340 92
imp 6341 92
imp 6329 6342
imp 6343 92
imp 6344 92
imp 235 6345
imp 6346 92
imp 6347 92
all 6348
imp 6349 92
imp 6350 92
all 6351
imp 6352 92
+ 20 1
+ 115 1
= 0 6355
add0 20
law 6357
refl 6354
law 6359
subst 6356 6354 20 6358 6360
subst 6353 20 6354 6361 1609
subst 6316 8 62 6326 6362
intro 6363
gen 6364
mp 6278 6279 6365
imp 3977 1472
all 6367
all 6368
imp 6369 4024
imp 6370 92
imp 6371 92
imp 235 6372
imp 6373 92
imp 6374 92
all 6375
imp 6376 92
imp 6377 92
all 6378
imp 6379 92
imp 3698 4211
imp 6381 92
imp 6382 92
all 6383
imp 6384 92
imp 6380 6385
spec 4254 8 4255
spec 6386 0 6387
mp 5792 6388 1609
+ 783 3835
= 172 6390
imp 6391 92
all 6392
imp 6393 92
imp 6394 1472
all 6395
all 6396
* 572 130
s 6398
+ 6399 0
+ 579 623
s 6401
* 6402 8
s 6403
= 6400 6404
imp 6405 92
all 6406
imp 6407 92
* 0 6404
+ 6409 6398
= 20 6410
imp 6411 92
all 6412
imp 6413 92
imp 6414 92
imp 6408 6415
imp 6416 92
imp 6417 92
imp 6397 6418
imp 6419 92
imp 6420 92
imp 235 6421
imp 6422 92
imp 6423 92
all 6424
imp 6425 92
imp 6426 92
all 6427
imp 6428 92
+ 1456 4160
= 172 6430
imp 6431 92
all 6432
imp 6433 92
imp 6434 1325
all 6435
all 6436
s 6196
* 6438 8
s 6439
= 725 6440
imp 6441 92
all 6442
imp 6443 92
* 0 6440
+ 6445 115
= 20 6446
imp 6447 92
all 6448
imp 6449 92
imp 6450 92
imp 6444 6451
imp 6452 92
imp 6453 92
imp 6437 6454
imp 6455 92
imp 6456 92
imp 235 6457
imp 6458 92
imp 6459 92
all 6460
imp 6461 92
imp 6462 92
all 6463
imp 6464 92
* 314 255
* 5932 572
= 6467 0
* 115 2625
* 130 995
= 6470 5847
subst 4092 8 2625 1609 4112
refl 6469
law 6473
subst 6471 2625 8 6472 6474
* 0 857
= 0 6470
= 6470 0
* 1116 255
* 8 130
* 6480 0
* 8 5847
= 6481 6482
spec 89 0 1609
spec 88 115 6484
spec 6483 255 6485
= 6467 2626
= 5847 5770
spec 69 115 1609
spec 6488 0 6489
refl 6466
law 6491
subst 6487 314 1116 6490 6492
= 0 6467
* 5932 0
* 130 62
= 6495 6496
* 255 8
* 6498 0
* 255 62
= 6499 6500
all 6501
spec 89 115 1609
spec 6502 0 6503
spec 6497 255 6504
subst 6494 6466 6469 6505 6492
subst 6478 6466 6479 6493 6506
subst 6478 6479 6476 6486 6507
subst 6477 6469 6476 6508 6474
subst 6468 6479 6476 6486 6493
subst 6468 6476 6469 6509 6510
subst 6468 6469 151 6475 6511
imp 571 1325
all 6513
all 6514
* 5894 783
s 6516
+ 6517 0
= 6518 5962
imp 6519 92
all 6520
imp 6521 92
+ 5967 6516
= 20 6523
imp 6524 92
all 6525
imp 6526 92
imp 6527 92
imp 6522 6528
imp 6529 92
imp 6530 92
imp 6515 6531
imp 6532 92
imp 6533 92
imp 235 6534
imp 6535 92
imp 6536 92
all 6537
imp 6538 92
imp 6539 92
all 6540
imp 6541 92
s 136
+ 130 171
+ 255 115
s 6545
= 6546 0
+ 20 130
+ 54 6548
+ 255 359
= 0 6550
= 6550 0
+ 130 2063
+ 255 2022
= 6554 0
+ 54 136
+ 54 6545
= 6557 292
spec 2651 20 2652
refl 6556
law 6560
subst 6558 136 6548 6559 6561
+ 255 292
+ 54 1288
= 6563 6564
spec 2753 54 2754
spec 6565 20 6566
subst 6555 6556 6549 6562 6567
= 6550 1288
= 359 0
= 116 2856
spec 18 20 1609
spec 6571 54 6572
= 0 1636
s 6354
s 6355
= 6576 196
refl 6575
law 6578
subst 6577 6354 20 6358 6579
addS 20 1
law 6581
subst 2382 6575 171 6580 6582
refl 1617
law 6584
subst 6574 1617 171 6583 6585
subst 6570 1617 2063 6573 6586
refl 6544
law 6588
subst 6569 171 2063 6587 6589
subst 6552 6553 6549 6568 6590
subst 6551 6544 6549 6591 6589
+ 6548 54
+ 115 255
+ 6594 54
= 6595 0
+ 54 130
+ 20 6597
+ 115 292
+ 54 116
= 6599 6600
+ 130 11
+ 8 131
= 6602 6603
all 6604
spec 37 20 1609
spec 6605 54 6606
spec 6601 130 6607
+ 20 1655
+ 255 54
+ 115 6610
= 6611 116
spec 2651 54 2652
refl 6609
law 6614
subst 6612 1655 6597 6613 6615
+ 6594 0
+ 115 1288
= 6617 6618
+ 2564 0
= 6620 6602
all 6621
spec 26 20 1609
spec 6622 130 6623
spec 6619 54 6624
subst 6596 6609 6598 6616 6625
subst 6596 6598 6549 6608 6626
s 6548
= 0 6595
+ 6548 1
s 6630
+ 6594 1
s 6632
= 6633 196
add0 6548
law 6635
refl 6631
law 6637
subst 6634 6630 6548 6636 6638
addS 6548 1
law 6640
subst 6596 6631 6628 6639 6641
refl 6593
law 6643
subst 6629 6593 6628 6642 6644
= 6546 196
refl 6543
law 6647
subst 6646 136 6548 6559 6648
subst 6547 6628 6593 6645 6649
subst 6547 6593 6549 6627 6650
subst 6547 6549 6544 6592 6651
+ 783 579
= 172 6653
imp 6654 92
all 6655
imp 6656 92
imp 6657 1472
all 6658
all 6659
+ 579 255
s 6661
* 6662 8
s 6663
= 5869 6664
imp 6665 92
all 6666
imp 6667 92
* 0 6664
+ 6669 5867
= 20 6670
imp 6671 92
all 6672
imp 6673 92
imp 6674 92
imp 6668 6675
imp 6676 92
imp 6677 92
imp 6660 6678
imp 6679 92
imp 6680 92
imp 235 6681
imp 6682 92
imp 6683 92
all 6684
imp 6685 92
imp 6686 92
all 6687
imp 6688 92
+ 1456 750
= 172 6690
imp 6691 92
all 6692
imp 6693 92
imp 6694 1325
all 6695
all 6696
s 1158
* 6698 8
s 6699
= 725 6700
imp 6701 92
all 6702
imp 6703 92
* 0 6700
+ 6705 115
= 20 6706
imp 6707 92
all 6708
imp 6709 92
imp 6710 92
imp 6704 6711
imp 6712 92
imp 6713 92
imp 6697 6714
imp 6715 92
imp 6716 92
imp 235 6717
imp 6718 92
imp 6719 92
all 6720
imp 6721 92
imp 6722 92
all 6723
imp 6724 92
s 6690
= 172 6726
imp 6727 92
all 6728
imp 6729 92
imp 6730 1325
all 6731
all 6732
s 6698
* 6734 8
s 6735
= 4759 6736
imp 6737 92
all 6738
imp 6739 92
* 0 6736
+ 6741 4757
= 20 6742
imp 6743 92
all 6744
imp 6745 92
imp 6746 92
imp 6740 6747
imp 6748 92
imp 6749 92
imp 6733 6750
imp 6751 92
imp 6752 92
imp 235 6753
imp 6754 92
imp 6755 92
all 6756
imp 6757 92
imp 6758 92
all 6759
imp 6760 92
imp 6725 6761
imp 853 2899
all 6763
all 6764
= 5002 862
imp 6766 92
all 6767
imp 6768 92
+ 867 5000
= 20 6770
imp 6771 92
all 6772
imp 6773 92
imp 6774 92
imp 6769 6775
imp 6776 92
imp 6777 92
imp 6765 6778
imp 6779 92
imp 6780 92
imp 235 6781
imp 6782 92
imp 6783 92
all 6784
imp 6785 92
imp 6786 92
all 6787
imp 6788 92
imp 2913 6789
all 6790
spec 890 255 1609
spec 6791 136 6792
spec 6762 314 6793
= 5998 6700
imp 6795 92
all 6796
imp 6797 92
+ 6705 5996
= 20 6799
imp 6800 92
all 6801
imp 6802 92
imp 6803 92
imp 6798 6804
imp 6805 92
imp 6806 92
imp 6697 6807
imp 6808 92
imp 6809 92
imp 235 6810
imp 6811 92
imp 6812 92
all 6813
imp 6814 92
imp 6815 92
all 6816
imp 6817 92
imp 3698 6818
spec 6819 0 1609
mp 3293 6820 1609
mp 6689 6794 6821
subst 6542 6543 6544 6652 6822
subst 6465 6466 151 6512 6823
intro 6824
mp 5793 1609 1609
intro 6826
intro 6827
mp 5795 1609 6828
intro 6829
dne 6830
mp 5793 6825 6831
intro 6832
mp 3293 1609 1609
intro 6834
intro 6835
mp 5795 1609 6836
intro 6837
dne 6838
mp 3293 6833 6839
intro 6840
mp 5796 6841 1609
mp 6429 1609 6842
intro 6843
gen 6844
mp 5798 6389 6845
intro 6846
dne 6847
intro 6848
gen 6849
intro 6850
gen 6851
mp 6236 6366 6852
intro 6853
gen 6854
gen 6855
gen 6856
mp 1204 6195 6857
intro 6858
imp 4011 3997
imp 6860 92
imp 6861 92
imp 235 6862
imp 6863 92
imp 6864 92
all 6865
imp 6866 92
imp 6867 92
all 6868
imp 6869 92
imp 4035 107
imp 6870 6871
all 6872
all 6873
imp 1155 6874
all 6875
imp 4071 4057
imp 6877 92
imp 6878 92
imp 235 6879
imp 6880 92
imp 6881 92
all 6882
imp 6883 92
imp 6884 92
all 6885
imp 6886 92
imp 4082 107
imp 6887 6888
all 6889
all 6890
ind 1155
spec 4125 8 4126
mp 6887 6893 1609
subst 1531 54 0 4131 6894
intro 6895
intro 6896
gen 6897
gen 6898
mp 6891 6892 6899
= 20 5770
imp 6901 92
imp 5769 6902
imp 6903 92
imp 6904 92
all 6905
imp 4279 4184
imp 6907 92
imp 6908 92
imp 235 6909
imp 6910 92
imp 6911 92
all 6912
imp 6913 92
imp 6914 92
all 6915
imp 6916 92
imp 4272 5794
imp 6918 92
imp 6919 92
all 6920
imp 6921 92
imp 6917 6922
imp 853 1472
all 6924
all 6925
imp 6926 1054
imp 6927 92
imp 6928 92
imp 235 6929
imp 6930 92
imp 6931 92
all 6932
imp 6933 92
imp 6934 92
all 6935
imp 6936 92
imp 3303 1104
imp 6938 92
imp 6939 92
imp 235 6940
imp 6941 92
imp 6942 92
all 6943
imp 6944 92
imp 6945 92
all 6946
imp 6947 92
imp 6948 4211
imp 6949 92
imp 6950 92
all 6951
imp 6952 92
imp 6937 6953
all 6954
spec 1126 115 1609
spec 6955 20 6956
spec 6923 8 6957
mp 6870 6958 1609
= 115 20
* 20 572
= 6961 0
subst 4594 20 2625 4607 4596
= 6961 2626
imp 4261 3851
imp 6965 92
imp 6966 92
imp 235 6967
imp 6968 92
imp 6969 92
all 6970
imp 6971 92
imp 6972 92
all 6973
imp 6974 92
imp 4346 4504
imp 6976 92
imp 6977 92
imp 235 6978
imp 6979 92
imp 6980 92
all 6981
imp 6982 92
imp 6983 92
all 6984
imp 6985 92
imp 4373 1531
imp 6986 6987
imp 4578 107
imp 5674 6989
all 6990
spec 6991 8 1609
spec 6988 0 6992
= 115 256
imp 6994 92
imp 6975 6995
mp 6975 1609 1609
intro 6997
intro 6998
mp 6996 1609 6999
intro 7000
dne 7001
mp 6975 6993 7002
mp 4272 7003 4615
refl 256
law 7005
subst 6964 8 0 7004 7006
subst 6962 2625 20 6963 7007
mp 6994 1609 1609
intro 7009
intro 7010
mp 6996 1609 7011
intro 7012
dne 7013
subst 4409 256 20 7008 7014
mp 6960 1609 7015
intro 7016
gen 7017
mp 4276 4382 7018
intro 7019
dne 7020
mp 40 1609 7021
intro 7022
gen 7023
mp 6906 6959 7024
intro 7025
dne 7026
intro 7027
intro 7028
gen 7029
gen 7030
intro 7031
gen 7032
mp 6876 6900 7033
gen 7034
mp 1157 6859 7035
intro 7036
imp 6906 92
= 115 2625
imp 7039 92
imp 4272 7040
imp 7041 92
imp 7042 92
all 7043
imp 7044 92
* 623 20
s 7046
= 10 7047
imp 7048 92
all 7049
imp 7050 92
* 0 7047
+ 7052 8
= 115 7053
imp 7054 92
all 7055
imp 7056 92
imp 7057 92
imp 7051 7058
imp 7059 92
imp 7060 92
all 7061
= 255 247
imp 7063 92
all 7064
imp 7065 92
imp 7066 92
imp 245 7067
imp 7068 92
imp 7069 92
all 7070
imp 7071 92
all 7072
spec 396 8 1609
spec 7073 0 7074
spec 394 115 7075
= 130 2626
imp 7077 92
imp 4373 7078
imp 7079 92
imp 7080 92
all 7081
imp 7082 92
spec 7081 0 1609
= 130 228
imp 7085 92
all 7086
imp 7087 92
imp 7088 92
imp 226 7089
imp 7090 92
= 572 247
imp 7092 92
all 7093
imp 7094 92
imp 7095 92
imp 245 7096
imp 7097 92
= 572 927
imp 7099 92
all 7100
imp 7101 92
imp 7102 92
imp 926 7103
imp 7104 92
imp 7098 7105
imp 1208 7106
all 7107
all 7108
= 172 1213
imp 7110 92
all 7111
imp 7112 92
+ 1218 20
= 130 7114
imp 7115 92
all 7116
imp 7117 92
imp 7118 92
imp 7113 7119
imp 7120 92
imp 7121 92
imp 7109 7122
imp 7123 92
imp 7124 92
imp 7091 7125
imp 7126 92
imp 7127 92
all 7128
imp 7129 92
spec 4270 20 1609
s 1698
= 220 7132
imp 7133 92
all 7134
imp 7135 92
* 0 7132
+ 7137 54
= 115 7138
imp 7139 92
all 7140
imp 7141 92
imp 7142 92
imp 7136 7143
imp 7144 92
* 259 130
s 7146
= 1072 7147
imp 7148 92
all 7149
imp 7150 92
* 0 7147
+ 7152 1070
= 255 7153
imp 7154 92
all 7155
imp 7156 92
imp 7157 92
imp 7151 7158
imp 7159 92
imp 807 7160
imp 1069 7161
all 7162
all 7163
imp 7164 7061
imp 7165 92
imp 7166 92
imp 7145 7167
imp 7168 92
spec 7128 8 1609
mp 7145 1609 1609
= 725 4160
imp 7172 92
all 7173
imp 7174 92
= 10 444
imp 7176 92
all 7177
imp 7178 92
* 0 444
+ 7180 8
= 572 7181
imp 7182 92
all 7183
imp 7184 92
imp 7185 92
imp 7179 7186
imp 7187 92
s 359
* 7189 255
s 7190
= 922 7191
imp 7192 92
all 7193
imp 7194 92
* 0 7191
+ 7196 920
= 572 7197
imp 7198 92
all 7199
imp 7200 92
imp 7201 92
imp 7195 7202
imp 7203 92
imp 7188 7204
imp 7175 7205
* 259 572
s 7207
= 1459 7208
imp 7209 92
all 7210
imp 7211 92
* 0 7208
+ 7213 1457
= 579 7214
imp 7215 92
all 7216
imp 7217 92
imp 7218 92
imp 7212 7219
imp 7220 92
imp 588 7221
imp 4308 7222
all 7223
spec 7224 8 1609
spec 7206 0 7225
= 2702 3835
imp 7227 92
all 7228
imp 7229 92
= 725 750
imp 7231 92
all 7232
imp 7233 92
imp 3531 5168
imp 7234 7235
spec 5518 572 5519
spec 7236 849 7237
mp 1069 7238 1609
spec 105 572 1609
mp 7230 7239 7240
mp 3977 7226 7241
mp 807 7242 1609
intro 7243
intro 7244
gen 7245
gen 7246
mp 7164 1609 7247
mp 7060 7248 1609
intro 7249
mp 7166 7171 7250
intro 7251
mp 7169 7170 7252
intro 7253
mp 7130 7131 7254
intro 7255
mp 4272 1609 7256
* 3981 20
s 7258
= 997 7259
imp 7260 92
all 7261
imp 7262 92
* 0 7259
+ 7264 995
= 115 7265
imp 7266 92
all 7267
imp 7268 92
imp 7269 92
imp 7263 7270
imp 7271 92
= 622 7259
imp 7273 92
all 7274
imp 7275 92
+ 7264 130
= 115 7277
imp 7278 92
all 7279
imp 7280 92
imp 7281 92
imp 7276 7282
imp 7283 92
* 4168 115
s 7285
= 4491 7286
imp 7287 92
all 7288
imp 7289 92
* 0 7286
+ 7291 255
= 130 7292
imp 7293 92
all 7294
imp 7295 92
imp 7296 92
imp 7290 7297
imp 7298 92
= 10 7286
imp 7300 92
all 7301
imp 7302 92
+ 7291 8
= 130 7304
imp 7305 92
all 7306
imp 7307 92
imp 7308 92
imp 7303 7309
imp 7310 92
imp 7311 4409
imp 7299 7312
* 4312 130
s 7314
= 172 7315
imp 7316 92
all 7317
imp 7318 92
* 0 7315
+ 7320 20
= 255 7321
imp 7322 92
all 7323
imp 7324 92
imp 7325 92
imp 7319 7326
imp 7327 92
= 10 7315
imp 7329 92
all 7330
imp 7331 92
+ 7320 8
= 255 7333
imp 7334 92
all 7335
imp 7336 92
imp 7337 92
imp 7332 7338
imp 7339 92
imp 7340 107
imp 7328 7341
all 7342
= 172 444
imp 7344 92
all 7345
imp 7346 92
+ 7180 20
= 572 7348
imp 7349 92
all 7350
imp 7351 92
imp 7352 92
imp 7347 7353
imp 7354 92
imp 7188 107
imp 7355 7356
all 7357
all 7358
= 579 522
imp 7360 92
all 7361
imp 7362 92
imp 7363 92
imp 520 7364
imp 7365 92
= 579 677
imp 7367 92
all 7368
imp 7369 92
imp 7370 92
imp 676 7371
imp 7372 92
imp 7373 107
imp 7366 7374
all 7375
all 7376
all 7377
spec 690 20 1609
spec 7378 8 7379
spec 7359 621 7380
spec 7343 115 7381
spec 7313 2625 7382
mp 7284 7383 1609
= 4491 623
imp 7385 92
all 7386
imp 7387 92
= 5351 849
imp 7389 92
all 7390
imp 7391 92
* 849 115
s 7393
= 10 7394
imp 7395 92
all 7396
imp 7397 92
* 0 7394
+ 7399 8
= 130 7400
imp 7401 92
all 7402
imp 7403 92
imp 7404 92
imp 7398 7405
imp 7406 92
= 820 7286
imp 7408 92
all 7409
imp 7410 92
+ 7291 818
= 130 7412
imp 7413 92
all 7414
imp 7415 92
imp 7416 92
imp 7411 7417
imp 7418 92
imp 7407 7419
imp 7392 7420
imp 3977 7161
all 7422
spec 7423 130 1609
spec 7421 0 7424
spec 95 621 1609
mp 7388 7425 7426
mp 7060 7427 1609
mp 7272 7384 7428
mp 7039 7257 7429
intro 7430
mp 7042 7084 7431
intro 7432
mp 7083 1609 7433
intro 7434
gen 7435
mp 7062 7076 7436
intro 7437
dne 7438
intro 7439
mp 1053 1609 1609
intro 7441
intro 7442
mp 1055 1609 7443
intro 7444
dne 7445
mp 1053 7440 7446
intro 7447
mp 856 1609 1609
intro 7449
intro 7450
mp 1055 1609 7451
intro 7452
dne 7453
mp 856 7448 7454
intro 7455
mp 1056 1609 1609
intro 7457
intro 7458
mp 1058 1609 7459
intro 7460
dne 7461
mp 1056 7456 7462
intro 7463
mp 235 1609 1609
intro 7465
intro 7466
mp 1058 1609 7467
intro 7468
dne 7469
mp 235 7464 7470
intro 7471
mp 1059 7472 1609
mp 7045 1609 7473
intro 7474
gen 7475
mp 1061 1609 7476
intro 7477
dne 7478
mp 7038 1609 7479
intro 7480
gen 7481
mp 1064 1609 7482
intro 7483
dne 7484
intro 7485
gen 7486
gen 7487
gen 7488
mp 1127 7037 7489
intro 7490
= 8 54
= 20 54
= 622 7132
imp 7494 92
all 7495
imp 7496 92
+ 7137 130
= 115 7498
imp 7499 92
all 7500
imp 7501 92
imp 7502 92
imp 7497 7503
imp 7504 92
= 10 7132
imp 7506 92
all 7507
imp 7508 92
+ 7137 8
= 115 7510
imp 7511 92
all 7512
imp 7513 92
imp 7514 92
imp 7509 7515
imp 7516 92
imp 7517 1893
imp 7505 7518
s 1714
= 172 7520
imp 7521 92
all 7522
imp 7523 92
* 0 7520
+ 7525 20
= 130 7526
imp 7527 92
all 7528
imp 7529 92
imp 7530 92
imp 7524 7531
imp 7532 92
= 10 7520
imp 7534 92
all 7535
imp 7536 92
+ 7525 8
= 130 7538
imp 7539 92
all 7540
imp 7541 92
imp 7542 92
imp 7537 7543
imp 7544 92
imp 7545 107
imp 7533 7546
all 7547
= 572 522
imp 7549 92
all 7550
imp 7551 92
imp 7552 92
imp 520 7553
imp 7554 92
= 572 677
imp 7556 92
all 7557
imp 7558 92
imp 7559 92
imp 676 7560
imp 7561 92
imp 7562 107
imp 7555 7563
all 7564
all 7565
all 7566
spec 690 8 1609
spec 7567 0 7568
spec 688 1 7569
spec 7548 20 7570
spec 7519 54 7571
mp 1025 7572 1609
mp 235 7573 1609
intro 7574
mp 1025 1609 1609
intro 7576
intro 7577
mp 1027 1609 7578
intro 7579
dne 7580
mp 1025 7575 7581
intro 7582
mp 1013 1609 1609
intro 7584
intro 7585
mp 1027 1609 7586
intro 7587
dne 7588
mp 1013 7583 7589
intro 7590
mp 1028 1609 1609
intro 7592
intro 7593
mp 1030 1609 7594
intro 7595
dne 7596
mp 1028 7591 7597
intro 7598
mp 1030 1609 7467
intro 7600
dne 7601
mp 235 7599 7602
intro 7603
mp 1031 7604 1609
mp 7493 1609 7605
intro 7606
gen 7607
mp 1033 1609 7608
intro 7609
dne 7610
mp 7492 1609 7611
intro 7612
gen 7613
mp 1036 1609 7614
intro 7615
dne 7616
intro 7617
gen 7618
gen 7619
mp 1041 7491 7620
intro 7621
= 2614 20
imp 7623 92
all 7624
imp 7625 92
= 116 151
imp 7627 92
all 7628
imp 7629 92
= 131 149
imp 7631 92
all 7632
imp 7633 92
= 150 8
imp 7635 92
all 7636
imp 7637 92
imp 7638 695
imp 7634 7639
imp 111 3620
imp 3300 7641
all 7642
spec 128 20 1609
spec 7643 73 7644
spec 7640 8 7645
= 131 5932
imp 7647 92
all 7648
imp 7649 92
imp 305 7650
spec 335 20 1609
spec 7651 0 7652
imp 5717 305
imp 100 7654
spec 213 1 1609
spec 7655 0 7656
spec 100 0 1609
mp 100 7657 7658
subst 194 1 0 1609 2548
mp 194 1609 7660
intro 7661
mp 5717 7659 7662
mp 305 7653 7663
mp 7630 7646 7664
= 151 0
imp 7666 7638
spec 113 73 1609
spec 7667 8 7668
mp 987 7669 1609
mp 7626 7665 7670
intro 7671
* 20 1
mul0 20
law 7674
= 151 314
refl 73
law 7677
subst 7676 0 1 1609 7678
subst 7666 7673 1 7675 7679
= 0 151
subst 7681 73 8 1609 7678
subst 1531 73 1 7680 7682
mp 1420 1609 7683
intro 7684
mp 195 7672 7685
mp 120 1609 7686
intro 7687
gen 7688
mp 989 1609 7689
intro 7690
dne 7691
intro 7692
intro 7693
gen 7694
gen 7695
mp 994 7622 7696
intro 7697
mp 974 1609 1609
intro 7699
intro 7700
mp 976 5595 7701
intro 7702
dne 7703
mp 904 7704 1609
mp 908 7705 1609
intro 7706
intro 7707
intro 7708
gen 7709
gen 7710
gen 7711
mp 986 7698 7712
intro 7713
imp 207 92
spec 619 0 1609
spec 618 8 7716
mp 7715 7717 1609
mp 189 1609 7718
intro 7719
dne 7720
intro 7721
gen 7722
gen 7723
mp 900 7714 7724
intro 7725
imp 1065 92
all 7727
imp 7728 92
imp 894 7729
all 7730
imp 1037 92
all 7732
imp 7733 92
ind 894
spec 7732 54 1609
spec 290 0 1609
mp 290 7736 7737
intro 7738
mp 7734 7735 7739
imp 4035 92
all 7741
imp 7742 92
* 0 20
spec 7741 7744 1609
* 115 572
s 7746
+ 7747 0
= 7748 3983
imp 7749 92
all 7750
imp 7751 92
+ 3988 7746
= 20 7753
imp 7754 92
all 7755
imp 7756 92
imp 7757 92
imp 7752 7758
imp 7759 92
imp 7760 92
imp 4011 7761
imp 7762 92
imp 7763 92
imp 235 7764
imp 7765 92
imp 7766 92
all 7767
imp 7768 92
imp 7769 92
all 7770
imp 7771 92
imp 1115 7772
* 115 579
s 7774
+ 7775 0
= 7776 862
imp 7777 92
all 7778
imp 7779 92
+ 867 7774
= 20 7781
imp 7782 92
all 7783
imp 7784 92
imp 7785 92
imp 7780 7786
imp 7787 92
imp 7788 92
imp 5781 7789
imp 7790 92
imp 7791 92
imp 235 7792
imp 7793 92
imp 7794 92
all 7795
imp 7796 92
imp 7797 92
all 7798
imp 7799 92
imp 949 7800
all 7801
spec 890 20 1609
spec 7802 8 7803
spec 7773 0 7804
mp 848 7805 1609
mp 887 7745 7806
intro 7807
mp 7743 1609 7808
intro 7809
gen 7810
mp 893 1609 7811
intro 7812
dne 7813
intro 7814
gen 7815
mp 7731 7740 7816
gen 7817
mp 896 7726 7818
intro 7819
* 130 572
s 7821
+ 7822 0
= 7823 3983
imp 7824 92
all 7825
imp 7826 92
+ 3988 7821
= 20 7828
imp 7829 92
all 7830
imp 7831 92
imp 7832 92
imp 7827 7833
imp 7834 92
imp 7835 92
imp 4011 7836
imp 7837 92
imp 7838 92
imp 235 7839
imp 7840 92
imp 7841 92
all 7842
imp 7843 92
imp 7844 92
all 7845
imp 7846 92
* 255 579
s 7848
+ 7849 0
= 7850 4170
imp 7851 92
all 7852
imp 7853 92
+ 4175 7848
= 20 7855
imp 7856 92
all 7857
imp 7858 92
imp 7859 92
imp 7854 7860
imp 7861 92
imp 7862 92
imp 4279 7863
imp 7864 92
imp 7865 92
imp 235 7866
imp 7867 92
imp 7868 92
all 7869
imp 7870 92
imp 7871 92
all 7872
imp 7873 92
= 10 441
imp 7875 92
all 7876
imp 7877 92
* 0 441
+ 7879 8
= 572 7880
imp 7881 92
all 7882
imp 7883 92
imp 7884 92
imp 7878 7885
imp 7886 92
imp 7887 254
imp 4164 7888
all 7889
all 7890
imp 7891 92
imp 7862 7892
imp 7893 92
imp 7894 92
all 7895
imp 7896 92
imp 7897 92
all 7898
imp 588 254
imp 4308 7900
all 7901
all 7902
imp 7903 92
imp 4327 7904
imp 7905 92
imp 7906 92
all 7907
imp 7908 92
imp 7909 92
all 7910
imp 7911 92
* 20 130
= 783 752
imp 7914 92
all 7915
imp 7916 92
imp 7917 92
imp 749 7918
imp 7919 92
imp 7920 254
imp 743 7921
all 7922
all 7923
imp 7924 92
imp 739 7925
imp 7926 92
imp 7927 92
all 7928
imp 7929 92
imp 7930 92
all 7931
imp 7932 92
all 7933
all 7934
spec 775 8 1609
spec 7935 0 7936
spec 773 359 7937
spec 7912 7913 7938
* 572 750
s 7940
+ 7941 0
= 7942 4314
imp 7943 92
all 7944
imp 7945 92
+ 4319 7940
= 20 7947
imp 7948 92
all 7949
imp 7950 92
imp 7951 92
imp 7946 7952
imp 7953 92
imp 7954 92
imp 4311 7955
imp 7956 92
imp 7957 92
imp 235 7958
imp 7959 92
imp 7960 92
all 7961
imp 7962 92
imp 7963 92
all 7964
imp 7965 92
s 1456
= 172 7967
imp 7968 92
all 7969
imp 7970 92
imp 7971 1325
all 7972
all 7973
* 579 783
s 7975
+ 7976 0
s 4160
* 7978 8
s 7979
= 7977 7980
imp 7981 92
all 7982
imp 7983 92
* 0 7980
+ 7985 7975
= 20 7986
imp 7987 92
all 7988
imp 7989 92
imp 7990 92
imp 7984 7991
imp 7992 92
imp 7993 92
imp 7974 7994
imp 7995 92
imp 7996 92
imp 235 7997
imp 7998 92
imp 7999 92
all 8000
imp 8001 92
imp 8002 92
all 8003
imp 8004 92
= 115 228
imp 8006 92
all 8007
imp 8008 92
imp 8009 92
imp 226 8010
imp 8011 92
= 255 1464
imp 8013 92
all 8014
imp 8015 92
imp 8016 92
imp 1463 8017
imp 8018 92
imp 7069 8019
imp 4308 8020
all 8021
all 8022
= 115 7947
imp 8024 92
all 8025
imp 8026 92
imp 8027 92
imp 7946 8028
imp 8029 92
imp 8030 92
imp 8023 8031
imp 8032 92
imp 8033 92
imp 8012 8034
imp 8035 92
imp 8036 92
all 8037
imp 8038 92
spec 8003 8 1609
spec 8037 0 1609
= 220 7520
imp 8042 92
all 8043
imp 8044 92
+ 7525 54
= 130 8046
imp 8047 92
all 8048
imp 8049 92
imp 8050 92
imp 8045 8051
imp 8052 92
= 292 849
imp 8054 92
all 8055
imp 8056 92
= 292 3835
imp 8058 92
all 8059
imp 8060 92
s 1731
= 10 8062
imp 8063 92
all 8064
imp 8065 92
* 0 8062
+ 8067 8
= 255 8068
imp 8069 92
all 8070
imp 8071 92
imp 8072 92
imp 8066 8073
imp 8074 92
imp 8075 7517
imp 8061 8076
spec 7890 1 1609
spec 8077 54 8078
spec 296 255 1609
mp 8057 8079 8080
mp 8053 8081 1609
mp 235 1609 8082
= 8 579
imp 8084 92
* 259 255
s 8086
= 922 8087
imp 8088 92
all 8089
imp 8090 92
* 0 8087
+ 8092 920
= 572 8093
imp 8094 92
all 8095
imp 8096 92
imp 8097 92
imp 8091 8098
imp 8099 92
+ 259 0
= 8101 4160
imp 8102 92
all 8103
imp 8104 92
+ 7189 0
= 8106 4304
imp 8107 92
all 8108
imp 8109 92
* 7189 572
s 8111
= 10 8112
imp 8113 92
all 8114
imp 8115 92
* 0 8112
+ 8117 8
= 579 8118
imp 8119 92
all 8120
imp 8121 92
imp 8122 92
imp 8116 8123
imp 8124 92
* 7189 130
s 8126
= 10 8127
imp 8128 92
all 8129
imp 8130 92
* 0 8127
+ 8132 8
= 255 8133
imp 8134 92
all 8135
imp 8136 92
imp 8137 92
imp 8131 8138
imp 8139 92
imp 8125 8140
imp 8110 8141
* 0 750
imp 759 7887
imp 7971 8144
all 8145
spec 8146 9 1609
spec 8142 8143 8147
= 8106 9
imp 8149 92
all 8150
imp 8151 92
imp 5168 8152
spec 178 9 1609
spec 8153 579 8154
mp 1208 8155 1609
mp 8105 8148 8156
= 725 783
imp 8158 92
all 8159
imp 8160 92
* 359 572
s 8162
= 10 8163
imp 8164 92
all 8165
imp 8166 92
* 0 8163
+ 8168 8
= 579 8169
imp 8170 92
all 8171
imp 8172 92
imp 8173 92
imp 8167 8174
imp 8175 92
= 1459 8112
imp 8177 92
all 8178
imp 8179 92
+ 8117 1457
= 579 8181
imp 8182 92
all 8183
imp 8184 92
imp 8185 92
imp 8180 8186
imp 8187 92
imp 8176 8188
imp 8161 8189
* 259 579
s 8191
= 1312 8192
imp 8193 92
all 8194
imp 8195 92
* 0 8192
+ 8197 1310
= 750 8198
imp 8199 92
all 8200
imp 8201 92
imp 8202 92
imp 8196 8203
imp 8204 92
imp 759 8205
imp 4343 8206
all 8207
spec 8208 8 1609
spec 8190 0 8209
mp 1208 8210 1609
all 8146
s 1309
= 172 8213
imp 8214 92
all 8215
imp 8216 92
imp 8217 793
all 8218
all 8219
= 725 4304
imp 8221 92
all 8222
imp 8223 92
imp 684 8176
imp 8224 8225
imp 8220 8226
s 2883
= 172 8228
imp 8229 92
all 8230
imp 8231 92
* 171 783
s 8233
= 10 8234
imp 8235 92
all 8236
imp 8237 92
* 0 8234
+ 8239 8
= 1456 8240
imp 8241 92
all 8242
imp 8243 92
imp 8244 92
imp 8238 8245
imp 8246 92
imp 8247 759
imp 8232 8248
all 8249
all 8250
imp 7887 759
imp 7971 8252
imp 8251 8253
all 8254
* 171 1456
s 8256
= 10 8257
imp 8258 92
all 8259
imp 8260 92
* 0 8257
+ 8262 8
= 1309 8263
imp 8264 92
all 8265
imp 8266 92
imp 8267 92
imp 8261 8268
imp 8269 92
imp 8270 792
imp 571 8271
all 8272
all 8273
imp 588 792
imp 800 8275
imp 8274 8276
all 8277
all 8278
* 171 1309
s 8280
= 10 8281
imp 8282 92
all 8283
imp 8284 92
* 0 8281
+ 8286 8
= 2883 8287
imp 8288 92
all 8289
imp 8290 92
imp 8291 92
imp 8285 8292
imp 8293 92
= 1456 581
imp 8295 92
all 8296
imp 8297 92
imp 8298 92
imp 578 8299
imp 8300 92
imp 8294 8301
imp 571 8302
all 8303
all 8304
= 750 703
imp 8306 92
all 8307
imp 8308 92
imp 8309 92
imp 701 8310
imp 8311 92
imp 8312 8247
imp 800 8313
imp 8305 8314
all 8315
all 8316
all 8317
* 171 2883
s 8319
= 10 8320
imp 8321 92
all 8322
imp 8323 92
* 0 8320
+ 8325 8
= 2974 8326
imp 8327 92
all 8328
imp 8329 92
imp 8330 92
imp 8324 8331
imp 8332 92
imp 8333 588
imp 571 8334
all 8335
all 8336
imp 807 8270
imp 800 8338
imp 8337 8339
all 8340
all 8341
all 8342
all 8343
= 3083 785
imp 8345 92
all 8346
imp 8347 92
imp 8348 92
imp 782 8349
imp 8350 92
imp 8351 588
imp 571 8352
all 8353
all 8354
= 2883 581
imp 8356 92
all 8357
imp 8358 92
imp 8359 92
imp 578 8360
imp 8361 92
imp 807 8362
imp 800 8363
imp 8355 8364
all 8365
all 8366
all 8367
all 8368
all 8369
spec 816 255 1609
spec 8370 130 8371
spec 8344 115 8372
spec 8318 20 8373
spec 8279 3835 8374
spec 8255 8 8375
spec 8227 0 8376
mp 8212 8377 1609
mp 4164 8378 1609
mp 254 8379 1609
mp 7887 8211 8380
mp 8100 8157 8381
intro 8382
= 28 750
imp 8384 92
all 8385
imp 8386 92
imp 1531 92
imp 8388 5168
imp 124 8389
spec 213 8 1609
spec 8390 579 8391
imp 5315 124
spec 328 8 1609
spec 8393 579 8394
mp 4164 8395 1609
mp 8387 8392 8396
mp 8085 8397 1609
mp 1208 8383 8398
mp 934 1609 8399
intro 8400
* 20 1456
s 8402
+ 8403 0
s 9
* 8405 130
s 8406
= 8404 8407
imp 8408 92
all 8409
imp 8410 92
* 0 8407
+ 8412 8402
= 255 8413
imp 8414 92
all 8415
imp 8416 92
imp 8417 92
imp 8411 8418
imp 8419 92
subst 4092 8 579 1609 4112
s 4304
* 8422 130
s 8423
= 1459 8424
imp 8425 92
all 8426
imp 8427 92
* 0 8424
+ 8429 1457
= 255 8430
imp 8431 92
all 8432
imp 8433 92
imp 8434 92
imp 8428 8435
imp 8436 92
* 4160 115
s 8438
= 10 8439
imp 8440 92
all 8441
imp 8442 92
* 0 8439
+ 8444 8
= 130 8445
imp 8446 92
all 8447
imp 8448 92
imp 8449 92
imp 8443 8450
imp 8451 92
+ 3835 0
= 8453 8439
imp 8454 92
all 8455
imp 8456 92
+ 8444 579
= 130 8458
imp 8459 92
all 8460
imp 8461 92
imp 8462 92
imp 8457 8463
imp 8464 92
+ 4160 0
* 4304 130
s 8467
= 8466 8468
imp 8469 92
all 8470
imp 8471 92
* 0 8468
+ 8473 750
= 255 8474
imp 8475 92
all 8476
imp 8477 92
imp 8478 92
imp 8472 8479
imp 8480 92
= 10 8468
imp 8482 92
all 8483
imp 8484 92
+ 8473 8
= 255 8486
imp 8487 92
all 8488
imp 8489 92
imp 8490 92
imp 8485 8491
imp 8492 92
= 579 0
imp 8493 8494
imp 8481 8495
* 7967 255
s 8497
= 172 8498
imp 8499 92
all 8500
imp 8501 92
* 0 8498
+ 8503 20
= 572 8504
imp 8505 92
all 8506
imp 8507 92
imp 8508 92
imp 8502 8509
imp 8510 92
= 10 8498
imp 8512 92
all 8513
imp 8514 92
+ 8503 8
= 572 8516
imp 8517 92
all 8518
imp 8519 92
imp 8520 92
imp 8515 8521
imp 8522 92
imp 8523 107
imp 8511 8524
all 8525
= 172 8163
imp 8527 92
all 8528
imp 8529 92
+ 8168 20
= 579 8531
imp 8532 92
all 8533
imp 8534 92
imp 8535 92
imp 8530 8536
imp 8537 92
imp 8176 107
imp 8538 8539
all 8540
all 8541
= 750 522
imp 8543 92
all 8544
imp 8545 92
imp 8546 92
imp 520 8547
imp 8548 92
= 750 677
imp 8550 92
all 8551
imp 8552 92
imp 8553 92
imp 676 8554
imp 8555 92
imp 8556 107
imp 8549 8557
all 8558
all 8559
all 8560
spec 690 115 1609
spec 8561 20 8562
spec 8542 579 8563
spec 8526 572 8564
spec 8496 0 8565
* 4160 255
s 8567
= 8453 8568
imp 8569 92
all 8570
imp 8571 92
* 0 8568
+ 8573 579
= 572 8574
imp 8575 92
all 8576
imp 8577 92
imp 8578 92
imp 8572 8579
imp 8580 92
= 8466 4160
imp 8582 92
all 8583
imp 8584 92
+ 4304 0
= 8586 4304
imp 8587 92
all 8588
imp 8589 92
* 4304 572
s 8591
= 10 8592
imp 8593 92
all 8594
imp 8595 92
* 0 8592
+ 8597 8
= 579 8598
imp 8599 92
all 8600
imp 8601 92
imp 8602 92
imp 8596 8603
imp 8604 92
imp 8605 8493
imp 8590 8606
spec 8146 579 1609
spec 8607 572 8608
spec 95 3835 1609
mp 8585 8609 8610
mp 8581 8611 1609
mp 8465 8566 8612
= 172 485
imp 8614 92
all 8615
imp 8616 92
* 0 485
+ 8618 20
= 255 8619
imp 8620 92
all 8621
imp 8622 92
imp 8623 92
imp 8617 8624
imp 8625 92
subst 8626 8 579 1609 1609
mp 8452 8613 8627
subst 8437 572 0 8628 1609
subst 8420 579 8 8421 8629
mp 934 1609 8630
intro 8631
mp 8085 8401 8632
intro 8633
dne 8634
intro 8635
intro 8636
gen 8637
gen 8638
mp 4279 1609 8639
mp 7862 8640 1609
intro 8641
mp 7865 8083 8642
intro 8643
mp 7868 8041 8644
intro 8645
mp 8039 8040 8646
intro 8647
intro 8648
mp 7891 1609 1609
intro 8650
intro 8651
mp 7893 1609 8652
intro 8653
dne 8654
mp 7891 8649 8655
intro 8656
mp 7862 1609 1609
intro 8658
intro 8659
mp 7893 1609 8660
intro 8661
dne 8662
mp 7862 8657 8663
intro 8664
mp 7894 8665 1609
mp 8005 1609 8666
intro 8667
gen 8668
mp 7896 1609 8669
intro 8670
dne 8671
mp 7966 1609 8672
intro 8673
gen 8674
mp 7899 7939 8675
intro 8676
dne 8677
intro 8678
mp 739 1609 1609
intro 8680
intro 8681
mp 838 1609 8682
intro 8683
dne 8684
mp 739 8679 8685
intro 8686
mp 836 1609 1609
intro 8688
intro 8689
mp 838 1609 8690
intro 8691
dne 8692
mp 836 8687 8693
intro 8694
mp 839 1609 1609
intro 8696
intro 8697
mp 841 1609 8698
intro 8699
dne 8700
mp 839 8695 8701
intro 8702
mp 841 1609 7467
intro 8704
dne 8705
mp 235 8703 8706
intro 8707
mp 842 8708 1609
mp 7874 1609 8709
intro 8710
gen 8711
mp 844 1609 8712
intro 8713
dne 8714
mp 7847 1609 8715
intro 8716
gen 8717
mp 847 1609 8718
intro 8719
dne 8720
intro 8721
gen 8722
gen 8723
gen 8724
mp 891 7820 8725
intro 8726
* 359 579
s 8728
= 10 8729
imp 8730 92
all 8731
imp 8732 92
* 0 8729
+ 8734 8
= 750 8735
imp 8736 92
all 8737
imp 8738 92
imp 8739 92
imp 8733 8740
imp 8741 92
imp 8742 92
all 8743
imp 792 92
all 8745
imp 8746 92
= 1456 247
imp 8748 92
all 8749
imp 8750 92
imp 8751 92
imp 245 8752
imp 8753 92
imp 8754 92
all 8755
imp 8756 92
all 8757
spec 396 572 1609
spec 8758 255 8759
spec 8747 8 8760
= 172 8729
imp 8762 92
all 8763
imp 8764 92
+ 8734 20
= 750 8766
imp 8767 92
all 8768
imp 8769 92
imp 8770 92
imp 8765 8771
imp 8772 92
* 621 750
s 8774
= 10 8775
imp 8776 92
all 8777
imp 8778 92
* 0 8775
+ 8780 8
= 783 8781
imp 8782 92
all 8783
imp 8784 92
imp 8785 92
imp 8779 8786
imp 8787 92
* 621 572
s 8789
= 172 8790
imp 8791 92
all 8792
imp 8793 92
* 0 8790
+ 8795 20
= 579 8796
imp 8797 92
all 8798
imp 8799 92
imp 8800 92
imp 8794 8801
imp 8802 92
= 10 8790
imp 8804 92
all 8805
imp 8806 92
+ 8795 8
= 579 8808
imp 8809 92
all 8810
imp 8811 92
imp 8812 92
imp 8807 8813
imp 8814 92
imp 8815 107
imp 8803 8816
* 623 579
s 8818
= 172 8819
imp 8820 92
all 8821
imp 8822 92
* 0 8819
+ 8824 20
= 750 8825
imp 8826 92
all 8827
imp 8828 92
imp 8829 92
imp 8823 8830
imp 8831 92
= 10 8819
imp 8833 92
all 8834
imp 8835 92
+ 8824 8
= 750 8837
imp 8838 92
all 8839
imp 8840 92
imp 8841 92
imp 8836 8842
imp 8843 92
imp 8844 107
imp 8832 8845
all 8846
* 359 750
s 8848
= 172 8849
imp 8850 92
all 8851
imp 8852 92
* 0 8849
+ 8854 20
= 783 8855
imp 8856 92
all 8857
imp 8858 92
imp 8859 92
imp 8853 8860
imp 8861 92
= 10 8849
imp 8863 92
all 8864
imp 8865 92
+ 8854 8
= 783 8867
imp 8868 92
all 8869
imp 8870 92
imp 8871 92
imp 8866 8872
imp 8873 92
imp 8874 107
imp 8862 8875
all 8876
all 8877
= 1456 522
imp 8879 92
all 8880
imp 8881 92
imp 8882 92
imp 520 8883
imp 8884 92
= 1456 677
imp 8886 92
all 8887
imp 8888 92
imp 8889 92
imp 676 8890
imp 8891 92
imp 8892 107
imp 8885 8893
all 8894
all 8895
all 8896
spec 690 255 1609
spec 8897 130 8898
spec 8878 20 8899
spec 8847 0 8900
spec 8817 8 8901
= 622 255
imp 8903 92
all 8904
imp 8905 92
imp 8788 8815
imp 8906 8907
imp 743 8248
all 8909
spec 8910 20 1609
spec 8908 0 8911
mp 5205 8912 1609
mp 8742 8913 1609
mp 7188 8902 8914
mp 7355 8915 1609
subst 8788 0 8 8916 1609
mp 8773 1609 8917
intro 8918
gen 8919
mp 8744 8761 8920
intro 8921
dne 8922
intro 8923
intro 8924
intro 8925
gen 8926
gen 8927
gen 8928
gen 8929
gen 8930
gen 8931
gen 8932
mp 817 8727 8933
intro 8934
imp 424 344
imp 305 8936
all 8937
+ 255 20
+ 8939 0
= 8940 8
imp 8941 92
all 8942
imp 8943 92
imp 8944 92
imp 8938 8945
imp 8946 92
imp 8947 92
imp 305 8948
imp 8949 92
imp 8950 92
all 8951
+ 572 115
+ 8953 0
= 8954 8
imp 8955 92
all 8956
imp 8957 92
imp 8958 92
imp 347 8959
imp 8960 92
imp 8961 92
imp 305 8962
imp 8963 92
imp 8964 92
all 8965
imp 8966 92
spec 357 116 1609
spec 8967 8 8968
imp 792 254
imp 1069 8970
all 8971
all 8972
imp 8973 92
imp 1139 8974
imp 8975 92
imp 8976 92
all 8977
imp 8978 92
imp 8979 92
all 8980
imp 8981 92
imp 759 710
imp 743 8983
all 8984
all 8985
imp 8986 92
all 8987
imp 4993 344
imp 305 8989
all 8990
imp 792 710
imp 1069 8992
all 8993
all 8994
imp 8995 92
all 8996
imp 8997 92
imp 3400 8998
imp 8991 8999
imp 305 9000
imp 8247 710
imp 571 9002
all 9003
all 9004
imp 9005 92
all 9006
imp 9007 92
imp 3446 9008
imp 347 9009
imp 305 9010
all 9011
= 1309 581
imp 9013 92
all 9014
imp 9015 92
imp 9016 92
imp 578 9017
imp 9018 92
imp 9019 710
imp 571 9020
all 9021
all 9022
imp 9023 92
all 9024
imp 9025 92
imp 3531 9026
imp 347 9027
imp 305 9028
all 9029
all 9030
spec 723 130 1609
spec 9031 115 9032
spec 9012 20 9033
spec 9001 0 9034
mp 305 9035 1609
mp 8938 9036 1609
= 1288 8939
imp 9038 92
all 9039
imp 9040 92
= 1344 8953
imp 9042 92
all 9043
imp 9044 92
imp 8958 3400
imp 9045 9046
spec 3629 2564 3630
spec 9047 0 9048
= 2564 2564
spec 9039 8 1609
refl 2564
law 9052
mp 9050 9051 9053
intro 9054
mp 9041 9049 9055
mp 8944 9056 1609
mp 3620 9037 9057
imp 8247 254
imp 1208 9059
all 9060
all 9061
imp 9062 92
imp 4744 9063
imp 9064 92
imp 9065 92
all 9066
imp 9067 92
imp 9068 92
all 9069
imp 9070 92
* 623 115
s 9072
= 622 9073
imp 9074 92
all 9075
imp 9076 92
* 0 9073
+ 9078 130
= 8 9079
imp 9080 92
all 9081
imp 9082 92
imp 9083 92
imp 9077 9084
imp 9085 92
= 130 7880
imp 9087 92
all 9088
imp 9089 92
imp 9090 92
imp 7878 9091
imp 9092 92
= 115 7880
imp 9094 92
all 9095
imp 9096 92
imp 9097 92
imp 7878 9098
imp 9099 92
imp 9093 9100
imp 1069 9101
all 9102
all 9103
imp 9104 92
imp 9086 9105
imp 9106 92
imp 9107 92
all 9108
imp 4993 476
imp 305 9110
all 9111
= 11 572
imp 9113 92
all 9114
imp 9115 92
imp 9116 557
imp 305 9117
all 9118
* 849 130
s 9120
= 172 9121
imp 9122 92
all 9123
imp 9124 92
* 0 9121
+ 9126 20
= 8 9127
imp 9128 92
all 9129
imp 9130 92
imp 9131 92
imp 9125 9132
imp 9133 92
= 255 581
imp 9135 92
all 9136
imp 9137 92
imp 9138 92
imp 578 9139
imp 9140 92
imp 9141 595
imp 1208 9142
all 9143
all 9144
imp 9145 92
imp 9134 9146
imp 9147 92
imp 9148 92
all 9149
imp 9150 92
imp 340 9151
imp 9119 9152
imp 553 9153
imp 340 428
imp 305 9155
all 9156
= 8 7348
imp 9158 92
all 9159
imp 9160 92
imp 9161 92
imp 7347 9162
imp 9163 92
= 572 752
imp 9165 92
all 9166
imp 9167 92
imp 9168 92
imp 749 9169
imp 9170 92
= 115 752
imp 9172 92
all 9173
imp 9174 92
imp 9175 92
imp 749 9176
imp 9177 92
imp 9171 9178
imp 571 9179
all 9180
all 9181
imp 9182 92
imp 9164 9183
imp 9184 92
imp 9185 92
all 9186
imp 9187 92
imp 424 9188
imp 9157 9189
imp 420 9190
all 9191
spec 611 0 1609
spec 610 8 9193
spec 9192 115 9194
spec 9154 20 9195
mp 301 9196 1609
mp 9112 9197 1609
= 8954 20
imp 9199 92
all 9200
imp 9201 92
= 116 8953
imp 9203 92
all 9204
imp 9205 92
+ 579 130
= 131 9207
imp 9208 92
all 9209
imp 9210 92
+ 9207 0
= 9212 8
imp 9213 92
all 9214
imp 9215 92
imp 9216 695
imp 9211 9217
spec 7643 8939 7644
spec 9218 8 9219
+ 20 255
= 9221 8939
spec 9204 255 1609
spec 6571 255 6572
mp 9222 9223 9224
intro 9225
mp 9206 9220 9226
mp 9202 9227 1609
mp 120 9198 9228
imp 8270 254
imp 3831 9230
all 9231
all 9232
imp 9233 92
imp 5363 9234
imp 9235 92
imp 9236 92
all 9237
imp 9238 92
imp 9239 92
all 9240
imp 9241 92
spec 9240 0 1609
imp 792 9100
imp 1069 9244
all 9245
all 9246
imp 9247 92
imp 9086 9248
imp 9249 92
spec 9066 20 1609
mp 9086 1609 1609
= 255 8169
imp 9253 92
all 9254
imp 9255 92
imp 9256 92
imp 8167 9257
imp 9258 92
= 130 8169
imp 9260 92
all 9261
imp 9262 92
imp 9263 92
imp 8167 9264
imp 9265 92
imp 9259 9266
imp 7234 9267
= 255 752
imp 9269 92
all 9270
imp 9271 92
imp 9272 92
imp 749 9273
imp 9274 92
imp 9171 9275
imp 3831 9276
all 9277
spec 9278 8 1609
spec 9268 0 9279
mp 1069 9280 1609
* 359 783
s 9282
= 10 9283
imp 9284 92
all 9285
imp 9286 92
* 0 9283
+ 9288 8
= 1456 9289
imp 9290 92
all 9291
imp 9292 92
imp 9293 92
imp 9287 9294
imp 9295 92
imp 9296 9259
imp 7234 9297
imp 8270 9171
imp 3831 9299
all 9300
spec 9301 8 1609
spec 9298 0 9302
mp 1069 9303 1609
mp 792 9304 1609
mp 9093 9281 9305
intro 9306
intro 9307
gen 9308
gen 9309
mp 9247 9252 9310
intro 9311
mp 9250 9251 9312
intro 9313
mp 9068 9243 9314
intro 9315
intro 9316
mp 9104 1609 1609
intro 9318
intro 9319
mp 9106 1609 9320
intro 9321
dne 9322
mp 9104 9317 9323
intro 9324
intro 9252
intro 9326
mp 9106 1609 9327
intro 9328
dne 9329
mp 9086 9325 9330
intro 9331
mp 9107 9332 1609
mp 9242 1609 9333
intro 9334
gen 9335
mp 9109 9229 9336
intro 9337
dne 9338
mp 9071 1609 9339
intro 9340
gen 9341
mp 8988 9058 9342
intro 9343
dne 9344
intro 9345
mp 8944 1609 1609
intro 9347
intro 9348
mp 8946 1609 9349
intro 9350
dne 9351
mp 8944 9346 9352
intro 9353
mp 8938 1609 1609
intro 9355
intro 9356
mp 8946 1609 9357
intro 9358
dne 9359
mp 8938 9354 9360
intro 9361
mp 8947 1609 1609
intro 9363
intro 9364
mp 8949 1609 9365
intro 9366
dne 9367
mp 8947 9362 9368
intro 9369
mp 305 1609 1609
intro 9371
intro 9372
mp 8949 1609 9373
intro 9374
dne 9375
mp 305 9370 9376
intro 9377
mp 8950 9378 1609
mp 8982 1609 9379
intro 9380
gen 9381
mp 8952 8969 9382
intro 9383
dne 9384
gen 9385
gen 9386
gen 9387
gen 9388
mp 776 8935 9389
intro 9390
imp 759 9100
imp 4787 9392
all 9393
all 9394
imp 9395 92
all 9396
imp 9397 92
imp 340 9398
all 9399
= 28 20
imp 9401 92
all 9402
imp 9403 92
spec 9399 8 1609
spec 95 8 1609
mp 9404 9405 9406
intro 9407
= 172 621
imp 9409 92
all 9410
imp 9411 92
imp 9412 9392
all 9413
all 9414
imp 9415 92
all 9416
imp 9417 92
imp 483 9418
imp 9399 9419
all 9420
= 5 20
imp 9422 92
all 9423
imp 9424 92
imp 239 711
all 9426
all 9427
imp 9428 92
all 9429
imp 9430 92
imp 9425 9431
ind 9399
= 1 247
imp 9434 92
all 9435
imp 9436 92
imp 9437 92
imp 245 9438
imp 9439 92
imp 7887 9440
imp 239 9441
all 9442
all 9443
spec 9429 1 1609
= 725 1
imp 9446 92
all 9447
imp 9448 92
imp 100 5168
imp 9449 9450
spec 5518 1 5519
spec 9451 8 9452
mp 239 9453 1609
mp 9425 9454 5534
mp 5508 5509 9455
intro 9456
dne 9457
intro 9458
intro 9459
gen 9460
gen 9461
mp 9444 9445 9462
intro 9463
intro 9464
mp 9432 9433 9465
mp 340 1609 1609
= 172 623
imp 9468 92
all 9469
imp 9470 92
imp 792 595
imp 9471 9472
all 9473
all 9474
imp 9475 92
all 9476
imp 9477 92
imp 8176 92
all 9479
imp 759 92
all 9481
imp 9482 92
= 783 247
imp 9484 92
all 9485
imp 9486 92
imp 9487 92
imp 245 9488
imp 9489 92
imp 9490 92
all 9491
imp 9492 92
all 9493
spec 396 255 1609
spec 9494 130 9495
spec 9483 8 9496
imp 8247 9178
imp 853 9498
all 9499
all 9500
imp 9501 92
all 9502
imp 9503 92
* 621 255
s 9505
= 172 9506
imp 9507 92
all 9508
imp 9509 92
* 0 9506
+ 9511 20
= 8 9512
imp 9513 92
all 9514
imp 9515 92
imp 9516 92
imp 9510 9517
imp 9518 92
imp 9275 9178
imp 743 9520
all 9521
all 9522
imp 9523 92
imp 9519 9524
imp 9525 92
imp 9526 92
all 9527
= 62 572
imp 9529 92
all 9530
imp 9531 92
imp 4993 9532
imp 305 9533
all 9534
* 623 572
s 9536
= 172 9537
imp 9538 92
all 9539
imp 9540 92
* 0 9537
+ 9542 20
= 8 9543
imp 9544 92
all 9545
imp 9546 92
imp 9547 92
imp 9541 9548
imp 9549 92
= 572 785
imp 9551 92
all 9552
imp 9553 92
imp 9554 92
imp 782 9555
imp 9556 92
= 115 785
imp 9558 92
all 9559
imp 9560 92
imp 9561 92
imp 782 9562
imp 9563 92
imp 9557 9564
imp 1069 9565
all 9566
all 9567
imp 9568 92
imp 9550 9569
imp 9570 92
imp 9571 92
all 9572
imp 9573 92
imp 4993 9574
imp 9535 9575
imp 1269 9576
= 292 572
imp 9578 92
all 9579
imp 9580 92
= 62 579
imp 9582 92
all 9583
imp 9584 92
imp 340 9585
imp 305 9586
all 9587
= 8 8766
imp 9589 92
all 9590
imp 9591 92
imp 9592 92
imp 8765 9593
imp 9594 92
= 579 8240
imp 9596 92
all 9597
imp 9598 92
imp 9599 92
imp 8238 9600
imp 9601 92
= 115 8240
imp 9603 92
all 9604
imp 9605 92
imp 9606 92
imp 8238 9607
imp 9608 92
imp 9602 9609
imp 571 9610
all 9611
all 9612
imp 9613 92
imp 9595 9614
imp 9615 92
imp 9616 92
all 9617
imp 9618 92
imp 9116 9619
imp 9588 9620
imp 9581 9621
all 9622
= 750 581
imp 9624 92
all 9625
imp 9626 92
imp 9627 92
imp 578 9628
imp 9629 92
imp 9630 595
imp 571 9631
all 9632
all 9633
imp 9634 92
imp 567 9635
imp 9636 92
imp 9637 92
all 9638
imp 9639 92
imp 340 9640
imp 560 9641
imp 553 9642
all 9643
all 9644
spec 611 8 1609
spec 9645 115 9646
spec 9623 20 9647
spec 9577 0 9648
mp 420 9649 1609
= 11 579
imp 9651 92
all 9652
imp 9653 92
imp 9654 9532
imp 305 9655
spec 9656 0 1609
mp 305 9657 1609
= 131 572
imp 9659 92
all 9660
imp 9661 92
= 28 255
imp 9663 92
all 9664
imp 9665 92
imp 3620 111
imp 9666 9667
spec 128 0 1609
spec 127 115 9669
spec 9668 255 9670
mp 424 9671 1609
mp 9662 9672 1609
mp 9116 9658 9673
intro 9674
intro 9675
gen 9676
mp 431 9650 9677
= 2702 130
imp 9679 92
all 9680
imp 9681 92
imp 3531 111
imp 8387 9683
spec 127 572 9669
spec 9684 115 9685
* 621 579
s 9687
= 10 9688
imp 9689 92
all 9690
imp 9691 92
* 0 9688
+ 9693 8
= 750 9694
imp 9695 92
all 9696
imp 9697 92
imp 9698 92
imp 9692 9699
imp 9700 92
= 11 750
imp 9702 92
all 9703
imp 9704 92
imp 9701 9705
= 11 783
imp 9707 92
all 9708
imp 9709 92
imp 792 9710
all 9711
= 11 1456
imp 9713 92
all 9714
imp 9715 92
imp 8754 9716
all 9717
all 9718
spec 616 572 1609
spec 9719 255 9720
spec 9712 20 9721
spec 9706 0 9722
mp 8176 9723 1609
mp 9654 9686 9724
mp 9682 9725 1609
mp 424 9678 9726
imp 8270 9564
imp 3977 9728
all 9729
all 9730
imp 9731 92
all 9732
imp 9733 92
spec 9732 0 1609
= 8 255
imp 9736 92
= 725 579
imp 9738 92
all 9739
imp 9740 92
= 572 8867
imp 9742 92
all 9743
imp 9744 92
imp 9745 92
imp 8866 9746
imp 9747 92
= 130 8867
imp 9749 92
all 9750
imp 9751 92
imp 9752 92
imp 8866 9753
imp 9754 92
imp 9748 9755
imp 9741 9756
= 255 8240
imp 9758 92
all 9759
imp 9760 92
imp 9761 92
imp 8238 9762
imp 9763 92
imp 9602 9764
imp 1208 9765
all 9766
spec 9767 8 1609
spec 9757 0 9768
mp 743 9769 1609
* 359 1456
s 9771
= 10 9772
imp 9773 92
all 9774
imp 9775 92
* 0 9772
+ 9777 8
= 1309 9778
imp 9779 92
all 9780
imp 9781 92
imp 9782 92
imp 9776 9783
imp 9784 92
imp 9785 9748
imp 9741 9786
imp 8294 9602
imp 1208 9788
all 9789
spec 9790 8 1609
spec 9787 0 9791
mp 743 9792 1609
mp 8247 9793 1609
mp 9275 9770 9794
intro 9795
= 28 572
imp 9797 92
all 9798
imp 9799 92
spec 8390 255 8391
spec 8393 255 8394
mp 853 9802 1609
mp 9800 9801 9803
mp 9737 9804 1609
mp 743 9796 9805
mp 9178 1609 9806
intro 9807
* 9 750
s 9809
= 172 9810
imp 9811 92
all 9812
imp 9813 92
* 0 9810
+ 9815 20
= 130 9816
imp 9817 92
all 9818
imp 9819 92
imp 9820 92
imp 9814 9821
imp 9822 92
subst 4092 8 255 1609 4112
* 849 783
s 9825
= 10 9826
imp 9827 92
all 9828
imp 9829 92
* 0 9826
+ 9831 8
= 1456 9832
imp 9833 92
all 9834
imp 9835 92
imp 9836 92
imp 9830 9837
imp 9838 92
* 3835 750
s 9840
= 10 9841
imp 9842 92
all 9843
imp 9844 92
* 0 9841
+ 9846 8
= 130 9847
imp 9848 92
all 9849
imp 9850 92
imp 9851 92
imp 9845 9852
imp 9853 92
= 622 9826
imp 9855 92
all 9856
imp 9857 92
+ 9831 130
= 1456 9859
imp 9860 92
all 9861
imp 9862 92
imp 9863 92
imp 9858 9864
imp 9865 92
* 3835 1456
s 9867
= 4491 9868
imp 9869 92
all 9870
imp 9871 92
* 0 9868
+ 9873 255
= 1309 9874
imp 9875 92
all 9876
imp 9877 92
imp 9878 92
imp 9872 9879
imp 9880 92
= 10 9868
imp 9882 92
all 9883
imp 9884 92
+ 9873 8
= 1309 9886
imp 9887 92
all 9888
imp 9889 92
imp 9890 92
imp 9885 9891
imp 9892 92
imp 9893 4409
imp 9881 9894
* 4160 1309
s 9896
= 172 9897
imp 9898 92
all 9899
imp 9900 92
* 0 9897
+ 9902 20
= 2883 9903
imp 9904 92
all 9905
imp 9906 92
imp 9907 92
imp 9901 9908
imp 9909 92
= 10 9897
imp 9911 92
all 9912
imp 9913 92
+ 9902 8
= 2883 9915
imp 9916 92
all 9917
imp 9918 92
imp 9919 92
imp 9914 9920
imp 9921 92
imp 9922 107
imp 9910 9923
all 9924
* 359 2883
s 9926
= 172 9927
imp 9928 92
all 9929
imp 9930 92
* 0 9927
+ 9932 20
= 2974 9933
imp 9934 92
all 9935
imp 9936 92
imp 9937 92
imp 9931 9938
imp 9939 92
= 10 9927
imp 9941 92
all 9942
imp 9943 92
+ 9932 8
= 2974 9945
imp 9946 92
all 9947
imp 9948 92
imp 9949 92
imp 9944 9950
imp 9951 92
imp 9952 107
imp 9940 9953
all 9954
all 9955
= 3083 522
imp 9957 92
all 9958
imp 9959 92
imp 9960 92
imp 520 9961
imp 9962 92
= 3083 677
imp 9964 92
all 9965
imp 9966 92
imp 9967 92
imp 676 9968
imp 9969 92
imp 9970 107
imp 9963 9971
all 9972
all 9973
all 9974
spec 690 783 1609
spec 9975 750 9976
spec 9956 255 9977
spec 9925 115 9978
spec 9895 0 9979
mp 9866 9980 1609
mp 9839 9981 1609
subst 9854 115 0 9982 1609
intro 9983
* 9 1456
s 9985
= 172 9986
imp 9987 92
all 9988
imp 9989 92
* 0 9986
+ 9991 20
= 1309 9992
imp 9993 92
all 9994
imp 9995 92
imp 9996 92
imp 9990 9997
imp 9998 92
= 0 572
refl 255
law 10001
subst 10000 255 8 9824 10002
subst 9999 8 255 10003 1609
mp 9839 9984 10004
subst 9823 255 8 9824 10005
mp 9178 1609 10006
intro 10007
mp 9737 9808 10008
intro 10009
dne 10010
intro 10011
intro 10012
gen 10013
gen 10014
mp 9501 9735 10015
intro 10016
intro 10017
mp 9523 1609 1609
intro 10019
intro 10020
mp 9525 1609 10021
intro 10022
dne 10023
mp 9523 10018 10024
intro 10025
mp 9519 1609 1609
intro 10027
intro 10028
mp 9525 1609 10029
intro 10030
dne 10031
mp 9519 10026 10032
intro 10033
mp 9526 10034 1609
mp 9734 1609 10035
intro 10036
gen 10037
mp 9528 9727 10038
intro 10039
dne 10040
mp 9504 1609 10041
intro 10042
gen 10043
mp 9480 9497 10044
intro 10045
dne 10046
mp 9478 1609 10047
intro 10048
gen 10049
mp 9397 9467 10050
intro 10051
dne 10052
intro 10053
= 28 171
imp 10055 92
all 10056
imp 10057 92
imp 189 111
imp 10058 10059
spec 127 196 9669
spec 10060 20 10061
spec 105 0 1609
mp 105 10062 10063
mp 483 10064 1609
mp 340 10054 10065
intro 10066
intro 10067
gen 10068
mp 9421 9466 10069
mp 9400 9408 10070
intro 10071
intro 10072
intro 10073
gen 10074
gen 10075
gen 10076
gen 10077
mp 724 9391 10078
intro 10079
+ 530 8
= 10081 255
imp 10082 92
all 10083
imp 10084 92
imp 10085 92
imp 676 10086
imp 10087 92
+ 530 20
= 10089 255
imp 10090 92
all 10091
imp 10092 92
imp 10093 92
imp 520 10094
imp 10095 92
= 725 9506
imp 10097 92
all 10098
imp 10099 92
* 9506 0
+ 10101 115
= 10102 572
imp 10103 92
all 10104
imp 10105 92
imp 10106 92
imp 10100 10107
imp 10108 92
= 10 9506
imp 10110 92
all 10111
imp 10112 92
+ 10101 8
= 10114 572
imp 10115 92
all 10116
imp 10117 92
imp 10118 92
imp 10113 10119
imp 10120 92
imp 10121 1531
imp 10109 10122
* 9537 0
+ 10124 20
= 10125 579
imp 10126 92
all 10127
imp 10128 92
imp 10129 92
imp 9541 10130
imp 10131 92
= 10 9537
imp 10133 92
all 10134
imp 10135 92
+ 10124 8
= 10137 579
imp 10138 92
all 10139
imp 10140 92
imp 10141 92
imp 10136 10142
imp 10143 92
imp 10144 107
imp 10132 10145
all 10146
= 647 750
imp 10148 92
all 10149
imp 10150 92
imp 10151 92
imp 646 10152
imp 10153 92
= 365 750
imp 10155 92
all 10156
imp 10157 92
imp 10158 92
imp 363 10159
imp 10160 92
imp 10161 107
imp 10154 10162
all 10163
all 10164
spec 666 130 1609
spec 10165 240 10166
spec 10147 8 10167
spec 10123 0 10168
+ 9511 8
= 572 10170
imp 10171 92
all 10172
imp 10173 92
imp 10174 92
imp 10113 10175
imp 10176 92
imp 10177 10121
* 574 0
+ 10179 8
= 10180 579
imp 10181 92
all 10182
imp 10183 92
imp 10184 92
imp 578 10185
imp 10186 92
imp 588 10187
all 10188
= 750 247
imp 10190 92
all 10191
imp 10192 92
imp 10193 92
imp 245 10194
imp 10195 92
= 379 750
imp 10197 92
all 10198
imp 10199 92
imp 10200 92
imp 245 10201
imp 10202 92
imp 10196 10203
all 10204
all 10205
spec 671 130 1609
spec 10206 115 10207
spec 10189 20 10208
spec 10178 8 10209
mp 529 10210 1609
mp 10096 10169 10211
spec 10178 0 10209
mp 684 10213 1609
mp 10088 10212 10214
intro 10215
intro 10216
gen 10217
gen 10218
gen 10219
gen 10220
gen 10221
mp 691 10080 10222
intro 10223
mp 245 1609 1609
intro 10225
intro 10226
mp 253 1609 10227
intro 10228
dne 10229
mp 245 1609 10230
mp 251 1609 1609
intro 10232
intro 10233
mp 253 1609 10234
intro 10235
dne 10236
spec 10091 0 1609
* 488 8
+ 10239 20
= 10240 0
= 0 255
refl 130
law 10243
subst 10242 130 247 1609 10244
= 10240 45
= 530 521
spec 69 241 1609
spec 10247 0 10248
refl 379
law 10250
subst 10246 378 246 10249 10251
subst 10241 247 130 10245 10252
mp 380 10238 10253
intro 10254
mp 10093 1609 10255
intro 10256
gen 10257
mp 250 10237 10258
intro 10259
dne 10260
mp 383 10231 10261
intro 10262
intro 10263
gen 10264
gen 10265
gen 10266
gen 10267
mp 672 10224 10268
intro 10269
imp 633 92
all 10271
+ 628 20
= 629 10273
= 2776 2856
= 130 115
imp 10275 10276
= 2650 16
= 255 8
imp 10278 10279
all 10280
spec 49 115 1609
spec 10281 20 10282
spec 10277 628 10283
+ 7046 130
= 10285 0
= 572 0
* 623 0
+ 10288 115
+ 7046 115
= 10289 10290
imp 340 1531
imp 124 10292
spec 217 8 1609
spec 10293 0 10294
= 725 623
imp 10296 92
all 10297
imp 10298 92
= 622 849
imp 10300 92
all 10301
imp 10302 92
+ 1089 115
= 10304 572
+ 10288 130
= 10306 572
imp 10307 207
imp 10305 10308
imp 10303 10309
= 4491 3835
imp 10311 92
all 10312
imp 10313 92
+ 1212 130
= 10315 579
* 849 0
+ 10317 255
= 10318 579
imp 10319 207
imp 10316 10320
imp 10314 10321
all 10322
= 5351 4160
imp 10324 92
all 10325
imp 10326 92
+ 3836 255
= 10328 750
* 3835 0
+ 10330 20
= 10331 750
imp 10332 207
imp 10329 10333
imp 10327 10334
all 10335
all 10336
= 622 4304
imp 10338 92
all 10339
imp 10340 92
+ 4347 115
= 10342 783
* 4160 0
+ 10344 20
= 10345 783
imp 10346 207
imp 10343 10347
imp 10341 10348
all 10349
all 10350
all 10351
= 629 1456
= 632 1456
imp 10354 207
imp 10353 10355
imp 627 10356
all 10357
all 10358
all 10359
all 10360
spec 641 255 1609
spec 10361 130 10362
spec 10352 20 10363
spec 10337 115 10364
spec 10323 0 10365
spec 10310 8 10366
mp 10299 10367 1609
mp 633 10368 1609
mp 630 10369 1609
mp 111 10295 10370
= 4491 849
imp 10372 92
all 10373
imp 10374 92
= 10285 572
= 10289 572
imp 10377 340
imp 10376 10378
imp 10375 10379
= 5351 3835
imp 10381 92
all 10382
imp 10383 92
+ 1212 255
= 10385 579
+ 10317 130
= 10387 579
imp 10388 207
imp 10386 10389
imp 10384 10390
all 10391
= 8453 4160
imp 10393 92
all 10394
imp 10395 92
+ 3836 572
= 10397 750
imp 10398 10333
imp 10396 10399
all 10400
all 10401
spec 10352 115 10363
spec 10402 20 10403
spec 10392 8 10404
spec 10380 0 10405
mp 627 10406 1609
mp 630 10407 1609
mp 633 10408 1609
mp 207 10371 10409
subst 4092 8 0 10410 4112
subst 4091 0 8 10411 4130
refl 10273
law 10413
subst 10291 8 0 10412 10414
= 0 10304
refl 632
law 10417
subst 10416 632 255 1609 10418
subst 10287 632 10273 10415 10419
subst 10286 255 10273 10420 1609
mp 10274 10284 10421
mp 6960 1609 10422
intro 10423
gen 10424
mp 10272 1609 10425
intro 10426
dne 10427
mp 40 1609 10428
intro 10429
gen 10430
mp 650 1609 10431
intro 10432
dne 10433
intro 10434
mp 658 1609 1609
intro 10436
intro 10437
mp 660 1609 10438
intro 10439
dne 10440
mp 658 10435 10441
intro 10442
mp 363 1609 1609
intro 10444
intro 10445
mp 660 1609 10446
intro 10447
dne 10448
mp 363 10443 10449
intro 10450
mp 661 10451 1609
intro 10452
mp 651 1609 1609
intro 10454
intro 10455
mp 653 1609 10456
intro 10457
dne 10458
mp 651 10453 10459
intro 10460
mp 646 1609 1609
intro 10462
intro 10463
mp 653 1609 10464
intro 10465
dne 10466
mp 646 10461 10467
intro 10468
mp 654 10469 1609
intro 10470
intro 10471
gen 10472
gen 10473
gen 10474
gen 10475
mp 667 10270 10476
intro 10477
s 10285
+ 10479 0
= 10480 10285
imp 10481 92
all 10482
imp 10483 92
spec 184 629 1609
+ 10304 0
= 10486 10285
imp 10487 92
all 10488
imp 10489 92
= 10480 10304
imp 10491 92
all 10492
imp 10493 92
+ 7393 255
s 10495
+ 10496 0
* 849 20
+ 10498 130
= 10497 10499
imp 10500 92
all 10501
imp 10502 92
+ 10499 0
= 10504 8
imp 10505 92
all 10506
imp 10507 92
= 10497 8
imp 10509 92
all 10510
imp 10511 92
imp 10508 10512
imp 10503 10513
* 3835 130
+ 10515 572
s 10516
+ 10517 0
= 10518 20
imp 10519 92
all 10520
imp 10521 92
= 10518 8
imp 10523 92
all 10524
imp 10525 92
imp 111 10526
imp 10522 10527
all 10528
s 629
spec 128 10530 1609
spec 10529 632 10531
spec 10514 629 10532
+ 7046 623
+ 10534 0
= 10535 10304
imp 10536 92
all 10537
imp 10538 92
= 10480 10534
imp 10540 92
all 10541
imp 10542 92
+ 7393 849
= 10497 10544
imp 10545 92
all 10546
imp 10547 92
+ 10544 0
= 10549 8
imp 10550 92
all 10551
imp 10552 92
imp 10553 10512
imp 10548 10554
+ 628 621
spec 10529 10556 10531
spec 10555 632 10557
+ 7046 621
+ 10559 0
= 10560 10534
imp 10561 92
all 10562
imp 10563 92
= 10480 10559
imp 10565 92
all 10566
imp 10567 92
+ 7393 623
= 10497 10569
imp 10570 92
all 10571
imp 10572 92
+ 10569 0
= 10574 8
imp 10575 92
all 10576
imp 10577 92
imp 10578 10512
imp 10573 10579
+ 628 359
spec 10529 10581 10531
spec 10580 10556 10582
= 10530 10581
= 10479 0
imp 10585 10512
spec 113 10530 1609
spec 10586 10581 10587
= 0 10559
addS 628 115
law 10590
refl 10581
law 10592
subst 10589 10581 10530 10591 10593
mp 10584 10588 10594
mp 10568 10583 10595
+ 7046 0
= 10597 7046
imp 10598 92
all 10599
imp 10600 92
+ 7393 0
= 10602 7393
imp 10603 92
all 10604
imp 10605 92
+ 7393 8
= 10574 10607
imp 10608 92
all 10609
imp 10610 92
imp 5333 10611
imp 10606 10612
+ 10515 0
= 10614 10515
imp 10615 92
all 10616
imp 10617 92
+ 10515 20
+ 10619 0
+ 10515 8
= 10620 10621
imp 10622 92
all 10623
imp 10624 92
imp 111 10625
imp 10618 10626
all 10627
+ 8567 0
= 10629 115
imp 10630 92
all 10631
imp 10632 92
+ 8567 20
+ 10634 0
= 10635 138
imp 10636 92
all 10637
imp 10638 92
imp 111 10639
imp 10633 10640
all 10641
all 10642
spec 147 628 1609
spec 10643 628 10644
spec 10628 359 10645
spec 10613 621 10646
spec 95 628 1609
mp 10601 10647 10648
mp 627 10649 1609
mp 10564 10596 10650
mp 10543 10558 10651
+ 1089 0
= 10653 10304
imp 10654 92
all 10655
imp 10656 92
= 10535 1089
imp 10658 92
all 10659
imp 10660 92
= 10549 10498
imp 10662 92
all 10663
imp 10664 92
+ 10498 0
= 10666 8
imp 10667 92
all 10668
imp 10669 92
imp 10670 10553
imp 10665 10671
+ 10515 3835
+ 10673 0
= 10674 20
imp 10675 92
all 10676
imp 10677 92
= 10674 8
imp 10679 92
all 10680
imp 10681 92
imp 111 10682
imp 10678 10683
all 10684
spec 128 10556 1609
spec 10685 631 10686
spec 10672 632 10687
* 623 171
+ 10689 0
= 10690 1089
imp 10691 92
all 10692
imp 10693 92
= 10535 10689
imp 10695 92
all 10696
imp 10697 92
* 849 359
= 10549 10699
imp 10700 92
all 10701
imp 10702 92
+ 10699 0
= 10704 8
imp 10705 92
all 10706
imp 10707 92
imp 10708 10553
imp 10703 10709
* 621 9
spec 10685 10711 10686
spec 10710 631 10712
= 10556 10711
= 10534 0
imp 10715 10553
spec 113 10556 1609
spec 10716 10711 10717
= 0 10689
mulS 621 8
law 10720
refl 10711
law 10722
subst 10719 10711 10556 10721 10723
mp 10714 10718 10724
mp 10698 10713 10725
= 10704 1212
imp 10727 92
all 10728
imp 10729 92
imp 5168 10730
imp 7392 10731
= 8453 3835
imp 10733 92
all 10734
imp 10735 92
* 3835 20
+ 10737 0
= 10738 3836
imp 10739 92
all 10740
imp 10741 92
imp 111 10742
imp 10736 10743
all 10744
= 8466 115
imp 10746 92
all 10747
imp 10748 92
* 4160 20
+ 10750 0
= 10751 151
imp 10752 92
all 10753
imp 10754 92
imp 111 10755
imp 10749 10756
all 10757
all 10758
spec 160 621 1609
spec 10759 621 10760
spec 10745 9 10761
spec 10732 0 10762
mp 7388 10763 7426
mp 189 10764 1609
mp 10694 10726 10765
mp 10661 10688 10766
= 632 632
spec 10655 20 1609
mp 10768 10769 10418
intro 10770
mp 10657 10767 10771
mp 10539 10652 10772
mp 10494 10533 10773
= 632 629
= 10304 0
imp 10776 10508
spec 113 632 1609
spec 10777 629 10778
= 0 10285
refl 629
law 10781
subst 10780 629 255 1609 10782
subst 10776 255 629 10783 1609
mp 10775 10779 10784
mp 10490 10774 10785
mp 10484 10485 10786
intro 10787
mp 189 10788 7718
intro 10789
dne 10790
intro 10791
intro 10792
intro 10793
gen 10794
gen 10795
gen 10796
gen 10797
gen 10798
gen 10799
mp 642 10478 10800
intro 10801
imp 4091 92
spec 213 0 1609
spec 212 8 10804
imp 348 340
spec 209 8 1609
spec 10806 0 10807
mp 203 10808 1609
mp 207 10805 10809
subst 4091 0 8 1609 4130
mp 107 4090 10811
mp 111 1609 10812
intro 10813
mp 10803 10810 10814
intro 10815
gen 10816
gen 10817
mp 620 10802 10818
intro 10819
+ 8 246
= 10821 130
spec 9664 246 1609
* 8 488
+ 20 10824
= 10825 0
= 28 45
spec 18 8 1609
spec 10827 246 10828
subst 10826 247 130 10245 10829
mp 10822 10823 10830
intro 10831
mp 9666 1609 10832
intro 10833
gen 10834
mp 250 10237 10835
intro 10836
dne 10837
intro 10838
gen 10839
gen 10840
gen 10841
gen 10842
mp 617 10820 10843
intro 10844
* 9 255
s 10846
* 10847 0
* 9506 20
s 10849
= 10848 10850
imp 10851 92
all 10852
imp 10853 92
imp 953 10854
all 10855
imp 10856 92
all 10857
imp 207 428
imp 305 10859
all 10860
* 9 572
s 10862
* 10863 0
* 8163 20
s 10865
= 10864 10866
imp 10867 92
all 10868
imp 10869 92
imp 483 10870
all 10871
imp 10872 92
all 10873
imp 10874 92
imp 10861 10875
imp 420 10876
spec 502 20 1609
spec 10877 8 10878
mp 553 10879 1609
mp 560 10880 1609
+ 9511 115
= 8 10882
imp 10883 92
all 10884
imp 10885 92
imp 10886 92
imp 10100 10887
imp 10888 92
imp 759 9178
imp 743 10890
all 10891
all 10892
imp 10893 92
imp 10889 10894
imp 10895 92
imp 10896 92
all 10897
imp 10898 92
s 10239
* 487 255
+ 10901 20
* 10900 10902
+ 255 10903
= 10904 522
imp 10905 92
all 10906
imp 10907 92
imp 10908 92
imp 520 10909
imp 10910 92
* 9537 115
s 10912
* 9536 579
+ 10914 130
* 10913 10915
+ 579 10916
= 10917 581
imp 10918 92
all 10919
imp 10920 92
imp 10921 92
imp 578 10922
imp 10923 92
imp 588 10924
imp 571 10925
all 10926
all 10927
imp 10928 92
imp 10911 10929
imp 10930 92
s 378
* 240 130
+ 10933 8
* 10932 10934
+ 130 10935
spec 10897 10936 1609
= 28 487
imp 10938 92
all 10939
imp 10940 92
imp 124 5315
spec 178 8 1609
spec 10942 240 10943
= 131 487
imp 10945 92
all 10946
imp 10947 92
= 28 130
imp 10949 92
all 10950
imp 10951 92
= 116 255
imp 10953 92
all 10954
imp 10955 92
imp 3620 124
imp 10956 10957
imp 111 695
imp 5350 10959
all 10960
spec 128 8 1609
spec 10961 115 10962
spec 10958 240 10963
mp 10952 10964 1609
+ 1731 0
= 10966 487
imp 10967 92
all 10968
imp 10969 92
= 131 1731
imp 10971 92
all 10972
imp 10973 92
= 1288 2199
imp 10975 92
all 10976
imp 10977 92
+ 2199 0
= 10979 8
imp 10980 92
all 10981
imp 10982 92
imp 10983 3620
imp 10978 10984
spec 4404 1714 4405
spec 10985 240 10986
= 115 1714
spec 4410 1714 4411
= 0 1731
spec 59 115 1609
refl 1714
law 10992
subst 10990 1714 115 10991 10993
mp 10988 10989 10994
mp 10974 10987 10995
= 292 359
imp 10997 92
all 10998
imp 10999 92
= 292 621
imp 11001 92
all 11002
imp 11003 92
= 10979 628
imp 11005 92
all 11006
imp 11007 92
imp 3620 11008
imp 11004 11009
= 292 623
imp 11011 92
all 11012
imp 11013 92
+ 1698 0
= 11015 1089
imp 11016 92
all 11017
imp 11018 92
imp 111 11019
imp 11014 11020
all 11021
= 11015 151
imp 11023 92
all 11024
imp 11025 92
imp 111 11026
imp 553 11027
all 11028
all 11029
spec 160 54 1609
spec 11030 171 11031
spec 11022 115 11032
spec 11010 115 11033
spec 296 20 1609
mp 11000 11034 11035
spec 95 115 1609
mp 3684 11036 11037
mp 10970 10996 11038
mp 10948 10965 11039
mp 10941 10944 11040
mp 520 1609 11041
* 0 10934
+ 11043 130
* 11044 241
+ 11045 8
= 10936 11046
spec 10906 11044 1609
s 530
* 11049 10902
+ 255 11050
* 0 10902
+ 11052 255
* 11053 488
+ 11054 20
= 11051 11055
s 10101
* 9505 572
+ 11058 8
* 11057 11059
+ 572 11060
* 0 11059
+ 11062 572
* 11063 9506
+ 11064 8
= 11061 11065
all 11066
s 10124
* 9536 20
+ 11069 8
* 11068 11070
+ 20 11071
* 0 11070
+ 11073 20
* 11074 9537
+ 11075 8
= 11072 11076
all 11077
all 11078
spec 515 240 1609
spec 11079 130 11080
spec 11067 8 11081
spec 11056 0 11082
mp 11047 11048 11083
intro 11084
mp 10908 11042 11085
intro 11086
mp 10911 1609 11087
= 10179 10916
imp 11089 92
all 11090
imp 11091 92
* 8729 0
= 11093 8
imp 11094 92
all 11095
imp 11096 92
+ 750 8
= 11098 8766
imp 11099 92
all 11100
imp 11101 92
imp 11102 92
imp 8765 11103
imp 11104 92
imp 11097 11105
imp 8773 11106
+ 11058 115
* 10850 11108
= 172 8775
imp 11110 92
all 11111
imp 11112 92
+ 8780 20
= 783 11114
imp 11115 92
all 11116
imp 11117 92
imp 11118 92
imp 11113 11119
imp 11120 92
* 8775 0
= 11122 8
imp 11123 92
all 11124
imp 11125 92
+ 783 8
= 11127 11114
imp 11128 92
all 11129
imp 11130 92
imp 11131 92
imp 11113 11132
imp 11133 92
imp 11126 11134
imp 11121 11135
all 11136
= 172 9283
imp 11138 92
all 11139
imp 11140 92
+ 9288 20
= 1456 11142
imp 11143 92
all 11144
imp 11145 92
imp 11146 92
imp 11141 11147
imp 11148 92
* 9283 0
= 11150 8
imp 11151 92
all 11152
imp 11153 92
+ 1456 8
= 11155 11142
imp 11156 92
all 11157
imp 11158 92
imp 11159 92
imp 11141 11160
imp 11161 92
imp 11154 11162
imp 11149 11163
all 11164
all 11165
= 1309 522
imp 11167 92
all 11168
imp 11169 92
imp 11170 92
imp 520 11171
imp 11172 92
+ 1309 8
= 11174 522
imp 11175 92
all 11176
imp 11177 92
imp 11178 92
imp 520 11179
imp 11180 92
imp 534 11181
imp 11173 11182
all 11183
all 11184
all 11185
spec 548 572 1609
spec 11186 255 11187
spec 11166 8 11188
spec 11137 0 11189
spec 11107 11109 11190
mp 588 11191 1609
= 10179 10913
imp 11193 92
all 11194
imp 11195 92
* 849 579
s 11197
* 11198 130
s 11199
= 11093 11200
imp 11201 92
all 11202
imp 11203 92
* 11200 8
= 11093 11205
imp 11206 92
all 11207
imp 11208 92
imp 11204 11209
= 11122 20
imp 11211 92
all 11212
imp 11213 92
= 11122 72
imp 11215 92
all 11216
imp 11217 92
imp 11214 11218
all 11219
spec 325 10847 1609
spec 11220 10850 11221
spec 11210 11108 11222
* 9 579
s 11224
* 11225 0
= 11226 11200
imp 11227 92
all 11228
imp 11229 92
imp 1343 11230
spec 11231 8 1609
mp 571 11232 1609
mp 11196 11223 11233
mp 11092 11192 11234
intro 11235
intro 11236
gen 11237
gen 11238
mp 10928 11088 11239
intro 11240
mp 10931 10937 11241
intro 11242
mp 10899 1609 11243
intro 11244
gen 11245
mp 10858 10881 11246
intro 11247
dne 11248
intro 11249
intro 11250
intro 11251
gen 11252
gen 11253
gen 11254
gen 11255
mp 612 10845 11256
intro 11257
mp 520 1609 1609
intro 11259
intro 11260
mp 528 1609 11261
intro 11262
dne 11263
mp 520 1609 11264
mp 526 1609 1609
intro 11266
intro 11267
mp 528 1609 11268
intro 11269
dne 11270
+ 572 20
= 11272 10882
imp 11273 92
all 11274
imp 11275 92
= 10101 20
imp 11277 92
all 11278
+ 579 115
+ 9542 130
= 11280 11281
imp 11282 92
all 11283
imp 11284 92
* 11 9506
+ 11286 115
= 11272 11287
spec 11283 11 1609
* 21 9537
+ 11290 130
= 2856 11291
* 8 9506
+ 11293 115
= 0 579
refl 572
law 11296
subst 11295 572 11294 1609 11297
* 20 9537
+ 11299 130
+ 11300 0
= 11301 11291
* 9537 8
= 0 11303
refl 10101
law 11305
subst 11304 10101 20 1609 11306
subst 4594 20 10101 11307 4596
+ 11300 11303
= 11309 0
* 130 255
* 0 11311
* 8 11311
+ 256 115
+ 11313 11314
+ 8 11315
+ 2625 11316
+ 11312 11317
+ 0 11318
= 0 11291
= 11291 0
+ 11313 256
+ 8 11322
+ 2625 11323
+ 11312 11324
+ 0 11325
+ 11326 115
* 255 572
* 8 11328
* 20 11328
+ 11330 6961
+ 20 11331
+ 995 11332
+ 11329 11333
+ 8 11334
+ 11335 130
= 11336 0
+ 11325 115
+ 0 11338
+ 11334 130
+ 8 11340
= 11341 11
= 11340 0
+ 11324 115
+ 11312 11344
+ 11333 130
+ 11329 11346
+ 11329 0
= 11347 11348
= 11346 0
+ 11323 115
+ 2625 11351
+ 11332 130
+ 995 11353
= 11354 2670
= 11353 0
+ 11322 115
+ 8 11357
+ 11331 130
+ 20 11359
= 11360 28
+ 11331 0
+ 6961 0
+ 11330 11363
= 11362 11364
* 572 579
* 115 11366
+ 11367 8
+ 11368 0
+ 11367 11
= 11369 11370
all 11371
spec 26 11313 1609
spec 11372 256 11373
spec 11365 115 11374
refl 11358
law 11376
subst 11361 11357 11315 11375 11377
+ 11332 0
+ 20 11362
= 11379 11380
+ 115 11
= 162 11382
all 11383
spec 26 8 1609
spec 11384 11322 11385
spec 11381 115 11386
subst 11356 11358 11316 11378 11387
refl 11352
law 11389
subst 11355 11351 11316 11388 11390
+ 11333 0
+ 995 11379
= 11392 11393
spec 2643 11323 2644
spec 11394 115 11395
subst 11350 11352 11317 11391 11396
refl 11345
law 11398
subst 11349 11344 11317 11397 11399
+ 11334 0
+ 11329 11392
= 11401 11402
* 20 11366
+ 11404 8
+ 11405 0
+ 11404 11
= 11406 11407
all 11408
spec 26 11312 1609
spec 11409 11324 11410
spec 11403 115 11411
subst 11343 11345 11318 11400 11412
refl 11339
law 11414
subst 11342 11338 11318 11413 11415
+ 11335 0
+ 8 11401
= 11417 11418
spec 26 0 1609
spec 25 11325 11420
spec 11419 115 11421
subst 11337 11339 11319 11416 11422
= 11291 2776
= 11290 0
+ 11311 255
+ 54 11426
* 16 11427
+ 11328 572
+ 54 11429
* 2850 11430
= 11431 0
+ 11312 2625
+ 0 11433
+ 11434 11323
+ 11329 995
+ 8 11436
+ 11437 11332
= 11438 0
+ 11433 11323
+ 0 11440
+ 11436 11332
+ 8 11442
= 11443 11
+ 11436 0
+ 11329 2670
= 11445 11446
spec 11409 2625 11410
spec 11447 11323 11448
refl 11441
law 11450
subst 11444 11440 11325 11449 11451
+ 11437 0
+ 8 11445
= 11453 11454
spec 25 11433 11420
spec 11455 11323 11456
subst 11439 11441 11326 11452 11457
* 0 11427
* 8 11427
+ 11459 11460
* 8 11430
* 20 11430
+ 11462 11463
= 11464 0
+ 11434 11460
+ 11437 11463
= 11467 11453
= 11463 0
* 8 54
* 8 11426
+ 11470 11471
* 20 54
* 20 11429
+ 11473 11474
= 11475 0
+ 8 11471
+ 20 11474
= 11478 28
+ 11328 0
* 20 11480
+ 11330 73
= 11481 11482
* 115 11
+ 151 314
= 11484 11485
all 11486
spec 77 8 1609
spec 11487 11311 11488
spec 11483 255 11489
refl 11477
law 11491
subst 11479 11471 11322 11490 11492
+ 0 11474
= 11475 11494
refl 11472
law 11496
subst 11495 11470 8 6322 11497
subst 11476 11477 11323 11493 11498
* 20 292
+ 11473 73
= 11500 11501
spec 11487 54 11488
spec 11502 11426 11503
subst 11469 11472 11323 11499 11504
refl 11466
law 11506
subst 11468 11460 11323 11505 11507
+ 0 11463
= 11464 11509
= 11462 0
* 0 11426
+ 55 11512
* 8 11429
+ 11470 11514
= 11515 0
+ 0 11512
+ 8 11514
= 11518 11
* 8 11480
+ 11329 62
= 11520 11521
spec 77 0 1609
spec 76 11311 11523
spec 11522 255 11524
refl 11517
law 11526
subst 11519 11512 11433 11525 11527
+ 0 11514
= 11515 11529
spec 56 0 1609
refl 11513
law 11532
subst 11530 55 0 11531 11533
subst 11516 11517 11434 11528 11534
* 8 292
+ 11470 62
= 11536 11537
spec 76 54 11523
spec 11538 11426 11539
subst 11511 11513 11434 11535 11540
refl 11461
law 11542
subst 11510 11459 11434 11541 11543
subst 11465 11466 11435 11508 11544
* 2850 0
+ 62 73
= 11546 11547
spec 83 0 1609
spec 82 8 11549
spec 11548 11427 11550
subst 11432 11461 11435 11545 11551
subst 11432 11435 11326 11458 11552
* 16 9506
* 2850 9537
= 11555 11546
= 9537 0
+ 11426 54
+ 11429 54
= 11559 0
+ 11311 2256
+ 11328 292
+ 54 11480
= 11562 11563
+ 11366 11
+ 11366 0
+ 8 11566
= 11565 11567
all 11568
spec 37 11311 1609
spec 11569 54 11570
spec 11564 255 11571
+ 11311 6610
+ 572 54
+ 11328 11574
= 11575 11480
+ 0 572
= 1344 11577
spec 18 255 1609
spec 11578 54 11579
refl 11573
law 11581
subst 11576 6610 2256 11580 11582
+ 11429 0
+ 11328 1344
= 11584 11585
+ 11366 8
+ 11587 0
= 11588 11565
all 11589
spec 26 11311 1609
spec 11590 255 11591
spec 11586 54 11592
subst 11560 11573 11561 11583 11593
subst 11560 11561 11427 11572 11594
s 11426
= 0 11559
+ 11426 1
s 11598
+ 11429 1
s 11600
= 11601 196
add0 11426
law 11603
refl 11599
law 11605
subst 11602 11598 11426 11604 11606
addS 11426 1
law 11608
subst 11560 11599 11596 11607 11609
refl 11558
law 11611
subst 11597 11558 11596 11610 11612
= 9537 196
= 9536 0
* 6597 255
* 2256 572
= 11617 0
+ 255 11311
spec 11578 11311 11579
+ 2199 11311
* 54 572
+ 11622 11328
+ 0 11328
= 11623 11624
spec 59 255 1609
refl 11621
law 11627
subst 11625 2199 255 11626 11628
* 2256 0
+ 58 1555
= 11630 11631
+ 54 8
* 11633 0
+ 58 62
= 11634 11635
all 11636
spec 83 54 1609
spec 11637 130 11638
spec 11632 255 11639
subst 11618 11621 11619 11629 11640
subst 11618 11619 11426 11620 11641
= 9536 2626
= 623 0
= 0 6610
= 6610 0
+ 130 1
s 11647
= 6249 196
add0 130
law 11650
refl 11648
law 11652
subst 11649 11647 130 11651 11653
addS 130 1
law 11655
subst 11646 11648 621 11654 11656
refl 1655
law 11658
subst 11645 1655 621 11657 11659
subst 11644 1655 6597 6613 11660
refl 9505
law 11662
subst 11643 621 6597 11661 11663
subst 11615 11616 11426 11642 11664
refl 9506
law 11666
subst 11614 9505 11426 11665 11667
subst 11557 11596 11558 11613 11668
subst 11557 11558 11427 11595 11669
refl 11554
law 11671
subst 11556 9506 11427 11670 11672
= 11290 9542
spec 10827 0 10828
refl 11286
law 11676
subst 11674 11 16 11675 11677
subst 11425 11554 11428 11673 11678
subst 11425 11428 11326 11553 11679
refl 11287
law 11681
subst 11424 11286 11326 11680 11682
subst 11321 11327 11319 11423 11683
subst 11320 11287 11319 11684 11682
+ 11316 11434
+ 6961 130
+ 11330 11687
+ 20 11688
+ 11689 11437
= 11690 0
+ 2625 11315
+ 11312 11692
+ 0 11693
+ 8 11694
+ 995 11688
+ 11329 11696
+ 8 11697
+ 20 11698
= 11699 0
+ 8 11693
+ 0 11701
+ 20 11697
+ 8 11703
= 11704 11
= 11703 0
+ 8 11692
+ 11312 11707
+ 20 11696
+ 11329 11709
= 11710 11348
+ 20 2670
+ 995 28
= 11712 11713
+ 8 116
= 11382 11715
all 11716
spec 37 8 1609
spec 11717 2625 11718
spec 11714 11315 11719
refl 11708
law 11721
subst 11711 11707 11317 11720 11722
+ 20 11348
+ 11329 28
= 11724 11725
spec 11717 11312 11718
spec 11726 11692 11727
subst 11706 11708 11318 11723 11728
refl 11702
law 11730
subst 11705 11701 11318 11729 11731
spec 11717 0 11718
spec 35 11693 11733
subst 11700 11702 11319 11732 11734
+ 11315 11434
+ 8 11736
+ 11688 11437
+ 20 11738
= 11739 28
= 11738 0
+ 2625 11314
+ 11312 11742
+ 0 11743
+ 11313 11744
+ 995 11687
+ 11329 11746
+ 8 11747
+ 11330 11748
= 11749 0
+ 11313 11743
+ 0 11751
+ 11330 11747
+ 8 11753
= 11754 11
= 11753 0
+ 11313 11742
+ 11312 11757
+ 11330 11746
+ 11329 11759
= 11760 11348
+ 11330 2670
+ 11330 0
+ 995 11763
= 11762 11764
+ 11367 0
+ 8 11766
= 11370 11767
all 11768
spec 37 11313 1609
spec 11769 2625 11770
spec 11765 11314 11771
refl 11758
law 11773
subst 11761 11757 11692 11772 11774
+ 11330 11348
+ 11329 11763
= 11776 11777
spec 11769 11312 11770
spec 11778 11742 11779
subst 11756 11758 11693 11775 11780
refl 11752
law 11782
subst 11755 11751 11693 11781 11783
+ 11330 11
+ 8 11763
= 11785 11786
spec 11769 0 11770
spec 11787 11743 11788
subst 11750 11752 11694 11784 11789
+ 11314 11434
+ 11313 11791
+ 11687 11437
+ 11330 11793
= 11794 11763
= 11793 0
+ 11312 2716
+ 0 11797
+ 256 11798
+ 11329 2719
+ 8 11800
+ 6961 11801
= 11802 0
+ 256 11797
+ 0 11804
+ 6961 11800
+ 8 11806
= 11807 11
= 11806 0
+ 256 2716
+ 11312 11810
+ 6961 2719
+ 11329 11812
= 11813 11348
+ 6961 2670
+ 995 11363
= 11815 11816
+ 7774 11
+ 7774 0
+ 8 11819
= 11818 11820
all 11821
spec 37 256 1609
spec 11822 2625 11823
spec 11817 115 11824
refl 11811
law 11826
subst 11814 11810 11742 11825 11827
+ 6961 11348
+ 11329 11363
= 11829 11830
spec 11822 11312 11823
spec 11831 2716 11832
subst 11809 11811 11743 11828 11833
refl 11805
law 11835
subst 11808 11804 11743 11834 11836
+ 6961 11
+ 8 11363
= 11838 11839
spec 11822 0 11823
spec 11840 11797 11841
subst 11803 11805 11744 11837 11842
+ 115 11434
+ 256 11844
+ 130 11437
+ 6961 11846
= 11847 11363
= 11846 0
+ 115 11433
+ 0 11850
+ 130 11436
+ 8 11852
= 11853 11
= 11852 0
+ 115 2625
+ 11312 11856
+ 130 995
+ 11329 11858
= 11859 11348
= 131 2776
spec 18 115 1609
spec 11861 2625 11862
refl 11857
law 11864
subst 11860 11856 2716 11863 11865
+ 130 11348
+ 11329 131
= 11867 11868
+ 255 11
+ 8 1288
= 11870 11871
all 11872
spec 37 115 1609
spec 11873 11312 11874
spec 11869 2625 11875
subst 11855 11857 11797 11866 11876
refl 11851
law 11878
subst 11854 11850 11797 11877 11879
spec 11873 0 11874
spec 6604 11433 11881
subst 11849 11851 11798 11880 11882
refl 11845
law 11884
subst 11848 11844 11798 11883 11885
+ 11687 0
+ 6961 131
= 11887 11888
+ 7774 8
+ 11890 0
= 11891 11818
all 11892
spec 26 256 1609
spec 11893 115 11894
spec 11889 11434 11895
subst 11796 11845 11799 11886 11896
subst 11796 11799 11744 11843 11897
refl 11792
law 11899
subst 11795 11791 11744 11898 11900
+ 11688 0
+ 11330 11887
= 11902 11903
spec 11372 11314 11373
spec 11904 11434 11905
subst 11741 11792 11745 11901 11906
subst 11741 11745 11694 11790 11907
refl 11737
law 11909
subst 11740 11736 11694 11908 11910
+ 11689 0
+ 20 11902
= 11912 11913
spec 11384 11315 11385
spec 11914 11434 11915
subst 11691 11737 11695 11911 11916
subst 11691 11695 11319 11735 11917
+ 11316 10101
+ 11689 11303
= 11920 11912
= 11303 0
* 11427 0
* 11430 8
= 11924 0
* 11426 0
+ 58 11926
* 11429 8
+ 221 11928
= 11929 0
+ 0 11926
+ 8 11928
= 11932 11
= 11928 0
* 11311 0
+ 11935 1555
* 11328 8
+ 11937 2601
= 11938 0
+ 11312 1555
+ 11329 2601
= 11941 11348
refl 11940
law 11943
subst 11942 1555 2625 2684 11944
+ 0 2601
= 11938 11946
= 11937 0
* 130 2625
* 255 995
= 11950 0
* 5770 255
* 256 0
* 8 1555
= 11953 11954
spec 88 130 6484
spec 11955 255 11956
* 5847 255
* 6498 572
= 11959 2626
= 1555 2625
spec 69 130 1609
spec 11961 0 11962
refl 11958
law 11964
subst 11960 5847 5770 11963 11965
= 0 11959
* 2601 0
* 572 62
= 11968 11969
all 11970
spec 89 130 1609
spec 11971 0 11972
spec 6501 255 11973
subst 11967 11958 11949 11974 11965
subst 11951 11958 11952 11966 11975
subst 11951 11952 11312 11957 11976
* 130 1555
* 255 2601
= 11979 1555
refl 11978
law 11981
subst 11980 1555 2625 2684 11982
* 11328 0
* 255 1553
= 11984 11985
spec 11971 255 11972
spec 11986 0 11987
subst 11948 11978 11949 11983 11988
subst 11948 11949 11312 11977 11989
refl 11936
law 11991
subst 11947 11935 11312 11990 11992
subst 11939 11940 11433 11945 11993
* 11429 0
+ 11984 1553
= 11995 11996
* 11587 0
* 11366 0
+ 11999 62
= 11998 12000
all 12001
spec 83 11311 1609
spec 12002 255 12003
spec 11997 0 12004
subst 11934 11936 11433 11994 12005
refl 11931
law 12007
subst 11933 11926 11433 12006 12008
+ 0 11928
= 11929 12010
spec 59 0 1609
refl 11927
law 12013
subst 12011 58 0 12012 12014
subst 11930 11931 11434 12009 12015
* 11430 0
+ 58 11995
= 12017 12018
spec 11637 11426 11638
spec 12019 0 12020
subst 11925 11927 11434 12016 12021
= 11303 67
subst 12023 9506 11427 11670 11306
subst 11922 11923 11434 12022 12024
refl 11919
law 12026
subst 11921 10101 11434 12025 12027
+ 0 11303
= 11309 12029
= 11300 0
= 11300 2776
= 11299 0
= 11299 73
refl 11293
law 12035
subst 12034 9506 11427 11670 12036
subst 12033 11460 11323 11505 12037
refl 11294
law 12039
subst 12032 11293 11323 12038 12040
subst 12031 11351 11316 11388 12041
+ 11294 10101
refl 12043
law 12044
subst 12030 11294 11316 12042 12045
subst 11310 11919 11686 12028 12046
subst 11310 11686 11319 11918 12047
subst 11310 11319 11287 11685 12048
subst 11302 10101 20 11308 12049
subst 11292 11294 572 11298 12050
mp 11288 11289 12051
intro 12052
mp 11285 1609 12053
intro 12054
gen 12055
mp 11279 1609 12056
intro 12057
dne 12058
mp 11276 1609 12059
intro 12060
gen 12061
mp 525 11271 12062
intro 12063
dne 12064
mp 539 11265 12065
intro 12066
intro 12067
intro 12068
gen 12069
gen 12070
gen 12071
gen 12072
gen 12073
mp 549 11258 12074
intro 12075
+ 6245 20
* 726 12077
+ 115 12078
= 12079 0
* 8 115
* 0 12081
* 20 115
* 0 12083
* 115 115
* 20 12085
* 0 12086
+ 20 12083
+ 8 12088
+ 12087 12089
+ 12084 12090
+ 12082 12091
+ 67 12092
* 8 12077
+ 12094 115
* 12095 621
+ 12096 20
= 0 12097
= 12097 0
+ 12087 12088
+ 12084 12100
+ 12082 12101
+ 67 12102
+ 12103 8
* 8 20
* 8 7913
* 115 130
* 8 12107
* 130 130
* 115 12109
* 8 12110
+ 115 12107
+ 12111 12112
+ 12108 12113
+ 12106 12114
+ 12105 12115
+ 12116 20
= 12117 0
+ 12102 8
+ 67 12119
+ 12115 20
+ 12105 12121
+ 12105 0
= 12122 12123
= 12121 0
+ 12101 8
+ 12082 12126
+ 12114 20
+ 12106 12128
+ 12106 0
= 12129 12130
= 12128 0
+ 12100 8
+ 12084 12133
+ 12113 20
+ 12108 12135
+ 12108 0
= 12136 12137
= 12135 0
+ 12088 8
+ 12087 12140
+ 12112 20
+ 12111 12142
+ 12111 0
= 12143 12144
= 12142 0
+ 8 12083
+ 20 12147
+ 115 28
+ 20 116
= 12149 12150
spec 6605 8 6606
spec 12151 12083 12152
+ 12083 8
+ 20 12154
+ 12107 20
+ 115 12156
= 12157 116
+ 12107 0
+ 0 12107
= 12159 12160
spec 18 12083 1609
spec 12161 8 12162
refl 12155
law 12164
subst 12158 12154 12147 12163 12165
+ 12112 0
+ 115 12159
= 12167 12168
spec 6622 12083 6623
spec 12169 8 12170
subst 12146 12155 12148 12166 12171
subst 12146 12148 12089 12153 12172
refl 12141
law 12174
subst 12145 12140 12089 12173 12175
+ 12113 0
+ 12111 12167
= 12177 12178
* 255 255
* 130 12180
* 20 12181
+ 12182 8
+ 12183 0
+ 12182 11
= 12184 12185
all 12186
spec 26 12087 1609
spec 12187 12088 12188
spec 12179 8 12189
subst 12139 12141 12090 12176 12190
refl 12134
law 12192
subst 12138 12133 12090 12191 12193
+ 12114 0
+ 12108 12177
= 12195 12196
* 20 11311
+ 12198 8
+ 12199 0
+ 12198 11
= 12200 12201
all 12202
spec 26 12084 1609
spec 12203 12100 12204
spec 12197 8 12205
subst 12132 12134 12091 12194 12206
refl 12127
law 12208
subst 12131 12126 12091 12207 12209
+ 12115 0
+ 12106 12195
= 12211 12212
* 20 857
+ 12214 8
+ 12215 0
+ 12214 11
= 12216 12217
all 12218
spec 26 12082 1609
spec 12219 12101 12220
spec 12213 8 12221
subst 12125 12127 12092 12210 12222
refl 12120
law 12224
subst 12124 12119 12092 12223 12225
+ 12116 0
+ 12105 12211
= 12227 12228
+ 12154 0
+ 12083 11
= 12230 12231
all 12232
spec 26 67 1609
spec 12233 12102 12234
spec 12229 8 12235
subst 12118 12120 12093 12226 12236
= 12097 45
= 12096 0
+ 12084 20
+ 67 12240
* 12241 2022
+ 12108 115
+ 12105 12243
* 12244 6597
= 12245 0
+ 67 12082
+ 12247 12101
+ 12105 12106
+ 12249 0
+ 12105 12130
= 12250 12251
spec 12233 12082 12234
spec 12252 12101 12253
* 67 2022
* 12240 2022
+ 12255 12256
* 12105 6597
* 12243 6597
+ 12258 12259
= 12260 0
+ 12247 12256
+ 12249 12259
= 12263 12250
= 12259 0
+ 12084 12087
+ 12266 12088
+ 12108 12111
+ 12268 0
+ 12108 12144
= 12269 12270
spec 12203 12087 12204
spec 12271 12088 12272
* 12084 2022
* 20 2022
+ 12274 12275
* 12108 6597
* 115 6597
+ 12277 12278
= 12279 0
+ 12266 12275
+ 12268 12278
= 12282 12269
= 12278 0
+ 11473 12083
* 115 54
+ 12286 12107
= 12287 12160
spec 56 20 1609
refl 12285
law 12290
subst 12288 11473 20 12289 12291
* 115 292
+ 12286 314
= 12293 12294
* 130 11
+ 5932 5847
= 12296 12297
all 12298
spec 77 20 1609
spec 12299 54 12300
spec 12295 115 12301
subst 12284 12285 12088 12292 12302
refl 12281
law 12304
subst 12283 12275 12088 12303 12305
+ 0 12278
= 12279 12307
= 12277 0
* 12084 54
* 12084 115
+ 12310 12311
* 12108 54
* 12108 130
+ 12313 12314
= 12315 0
+ 12084 12311
+ 12108 12314
= 12318 12137
= 12314 0
* 12083 115
* 0 12321
* 12107 130
* 8 12323
= 12324 62
* 12107 0
* 115 5847
= 12326 12327
all 6497
spec 89 20 1609
spec 12329 115 12330
spec 12328 115 12331
refl 12322
law 12333
subst 12325 12321 12086 12332 12334
* 12108 0
* 8 12326
= 12336 12337
spec 88 12083 6484
spec 12338 115 12339
subst 12320 12322 12087 12335 12340
refl 12317
law 12342
subst 12319 12311 12087 12341 12343
+ 0 12314
= 12315 12345
spec 56 12084 1609
refl 12312
law 12348
subst 12346 12310 12084 12347 12349
subst 12316 12317 12266 12344 12350
* 12108 292
+ 12313 12336
= 12352 12353
* 12198 11
* 12198 8
* 12198 0
+ 12356 12357
= 12355 12358
all 12359
spec 77 12084 1609
spec 12360 54 12361
spec 12354 115 12362
subst 12309 12312 12266 12351 12363
refl 12276
law 12365
subst 12308 12274 12266 12364 12366
subst 12280 12281 12267 12306 12367
* 12243 0
+ 12336 314
= 12369 12370
* 12199 0
+ 12357 62
= 12372 12373
all 12374
spec 83 12084 1609
spec 12375 20 12376
spec 12371 2022 12377
subst 12265 12276 12267 12368 12378
subst 12265 12267 12101 12273 12379
refl 12262
law 12381
subst 12264 12256 12101 12380 12382
+ 0 12259
= 12260 12384
= 12258 0
* 67 54
* 67 115
+ 12387 12388
* 12105 54
* 12105 130
+ 12390 12391
= 12392 0
+ 67 12388
+ 12105 12391
= 12395 12123
* 12105 0
* 8 73
= 12397 12398
spec 88 8 6484
spec 12399 115 12400
refl 12394
law 12402
subst 12396 12388 12082 12401 12403
+ 0 12391
= 12392 12405
spec 56 67 1609
refl 12389
law 12408
subst 12406 12387 67 12407 12409
subst 12393 12394 12247 12404 12410
* 12105 292
+ 12390 12397
= 12412 12413
* 12083 11
* 12083 8
* 12083 0
+ 12416 12417
= 12415 12418
all 12419
spec 77 67 1609
spec 12420 54 12421
spec 12414 115 12422
subst 12386 12389 12247 12411 12423
refl 12257
law 12425
subst 12385 12255 12247 12424 12426
subst 12261 12262 12248 12383 12427
* 12244 0
+ 12397 12369
= 12429 12430
* 12154 0
+ 12417 62
= 12432 12433
all 12434
spec 83 67 1609
spec 12435 12240 12436
spec 12431 2022 12437
subst 12246 12257 12248 12428 12438
subst 12246 12248 12103 12254 12439
* 12241 359
* 12244 621
= 12442 12429
= 621 0
spec 11861 54 11862
= 0 1655
= 1655 0
= 11648 196
add0 115
law 12449
refl 6576
law 12451
subst 12448 6355 115 12450 12452
addS 115 1
law 12454
subst 12447 6576 359 12453 12455
refl 1636
law 12457
subst 12446 1636 359 12456 12458
subst 12444 1636 2022 12445 12459
refl 12441
law 12461
subst 12443 359 2022 12460 12462
* 0 621
= 12096 12464
= 12095 0
+ 67 12084
+ 12467 20
+ 12105 12108
+ 12469 0
+ 12105 12137
= 12470 12471
spec 12233 12084 12234
spec 12472 20 12473
= 12095 2856
= 12094 0
* 0 12147
* 8 28
+ 12105 62
= 12478 12479
spec 76 8 11523
spec 12480 12083 12481
= 12094 62
= 12077 0
= 12077 45
spec 6488 20 6489
refl 505
law 12487
subst 12485 409 12083 12486 12488
subst 12484 12154 12147 12163 12489
refl 508
law 12491
subst 12483 505 12147 12490 12492
subst 12476 12477 12467 12482 12493
refl 509
law 12495
subst 12475 508 12467 12494 12496
subst 12466 12468 12241 12474 12497
refl 510
law 12499
subst 12465 509 12241 12498 12500
subst 12239 12441 12242 12463 12501
subst 12239 12242 12103 12440 12502
refl 511
law 12504
subst 12238 510 12103 12503 12505
subst 12099 12104 12093 12237 12506
subst 12098 511 12093 12507 12505
+ 12087 12147
+ 12084 12509
+ 12082 12510
+ 67 12511
+ 20 12512
+ 20 12107
+ 12111 12514
+ 12108 12515
+ 12106 12516
+ 12105 12517
+ 115 12518
= 12519 0
+ 20 12511
+ 67 12521
+ 115 12517
+ 12105 12523
= 12524 12123
= 12523 0
+ 20 12510
+ 12082 12527
+ 115 12516
+ 12106 12529
= 12530 12130
= 12529 0
+ 20 12509
+ 12084 12533
+ 115 12515
+ 12108 12535
= 12536 12137
= 12535 0
+ 12087 12148
+ 115 12514
+ 12111 12540
= 12541 12144
refl 12539
law 12543
subst 12542 12148 12089 12153 12544
+ 115 12144
+ 12111 116
= 12546 12547
spec 6605 12087 6606
spec 12548 12147 12549
subst 12538 12539 12090 12545 12550
refl 12534
law 12552
subst 12537 12533 12090 12551 12553
+ 115 12137
+ 12108 116
= 12555 12556
spec 6605 12084 6606
spec 12557 12509 12558
subst 12532 12534 12091 12554 12559
refl 12528
law 12561
subst 12531 12527 12091 12560 12562
+ 115 12130
+ 12106 116
= 12564 12565
spec 6605 12082 6606
spec 12566 12510 12567
subst 12526 12528 12092 12563 12568
refl 12522
law 12570
subst 12525 12521 12092 12569 12571
+ 115 12123
+ 12105 116
= 12573 12574
spec 6605 67 6606
spec 12575 12511 12576
subst 12520 12522 12093 12572 12577
= 12079 116
= 12078 0
+ 0 1116
+ 54 12581
* 12582 12147
+ 8 6480
+ 54 12584
* 12585 12514
= 12586 0
+ 12082 12266
+ 67 12588
+ 12147 12589
+ 12106 12268
+ 12105 12591
+ 12514 12592
= 12593 0
+ 12087 12083
+ 12084 12595
+ 12082 12596
+ 67 12597
+ 8 12598
+ 12111 12107
+ 12108 12600
+ 12106 12601
+ 12105 12602
+ 20 12603
= 12604 0
+ 8 12597
+ 67 12606
+ 20 12602
+ 12105 12608
= 12609 12123
= 12608 0
+ 8 12596
+ 12082 12612
+ 20 12601
+ 12106 12614
= 12615 12130
= 12614 0
+ 8 12595
+ 12084 12618
+ 20 12600
+ 12108 12620
= 12621 12137
+ 20 12144
+ 12111 28
= 12623 12624
spec 11717 12087 11718
spec 12625 12083 12626
refl 12619
law 12628
subst 12622 12618 12509 12627 12629
+ 20 12137
+ 12108 28
= 12631 12632
spec 11717 12084 11718
spec 12633 12595 12634
subst 12617 12619 12510 12630 12635
refl 12613
law 12637
subst 12616 12612 12510 12636 12638
+ 20 12130
+ 12106 28
= 12640 12641
spec 11717 12082 11718
spec 12642 12596 12643
subst 12611 12613 12511 12639 12644
refl 12607
law 12646
subst 12610 12606 12511 12645 12647
+ 20 12123
+ 12105 28
= 12649 12650
spec 11717 67 11718
spec 12651 12597 12652
subst 12605 12607 12512 12648 12653
+ 12083 12589
+ 8 12655
+ 12107 12592
+ 20 12657
= 12658 28
= 12657 0
+ 12083 12588
+ 67 12661
+ 12107 12591
+ 12105 12663
= 12664 12123
= 12663 0
+ 12083 12266
+ 12082 12667
+ 12107 12268
+ 12106 12669
= 12670 12130
= 12669 0
+ 12083 12087
+ 12084 12673
+ 12107 12111
+ 12108 12675
= 12676 12137
spec 12161 12087 12162
refl 12674
law 12679
subst 12677 12673 12595 12678 12680
+ 12107 12137
+ 12108 12159
= 12682 12683
+ 11311 11
+ 11311 0
+ 8 12686
= 12685 12687
all 12688
spec 37 12083 1609
spec 12689 12084 12690
spec 12684 12087 12691
subst 12672 12674 12596 12681 12692
refl 12668
law 12694
subst 12671 12667 12596 12693 12695
+ 12107 12130
+ 12106 12159
= 12697 12698
spec 12689 12082 12690
spec 12699 12266 12700
subst 12666 12668 12597 12696 12701
refl 12662
law 12703
subst 12665 12661 12597 12702 12704
+ 12107 12123
+ 12105 12159
= 12706 12707
spec 12689 67 12690
spec 12708 12588 12709
subst 12660 12662 12598 12705 12710
refl 12656
law 12712
subst 12659 12655 12598 12711 12713
+ 12514 0
+ 20 12159
= 12715 12716
spec 11384 12083 11385
spec 12717 12589 12718
subst 12594 12656 12599 12714 12719
subst 12594 12599 12512 12654 12720
* 54 12147
* 12581 12147
+ 12722 12723
* 54 12514
* 12584 12514
+ 12725 12726
= 12727 0
+ 12147 12723
+ 12514 12726
= 12730 12715
= 12726 0
+ 12082 12087
+ 12467 12733
+ 12106 12111
+ 12469 12735
= 12736 0
+ 12084 12733
+ 67 12738
+ 12108 12735
+ 12105 12740
= 12741 12123
+ 12108 12130
+ 12106 12137
= 12743 12744
+ 12198 0
+ 8 12746
= 12201 12747
all 12748
spec 37 12084 1609
spec 12749 12082 12750
spec 12745 12087 12751
refl 12739
law 12753
subst 12742 12738 12588 12752 12754
spec 12472 12733 12473
subst 12737 12739 12589 12755 12756
* 1116 12147
+ 12477 12758
* 8 12514
* 6480 12514
+ 12760 12761
= 12762 0
+ 12467 12758
+ 12469 12761
= 12765 12470
= 12761 0
* 1116 8
* 1116 12083
+ 12768 12769
* 6480 20
* 6480 12107
+ 12771 12772
= 12773 0
+ 12082 12769
+ 12106 12772
= 12776 12130
= 12772 0
* 115 12083
* 0 12779
* 130 12107
* 8 12781
= 12782 62
= 12781 0
* 409 115
* 6245 130
= 12786 5770
refl 12785
law 12788
subst 12787 409 12083 12486 12789
= 0 12786
* 6245 0
* 130 314
= 12792 12793
spec 6502 20 6503
spec 12794 115 12795
subst 12791 12785 12779 12796 12789
subst 12784 12785 12321 12790 12797
subst 12784 12321 12086 12332 12798
refl 12780
law 12800
subst 12783 12779 12086 12799 12801
spec 6483 12083 6485
subst 12778 12780 12087 12802 12803
refl 12775
law 12805
subst 12777 12769 12087 12804 12806
+ 0 12772
= 12773 12808
= 12771 0
* 0 151
* 8 149
= 12812 62
spec 6488 8 6489
refl 12811
law 12815
subst 12813 151 12081 12814 12816
spec 6483 8 6485
subst 12810 12811 12082 12817 12818
refl 12770
law 12820
subst 12809 12768 12082 12819 12821
subst 12774 12775 12733 12807 12822
* 6480 28
+ 12771 6481
= 12824 12825
* 20 255
* 12827 11
* 12827 8
* 12827 0
+ 12829 12830
= 12828 12831
all 12832
spec 77 1116 1609
spec 12833 8 12834
spec 12826 12083 12835
subst 12767 12770 12733 12823 12836
refl 12764
law 12838
subst 12766 12758 12733 12837 12839
+ 0 12761
= 12762 12841
refl 12759
law 12843
subst 12842 12477 12467 12482 12844
subst 12763 12764 12734 12840 12845
* 12584 0
+ 62 6481
= 12847 12848
spec 82 1116 11549
spec 12849 12147 12850
subst 12732 12759 12734 12846 12851
subst 12732 12734 12589 12757 12852
refl 12729
law 12854
subst 12731 12723 12589 12853 12855
+ 0 12726
= 12727 12857
= 12725 0
* 54 12083
+ 221 12860
* 54 12107
+ 1698 12862
= 12863 0
+ 8 12860
+ 20 12862
= 12866 28
spec 59 12083 1609
refl 12865
law 12869
subst 12867 12860 12083 12868 12870
+ 0 12862
= 12863 12872
refl 12861
law 12874
subst 12873 221 8 2140 12875
subst 12864 12865 12147 12871 12876
* 54 28
+ 1698 58
= 12878 12879
* 54 11
+ 221 58
= 12881 12882
all 12883
spec 77 54 1609
spec 12884 8 12885
spec 12880 12083 12886
subst 12859 12861 12147 12877 12887
refl 12724
law 12889
subst 12858 12722 12147 12888 12890
subst 12728 12729 12590 12856 12891
* 12585 0
+ 58 12847
= 12893 12894
spec 11637 12581 11638
spec 12895 12147 12896
subst 12587 12724 12590 12892 12897
subst 12587 12590 12512 12721 12898
* 12582 505
* 12585 12077
= 12901 12893
refl 12900
law 12903
subst 12902 505 12147 12490 12904
* 0 12077
= 12078 12906
= 726 0
+ 12581 54
+ 12584 54
= 12910 0
+ 54 1116
+ 0 12912
+ 8 292
+ 54 11
= 12914 12915
spec 37 0 1609
spec 36 54 12917
spec 12916 1116 12918
+ 1116 54
+ 0 12920
+ 6480 54
+ 8 12922
= 12923 11
+ 6480 0
+ 0 6480
= 12925 12926
spec 18 1116 1609
spec 12927 54 12928
refl 12921
law 12930
subst 12924 12920 12912 12929 12931
+ 12584 0
+ 8 12925
= 12933 12934
spec 25 1116 11420
spec 12935 54 12936
subst 12911 12921 12913 12932 12937
subst 12911 12913 12582 12919 12938
s 12581
= 0 12910
+ 12581 1
s 12942
+ 12584 1
s 12944
= 12945 196
add0 12581
law 12947
refl 12943
law 12949
subst 12946 12942 12581 12948 12950
addS 12581 1
law 12952
subst 12911 12943 12940 12951 12953
refl 12909
law 12955
subst 12941 12909 12940 12954 12956
= 726 196
= 628 0
* 2022 0
* 6597 8
= 12961 0
+ 58 314
+ 221 5932
= 12964 0
+ 0 314
+ 8 5932
= 12967 11
refl 12966
law 12969
subst 12968 314 1116 6490 12970
+ 0 5932
= 12964 12972
refl 12963
law 12974
subst 12973 58 0 12012 12975
subst 12965 12966 12581 12971 12976
* 6597 0
+ 58 5847
= 12978 12979
spec 11637 115 11638
spec 12980 0 12981
subst 12962 12963 12581 12977 12982
= 628 67
refl 364
law 12985
subst 12984 359 2022 12460 12986
subst 12959 12960 12581 12983 12987
refl 504
law 12989
subst 12958 364 12581 12988 12990
subst 12908 12940 12909 12957 12991
subst 12908 12909 12582 12939 12992
refl 506
law 12994
subst 12907 504 12582 12993 12995
subst 12580 12900 12583 12905 12996
subst 12580 12583 12512 12899 12997
refl 507
law 12999
subst 12579 506 12512 12998 13000
subst 12080 12513 12093 12578 13001
subst 12080 12093 511 12508 13002
gen 13003
gen 13004
gen 13005
gen 13006
mp 516 12076 13007
intro 13008
imp 483 10854
all 13010
imp 13011 92
all 13012
imp 13013 92
imp 207 13014
all 13015
spec 13015 0 1609
spec 95 0 1609
mp 95 13017 13018
intro 13019
imp 363 10854
all 13021
imp 13022 92
all 13023
imp 13024 92
imp 439 13025
imp 13015 13026
all 13027
= 10 1
imp 13029 92
all 13030
imp 13031 92
imp 13032 494
all 13033
imp 13034 92
all 13035
imp 13036 92
imp 100 13037
ind 13015
* 9 115
s 13040
* 13041 0
* 241 1
s 13043
= 13042 13044
imp 13045 92
all 13046
imp 13047 92
imp 13032 13048
all 13049
spec 13035 1 1609
imp 100 189
imp 239 13052
spec 5182 1 5183
spec 13053 0 13054
mp 13032 13055 1609
mp 100 13056 7658
mp 183 5173 13057
intro 13058
dne 13059
intro 13060
gen 13061
mp 13050 13051 13062
intro 13063
intro 13064
mp 13038 13039 13065
spec 10060 8 10061
mp 105 13067 10063
mp 439 13068 1609
mp 207 1609 13069
= 10 621
imp 13071 92
all 13072
imp 13073 92
* 9537 20
s 13075
= 10864 13076
imp 13077 92
all 13078
imp 13079 92
imp 13074 13080
all 13081
imp 13082 92
all 13083
imp 13084 92
* 444 8
= 13086 11057
imp 13087 92
all 13088
imp 13089 92
imp 13090 92
all 13091
* 574 8
= 13093 11068
imp 13094 92
all 13095
imp 13096 92
imp 13097 92
all 13098
imp 13099 92
imp 953 13100
imp 3684 13101
imp 9535 13102
imp 1269 13103
imp 9116 9585
imp 305 13105
all 13106
* 745 8
s 11093
= 13108 13109
imp 13110 92
all 13111
imp 13112 92
imp 13113 92
all 13114
imp 13115 92
imp 439 13116
imp 9666 13117
imp 13107 13118
imp 9581 13119
all 13120
= 62 750
imp 13122 92
all 13123
imp 13124 92
imp 424 13125
imp 305 13126
all 13127
* 778 8
* 8849 0
s 13130
= 13129 13131
imp 13132 92
all 13133
imp 13134 92
imp 13135 92
all 13136
imp 13137 92
imp 439 13138
imp 435 13139
imp 13128 13140
imp 4791 13141
all 13142
all 13143
spec 460 115 1609
spec 13144 20 13145
spec 13121 20 13146
spec 13104 8 13147
mp 420 13148 1609
mp 431 13149 1609
mp 3636 13150 3811
mp 800 13151 1609
= 10 623
imp 13153 92
all 13154
imp 13155 92
* 11198 20
s 13157
= 11226 13158
imp 13159 92
all 13160
imp 13161 92
imp 13156 13162
all 13163
imp 13164 92
all 13165
imp 13166 92
= 10 849
imp 13168 92
all 13169
imp 13170 92
* 9810 0
* 9841 20
s 13173
= 13172 13174
imp 13175 92
all 13176
imp 13177 92
imp 13171 13178
all 13179
imp 13180 92
all 13181
imp 13182 92
* 130 13158
+ 13184 20
* 11198 13185
s 13186
= 11226 13187
imp 13188 92
all 13189
imp 13190 92
imp 13156 13191
all 13192
* 20 11057
+ 13194 0
spec 13181 13195 1609
* 778 0
= 13197 8
imp 13198 92
all 13199
imp 13200 92
s 11303
* 10913 13202
* 115 13202
+ 13204 8
* 9537 13205
s 13206
= 0 13187
* 11198 0
s 13209
* 130 13210
+ 13211 0
* 11198 13212
s 13213
* 11200 13210
= 13214 13215
* 9841 0
s 13217
* 8 13218
+ 13219 0
* 9841 13220
s 13221
* 9841 8
s 13223
* 13224 13218
= 13222 13225
all 13226
spec 471 9537 1609
spec 13227 115 13228
spec 13216 8 13229
refl 13207
law 13231
subst 13208 13207 13203 13230 13232
= 0 130
imp 13234 92
* 11200 13158
= 11226 13236
imp 13237 92
all 13238
imp 13239 92
* 9841 255
s 13241
= 13197 13242
imp 13243 92
all 13244
imp 13245 92
* 13242 8
= 13197 13247
imp 13248 92
all 13249
imp 13250 92
imp 13246 13251
= 11150 20
imp 13253 92
all 13254
imp 13255 92
= 11150 72
imp 13257 92
all 13258
imp 13259 92
imp 13256 13260
all 13261
* 196 572
s 13263
spec 325 13264 1609
spec 13262 10913 13265
spec 13252 13202 13266
= 13172 13242
imp 13268 92
all 13269
imp 13270 92
imp 1343 13271
spec 13272 0 1609
spec 212 130 10804
spec 328 0 1609
spec 327 130 13275
mp 13156 13276 1609
mp 4993 13274 13277
mp 13235 13278 1609
mp 1427 13273 13279
mp 11230 13267 13280
mp 13240 1609 13281
intro 13282
* 9841 115
s 13284
* 13242 13285
= 13172 13286
imp 13287 92
all 13288
imp 13289 92
subst 4091 0 130 1609 4130
* 849 750
s 13292
* 13293 0
= 13294 8
imp 13295 92
all 13296
imp 13297 92
* 13202 10913
= 0 13236
* 11200 0
* 0 11200
= 13301 13302
spec 69 10913 1609
spec 13303 13202 13304
refl 13203
law 13306
subst 13300 13203 13299 13305 13307
* 8819 0
= 13309 13158
imp 13310 92
all 13311
imp 13312 92
= 13294 13285
imp 13314 92
all 13315
imp 13316 92
* 13285 8
= 13294 13318
imp 13319 92
all 13320
imp 13321 92
imp 13317 13322
* 3835 783
s 13324
* 13325 0
= 13326 20
imp 13327 92
all 13328
imp 13329 92
= 13326 72
imp 13331 92
all 13332
imp 13333 92
imp 13330 13334
all 13335
spec 325 8790 1609
spec 13336 13202 13337
spec 13323 10913 13338
* 8790 20
= 13340 13202
spec 13311 20 1609
mp 13341 13342 1609
intro 13343
mp 13313 13339 13344
subst 13298 13299 13203 13308 13345
subst 13290 130 0 13291 13346
mp 13240 1609 13347
intro 13348
mp 13235 13283 13349
intro 13350
dne 13351
subst 13201 13203 13207 13233 13352
intro 13353
gen 13354
mp 13193 13196 13355
intro 13356
mp 13183 1609 13357
intro 13358
gen 13359
mp 13089 1609 13360
intro 13361
dne 13362
mp 13167 1609 13363
intro 13364
gen 13365
mp 13092 13152 13366
intro 13367
dne 13368
mp 13085 1609 13369
intro 13370
gen 13371
mp 13013 13070 13372
intro 13373
dne 13374
intro 13375
intro 13376
gen 13377
mp 13028 13066 13378
mp 13016 13020 13379
intro 13380
intro 13381
gen 13382
gen 13383
mp 503 13009 13384
intro 13385
s 151
* 20 13387
+ 13388 8
* 115 13389
s 13390
= 13391 0
* 20 20
* 8 13393
* 0 13394
+ 7744 12105
+ 13395 13396
+ 54 13397
s 409
* 13399 13387
= 0 13400
= 13400 0
+ 54 12105
+ 54 7744
* 13403 13404
+ 54 12083
+ 54 12081
* 13406 13407
= 13408 0
+ 13395 12105
+ 13404 13410
* 8 12086
+ 13412 12083
+ 13407 13413
= 13414 0
+ 7744 13410
+ 54 13416
+ 12081 13413
+ 54 13418
= 13419 292
+ 13412 0
+ 12081 13421
+ 12081 0
+ 13412 13423
= 13422 13424
+ 7913 11
+ 7913 0
+ 8 13427
= 13426 13428
all 13429
spec 37 7744 1609
spec 13430 13395 13431
spec 13425 12105 13432
refl 13417
law 13434
subst 13420 13416 13397 13433 13435
+ 13407 0
+ 54 13423
= 13437 13438
+ 11633 0
= 13440 12915
all 13441
spec 26 54 1609
spec 13442 7744 13443
spec 13439 13410 13444
subst 13415 13417 13398 13436 13445
* 54 13404
* 12105 13404
+ 13447 13448
* 54 13407
* 12083 13407
+ 13450 13451
= 13452 0
+ 13404 13448
+ 13407 13451
= 13455 13437
= 13451 0
+ 12105 13395
+ 12083 0
+ 0 12083
= 13459 13460
spec 18 12105 1609
spec 13461 13395 13462
* 12105 7744
+ 12390 13464
* 12083 54
* 12083 12081
+ 13466 13467
= 13468 0
+ 12105 13464
+ 12083 13467
= 13471 13459
= 13467 0
* 0 13393
* 8 13474
* 8 12085
* 20 13476
= 13477 0
* 67 13393
spec 12399 13393 12400
* 62 13393
* 72 12085
* 0 12085
= 13482 13483
= 73 7744
spec 69 8 1609
spec 13485 0 13486
refl 13481
law 13488
subst 13484 62 67 13487 13489
= 0 13482
* 151 0
* 115 62
= 13492 13493
all 13494
spec 89 8 1609
spec 13495 0 13496
spec 87 13393 13497
subst 13491 13481 13475 13498 13489
subst 13478 13481 13479 13490 13499
subst 13478 13479 13395 13480 13500
* 20 7744
* 8 13502
* 115 12081
* 20 13504
= 13505 73
= 13504 0
* 7744 20
* 12081 0
* 8 314
= 13509 13510
spec 88 20 6484
spec 13511 20 13512
* 73 20
* 151 115
= 13515 1116
= 314 1116
spec 69 20 1609
spec 13517 0 13518
refl 13514
law 13520
subst 13516 73 7744 13519 13521
= 0 13515
spec 12329 0 12330
spec 13494 20 13524
subst 13523 13514 13502 13525 13521
subst 13507 13514 13508 13522 13526
subst 13507 13508 13474 13513 13527
refl 13503
law 13529
subst 13506 13502 13474 13528 13530
* 20 314
= 12417 13532
spec 13495 20 13496
spec 13533 7744 13534
subst 13473 13503 13475 13531 13535
subst 13473 13475 13395 13501 13536
refl 13470
law 13538
subst 13472 13464 13395 13537 13539
+ 0 13467
= 13468 13541
spec 56 12105 1609
refl 13465
law 13544
subst 13542 12390 12105 13543 13545
subst 13469 13470 13458 13540 13546
* 12083 292
+ 13466 12417
= 13548 13549
* 12107 11
* 12107 8
+ 13552 12326
= 13551 13553
all 13554
spec 77 12105 1609
spec 13555 54 13556
spec 13550 7744 13557
subst 13457 13465 13458 13547 13558
subst 13457 13458 13410 13463 13559
refl 13454
law 13561
subst 13456 13448 13410 13560 13562
+ 0 13451
= 13452 13564
= 13450 0
* 54 54
* 54 7744
+ 13567 13568
* 54 12081
+ 13567 13570
= 13571 0
+ 54 13568
+ 54 13570
= 13574 292
spec 59 7744 1609
refl 13573
law 13577
subst 13575 13568 7744 13576 13578
+ 0 13570
= 13571 13580
spec 59 54 1609
refl 13569
law 13583
subst 13581 13567 54 13582 13584
subst 13572 13573 13404 13579 13585
* 54 292
+ 13567 58
= 13587 13588
spec 12884 54 12885
spec 13589 7744 13590
subst 13566 13569 13404 13586 13591
refl 13449
law 13593
subst 13565 13447 13404 13592 13594
subst 13453 13454 13411 13563 13595
* 13406 0
+ 58 12417
= 13597 13598
spec 11637 12105 11638
spec 13599 13404 13600
subst 13409 13449 13411 13596 13601
subst 13409 13411 13398 13446 13602
* 13403 462
* 13406 13387
= 13605 13597
= 13387 0
+ 7744 54
+ 0 12081
= 13423 13609
spec 18 7744 1609
spec 13610 54 13611
s 7744
+ 12081 54
= 0 13614
= 13614 0
+ 7744 1
s 13617
+ 12081 1
s 13619
= 13620 196
add0 7744
law 13622
refl 13618
law 13624
subst 13621 13617 7744 13623 13625
addS 7744 1
law 13627
subst 13616 13618 13613 13626 13628
refl 13608
law 13630
subst 13615 13608 13613 13629 13631
= 13387 196
refl 462
law 13634
subst 13633 73 7744 13519 13635
subst 13607 13613 13608 13632 13636
subst 13607 13608 13404 13612 13637
refl 13604
law 13639
subst 13606 462 13404 13638 13640
* 0 13387
= 13400 13642
= 13399 0
+ 12105 54
spec 13461 54 13462
s 12105
+ 12083 54
= 0 13648
= 13648 0
+ 12105 1
s 13651
+ 12083 1
s 13653
= 13654 196
add0 12105
law 13656
refl 13652
law 13658
subst 13655 13651 12105 13657 13659
addS 12105 1
law 13661
subst 13650 13652 13647 13660 13662
refl 13645
law 13664
subst 13649 13645 13647 13663 13665
= 13399 196
spec 13517 8 13518
refl 467
law 13669
subst 13667 72 12105 13668 13670
subst 13644 13647 13645 13666 13671
subst 13644 13645 13403 13646 13672
refl 468
law 13674
subst 13643 467 13403 13673 13675
subst 13402 13604 13405 13641 13676
subst 13402 13405 13398 13603 13677
subst 13401 468 13398 13678 13675
+ 13397 54
+ 12081 12083
+ 13412 13681
+ 13682 54
= 13683 0
+ 54 13396
+ 13395 13685
+ 13412 292
+ 54 13421
= 13687 13688
* 20 12110
+ 13690 11
+ 13690 0
+ 8 13692
= 13691 13693
all 13694
spec 37 13395 1609
spec 13695 54 13696
spec 13689 13396 13697
+ 13396 54
+ 13395 13699
+ 13681 54
+ 13412 13701
= 13702 13421
= 13701 0
+ 7744 13403
+ 12081 292
= 13706 13438
spec 13430 54 13431
spec 13707 12105 13708
+ 7744 13645
+ 12081 13648
= 13711 13423
refl 13710
law 13713
subst 13712 13645 13403 13646 13714
+ 13681 0
+ 12081 13459
= 13716 13717
+ 7913 8
+ 13719 0
= 13720 13426
all 13721
spec 26 7744 1609
spec 13722 12105 13723
spec 13718 54 13724
subst 13704 13710 13705 13715 13725
subst 13704 13705 13685 13709 13726
refl 13700
law 13728
subst 13703 13699 13685 13727 13729
+ 13682 0
+ 13412 13716
= 13731 13732
+ 13690 8
+ 13734 0
= 13735 13691
all 13736
spec 26 13395 1609
spec 13737 13396 13738
spec 13733 54 13739
subst 13684 13700 13686 13730 13740
subst 13684 13686 13398 13698 13741
s 13397
= 0 13683
+ 13397 1
s 13745
+ 13682 1
s 13747
= 13748 196
add0 13397
law 13750
refl 13746
law 13752
subst 13749 13745 13397 13751 13753
addS 13397 1
law 13755
subst 13684 13746 13743 13754 13756
refl 13680
law 13758
subst 13744 13680 13743 13757 13759
= 13391 196
= 13390 0
* 0 12105
+ 13763 8
+ 0 13764
* 20 13765
* 8 12083
+ 13767 20
+ 8 13768
* 115 13769
= 13770 0
* 20 13764
+ 73 13772
* 115 13768
+ 151 13774
= 13775 0
+ 7744 13772
+ 12081 13774
= 13778 13423
= 13774 0
* 20 13763
+ 13781 72
* 115 13767
+ 13783 409
= 13784 0
+ 13395 72
+ 13412 409
= 13787 13421
refl 13786
law 13789
subst 13788 72 12105 13668 13790
+ 0 409
= 13784 13792
= 13783 0
* 20 12105
* 0 13795
* 8 12779
= 13797 62
= 12779 0
* 12105 20
spec 13533 20 13534
* 72 20
= 12785 1116
refl 13802
law 13804
subst 13803 72 12105 13668 13805
= 0 12785
* 409 0
* 115 73
= 13808 13809
spec 12329 8 12330
spec 13810 20 13811
subst 13807 13802 13795 13812 13805
subst 13799 13802 13800 13806 13813
subst 13799 13800 13394 13801 13814
refl 13796
law 13816
subst 13798 13795 13394 13815 13817
* 7744 12105
spec 13511 12105 13512
* 73 12105
* 151 12083
= 13822 12084
refl 13821
law 13824
subst 13823 73 7744 13519 13825
= 0 13822
spec 13494 12105 13524
subst 13827 13821 13781 13828 13825
subst 13794 13821 13819 13826 13829
subst 13794 13819 13796 13820 13830
subst 13794 13796 13395 13818 13831
refl 13782
law 13833
subst 13793 13781 13395 13832 13834
subst 13785 13786 13410 13791 13835
+ 13767 0
* 115 13837
+ 13783 314
= 13838 13839
spec 12299 13763 12300
spec 13840 8 13841
subst 13780 13782 13410 13836 13842
refl 13777
law 13844
subst 13779 13772 13410 13843 13845
+ 0 13774
= 13775 13847
refl 13773
law 13849
subst 13848 73 7744 13519 13850
subst 13776 13777 13416 13846 13851
spec 12299 0 12300
spec 11486 13764 13853
subst 13771 13773 13416 13852 13854
subst 13771 13416 13397 13433 13855
= 13390 314
= 13389 0
+ 13764 0
+ 13768 8
= 13860 0
+ 13763 16
+ 13767 11
+ 8 13837
= 13863 13864
* 20 12107
+ 13866 11
+ 13866 0
+ 8 13868
= 13867 13869
all 13870
spec 37 13763 1609
spec 13871 0 13872
spec 13865 8 13873
+ 13763 11
+ 13767 21
= 13876 13837
refl 13875
law 13878
subst 13877 11 16 11675 13879
+ 13768 0
+ 13767 28
= 13881 13882
+ 13866 8
+ 13884 0
= 13885 13867
all 13886
spec 26 13763 1609
spec 13887 8 13888
spec 13883 0 13889
subst 13861 13875 13862 13880 13890
subst 13861 13862 13765 13874 13891
= 13389 16
= 13388 0
* 8 13404
* 20 13407
= 13896 0
+ 8 13763
spec 10827 13763 10828
* 8 7744
+ 11470 13900
* 20 12081
+ 11473 13902
= 13903 0
+ 8 13900
+ 20 13902
= 13906 28
= 13902 0
* 67 20
spec 12399 20 12400
* 62 20
* 72 115
= 13912 1116
refl 13911
law 13914
subst 13913 62 67 13487 13915
= 0 13912
spec 87 20 13497
subst 13917 13911 13900 13918 13915
subst 13908 13911 13909 13916 13919
subst 13908 13909 13763 13910 13920
refl 13905
law 13922
subst 13907 13900 13763 13921 13923
+ 0 13902
= 13903 13925
refl 13901
law 13927
subst 13926 11470 8 6322 13928
subst 13904 13905 13898 13924 13929
spec 11502 7744 11503
subst 13897 13901 13898 13930 13931
subst 13897 13898 13764 13899 13932
= 13388 73
refl 463
law 13935
subst 13934 462 13404 13638 13936
subst 13894 13895 13764 13933 13937
refl 464
law 13939
subst 13893 463 13764 13938 13940
subst 13858 13859 13765 13892 13941
refl 465
law 13943
subst 13857 464 13765 13942 13944
subst 13762 13766 13397 13856 13945
refl 466
law 13947
subst 13761 465 13397 13946 13948
subst 13392 13743 13680 13760 13949
subst 13392 13680 13398 13742 13950
subst 13392 13398 468 13679 13951
gen 13952
gen 13953
gen 13954
mp 472 13386 13955
intro 13956
* 8163 8
* 8790 0
s 13959
= 13958 13960
imp 13961 92
all 13962
imp 13963 92
imp 13964 92
all 13965
imp 13966 92
= 61 255
imp 13968 92
all 13969
spec 9534 196 1609
spec 296 0 1609
mp 296 13971 13972
= 116 130
imp 13974 92
all 13975
imp 13976 92
imp 695 189
imp 4787 13978
spec 5182 20 5183
spec 13979 115 13980
+ 196 8
= 13982 20
spec 481 8 1609
+ 9 20
= 13985 0
+ 54 16
+ 171 8
= 0 13988
= 13988 0
+ 2063 8
= 13991 0
+ 54 21
= 13993 292
refl 12915
law 13995
subst 13994 11 16 11675 13996
+ 2063 0
+ 54 28
= 13998 13999
spec 13442 8 13443
spec 14000 0 14001
subst 13992 12915 13987 13997 14002
= 13988 16
= 171 0
spec 10827 54 10828
= 0 1617
= 6575 196
refl 2832
law 14009
subst 14008 2120 8 2122 14010
addS 8 1
law 14012
subst 2378 2832 9 14011 14013
refl 1624
law 14015
subst 14007 1624 9 14014 14016
subst 14005 1624 11633 14006 14017
refl 10
law 14019
subst 14004 9 11633 14018 14020
subst 13990 13440 13987 14003 14021
subst 13989 10 13987 14022 14020
+ 292 8
spec 13442 0 13443
spec 13441 8 14025
= 13985 45
refl 13982
law 14028
subst 14027 196 292 2845 14029
subst 13986 14024 13987 14026 14030
subst 13986 13987 10 14023 14031
subst 13986 10 20 1609 14032
mp 13983 13984 14033
intro 14034
mp 483 13981 14035
mp 13977 14036 1609
mp 953 13973 14037
* 9688 8
s 13309
= 14039 14040
imp 14041 92
all 14042
imp 14043 92
imp 14044 92
all 14045
imp 14046 92
* 8163 0
* 8162 8162
* 8162 14049
s 14050
= 14048 14051
imp 14052 92
all 14053
= 292 8162
imp 14055 92
all 14056
imp 14057 92
spec 407 440 1609
= 292 628
imp 14060 92
all 14061
imp 14062 92
imp 305 14063
imp 11004 14064
spec 312 171 1609
spec 14065 255 14066
mp 11000 14067 11035
mp 9581 14068 1609
mp 14058 14059 14069
* 623 750
s 14071
* 14072 8
s 13294
= 14073 14074
imp 14075 92
all 14076
imp 14077 92
imp 14078 92
all 14079
imp 14080 92
* 621 20
* 621 9687
* 14082 14083
+ 14084 8
* 9688 14085
= 14086 14040
imp 14087 92
all 14088
imp 14089 92
* 359 8162
* 5961 14091
+ 14092 0
spec 14079 14093 1609
* 8163 14093
* 8790 14092
s 14096
= 14095 14097
spec 14088 14092 1609
= 14086 0
* 8163 14092
+ 14101 14048
* 9688 14084
+ 14103 14039
= 14104 0
+ 14101 14051
* 9687 9687
* 9687 14107
s 14108
+ 14103 14109
= 14110 0
* 573 14092
s 14112
+ 14101 14113
* 8728 14084
s 14115
+ 14103 14116
= 14117 0
+ 8163 573
* 14119 14092
s 14120
+ 9688 8728
* 14122 14084
s 14123
* 0 14084
s 14125
= 14124 14126
= 0 8819
= 8819 0
+ 359 171
* 14130 572
s 14131
+ 621 359
* 14133 579
s 14134
= 14135 0
+ 8162 573
s 14137
= 0 14122
+ 9688 0
+ 9687 0
s 14141
= 14140 14142
spec 14 8162 1609
spec 14143 573 14144
refl 14119
law 14146
subst 14139 14119 14138 14145 14147
= 14135 196
* 14133 0
+ 631 364
= 14150 14151
+ 623 8
* 14153 0
+ 10288 62
= 14154 14155
all 14156
spec 83 359 1609
spec 14157 171 14158
spec 14152 572 14159
refl 14132
law 14161
subst 14149 14131 14137 14160 14162
subst 14136 14138 14119 14148 14163
s 2673
= 8819 14165
+ 359 20
s 14167
= 0 14133
addS 359 20
law 14170
refl 14130
law 14172
subst 14169 14130 14168 14171 14173
= 623 196
+ 621 115
= 0 14176
refl 14167
law 14178
subst 14177 14167 130 1609 14179
refl 621
law 14181
subst 14175 130 14167 14180 14182
subst 11644 14168 14130 14174 14183
refl 8790
law 14185
subst 14166 621 14130 14184 14186
subst 14129 14132 14119 14164 14187
subst 14128 8790 14119 14188 14186
refl 14121
law 14190
subst 14127 14119 8790 14189 14191
+ 14101 14112
s 14193
+ 14103 14115
s 14195
= 14196 196
= 0 14123
* 14122 0
* 9688 0
* 8728 0
+ 14200 14201
= 14199 14202
+ 14072 8
* 14204 0
* 14072 0
+ 14206 62
= 14205 14207
all 14208
spec 83 8163 1609
spec 14209 573 14210
spec 14203 14092 14211
refl 14120
law 14213
subst 14198 14120 14193 14212 14214
refl 14194
law 14216
subst 14197 14193 14120 14215 14217
addS 14101 14112
law 14219
subst 14118 14194 14121 14218 14220
subst 14118 14121 14097 14192 14221
+ 14103 196
= 14110 14223
= 0 14115
= 14115 0
* 171 5961
* 572 14091
* 14227 14228
* 579 14083
* 0 14230
= 14231 14108
* 359 14082
= 0 14233
= 14233 0
* 171 8
* 359 14236
* 359 20
* 621 14238
= 14239 631
refl 14237
law 14241
subst 14240 14236 572 1609 14242
+ 13767 12081
+ 12105 14244
+ 8 14245
= 0 14239
= 14239 0
+ 8 12105
* 2022 14249
* 6597 12088
= 14251 0
+ 14249 14244
+ 12088 0
+ 20 13459
= 14254 14255
spec 11384 12105 11385
spec 14256 14244 14257
* 54 14249
* 115 14249
+ 14259 14260
* 54 12088
* 130 12088
+ 14262 14263
= 14264 0
+ 14249 14260
+ 12088 14263
= 14267 14254
= 14263 0
+ 12081 13767
+ 0 7913
= 13427 14271
spec 18 12081 1609
spec 14272 13767 14273
* 115 12105
+ 151 14275
* 130 12083
+ 149 14277
= 14278 0
+ 12081 14275
+ 7913 14277
= 14281 13427
= 14277 0
* 8 409
* 20 6245
= 14285 73
refl 14284
law 14287
subst 14286 409 12083 12486 14288
* 12081 20
* 7913 0
* 20 5847
= 14291 14292
spec 13495 115 13496
spec 14293 20 14294
* 151 20
* 149 115
= 14297 1116
refl 14296
law 14299
subst 14298 151 12081 12814 14300
= 0 14297
* 149 0
* 130 73
= 14303 14304
spec 6502 8 6503
spec 14305 20 14306
subst 14302 14296 14275 14307 14300
subst 14283 14296 14290 14301 14308
subst 14283 14290 14284 14295 14309
subst 14283 14284 13767 14289 14310
refl 14280
law 14312
subst 14282 14275 13767 14311 14313
+ 0 14277
= 14278 14315
refl 14276
law 14317
subst 14316 151 12081 12814 14318
subst 14279 14280 14270 14314 14319
* 130 28
+ 149 5847
= 14321 14322
* 255 11
+ 6498 1555
= 14324 14325
all 14326
spec 77 115 1609
spec 14327 8 14328
spec 14323 12105 14329
subst 14269 14276 14270 14320 14330
subst 14269 14270 14244 14274 14331
refl 14266
law 14333
subst 14268 14260 14244 14332 14334
+ 0 14263
= 14264 14336
= 14262 0
* 54 12105
+ 221 14339
+ 1698 12860
= 14341 0
+ 8 14339
+ 20 12860
= 14344 28
spec 59 12105 1609
refl 14343
law 14347
subst 14345 14339 12105 14346 14348
+ 0 12860
= 14341 14350
refl 14340
law 14352
subst 14351 221 8 2140 14353
subst 14342 14343 14249 14349 14354
spec 12880 12105 12886
subst 14338 14340 14249 14355 14356
refl 14261
law 14358
subst 14337 14259 14249 14357 14359
subst 14265 14266 14253 14335 14360
spec 12980 14249 12981
subst 14252 14261 14253 14361 14362
subst 14252 14253 14246 14258 14363
* 2022 14236
* 6597 14238
= 14366 12978
= 14238 0
* 2063 8
* 2022 20
= 14370 0
+ 221 72
+ 1698 409
= 14373 0
+ 8 72
+ 20 409
= 14376 28
refl 14375
law 14378
subst 14377 72 12105 13668 14379
= 14373 13792
refl 14372
law 14382
subst 14381 221 8 2140 14383
subst 14374 14375 14249 14380 14384
= 12960 12963
spec 11637 20 11638
spec 14386 8 14387
subst 14371 14372 14249 14385 14388
= 14238 7744
refl 14236
law 14391
subst 14390 171 2063 6587 14392
subst 14368 14369 14249 14389 14393
refl 14365
law 14395
subst 14367 14236 14249 14394 14396
* 0 14238
= 14239 14398
subst 14399 359 2022 12460 14242
subst 14248 14365 14250 14397 14400
subst 14248 14250 14246 14364 14401
subst 14247 14237 14246 14402 14242
+ 8 12081
* 2063 14404
+ 20 7913
* 2022 14406
= 14407 0
+ 12105 13767
+ 14404 14409
+ 12083 13866
+ 14406 14411
= 14412 0
+ 12081 14409
+ 8 14414
+ 7913 14411
+ 20 14416
= 14417 28
= 14416 0
+ 12105 14270
+ 7913 13866
+ 12083 14421
= 14422 13459
refl 14420
law 14424
subst 14423 14270 14244 14274 14425
+ 7913 13459
+ 12083 13427
= 14427 14428
+ 857 11
+ 857 0
+ 8 14431
= 14430 14432
all 14433
spec 37 12081 1609
spec 14434 12105 14435
spec 14429 13767 14436
subst 14419 14420 14245 14426 14437
refl 14415
law 14439
subst 14418 14414 14245 14438 14440
+ 14406 0
+ 20 13427
= 14442 14443
spec 11384 12081 11385
spec 14444 14409 14445
subst 14413 14415 14246 14441 14446
* 54 14404
* 20 14404
+ 14448 14449
* 54 14406
* 115 14406
+ 14451 14452
= 14453 0
+ 14404 14449
+ 14406 14452
= 14456 14442
= 14452 0
+ 72 13902
* 115 7913
+ 409 14460
= 14461 0
+ 12105 13902
+ 12083 14460
= 14464 13459
= 14460 0
* 12105 115
spec 13533 115 13534
* 409 130
= 14469 5770
refl 13912
law 14471
subst 14470 72 12105 13668 14472
= 0 14469
spec 13810 115 13811
subst 14474 13912 13902 14475 14472
subst 14466 13912 14467 14473 14476
subst 14466 14467 13767 14468 14477
refl 14463
law 14479
subst 14465 13902 13767 14478 14480
+ 0 14460
= 14461 14482
refl 14459
law 14484
subst 14483 72 12105 13668 14485
subst 14462 14463 14409 14481 14486
* 115 28
+ 409 314
= 14488 14489
spec 12299 8 12300
spec 14490 12081 14491
subst 14458 14459 14409 14487 14492
refl 14455
law 14494
subst 14457 14449 14409 14493 14495
+ 0 14452
= 14453 14497
= 14451 0
+ 221 13570
* 54 7913
+ 1698 14501
= 14502 0
+ 8 13570
+ 20 14501
= 14505 28
spec 59 12081 1609
refl 14504
law 14508
subst 14506 13570 12081 14507 14509
+ 0 14501
= 14502 14511
refl 14500
law 14513
subst 14512 221 8 2140 14514
subst 14503 14504 14404 14510 14515
spec 12880 12081 12886
subst 14499 14500 14404 14516 14517
refl 14450
law 14519
subst 14498 14448 14404 14518 14520
subst 14454 14455 14410 14496 14521
spec 14386 14404 14387
subst 14408 14450 14410 14522 14523
subst 14408 14410 14246 14447 14524
* 2063 5961
* 2022 14082
= 14527 12960
= 14082 0
* 2022 8
* 6597 20
= 14531 0
+ 221 151
+ 1698 149
= 14534 0
+ 8 151
+ 20 149
= 14537 28
refl 14536
law 14539
subst 14538 151 12081 12814 14540
+ 0 149
= 14534 14542
refl 14533
law 14544
subst 14543 221 8 2140 14545
subst 14535 14536 14404 14541 14546
spec 12980 8 12981
subst 14532 14533 14404 14547 14548
= 14082 7744
refl 5961
law 14551
subst 14550 359 2022 12460 14552
subst 14529 14530 14404 14549 14553
refl 14526
law 14555
subst 14528 5961 14404 14554 14556
* 0 14082
= 14233 14558
refl 14227
law 14560
subst 14559 171 2063 6587 14561
subst 14235 14526 14405 14557 14562
subst 14235 14405 14246 14525 14563
subst 14235 14246 14237 14403 14564
subst 14235 14237 8162 14243 14565
subst 14234 14227 8162 14566 14561
* 9687 0
= 14568 14108
= 0 14230
= 14230 0
* 572 359
* 14572 8162
* 579 621
* 14574 9687
* 0 9687
= 14575 14576
spec 2674 359 2675
refl 14573
law 14579
subst 14577 14572 8162 14578 14580
= 0 14575
* 14574 0
* 579 631
= 14583 14584
* 750 8
* 14586 0
* 750 62
= 14587 14588
all 14589
spec 89 572 1609
spec 14590 359 14591
spec 14585 8162 14592
subst 14582 14573 14228 14593 14580
subst 14571 14573 14049 14581 14594
refl 14228
law 14596
subst 14570 14228 14049 14595 14597
refl 14050
law 14599
subst 14569 14049 14228 14598 14600
subst 14232 8162 14227 14567 14601
* 14082 0
* 8728 14603
* 14233 2672
= 14604 14605
* 8774 62
* 750 0
* 628 14608
= 14607 14609
all 14610
* 7046 62
* 1089 73
= 14612 14613
all 14614
all 14615
spec 415 171 1609
spec 14616 572 14617
spec 14611 5961 14618
spec 14606 14091 14619
subst 14226 14229 14050 14602 14620
refl 14112
law 14622
subst 14225 14112 14050 14621 14623
refl 14106
law 14625
subst 14224 14050 14112 14624 14626
subst 14111 14114 14097 14222 14627
+ 14103 0
= 14104 14629
refl 14102
law 14631
subst 14630 14048 14051 1609 14632
subst 14105 14106 14097 14628 14633
+ 14084 0
* 9688 14635
+ 14103 14200
= 14636 14637
* 14072 11
+ 14073 14206
= 14639 14640
all 14641
spec 77 8163 1609
spec 14642 14092 14643
spec 14638 0 14644
subst 14100 14102 14097 14634 14645
mp 14098 14099 14646
intro 14647
mp 14090 14094 14648
intro 14649
mp 14081 1609 14650
intro 14651
gen 14652
mp 14054 14070 14653
intro 14654
dne 14655
mp 14047 1609 14656
intro 14657
gen 14658
mp 13970 14038 14659
intro 14660
dne 14661
mp 13967 1609 14662
intro 14663
gen 14664
mp 438 1609 14665
intro 14666
dne 14667
intro 14668
intro 14669
intro 14670
intro 14671
gen 14672
gen 14673
gen 14674
gen 14675
mp 461 13957 14676
intro 14677
* 6245 72
= 14679 0
* 115 86
* 115 72
* 130 14682
= 14683 0
* 115 12398
* 149 151
= 0 14686
spec 14305 73 14306
refl 411
law 14689
subst 14687 411 14685 14688 14690
= 14683 5847
= 14682 0
* 20 151
= 0 14694
= 14694 0
= 14694 73
refl 12398
law 14698
subst 14697 73 7744 13519 14699
subst 14696 13900 13763 13921 14700
subst 14695 12398 13763 14701 14699
* 20 67
= 14275 0
* 0 72
= 14284 62
refl 14705
law 14707
subst 14706 72 12105 13668 14708
* 7744 8
spec 13511 8 13512
* 73 8
= 14296 7744
refl 14712
law 14714
subst 14713 73 7744 13519 14715
= 0 14296
spec 13494 8 13524
subst 14717 14712 14703 14718 14715
subst 14704 14712 14710 14716 14719
subst 14704 14710 14705 14711 14720
subst 14704 14705 13763 14709 14721
= 14682 314
refl 86
law 14724
subst 14723 62 67 13487 14725
subst 14693 14703 13763 14722 14726
subst 14693 13763 12398 14702 14727
refl 14681
law 14729
subst 14692 86 12398 14728 14730
subst 14684 14685 411 14691 14731
spec 12794 62 12795
subst 14680 14681 411 14732 14733
gen 14734
gen 14735
gen 14736
gen 14737
mp 416 14678 14738
intro 14739
spec 398 0 1609
mp 305 14741 1609
* 171 0
* 20 13393
s 14744
= 14743 14745
imp 14746 92
all 14747
imp 14748 92
s 62
* 9 14750
= 14751 402
spec 14747 14750 1609
s 67
* 196 14754
* 0 0
* 0 14756
s 14757
= 14755 14758
subst 4092 8 196 1609 4112
* 9 8
s 14761
* 8405 14762
= 14763 0
+ 14756 14757
+ 14756 14765
+ 14756 14766
+ 0 14767
+ 0 14768
+ 0 14769
+ 54 14770
+ 54 14771
* 196 196
* 196 14773
s 14774
* 9 9
* 9 14776
s 14777
= 0 14778
= 14778 0
+ 14771 54
+ 400 401
+ 400 14782
+ 400 14783
+ 8 14784
+ 8 14785
+ 8 14786
+ 54 14787
+ 14788 54
= 14789 0
+ 14770 54
+ 54 14791
+ 14787 54
+ 54 14793
= 14794 292
= 14793 0
+ 54 14769
+ 0 14797
spec 12916 14769 12918
+ 14769 54
+ 0 14800
+ 14786 54
+ 8 14802
= 14803 11
= 14802 0
+ 54 14768
+ 0 14806
spec 12916 14768 12918
+ 14768 54
+ 0 14809
+ 14785 54
+ 8 14811
= 14812 11
= 14811 0
+ 54 14767
+ 0 14815
spec 12916 14767 12918
+ 14767 54
+ 0 14818
+ 14784 54
+ 8 14820
= 14821 11
= 14820 0
+ 54 14766
+ 14756 14824
+ 400 292
+ 400 0
+ 54 14827
= 14826 14828
+ 13393 11
+ 13393 0
+ 8 14831
= 14830 14832
all 14833
spec 37 14756 1609
spec 14834 54 14835
spec 14829 14766 14836
+ 14766 54
+ 14756 14838
+ 14783 54
+ 400 14840
= 14841 14827
= 14840 0
+ 54 14765
+ 14756 14844
spec 14829 14765 14836
+ 14765 54
+ 14756 14847
+ 14782 54
+ 400 14849
= 14850 14827
= 14849 0
+ 54 14757
+ 14756 14853
spec 14829 14757 14836
+ 14757 54
+ 14756 14856
+ 401 54
+ 400 14858
= 14859 14827
+ 401 0
+ 0 401
= 14861 14862
spec 18 14757 1609
spec 14863 54 14864
refl 14857
law 14866
subst 14860 14856 14853 14865 14867
+ 14782 0
+ 400 14861
= 14869 14870
+ 13393 8
+ 14872 0
= 14873 14830
all 14874
spec 26 14756 1609
spec 14875 14757 14876
spec 14871 54 14877
subst 14852 14857 14854 14868 14878
subst 14852 14854 14844 14855 14879
refl 14848
law 14881
subst 14851 14847 14844 14880 14882
+ 14783 0
+ 400 14869
= 14884 14885
spec 14875 14765 14876
spec 14886 54 14887
subst 14843 14848 14845 14883 14888
subst 14843 14845 14824 14846 14889
refl 14839
law 14891
subst 14842 14838 14824 14890 14892
+ 14784 0
+ 400 14884
= 14894 14895
spec 14875 14766 14876
spec 14896 54 14897
subst 14823 14839 14825 14893 14898
subst 14823 14825 14815 14837 14899
refl 14819
law 14901
subst 14822 14818 14815 14900 14902
+ 14785 0
+ 8 14894
= 14904 14905
spec 25 14767 11420
spec 14906 54 14907
subst 14814 14819 14816 14903 14908
subst 14814 14816 14806 14817 14909
refl 14810
law 14911
subst 14813 14809 14806 14910 14912
+ 14786 0
+ 8 14904
= 14914 14915
spec 25 14768 11420
spec 14916 54 14917
subst 14805 14810 14807 14913 14918
subst 14805 14807 14797 14808 14919
refl 14801
law 14921
subst 14804 14800 14797 14920 14922
+ 14787 0
+ 8 14914
= 14924 14925
spec 25 14769 11420
spec 14926 54 14927
subst 14796 14801 14798 14923 14928
subst 14796 14798 14771 14799 14929
refl 14792
law 14931
subst 14795 14791 14771 14930 14932
+ 14788 0
+ 54 14924
= 14934 14935
spec 13442 14770 13443
spec 14936 54 14937
subst 14790 14792 14772 14933 14938
s 14771
= 0 14789
+ 14771 1
s 14942
+ 14788 1
s 14944
= 14945 196
add0 14771
law 14947
refl 14943
law 14949
subst 14946 14942 14771 14948 14950
addS 14771 1
law 14952
subst 14790 14943 14940 14951 14953
refl 14781
law 14955
subst 14941 14781 14940 14954 14956
= 14778 196
= 14777 0
+ 0 14756
+ 0 14960
+ 54 14961
* 292 14962
+ 8 400
+ 8 14964
+ 54 14965
* 11633 14966
= 14967 0
+ 0 14766
+ 14962 14969
+ 8 14783
+ 14966 14971
= 14972 0
+ 14961 14969
+ 54 14974
+ 14965 14971
+ 54 14976
= 14977 292
= 14976 0
+ 14960 14969
+ 0 14980
+ 14964 14971
+ 8 14982
= 14983 11
= 14982 0
+ 14756 14969
+ 0 14986
+ 400 14971
+ 8 14988
= 14989 11
+ 400 11
+ 8 14827
= 14991 14992
spec 14834 0 14835
spec 14993 14766 14994
refl 14987
law 14996
subst 14990 14986 14768 14995 14997
+ 14964 0
= 14999 14992
spec 25 14756 11420
spec 15000 14969 15001
subst 14985 14987 14769 14998 15002
refl 14981
law 15004
subst 14984 14980 14769 15003 15005
+ 14965 0
+ 8 14999
= 15007 15008
spec 25 14960 11420
spec 15009 14969 15010
subst 14979 14981 14770 15006 15011
refl 14975
law 15013
subst 14978 14974 14770 15012 15014
+ 14966 0
+ 54 15007
= 15016 15017
spec 13442 14961 13443
spec 15018 14969 15019
subst 14973 14975 14771 15015 15020
* 54 14962
* 0 14962
+ 15022 15023
* 54 14966
* 8 14966
+ 15025 15026
= 15027 0
+ 14962 15023
+ 14966 15026
= 15030 15016
= 15026 0
* 0 14961
+ 55 15033
* 8 14965
+ 11470 15035
= 15036 0
+ 0 15033
+ 8 15035
= 15039 11
= 15035 0
* 0 14960
+ 14756 15042
* 8 14964
+ 400 15044
= 15045 14827
* 8 11
+ 400 62
= 15047 15048
spec 76 0 11523
spec 15049 14756 15050
refl 15043
law 15052
subst 15046 15042 14765 15051 15053
spec 15049 14960 15050
subst 15041 15043 14766 15054 15055
refl 15038
law 15057
subst 15040 15033 14766 15056 15058
+ 0 15035
= 15036 15060
refl 15034
law 15062
subst 15061 55 0 11531 15063
subst 15037 15038 14969 15059 15064
spec 11538 14961 11539
subst 15032 15034 14969 15065 15066
refl 15029
law 15068
subst 15031 15023 14969 15067 15069
+ 0 15026
= 15027 15071
= 15025 0
* 54 14961
+ 13567 15074
* 54 14965
+ 13567 15076
= 15077 0
+ 54 15074
+ 54 15076
= 15080 292
= 15076 0
* 54 14960
+ 58 15083
* 54 14964
+ 221 15085
= 15086 0
+ 0 15083
+ 8 15085
= 15089 11
= 15085 0
* 54 14756
+ 58 15092
* 54 400
+ 221 15094
= 15095 0
+ 0 15092
+ 8 15094
= 15098 11
spec 59 14756 1609
refl 15097
law 15101
subst 15099 15092 14756 15100 15102
+ 0 15094
= 15095 15104
refl 15093
law 15106
subst 15105 58 0 12012 15107
subst 15096 15097 14960 15103 15108
spec 12884 0 12885
spec 12883 14756 15110
subst 15091 15093 14960 15109 15111
refl 15088
law 15113
subst 15090 15083 14960 15112 15114
+ 0 15085
= 15086 15116
refl 15084
law 15118
subst 15117 58 0 12012 15119
subst 15087 15088 14961 15115 15120
spec 12883 14960 15110
subst 15082 15084 14961 15121 15122
refl 15079
law 15124
subst 15081 15074 14961 15123 15125
+ 0 15076
= 15077 15127
refl 15075
law 15129
subst 15128 13567 54 13582 15130
subst 15078 15079 14962 15126 15131
spec 13589 14961 13590
subst 15073 15075 14962 15132 15133
refl 15024
law 15135
subst 15072 15022 14962 15134 15136
subst 15028 15029 14970 15070 15137
spec 11637 0 11638
spec 11636 14962 15139
subst 14968 15024 14970 15138 15140
subst 14968 14970 14771 15021 15141
* 292 14773
* 11633 14776
= 15144 11634
= 14776 0
* 292 292
* 11633 11633
= 15148 0
+ 292 14960
spec 13441 14960 14025
* 0 292
+ 13587 15152
* 54 11633
* 8 11633
+ 15154 15155
= 15156 0
+ 292 15152
+ 11633 15155
= 15159 13440
= 15155 0
+ 55 14756
+ 11470 400
+ 0 400
= 15163 15164
refl 15162
law 15166
subst 15165 55 0 11531 15167
spec 11538 0 11539
subst 15161 15162 14960 15168 15169
refl 15158
law 15171
subst 15160 15152 14960 15170 15172
+ 0 15155
= 15156 15174
= 15154 0
+ 13567 221
= 15177 0
+ 54 58
+ 54 221
= 15180 292
refl 15179
law 15182
subst 15181 58 0 12012 15183
+ 0 221
= 15177 15185
refl 13588
law 15187
subst 15186 13567 54 13582 15188
subst 15178 15179 292 15184 15189
spec 13589 0 13590
subst 15176 13588 292 15190 15191
refl 15153
law 15193
subst 15175 13587 292 15192 15194
subst 15157 15158 15150 15173 15195
spec 11636 292 15139
subst 15149 15153 15150 15196 15197
subst 15149 15150 14962 15151 15198
* 292 196
* 11633 9
= 15201 11634
refl 15200
law 15203
subst 15202 196 292 2845 15204
* 0 9
= 14776 15206
refl 14773
law 15208
subst 15207 196 292 2845 15209
subst 15146 15200 15147 15205 15210
subst 15146 15147 14962 15199 15211
refl 15143
law 15213
subst 15145 14773 14962 15212 15214
* 0 14776
= 14777 15216
refl 14774
law 15218
subst 15217 196 292 2845 15219
subst 14959 15143 14963 15215 15220
subst 14959 14963 14771 15142 15221
refl 14775
law 15223
subst 14958 14774 14771 15222 15224
subst 14780 14940 14781 14957 15225
subst 14780 14781 14772 14939 15226
subst 14779 14775 14772 15227 15224
+ 54 292
+ 54 14960
* 15229 15230
+ 54 11633
+ 54 14964
* 15232 15233
= 15234 0
+ 0 14969
+ 54 15236
+ 15230 15237
+ 8 14971
+ 54 15239
+ 15233 15240
= 15241 0
+ 14960 15237
+ 54 15243
+ 14964 15240
+ 54 15245
= 15246 292
= 15245 0
+ 14756 15237
+ 0 15249
+ 400 15240
+ 8 15251
= 15252 11
= 15251 0
+ 14756 15236
+ 54 15255
+ 400 15239
+ 54 15257
= 15258 292
= 15257 0
spec 14993 14969 14994
subst 15260 14987 14769 14998 15261
refl 15256
law 15263
subst 15259 15255 14769 15262 15264
spec 14829 15236 14836
subst 15254 15256 14797 15265 15266
refl 15250
law 15268
subst 15253 15249 14797 15267 15269
spec 15000 15237 15001
subst 15248 15250 14798 15270 15271
subst 15248 14798 14771 14799 15272
refl 15244
law 15274
subst 15247 15243 14771 15273 15275
+ 15233 0
+ 54 14999
= 15277 15278
spec 13442 14960 13443
spec 15279 15237 15280
subst 15242 15244 14772 15276 15281
* 54 15230
* 292 15230
+ 15283 15284
* 54 15233
* 11633 15233
+ 15286 15287
= 15288 0
+ 15230 15284
+ 15233 15287
= 15291 15277
= 15287 0
+ 0 14765
+ 15230 15294
+ 8 14782
+ 15233 15296
= 15297 0
+ 14960 15294
+ 54 15299
+ 14964 15296
+ 54 15301
= 15302 292
= 15301 0
+ 14756 15294
+ 0 15305
+ 400 15296
+ 8 15307
= 15308 11
spec 14993 14765 14994
refl 15306
law 15311
subst 15309 15305 14969 15310 15312
spec 15000 15294 15001
subst 15304 15306 15236 15313 15314
refl 15300
law 15316
subst 15303 15299 15236 15315 15317
spec 15279 15294 15280
subst 15298 15300 15237 15318 15319
* 0 15230
+ 15283 15321
* 8 15233
+ 15286 15323
= 15324 0
+ 15230 15321
+ 15233 15323
= 15327 15277
= 15323 0
+ 55 15042
+ 11470 15044
= 15331 0
+ 0 15042
+ 8 15044
= 15334 11
refl 15333
law 15336
subst 15335 15042 14765 15051 15337
+ 0 15044
= 15331 15339
refl 15330
law 15341
subst 15340 55 0 11531 15342
subst 15332 15333 15294 15338 15343
spec 11538 14960 11539
subst 15329 15330 15294 15344 15345
refl 15326
law 15347
subst 15328 15321 15294 15346 15348
+ 0 15323
= 15324 15350
= 15286 0
+ 13567 15083
+ 13567 15085
= 15354 0
+ 54 15083
+ 54 15085
= 15357 292
refl 15356
law 15359
subst 15358 15083 14960 15112 15360
= 15354 15116
refl 15353
law 15363
subst 15362 13567 54 13582 15364
subst 15355 15356 15230 15361 15365
spec 13589 14960 13590
subst 15352 15353 15230 15366 15367
refl 15322
law 15369
subst 15351 15283 15230 15368 15370
subst 15325 15326 15295 15349 15371
spec 11636 15230 15139
subst 15293 15322 15295 15372 15373
subst 15293 15295 15237 15320 15374
refl 15290
law 15376
subst 15292 15284 15237 15375 15377
+ 0 15287
= 15288 15379
refl 15285
law 15381
subst 15380 15283 15230 15368 15382
subst 15289 15290 15238 15378 15383
* 15232 0
+ 58 11634
= 15385 15386
spec 11637 292 11638
spec 15387 15230 15388
subst 15235 15285 15238 15384 15389
subst 15235 15238 14772 15282 15390
* 196 0
s 15392
* 15229 15393
* 15232 14762
= 15395 15385
= 14762 0
+ 14960 54
+ 14964 54
= 15399 0
+ 54 14756
+ 0 15401
spec 12916 14756 12918
+ 14756 54
+ 0 15404
+ 400 54
+ 8 15406
= 15407 11
= 14827 15164
spec 18 14756 1609
spec 15409 54 15410
refl 15405
law 15412
subst 15408 15404 15401 15411 15413
spec 15000 54 15001
subst 15400 15405 15402 15414 15415
subst 15400 15402 15230 15403 15416
s 14960
= 0 15399
+ 14960 1
s 15420
+ 14964 1
s 15422
= 15423 196
add0 14960
law 15425
refl 15421
law 15427
subst 15424 15420 14960 15426 15428
addS 14960 1
law 15430
subst 15400 15421 15418 15429 15431
refl 15398
law 15433
subst 15419 15398 15418 15432 15434
= 14762 196
= 14761 0
* 292 0
* 11633 8
= 15439 0
+ 58 14756
+ 221 400
= 15442 15164
refl 15441
law 15444
subst 15443 58 0 12012 15445
spec 11636 0 15139
subst 15440 15441 14960 15446 15447
= 14761 67
refl 15392
law 15450
subst 15449 196 292 2845 15451
subst 15437 15438 14960 15448 15452
refl 15393
law 15454
subst 15436 15392 14960 15453 15455
subst 15397 15418 15398 15435 15456
subst 15397 15398 15230 15417 15457
refl 15394
law 15459
subst 15396 15393 15230 15458 15460
* 0 14762
= 14763 15462
s 196
= 8405 0
+ 292 54
+ 11633 54
= 15467 0
+ 54 2826
= 2304 292
refl 15469
law 15471
subst 15470 2826 292 2828 15472
spec 13441 54 14025
subst 15468 15469 15229 15473 15474
s 292
= 0 15467
+ 292 1
s 15478
+ 11633 1
s 15480
= 15481 196
add0 292
law 15483
refl 15479
law 15485
subst 15482 15478 292 15484 15486
addS 292 1
law 15488
subst 15468 15479 15476 15487 15489
refl 15466
law 15491
subst 15477 15466 15476 15490 15492
= 8405 196
refl 15464
law 15495
subst 15494 196 292 2845 15496
subst 15465 15476 15466 15493 15497
subst 15465 15466 15229 15475 15498
* 15464 15393
refl 15500
law 15501
subst 15463 15464 15229 15499 15502
subst 14764 15394 15231 15461 15503
subst 14764 15231 14772 15391 15504
subst 14764 14772 14775 15228 15505
subst 14759 196 8 14760 15506
mp 14752 14753 15507
intro 15508
mp 14749 1609 15509
intro 15510
gen 15511
mp 199 14742 15512
intro 15513
dne 15514
intro 15515
gen 15516
mp 408 14740 15517
intro 15518
spec 201 0 1609
mp 305 5720 1609
mp 2281 15521 5727
intro 15522
mp 195 15520 15523
intro 15524
gen 15525
mp 399 15519 15526
intro 15527
imp 386 92
all 15529
= 10081 20
imp 15531 92
all 15532
imp 15533 92
imp 15534 92
imp 676 15535
imp 15536 92
imp 15537 92
all 15538
imp 15539 92
* 196 8
spec 376 15541 1609
spec 15540 20 15542
imp 684 92
all 15544
imp 15545 92
spec 15544 0 1609
imp 10088 684
* 441 0
+ 15549 8
= 15550 572
imp 15551 92
all 15552
imp 15553 92
imp 15554 92
imp 7878 15555
imp 15556 92
imp 15557 7887
all 15558
= 379 579
imp 15560 92
all 15561
imp 15562 92
imp 15563 92
imp 245 15564
imp 15565 92
= 579 247
imp 15567 92
all 15568
imp 15569 92
imp 15570 92
imp 245 15571
imp 15572 92
imp 15566 15573
all 15574
all 15575
spec 390 115 1609
spec 15576 20 15577
spec 15559 8 15578
spec 15548 0 15579
mp 386 15580 1609
mp 254 15547 15581
intro 15582
mp 15546 1609 15583
intro 15584
gen 15585
mp 15530 15543 15586
intro 15587
dne 15588
gen 15589
gen 15590
gen 15591
mp 397 15528 15592
intro 15593
mp 385 1609 10227
intro 15595
dne 15596
mp 245 1609 15597
mp 383 1609 1609
intro 15599
intro 15600
mp 385 1609 15601
intro 15602
dne 15603
spec 524 0 1609
= 255 0
= 0 10240
subst 15607 379 130 1609 10251
subst 15606 379 247 10252 15608
mp 248 15605 15609
intro 15610
mp 526 1609 15611
intro 15612
gen 15613
mp 382 15604 15614
intro 15615
dne 15616
mp 251 15598 15617
intro 15618
intro 15619
gen 15620
gen 15621
gen 15622
gen 15623
mp 391 15594 15624
intro 15625
= 365 171
imp 15627 92
all 15628
imp 15629 92
imp 15630 92
imp 363 15631
imp 15632 92
imp 15633 92
all 15634
imp 15635 92
imp 375 15636
all 15637
= 10 171
imp 15639 92
all 15640
imp 15641 92
+ 14743 8
= 15643 1
imp 15644 92
all 15645
imp 15646 92
imp 15647 92
imp 15642 15648
imp 15649 92
imp 15650 92
all 15651
imp 15652 92
ind 375
+ 61 1
= 15655 1
imp 15656 92
all 15657
imp 15658 92
imp 15659 92
imp 296 15660
imp 15661 92
spec 15651 1 1609
mp 296 1609 13972
* 196 1
+ 15665 1
= 15666 1
spec 15657 1 1609
* 9 1
+ 15669 1
= 15670 0
mul0 196
law 15672
add0 15665
law 15674
subst 15671 15665 1 15673 15675
mp 15667 15668 15676
intro 15677
mp 15659 15664 15678
intro 15679
mp 15662 15663 15680
intro 15681
mp 15653 15654 15682
+ 631 8
= 15684 359
imp 15685 92
all 15686
imp 15687 92
imp 15688 92
imp 13074 15689
imp 15690 92
imp 15691 92
all 15692
imp 15693 92
mp 369 1609 1609
intro 15695
intro 15696
mp 371 1609 15697
intro 15698
dne 15699
+ 10288 8
= 15701 621
imp 15702 92
all 15703
imp 15704 92
imp 15705 92
imp 13156 15706
imp 15707 92
imp 15708 92
all 15709
imp 15710 92
= 9 359
imp 15712 92
= 8101 621
imp 15714 92
all 15715
imp 15716 92
+ 631 171
= 15718 359
imp 15719 92
all 15720
imp 15721 92
imp 15722 92
imp 15717 15723
imp 15724 92
spec 15709 9 1609
imp 14005 92
= 8106 8
imp 15728 92
all 15729
imp 15730 92
imp 15727 15731
imp 5168 15732
spec 213 9 1609
spec 15733 359 15734
mp 9412 15735 1609
mp 15713 15736 1609
mp 15717 1609 15737
+ 364 9
= 15739 171
spec 15720 0 1609
+ 628 171
= 15742 0
s 365
s 10273
= 15745 196
refl 15744
law 15747
subst 15746 365 20 1609 15748
addS 364 8
law 15750
subst 15743 15744 171 15749 15751
mp 15740 15741 15752
intro 15753
mp 15722 15738 15754
intro 15755
mp 15725 15726 15756
intro 15757
mp 15711 1609 15758
intro 15759
+ 631 1
= 15761 359
imp 15762 92
all 15763
imp 15764 92
imp 15765 92
imp 11004 15766
imp 15767 92
spec 15709 1 1609
spec 296 115 1609
mp 11004 1609 15770
* 359 196
+ 15772 1
= 15773 171
spec 15763 196 1609
+ 10711 1
= 15776 0
+ 364 359
= 10556 0
+ 67 0
+ 67 171
= 15780 15781
= 0 621
subst 4994 9 359 1609 4996
refl 359
law 15785
subst 15783 359 9 15784 15786
+ 61 9
refl 15788
law 15789
subst 15782 9 359 15787 15790
subst 15779 15739 171 15752 15791
mulS 359 0
law 15793
add0 15772
law 15795
subst 15777 15772 15778 15794 15796
subst 15777 15778 171 15792 15797
mp 15774 15775 15798
intro 15799
mp 15765 15771 15800
intro 15801
mp 15768 15769 15802
intro 15803
mp 15711 1609 15804
intro 15805
mp 15713 15760 15806
intro 15807
dne 15808
mp 15711 1609 15809
intro 15810
gen 15811
mp 368 15700 15812
intro 15813
dne 15814
intro 15815
mp 371 1609 10446
intro 15817
dne 15818
mp 363 15816 15819
mp 15694 1609 15820
intro 15821
gen 15822
mp 374 1609 15823
intro 15824
dne 15825
intro 15826
gen 15827
mp 15638 15683 15828
gen 15829
mp 377 15626 15830
intro 15831
= 11 359
imp 15833 92
all 15834
imp 15835 92
imp 15836 344
imp 305 15837
all 15838
imp 15839 348
imp 15840 92
imp 15841 92
imp 305 15842
imp 15843 92
imp 15844 92
all 15845
imp 15846 92
imp 356 15847
all 15848
= 11 1
imp 15850 92
all 15851
imp 15852 92
imp 15853 344
imp 305 15854
all 15855
imp 15856 203
imp 15857 92
imp 15858 92
imp 305 15859
imp 15860 92
imp 15861 92
all 15862
imp 15863 92
ind 356
= 62 171
imp 15866 92
all 15867
imp 15868 92
imp 15853 15869
imp 305 15870
all 15871
imp 105 92
imp 15872 15873
imp 15874 92
imp 15875 92
imp 296 15876
imp 15877 92
spec 15862 196 1609
= 292 1
imp 15880 92
all 15881
imp 15882 92
spec 184 1 1609
spec 4982 0 4983
spec 4981 1 15885
mp 305 15886 1609
mp 15853 15887 1609
mp 15883 15884 15888
intro 15889
dne 15890
intro 15891
intro 15892
gen 15893
mp 15872 1609 15894
mp 105 15895 10063
intro 15896
mp 15875 15664 15897
intro 15898
mp 15878 15879 15899
intro 15900
mp 15864 15865 15901
= 11 621
imp 15903 92
all 15904
imp 15905 92
imp 15906 344
imp 305 15907
all 15908
imp 695 92
imp 15909 15910
imp 15911 92
imp 15912 92
imp 305 15913
imp 15914 92
imp 15915 92
all 15916
imp 15917 92
* 8 171
= 292 15919
imp 15920 92
all 15921
imp 15922 92
* 20 359
= 62 15924
imp 15925 92
all 15926
imp 15927 92
imp 15836 15928
imp 305 15929
all 15930
= 116 15919
imp 15932 92
all 15933
imp 15934 92
imp 15935 92
imp 15931 15936
imp 15937 92
imp 15938 92
imp 15923 15939
imp 15940 92
spec 15916 15206 1609
= 292 171
imp 15943 92
all 15944
imp 15945 92
spec 311 9 5813
mp 305 15947 1609
spec 296 8 1609
mp 15946 15948 15949
mp 15923 1609 15950
imp 4994 92
= 73 115
imp 15953 92
all 15954
imp 15955 92
= 73 151
imp 15957 92
all 15958
imp 15959 92
imp 15956 15960
spec 325 0 1609
spec 324 8 15962
spec 15961 171 15963
imp 424 476
imp 305 15965
spec 15966 0 1609
mp 305 15967 1609
spec 327 20 13275
spec 212 171 10804
mp 15836 15970 1609
mp 15952 15971 1609
mp 363 15969 15972
mp 340 15968 15973
mp 344 15964 15974
mp 15928 1609 15975
intro 15976
= 67 15919
spec 15926 8 1609
= 7744 15924
subst 4091 0 171 1609 4130
* 0 359
= 364 15982
spec 69 171 1609
spec 15983 8 15984
subst 15980 171 0 15981 15985
mp 15978 15979 15986
intro 15987
mp 15928 1609 15988
intro 15989
mp 15952 15977 15990
intro 15991
dne 15992
intro 15993
intro 15994
gen 15995
mp 15931 1609 15996
= 11 15919
imp 15998 92
all 15999
imp 16000 92
spec 7643 0 7644
spec 10960 15206 16002
mp 124 16003 1609
spec 335 0 1609
spec 334 9 16005
mp 15946 16006 15949
mp 16001 16004 16007
mp 15935 15997 16008
intro 16009
mp 15938 15951 16010
intro 16011
mp 15941 15942 16012
intro 16013
intro 16014
mp 124 1609 1609
intro 16016
intro 16017
mp 349 1609 16018
intro 16019
dne 16020
mp 124 16015 16021
intro 16022
mp 347 1609 1609
intro 16024
intro 16025
mp 349 1609 16026
intro 16027
dne 16028
mp 347 16023 16029
intro 16030
mp 350 1609 1609
intro 16032
intro 16033
mp 352 1609 16034
intro 16035
dne 16036
mp 350 16031 16037
intro 16038
mp 352 1609 9373
intro 16040
dne 16041
mp 305 16039 16042
intro 16043
mp 353 16044 1609
mp 15918 1609 16045
intro 16046
gen 16047
mp 355 1609 16048
intro 16049
dne 16050
intro 16051
gen 16052
mp 15849 15902 16053
gen 16054
mp 358 15832 16055
intro 16056
+ 11473 0
= 16058 72
imp 16059 92
all 16060
imp 16061 92
= 28 11473
imp 16063 92
all 16064
imp 16065 92
= 116 12286
imp 16067 92
all 16068
imp 16069 92
+ 12286 0
= 16071 8
imp 16072 92
all 16073
imp 16074 92
imp 16075 124
imp 16070 16076
spec 10961 11470 10962
spec 16077 62 16078
= 8 11470
spec 4088 11470 4089
= 0 11473
refl 11470
law 16083
subst 16082 11470 8 6322 16084
mp 16080 16081 16085
mp 16066 16079 16086
= 16071 151
imp 16088 92
all 16089
imp 16090 92
imp 305 16091
imp 3636 16092
= 150 5932
imp 16094 92
all 16095
imp 16096 92
imp 111 16097
imp 3684 16098
all 16099
spec 4472 8 4473
spec 16100 54 16101
spec 16093 0 16102
mp 9404 16103 9406
mp 305 16104 1609
mp 16062 16087 16105
intro 16106
gen 16107
gen 16108
mp 336 16057 16109
intro 16110
+ 1617 0
= 16112 1624
imp 16113 92
all 16114
imp 16115 92
= 6620 21
imp 16117 92
all 16118
imp 16119 92
imp 16120 5350
all 16121
spec 169 8 1609
spec 16122 0 16123
spec 167 54 16124
= 172 1624
imp 16126 92
all 16127
imp 16128 92
= 16112 171
imp 16130 92
all 16131
imp 16132 92
+ 1636 0
= 16134 359
imp 16135 92
all 16136
imp 16137 92
= 16134 8
imp 16139 92
all 16140
imp 16141 92
imp 5168 16142
imp 16138 16143
+ 1655 0
= 16145 20
imp 16146 92
all 16147
imp 16148 92
= 16145 8
imp 16150 92
all 16151
imp 16152 92
imp 111 16153
imp 16149 16154
all 16155
spec 128 1624 1609
spec 16156 9 16157
spec 16144 2826 16158
= 1624 9
imp 2378 16142
spec 113 1624 1609
spec 16161 9 16162
subst 4994 9 11633 14018 4996
subst 2378 11633 9 16164 14006
mp 16160 16163 16165
mp 16133 16159 16166
= 10 1624
imp 16168 92
all 16169
imp 16170 92
= 725 171
imp 16172 92
all 16173
imp 16174 92
imp 189 5168
imp 16175 16176
spec 5518 196 5519
spec 16177 2826 16178
mp 176 16179 1609
= 196 2826
imp 2825 189
spec 113 196 1609
spec 16182 2826 16183
subst 2829 2826 292 2828 2843
subst 2825 292 2826 16185 2845
mp 16181 16184 16186
mp 16171 16180 16187
mp 16129 16167 16188
mp 16116 16125 16189
intro 16190
gen 16191
gen 16192
mp 329 16111 16193
intro 16194
= 5847 409
imp 16196 92
all 16197
imp 16198 92
* 115 67
= 16200 72
spec 16197 67 1609
* 130 12105
= 16203 0
* 314 8
* 5932 20
= 16206 7744
refl 16205
law 16208
subst 16207 314 20 1609 16209
= 0 16206
spec 6497 8 6504
subst 16211 16205 16200 16212 16209
subst 16204 16205 72 16210 16213
mp 16201 16202 16214
intro 16215
mp 16199 1609 16216
intro 16217
gen 16218
mp 317 1609 16219
intro 16220
dne 16221
intro 16222
gen 16223
gen 16224
gen 16225
mp 326 16195 16226
intro 16227
+ 13567 0
= 16229 72
imp 16230 92
all 16231
imp 16232 92
= 292 13567
imp 16234 92
all 16235
imp 16236 92
= 16229 8
imp 16238 92
all 16239
imp 16240 92
imp 16241 305
imp 16237 16242
spec 4982 13567 4983
spec 16243 62 16244
= 54 13567
imp 2053 305
spec 113 54 1609
spec 16247 13567 16248
= 0 13567
refl 13567
law 16251
subst 16250 13567 54 13582 16252
mp 16246 16249 16253
mp 16237 16245 16254
= 16229 151
imp 16256 92
all 16257
imp 16258 92
imp 305 16259
imp 553 16260
= 11015 5932
imp 16262 92
all 16263
imp 16264 92
imp 111 16265
imp 420 16266
all 16267
spec 11030 8 11031
spec 16268 54 16269
spec 16261 0 16270
mp 301 16271 1609
mp 305 16272 1609
mp 16233 16255 16273
intro 16274
intro 16275
gen 16276
gen 16277
mp 313 16228 16278
intro 16279
imp 100 296
spec 178 1 1609
spec 16281 0 16282
mp 100 16283 7658
gen 16284
mp 297 16280 16285
intro 16286
= 54 228
imp 16288 92
all 16289
imp 16290 92
imp 16291 92
imp 226 16292
imp 16293 92
= 54 247
imp 16295 92
all 16296
imp 16297 92
imp 16298 92
imp 245 16299
imp 16300 92
s 6480
+ 16302 0
= 16303 261
imp 16304 92
all 16305
imp 16306 92
+ 266 6480
= 54 16308
imp 16309 92
all 16310
imp 16311 92
imp 16312 92
imp 16307 16313
imp 16314 92
imp 16301 16315
imp 239 16316
all 16317
all 16318
imp 16294 92
imp 16319 16320
imp 16321 92
imp 16322 92
imp 16294 16323
imp 16324 92
imp 16325 92
all 16326
imp 16327 92
spec 288 54 1609
s 13567
= 220 16330
imp 16331 92
all 16332
imp 16333 92
* 0 16330
+ 16335 54
= 54 16336
imp 16337 92
all 16338
imp 16339 92
imp 16340 92
imp 16334 16341
imp 16342 92
* 171 54
s 16344
= 10 16345
imp 16346 92
all 16347
imp 16348 92
* 0 16345
+ 16350 8
= 54 16351
imp 16352 92
all 16353
imp 16354 92
imp 16355 92
imp 16349 16356
imp 16357 92
s 12081
+ 16359 0
* 259 54
s 16361
= 16360 16362
imp 16363 92
all 16364
imp 16365 92
* 0 16362
+ 16367 12081
= 54 16368
imp 16369 92
all 16370
imp 16371 92
imp 16372 92
imp 16366 16373
imp 16374 92
imp 16358 16375
imp 239 16376
all 16377
all 16378
imp 16343 92
imp 16379 16380
imp 16381 92
imp 16382 92
imp 16343 16383
imp 16384 92
spec 16326 54 1609
= 1848 16330
spec 16332 1 1609
= 1848 0
= 0 16330
= 16330 0
= 0 1908
add0 54
law 16393
subst 2039 2037 54 16394 2042
subst 1909 2038 219 16395 2045
refl 1908
law 16397
subst 16392 1908 219 16396 16398
= 16330 196
refl 16330
law 16401
subst 16400 13567 54 13582 16402
subst 16391 219 1908 16399 16403
subst 16390 16330 1908 16404 16402
+ 1908 1
add0 1908
law 16407
= 1848 2
refl 1848
law 16410
subst 16409 219 1908 16399 16411
subst 16389 16406 1908 16408 16412
subst 16389 1908 16330 16405 16413
mp 16387 16388 16414
intro 16415
mp 16334 1609 16416
* 1 16330
+ 16418 54
= 54 16419
spec 16338 1 1609
= 0 16419
= 16419 0
= 16419 2826
= 16418 0
* 1 1908
spec 52 1908 1609
= 16418 51
refl 16418
law 16429
subst 16428 16330 1908 16404 16430
subst 16425 16426 1 16427 16431
refl 16419
law 16433
subst 16424 16418 1 16432 16434
subst 16423 1789 54 1846 16435
subst 16422 16419 54 16436 16434
mp 16420 16421 16437
intro 16438
mp 16340 16417 16439
intro 16440
mp 16343 1609 16441
mp 16379 1609 9462
mp 16343 16443 16441
intro 16444
mp 16382 16442 16445
intro 16446
mp 16385 16386 16447
intro 16448
mp 16328 16329 16449
intro 16450
gen 16451
mp 291 16287 16452
intro 16453
spec 5518 0 5519
spec 5181 8 16455
spec 8390 0 8391
mp 111 16457 1609
mp 190 16458 1609
mp 189 16456 16459
mp 207 16460 1609
mp 5508 5509 16461
intro 16462
dne 16463
intro 16464
intro 16465
gen 16466
gen 16467
mp 218 16454 16468
intro 16469
mp 195 15520 1609
= 622 115
imp 16472 92
all 16473
imp 16474 92
spec 16473 0 1609
+ 621 8
= 16477 0
= 0 136
refl 138
law 16480
subst 16479 138 20 1609 16481
subst 4594 20 138 16482 4596
= 16477 131
+ 54 2856
+ 115 196
+ 130 9
= 0 16487
= 16487 0
+ 130 11633
= 16490 0
+ 54 2564
= 16492 292
spec 11861 0 11862
refl 6600
law 16495
subst 16493 116 2856 16494 16496
+ 130 292
+ 54 131
= 16498 16499
spec 11873 54 11874
spec 16500 0 16501
subst 16491 6600 16485 16497 16502
= 16487 131
refl 16486
law 16505
subst 16504 196 292 2845 16506
subst 16489 6599 16485 16503 16507
subst 16488 16486 16485 16508 16506
+ 2022 0
+ 6597 8
= 16511 0
+ 6597 0
= 16513 16499
spec 13442 115 13443
spec 16514 0 16515
subst 16512 6600 16485 16497 16516
= 16477 16
refl 725
law 16519
subst 16518 359 2022 12460 16520
subst 16478 16510 16485 16517 16521
subst 16478 16485 16486 16509 16522
subst 16484 196 8 14760 16523
subst 16478 138 20 16483 16524
mp 5176 16476 16525
intro 16526
mp 16475 1609 16527
intro 16528
gen 16529
mp 199 16471 16530
intro 16531
dne 16532
mp 5179 1609 16533
intro 16534
= 115 116
subst 16536 1 0 5727 6361
subst 1893 28 8 1609 16537
mp 40 1609 16538
intro 16539
dne 16540
mp 5179 1609 16541
intro 16542
mp 195 16535 16543
intro 16544
dne 16545
mp 5179 1609 16546
intro 16547
gen 16548
mp 110 1609 16549
intro 16550
dne 16551
intro 16552
intro 16553
gen 16554
gen 16555
mp 214 16470 16556
intro 16557
= 11 171
imp 16559 92
all 16560
imp 16561 92
imp 897 16562
all 16563
imp 209 16564
all 16565
imp 100 92
imp 16567 15853
all 16568
ind 209
mp 100 1609 7658
intro 16571
dne 16572
intro 16573
gen 16574
mp 16569 16570 16575
= 28 359
imp 16577 92
all 16578
imp 16579 92
spec 178 0 1609
spec 177 20 16581
imp 15910 424
spec 16583 0 1609
mp 124 5346 1609
subst 5323 196 8 14760 16585
mp 5179 1609 16586
intro 16587
mp 348 16584 16588
mp 340 16582 16589
subst 15906 196 8 14760 16590
mp 16580 1609 16591
intro 16592
gen 16593
mp 199 16471 16594
intro 16595
dne 16596
mp 16562 1609 16597
intro 16598
spec 100 9 1609
subst 15836 1 0 5727 16600
mp 16562 1609 16601
intro 16602
mp 195 16599 16603
intro 16604
dne 16605
intro 16606
gen 16607
intro 16608
gen 16609
mp 16566 16576 16610
mp 210 16558 16611
intro 16612
= 196 1
imp 16614 92
= 9 196
imp 16616 92
all 16617
imp 16618 92
imp 16615 16619
imp 201 16620
all 16621
imp 2542 92
= 1 196
imp 16624 92
all 16625
imp 16626 92
imp 16623 16627
ind 201
mp 2542 1609 2548
intro 16630
dne 16631
intro 16632
mp 16628 16629 16633
= 196 196
spec 16617 0 1609
refl 196
law 16637
mp 16635 16636 16638
intro 16639
intro 16640
intro 16641
gen 16642
mp 16622 16634 16643
mp 202 16613 16644
intro 16645
mp 189 16456 1609
spec 113 0 1609
spec 112 8 16648
subst 4092 8 0 1609 4112
mp 4091 16649 16650
mp 207 16647 16651
mp 5508 5509 16652
intro 16653
intro 16654
gen 16655
gen 16656
mp 193 16646 16657
intro 16658
nz 0
law 16660
+ 8 196
= 16662 2120
+ 0 9
= 16664 2
= 9 1
imp 16665 16666
+ 0 171
= 16668 16
= 171 8
imp 16669 16670
all 16671
spec 49 196 1609
spec 16672 1 16673
spec 16667 8 16674
+ 20 9
= 16676 0
= 0 6354
refl 2120
law 16679
subst 16678 2120 8 2122 16680
subst 13990 8 2120 16681 1609
+ 20 11633
= 16683 0
+ 20 292
= 16685 13999
spec 11717 54 11718
spec 16686 0 16687
subst 16684 12915 13987 13997 16688
= 16676 28
refl 16662
law 16691
subst 16690 196 292 2845 16692
subst 16677 12914 13987 16689 16693
subst 16677 13987 10 14023 16694
subst 16677 10 2120 16682 16695
mp 16663 16675 16696
mp 16614 16661 16697
mp 92 1609 16698
intro 16699
gen 16700
mp 182 1609 16701
intro 16702
dne 16703
intro 16704
gen 16705
mp 185 16659 16706
intro 16707
spec 16173 0 1609
+ 359 8
= 16710 196
= 0 138
refl 28
law 16713
subst 16712 28 8 1609 16714
subst 4092 8 28 16715 4112
= 16710 0
+ 54 45
s 28
s 138
= 0 16720
= 16720 0
+ 45 54
+ 8 115
+ 16724 54
= 16725 0
+ 0 2063
spec 12916 20 12918
+ 0 1617
+ 8 1636
= 16730 11
refl 16729
law 16732
subst 16731 1617 2063 6573 16733
+ 16724 0
= 16735 11715
spec 25 20 11420
spec 16736 54 16737
subst 16726 16729 16727 16734 16738
subst 16726 16727 16718 16728 16739
s 45
= 0 16725
+ 45 1
s 16743
+ 16724 1
s 16745
= 16746 196
add0 45
law 16748
refl 16744
law 16750
subst 16747 16743 45 16749 16751
addS 45 1
law 16753
subst 16726 16744 16741 16752 16754
refl 16723
law 16756
subst 16742 16723 16741 16755 16757
= 16720 196
spec 6571 0 6572
refl 16719
law 16761
subst 16759 28 45 16760 16762
subst 16722 16741 16723 16758 16763
subst 16722 16723 16718 16740 16764
subst 16721 16719 16718 16765 16762
+ 2022 8
= 16767 0
+ 54 138
= 16769 292
refl 13999
law 16771
subst 16770 28 45 16760 16772
= 16510 6600
spec 13442 20 13443
spec 16774 0 16775
subst 16768 13999 16718 16773 16776
= 16710 16
refl 172
law 16779
subst 16778 171 2063 6587 16780
subst 16717 13998 16718 16777 16781
subst 16717 16718 16719 16766 16782
subst 16711 28 8 16716 16783
mp 173 16709 16784
intro 16785
mp 16175 1609 16786
intro 16787
gen 16788
mp 110 1609 16789
intro 16790
dne 16791
intro 16792
gen 16793
gen 16794
mp 179 16708 16795
intro 16796
spec 133 0 1609
+ 116 8
= 16799 21
= 6620 116
= 2564 115
imp 16801 16802
= 8940 11
= 8939 8
imp 16804 16805
all 16806
spec 43 116 1609
spec 16807 20 16808
spec 16803 8 16809
+ 2564 20
= 16811 0
+ 0 16724
+ 136 8
= 0 16814
= 16814 0
+ 6548 8
= 16817 0
+ 8 2856
spec 35 115 11733
+ 20 2564
= 16821 28
refl 11715
law 16823
subst 16822 116 2856 16494 16824
+ 6548 0
+ 20 131
= 16826 16827
spec 11384 115 11385
spec 16828 0 16829
subst 16818 11715 16819 16825 16830
subst 16818 16819 16813 16820 16831
= 16814 16
spec 11861 8 11862
refl 162
law 16835
subst 16833 138 16724 16834 16836
subst 16816 16735 16813 16832 16837
subst 16815 162 16813 16838 16836
+ 2856 8
+ 8 130
+ 16841 20
= 16842 0
+ 0 138
+ 8 136
= 16845 11
refl 16844
law 16847
subst 16846 138 16724 16834 16848
+ 16841 0
= 16850 6603
spec 25 115 11420
spec 16851 8 16852
subst 16843 16844 16813 16849 16853
= 16811 45
refl 16799
law 16856
subst 16855 116 2856 16494 16857
subst 16812 16840 16813 16854 16858
subst 16812 16813 162 16839 16859
subst 16812 162 21 1609 16860
mp 16800 16810 16861
mp 117 16798 16862
intro 16863
mp 135 1609 16864
intro 16865
gen 16866
mp 165 1609 16867
intro 16868
dne 16869
intro 16870
gen 16871
gen 16872
gen 16873
mp 170 16797 16874
intro 16875
+ 1166 0
= 16877 149
imp 16878 92
all 16879
imp 16880 92
+ 6398 0
= 16882 1166
imp 16883 92
all 16884
imp 16885 92
+ 12081 5847
+ 1166 16887
= 16888 149
spec 16884 16887 1609
+ 7913 67
+ 6398 16891
= 16892 1116
= 0 11272
refl 535
law 16895
subst 16894 535 130 1609 16896
subst 10242 130 535 16897 10244
* 11272 8
+ 7913 16899
+ 6398 16900
* 11272 0
= 16901 16902
= 0 2564
refl 116
law 16905
subst 16904 116 20 1609 16906
subst 4594 20 116 16907 4596
= 16901 0
+ 12081 857
+ 2625 16910
+ 67 16911
* 535 116
* 11272 2564
= 0 16914
= 16914 0
+ 8 255
* 16917 2856
+ 20 572
* 16919 16841
= 16920 0
+ 67 12081
+ 2625 857
+ 16922 16923
+ 12105 7913
+ 995 7821
+ 16925 16926
= 16927 0
+ 12081 16923
+ 67 16929
+ 7913 16926
+ 12105 16931
= 16932 12123
+ 7913 2670
+ 995 13427
= 16934 16935
spec 14434 2625 14435
spec 16936 857 16937
refl 16930
law 16939
subst 16933 16929 16911 16938 16940
+ 16925 0
+ 12105 13427
= 16942 16943
spec 12233 12081 12234
spec 16944 16923 16945
subst 16928 16930 16912 16941 16946
* 8 2856
* 255 2856
+ 16948 16949
* 20 16841
* 572 16841
+ 16951 16952
= 16953 0
+ 16922 16949
+ 16925 16952
= 16956 16942
= 16952 0
+ 1555 1166
+ 2601 6398
= 16960 0
+ 2625 1166
+ 995 6398
= 16963 2670
spec 2682 115 2683
refl 16962
law 16966
subst 16964 1166 857 16965 16967
+ 0 6398
= 16960 16969
refl 16959
law 16971
subst 16970 1555 2625 2684 16972
subst 16961 16962 16923 16968 16973
* 572 11
+ 2601 1553
= 16975 16976
* 579 11
+ 2599 2672
= 16978 16979
all 16980
spec 77 255 1609
spec 16981 0 16982
spec 16977 115 16983
subst 16958 16959 16923 16974 16984
refl 16955
law 16986
subst 16957 16949 16923 16985 16987
+ 0 16952
= 16953 16989
= 16951 0
+ 62 12081
+ 72 7913
= 16993 14271
refl 16992
law 16995
subst 16994 62 67 13487 16996
spec 11487 0 11488
spec 75 115 16998
subst 16991 16992 16922 16997 16999
refl 16950
law 17001
subst 16990 16948 16922 17000 17002
subst 16954 16955 16924 16988 17003
* 16919 0
+ 73 1553
= 17005 17006
* 138 0
+ 314 62
= 17008 17009
all 17010
spec 83 8 1609
spec 17011 255 17012
spec 17007 2856 17013
subst 16921 16950 16924 17004 17014
subst 16921 16924 16912 16947 17015
* 16917 116
* 16919 2564
= 17018 17005
refl 17017
law 17020
subst 17019 116 2856 16494 17021
* 0 2564
= 16914 17023
spec 11578 8 11579
refl 16913
law 17026
subst 17024 535 16917 17025 17027
subst 16916 17017 16918 17022 17028
subst 16916 16918 16912 17016 17029
subst 16915 16913 16912 17030 17027
+ 2625 12081
+ 67 17032
+ 857 17033
+ 995 7913
+ 12105 17035
+ 7821 17036
= 17037 0
+ 857 17032
+ 67 17039
+ 7821 17035
+ 12105 17041
= 17042 12123
= 17041 0
+ 857 12081
+ 2625 17045
+ 7821 7913
+ 995 17047
= 17048 2670
+ 7821 0
+ 0 7821
= 17050 17051
spec 18 857 1609
spec 17052 12081 17053
refl 17046
law 17055
subst 17049 17045 16910 17054 17056
+ 7821 2670
+ 995 17050
= 17058 17059
+ 7848 11
+ 7848 0
+ 8 17062
= 17061 17063
all 17064
spec 37 857 1609
spec 17065 2625 17066
spec 17060 12081 17067
subst 17044 17046 16911 17057 17068
refl 17040
law 17070
subst 17043 17039 16911 17069 17071
+ 7821 12123
+ 12105 17050
= 17073 17074
spec 17065 67 17066
spec 17075 17032 17076
subst 17038 17040 16912 17072 17077
* 535 0
+ 12081 17079
+ 857 17080
+ 7821 16900
= 17082 17050
= 16900 0
+ 67 2625
+ 12081 17085
+ 12105 995
+ 7913 17087
= 17088 0
+ 12081 2625
+ 67 17090
+ 7913 995
+ 12105 17092
= 17093 12123
spec 14272 2625 14273
refl 17091
law 17096
subst 17094 17090 17032 17095 17097
+ 7913 12123
= 17099 16943
spec 14434 67 14435
spec 17100 2625 17101
subst 17089 17091 17033 17098 17102
= 16900 13427
= 16899 0
* 16917 0
* 16919 8
= 17107 0
+ 62 1555
+ 72 2601
= 17110 0
+ 67 1555
+ 12105 2601
= 17113 12123
refl 17112
law 17115
subst 17114 1555 2625 2684 17116
= 17110 11946
refl 17109
law 17119
subst 17118 62 67 13487 17120
subst 17111 17112 17085 17117 17121
spec 17007 0 17013
subst 17108 17109 17085 17122 17123
= 16899 67
refl 17079
law 17126
subst 17125 535 16917 17025 17127
subst 17105 17106 17085 17124 17128
refl 17080
law 17130
subst 17104 17079 17085 17129 17131
subst 17084 17086 17033 17103 17132
refl 17081
law 17134
subst 17083 17080 17033 17133 17135
+ 0 16900
= 16901 17137
+ 1166 17080
refl 17139
law 17140
subst 17138 1166 857 16965 17141
subst 16909 17081 17034 17136 17142
subst 16909 17034 16912 17078 17143
subst 16909 16912 16913 17031 17144
subst 16903 116 20 16908 17145
subst 16893 535 130 16898 17146
mp 16889 16890 17147
intro 17148
mp 16886 1609 17149
intro 17150
gen 17151
mp 119 1609 17152
intro 17153
dne 17154
mp 16881 1609 17155
intro 17156
gen 17157
mp 134 1609 17158
intro 17159
dne 17160
intro 17161
intro 17162
gen 17163
gen 17164
gen 17165
gen 17166
mp 161 16876 17167
intro 17168
+ 6545 0
= 17170 136
imp 17171 92
all 17172
imp 17173 92
+ 1169 0
= 17175 6545
imp 17176 92
all 17177
imp 17178 92
+ 6545 11
= 17180 136
spec 17177 11 1609
+ 1169 21
= 17183 2856
+ 11272 0
= 17183 17185
= 17183 0
+ 8 6594
+ 0 17188
+ 535 116
+ 11272 2564
= 0 17191
= 17191 0
+ 16917 2856
+ 16919 16841
= 17195 0
+ 0 6594
+ 8 17197
spec 35 6594 11733
+ 255 2856
+ 8 17200
+ 572 16841
+ 20 17202
= 17203 28
= 17202 0
+ 0 6545
+ 8 1169
= 17207 11
spec 11578 115 11579
refl 17206
law 17210
subst 17208 6545 6594 17209 17211
+ 579 11
+ 8 2702
= 17213 17214
all 17215
spec 37 255 1609
spec 17216 0 17217
spec 2752 115 17218
subst 17205 17206 17197 17212 17219
refl 17201
law 17221
subst 17204 17200 17197 17220 17222
+ 16919 0
+ 20 1344
= 17224 17225
spec 11384 255 11385
spec 17226 2856 17227
subst 17196 17201 17198 17223 17228
subst 17196 17198 17189 17199 17229
+ 16917 116
+ 16919 2564
= 17232 17224
refl 17231
law 17234
subst 17233 116 2856 16494 17235
+ 0 2564
= 17191 17237
refl 17190
law 17239
subst 17238 535 16917 17025 17240
subst 17193 17231 17194 17236 17241
subst 17193 17194 17189 17230 17242
subst 17192 17190 17189 17243 17240
+ 6594 16
+ 130 572
+ 17246 2850
= 17247 0
+ 0 16917
+ 115 17249
+ 8 16919
+ 130 17251
= 17252 0
+ 115 16917
+ 0 17254
+ 130 16919
+ 8 17256
= 17257 11
+ 130 28
= 17259 16827
spec 11873 8 11874
spec 17260 255 17261
refl 17255
law 17263
subst 17258 17254 17188 17262 17264
spec 6604 16917 11881
subst 17253 17255 17189 17265 17266
+ 255 16
+ 115 17268
+ 572 2850
+ 130 17270
= 17271 131
= 17270 0
+ 0 535
+ 8 11272
= 17275 11
refl 17274
law 17277
subst 17276 535 16917 17025 17278
spec 2752 8 17218
subst 17273 17274 17249 17279 17280
refl 17269
law 17282
subst 17272 17268 17249 17281 17283
+ 17246 0
+ 130 1344
= 17285 17286
+ 535 0
= 17288 11870
all 17289
spec 26 115 1609
spec 17290 255 17291
spec 17287 16 17292
subst 17248 17269 17250 17284 17293
subst 17248 17250 17189 17267 17294
+ 6594 11
+ 17246 21
= 17297 17285
refl 17296
law 17299
subst 17298 11 16 11675 17300
+ 0 21
= 17183 17302
refl 17180
law 17304
subst 17303 6545 6594 17209 17305
subst 17187 17296 17245 17301 17306
subst 17187 17245 17189 17295 17307
subst 17187 17189 17190 17244 17308
subst 17186 116 20 16908 17309
subst 17184 535 130 16898 17310
mp 17181 17182 17311
intro 17312
mp 17179 1609 17313
intro 17314
gen 17315
mp 119 1609 17316
intro 17317
dne 17318
mp 17174 1609 17319
intro 17320
gen 17321
mp 134 1609 17322
intro 17323
dne 17324
intro 17325
intro 17326
gen 17327
gen 17328
gen 17329
gen 17330
mp 148 17169 17331
intro 17332
= 6602 20
spec 4460 11 1609
+ 255 21
= 17336 0
= 17336 16
= 0 8939
subst 17339 2564 115 1609 9053
refl 115
law 17341
subst 13234 115 2564 17340 17342
+ 0 16841
+ 8939 8
= 0 17345
= 17345 0
+ 9221 8
= 17348 0
+ 8 2776
spec 35 130 11733
+ 20 535
= 17352 28
spec 2651 0 2652
refl 6603
law 17355
subst 17353 131 2776 17354 17356
+ 9221 0
+ 20 1288
= 17358 17359
spec 11384 130 11385
spec 17360 0 17361
subst 17349 6603 17350 17357 17362
subst 17349 17350 17344 17351 17363
= 17345 16
spec 2651 8 2652
refl 6620
law 17367
subst 17365 2564 16841 17366 17368
subst 17347 16850 17344 17364 17369
subst 17346 6620 17344 17370 17368
+ 130 16
+ 255 2850
= 17373 0
+ 8 8939
= 17375 11
refl 17237
law 17377
subst 17376 2564 16841 17366 17378
spec 2753 0 2754
spec 11872 8 17380
subst 17374 17237 17344 17379 17381
= 17336 1288
refl 6602
law 17384
subst 17383 11 16 11675 17385
subst 17337 17372 17344 17382 17386
subst 17337 17344 6620 17371 17387
subst 17338 2564 115 17343 17388
subst 17337 116 20 16908 17389
mp 17334 17335 17390
intro 17391
mp 4462 1609 17392
intro 17393
gen 17394
mp 119 1609 17395
intro 17396
dne 17397
mp 5350 1609 17398
intro 17399
gen 17400
mp 119 1609 17401
intro 17402
dne 17403
intro 17404
intro 17405
gen 17406
gen 17407
gen 17408
mp 129 17333 17409
intro 17410
= 2120 0
spec 109 1 1609
= 6354 0
subst 17414 8 0 1609 2122
mp 17412 17413 17415
intro 17416
intro 17417
gen 17418
gen 17419
mp 114 17411 17420
intro 17421
= 2826 196
spec 103 54 1609
= 0 9
subst 17425 196 292 2845 16638
subst 2830 292 196 17426 2828
mp 17423 17424 17427
intro 17428
gen 17429
mp 106 17422 17430
intro 17431
spec 98 0 1609
mp 6 17433 2811
intro 17434
gen 17435
mp 101 17432 17436
intro 17437
spec 93 1 1609
mp 3 17439 2835
intro 17440
gen 17441
mp 96 17438 17442
intro 17443
* 72 196
* 8 196
* 20 17446
= 17445 17447
imp 87 17448
all 17449
* 62 1
* 0 1
* 8 17452
= 17451 17453
ind 87
* 72 1
= 17456 0
* 8 1
= 7673 73
= 0 17458
mul0 0
law 17461
refl 17452
law 17463
subst 17460 17452 1 17462 17464
refl 17458
law 17466
subst 17459 1 17452 17465 17467
= 0 7673
mul0 8
law 17470
subst 17469 17458 1 17471 17467
subst 2281 17458 17453 17468 17472
mul0 62
law 17474
subst 17457 1 17453 17473 17475
mp 17454 17455 17476
* 409 9
= 17478 0
+ 85 72
* 409 8
+ 17481 409
= 17482 0
+ 86 72
+ 14682 409
= 17485 0
+ 62 8
* 20 17487
+ 72 20
* 115 17489
= 17490 314
* 20 9
= 0 17492
mulS 8 0
law 17494
refl 17446
law 17496
subst 17493 17446 17487 17495 17497
refl 17488
law 17499
subst 17491 17487 17446 17498 17500
= 0 17490
+ 72 0
* 115 17503
+ 14682 314
= 17504 17505
spec 12299 62 12300
spec 17506 8 17507
subst 17502 17488 17484 17508 17500
subst 17486 17488 17447 17501 17509
= 17482 13792
refl 17480
law 17512
subst 17511 85 86 1609 17513
subst 17483 17484 17447 17510 17514
mulS 72 0
law 17516
subst 17479 17480 17447 17515 17517
intro 17518
gen 17519
mp 17450 17477 17520
gen 17521
gen 17522
mp 90 17444 17523
intro 17524
* 1532 8
= 17526 0
* 0 21
* 8 1532
= 17529 0
+ 7744 67
+ 12081 12105
= 17532 0
+ 73 67
+ 151 12105
= 17535 2614
spec 69 0 1609
spec 68 8 17537
refl 17534
law 17539
subst 17536 67 62 17538 17540
+ 0 12105
= 17532 17542
spec 68 20 17537
refl 17531
law 17545
subst 17543 7744 73 17544 17546
subst 17533 17534 80 17541 17547
* 8 116
+ 12081 62
= 17549 17550
spec 76 20 11523
spec 17551 8 17552
subst 17530 17531 80 17548 17553
* 1532 0
* 0 1532
= 17555 17556
spec 69 21 1609
spec 17557 0 17558
subst 17527 17528 80 17554 17559
gen 17560
gen 17561
gen 17562
mp 84 17525 17563
intro 17564
* 20 16662
* 20 196
+ 72 17567
= 17566 17568
imp 75 17569
all 17570
* 8 2
+ 62 17458
= 17572 17573
ind 75
* 20 2120
= 17576 0
= 72 0
+ 62 1
+ 72 1
= 17580 17503
refl 17579
law 17582
subst 17581 1 17458 17472 17583
= 0 17580
add0 62
law 17586
subst 17585 17579 62 17587 17583
subst 17578 17579 17573 17584 17588
= 17576 73
refl 17572
law 17591
subst 17590 2 0 2835 17592
subst 17577 62 17573 17589 17593
mp 17574 17575 17594
* 115 16676
= 17596 0
* 20 12
s 21
* 115 17599
= 17600 0
+ 71 20
* 115 21
+ 17603 115
= 17604 0
+ 74 20
+ 409 151
+ 17607 115
= 17608 0
+ 73 20
+ 72 17610
+ 151 115
+ 409 17612
+ 409 0
= 17613 17614
* 115 9
= 0 17616
mulS 20 0
law 17618
refl 17567
law 17620
subst 17617 17567 17610 17619 17621
refl 17611
law 17623
subst 17615 17610 17567 17622 17624
+ 17607 0
+ 409 2614
= 17626 17627
+ 6245 8
+ 17629 0
+ 6245 11
= 17630 17631
all 17632
spec 26 72 1609
spec 17633 73 17634
spec 17628 20 17635
subst 17609 17611 17568 17625 17636
= 17604 2856
refl 17602
law 17639
subst 17638 71 74 1609 17640
subst 17605 17606 17568 17637 17641
mulS 20 11
law 17643
subst 17601 17602 17568 17642 17644
= 17596 314
addS 8 0
law 17647
refl 17566
law 17649
subst 17646 16662 12 17648 17650
subst 17597 17598 17568 17645 17651
intro 17652
gen 17653
mp 17571 17595 17654
gen 17655
gen 17656
mp 78 17565 17657
intro 17658
= 17446 15541
imp 68 17660
all 17661
= 17452 51
ind 68
= 17458 0
= 0 1684
refl 51
law 17667
subst 17666 51 1 2151 17668
subst 17665 1 51 17669 17462
mp 17663 17664 17670
= 17492 0
= 17489 0
+ 67 8
* 9 20
= 0 17675
spec 65 0 1609
spec 64 8 17677
refl 15541
law 17679
subst 17676 15541 17674 17678 17680
= 17489 45
refl 17487
law 17683
subst 17682 62 67 1609 17684
subst 17673 17674 15541 17681 17685
subst 17672 17487 15541 17686 17495
intro 17687
gen 17688
mp 17662 17671 17689
gen 17690
mp 70 17659 17691
intro 17692
* 9 196
+ 17446 196
= 17694 17695
imp 64 17696
all 17697
+ 17452 1
= 15665 17699
ind 64
= 15669 0
+ 17458 1
= 0 17703
add0 17452
law 17705
refl 17699
law 17707
subst 17704 17699 17452 17706 17708
subst 2281 17452 17699 17709 17465
subst 17702 1 17699 17710 15673
mp 17700 17701 17711
* 171 9
= 17713 0
+ 14236 171
= 17715 0
+ 63 9
+ 72 8
+ 17718 171
= 17719 0
+ 63 8
s 17721
+ 17718 20
s 17723
= 17724 0
+ 17487 0
s 17726
+ 17489 8
s 17728
= 17729 0
+ 17487 196
+ 17489 9
= 17732 16664
refl 17731
law 17734
subst 17733 17487 17446 17498 17735
= 0 17732
addS 17487 0
law 17738
subst 17737 17731 17727 17739 17735
subst 17730 17731 17695 17736 17740
= 17724 196
+ 17718 0
+ 17503 8
= 17743 17744
+ 505 0
+ 17614 8
= 17746 17747
all 17748
spec 32 62 1609
spec 17749 0 17750
spec 17745 8 17751
refl 17722
law 17753
subst 17742 17721 17726 17752 17754
subst 17725 17727 17695 17741 17755
addS 63 8
law 17757
subst 17720 17722 17695 17756 17758
= 17715 16668
subst 17760 61 63 1609 15790
subst 17716 17717 17695 17759 17761
mulS 9 0
law 17763
subst 17714 15788 17695 17762 17764
intro 17765
gen 17766
mp 17698 17712 17767
gen 17768
mp 66 17693 17769
intro 17770
* 54 196
= 17772 196
imp 59 17773
all 17774
* 54 1
= 17776 1
ind 59
mul0 54
law 17779
mp 17777 17778 17780
* 54 9
= 17782 0
+ 58 54
+ 221 54
= 17785 0
+ 58 1
s 17787
+ 221 1
s 17789
= 17790 0
s 58
= 222 196
refl 17792
law 17794
subst 17793 58 0 1609 17795
= 17790 196
add0 58
law 17798
refl 17788
law 17800
subst 17797 17787 58 17799 17801
subst 17791 17792 196 17796 17802
addS 58 1
law 17804
subst 17786 17788 196 17803 17805
mulS 54 0
law 17807
subst 17783 17784 196 17806 17808
intro 17809
gen 17810
mp 17775 17781 17811
mp 60 17771 17812
intro 17813
= 11470 0
+ 17452 0
+ 17458 8
= 17817 0
= 17817 16
refl 17816
law 17820
subst 17819 17452 1 17462 17821
subst 17818 5 0 2811 17822
mulS 0 1
law 17824
subst 17815 17816 0 17823 17825
gen 17826
mp 57 17814 17827
intro 17828
* 1 196
= 17830 1
imp 52 17831
all 17832
* 1 1
= 17834 1
ind 52
mul0 1
law 17837
mp 17835 17836 17838
* 1 9
= 17840 0
+ 1684 1
= 17842 0
add0 51
law 17844
subst 17843 51 1 1609 17845
mulS 1 0
law 17847
subst 17841 1851 1 17846 17848
intro 17849
gen 17850
mp 17833 17839 17851
mp 53 17829 17852
intro 17853
= 116 28
imp 17855 6960
= 131 11
imp 17857 2514
all 17858
spec 43 20 1609
spec 17859 8 17860
spec 17856 0 17861
= 138 0
= 16724 0
spec 17 8 2827
subst 17864 16 11 17865 1609
subst 17863 45 11 17866 16760
mp 39 17862 17867
intro 17868
gen 17869
gen 17870
gen 17871
mp 50 17854 17872
intro 17873
+ 20 196
= 17875 16662
imp 17876 40
imp 41 17877
all 17878
= 2120 2
imp 17880 107
ind 41
subst 17414 2 0 2835 1609
subst 1531 2120 0 17883 16681
intro 17884
mp 17881 17882 17885
= 16719 12
inj 28 11
law 17888
+ 115 9
= 17890 0
subst 17891 16662 12 17648 1609
= 0 17890
addS 20 0
law 17894
refl 17875
law 17896
subst 17893 17875 16719 17895 17897
subst 16722 17875 12 17892 17898
mp 17887 17889 17899
mp 39 1609 17900
intro 17901
intro 17902
gen 17903
mp 17879 17886 17904
gen 17905
gen 17906
mp 44 17874 17907
intro 17908
+ 115 21
= 17910 0
+ 1532 8
= 17912 0
+ 2850 0
+ 2851 0
= 17915 12150
spec 11384 20 11385
spec 17916 0 17917
= 17912 16
spec 6571 8 6572
refl 22
law 17921
subst 17919 21 2850 17920 17922
subst 17913 17914 34 17918 17923
= 0 17912
+ 1532 0
= 17926 12149
spec 6622 8 6623
spec 17927 0 17928
subst 17925 22 23 17929 17922
subst 17911 22 34 17924 17930
gen 17931
gen 17932
gen 17933
mp 38 17909 17934
intro 17935
+ 20 16
+ 138 20
= 0 17938
spec 6622 0 6623
spec 11383 8 17940
refl 29
law 17942
subst 17939 29 17937 17941 17943
= 17910 116
refl 23
law 17946
subst 17945 11 16 11675 17947
subst 17911 17937 29 17944 17948
subst 17913 23 29 17949 17929
gen 17950
gen 17951
gen 17952
mp 33 17936 17953
intro 17954
+ 21 196
+ 20 16662
= 17956 17957
imp 24 17958
all 17959
+ 11 1
+ 8 2
= 17961 17962
ind 24
+ 21 1
= 17965 0
= 21 28
= 0 2120
refl 2
law 17969
subst 17968 2 0 2835 17970
refl 11
law 17972
subst 17967 0 2 17971 17973
add0 11
law 17975
subst 17966 11 17962 17974 17976
mp 17963 17964 17977
+ 1532 9
= 17979 0
s 22
s 17912
= 17982 0
s 23
s 17910
= 17985 0
+ 20 12
+ 115 17599
= 17988 116
= 0 16676
subst 17990 16662 12 17648 16692
refl 17987
law 17992
subst 17989 12 16662 17991 17993
= 0 17988
addS 20 11
law 17996
subst 17995 17987 17984 17997 17993
subst 17986 17987 17957 17994 17998
= 17982 196
refl 17981
law 18001
subst 18000 22 23 1609 18002
subst 17983 17984 17957 17999 18003
addS 21 0
law 18005
subst 17980 17981 17957 18004 18006
intro 18007
gen 18008
mp 17960 17978 18009
gen 18010
gen 18011
mp 27 17955 18012
intro 18013
= 16662 13982
imp 17 18015
all 18016
= 2 5
ind 17
= 0 2114
refl 5
law 18021
subst 18020 5 0 2811 18022
subst 17412 0 5 18023 2835
mp 18018 18019 18024
= 17599 0
s 16
= 0 13985
spec 14 0 1609
spec 13 8 18029
subst 18028 13982 18027 18030 14029
= 17599 196
refl 12
law 18033
subst 18032 11 16 1609 18034
subst 18026 18027 13982 18031 18035
subst 16677 12 13982 18036 17648
intro 18037
gen 18038
mp 18017 18025 18039
gen 18040
mp 19 18014 18041
intro 18042
+ 9 196
s 16662
= 18044 18045
imp 13 18046
all 18047
+ 196 1
= 18049 2831
ind 13
+ 9 1
= 18052 0
subst 16616 0 2 17971 16638
add0 196
law 18055
subst 18053 196 2831 18054 18056
mp 18050 18051 18057
+ 171 9
= 18059 0
s 10
s 13988
= 18062 0
s 12
s 17599
= 18065 196
refl 18064
law 18067
subst 18066 12 16662 17991 18068
= 18062 196
refl 18061
law 18071
subst 18070 10 12 1609 18072
subst 18063 18064 18045 18069 18073
addS 9 0
law 18075
subst 18060 18061 18045 18074 18076
intro 18077
gen 18078
mp 18048 18058 18079
gen 18080
mp 15 18043 18081
intro 18082
+ 1 196
= 18084 196
imp 6 18085
all 18086
ind 6
mp 1694 18088 2128
+ 1 9
= 18090 0
s 5
s 2114
= 18093 196
refl 18092
law 18095
subst 18094 5 0 1609 18096
addS 1 0
law 18098
subst 18091 18092 196 18097 18099
intro 18100
gen 18101
mp 18087 18089 18102
mp 7 18083 18103
intro 18104
gen 2835
mp 4 18105 18106"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 8 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n2 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n3) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n0 + n7) = (n6 * n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n4) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n0 + n7) = (n6 * n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, ((n1 + n3) = n2)) → (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n2 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n3) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (∃ n7 : Nat, ((n0 + n7) = (n6 * n2)))))))))))) → ((((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n4) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (∃ n7 : Nat, ((n0 + n7) = (n6 * n1)))))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))))) :=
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
