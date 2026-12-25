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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
s 1
s 5
v n3
* 6 7
s 8
+ 9 0
= 10 7
imp 11 3
all 12
imp 13 3
v n1
= 15 1
imp 14 16
+ 7 0
= 18 8
imp 19 3
all 20
imp 21 3
v n6
+ 23 7
* 6 23
= 24 25
+ 6 0
* 5 15
s 28
= 27 29
imp 30 3
all 31
imp 32 3
v n2
* 0 29
+ 35 5
= 34 36
imp 37 3
all 38
imp 39 3
imp 40 3
imp 33 41
imp 42 3
s 34
+ 44 0
v n11
* 6 46
= 45 47
imp 48 3
all 49
imp 50 3
s 15
+ 52 0
* 44 7
s 54
= 53 55
imp 56 3
all 57
imp 58 3
v n4
* 0 55
+ 61 15
= 60 62
imp 63 3
all 64
imp 65 3
imp 66 3
imp 59 67
imp 68 3
* 44 15
s 70
+ 71 0
s 44
* 73 7
s 74
= 72 75
imp 76 3
all 77
imp 78 3
* 0 75
+ 80 70
= 60 81
imp 82 3
all 83
imp 84 3
imp 85 3
imp 79 86
imp 87 3
imp 69 88
imp 51 89
all 90
all 91
v n5
s 93
+ 94 0
v n9
* 6 96
s 97
* 98 15
s 99
= 95 100
imp 101 3
all 102
imp 103 3
* 0 100
+ 105 93
= 34 106
imp 107 3
all 108
imp 109 3
imp 110 3
imp 104 111
imp 112 3
imp 113 3
imp 92 114
imp 115 3
imp 116 3
imp 43 117
imp 118 3
imp 119 3
all 120
imp 121 3
imp 122 3
all 123
imp 124 3
= 45 46
imp 126 3
all 127
imp 128 3
imp 129 89
all 130
all 131
s 60
+ 133 0
s 96
* 135 15
s 136
= 134 137
imp 138 3
all 139
imp 140 3
* 0 137
+ 142 60
= 34 143
imp 144 3
all 145
imp 146 3
imp 147 3
imp 141 148
imp 149 3
imp 150 3
imp 132 151
imp 152 3
imp 153 3
imp 43 154
imp 155 3
imp 156 3
all 157
imp 158 3
imp 159 3
all 160
imp 161 3
v n8
= 45 163
imp 164 3
all 165
imp 166 3
imp 167 89
all 168
all 169
s 7
+ 171 0
s 23
* 173 15
s 174
= 172 175
imp 176 3
all 177
imp 178 3
* 0 175
+ 180 7
= 34 181
imp 182 3
all 183
imp 184 3
imp 185 3
imp 179 186
imp 187 3
imp 188 3
imp 170 189
imp 190 3
imp 191 3
imp 43 192
imp 193 3
imp 194 3
all 195
imp 196 3
imp 197 3
all 198
imp 199 3
* 15 0
* 201 93
= 202 34
imp 203 3
imp 200 204
imp 205 3
imp 206 3
imp 162 207
imp 208 3
imp 209 3
imp 125 210
imp 211 3
imp 212 3
imp 26 213
imp 214 3
imp 215 3
all 216
imp 217 3
imp 218 3
all 219
imp 220 3
imp 221 3
all 222
imp 223 3
imp 224 3
all 225
imp 226 3
imp 22 227
imp 228 3
imp 17 229
imp 230 3
v n7
= 45 232
imp 233 3
all 234
imp 235 3
s 6
s 237
* 15 238
s 239
+ 240 0
= 241 75
imp 242 3
all 243
imp 244 3
+ 80 239
= 60 246
imp 247 3
all 248
imp 249 3
imp 250 3
imp 245 251
imp 252 3
imp 69 253
imp 236 254
all 255
all 256
* 94 15
s 258
= 172 259
imp 260 3
all 261
imp 262 3
* 0 259
+ 264 7
= 34 265
imp 266 3
all 267
imp 268 3
imp 269 3
imp 263 270
imp 271 3
imp 272 3
imp 257 273
imp 274 3
imp 275 3
imp 43 276
imp 277 3
imp 278 3
all 279
imp 280 3
imp 281 3
all 282
imp 283 3
= 45 15
imp 285 3
all 286
imp 287 3
imp 284 288
imp 231 289
all 290
all 291
imp 4 292
all 293"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
s 51
+ 238 1
* 51 5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 51
= 17 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
= 169 0
imp 255 89
all 256
imp 257 89
* 168 112
s 259
= 7 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 5
= 127 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
v n5
* 5 274
s 275
+ 276 1
s 168
* 278 112
s 279
= 277 280
imp 281 89
all 282
imp 283 89
* 1 280
+ 285 275
= 127 286
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
imp 273 293
imp 258 294
all 295
all 296
imp 254 89
imp 297 298
imp 299 89
imp 300 89
imp 254 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 306 89
all 307
imp 308 89
all 309
= 231 6
imp 311 89
all 312
imp 313 89
all 314
= 231 17
imp 316 89
all 317
imp 318 89
= 231 69
imp 320 89
all 321
imp 322 89
imp 235 323
imp 319 324
all 325
all 326
* 112 1
= 328 17
imp 329 89
all 330
imp 331 89
= 328 69
imp 333 89
all 334
imp 335 89
imp 332 336
all 337
all 338
all 339
imp 173 108
all 341
all 342
= 25 69
imp 344 89
all 345
imp 346 89
imp 235 347
all 348
all 349
= 8 112
imp 351 89
all 352
imp 353 89
= 59 17
imp 355 89
all 356
imp 357 89
imp 354 358
imp 235 359
all 360
imp 121 89
imp 361 362
imp 363 89
imp 364 89
imp 235 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
s 112
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 17
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
imp 386 89
all 387
imp 388 89
all 389
all 390
* 260 1
+ 392 5
= 393 127
imp 394 89
all 395
imp 396 89
imp 397 89
imp 264 398
imp 399 89
imp 400 273
all 401
all 402
all 403
all 404
imp 273 89
all 406
imp 407 89
all 408
all 409
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 235 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 231 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 274
imp 437 89
all 438
imp 439 89
imp 436 440
imp 235 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 274
s 452
* 453 5
* 373 274
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 235 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 373 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 319 512
all 513
all 514
s 378
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 373
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 274 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 274 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 231 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 354 569
imp 235 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 274
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 354 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 273 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 274
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 274
* 633 1
+ 643 17
= 644 274
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 373
imp 655 89
all 656
imp 657 89
+ 378 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 379 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 377 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 273 400
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 274 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 361 730
imp 235 731
all 732
all 733
all 734
all 735
+ 373 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 273
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 274 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 280
imp 833 89
all 834
imp 835 89
+ 285 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 273 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 254 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 274
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 254 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
* 168 5
s 909
+ 910 1
= 911 280
imp 912 89
all 913
imp 914 89
+ 285 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 273 923
imp 258 924
all 925
all 926
imp 927 298
imp 928 89
imp 929 89
imp 254 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 755 924
all 939
all 940
imp 941 849
imp 942 89
imp 943 89
imp 254 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 865 924
all 953
all 954
* 633 112
s 956
+ 957 1
= 958 874
imp 959 89
all 960
imp 961 89
+ 879 956
= 17 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 962 968
imp 969 89
imp 970 89
imp 955 971
imp 972 89
imp 973 89
imp 254 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 952 982
all 983
all 984
imp 952 89
all 986
imp 987 89
all 988
= 0 0
imp 186 990
+ 127 112
= 992 274
v n10
= 169 994
imp 995 89
all 996
imp 997 89
imp 998 924
all 999
all 1000
+ 635 1
s 762
* 1003 5
s 1004
= 1002 1005
imp 1006 89
all 1007
imp 1008 89
* 1 1005
+ 1010 274
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1009 1016
imp 1017 89
imp 1018 89
imp 1001 1019
imp 1020 89
imp 1021 89
imp 254 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
= 169 795
imp 1031 89
all 1032
imp 1033 89
imp 1034 924
all 1035
all 1036
s 591
* 1038 5
s 1039
= 634 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 127
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
imp 1053 89
imp 1037 1054
imp 1055 89
imp 1056 89
imp 254 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
= 169 762
imp 1066 89
all 1067
imp 1068 89
imp 1069 924
all 1070
all 1071
* 861 5
s 1073
= 737 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 112
= 17 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1087 89
imp 1072 1088
imp 1089 89
imp 1090 89
imp 254 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
* 59 0
= 1100 17
imp 1101 89
imp 1099 1102
imp 1103 89
imp 1104 89
imp 1065 1105
imp 1106 89
imp 1107 89
imp 1030 1108
imp 1109 89
imp 1110 89
imp 993 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 204 1125
imp 1126 89
imp 991 1127
imp 1128 89
imp 186 1129
all 1130
all 1131
+ 274 112
= 1133 584
v n11
= 169 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 924
all 1140
all 1141
s 795
* 1143 5
s 1144
= 1002 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 274
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 89
imp 1142 1159
imp 1160 89
imp 1161 89
imp 254 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
= 634 1005
imp 1171 89
all 1172
imp 1173 89
+ 1010 127
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1174 1180
imp 1181 89
imp 1182 89
imp 1001 1183
imp 1184 89
imp 1185 89
imp 254 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
* 59 127
= 1195 17
+ 1038 1
= 1197 584
imp 1198 89
all 1199
imp 1200 89
= 127 0
imp 1201 1202
+ 584 1
= 1204 591
imp 1205 89
all 1206
imp 1207 89
+ 795 112
= 1209 994
v n15
= 169 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 924
all 1216
all 1217
v n13
s 1219
* 1220 5
s 1221
= 1002 1222
imp 1223 89
all 1224
imp 1225 89
* 1 1222
+ 1227 274
= 17 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
imp 1226 1233
imp 1234 89
imp 1235 89
imp 1218 1236
imp 1237 89
imp 1238 89
imp 254 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
v n14
= 169 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 924
all 1253
all 1254
v n12
s 1256
* 1257 5
s 1258
= 634 1259
imp 1260 89
all 1261
imp 1262 89
* 1 1259
+ 1264 127
= 17 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 1255 1273
imp 1274 89
imp 1275 89
imp 254 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
* 59 762
= 1285 17
imp 1286 89
imp 1099 1287
imp 1288 89
imp 1289 89
imp 1284 1290
imp 1291 89
imp 1292 89
imp 1247 1293
imp 1294 89
imp 1295 89
imp 1210 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1208 1310
imp 1311 89
imp 1203 1312
imp 1313 89
imp 1196 1314
imp 1099 1315
imp 1194 1316
imp 1170 1317
imp 1134 1318
all 1319
all 1320
all 1321
all 1322
all 1323
all 1324
all 1325
= 7 0
imp 1327 89
all 1328
imp 1329 89
= 51 0
imp 1330 1331
+ 0 112
= 1333 127
= 1002 1040
imp 1335 89
all 1336
imp 1337 89
+ 1045 274
= 17 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1338 1344
imp 1345 89
imp 1346 89
imp 1037 1347
imp 1348 89
imp 1349 89
imp 254 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
= 634 241
imp 1359 89
all 1360
imp 1361 89
+ 246 127
= 17 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1362 1368
imp 1369 89
imp 1370 89
imp 927 1371
imp 1372 89
imp 1373 89
imp 254 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
* 59 51
= 1383 17
imp 1384 89
imp 1099 1385
imp 1386 89
imp 1387 89
imp 1382 1388
imp 1389 89
imp 1390 89
imp 1358 1391
imp 1392 89
imp 1393 89
imp 1334 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 97 1408
imp 1409 89
imp 1332 1410
imp 1411 89
all 1412
imp 186 89
imp 1414 204
all 1415
all 1416
= 737 241
imp 1418 89
all 1419
imp 1420 89
+ 246 112
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
imp 1429 89
imp 927 1430
imp 1431 89
imp 1432 89
imp 254 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
= 1 51
imp 1441 1442
all 1443
= 737 874
imp 1445 89
all 1446
imp 1447 89
+ 879 112
= 17 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1448 1454
imp 1455 89
imp 1456 89
imp 955 1457
imp 1458 89
imp 1459 89
imp 254 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
= 169 591
imp 1469 89
all 1470
imp 1471 89
imp 1472 924
all 1473
all 1474
* 635 5
s 1476
= 737 1477
imp 1478 89
all 1479
imp 1480 89
* 1 1477
+ 1482 112
= 17 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1481 1488
imp 1489 89
imp 1490 89
imp 1475 1491
imp 1492 89
imp 1493 89
imp 254 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
* 168 1
= 5 1503
imp 1504 89
imp 1502 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1468 1510
all 1511
all 1512
= 634 1477
imp 1514 89
all 1515
imp 1516 89
+ 1482 127
= 17 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1517 1523
imp 1524 89
imp 1525 89
imp 1475 1526
imp 1527 89
imp 1528 89
imp 254 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1502 104
imp 1537 1538
all 1539
all 1540
all 1541
imp 1099 1196
imp 1194 1543
imp 1170 1544
imp 1134 1545
imp 1314 1546
all 1547
all 1548
all 1549
all 1550
all 1551
all 1552
all 1553
+ 373 17
= 1555 127
= 1002 127
imp 1557 89
all 1558
imp 1559 89
= 5 0
imp 1560 1561
= 128 274
imp 1563 89
all 1564
imp 1565 89
+ 591 112
= 1567 762
= 169 1219
imp 1569 89
all 1570
imp 1571 89
imp 1572 924
all 1573
all 1574
s 1135
* 1576 5
s 1577
= 1002 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 274
= 17 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
imp 1591 89
imp 1575 1592
imp 1593 89
imp 1594 89
imp 254 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
= 169 1256
imp 1604 89
all 1605
imp 1606 89
imp 1607 924
all 1608
all 1609
s 994
* 1611 5
s 1612
= 634 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 127
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
imp 1626 89
imp 1610 1627
imp 1628 89
imp 1629 89
imp 254 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
* 59 274
= 1639 17
imp 1640 89
imp 1099 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 1646 89
imp 1603 1647
imp 1648 89
imp 1649 89
imp 1568 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1566 1664
imp 1665 89
imp 1562 1666
imp 1667 89
= 1002 633
imp 1669 89
all 1670
imp 1671 89
imp 1672 191
= 634 274
imp 1674 89
all 1675
imp 1676 89
+ 1038 112
= 1678 762
= 169 1257
imp 1680 89
all 1681
imp 1682 89
imp 1683 924
all 1684
all 1685
s 1611
* 1687 5
s 1688
= 634 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 127
= 17 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
imp 1702 89
imp 1686 1703
imp 1704 89
imp 1705 89
imp 254 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1196 89
imp 1099 1715
imp 1716 89
imp 1717 89
imp 1714 1718
imp 1719 89
imp 1720 89
imp 1603 1721
imp 1722 89
imp 1723 89
imp 1679 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1677 1738
imp 1739 89
imp 1673 1740
imp 1741 89
s 635
+ 1743 1
= 1744 633
imp 1745 89
all 1746
imp 1747 89
imp 1748 216
= 1678 1003
= 169 1220
imp 1751 89
all 1752
imp 1753 89
imp 1754 924
all 1755
all 1756
s 1576
* 1758 5
s 1759
= 1002 1760
imp 1761 89
all 1762
imp 1763 89
* 1 1760
+ 1765 274
= 17 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
imp 1773 89
imp 1757 1774
imp 1775 89
imp 1776 89
imp 254 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
+ 274 127
* 59 1786
= 1787 17
imp 1788 89
imp 1099 1789
imp 1790 89
imp 1791 89
imp 1714 1792
imp 1793 89
imp 1794 89
imp 1785 1795
imp 1796 89
imp 1797 89
imp 1750 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 639 1812
imp 1813 89
imp 1749 1814
imp 1815 89
imp 1742 1816
imp 1668 1817
imp 1556 1818
all 1819
all 1820
all 1821
all 1822
all 1823
imp 952 235
all 1825
all 1826
= 737 17
imp 1828 89
all 1829
imp 1830 89
imp 1831 191
imp 1194 1718
imp 1833 89
imp 1834 89
imp 1170 1835
imp 1836 89
imp 1837 89
imp 1134 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 447 1852
imp 1853 89
imp 1832 1854
imp 1855 89
imp 1856 191
imp 1831 1857
all 1858
all 1859
all 1860
= 634 112
imp 1862 89
all 1863
imp 1864 89
imp 1865 1561
= 113 127
imp 1867 89
all 1868
imp 1869 89
+ 584 112
= 1871 591
= 1002 1613
imp 1873 89
all 1874
imp 1875 89
+ 1618 274
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1610 1885
imp 1886 89
imp 1887 89
imp 254 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
= 634 1145
imp 1897 89
all 1898
imp 1899 89
+ 1150 127
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1900 1906
imp 1907 89
imp 1908 89
imp 1142 1909
imp 1910 89
imp 1911 89
imp 254 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 1644
imp 1921 89
imp 1922 89
imp 1896 1923
imp 1924 89
imp 1925 89
imp 1872 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1870 1940
imp 1941 89
imp 1866 1942
imp 1943 89
imp 1865 191
imp 1920 1718
imp 1946 89
imp 1947 89
imp 1896 1948
imp 1949 89
imp 1950 89
imp 1872 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1870 1965
imp 1966 89
imp 1945 1967
imp 1968 89
imp 1969 104
imp 1944 1970
all 1971
all 1972
all 1973
all 1974
imp 180 1331
= 992 127
imp 1065 1388
imp 1978 89
imp 1979 89
imp 1358 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 92 1997
imp 1998 89
imp 1976 1999
imp 2000 89
all 2001
= 634 373
imp 2003 89
all 2004
imp 2005 89
imp 2006 191
= 737 127
imp 2008 89
all 2009
imp 2010 89
+ 861 112
= 2012 591
= 169 1576
imp 2014 89
all 2015
imp 2016 89
imp 2017 924
all 2018
all 2019
s 1143
* 2021 5
s 2022
= 634 2023
imp 2024 89
all 2025
imp 2026 89
* 1 2023
+ 2028 127
= 17 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
imp 2036 89
imp 2020 2037
imp 2038 89
imp 2039 89
imp 254 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 1718
imp 2049 89
imp 2050 89
imp 1896 2051
imp 2052 89
imp 2053 89
imp 2013 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2011 2068
imp 2069 89
imp 2007 2070
imp 2071 89
+ 872 1
= 2073 373
imp 2074 89
all 2075
imp 2076 89
imp 2077 216
= 737 633
imp 2079 89
all 2080
imp 2081 89
= 2012 1038
= 1002 1689
imp 2084 89
all 2085
imp 2086 89
+ 1694 274
= 17 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2087 2093
imp 2094 89
imp 2095 89
imp 1686 2096
imp 2097 89
imp 2098 89
imp 254 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2048 1792
imp 2108 89
imp 2109 89
imp 2107 2110
imp 2111 89
imp 2112 89
imp 2083 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2082 2127
imp 2128 89
imp 2078 2129
imp 2130 89
imp 2072 2131
imp 1944 2132
all 2133
all 2134
all 2135
all 2136
imp 1856 89
all 2138
imp 2139 89
all 2140
all 2141
= 634 1074
imp 2143 89
all 2144
imp 2145 89
+ 1079 127
= 17 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2146 2152
imp 2153 89
imp 2154 89
imp 1072 2155
imp 2156 89
imp 2157 89
imp 254 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 1560 191
imp 1638 1718
imp 2168 89
imp 2169 89
imp 1603 2170
imp 2171 89
imp 2172 89
imp 1568 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 1566 2187
imp 2188 89
imp 2167 2189
imp 2190 89
= 17 59
imp 2192 89
imp 2191 2193
imp 2194 89
imp 2195 89
imp 2166 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
all 2207
all 2208
imp 1201 191
imp 1284 1718
imp 2211 89
imp 2212 89
imp 1247 2213
imp 2214 89
imp 2215 89
imp 1210 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 1208 2230
imp 2231 89
imp 2210 2232
imp 2233 89
= 127 59
imp 2235 89
imp 2234 2236
imp 2237 89
imp 2238 89
imp 1194 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2191 2192
imp 2166 2248
imp 2247 2249
all 2250
all 2251
all 2252
all 2253
all 2254
+ 861 1
= 2256 274
imp 2257 89
all 2258
imp 2259 89
imp 2260 191
+ 274 1
= 2262 584
imp 2263 89
all 2264
imp 2265 89
+ 762 112
= 2267 795
= 1002 1259
imp 2269 89
all 2270
imp 2271 89
+ 1264 274
= 17 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2272 2278
imp 2279 89
imp 2280 89
imp 1255 2281
imp 2282 89
imp 2283 89
imp 254 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
= 634 1578
imp 2293 89
all 2294
imp 2295 89
+ 1583 127
= 17 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2296 2302
imp 2303 89
imp 2304 89
imp 1575 2305
imp 2306 89
imp 2307 89
imp 254 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 1718
imp 2317 89
imp 2318 89
imp 2292 2319
imp 2320 89
imp 2321 89
imp 2268 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2266 2336
imp 2337 89
imp 2261 2338
imp 2339 89
imp 2340 2193
imp 2341 89
imp 2342 89
imp 1065 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 108
imp 1944 2352
all 2353
all 2354
all 2355
all 2356
= 634 0
imp 2358 89
all 2359
imp 2360 89
imp 2361 191
= 2 127
imp 2363 89
all 2364
imp 2365 89
= 1333 591
imp 1382 1718
imp 2368 89
imp 2369 89
imp 1896 2370
imp 2371 89
imp 2372 89
imp 2367 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2366 2387
imp 2388 89
imp 2362 2389
imp 2390 89
imp 2391 2193
imp 2392 89
imp 2393 89
imp 1382 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 1442
all 2403
all 2404
* 5 584
s 2406
+ 2407 1
= 2408 280
imp 2409 89
all 2410
imp 2411 89
+ 285 2406
= 127 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2412 2418
imp 2419 89
imp 273 2420
imp 258 2421
all 2422
all 2423
imp 2424 1430
imp 2425 89
imp 2426 89
imp 254 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 1442
all 2436
all 2437
imp 447 201
imp 117 191
imp 2440 89
imp 2439 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
all 2446
all 2447
imp 2077 191
imp 2107 2051
imp 2450 89
imp 2451 89
imp 2083 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2082 2466
imp 2467 89
imp 2449 2468
imp 2469 89
* 373 5
* 1 168
= 2471 2472
imp 2470 2473
imp 1944 2474
all 2475
all 2476
all 2477
all 2478
= 17 0
imp 1560 2480
* 59 584
= 2482 17
imp 2483 89
imp 1099 2484
imp 2485 89
imp 2486 89
imp 1638 2487
imp 2488 89
imp 2489 89
imp 1603 2490
imp 2491 89
imp 2492 89
imp 1568 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 1566 2507
imp 2508 89
imp 2481 2509
imp 2510 89
imp 1672 1561
imp 1714 1644
imp 2513 89
imp 2514 89
imp 1603 2515
imp 2516 89
imp 2517 89
imp 1679 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 1677 2532
imp 2533 89
imp 2512 2534
imp 2535 89
imp 1566 1867
= 2262 127
imp 2538 89
all 2539
imp 2540 89
imp 2541 191
imp 2542 89
imp 2537 2543
imp 2544 89
* 5 373
= 2546 70
imp 2545 2547
imp 2536 2548
imp 2511 2549
all 2550
all 2551
all 2552
all 2553
all 2554
+ 994 51
= 169 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 924
all 2561
all 2562
+ 762 51
s 2564
* 2565 5
s 2566
= 634 2567
imp 2568 89
all 2569
imp 2570 89
* 1 2567
+ 2572 127
= 17 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2571 2578
imp 2579 89
imp 2580 89
imp 2563 2581
imp 2582 89
imp 2583 89
imp 254 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
+ 584 51
= 1197 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 191
+ 2593 1
= 2599 591
imp 2600 89
all 2601
imp 2602 89
+ 795 51
+ 2604 112
= 2605 994
+ 1248 51
= 169 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 924
all 2612
all 2613
+ 1256 51
s 2615
* 2616 5
s 2617
= 634 2618
imp 2619 89
all 2620
imp 2621 89
* 1 2618
+ 2623 127
= 17 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2622 2629
imp 2630 89
imp 2631 89
imp 2614 2632
imp 2633 89
imp 2634 89
imp 254 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 1718
imp 2644 89
imp 2645 89
imp 1247 2646
imp 2647 89
imp 2648 89
imp 2606 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2603 2663
imp 2664 89
imp 2598 2665
imp 2666 89
imp 2667 2236
imp 2668 89
imp 2669 89
imp 2592 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
= 135 127
imp 1566 2679
imp 2541 1561
imp 2681 89
imp 2680 2682
imp 2683 89
imp 2234 2193
imp 2685 89
imp 2686 89
imp 1194 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 2192
imp 2684 2696
imp 2678 2697
all 2698
all 2699
all 2700
all 2701
all 2702
imp 2443 354
all 2704
all 2705
all 2706
imp 868 1457
imp 2708 89
imp 2709 89
imp 254 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
* 5 762
s 2719
+ 2720 1
= 2721 280
imp 2722 89
all 2723
imp 2724 89
+ 285 2719
= 127 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2725 2731
imp 2732 89
imp 273 2733
imp 1472 2734
all 2735
all 2736
imp 2737 1491
imp 2738 89
imp 2739 89
imp 254 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
* 1 112
= 5 2749
imp 2750 89
imp 2748 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2718 2756
all 2757
all 2758
all 2759
imp 2737 1526
imp 2761 89
imp 2762 89
imp 254 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2748 104
imp 2771 2772
all 2773
all 2774
all 2775
all 2776
= 169 1038
imp 2778 89
all 2779
imp 2780 89
imp 2781 2734
all 2782
all 2783
* 1743 5
s 2785
= 737 2786
imp 2787 89
all 2788
imp 2789 89
* 1 2786
+ 2791 112
= 17 2792
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 2790 2797
imp 2798 89
imp 2799 89
imp 2784 2800
imp 2801 89
imp 2802 89
imp 254 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
* 5 112
= 1 2812
imp 2811 2813
imp 2771 2814
all 2815
all 2816
all 2817
all 2818
= 112 59
imp 2820 89
imp 2340 2821
imp 2822 89
imp 2823 89
imp 1065 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2748 108
imp 2832 2833
all 2834
all 2835
all 2836
all 2837
imp 1944 2833
all 2839
all 2840
all 2841
all 2842
* 5 51
s 2844
+ 2845 1
= 2846 280
imp 2847 89
all 2848
imp 2849 89
+ 285 2844
= 127 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2850 2856
imp 2857 89
imp 273 2858
imp 583 2859
all 2860
all 2861
s 2471
= 239 2863
imp 2864 89
all 2865
imp 2866 89
* 1 2863
+ 2868 51
= 17 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2867 2874
imp 2875 89
imp 2876 89
imp 2862 2877
imp 2878 89
imp 2879 89
imp 254 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
all 2888
imp 1748 2480
imp 1714 2487
imp 2891 89
imp 2892 89
imp 1785 2893
imp 2894 89
imp 2895 89
imp 1750 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 639 2910
imp 2911 89
imp 2890 2912
imp 2913 89
= 17 8
imp 1742 2915
imp 1668 2916
imp 2914 2917
all 2918
all 2919
all 2920
all 2921
all 2922
imp 860 235
all 2924
all 2925
imp 235 2926
all 2927
= 2073 112
imp 2929 89
all 2930
imp 2931 89
imp 2932 1561
= 113 633
imp 2934 89
all 2935
imp 2936 89
= 1871 1038
imp 2107 1923
imp 2939 89
imp 2940 89
imp 2938 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2937 2955
imp 2956 89
imp 2933 2957
imp 2958 89
* 5 238
s 2960
+ 2961 1
= 2962 280
imp 2963 89
all 2964
imp 2965 89
+ 285 2960
= 127 2967
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2966 2972
imp 2973 89
imp 273 2974
imp 1069 2975
all 2976
all 2977
imp 2978 1088
imp 2979 89
imp 2980 89
imp 254 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 108
imp 2959 2990
all 2991
all 2992
all 2993
all 2994
s 146
+ 2996 1
= 2997 148
imp 2998 89
all 2999
imp 3000 89
imp 108 3001
imp 319 3002
imp 1865 3003
all 3004
all 3005
all 3006
all 3007
= 70 5
imp 3009 89
all 3010
imp 3011 89
imp 192 108
imp 3012 3013
all 3014
all 3015
* 5 795
s 3017
+ 3018 1
= 3019 280
imp 3020 89
all 3021
imp 3022 89
+ 285 3017
= 127 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3023 3029
imp 3030 89
imp 273 3031
imp 755 3032
all 3033
all 3034
imp 3035 849
imp 3036 89
imp 3037 89
imp 254 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
+ 762 584
= 169 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 3032
all 3052
all 3053
* 274 112
s 3055
+ 3056 1
+ 584 127
s 3058
* 3059 5
s 3060
= 3057 3061
imp 3062 89
all 3063
imp 3064 89
* 1 3061
+ 3066 3055
= 17 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3065 3072
imp 3073 89
imp 3074 89
imp 3054 3075
imp 3076 89
imp 3077 89
imp 254 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3046 3086
all 3087
all 3088
imp 860 3089
all 3090
all 3091
all 3092
imp 1069 3032
all 3094
all 3095
imp 3096 2155
imp 3097 89
imp 3098 89
imp 254 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 1472 3032
all 3108
all 3109
imp 3110 1491
imp 3111 89
imp 3112 89
imp 254 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 3012
imp 3107 3122
imp 132 3123
all 3124
all 3125
all 3126
all 3127
all 3128
= 231 274
imp 3130 89
all 3131
imp 3132 89
imp 3121 108
imp 3107 3134
imp 132 3135
imp 3133 3136
all 3137
all 3138
all 3139
all 3140
all 3141
= 239 274
imp 3143 89
all 3144
imp 3145 89
imp 3121 186
imp 3107 3147
imp 1865 3148
imp 3146 3149
all 3150
all 3151
all 3152
all 3153
all 3154
imp 2989 186
imp 1944 3156
all 3157
all 3158
imp 319 3159
all 3160
all 3161
* 762 584
= 169 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 3032
all 3168
all 3169
* 584 127
s 3171
* 3172 5
s 3173
= 737 3174
imp 3175 89
all 3176
imp 3177 89
* 1 3174
+ 3179 112
= 17 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3178 3185
imp 3186 89
imp 3187 89
imp 3170 3188
imp 3189 89
imp 3190 89
imp 254 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 860 3199
all 3200
all 3201
imp 860 3202
all 3203
all 3204
all 3205
= 169 51
imp 3207 89
all 3208
imp 3209 89
imp 3210 294
all 3211
all 3212
* 238 5
s 3214
= 737 3215
imp 3216 89
all 3217
imp 3218 89
* 1 3215
+ 3220 112
= 17 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 3219 3226
imp 3227 89
imp 3228 89
imp 3213 3229
imp 3230 89
imp 3231 89
imp 254 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
all 3240
= 169 238
imp 3242 89
all 3243
imp 3244 89
imp 3245 294
all 3246
all 3247
* 112 112
s 3249
+ 3250 1
s 238
* 3252 5
s 3253
= 3251 3254
imp 3255 89
all 3256
imp 3257 89
* 1 3254
+ 3259 3249
= 17 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 3258 3265
imp 3266 89
imp 3267 89
imp 3248 3268
imp 3269 89
imp 3270 89
imp 254 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
all 3279
* 238 591
= 169 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 2975
all 3286
all 3287
* 238 274
s 3289
* 3290 5
s 3291
= 737 3292
imp 3293 89
all 3294
imp 3295 89
* 1 3292
+ 3297 112
= 17 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3296 3303
imp 3304 89
imp 3305 89
imp 3288 3306
imp 3307 89
imp 3308 89
imp 254 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
* 238 112
s 3318
+ 3319 1
= 3320 112
imp 3321 89
all 3322
imp 3323 89
imp 3324 1561
= 113 3318
imp 3326 89
all 3327
imp 3328 89
* 238 584
= 1871 3330
* 238 1135
= 169 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 924
all 3337
all 3338
* 238 795
s 3340
* 3341 5
s 3342
= 1002 3343
imp 3344 89
all 3345
imp 3346 89
* 1 3343
+ 3348 274
= 17 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3347 3354
imp 3355 89
imp 3356 89
imp 3339 3357
imp 3358 89
imp 3359 89
imp 254 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 1923
imp 3369 89
imp 3370 89
imp 3331 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3329 3385
imp 3386 89
imp 3325 3387
imp 3388 89
* 238 127
s 3390
+ 3391 1
= 3392 127
imp 3393 89
all 3394
imp 3395 89
imp 3396 2480
= 128 3390
imp 3398 89
all 3399
imp 3400 89
= 1567 3281
* 238 1256
= 169 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 924
all 3408
all 3409
* 238 994
s 3411
* 3412 5
s 3413
= 1002 3414
imp 3415 89
all 3416
imp 3417 89
* 1 3414
+ 3419 274
= 17 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3418 3425
imp 3426 89
imp 3427 89
imp 3410 3428
imp 3429 89
imp 3430 89
imp 254 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 2490
imp 3440 89
imp 3441 89
imp 3402 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3401 3456
imp 3457 89
imp 3397 3458
imp 3459 89
* 238 762
= 169 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 2975
all 3466
all 3467
s 3330
* 3469 5
s 3470
= 737 3471
imp 3472 89
all 3473
imp 3474 89
* 1 3471
+ 3476 112
= 17 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3475 3482
imp 3483 89
imp 3484 89
imp 3468 3485
imp 3486 89
imp 3487 89
imp 254 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
= 737 5
imp 3497 89
all 3498
imp 3499 89
imp 3496 3500
imp 3460 3501
+ 3290 1
= 3503 274
imp 3504 89
all 3505
imp 3506 89
imp 3507 1561
= 2262 3289
imp 3509 89
all 3510
imp 3511 89
= 2267 3461
* 238 1219
= 169 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 924
all 3519
all 3520
s 3332
* 3522 5
s 3523
= 1002 3524
imp 3525 89
all 3526
imp 3527 89
* 1 3524
+ 3529 274
= 17 3530
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 3528 3535
imp 3536 89
imp 3537 89
imp 3521 3538
imp 3539 89
imp 3540 89
imp 254 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 2316 1644
imp 3550 89
imp 3551 89
imp 3549 3552
imp 3553 89
imp 3554 89
imp 3513 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3512 3569
imp 3570 89
imp 3508 3571
imp 3572 89
= 169 3340
imp 3574 89
all 3575
imp 3576 89
imp 3577 2975
all 3578
all 3579
s 3281
* 3581 5
s 3582
= 737 3583
imp 3584 89
all 3585
imp 3586 89
* 1 3583
+ 3588 112
= 17 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 3587 3594
imp 3595 89
imp 3596 89
imp 3580 3597
imp 3598 89
imp 3599 89
imp 254 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 186
imp 3573 3609
all 3610
= 231 3318
imp 3612 89
all 3613
imp 3614 89
= 231 3390
imp 3616 89
all 3617
imp 3618 89
+ 3469 1
= 3620 112
imp 3621 89
all 3622
imp 3623 89
imp 3624 1561
= 113 3330
imp 3626 89
all 3627
imp 3628 89
= 1871 3340
* 238 1248
= 169 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 924
all 3636
all 3637
s 3403
* 3639 5
s 3640
= 1002 3641
imp 3642 89
all 3643
imp 3644 89
* 1 3641
+ 3646 274
= 17 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3645 3652
imp 3653 89
imp 3654 89
imp 3638 3655
imp 3656 89
imp 3657 89
imp 254 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 1923
imp 3667 89
imp 3668 89
imp 3630 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3629 3683
imp 3684 89
imp 3625 3685
imp 3686 89
= 169 3411
imp 3688 89
all 3689
imp 3690 89
imp 3691 2975
all 3692
all 3693
s 3461
* 3695 5
s 3696
= 737 3697
imp 3698 89
all 3699
imp 3700 89
* 1 3697
+ 3702 112
= 17 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3701 3708
imp 3709 89
imp 3710 89
imp 3694 3711
imp 3712 89
imp 3713 89
imp 254 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 186
imp 3687 3723
all 3724
all 3725
imp 3619 3726
* 238 17
hyp
spec 3161 3728 3729
spec 3727 17 3730
= 231 238
imp 3732 89
all 3733
imp 3734 89
= 231 3214
imp 3736 89
all 3737
imp 3738 89
imp 235 3739
imp 3735 3740
spec 326 238 3729
spec 3741 17 3742
spec 314 51 3729
mp 3735 3743 3744
= 0 17
imp 3746 89
= 2 112
imp 3748 89
all 3749
imp 3750 89
= 0 1
imp 3752 89
imp 3753 235
imp 97 3754
spec 210 0 3729
spec 3755 17 3756
spec 97 17 3729
mp 3751 3757 3758
refl 0
law 3760
subst 191 0 17 3729 3761
mp 2480 3729 3762
intro 3763
mp 3747 3759 3764
mp 565 3745 3765
mp 3615 3731 3766
spec 3611 5 3767
spec 3502 1 3768
mp 3389 3769 3729
s 3252
* 5 3771
s 3772
+ 3773 1
= 3774 280
imp 3775 89
all 3776
imp 3777 89
+ 285 3772
= 127 3779
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3778 3784
imp 3785 89
imp 273 3786
imp 1472 3787
all 3788
all 3789
imp 3790 1491
imp 3791 89
imp 3792 89
imp 254 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 1069 3787
all 3802
all 3803
imp 3804 1088
imp 3805 89
imp 3806 89
imp 254 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 3496
imp 755 3787
all 3817
all 3818
imp 3819 849
imp 3820 89
imp 3821 89
imp 254 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
= 169 3330
imp 3831 89
all 3832
imp 3833 89
imp 3834 2975
all 3835
all 3836
* 3391 5
s 3838
= 737 3839
imp 3840 89
all 3841
imp 3842 89
* 1 3839
+ 3844 112
= 17 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3843 3850
imp 3851 89
imp 3852 89
imp 3837 3853
imp 3854 89
imp 3855 89
imp 254 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3830 3864
all 3865
imp 3245 2975
all 3867
all 3868
s 3771
+ 3870 1
= 3871 3254
imp 3872 89
all 3873
imp 3874 89
+ 3259 3771
= 17 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3875 3881
imp 3882 89
imp 3883 89
imp 3869 3884
imp 3885 89
imp 3886 89
imp 254 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
= 737 3254
imp 3896 89
all 3897
imp 3898 89
+ 3259 112
= 17 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3899 3905
imp 3906 89
imp 3907 89
imp 3869 3908
imp 3909 89
imp 3910 89
imp 254 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 860 3864
all 3920
all 3921
imp 3919 3922
imp 755 2975
all 3924
all 3925
imp 3926 849
imp 3927 89
imp 3928 89
imp 254 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3167 2975
all 3938
all 3939
imp 3940 3188
imp 3941 89
imp 3942 89
imp 254 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 860 3951
all 3952
all 3953
imp 3937 3954
all 3955
spec 3205 238 3729
spec 3956 238 3957
spec 3923 3771 3958
* 238 238
= 3960 1
+ 51 51
+ 51 3962
+ 51 3963
= 1 3771
= 3771 1
+ 3963 51
= 3967 1
+ 3962 51
+ 51 3969
= 3970 231
+ 3962 1
+ 51 231
= 3972 3973
+ 51 5
+ 3975 1
+ 51 8
= 3976 3977
all 3978
spec 23 51 3729
spec 3979 51 3980
spec 3974 51 3981
refl 3970
law 3983
subst 3971 3969 3963 3982 3984
+ 3963 1
+ 51 3972
= 3986 3987
spec 3979 3962 3980
spec 3988 51 3989
subst 3968 3970 3964 3985 3990
s 3963
= 1 3967
+ 3963 0
s 3994
= 3995 193
add0 3963
law 3997
refl 3995
law 3999
subst 3996 3994 3963 3998 4000
addS 3963 0
law 4002
subst 3968 3995 3992 4001 4003
refl 3967
law 4005
subst 3993 3967 3992 4004 4006
= 3771 193
= 3252 1
s 3962
= 1 3969
= 3969 1
+ 3962 0
s 4013
= 4014 193
add0 3962
law 4016
refl 4014
law 4018
subst 4015 4013 3962 4017 4019
addS 3962 0
law 4021
subst 4012 4014 4010 4020 4022
refl 3969
law 4024
subst 4011 3969 4010 4023 4025
= 3252 193
= 1 3962
= 3962 1
+ 51 0
s 4030
= 4031 193
add0 51
law 4033
refl 4031
law 4035
subst 4032 4030 51 4034 4036
addS 51 0
law 4038
subst 4029 4031 238 4037 4039
refl 3962
law 4041
subst 4028 3962 238 4040 4042
refl 3252
law 4044
subst 4027 238 3962 4043 4045
subst 4009 4010 3969 4026 4046
subst 4009 3969 3963 3982 4047
refl 3771
law 4049
subst 4008 3252 3963 4048 4050
subst 3966 3992 3967 4007 4051
subst 3966 3967 3964 3991 4052
subst 3965 3771 3964 4053 4050
* 3962 3962
= 4055 1
+ 3962 3962
spec 3974 3962 3981
* 51 3962
+ 4059 4059
= 4060 1
+ 3962 4059
= 4062 3972
= 4059 1
* 51 51
+ 4065 4065
= 4066 1
+ 51 4065
= 4068 231
spec 56 51 3729
refl 4068
law 4071
subst 4069 4065 51 4070 4072
+ 1 4065
= 4066 4074
refl 4066
law 4076
subst 4075 4065 51 4070 4077
subst 4067 4068 3962 4073 4078
* 51 231
+ 4065 55
= 4080 4081
* 51 8
+ 240 55
= 4083 4084
all 4085
spec 74 51 3729
spec 4086 51 4087
spec 4082 51 4088
subst 4064 4066 3962 4079 4089
refl 4062
law 4091
subst 4063 4059 3962 4090 4092
+ 1 4059
= 4060 4094
refl 4060
law 4096
subst 4095 4059 3962 4090 4097
subst 4061 4062 4057 4093 4098
* 3962 1
+ 55 55
= 4100 4101
* 3975 1
+ 55 59
= 4103 4104
all 4105
spec 80 51 3729
spec 4106 51 4107
spec 4102 3962 4108
subst 4056 4060 4057 4099 4109
subst 4056 4057 3964 4058 4110
* 3962 238
= 4112 4100
refl 4112
law 4114
subst 4113 238 3962 4043 4115
* 1 238
= 3960 4117
refl 3960
law 4119
subst 4118 238 3962 4043 4120
subst 3961 4112 4055 4116 4121
subst 3961 4055 3964 4111 4122
subst 3961 3964 3771 4054 4123
spec 3279 238 3729
subst 3919 3960 3771 4124 4125
mp 3895 3959 4126
spec 3866 17 4127
spec 3816 1 4128
mp 3801 4129 3729
mp 3317 3770 4130
intro 4131
intro 4132
gen 4133
gen 4134
intro 4135
gen 4136
intro 4137
imp 3210 2421
all 4139
all 4140
imp 4141 3229
imp 4142 89
imp 4143 89
imp 254 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 3245 2421
all 4153
all 4154
* 112 127
s 4156
+ 4157 1
= 4158 3254
imp 4159 89
all 4160
imp 4161 89
+ 3259 4156
= 17 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4162 4168
imp 4169 89
imp 4170 89
imp 4155 4171
imp 4172 89
imp 4173 89
imp 254 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4152 4182
spec 902 1 3729
spec 901 51 4184
spec 4183 1 4185
spec 3240 1 3729
mp 3240 4186 4187
gen 4188
mp 3280 4138 4189
intro 4190
spec 56 1 3729
= 4158 3215
imp 4193 89
all 4194
imp 4195 89
+ 3220 4156
= 17 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4196 4202
imp 4203 89
imp 4204 89
imp 4141 4205
imp 4206 89
imp 4207 89
imp 254 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 2435 4216
spec 901 0 4184
spec 4217 51 4218
spec 309 1 3729
mp 309 4219 4220
subst 4152 55 1 4192 4221
gen 4222
mp 3241 4191 4223
intro 4224
* 762 861
= 169 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 3032
all 4231
all 4232
* 584 633
s 4234
* 4235 5
s 4236
= 737 4237
imp 4238 89
all 4239
imp 4240 89
* 1 4237
+ 4242 112
= 17 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4241 4248
imp 4249 89
imp 4250 89
imp 4233 4251
imp 4252 89
imp 4253 89
imp 254 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 2718 4262
all 4263
imp 3201 4264
all 4265
* 591 0
= 169 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 2734
all 4272
all 4273
* 274 0
s 4275
* 4276 5
s 4277
= 737 4278
imp 4279 89
all 4280
imp 4281 89
* 1 4278
+ 4283 112
= 17 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4282 4289
imp 4290 89
imp 4291 89
imp 4274 4292
imp 4293 89
imp 4294 89
imp 254 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 2435 4303
all 4304
ind 3201
* 762 0
= 169 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 3032
all 4312
all 4313
* 584 0
s 4315
* 4316 5
s 4317
= 737 4318
imp 4319 89
all 4320
imp 4321 89
* 1 4318
+ 4323 112
= 17 4324
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
imp 4322 4329
imp 4330 89
imp 4331 89
imp 4314 4332
imp 4333 89
imp 4334 89
imp 254 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
= 1 5
imp 258 845
all 4345
all 4346
imp 4347 1430
imp 4348 89
imp 4349 89
imp 254 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 1442
spec 2437 5 3729
spec 4359 1 4360
mp 2435 4361 3729
refl 1
law 4363
subst 4344 1 51 4362 4364
imp 583 3032
all 4366
all 4367
imp 4368 2877
imp 4369 89
imp 4370 89
imp 254 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
* 17 0
* 112 0
= 1 4381
mul0 17
law 4383
refl 4380
law 4385
subst 4382 4380 0 4384 4386
spec 309 112 3729
subst 4379 0 4380 4387 4388
subst 4343 51 1 4365 4389
intro 4390
gen 4391
mp 4305 4306 4392
imp 3096 1088
imp 4394 89
imp 4395 89
imp 254 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
* 1 127
= 5 4405
imp 4406 89
imp 4404 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 2811 4412
imp 865 3032
all 4414
all 4415
imp 4416 1457
imp 4417 89
imp 4418 89
imp 254 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
* 5 994
s 4428
+ 4429 1
= 4430 280
imp 4431 89
all 4432
imp 4433 89
+ 285 4428
= 127 4435
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
imp 4434 4440
imp 4441 89
imp 273 4442
imp 1472 4443
all 4444
all 4445
imp 4446 1491
imp 4447 89
imp 4448 89
imp 254 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
* 1 274
= 5 4458
imp 4459 89
imp 4457 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4427 4465
all 4466
spec 2759 17 3729
spec 4467 5 4468
spec 4413 1 4469
mp 2718 4470 3729
* 795 1038
= 169 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 4443
all 4477
all 4478
* 591 635
s 4480
* 4481 5
s 4482
= 634 4483
imp 4484 89
all 4485
imp 4486 89
* 1 4483
+ 4488 127
= 17 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4487 4494
imp 4495 89
imp 4496 89
imp 4479 4497
imp 4498 89
imp 4499 89
imp 254 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
* 994 1003
= 169 4509
imp 4510 89
all 4511
imp 4512 89
* 5 1135
s 4514
+ 4515 1
= 4516 280
imp 4517 89
all 4518
imp 4519 89
+ 285 4514
= 127 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4520 4526
imp 4527 89
imp 273 4528
imp 4513 4529
all 4530
all 4531
s 4226
* 4533 5
s 4534
= 737 4535
imp 4536 89
all 4537
imp 4538 89
* 1 4535
+ 4540 112
= 17 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4539 4546
imp 4547 89
imp 4548 89
imp 4532 4549
imp 4550 89
imp 4551 89
imp 254 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
= 1 17
refl 5
law 4562
subst 4561 5 2749 3729 4563
imp 583 4529
all 4565
all 4566
* 127 591
s 4568
+ 4569 1
= 4570 2863
imp 4571 89
all 4572
imp 4573 89
+ 2868 4568
= 17 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 4574 4580
imp 4581 89
imp 4582 89
imp 4567 4583
imp 4584 89
imp 4585 89
imp 254 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
+ 146 127
* 127 168
+ 3055 274
= 4597 1
* 17 127
+ 4599 127
* 274 373
= 1 4601
= 4601 1
+ 51 17
* 127 4604
+ 51 112
* 274 4606
= 4607 1
+ 127 4599
+ 1 274
= 2262 4610
spec 15 127 3729
spec 4611 4599 4612
* 127 51
+ 4614 146
* 274 51
+ 4616 3055
= 4617 1
+ 127 146
+ 274 3055
= 4620 2262
* 274 1
= 4622 4458
spec 66 127 3729
spec 4623 17 4624
refl 4619
law 4626
subst 4621 146 4599 4625 4627
+ 1 3055
= 4617 4629
spec 53 127 3729
refl 4615
law 4632
subst 4630 4614 127 4631 4633
subst 4618 4619 4609 4628 4634
* 274 231
+ 4616 4622
= 4636 4637
* 584 8
* 584 5
* 584 1
+ 4640 4641
= 4639 4642
all 4643
spec 74 127 3729
spec 4644 51 4645
spec 4638 17 4646
subst 4608 4615 4609 4635 4647
subst 4608 4609 4600 4613 4648
= 4601 4622
= 373 1
+ 17 51
+ 1 112
= 113 4653
spec 15 17 3729
spec 4654 51 4655
+ 112 51
= 1 4657
= 4657 1
+ 17 0
s 4660
+ 112 0
s 4662
= 4663 193
add0 17
law 4665
refl 4661
law 4667
subst 4664 4660 17 4666 4668
addS 17 0
law 4670
subst 4659 4661 168 4669 4671
refl 4652
law 4673
subst 4658 4652 168 4672 4674
subst 4651 4652 4604 4656 4675
refl 4596
law 4677
subst 4650 168 4604 4676 4678
subst 4603 4605 4600 4649 4679
subst 4602 4596 4600 4680 4678
= 4597 4610
refl 4595
law 4683
subst 4682 146 4599 4625 4684
subst 4598 4600 4596 4681 4685
imp 1034 4443
all 4687
all 4688
= 2256 1040
imp 4690 89
all 4691
imp 4692 89
+ 1045 584
= 17 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4693 4699
imp 4700 89
imp 4701 89
imp 4689 4702
imp 4703 89
imp 4704 89
imp 254 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 998 4529
all 4714
all 4715
= 737 1005
imp 4717 89
all 4718
imp 4719 89
+ 1010 112
= 17 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 4720 4726
imp 4727 89
imp 4728 89
imp 4716 4729
imp 4730 89
imp 4731 89
imp 254 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
* 994 762
+ 4741 994
= 169 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 4529
all 4747
all 4748
* 127 112
s 4750
+ 4751 1
+ 3163 762
s 4753
* 4754 5
s 4755
= 4752 4756
imp 4757 89
all 4758
imp 4759 89
* 1 4756
+ 4761 4750
= 17 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4760 4767
imp 4768 89
imp 4769 89
imp 4749 4770
imp 4771 89
imp 4772 89
imp 254 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4740 4781
* 5 1256
s 4783
+ 4784 1
= 4785 280
imp 4786 89
all 4787
imp 4788 89
+ 285 4783
= 127 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4789 4795
imp 4796 89
imp 273 4797
imp 755 4798
all 4799
all 4800
imp 4801 849
imp 4802 89
imp 4803 89
imp 254 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
* 1135 795
+ 4813 584
= 169 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 4798
all 4819
all 4820
* 795 591
+ 4822 127
s 4823
* 4824 5
s 4825
= 3057 4826
imp 4827 89
all 4828
imp 4829 89
* 1 4826
+ 4831 3055
= 17 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4830 4837
imp 4838 89
imp 4839 89
imp 4821 4840
imp 4841 89
imp 4842 89
imp 254 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4812 4851
all 4852
= 169 4822
imp 4854 89
all 4855
imp 4856 89
imp 4857 4443
all 4858
all 4859
* 591 274
s 4861
* 4862 5
s 4863
= 737 4864
imp 4865 89
all 4866
imp 4867 89
* 1 4864
+ 4869 112
= 17 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4868 4875
imp 4876 89
imp 4877 89
imp 4860 4878
imp 4879 89
imp 4880 89
imp 254 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
= 169 4741
imp 4890 89
all 4891
imp 4892 89
imp 4893 4529
all 4894
all 4895
s 3163
* 4897 5
s 4898
= 737 4899
imp 4900 89
all 4901
imp 4902 89
* 1 4899
+ 4904 112
= 17 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 4903 4910
imp 4911 89
imp 4912 89
imp 4896 4913
imp 4914 89
imp 4915 89
imp 254 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
* 5 1219
s 4925
+ 4926 1
= 4927 280
imp 4928 89
all 4929
imp 4930 89
+ 285 4925
= 127 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4931 4937
imp 4938 89
imp 273 4939
imp 755 4940
all 4941
all 4942
imp 4943 849
imp 4944 89
imp 4945 89
imp 254 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
* 1256 994
+ 4955 584
= 169 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 4940
all 4961
all 4962
+ 4741 127
s 4964
* 4965 5
s 4966
= 3057 4967
imp 4968 89
all 4969
imp 4970 89
* 1 4967
+ 4972 3055
= 17 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4971 4978
imp 4979 89
imp 4980 89
imp 4963 4981
imp 4982 89
imp 4983 89
imp 254 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4954 4992
all 4993
all 4994
imp 4924 4995
* 5 1248
s 4997
+ 4998 1
= 4999 280
imp 5000 89
all 5001
imp 5002 89
+ 285 4997
= 127 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 5003 5009
imp 5010 89
imp 273 5011
imp 755 5012
all 5013
all 5014
imp 5015 849
imp 5016 89
imp 5017 89
imp 254 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 3051 5012
all 5027
all 5028
imp 5029 3075
imp 5030 89
imp 5031 89
imp 254 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5026 5040
all 5041
all 5042
imp 4812 5043
all 5044
spec 3092 274 3729
spec 5045 146 5046
spec 4996 1 5047
imp 4404 4924
spec 5049 1 3729
mp 2748 5050 3729
mp 4889 5048 5051
spec 4853 127 5052
spec 4782 112 5053
mp 4713 5054 3729
subst 4594 4595 4596 4686 5055
subst 4560 2749 5 4564 5056
intro 5057
mp 2750 3729 3729
intro 5059
intro 5060
mp 2752 3729 5061
intro 5062
dne 5063
mp 2750 5058 5064
intro 5065
mp 2748 3729 3729
intro 5067
intro 5068
mp 2752 3729 5069
intro 5070
dne 5071
mp 2748 5066 5072
intro 5073
mp 2753 5074 3729
mp 4508 3729 5075
intro 5076
gen 5077
mp 2755 4471 5078
intro 5079
dne 5080
intro 5081
gen 5082
intro 5083
gen 5084
mp 4266 4393 5085
intro 5086
gen 5087
gen 5088
gen 5089
mp 3206 4225 5090
intro 5091
= 127 193
imp 5093 89
all 5094
spec 236 112 3729
mp 432 5096 3729
imp 3937 89
all 5098
imp 5099 89
spec 907 238 3729
spec 5100 1 5101
= 634 6
imp 5103 89
all 5104
imp 5105 89
= 1002 168
imp 5107 89
all 5108
imp 5109 89
= 1002 5
imp 5111 89
all 5112
imp 5113 89
imp 186 5114
imp 5110 5115
= 2256 17
imp 5117 89
all 5118
imp 5119 89
= 2256 5
imp 5121 89
all 5122
imp 5123 89
imp 108 5124
imp 5120 5125
all 5126
spec 125 373 3729
spec 5127 193 5128
spec 5116 17 5129
= 2262 5
imp 5131 89
all 5132
imp 5133 89
= 1002 6
imp 5135 89
all 5136
imp 5137 89
imp 5134 5138
spec 175 112 3729
spec 5139 1 5140
+ 278 1
= 5142 274
imp 5143 89
all 5144
imp 5145 89
= 112 0
imp 5146 5147
= 2262 168
imp 5149 89
all 5150
imp 5151 89
= 2267 635
= 169 1611
imp 5154 89
all 5155
imp 5156 89
imp 5157 924
all 5158
all 5159
s 1003
* 5161 5
s 5162
= 1002 5163
imp 5164 89
all 5165
imp 5166 89
* 1 5163
+ 5168 274
= 17 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5167 5174
imp 5175 89
imp 5176 89
imp 5160 5177
imp 5178 89
imp 5179 89
imp 254 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
* 59 591
= 5189 17
imp 5190 89
imp 1099 5191
imp 5192 89
imp 5193 89
imp 2316 5194
imp 5195 89
imp 5196 89
imp 5188 5197
imp 5198 89
imp 5199 89
imp 5153 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5152 5214
imp 5215 89
imp 5148 5216
imp 5217 89
s 373
+ 5219 1
= 5220 584
imp 5221 89
all 5222
imp 5223 89
imp 5224 1202
= 1204 373
imp 5226 89
all 5227
imp 5228 89
= 1209 861
= 1002 2023
imp 5231 89
all 5232
imp 5233 89
+ 2028 274
= 17 5235
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
imp 5234 5240
imp 5241 89
imp 5242 89
imp 2020 5243
imp 5244 89
imp 5245 89
imp 254 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 1293
imp 5255 89
imp 5256 89
imp 5230 5257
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
imp 5268 89
all 5269
imp 5270 89
imp 5229 5271
imp 5272 89
imp 5225 5273
imp 5274 89
imp 1472 2975
all 5276
all 5277
imp 5278 1491
imp 5279 89
imp 5280 89
imp 254 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 5134
imp 5275 5290
= 2073 591
imp 5292 89
all 5293
imp 5294 89
imp 5295 1561
+ 591 1
= 5297 633
imp 5298 89
all 5299
imp 5300 89
+ 994 112
= 5302 1038
= 634 1222
imp 5304 89
all 5305
imp 5306 89
+ 1227 127
= 17 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5307 5313
imp 5314 89
imp 5315 89
imp 1218 5316
imp 5317 89
imp 5318 89
imp 254 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 1644
imp 5328 89
imp 5329 89
imp 2107 5330
imp 5331 89
imp 5332 89
imp 5303 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5301 5347
imp 5348 89
imp 5296 5349
imp 5350 89
imp 5351 2990
all 5352
= 1744 112
imp 5354 89
all 5355
imp 5356 89
imp 5357 1561
= 113 635
imp 5359 89
all 5360
imp 5361 89
= 1871 1003
imp 1785 1923
imp 5364 89
imp 5365 89
imp 5363 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5362 5380
imp 5381 89
imp 5358 5382
imp 5383 89
imp 1034 2975
all 5385
all 5386
= 737 1040
imp 5388 89
all 5389
imp 5390 89
+ 1045 112
= 17 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5391 5397
imp 5398 89
imp 5399 89
imp 5387 5400
imp 5401 89
imp 5402 89
imp 254 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 108
imp 5384 5412
all 5413
all 5414
spec 2994 5 3729
spec 5415 127 5416
spec 5353 112 5417
spec 5291 1 5418
= 7 584
imp 5420 89
all 5421
imp 5422 89
imp 5423 1202
= 1204 5
imp 5425 89
all 5426
imp 5427 89
= 1209 127
imp 1358 1293
imp 5430 89
imp 5431 89
imp 5429 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5428 5446
imp 5447 89
imp 5424 5448
imp 5449 89
subst 5450 274 6 3729 3729
mp 5218 5419 5451
mp 3937 5452 3729
mp 707 5141 5453
mp 5106 5130 5454
imp 998 2975
all 5456
all 5457
imp 5458 1019
imp 5459 89
imp 5460 89
imp 254 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
= 239 238
imp 5470 89
all 5471
imp 5472 89
= 737 591
imp 5474 89
all 5475
imp 5476 89
imp 5278 1526
imp 5478 89
imp 5479 89
imp 254 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 1139 2975
all 5489
all 5490
= 737 1145
imp 5492 89
all 5493
imp 5494 89
+ 1150 112
= 17 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 5495 5501
imp 5502 89
imp 5503 89
imp 5491 5504
imp 5505 89
imp 5506 89
imp 254 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 186
imp 5488 5516
imp 5477 5517
imp 5473 5518
= 634 762
imp 5520 89
all 5521
imp 5522 89
imp 2978 2155
imp 5524 89
imp 5525 89
imp 254 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 1607 2975
all 5535
all 5536
= 737 1613
imp 5538 89
all 5539
imp 5540 89
+ 1618 112
= 17 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5541 5547
imp 5548 89
imp 5549 89
imp 5537 5550
imp 5551 89
imp 5552 89
imp 254 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 186
imp 5534 5562
imp 5523 5563
imp 5473 5564
all 5565
= 1002 112
imp 5567 89
all 5568
imp 5569 89
imp 5387 1054
imp 5571 89
imp 5572 89
imp 254 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5289 186
imp 5581 5582
imp 5570 5583
imp 5473 5584
all 5585
all 5586
imp 5534 5582
imp 1865 5588
imp 5473 5589
all 5590
all 5591
all 5592
spec 3154 238 3729
spec 5593 5 5594
spec 5587 274 5595
spec 5566 1 5596
spec 5519 17 5597
spec 92 238 3729
mp 5473 5598 5599
= 1 584
refl 274
law 5602
subst 5601 274 6 3729 5603
spec 92 6 3729
subst 3500 6 274 5604 5605
mp 755 5600 5606
mp 3937 5607 3729
mp 5469 5608 3729
mp 495 5455 5609
mp 1865 3729 5610
intro 5611
gen 5612
mp 5099 5102 5613
intro 5614
dne 5615
mp 1831 3729 5616
intro 5617
gen 5618
mp 5095 5097 5619
intro 5620
dne 5621
intro 5622
intro 5623
gen 5624
gen 5625
intro 5626
gen 5627
gen 5628
mp 3162 5092 5629
intro 5630
* 17 274
+ 5632 1
= 5633 5
imp 5634 89
all 5635
imp 5636 89
= 169 5632
imp 5638 89
all 5639
imp 5640 89
* 112 584
= 737 5642
imp 5643 89
all 5644
imp 5645 89
+ 5642 1
= 5647 5
imp 5648 89
all 5649
imp 5650 89
imp 5651 3500
imp 5646 5652
= 634 17
imp 5654 89
all 5655
imp 5656 89
= 634 5
imp 5658 89
all 5659
imp 5660 89
imp 108 5661
imp 5657 5662
all 5663
* 5 127
spec 125 6 3729
spec 5664 5665 5666
spec 5653 1 5667
* 51 17
s 5669
+ 5670 1
= 5671 5632
imp 5672 89
all 5673
imp 5674 89
= 169 5670
imp 5676 89
all 5677
imp 5678 89
* 51 112
s 5680
= 737 5681
imp 5682 89
all 5683
imp 5684 89
+ 5681 1
= 5686 5
imp 5687 89
all 5688
imp 5689 89
imp 5690 3500
imp 5685 5691
spec 5664 241 5666
spec 5692 5665 5693
= 6 241
= 168 1
imp 5696 3500
spec 110 6 3729
spec 5697 241 5698
= 1 5670
= 5670 1
+ 5 51
= 25 42
spec 15 5 3729
spec 5703 51 5704
= 1 4652
= 4652 1
+ 5 0
s 5708
= 4661 193
add0 5
law 5711
refl 5709
law 5713
subst 5710 5708 5 5712 5714
addS 5 0
law 5716
subst 5707 5709 6 5715 5717
refl 5702
law 5719
subst 5706 5702 6 5718 5720
= 5670 193
spec 56 5 3729
refl 241
law 5724
subst 5722 240 5 5723 5725
subst 5701 6 5702 5721 5726
subst 5701 5702 3975 5705 5727
subst 5700 241 3975 5728 5725
subst 5696 5702 3975 5705 5721
subst 5696 3975 241 5729 5730
mp 5695 5699 5731
mp 5679 5694 5732
* 274 17
+ 5734 1
= 5735 5632
imp 5736 89
all 5737
imp 5738 89
= 5671 5734
imp 5740 89
all 5741
imp 5742 89
* 584 112
= 5686 5744
imp 5745 89
all 5746
imp 5747 89
+ 5744 1
= 5749 5
imp 5750 89
all 5751
imp 5752 89
imp 5753 5690
imp 5748 5754
* 51 127
s 5756
+ 5757 1
= 5758 17
imp 5759 89
all 5760
imp 5761 89
= 5758 5
imp 5763 89
all 5764
imp 5765 89
imp 108 5766
imp 5762 5767
all 5768
* 127 5
spec 125 241 3729
spec 5769 5770 5771
spec 5755 5665 5772
= 25 17
imp 5774 89
all 5775
imp 5776 89
= 239 584
imp 5778 89
all 5779
imp 5780 89
= 5686 4640
imp 5782 89
all 5783
imp 5784 89
imp 121 5785
imp 565 5786
imp 5781 5787
= 239 591
imp 5789 89
all 5790
imp 5791 89
* 591 5
= 5671 5793
imp 5794 89
all 5795
imp 5796 89
imp 108 5797
imp 319 5798
imp 5792 5799
all 5800
= 239 112
imp 5802 89
all 5803
imp 5804 89
= 5671 148
imp 5806 89
all 5807
imp 5808 89
imp 108 5809
imp 319 5810
imp 5805 5811
all 5812
all 5813
spec 3007 51 3729
spec 5814 127 5815
spec 5801 5 5816
spec 5788 5 5817
mp 3146 5818 3729
imp 4689 5400
imp 5820 89
imp 5821 89
imp 254 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 235
imp 755 4529
all 5832
all 5833
imp 5834 849
imp 5835 89
imp 5836 89
imp 254 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 235
all 5846
spec 2927 127 3729
= 239 5
imp 5849 89
all 5850
imp 5851 89
imp 5852 235
imp 3735 5853
imp 108 235
imp 319 5855
all 5856
spec 125 51 3729
spec 5857 238 5858
spec 5854 127 5859
spec 102 51 3729
mp 3735 5860 5861
mp 3146 5862 3729
mp 3133 5848 5863
spec 5847 112 5864
spec 5831 5 5865
mp 3107 5866 3729
mp 319 5819 5867
spec 92 5 3729
mp 5777 5868 5869
mp 5743 5773 5870
= 5770 5665
= 5734 1
imp 5873 5753
spec 110 5770 3729
spec 5874 5665 5875
spec 4623 5 4624
mp 5872 5876 5877
mp 5739 5871 5878
mp 5675 5733 5879
mp 5641 5668 5880
= 169 1003
imp 5882 89
all 5883
imp 5884 89
imp 5885 3032
all 5886
all 5887
s 861
* 5889 5
s 5890
= 4570 5891
imp 5892 89
all 5893
imp 5894 89
* 1 5891
+ 5896 4568
= 17 5897
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
imp 5895 5902
imp 5903 89
imp 5904 89
imp 5888 5905
imp 5906 89
imp 5907 89
imp 254 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
= 231 584
imp 5917 89
all 5918
imp 5919 89
= 169 1143
imp 5921 89
all 5922
imp 5923 89
imp 5924 4443
all 5925
all 5926
* 274 762
s 5928
+ 5929 1
s 1038
* 5931 5
s 5932
= 5930 5933
imp 5934 89
all 5935
imp 5936 89
* 1 5933
+ 5938 5928
= 17 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5937 5944
imp 5945 89
imp 5946 89
imp 5927 5947
imp 5948 89
imp 5949 89
imp 254 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 1069 4443
all 5959
all 5960
imp 5961 1088
imp 5962 89
imp 5963 89
imp 254 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5972 5651
imp 5958 5973
imp 1560 5974
imp 5920 5975
= 231 591
imp 5977 89
all 5978
imp 5979 89
imp 5157 4529
all 5981
all 5982
= 634 5163
imp 5984 89
all 5985
imp 5986 89
+ 5168 127
= 17 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5987 5993
imp 5994 89
imp 5995 89
imp 5983 5996
imp 5997 89
imp 5998 89
imp 254 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 1034 4529
all 6008
all 6009
imp 6010 5400
imp 6011 89
imp 6012 89
imp 254 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 108
imp 6007 6022
imp 2260 6023
imp 5980 6024
all 6025
= 231 762
imp 6027 89
all 6028
imp 6029 89
= 1197 112
imp 6031 89
all 6032
imp 6033 89
imp 2017 4798
all 6035
all 6036
imp 6037 2037
imp 6038 89
imp 6039 89
imp 254 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 1472 4798
all 6049
all 6050
imp 6051 1491
imp 6052 89
imp 6053 89
imp 254 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 108
imp 6048 6063
imp 6034 6064
imp 6030 6065
all 6066
all 6067
= 231 795
imp 6069 89
all 6070
imp 6071 89
imp 1069 4940
all 6073
all 6074
imp 6075 2155
imp 6076 89
imp 6077 89
imp 254 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
imp 1472 4940
all 6087
all 6088
imp 6089 1491
imp 6090 89
imp 6091 89
imp 254 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 108
imp 6086 6101
imp 132 6102
imp 6072 6103
all 6104
all 6105
all 6106
spec 3141 127 3729
spec 6107 373 6108
spec 6068 17 6109
spec 6026 5665 6110
spec 5976 1 6111
mp 3133 6112 5863
mp 1865 6113 3729
* 112 762
s 6115
+ 6116 1
= 6117 5933
imp 6118 89
all 6119
imp 6120 89
+ 5938 6115
= 17 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6121 6127
imp 6128 89
imp 6129 89
imp 5927 6130
imp 6131 89
imp 6132 89
imp 254 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 5830 6141
imp 865 4529
all 6143
all 6144
* 112 795
s 6146
+ 6147 1
= 6148 874
imp 6149 89
all 6150
imp 6151 89
+ 879 6146
= 17 6153
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 6152 6158
imp 6159 89
imp 6160 89
imp 6145 6161
imp 6162 89
imp 6163 89
imp 254 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 5845 6172
all 6173
spec 902 127 3729
spec 6174 112 6175
spec 6142 5 6176
mp 3107 6177 3729
mp 5916 6114 6178
mp 3121 6179 3729
mp 5637 5881 6180
intro 6181
intro 6182
intro 6183
intro 6184
gen 6185
gen 6186
gen 6187
gen 6188
gen 6189
mp 3155 5631 6190
intro 6191
= 328 5
imp 6193 89
all 6194
imp 6195 89
imp 192 121
imp 6196 6197
spec 3015 5 3729
spec 6198 1 6199
imp 4689 1347
imp 6201 89
imp 6202 89
imp 254 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 5972 6196
imp 6211 6212
imp 2541 6213
= 1204 274
imp 6215 89
all 6216
imp 6217 89
imp 4716 1183
imp 6219 89
imp 6220 89
imp 254 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6021 3012
imp 6229 6230
imp 6218 6231
all 6232
= 5297 112
imp 6234 89
all 6235
imp 6236 89
imp 1139 4798
all 6238
all 6239
imp 6240 1909
imp 6241 89
imp 6242 89
imp 254 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6062 3012
imp 6251 6252
imp 6237 6253
all 6254
all 6255
imp 6100 3012
imp 6086 6257
imp 132 6258
all 6259
all 6260
all 6261
spec 3128 127 3729
spec 6262 112 6263
spec 6256 17 6264
spec 6233 5 6265
spec 6214 1 6266
mp 132 6267 3729
mp 3107 6268 3729
mp 3121 6269 3729
mp 3012 6200 6270
imp 235 3753
spec 189 0 3729
spec 6272 1 6273
imp 5972 235
mp 3133 5848 3729
spec 5847 17 6276
spec 6275 1 6277
mp 3121 6278 3729
mp 235 6274 6279
subst 4344 1 0 3729 4364
mp 3752 6280 6281
intro 6282
mp 192 6271 6283
intro 6284
intro 6285
intro 6286
intro 6287
gen 6288
gen 6289
gen 6290
gen 6291
gen 6292
mp 3142 6192 6293
intro 6294
imp 5845 89
all 6296
imp 4812 89
all 6298
imp 6299 89
spec 907 274 3729
spec 6300 1 6301
* 127 1
= 6303 112
imp 6304 89
all 6305
imp 6306 89
= 4622 5
imp 6308 89
all 6309
imp 6310 89
imp 6010 1347
imp 6312 89
imp 6313 89
imp 254 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
s 5744
+ 6323 1
= 6324 1040
imp 6325 89
all 6326
imp 6327 89
+ 1045 5744
= 17 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6328 6334
imp 6335 89
imp 6336 89
imp 6010 6337
imp 6338 89
imp 6339 89
imp 254 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 998 4798
all 6349
all 6350
* 591 127
s 6352
+ 6353 1
= 6354 1005
imp 6355 89
all 6356
imp 6357 89
+ 1010 6352
= 17 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6358 6364
imp 6365 89
imp 6366 89
imp 6351 6367
imp 6368 89
imp 6369 89
imp 254 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 6351 4729
imp 6379 89
imp 6380 89
imp 254 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
= 5770 1
imp 6389 6390
imp 6378 6391
imp 1139 4940
all 6393
all 6394
imp 6395 1909
imp 6396 89
imp 6397 89
imp 254 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6395 5504
imp 6407 89
imp 6408 89
imp 254 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 104
imp 6406 6418
all 6419
imp 1472 5012
all 6421
all 6422
imp 6423 1526
imp 6424 89
imp 6425 89
imp 254 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6423 1491
imp 6435 89
imp 6436 89
imp 254 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
imp 6445 104
imp 6434 6446
all 6447
all 6448
spec 2776 584 3729
spec 6449 127 6450
spec 6420 328 6451
spec 6392 17 6452
imp 583 4798
all 6454
all 6455
= 6354 2863
imp 6457 89
all 6458
imp 6459 89
+ 2868 6352
= 17 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 6460 6466
imp 6467 89
imp 6468 89
imp 6456 6469
imp 6470 89
imp 6471 89
imp 254 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
+ 1135 591
= 169 6481
imp 6482 89
all 6483
imp 6484 89
imp 6485 4798
all 6486
all 6487
* 591 112
s 6489
+ 6490 1
+ 795 274
s 6492
* 6493 5
s 6494
= 6491 6495
imp 6496 89
all 6497
imp 6498 89
* 1 6495
+ 6500 6489
= 17 6501
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 6499 6506
imp 6507 89
imp 6508 89
imp 6488 6509
imp 6510 89
imp 6511 89
imp 254 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6062 6520
+ 1256 584
= 169 6522
imp 6523 89
all 6524
imp 6525 89
imp 6526 4940
all 6527
all 6528
* 762 112
s 6530
+ 6531 1
+ 994 127
s 6533
* 6534 5
s 6535
= 6532 6536
imp 6537 89
all 6538
imp 6539 89
* 1 6536
+ 6541 6530
= 17 6542
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 6540 6547
imp 6548 89
imp 6549 89
imp 6529 6550
imp 6551 89
imp 6552 89
imp 254 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 4954 6561
all 6562
= 2256 1005
imp 6564 89
all 6565
imp 6566 89
+ 1010 584
= 17 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 6567 6573
imp 6574 89
imp 6575 89
imp 4716 6576
imp 6577 89
imp 6578 89
imp 254 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6240 5504
imp 6588 89
imp 6589 89
imp 254 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
+ 1219 584
= 169 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 5012
all 6604
all 6605
+ 1135 127
s 6607
* 6608 5
s 6609
= 3057 6610
imp 6611 89
all 6612
imp 6613 89
* 1 6610
+ 6615 3055
= 17 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6614 6621
imp 6622 89
imp 6623 89
imp 6606 6624
imp 6625 89
imp 6626 89
imp 254 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 5026 6635
all 6636
all 6637
imp 6598 6638
* 5 1211
s 6640
+ 6641 1
= 6642 280
imp 6643 89
all 6644
imp 6645 89
+ 285 6640
= 127 6647
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 6646 6652
imp 6653 89
imp 273 6654
imp 755 6655
all 6656
all 6657
imp 6658 849
imp 6659 89
imp 6660 89
imp 254 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 3051 6655
all 6670
all 6671
imp 6672 3075
imp 6673 89
imp 6674 89
imp 254 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6669 6683
all 6684
all 6685
imp 4954 6686
all 6687
spec 3092 584 3729
spec 6688 274 6689
spec 6639 112 6690
mp 6587 6691 3729
spec 6563 5 6692
spec 6521 1 6693
mp 5845 6694 3729
subst 6480 547 127 3729 6695
mp 6348 6453 6696
mp 6322 6697 3729
= 328 328
= 6303 5770
imp 6700 89
spec 6701 1 3729
refl 328
law 6703
mp 6699 6702 6704
intro 6705
subst 6311 328 17 6698 6706
mp 6307 3729 6707
intro 6708
gen 6709
mp 6297 6302 6710
intro 6711
dne 6712
mp 332 3729 6713
intro 6714
gen 6715
mp 131 3729 6716
intro 6717
dne 6718
intro 6719
intro 6720
intro 6721
gen 6722
gen 6723
gen 6724
gen 6725
gen 6726
mp 3129 6295 6727
intro 6728
+ 762 861
= 169 6730
imp 6731 89
all 6732
imp 6733 89
imp 6734 3032
all 6735
all 6736
+ 584 633
s 6738
* 6739 5
s 6740
= 3057 6741
imp 6742 89
all 6743
imp 6744 89
* 1 6741
+ 6746 3055
= 17 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6745 6752
imp 6753 89
imp 6754 89
imp 6737 6755
imp 6756 89
imp 6757 89
imp 254 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 4427 6766
all 6767
imp 3088 6768
all 6769
imp 258 2734
all 6771
all 6772
imp 6773 1430
imp 6774 89
imp 6775 89
imp 254 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
+ 591 0
= 169 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 2734
all 6790
all 6791
+ 274 0
s 6793
* 6794 5
s 6795
= 4752 6796
imp 6797 89
all 6798
imp 6799 89
* 1 6796
+ 6801 4750
= 17 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6800 6807
imp 6808 89
imp 6809 89
imp 6792 6810
imp 6811 89
imp 6812 89
imp 254 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6784 6821
all 6822
ind 3088
+ 762 0
= 169 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 3032
all 6830
all 6831
+ 584 0
s 6833
* 6834 5
s 6835
= 737 6836
imp 6837 89
all 6838
imp 6839 89
* 1 6836
+ 6841 112
= 17 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 6840 6847
imp 6848 89
imp 6849 89
imp 6832 6850
imp 6851 89
imp 6852 89
imp 254 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
= 1 69
= 70 17
imp 258 3032
all 6864
all 6865
imp 6866 1430
imp 6867 89
imp 6868 89
imp 254 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 1442
spec 2437 112 3729
spec 6878 1 6879
mp 6784 6880 3729
subst 4344 1 51 6881 4364
spec 53 5 3729
subst 6863 51 1 6882 6883
refl 59
law 6885
subst 6862 59 5 6884 6886
= 1002 2863
imp 6888 89
all 6889
imp 6890 89
+ 2868 274
= 17 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 6891 6897
imp 6898 89
imp 6899 89
imp 4368 6900
imp 6901 89
imp 6902 89
imp 254 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
= 1 4662
refl 4660
law 6913
subst 6912 4660 17 4666 6914
subst 6911 17 4660 6915 3729
subst 6861 5 59 6887 6916
intro 6917
gen 6918
mp 6823 6824 6919
imp 2781 4443
all 6921
all 6922
imp 6923 2800
imp 6924 89
imp 6925 89
imp 254 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 1069 4529
all 6935
all 6936
imp 6937 1088
imp 6938 89
imp 6939 89
imp 254 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
* 1 584
= 5 6949
imp 6950 89
imp 6948 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6934 6956
imp 6145 1457
imp 6958 89
imp 6959 89
imp 254 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
* 1 591
= 5 6969
imp 6970 89
imp 6062 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6968 6976
all 6977
spec 2759 127 3729
spec 6978 5 6979
spec 6957 1 6980
mp 4427 6981 3729
+ 795 1038
= 169 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 4443
all 6988
all 6989
+ 3172 1
+ 591 635
s 6992
* 6993 5
s 6994
= 6991 6995
imp 6996 89
all 6997
imp 6998 89
* 1 6995
+ 7000 3171
= 17 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6999 7006
imp 7007 89
imp 7008 89
imp 6990 7009
imp 7010 89
imp 7011 89
imp 254 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
+ 994 1003
= 169 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 4529
all 7026
all 7027
s 6730
* 7029 5
s 7030
= 737 7031
imp 7032 89
all 7033
imp 7034 89
* 1 7031
+ 7036 112
= 17 7037
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 7035 7042
imp 7043 89
imp 7044 89
imp 7028 7045
imp 7046 89
imp 7047 89
imp 254 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
* 328 274
* 5770 584
= 7058 1
* 112 4458
* 127 2406
= 7061 6303
subst 4561 5 4458 3729 4563
refl 7060
law 7064
subst 7062 4458 5 7063 7065
* 1 869
= 1 7061
= 7061 1
* 2749 274
* 5665 1
* 5 6303
= 7071 7072
spec 86 1 3729
spec 85 112 7074
spec 7073 274 7075
= 7058 6949
= 6303 4405
spec 66 112 3729
spec 7078 1 7079
refl 7057
law 7081
subst 7077 328 2749 7080 7082
= 1 7058
* 5770 1
* 127 59
= 7085 7086
* 274 5
* 7088 1
* 274 59
= 7089 7090
all 7091
spec 86 112 3729
spec 7092 1 7093
spec 7087 274 7094
subst 7084 7057 7060 7095 7082
subst 7069 7057 7070 7083 7096
subst 7069 7070 7067 7076 7097
subst 7068 7060 7067 7098 7065
subst 7059 7070 7067 7076 7083
subst 7059 7067 7060 7099 7100
subst 7059 7060 148 7066 7101
* 6352 795
s 7103
+ 7104 1
= 7105 2863
imp 7106 89
all 7107
imp 7108 89
+ 2868 7103
= 17 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 7109 7115
imp 7116 89
imp 7117 89
imp 4567 7118
imp 7119 89
imp 7120 89
imp 254 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
s 133
+ 127 168
s 1133
= 7132 1
+ 17 127
+ 51 7134
+ 274 373
= 1 7136
= 7136 1
+ 127 4604
+ 274 4606
= 7140 1
+ 51 133
+ 51 1133
= 7143 231
spec 4611 17 4612
refl 7142
law 7146
subst 7144 133 7134 7145 7147
+ 274 231
+ 51 2262
= 7149 7150
+ 584 8
+ 5 1204
= 7152 7153
all 7154
spec 34 127 3729
spec 7155 51 7156
spec 7151 17 7157
subst 7141 7142 7135 7148 7158
= 7136 2262
refl 7131
law 7161
subst 7160 168 4604 4676 7162
subst 7138 7139 7135 7159 7163
subst 7137 7131 7135 7164 7162
+ 7134 51
+ 112 274
+ 7167 51
= 7168 1
+ 51 127
+ 17 7170
+ 112 231
+ 51 113
= 7172 7173
+ 127 8
+ 5 128
= 7175 7176
all 7177
spec 34 17 3729
spec 7178 51 7179
spec 7174 127 7180
+ 127 51
+ 17 7182
+ 274 51
+ 112 7184
= 7185 113
spec 4611 51 4612
refl 7183
law 7188
subst 7186 7182 7170 7187 7189
+ 7167 1
+ 112 2262
= 7191 7192
+ 127 5
+ 7194 1
= 7195 7175
all 7196
spec 23 17 3729
spec 7197 127 7198
spec 7193 51 7199
subst 7169 7183 7171 7190 7200
subst 7169 7171 7135 7181 7201
s 7134
= 1 7168
+ 7134 0
s 7205
+ 7167 0
s 7207
= 7208 193
add0 7134
law 7210
refl 7206
law 7212
subst 7209 7205 7134 7211 7213
addS 7134 0
law 7215
subst 7169 7206 7203 7214 7216
refl 7166
law 7218
subst 7204 7166 7203 7217 7219
= 7132 193
refl 7130
law 7222
subst 7221 133 7134 7145 7223
subst 7133 7203 7166 7220 7224
subst 7133 7166 7135 7202 7225
subst 7133 7135 7131 7165 7226
+ 795 591
= 169 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 4443
all 7233
all 7234
+ 591 274
s 7236
* 7237 5
s 7238
= 6324 7239
imp 7240 89
all 7241
imp 7242 89
* 1 7239
+ 7244 5744
= 17 7245
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 7243 7250
imp 7251 89
imp 7252 89
imp 7235 7253
imp 7254 89
imp 7255 89
imp 254 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
+ 994 762
= 169 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 4529
all 7270
all 7271
s 3047
* 7273 5
s 7274
= 737 7275
imp 7276 89
all 7277
imp 7278 89
* 1 7275
+ 7280 112
= 17 7281
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
imp 7279 7286
imp 7287 89
imp 7288 89
imp 7272 7289
imp 7290 89
imp 7291 89
imp 254 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
s 7265
= 169 7301
imp 7302 89
all 7303
imp 7304 89
imp 7305 4529
all 7306
all 7307
s 7273
* 7309 5
s 7310
= 6148 7311
imp 7312 89
all 7313
imp 7314 89
* 1 7311
+ 7316 6146
= 17 7317
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 7315 7322
imp 7323 89
imp 7324 89
imp 7308 7325
imp 7326 89
imp 7327 89
imp 254 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7300 7336
imp 865 4798
all 7338
all 7339
* 112 994
s 7341
+ 7342 1
= 7343 874
imp 7344 89
all 7345
imp 7346 89
+ 879 7341
= 17 7348
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 7347 7353
imp 7354 89
imp 7355 89
imp 7340 7356
imp 7357 89
imp 7358 89
imp 254 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 4812 7367
all 7368
spec 902 274 3729
spec 7369 133 7370
spec 7337 328 7371
= 6491 7275
imp 7373 89
all 7374
imp 7375 89
+ 7280 6489
= 17 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 7376 7382
imp 7383 89
imp 7384 89
imp 7272 7385
imp 7386 89
imp 7387 89
imp 254 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 6948 7396
spec 7397 1 3729
mp 4457 7398 3729
mp 7264 7372 7399
subst 7129 7130 7131 7227 7400
subst 7056 7057 148 7102 7401
intro 7402
mp 4459 3729 3729
intro 7404
intro 7405
mp 4461 3729 7406
intro 7407
dne 7408
mp 4459 7403 7409
intro 7410
mp 4457 3729 3729
intro 7412
intro 7413
mp 4461 3729 7414
intro 7415
dne 7416
mp 4457 7411 7417
intro 7418
mp 4462 7419 3729
mp 7020 3729 7420
intro 7421
gen 7422
mp 4464 6982 7423
intro 7424
dne 7425
intro 7426
gen 7427
intro 7428
gen 7429
mp 6770 6920 7430
intro 7431
gen 7432
gen 7433
gen 7434
mp 3093 6729 7435
intro 7436
+ 148 1
= 7438 17
imp 7439 89
all 7440
imp 7441 89
= 113 148
imp 7443 89
all 7444
imp 7445 89
= 128 146
imp 7447 89
all 7448
imp 7449 89
= 147 5
imp 7451 89
all 7452
imp 7453 89
imp 7454 707
imp 7450 7455
= 2262 17
imp 7457 89
all 7458
imp 7459 89
imp 108 5134
imp 7460 7461
all 7462
spec 125 17 3729
spec 7463 70 7464
spec 7456 5 7465
= 128 5770
imp 7467 89
all 7468
imp 7469 89
imp 235 7470
spec 349 17 3729
spec 7471 1 7472
spec 3755 1 3756
spec 97 1 3729
mp 97 7474 7475
subst 191 0 1 3729 3761
mp 191 3729 7477
intro 7478
mp 3753 7476 7479
mp 235 7473 7480
mp 7446 7466 7481
= 148 1
imp 7483 7454
spec 110 70 3729
spec 7484 5 7485
mp 3009 7486 3729
mp 7442 7482 7487
intro 7488
= 17 1
= 148 328
refl 70
law 7492
subst 7491 1 0 3729 7493
subst 7483 4380 0 4384 7494
= 1 148
subst 7496 70 5 3729 7493
subst 7490 70 0 7495 7497
mp 1561 3729 7498
intro 7499
mp 192 7489 7500
mp 117 3729 7501
intro 7502
gen 7503
mp 3011 3729 7504
intro 7505
dne 7506
intro 7507
intro 7508
gen 7509
gen 7510
mp 3016 7437 7511
intro 7512
* 633 17
+ 7514 1
= 7515 148
imp 7516 89
all 7517
imp 7518 89
= 2997 7514
imp 7520 89
all 7521
imp 7522 89
* 635 112
= 3057 7524
imp 7525 89
all 7526
imp 7527 89
+ 7524 1
= 7529 5
imp 7530 89
all 7531
imp 7532 89
= 3057 5
imp 7534 89
all 7535
imp 7536 89
imp 7533 7537
imp 7528 7538
= 6991 17
imp 7540 89
all 7541
imp 7542 89
= 6991 5
imp 7544 89
all 7545
imp 7546 89
imp 108 7547
imp 7543 7548
all 7549
s 148
spec 125 7551 3729
spec 7550 2471 7552
spec 7539 70 7553
+ 146 51
+ 7555 1
= 7556 7514
imp 7557 89
all 7558
imp 7559 89
= 2997 7555
imp 7561 89
all 7562
imp 7563 89
+ 3055 51
= 3057 7565
imp 7566 89
all 7567
imp 7568 89
+ 7565 1
= 7570 5
imp 7571 89
all 7572
imp 7573 89
imp 7574 7537
imp 7569 7575
+ 148 51
spec 7550 7577 7552
spec 7576 2471 7578
= 7551 7577
= 2996 1
imp 7581 7537
spec 110 7551 3729
spec 7582 7577 7583
+ 51 2812
= 1 7555
= 7555 1
+ 2812 51
+ 4599 1
+ 1 4599
= 7589 7590
spec 15 2812 3729
spec 7591 51 7592
+ 1 51
= 7555 7594
spec 7078 5 7079
refl 7577
law 7597
subst 7595 148 2812 7596 7598
subst 7587 7588 7585 7593 7599
subst 7586 7577 7585 7600 7598
s 2812
+ 4599 51
= 1 7603
= 7603 1
+ 2812 0
s 7606
+ 4599 0
s 7608
= 7609 193
add0 2812
law 7611
refl 7607
law 7613
subst 7610 7606 2812 7612 7614
addS 2812 0
law 7616
subst 7605 7607 7602 7615 7617
refl 7588
law 7619
subst 7604 7588 7602 7618 7620
= 2996 193
refl 7551
law 7623
subst 7622 148 2812 7596 7624
subst 7581 7602 7588 7621 7625
subst 7581 7588 7585 7593 7626
subst 7581 7585 7577 7601 7627
mp 7580 7584 7628
mp 7564 7579 7629
+ 146 17
+ 7631 1
= 7632 7514
imp 7633 89
all 7634
imp 7635 89
= 7556 7631
imp 7637 89
all 7638
imp 7639 89
+ 3055 112
= 7570 7641
imp 7642 89
all 7643
imp 7644 89
+ 7641 1
= 7646 5
imp 7647 89
all 7648
imp 7649 89
imp 7650 7574
imp 7645 7651
+ 3171 51
+ 7653 1
= 7654 17
imp 7655 89
all 7656
imp 7657 89
= 7654 5
imp 7659 89
all 7660
imp 7661 89
imp 108 7662
imp 7658 7663
all 7664
+ 148 5
spec 125 7577 3729
spec 7665 7666 7667
spec 7652 2471 7668
= 147 146
imp 7670 89
all 7671
imp 7672 89
+ 3055 1
= 7674 3055
imp 7675 89
all 7676
imp 7677 89
+ 3055 5
= 7570 7679
imp 7680 89
all 7681
imp 7682 89
imp 235 7683
imp 7678 7684
+ 3171 1
= 7686 3171
imp 7687 89
all 7688
imp 7689 89
+ 3171 17
+ 7691 1
+ 3171 5
= 7692 7693
imp 7694 89
all 7695
imp 7696 89
imp 108 7697
imp 7690 7698
all 7699
+ 4861 1
= 7701 112
imp 7702 89
all 7703
imp 7704 89
+ 4861 17
+ 7706 1
= 7707 135
imp 7708 89
all 7709
imp 7710 89
imp 108 7711
imp 7705 7712
all 7713
all 7714
spec 144 148 3729
spec 7715 148 7716
spec 7700 51 7717
spec 7685 5 7718
spec 92 148 3729
mp 7673 7719 7720
mp 319 7721 3729
mp 7640 7669 7722
= 7666 2471
= 7631 1
imp 7725 7650
spec 110 7666 3729
spec 7726 2471 7727
+ 5 2812
= 1 7514
= 7514 1
* 4606 5
* 7170 17
= 7733 1
+ 240 148
+ 5669 146
= 7736 1
+ 5 148
+ 17 146
= 7739 25
refl 7738
law 7741
subst 7740 148 2812 7596 7742
+ 1 146
= 7736 7744
refl 7735
law 7746
subst 7745 240 5 5723 7747
subst 7737 7738 7729 7743 7748
* 7170 1
+ 55 6303
= 7750 7751
spec 4106 112 4107
spec 7752 5 7753
subst 7734 7735 7729 7749 7754
* 1 17
= 7514 7756
= 633 1
+ 1 127
= 128 7759
spec 15 112 3729
spec 7760 51 7761
= 1 7182
= 7182 1
+ 127 0
s 7765
= 7766 193
add0 112
law 7768
refl 4663
law 7770
subst 7767 4662 112 7769 7771
addS 112 0
law 7773
subst 7764 4663 373 7772 7774
refl 4657
law 7776
subst 7763 4657 373 7775 7777
subst 7758 4657 4606 7762 7778
refl 2471
law 7780
subst 7757 373 4606 7779 7781
subst 7731 7732 7729 7755 7782
subst 7730 2471 7729 7783 7781
+ 2812 5
spec 7591 5 7592
= 7631 42
refl 7666
law 7788
subst 7787 148 2812 7596 7789
subst 7725 7785 7729 7786 7790
subst 7725 7729 2471 7784 7791
mp 7724 7728 7792
mp 7636 7723 7793
mp 7560 7630 7794
mp 7523 7554 7795
= 7529 5770
imp 7797 89
all 7798
imp 7799 89
imp 121 7800
imp 1560 7801
* 861 17
+ 7803 1
= 7804 7088
imp 7805 89
all 7806
imp 7807 89
imp 108 7808
imp 2260 7809
all 7810
* 1038 17
+ 7812 1
= 7813 148
imp 7814 89
all 7815
imp 7816 89
imp 108 7817
imp 6034 7818
all 7819
all 7820
spec 157 373 3729
spec 7821 17 7822
spec 7811 5 7823
spec 7802 1 7824
mp 1865 7825 3729
mp 108 7826 3729
mp 7519 7796 7827
intro 7828
intro 7829
intro 7830
gen 7831
gen 7832
gen 7833
gen 7834
mp 3008 7513 7835
intro 7836
s 872
+ 7838 1
= 7839 112
imp 7840 89
all 7841
imp 7842 89
imp 7843 1561
= 113 872
imp 7845 89
all 7846
imp 7847 89
= 1871 5931
s 1257
= 169 7850
imp 7851 89
all 7852
imp 7853 89
imp 7854 924
all 7855
all 7856
s 1687
* 7858 5
s 7859
= 1002 7860
imp 7861 89
all 7862
imp 7863 89
* 1 7860
+ 7865 274
= 17 7866
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7864 7871
imp 7872 89
imp 7873 89
imp 7857 7874
imp 7875 89
imp 7876 89
imp 254 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7885 1923
imp 7886 89
imp 7887 89
imp 7849 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7848 7902
imp 7903 89
imp 7844 7904
imp 7905 89
imp 5885 2975
all 7907
all 7908
= 737 5891
imp 7910 89
all 7911
imp 7912 89
+ 5896 112
= 17 7914
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 7913 7919
imp 7920 89
imp 7921 89
imp 7909 7922
imp 7923 89
imp 7924 89
imp 254 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
imp 7933 108
imp 7906 7934
all 7935
all 7936
all 7937
imp 2994 7938
all 7939
imp 5805 1561
= 113 51
imp 7942 89
all 7943
imp 7944 89
= 1871 51
imp 3210 924
all 7947
all 7948
= 1002 3215
imp 7950 89
all 7951
imp 7952 89
+ 3220 274
= 17 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7953 7959
imp 7960 89
imp 7961 89
imp 7949 7962
imp 7963 89
imp 7964 89
imp 254 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 1923
imp 7974 89
imp 7975 89
imp 7946 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7945 7990
imp 7991 89
imp 7941 7992
imp 7993 89
imp 258 2975
all 7995
all 7996
imp 7997 1430
imp 7998 89
imp 7999 89
imp 254 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
imp 8008 108
imp 7994 8009
all 8010
all 8011
all 8012
ind 2994
= 25 51
imp 8015 89
all 8016
imp 8017 89
imp 235 121
imp 7945 8019
= 128 17
imp 8021 89
all 8022
imp 8023 89
imp 108 707
imp 8024 8025
all 8026
spec 125 5 3729
spec 8027 51 8028
spec 8020 1 8029
imp 1472 2859
all 8031
all 8032
= 239 1477
imp 8034 89
all 8035
imp 8036 89
+ 1482 51
= 17 8038
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
imp 8037 8043
imp 8044 89
imp 8045 89
imp 8033 8046
imp 8047 89
imp 8048 89
imp 254 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
= 239 127
imp 8058 89
all 8059
imp 8060 89
imp 8061 2480
= 128 51
imp 8063 89
all 8064
imp 8065 89
= 1567 51
imp 7973 2490
imp 8068 89
imp 8069 89
imp 8067 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8066 8084
imp 8085 89
imp 8062 8086
imp 8087 89
imp 1069 2859
all 8089
all 8090
imp 8091 1088
imp 8092 89
imp 8093 89
imp 254 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 121
imp 8088 8103
imp 3146 1561
= 2262 51
imp 8106 89
all 8107
imp 8108 89
= 2267 51
imp 7973 3552
imp 8111 89
imp 8112 89
imp 8110 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
imp 8109 8127
imp 8128 89
imp 8105 8129
imp 8130 89
imp 1034 2859
all 8132
all 8133
imp 8134 5400
imp 8135 89
imp 8136 89
imp 254 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 108
imp 8131 8146
all 8147
imp 8033 1491
imp 8149 89
imp 8150 89
imp 254 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8159 108
imp 7994 8160
all 8161
all 8162
spec 2842 51 3729
spec 8163 17 8164
spec 8148 5 8165
spec 8104 51 8166
mp 7994 8167 3729
spec 2888 17 3729
mp 8057 8168 8169
mp 8018 8030 8170
= 51 1
imp 8172 235
spec 110 51 3729
spec 8173 1 8174
imp 8008 1442
spec 2437 238 3729
spec 8176 1 8177
mp 8008 8178 3729
subst 4344 1 51 8179 4364
mp 8172 8175 8180
mp 235 8171 8181
intro 8182
intro 8183
gen 8184
gen 8185
gen 8186
mp 8013 8014 8187
= 5 4117
imp 8189 89
imp 5411 8190
imp 8191 89
imp 8192 89
all 8193
imp 5924 2975
all 8195
all 8196
= 737 5933
imp 8198 89
all 8199
imp 8200 89
+ 5938 112
= 17 8202
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
imp 8201 8207
imp 8208 89
imp 8209 89
imp 8197 8210
imp 8211 89
imp 8212 89
imp 254 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 5458 4729
imp 8222 89
imp 8223 89
imp 254 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 8190
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8221 8237
imp 865 2975
all 8239
all 8240
imp 8241 1457
imp 8242 89
imp 8243 89
imp 254 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 5289 8190
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
imp 8252 8257
all 8258
spec 2759 238 3729
spec 8259 112 8260
spec 8238 1 8261
mp 7933 8262 3729
imp 5147 89
spec 198 112 3729
mp 8264 8265 3729
+ 5931 1
= 8267 17
imp 8268 89
all 8269
imp 8270 89
imp 8271 191
= 25 1038
imp 8273 89
all 8274
imp 8275 89
= 1133 1611
s 1211
= 169 8278
imp 8279 89
all 8280
imp 8281 89
imp 8282 924
all 8283
all 8284
s 1220
* 8286 5
s 8287
= 1002 8288
imp 8289 89
all 8290
imp 8291 89
* 1 8288
+ 8293 274
= 17 8294
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 8292 8299
imp 8300 89
imp 8301 89
imp 8285 8302
imp 8303 89
imp 8304 89
imp 254 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
imp 8313 1835
imp 8314 89
imp 8315 89
imp 8277 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 8276 8330
imp 8331 89
imp 8272 8332
imp 8333 89
imp 8334 89
all 8335
+ 5161 1
= 8337 17
imp 8338 89
all 8339
imp 8340 89
imp 8341 191
= 25 1003
imp 8343 89
all 8344
imp 8345 89
= 1133 1576
v n16
s 8348
= 169 8349
imp 8350 89
all 8351
imp 8352 89
imp 8353 924
all 8354
all 8355
s 1248
s 8357
* 8358 5
s 8359
= 1002 8360
imp 8361 89
all 8362
imp 8363 89
* 1 8360
+ 8365 274
= 17 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 8364 8371
imp 8372 89
imp 8373 89
imp 8356 8374
imp 8375 89
imp 8376 89
imp 254 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 1835
imp 8386 89
imp 8387 89
imp 8347 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 8346 8402
imp 8403 89
imp 8342 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
spec 2141 635 3729
spec 8409 1 8410
= 8337 373
imp 8412 89
all 8413
imp 8414 89
imp 8415 191
= 737 1003
imp 8417 89
all 8418
imp 8419 89
= 2012 1576
imp 8385 2051
imp 8422 89
imp 8423 89
imp 8421 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8420 8438
imp 8439 89
imp 8416 8440
imp 8441 89
imp 8442 89
all 8443
+ 2021 1
= 8445 17
imp 8446 89
all 8447
imp 8448 89
imp 8449 191
= 25 1143
imp 8451 89
all 8452
imp 8453 89
= 1133 1257
v n17
s 8456
= 169 8457
imp 8458 89
all 8459
imp 8460 89
imp 8461 924
all 8462
all 8463
s 8278
* 8465 5
s 8466
= 1002 8467
imp 8468 89
all 8469
imp 8470 89
* 1 8467
+ 8472 274
= 17 8473
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 8471 8478
imp 8479 89
imp 8480 89
imp 8464 8481
imp 8482 89
imp 8483 89
imp 254 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 8492 1835
imp 8493 89
imp 8494 89
imp 8455 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
imp 8454 8509
imp 8510 89
imp 8450 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
spec 2141 861 3729
spec 8516 6 8517
= 8 584
imp 8519 89
all 8520
imp 8521 89
= 8337 112
imp 8523 89
all 8524
imp 8525 89
imp 8526 1561
= 113 1003
imp 8528 89
all 8529
imp 8530 89
= 1871 1576
imp 8385 1923
imp 8533 89
imp 8534 89
imp 8532 8535
imp 8536 89
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8531 8549
imp 8550 89
imp 8527 8551
imp 8552 89
s 5161
+ 8554 1
= 8555 373
imp 8556 89
all 8557
imp 8558 89
= 274 0
imp 8559 8560
= 737 5161
imp 8562 89
all 8563
imp 8564 89
= 2012 1758
s 8349
= 169 8567
imp 8568 89
all 8569
imp 8570 89
imp 8571 924
all 8572
all 8573
s 8358
* 8575 5
s 8576
= 1002 8577
imp 8578 89
all 8579
imp 8580 89
* 1 8577
+ 8582 274
= 17 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8581 8588
imp 8589 89
imp 8590 89
imp 8574 8591
imp 8592 89
imp 8593 89
imp 254 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
* 59 795
= 8603 17
imp 8604 89
imp 1099 8605
imp 8606 89
imp 8607 89
imp 2048 8608
imp 8609 89
imp 8610 89
imp 8602 8611
imp 8612 89
imp 8613 89
imp 8566 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8565 8628
imp 8629 89
imp 8561 8630
imp 8631 89
s 2021
+ 8633 1
= 8634 633
imp 8635 89
all 8636
imp 8637 89
= 584 0
imp 8638 8639
= 634 2021
imp 8641 89
all 8642
imp 8643 89
= 1678 7850
s 8457
= 169 8646
imp 8647 89
all 8648
imp 8649 89
imp 8650 924
all 8651
all 8652
s 8465
* 8654 5
s 8655
= 1002 8656
imp 8657 89
all 8658
imp 8659 89
* 1 8656
+ 8661 274
= 17 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 8660 8667
imp 8668 89
imp 8669 89
imp 8653 8670
imp 8671 89
imp 8672 89
imp 254 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
* 59 994
= 8682 17
imp 8683 89
imp 1099 8684
imp 8685 89
imp 8686 89
imp 1714 8687
imp 8688 89
imp 8689 89
imp 8681 8690
imp 8691 89
imp 8692 89
imp 8645 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8644 8707
imp 8708 89
imp 8640 8709
imp 8710 89
= 8445 127
imp 8712 89
all 8713
imp 8714 89
imp 8715 2480
= 128 1143
imp 8717 89
all 8718
imp 8719 89
= 1567 1257
imp 8492 2490
imp 8722 89
imp 8723 89
imp 8721 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8720 8738
imp 8739 89
imp 8716 8740
imp 8741 89
= 8445 633
imp 8743 89
all 8744
imp 8745 89
imp 8746 191
= 634 1143
imp 8748 89
all 8749
imp 8750 89
= 1678 1257
imp 8492 1721
imp 8753 89
imp 8754 89
imp 8752 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 8751 8769
imp 8770 89
imp 8747 8771
imp 8772 89
= 584 25
imp 8773 8774
imp 8742 8775
imp 8711 8776
+ 7858 1
= 8778 635
imp 8779 89
all 8780
imp 8781 89
= 591 0
imp 8782 8783
= 1002 1687
imp 8785 89
all 8786
imp 8787 89
+ 1003 112
= 8789 8286
v n18
s 8791
s 8792
= 169 8793
imp 8794 89
all 8795
imp 8796 89
imp 8797 924
all 8798
all 8799
s 8567
* 8801 5
s 8802
= 1002 8803
imp 8804 89
all 8805
imp 8806 89
* 1 8803
+ 8808 274
= 17 8809
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
imp 8807 8814
imp 8815 89
imp 8816 89
imp 8800 8817
imp 8818 89
imp 8819 89
imp 254 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
= 634 1760
imp 8829 89
all 8830
imp 8831 89
+ 1765 127
= 17 8833
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 8832 8838
imp 8839 89
imp 8840 89
imp 1757 8841
imp 8842 89
imp 8843 89
imp 254 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
* 59 1135
= 8853 17
imp 8854 89
imp 1099 8855
imp 8856 89
imp 8857 89
imp 8852 8858
imp 8859 89
imp 8860 89
imp 8828 8861
imp 8862 89
imp 8863 89
imp 8790 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 8788 8878
imp 8879 89
imp 8784 8880
imp 8881 89
+ 1687 1
= 8883 274
imp 8884 89
all 8885
imp 8886 89
imp 8887 1561
= 2262 1611
imp 8889 89
all 8890
imp 8891 89
= 2267 1220
= 169 8792
imp 8894 89
all 8895
imp 8896 89
imp 8897 924
all 8898
all 8899
* 8567 5
s 8901
= 1002 8902
imp 8903 89
all 8904
imp 8905 89
* 1 8902
+ 8907 274
= 17 8908
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 8906 8913
imp 8914 89
imp 8915 89
imp 8900 8916
imp 8917 89
imp 8918 89
imp 254 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 3552
imp 8928 89
imp 8929 89
imp 8893 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8892 8944
imp 8945 89
imp 8888 8946
imp 8947 89
= 8883 635
imp 8949 89
all 8950
imp 8951 89
imp 8952 191
= 1002 1611
imp 8954 89
all 8955
imp 8956 89
= 8789 1220
imp 8852 1718
imp 8959 89
imp 8960 89
imp 8927 8961
imp 8962 89
imp 8963 89
imp 8958 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 8957 8978
imp 8979 89
imp 8953 8980
imp 8981 89
= 591 8
imp 8982 8983
imp 8948 8984
imp 8882 8985
all 8986
s 1758
+ 8988 1
= 8989 861
imp 8990 89
all 8991
imp 8992 89
imp 8993 2480
= 2256 1758
imp 8995 89
all 8996
imp 8997 89
+ 1143 112
= 8999 8358
v n19
s 9001
s 9002
= 169 9003
imp 9004 89
all 9005
imp 9006 89
imp 9007 924
all 9008
all 9009
s 8646
* 9011 5
s 9012
= 1002 9013
imp 9014 89
all 9015
imp 9016 89
* 1 9013
+ 9018 274
= 17 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 9017 9024
imp 9025 89
imp 9026 89
imp 9010 9027
imp 9028 89
imp 9029 89
imp 254 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
= 169 8357
imp 9039 89
all 9040
imp 9041 89
imp 9042 924
all 9043
all 9044
* 7850 5
s 9046
= 634 9047
imp 9048 89
all 9049
imp 9050 89
* 1 9047
+ 9052 127
= 17 9053
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 9051 9058
imp 9059 89
imp 9060 89
imp 9045 9061
imp 9062 89
imp 9063 89
imp 254 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 2487
imp 9073 89
imp 9074 89
imp 9038 9075
imp 9076 89
imp 9077 89
imp 9000 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 8998 9092
imp 9093 89
imp 8994 9094
imp 9095 89
+ 1758 1
= 9097 584
imp 9098 89
all 9099
imp 9100 89
imp 9101 1561
= 1204 1576
imp 9103 89
all 9104
imp 9105 89
= 1209 8357
= 169 9002
imp 9108 89
all 9109
imp 9110 89
imp 9111 924
all 9112
all 9113
* 8646 5
s 9115
= 1002 9116
imp 9117 89
all 9118
imp 9119 89
* 1 9116
+ 9121 274
= 17 9122
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
imp 9120 9127
imp 9128 89
imp 9129 89
imp 9114 9130
imp 9131 89
imp 9132 89
imp 254 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 1284 1644
imp 9142 89
imp 9143 89
imp 9141 9144
imp 9145 89
imp 9146 89
imp 9107 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9106 9161
imp 9162 89
imp 9102 9163
imp 9164 89
= 9097 861
imp 9166 89
all 9167
imp 9168 89
imp 9169 191
= 2256 1576
imp 9171 89
all 9172
imp 9173 89
= 8999 8357
imp 9072 1718
imp 9176 89
imp 9177 89
imp 9141 9178
imp 9179 89
imp 9180 89
imp 9175 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
all 9193
imp 9194 89
imp 9174 9195
imp 9196 89
imp 9170 9197
imp 9198 89
imp 9199 2915
imp 9165 9200
imp 9096 9201
all 9202
all 9203
s 7850
+ 9205 1
= 9206 633
imp 9207 89
all 9208
imp 9209 89
imp 9210 2480
= 634 7850
imp 9212 89
all 9213
imp 9214 89
= 1678 8465
v n20
s 9217
s 9218
= 169 9219
imp 9220 89
all 9221
imp 9222 89
imp 9223 924
all 9224
all 9225
s 8793
* 9227 5
s 9228
= 1002 9229
imp 9230 89
all 9231
imp 9232 89
* 1 9229
+ 9234 274
= 17 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 9233 9240
imp 9241 89
imp 9242 89
imp 9226 9243
imp 9244 89
imp 9245 89
imp 254 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 2893
imp 9255 89
imp 9256 89
imp 9216 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9215 9271
imp 9272 89
imp 9211 9273
imp 9274 89
+ 7850 1
= 9276 127
imp 9277 89
all 9278
imp 9279 89
imp 9280 1561
= 128 1257
imp 9282 89
all 9283
imp 9284 89
= 1567 8278
= 169 9218
imp 9287 89
all 9288
imp 9289 89
imp 9290 924
all 9291
all 9292
* 8793 5
s 9294
= 1002 9295
imp 9296 89
all 9297
imp 9298 89
* 1 9295
+ 9300 274
= 17 9301
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 9299 9306
imp 9307 89
imp 9308 89
imp 9293 9309
imp 9310 89
imp 9311 89
imp 254 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9320 1647
imp 9321 89
imp 9322 89
imp 9286 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9285 9337
imp 9338 89
imp 9281 9339
imp 9340 89
= 9276 633
imp 9342 89
all 9343
imp 9344 89
imp 9345 191
= 634 1257
imp 9347 89
all 9348
imp 9349 89
= 1678 8278
imp 9320 1721
imp 9352 89
imp 9353 89
imp 9351 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9350 9368
imp 9369 89
imp 9346 9370
imp 9371 89
imp 9372 2915
imp 9341 9373
imp 9275 9374
all 9375
all 9376
all 9377
spec 2922 1038 3729
spec 9378 17 9379
spec 9204 274 9380
spec 8987 5 9381
spec 8777 1 9382
= 8634 5
imp 9384 89
all 9385
imp 9386 89
imp 9387 8639
= 8 2021
imp 9389 89
all 9390
imp 9391 89
= 992 7850
imp 1065 8687
imp 9394 89
imp 9395 89
imp 8681 9396
imp 9397 89
imp 9398 89
imp 9393 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9392 9413
imp 9414 89
imp 9388 9415
imp 9416 89
subst 9417 584 168 3729 3729
mp 8632 9383 9418
mp 8553 9419 3729
mp 8442 9420 3729
subst 5601 274 8 9421 5603
+ 112 17
+ 9423 1
= 9424 5
imp 9425 89
all 9426
imp 9427 89
* 112 238
= 1 274
refl 127
law 9431
subst 9430 127 9429 3729 9432
* 127 238
= 19 9434
imp 9435 89
all 9436
imp 9437 89
= 19 18
imp 9439 89
all 9440
imp 9441 89
= 9424 9423
imp 9443 89
all 9444
imp 9445 89
imp 9428 9428
imp 9446 9447
+ 992 1
= 9449 17
imp 9450 89
all 9451
imp 9452 89
= 9449 5
imp 9454 89
all 9455
imp 9456 89
imp 108 9457
imp 9453 9458
all 9459
spec 125 8 3729
spec 9460 8 9461
spec 9448 9429 9462
= 8 8
= 18 1
imp 9465 9428
spec 110 8 3729
spec 9466 8 9467
refl 8
law 9469
mp 9464 9468 9470
mp 9442 9463 9471
+ 127 127
+ 9473 1
= 9474 9434
imp 9475 89
all 9476
imp 9477 89
= 19 9473
imp 9479 89
all 9480
imp 9481 89
+ 274 274
= 9424 9483
imp 9484 89
all 9485
imp 9486 89
+ 9483 1
= 9488 5
imp 9489 89
all 9490
imp 9491 89
imp 9492 9428
imp 9487 9493
+ 112 112
spec 9460 9495 9461
spec 9494 9429 9496
= 25 127
imp 9498 89
all 9499
imp 9500 89
= 113 274
imp 9502 89
all 9503
imp 9504 89
= 9424 547
imp 9506 89
all 9507
imp 9508 89
imp 108 9509
imp 9505 9510
= 128 584
imp 9512 89
all 9513
imp 9514 89
+ 584 5
= 134 9516
imp 9517 89
all 9518
imp 9519 89
imp 108 9520
imp 9515 9521
all 9522
= 2262 112
imp 9524 89
all 9525
imp 9526 89
+ 274 17
+ 9528 1
= 9529 135
imp 9530 89
all 9531
imp 9532 89
imp 108 9533
imp 9527 9534
all 9535
all 9536
spec 144 5 3729
spec 9537 112 9538
spec 9523 1 9539
spec 9511 112 9540
= 2256 1613
imp 9542 89
all 9543
imp 9544 89
+ 1618 584
= 17 9546
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 9545 9551
imp 9552 89
imp 9553 89
imp 5537 9554
imp 9555 89
imp 9556 89
imp 254 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 1572 2975
all 9566
all 9567
= 737 1578
imp 9569 89
all 9570
imp 9571 89
+ 1583 112
= 17 9573
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
imp 9572 9578
imp 9579 89
imp 9580 89
imp 9568 9581
imp 9582 89
imp 9583 89
imp 254 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
imp 9592 121
imp 8742 9593
imp 1252 2975
all 9595
all 9596
= 737 1259
imp 9598 89
all 9599
imp 9600 89
+ 1264 112
= 17 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 9601 9607
imp 9608 89
imp 9609 89
imp 9597 9610
imp 9611 89
imp 9612 89
imp 254 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9621 108
imp 8948 9622
all 9623
= 9097 112
imp 9625 89
all 9626
imp 9627 89
imp 9628 1561
= 113 1576
imp 9630 89
all 9631
imp 9632 89
= 1871 8357
imp 9141 1923
imp 9635 89
imp 9636 89
imp 9634 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9633 9651
imp 9652 89
imp 9629 9653
imp 9654 89
imp 1215 2975
all 9656
all 9657
= 737 1222
imp 9659 89
all 9660
imp 9661 89
+ 1227 112
= 17 9663
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
imp 9662 9668
imp 9669 89
imp 9670 89
imp 9658 9671
imp 9672 89
imp 9673 89
imp 254 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 9682 108
imp 9655 9683
all 9684
all 9685
spec 9686 17 3729
spec 9624 5 9687
spec 9594 112 9688
mp 8553 9689 3729
mp 9565 9690 3729
mp 9501 9541 9691
imp 8746 1561
imp 8492 2515
imp 9694 89
imp 9695 89
imp 8752 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
imp 8751 9710
imp 9711 89
imp 9693 9712
imp 9713 89
imp 9592 108
imp 9714 9715
imp 8952 1561
imp 8852 1644
imp 9718 89
imp 9719 89
imp 8927 9720
imp 9721 89
imp 9722 89
imp 8958 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 8957 9737
imp 9738 89
imp 9717 9739
imp 9740 89
imp 9741 9622
all 9742
spec 9686 168 3729
spec 9743 1 9744
spec 9716 112 9745
mp 8442 9746 3729
mp 9565 9747 3729
mp 436 9692 9748
mp 9482 9497 9749
= 9495 9429
= 9473 1
imp 9752 9492
spec 110 9495 3729
spec 9753 9429 9754
= 1 9434
= 9434 1
* 112 3962
* 127 3962
= 9759 1
* 112 51
+ 9761 9761
+ 4614 4614
= 9763 1
+ 112 9761
+ 127 4614
= 9766 128
spec 53 112 3729
refl 9765
law 9769
subst 9767 9761 112 9768 9770
+ 1 4614
= 9763 9772
refl 9762
law 9774
subst 9773 9761 112 9768 9775
subst 9764 9765 9495 9771 9776
* 127 231
+ 4614 6303
= 9778 9779
* 274 8
+ 7088 4622
= 9781 9782
all 9783
spec 74 112 3729
spec 9784 51 9785
spec 9780 51 9786
subst 9760 9762 9495 9777 9787
= 9434 6303
refl 9429
law 9790
subst 9789 238 3962 4043 9791
subst 9757 9758 9495 9788 9792
subst 9756 9429 9495 9793 9791
mp 9751 9755 9794
mp 9478 9750 9795
mp 9438 9472 9796
subst 9428 9429 127 9433 9797
subst 8522 8 274 9422 9798
mp 6218 3729 9799
intro 9800
gen 9801
mp 8444 8518 9802
intro 9803
dne 9804
mp 2541 3729 9805
intro 9806
gen 9807
mp 8336 8411 9808
intro 9809
dne 9810
mp 132 3729 9811
intro 9812
gen 9813
mp 5095 8266 9814
intro 9815
dne 9816
mp 117 3729 9817
intro 9818
= 1 112
s 1743
+ 9821 1
= 9822 0
imp 9823 89
all 9824
imp 9825 89
imp 9826 1331
= 2 1743
imp 9828 89
all 9829
imp 9830 89
= 1333 5161
= 169 8286
imp 9833 89
all 9834
imp 9835 89
imp 9836 924
all 9837
all 9838
* 8988 5
s 9840
= 1002 9841
imp 9842 89
all 9843
imp 9844 89
* 1 9841
+ 9846 274
= 17 9847
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 9845 9852
imp 9853 89
imp 9854 89
imp 9839 9855
imp 9856 89
imp 9857 89
imp 254 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 9866 1391
imp 9867 89
imp 9868 89
imp 9832 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9831 9883
imp 9884 89
imp 9827 9885
imp 9886 89
imp 9826 2480
imp 1382 2487
imp 9889 89
imp 9890 89
imp 9866 9891
imp 9892 89
imp 9893 89
imp 9832 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 9831 9908
imp 9909 89
imp 9888 9910
imp 9911 89
s 5889
+ 9913 1
= 9914 0
imp 9915 89
all 9916
imp 9917 89
imp 9918 5147
= 2 5889
imp 9920 89
all 9921
imp 9922 89
= 1333 2021
= 169 8358
imp 9925 89
all 9926
imp 9927 89
imp 9928 924
all 9929
all 9930
* 9205 5
s 9932
= 1002 9933
imp 9934 89
all 9935
imp 9936 89
* 1 9933
+ 9938 274
= 17 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 9937 9944
imp 9945 89
imp 9946 89
imp 9931 9947
imp 9948 89
imp 9949 89
imp 254 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 1382 5194
imp 9959 89
imp 9960 89
imp 9958 9961
imp 9962 89
imp 9963 89
imp 9924 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9923 9978
imp 9979 89
imp 9919 9980
imp 9981 89
imp 9918 191
imp 9958 2370
imp 9984 89
imp 9985 89
imp 9924 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 9923 10000
imp 10001 89
imp 9983 10002
imp 10003 89
= 112 1
imp 10004 10005
imp 9982 10006
s 5931
+ 10008 1
= 10009 0
imp 10010 89
all 10011
imp 10012 89
imp 10013 1561
= 2 5931
imp 10015 89
all 10016
imp 10017 89
= 1333 1687
= 169 8465
imp 10020 89
all 10021
imp 10022 89
imp 10023 924
all 10024
all 10025
s 8286
* 10027 5
s 10028
= 1002 10029
imp 10030 89
all 10031
imp 10032 89
* 1 10029
+ 10034 274
= 17 10035
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
imp 10033 10040
imp 10041 89
imp 10042 89
imp 10026 10043
imp 10044 89
imp 10045 89
imp 254 10046
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 1382 1644
imp 10055 89
imp 10056 89
imp 10054 10057
imp 10058 89
imp 10059 89
imp 10019 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10018 10074
imp 10075 89
imp 10014 10076
imp 10077 89
imp 10013 191
imp 10054 2370
imp 10080 89
imp 10081 89
imp 10019 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 10018 10096
imp 10097 89
imp 10079 10098
imp 10099 89
imp 10100 104
imp 10078 10101
all 10102
= 8555 112
imp 10104 89
all 10105
imp 10106 89
imp 10107 1561
= 113 5161
imp 10109 89
all 10110
imp 10111 89
= 1871 1758
imp 8602 1923
imp 10114 89
imp 10115 89
imp 10113 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10112 10130
imp 10131 89
imp 10108 10132
imp 10133 89
imp 10107 191
imp 8602 1948
imp 10136 89
imp 10137 89
imp 10113 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10112 10152
imp 10153 89
imp 10135 10154
imp 10155 89
imp 10156 104
imp 10134 10157
all 10158
all 10159
spec 1974 872 3729
spec 10160 0 10161
spec 10103 17 10162
spec 10007 51 10163
= 9914 5
imp 10165 89
all 10166
imp 10167 89
imp 10168 5147
= 8 5889
imp 10170 89
all 10171
imp 10172 89
= 992 2021
imp 1065 5194
imp 10175 89
imp 10176 89
imp 9958 10177
imp 10178 89
imp 10179 89
imp 10174 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10173 10194
imp 10195 89
imp 10169 10196
imp 10197 89
subst 10198 112 0 3729 3729
mp 9912 10164 10199
spec 1412 872 3729
mp 9887 10200 10201
refl 17
law 10203
subst 9820 17 51 10202 10204
= 634 5933
imp 10206 89
all 10207
imp 10208 89
+ 5938 127
= 17 10210
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
imp 10209 10215
imp 10216 89
imp 10217 89
imp 8197 10218
imp 10219 89
imp 10220 89
imp 254 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 5157 2975
all 10230
all 10231
= 737 5163
imp 10233 89
all 10234
imp 10235 89
+ 5168 112
= 17 10237
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10236 10242
imp 10243 89
imp 10244 89
imp 10232 10245
imp 10246 89
imp 10247 89
imp 254 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 235
imp 3937 235
all 10258
spec 2927 238 3729
mp 3735 10260 3744
spec 10259 633 10261
spec 10257 5 10262
mp 10229 10263 3729
subst 354 51 17 10205 10264
mp 117 3729 10265
intro 10266
mp 8264 9819 10267
intro 10268
dne 10269
intro 10270
mp 8189 3729 3729
intro 10272
intro 10273
mp 8191 3729 10274
intro 10275
dne 10276
mp 8189 10271 10277
intro 10278
mp 5411 3729 3729
intro 10280
intro 10281
mp 8191 3729 10282
intro 10283
dne 10284
mp 5411 10279 10285
intro 10286
mp 8192 10287 3729
mp 117 3729 10288
intro 10289
gen 10290
mp 8194 8263 10291
intro 10292
dne 10293
intro 10294
intro 10295
gen 10296
gen 10297
gen 10298
intro 10299
gen 10300
mp 7940 8188 10301
mp 2995 7837 10302
intro 10303
imp 2718 235
all 10305
imp 2925 10306
all 10307
imp 2435 235
all 10309
ind 2925
spec 92 51 3729
subst 235 51 1 4365 10312
intro 10313
gen 10314
mp 10310 10311 10315
subst 4561 5 2749 5064 4563
spec 326 1 3729
spec 325 112 10318
imp 4404 235
spec 10320 1 3729
mp 2748 10321 5072
mp 235 10319 10322
mp 432 10323 3729
subst 235 2749 5 10317 10324
mp 319 3729 10325
intro 10326
gen 10327
mp 2755 4471 10328
intro 10329
dne 10330
intro 10331
gen 10332
intro 10333
gen 10334
mp 10308 10316 10335
intro 10336
gen 10337
mp 2928 10304 10338
intro 10339
+ 5889 1
= 10341 635
imp 10342 89
all 10343
imp 10344 89
imp 10345 5147
= 1002 861
imp 10347 89
all 10348
imp 10349 89
= 8789 1143
= 1002 9047
imp 10352 89
all 10353
imp 10354 89
+ 9052 274
= 17 10356
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
imp 10355 10361
imp 10362 89
imp 10363 89
imp 9045 10364
imp 10365 89
imp 10366 89
imp 254 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
imp 8852 5194
imp 10376 89
imp 10377 89
imp 10375 10378
imp 10379 89
imp 10380 89
imp 10351 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10350 10395
imp 10396 89
imp 10346 10397
imp 10398 89
imp 10345 191
imp 10375 8961
imp 10401 89
imp 10402 89
imp 10351 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
imp 10350 10417
imp 10418 89
imp 10400 10419
imp 10420 89
imp 10421 10005
imp 10399 10422
= 8267 861
imp 10424 89
all 10425
imp 10426 89
imp 10427 1561
= 2256 1038
imp 10429 89
all 10430
imp 10431 89
= 8999 1611
imp 9072 1644
imp 10434 89
imp 10435 89
imp 8313 10436
imp 10437 89
imp 10438 89
imp 10433 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10432 10453
imp 10454 89
imp 10428 10455
imp 10456 89
imp 10427 191
imp 8313 9178
imp 10459 89
imp 10460 89
imp 10433 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 10432 10475
imp 10476 89
imp 10458 10477
imp 10478 89
imp 10479 104
imp 10457 10480
all 10481
imp 8526 191
imp 8385 1948
imp 10484 89
imp 10485 89
imp 8532 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 8531 10500
imp 10501 89
imp 10483 10502
imp 10503 89
imp 10504 104
imp 8553 10505
all 10506
all 10507
spec 1974 633 3729
spec 10508 373 10509
spec 10482 17 10510
spec 10423 8 10511
mp 2914 10512 3729
imp 2260 2480
imp 2316 2487
imp 10515 89
imp 10516 89
imp 2292 10517
imp 10518 89
imp 10519 89
imp 2268 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 2266 10534
imp 10535 89
imp 10514 10536
imp 10537 89
= 2256 635
imp 10539 89
all 10540
imp 10541 89
imp 10542 191
= 1002 584
imp 10544 89
all 10545
imp 10546 89
= 8789 795
imp 2292 8961
imp 10549 89
imp 10550 89
imp 10548 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10547 10565
imp 10566 89
imp 10543 10567
imp 10568 89
= 25 0
imp 10345 10570
* 59 3058
= 10572 17
imp 10573 89
imp 1099 10574
imp 10575 89
imp 10576 89
imp 8852 10577
imp 10578 89
imp 10579 89
imp 10375 10580
imp 10581 89
imp 10582 89
imp 10351 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
imp 10350 10597
imp 10598 89
imp 10571 10599
imp 10600 89
imp 10569 10601
imp 10538 10602
imp 1201 1561
imp 1247 9144
imp 10605 89
imp 10606 89
imp 1210 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
all 10619
imp 10620 89
imp 1208 10621
imp 10622 89
imp 10604 10623
imp 10624 89
= 1197 861
imp 10626 89
all 10627
imp 10628 89
imp 10629 191
= 2256 591
imp 10631 89
all 10632
imp 10633 89
= 8999 994
imp 1247 9178
imp 10636 89
imp 10637 89
imp 10635 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10634 10652
imp 10653 89
imp 10630 10654
imp 10655 89
imp 10427 216
imp 9072 1792
imp 10658 89
imp 10659 89
imp 8313 10660
imp 10661 89
imp 10662 89
imp 10433 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10432 10677
imp 10678 89
imp 10657 10679
imp 10680 89
imp 10656 10681
imp 10625 10682
all 10683
+ 1003 1
= 10685 112
imp 10686 89
all 10687
imp 10688 89
imp 10689 1561
= 113 762
imp 10691 89
all 10692
imp 10693 89
= 1871 1135
= 169 8348
imp 10696 89
all 10697
imp 10698 89
imp 10699 924
all 10700
all 10701
* 8357 5
s 10703
= 1002 10704
imp 10705 89
all 10706
imp 10707 89
* 1 10704
+ 10709 274
= 17 10710
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
imp 10708 10715
imp 10716 89
imp 10717 89
imp 10702 10718
imp 10719 89
imp 10720 89
imp 254 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 1923
imp 10730 89
imp 10731 89
imp 10695 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
imp 10694 10746
imp 10747 89
imp 10690 10748
imp 10749 89
= 10685 373
imp 10751 89
all 10752
imp 10753 89
imp 10754 191
= 737 762
imp 10756 89
all 10757
imp 10758 89
= 2012 1135
imp 10729 2051
imp 10761 89
imp 10762 89
imp 10760 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 10759 10777
imp 10778 89
imp 10755 10779
imp 10780 89
imp 8415 216
imp 8385 2110
imp 10783 89
imp 10784 89
imp 8421 10785
imp 10786 89
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 8420 10799
imp 10800 89
imp 10782 10801
imp 10802 89
imp 10781 10803
imp 10750 10804
all 10805
all 10806
spec 2136 127 3729
spec 10807 112 10808
spec 10684 5 10809
spec 10603 1 10810
mp 1668 10811 3729
mp 1742 10812 3729
mp 1816 10513 10813
intro 10814
intro 10815
intro 10816
gen 10817
gen 10818
gen 10819
gen 10820
gen 10821
mp 2923 10340 10822
intro 10823
= 169 635
imp 10825 89
all 10826
imp 10827 89
imp 10828 2859
all 10829
all 10830
* 5219 5
s 10832
= 239 10833
imp 10834 89
all 10835
imp 10836 89
* 1 10833
+ 10838 51
= 17 10839
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 10837 10844
imp 10845 89
imp 10846 89
imp 10831 10847
imp 10848 89
imp 10849 89
imp 254 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 2888 10858
all 10859
imp 258 2859
all 10861
all 10862
imp 10863 298
imp 10864 89
imp 10865 89
imp 254 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
ind 2888
spec 309 51 3729
mp 10874 10875 10876
imp 865 2859
all 10878
all 10879
imp 10880 1457
imp 10881 89
imp 10882 89
imp 254 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 755 2859
all 10892
all 10893
imp 10894 849
imp 10895 89
imp 10896 89
imp 254 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
s 9761
+ 10906 1
= 10907 874
imp 10908 89
all 10909
imp 10910 89
+ 879 9761
= 17 10912
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
imp 10911 10917
imp 10918 89
imp 10919 89
imp 10880 10920
imp 10921 89
imp 10922 89
imp 254 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10905 10931
all 10932
spec 902 51 3729
spec 10933 1 10934
spec 10932 51 10935
mp 2888 10936 3729
subst 10891 4065 51 4070 10937
intro 10938
gen 10939
mp 10860 10877 10940
mp 2889 10824 10941
intro 10942
imp 2695 89
all 10944
= 10685 127
imp 10946 89
all 10947
imp 10948 89
imp 10949 191
= 128 762
imp 10951 89
all 10952
imp 10953 89
= 1567 1135
imp 10729 2170
imp 10956 89
imp 10957 89
imp 10955 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 10954 10972
imp 10973 89
imp 10950 10974
imp 10975 89
imp 10976 2193
imp 10977 89
imp 10978 89
imp 2166 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
spec 2208 112 3729
spec 10990 17 10991
spec 7463 1 7464
spec 8026 5 10993
imp 2260 5147
imp 2292 5197
imp 10996 89
imp 10997 89
imp 2268 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
imp 2266 11012
imp 11013 89
imp 10995 11014
imp 11015 89
= 10685 591
imp 11017 89
all 11018
imp 11019 89
imp 11020 191
= 5297 762
imp 11022 89
all 11023
imp 11024 89
= 5302 1135
imp 5327 1718
imp 11027 89
imp 11028 89
imp 10729 11029
imp 11030 89
imp 11031 89
imp 11026 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
imp 11025 11046
imp 11047 89
imp 11021 11048
imp 11049 89
imp 11050 2193
imp 11051 89
imp 11052 89
imp 1920 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11061 707
imp 11016 11062
+ 1143 1
= 11064 762
imp 11065 89
all 11066
imp 11067 89
imp 11068 191
+ 762 1
= 11070 795
imp 11071 89
all 11072
imp 11073 89
+ 1135 112
= 11075 1256
= 169 8456
imp 11077 89
all 11078
imp 11079 89
imp 11080 924
all 11081
all 11082
* 8278 5
s 11084
= 1002 11085
imp 11086 89
all 11087
imp 11088 89
* 1 11085
+ 11090 274
= 17 11091
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
imp 11089 11096
imp 11097 89
imp 11098 89
imp 11083 11099
imp 11100 89
imp 11101 89
imp 254 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
= 634 10704
imp 11111 89
all 11112
imp 11113 89
+ 10709 127
= 17 11115
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
imp 11114 11120
imp 11121 89
imp 11122 89
imp 10702 11123
imp 11124 89
imp 11125 89
imp 254 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 11134 1718
imp 11135 89
imp 11136 89
imp 11110 11137
imp 11138 89
imp 11139 89
imp 11076 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11074 11154
imp 11155 89
imp 11069 11156
imp 11157 89
imp 11158 2193
imp 11159 89
imp 11160 89
imp 1638 11161
imp 11162 89
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
all 11167
imp 11168 89
imp 11169 108
imp 10625 11170
all 11171
+ 1611 1
= 11173 274
imp 11174 89
all 11175
imp 11176 89
imp 11177 191
= 2262 994
imp 11179 89
all 11180
imp 11181 89
= 2267 1219
= 169 8791
imp 11184 89
all 11185
imp 11186 89
imp 11187 924
all 11188
all 11189
* 8349 5
s 11191
= 1002 11192
imp 11193 89
all 11194
imp 11195 89
* 1 11192
+ 11197 274
= 17 11198
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
imp 11196 11203
imp 11204 89
imp 11205 89
imp 11190 11206
imp 11207 89
imp 11208 89
imp 254 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11217 2319
imp 11218 89
imp 11219 89
imp 11183 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11182 11234
imp 11235 89
imp 11178 11236
imp 11237 89
imp 11238 2193
imp 11239 89
imp 11240 89
imp 1065 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 11249 108
imp 10750 11250
all 11251
all 11252
spec 2356 127 3729
spec 11253 112 11254
spec 11172 17 11255
spec 11063 1 11256
mp 2511 11257 3729
mp 2695 11258 3729
mp 121 10994 11259
imp 11050 2821
imp 11261 89
imp 11262 89
imp 1920 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 5830 108
imp 11271 11272
imp 11158 2821
imp 11274 89
imp 11275 89
imp 1638 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 4740 108
imp 11284 11285
all 11286
imp 11238 2821
imp 11288 89
imp 11289 89
imp 1065 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
imp 11298 6063
all 11299
all 11300
spec 2837 127 3729
spec 11301 112 11302
spec 11287 1 11303
spec 11273 5 11304
mp 2695 11305 3729
mp 3107 11306 3729
mp 204 11260 11307
mp 117 3729 11308
intro 11309
gen 11310
mp 10945 10992 11311
intro 11312
dne 11313
intro 11314
intro 11315
gen 11316
gen 11317
gen 11318
gen 11319
mp 2843 10943 11320
intro 11321
imp 5924 924
all 11323
all 11324
imp 11325 10218
imp 11326 89
imp 11327 89
imp 254 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 10569 2821
imp 11337 89
imp 11338 89
imp 11336 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 2811 108
imp 11347 11348
all 11349
all 11350
imp 2836 11351
all 11352
= 1002 0
imp 11354 89
all 11355
imp 11356 89
imp 11357 191
= 2 274
imp 11359 89
all 11360
imp 11361 89
= 1333 762
imp 1603 2370
imp 11364 89
imp 11365 89
imp 11363 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
all 11378
imp 11379 89
imp 11362 11380
imp 11381 89
imp 11358 11382
imp 11383 89
imp 11384 2821
imp 11385 89
imp 11386 89
imp 1382 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 4358 108
imp 11395 11396
all 11397
all 11398
ind 2836
imp 7490 121
spec 110 5 3729
spec 11401 1 11402
imp 6784 1442
spec 2437 17 3729
spec 11404 1 11405
mp 4358 11406 3729
subst 4344 1 51 11407 4364
= 2256 0
imp 11409 89
all 11410
imp 11411 89
imp 11412 191
= 2 584
imp 11414 89
all 11415
imp 11416 89
= 1333 795
imp 2292 2370
imp 11419 89
imp 11420 89
imp 11418 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
all 11433
imp 11434 89
imp 11417 11435
imp 11436 89
imp 11413 11437
imp 11438 89
imp 11439 2193
imp 11440 89
imp 11441 89
imp 1382 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11450 1442
spec 2404 17 3729
spec 11451 5 11452
mp 11395 11453 3729
subst 7490 51 1 11408 11454
mp 104 11403 11455
intro 11456
intro 11457
gen 11458
gen 11459
mp 11399 11400 11460
imp 4404 89
all 11462
imp 755 4443
all 11464
all 11465
imp 11466 849
imp 11467 89
imp 11468 89
imp 254 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
spec 907 112 3729
spec 11480 17 11481
imp 11061 89
all 11483
= 11064 127
imp 11485 89
all 11486
imp 11487 89
imp 11488 191
= 128 795
imp 11490 89
all 11491
imp 11492 89
= 1567 1256
imp 11110 2170
imp 11495 89
imp 11496 89
imp 11494 11497
imp 11498 89
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
imp 11493 11511
imp 11512 89
imp 11489 11513
imp 11514 89
imp 11515 2193
imp 11516 89
imp 11517 89
imp 2166 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
spec 2208 127 3729
spec 11529 112 11530
imp 1208 2263
= 5297 584
imp 11533 89
all 11534
imp 11535 89
imp 11536 191
imp 11537 89
imp 11532 11538
imp 11539 89
imp 11540 89
all 11541
= 25 762
imp 11543 89
all 11544
imp 11545 89
= 8 591
imp 11546 11547
= 11070 17
imp 11549 89
all 11550
imp 11551 89
imp 11552 191
imp 11553 89
imp 11548 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
spec 2447 274 3729
spec 11559 127 11560
* 5 17
+ 11562 1
= 11563 127
imp 11564 89
all 11565
imp 11566 89
= 2262 11562
imp 11568 89
all 11569
imp 11570 89
* 17 112
= 1204 11572
imp 11573 89
all 11574
imp 11575 89
+ 11572 1
= 11577 5
imp 11578 89
all 11579
imp 11580 89
imp 11581 5428
imp 11576 11582
= 5297 17
imp 11584 89
all 11585
imp 11586 89
= 5297 5
imp 11588 89
all 11589
imp 11590 89
imp 108 11591
imp 11587 11592
all 11593
spec 125 127 3729
spec 11594 64 11595
spec 11583 112 11596
= 127 64
= 274 1
imp 11599 5428
spec 110 127 3729
spec 11600 64 11601
= 169 2615
imp 11603 89
all 11604
imp 11605 89
imp 11606 924
all 11607
all 11608
s 2556
* 11610 5
s 11611
= 634 11612
imp 11613 89
all 11614
imp 11615 89
* 1 11612
+ 11617 127
= 17 11618
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 11616 11623
imp 11624 89
imp 11625 89
imp 11609 11626
imp 11627 89
imp 11628 89
imp 254 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
= 11064 2564
imp 11638 89
all 11639
imp 11640 89
imp 11641 191
+ 2564 1
= 11643 795
imp 11644 89
all 11645
imp 11646 89
+ 1135 51
+ 11648 112
= 11649 1256
+ 8348 51
= 169 11651
imp 11652 89
all 11653
imp 11654 89
imp 11655 924
all 11656
all 11657
s 2607
* 11659 5
s 11660
= 634 11661
imp 11662 89
all 11663
imp 11664 89
* 1 11661
+ 11666 127
= 17 11667
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
imp 11665 11672
imp 11673 89
imp 11674 89
imp 11658 11675
imp 11676 89
imp 11677 89
imp 254 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11686 1718
imp 11687 89
imp 11688 89
imp 11110 11689
imp 11690 89
imp 11691 89
imp 11650 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 11647 11706
imp 11707 89
imp 11642 11708
imp 11709 89
= 584 59
imp 11711 89
imp 11710 11712
imp 11713 89
imp 11714 89
imp 11637 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
+ 1219 51
= 169 11724
imp 11725 89
all 11726
imp 11727 89
imp 11728 924
all 11729
all 11730
s 11648
* 11732 5
s 11733
= 634 11734
imp 11735 89
all 11736
imp 11737 89
* 1 11734
+ 11739 127
= 17 11740
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
imp 11738 11745
imp 11746 89
imp 11747 89
imp 11731 11748
imp 11749 89
imp 11750 89
imp 254 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
= 11173 2604
imp 11760 89
all 11761
imp 11762 89
imp 11763 191
+ 2604 1
= 11765 994
imp 11766 89
all 11767
imp 11768 89
+ 2615 112
= 11770 1219
+ 8456 51
= 169 11772
imp 11773 89
all 11774
imp 11775 89
imp 11776 924
all 11777
all 11778
+ 1211 51
s 11780
* 11781 5
s 11782
= 634 11783
imp 11784 89
all 11785
imp 11786 89
* 1 11783
+ 11788 127
= 17 11789
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 11787 11794
imp 11795 89
imp 11796 89
imp 11779 11797
imp 11798 89
imp 11799 89
imp 254 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 11808 1718
imp 11809 89
imp 11810 89
imp 11217 11811
imp 11812 89
imp 11813 89
imp 11771 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11769 11828
imp 11829 89
imp 11764 11830
imp 11831 89
= 591 59
imp 11833 89
imp 11832 11834
imp 11835 89
imp 11836 89
imp 11759 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
= 9516 591
imp 11025 11846
= 11070 591
imp 11848 89
all 11849
imp 11850 89
imp 11851 1561
imp 11852 89
imp 11847 11853
imp 11854 89
= 11173 795
imp 11856 89
all 11857
imp 11858 89
imp 11859 191
+ 795 1
= 11861 994
imp 11862 89
all 11863
imp 11864 89
+ 1256 112
= 11866 1219
= 634 11085
imp 11868 89
all 11869
imp 11870 89
+ 11090 127
= 17 11872
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
imp 11871 11877
imp 11878 89
imp 11879 89
imp 11083 11880
imp 11881 89
imp 11882 89
imp 254 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 11891 1718
imp 11892 89
imp 11893 89
imp 11217 11894
imp 11895 89
imp 11896 89
imp 11867 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 11865 11911
imp 11912 89
imp 11860 11913
imp 11914 89
imp 11915 2193
imp 11916 89
imp 11917 89
imp 2316 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
= 274 59
imp 11926 11927
imp 11855 11928
imp 11845 11929
+ 1576 1
= 11931 2556
imp 11932 89
all 11933
imp 11934 89
imp 11935 191
+ 2556 1
= 11937 1135
imp 11938 89
all 11939
imp 11940 89
+ 11724 112
= 11942 1248
= 169 9001
imp 11944 89
all 11945
imp 11946 89
imp 11947 924
all 11948
all 11949
* 8457 5
s 11951
= 1002 11952
imp 11953 89
all 11954
imp 11955 89
* 1 11952
+ 11957 274
= 17 11958
imp 11959 89
all 11960
imp 11961 89
imp 11962 89
imp 11956 11963
imp 11964 89
imp 11965 89
imp 11950 11966
imp 11967 89
imp 11968 89
imp 254 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
+ 8791 51
= 169 11978
imp 11979 89
all 11980
imp 11981 89
imp 11982 924
all 11983
all 11984
s 11651
* 11986 5
s 11987
= 634 11988
imp 11989 89
all 11990
imp 11991 89
* 1 11988
+ 11993 127
= 17 11994
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
imp 11992 11999
imp 12000 89
imp 12001 89
imp 11985 12002
imp 12003 89
imp 12004 89
imp 254 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 12013 1718
imp 12014 89
imp 12015 89
imp 11977 12016
imp 12017 89
imp 12018 89
imp 11943 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 11941 12033
imp 12034 89
imp 11936 12035
imp 12036 89
= 762 59
imp 12038 89
imp 12037 12039
imp 12040 89
imp 12041 89
imp 2643 12042
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
+ 591 5
= 12051 762
imp 11074 12052
= 11861 762
imp 12054 89
all 12055
imp 12056 89
imp 12057 1561
imp 12058 89
imp 12053 12059
imp 12060 89
= 11931 994
imp 12062 89
all 12063
imp 12064 89
imp 12065 191
+ 994 1
= 12067 1135
imp 12068 89
all 12069
imp 12070 89
+ 1219 112
= 12072 1248
= 634 11192
imp 12074 89
all 12075
imp 12076 89
+ 11197 127
= 17 12078
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
imp 12077 12083
imp 12084 89
imp 12085 89
imp 11190 12086
imp 12087 89
imp 12088 89
imp 254 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12097 1718
imp 12098 89
imp 12099 89
imp 11977 12100
imp 12101 89
imp 12102 89
imp 12073 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 12071 12117
imp 12118 89
imp 12066 12119
imp 12120 89
imp 12121 2193
imp 12122 89
imp 12123 89
imp 1284 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
all 12130
imp 12131 89
imp 12132 11711
imp 12061 12133
imp 12050 12134
all 12135
= 169 11780
imp 12137 89
all 12138
imp 12139 89
imp 12140 924
all 12141
all 12142
s 11724
* 12144 5
s 12145
= 634 12146
imp 12147 89
all 12148
imp 12149 89
* 1 12146
+ 12151 127
= 17 12152
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
imp 12150 12157
imp 12158 89
imp 12159 89
imp 12143 12160
imp 12161 89
imp 12162 89
imp 254 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
+ 1257 1
= 12172 11648
imp 12173 89
all 12174
imp 12175 89
imp 12176 191
+ 11648 1
= 12178 1256
imp 12179 89
all 12180
imp 12181 89
+ 2607 112
= 12183 1211
= 169 9217
imp 12185 89
all 12186
imp 12187 89
imp 12188 924
all 12189
all 12190
* 8792 5
s 12192
= 1002 12193
imp 12194 89
all 12195
imp 12196 89
* 1 12193
+ 12198 274
= 17 12199
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
imp 12197 12204
imp 12205 89
imp 12206 89
imp 12191 12207
imp 12208 89
imp 12209 89
imp 254 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
+ 9001 51
= 169 12219
imp 12220 89
all 12221
imp 12222 89
imp 12223 924
all 12224
all 12225
s 11772
* 12227 5
s 12228
= 634 12229
imp 12230 89
all 12231
imp 12232 89
* 1 12229
+ 12234 127
= 17 12235
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
imp 12233 12240
imp 12241 89
imp 12242 89
imp 12226 12243
imp 12244 89
imp 12245 89
imp 254 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
imp 12254 1718
imp 12255 89
imp 12256 89
imp 12218 12257
imp 12258 89
imp 12259 89
imp 12184 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 12182 12274
imp 12275 89
imp 12177 12276
imp 12277 89
imp 12278 2236
imp 12279 89
imp 12280 89
imp 12171 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
+ 762 5
= 12290 795
imp 11865 12291
= 12067 795
imp 12293 89
all 12294
imp 12295 89
imp 12296 1561
imp 12297 89
imp 12292 12298
imp 12299 89
= 12172 1135
imp 12301 89
all 12302
imp 12303 89
imp 12304 191
+ 1135 1
= 12306 1256
imp 12307 89
all 12308
imp 12309 89
+ 1248 112
= 12311 1211
= 634 11952
imp 12313 89
all 12314
imp 12315 89
+ 11957 127
= 17 12317
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
imp 12316 12322
imp 12323 89
imp 12324 89
imp 11950 12325
imp 12326 89
imp 12327 89
imp 254 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
imp 12336 1718
imp 12337 89
imp 12338 89
imp 12218 12339
imp 12340 89
imp 12341 89
imp 12312 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12310 12356
imp 12357 89
imp 12305 12358
imp 12359 89
imp 12360 2193
imp 12361 89
imp 12362 89
imp 5327 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
all 12369
imp 12370 89
imp 12371 2192
imp 12300 12372
imp 12289 12373
all 12374
all 12375
+ 1220 1
= 12377 2593
imp 12378 89
all 12379
imp 12380 89
imp 12381 191
= 2599 1219
imp 12383 89
all 12384
imp 12385 89
= 2605 8348
v n21
= 169 12388
imp 12389 89
all 12390
imp 12391 89
imp 12392 924
all 12393
all 12394
* 9002 5
s 12396
= 1002 12397
imp 12398 89
all 12399
imp 12400 89
* 1 12397
+ 12402 274
= 17 12403
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
imp 12401 12408
imp 12409 89
imp 12410 89
imp 12395 12411
imp 12412 89
imp 12413 89
imp 254 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
imp 12422 2646
imp 12423 89
imp 12424 89
imp 12387 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12386 12439
imp 12440 89
imp 12382 12441
imp 12442 89
imp 12443 2236
imp 12444 89
imp 12445 89
imp 2592 12446
imp 12447 89
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
= 128 1135
imp 12455 89
all 12456
imp 12457 89
= 135 994
imp 12458 12459
= 12306 127
imp 12461 89
all 12462
imp 12463 89
imp 12464 1561
imp 12465 89
imp 12460 12466
imp 12467 89
= 12377 584
imp 12469 89
all 12470
imp 12471 89
imp 12472 191
= 1204 1219
imp 12474 89
all 12475
imp 12476 89
= 1209 8348
imp 12422 2213
imp 12479 89
imp 12480 89
imp 12478 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 12477 12495
imp 12496 89
imp 12473 12497
imp 12498 89
imp 12499 2193
imp 12500 89
imp 12501 89
imp 1194 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
imp 12510 2192
imp 12468 12511
imp 12454 12512
all 12513
all 12514
all 12515
spec 2702 584 3729
spec 12516 274 12517
spec 12376 127 12518
spec 12136 1 12519
spec 11930 5 12520
= 11173 112
imp 12522 89
all 12523
imp 12524 89
imp 12525 191
= 113 994
imp 12527 89
all 12528
imp 12529 89
= 1871 1219
imp 11217 1948
imp 12532 89
imp 12533 89
imp 12531 12534
imp 12535 89
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 12530 12548
imp 12549 89
imp 12526 12550
imp 12551 89
imp 12552 11834
imp 12553 89
imp 12554 89
imp 1537 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
= 861 1
+ 51 274
= 1 2593
+ 1 584
= 1204 12567
spec 15 274 3729
spec 12568 51 12569
refl 7184
law 12571
subst 12566 7184 12565 12570 12572
= 2593 1
= 6834 193
add0 274
law 12576
refl 6794
law 12578
subst 12575 6793 274 12577 12579
addS 274 0
law 12581
subst 12574 6794 635 12580 12582
subst 12566 7184 635 12583 12572
subst 12564 7184 12565 12570 12584
subst 12564 12565 7184 12573 12585
subst 12563 635 7184 12586 3729
mp 11723 12521 12587
mp 11540 12588 3729
mp 11284 12589 3729
mp 11598 11602 12590
mp 11571 11597 12591
+ 6489 1
= 12593 127
imp 12594 89
all 12595
imp 12596 89
= 11563 6489
imp 12598 89
all 12599
imp 12600 89
* 762 127
= 11577 12602
imp 12603 89
all 12604
imp 12605 89
+ 12602 1
= 12607 5
imp 12608 89
all 12609
imp 12610 89
imp 12611 11581
imp 12606 12612
+ 4156 1
= 12614 17
imp 12615 89
all 12616
imp 12617 89
= 12614 5
imp 12619 89
all 12620
imp 12621 89
imp 108 12622
imp 12618 12623
all 12624
* 584 17
spec 125 64 3729
spec 12625 12626 12627
spec 12613 112 12628
imp 11547 89
all 12630
imp 12631 89
* 762 5
= 11577 12633
imp 12634 89
all 12635
imp 12636 89
imp 121 12637
imp 11546 12638
= 113 795
imp 12640 89
all 12641
imp 12642 89
+ 421 1
* 795 5
= 12644 12645
imp 12646 89
all 12647
imp 12648 89
imp 108 12649
imp 12643 12650
all 12651
spec 157 1 3729
spec 156 584 12653
spec 12652 5 12654
spec 12639 17 12655
imp 11025 1205
imp 11851 191
imp 12658 89
imp 12657 12659
imp 12660 89
= 8 762
imp 12662 89
all 12663
imp 12664 89
imp 12661 12665
= 25 795
imp 12667 89
all 12668
imp 12669 89
imp 12670 12662
= 11861 17
imp 12672 89
all 12673
imp 12674 89
imp 12675 191
imp 12676 89
imp 12671 12677
imp 12678 89
= 8 795
imp 12680 89
all 12681
imp 12682 89
imp 12679 12683
all 12684
spec 2706 584 3729
spec 12685 274 12686
spec 12666 1 12687
mp 11540 12688 3729
mp 12632 12656 12689
imp 4716 1019
imp 12691 89
imp 12692 89
imp 254 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 11915 2236
imp 12702 89
imp 12703 89
imp 2316 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
all 12710
imp 12711 89
imp 6598 121
imp 12712 12713
imp 12121 2821
imp 12715 89
imp 12716 89
imp 1284 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
imp 1607 4940
all 12726
all 12727
imp 12728 5550
imp 12729 89
imp 12730 89
imp 254 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12739 108
imp 12725 12740
all 12741
spec 12742 5 3729
spec 12714 17 12743
mp 11284 12744 3729
mp 12701 12745 3729
mp 447 12690 12746
mp 12601 12629 12747
= 12626 112
= 6489 1
imp 12750 12611
spec 110 12626 3729
spec 12751 112 12752
= 1 127
= 127 1
* 17 584
= 1 6489
* 591 1
= 12758 6969
spec 66 584 3729
spec 12759 17 12760
refl 12626
law 12762
subst 12757 12626 12756 12761 12763
= 2256 5163
imp 12765 89
all 12766
imp 12767 89
+ 5168 584
= 17 12769
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 12768 12774
imp 12775 89
imp 12776 89
imp 5983 12777
imp 12778 89
imp 12779 89
imp 254 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
= 2256 1145
imp 12789 89
all 12790
imp 12791 89
+ 1150 584
= 17 12793
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
imp 12792 12798
imp 12799 89
imp 12800 89
imp 6240 12801
imp 12802 89
imp 12803 89
imp 254 12804
imp 12805 89
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
= 737 2023
imp 12813 89
all 12814
imp 12815 89
+ 2028 112
= 17 12817
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
imp 12816 12822
imp 12823 89
imp 12824 89
imp 6037 12825
imp 12826 89
imp 12827 89
imp 254 12828
imp 12829 89
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
* 112 591
= 1 12837
imp 12836 12838
imp 12812 12839
imp 12728 1627
imp 12841 89
imp 12842 89
imp 254 12843
imp 12844 89
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
imp 1683 4940
all 12852
all 12853
= 737 1689
imp 12855 89
all 12856
imp 12857 89
+ 1694 112
= 17 12859
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
imp 12858 12864
imp 12865 89
imp 12866 89
imp 12854 12867
imp 12868 89
imp 12869 89
imp 254 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
= 1 2719
imp 12878 12879
imp 12851 12880
all 12881
imp 2781 5012
all 12883
all 12884
imp 12885 2800
imp 12886 89
imp 12887 89
imp 254 12888
imp 12889 89
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
all 12894
imp 12895 89
= 1 3017
imp 12896 12897
imp 6434 12898
all 12899
all 12900
spec 2818 584 3729
spec 12901 274 12902
spec 12882 17 12903
spec 12840 112 12904
mp 12701 12905 3729
mp 12788 12906 3729
subst 12755 12756 12626 12764 12907
refl 112
law 12909
subst 12754 112 12626 12908 12910
mp 12749 12753 12911
mp 12597 12748 12912
mp 11567 12592 12913
mp 2541 3729 12914
intro 12915
gen 12916
mp 11542 11561 12917
intro 12918
dne 12919
mp 132 3729 12920
intro 12921
gen 12922
mp 11484 11531 12923
intro 12924
dne 12925
mp 117 3729 12926
intro 12927
gen 12928
mp 11463 11482 12929
intro 12930
dne 12931
intro 12932
intro 12933
gen 12934
gen 12935
intro 12936
gen 12937
mp 11353 11461 12938
gen 12939
mp 2838 11322 12940
intro 12941
* 127 584
s 12943
+ 12944 1
= 12945 2786
imp 12946 89
all 12947
imp 12948 89
+ 2791 12943
= 17 12950
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
imp 12949 12955
imp 12956 89
imp 12957 89
imp 2784 12958
imp 12959 89
imp 12960 89
imp 254 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
= 634 5891
imp 12970 89
all 12971
imp 12972 89
+ 5896 127
= 17 12974
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
imp 12973 12979
imp 12980 89
imp 12981 89
imp 5888 12982
imp 12983 89
imp 12984 89
imp 254 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
imp 5888 7922
imp 12994 89
imp 12995 89
imp 254 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 104
imp 12993 13005
imp 5927 10218
imp 13007 89
imp 13008 89
imp 254 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
imp 5927 8210
imp 13018 89
imp 13019 89
imp 254 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 13028 104
imp 13017 13029
all 13030
imp 1472 4529
all 13032
all 13033
imp 13034 1526
imp 13035 89
imp 13036 89
imp 254 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 13034 1491
imp 13046 89
imp 13047 89
imp 254 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
imp 13056 104
imp 13045 13057
all 13058
all 13059
spec 2776 112 3729
spec 13060 168 13061
spec 13031 1 13062
spec 13006 2812 13063
mp 2811 13064 3729
s 12837
+ 13066 1
= 13067 5891
imp 13068 89
all 13069
imp 13070 89
+ 5896 12837
= 17 13072
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
imp 13071 13077
imp 13078 89
imp 13079 89
imp 5888 13080
imp 13081 89
imp 13082 89
imp 254 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 4404 13091
imp 865 4443
all 13093
all 13094
= 6117 874
imp 13096 89
all 13097
imp 13098 89
+ 879 6115
= 17 13100
imp 13101 89
all 13102
imp 13103 89
imp 13104 89
imp 13099 13105
imp 13106 89
imp 13107 89
imp 13095 13108
imp 13109 89
imp 13110 89
imp 254 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 11477 13119
all 13120
spec 902 112 3729
spec 13121 17 13122
spec 13092 5 13123
mp 2771 13124 3729
mp 12969 13065 13125
intro 13126
intro 13127
gen 13128
gen 13129
gen 13130
gen 13131
mp 2819 12942 13132
intro 13133
= 634 2786
imp 13135 89
all 13136
imp 13137 89
+ 2791 127
= 17 13139
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
imp 13138 13144
imp 13145 89
imp 13146 89
imp 2784 13147
imp 13148 89
imp 13149 89
imp 254 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
imp 2811 104
imp 13158 13159
all 13160
all 13161
imp 2775 13162
all 13163
imp 4347 1371
imp 13165 89
imp 13166 89
imp 254 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 4358 104
imp 13175 13176
all 13177
all 13178
ind 2775
spec 11404 5 11405
mp 13175 13181 3729
subst 7490 51 1 11408 13182
intro 13183
intro 13184
gen 13185
gen 13186
mp 13179 13180 13187
= 17 4405
imp 13189 89
imp 4404 13190
imp 13191 89
imp 13192 89
all 13193
imp 5830 4460
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13004 13199
imp 13095 1457
imp 13201 89
imp 13202 89
imp 254 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 13056 6951
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13211 13216
all 13217
spec 2759 112 3729
spec 13218 17 13219
spec 13200 5 13220
mp 13158 13221 3729
= 17 4458
imp 13223 89
imp 5830 13224
imp 13225 89
imp 13226 89
all 13227
imp 4740 6951
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
imp 13028 13233
spec 6978 112 6979
spec 13234 5 13235
mp 12993 13236 3729
= 112 17
= 12756 1
mp 13223 3729 3729
intro 13240
intro 13241
mp 13225 3729 13242
intro 13243
dne 13244
subst 9820 17 4458 13245 10204
= 12756 6949
imp 4689 1054
imp 13248 89
imp 13249 89
imp 254 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
imp 4740 7490
imp 12701 13259
imp 6598 104
imp 6251 13261
all 13262
spec 13263 5 3729
spec 13260 1 13264
= 112 275
imp 13266 89
imp 13258 13267
mp 13258 3729 3729
intro 13269
intro 13270
mp 13268 3729 13271
intro 13272
dne 13273
mp 13258 13265 13274
mp 5830 3729 3729
intro 13276
intro 13277
mp 13225 3729 13278
intro 13279
dne 13280
mp 5830 13275 13281
refl 275
law 13283
subst 13247 5 1 13282 13284
subst 13239 4458 17 13246 13285
mp 13266 3729 3729
intro 13287
intro 13288
mp 13268 3729 13289
intro 13290
dne 13291
subst 12755 275 17 13286 13292
mp 13238 3729 13293
intro 13294
gen 13295
mp 13228 13237 13296
intro 13297
dne 13298
mp 37 3729 13299
intro 13300
gen 13301
mp 13194 13222 13302
intro 13303
dne 13304
intro 13305
intro 13306
gen 13307
gen 13308
intro 13309
gen 13310
mp 13164 13188 13311
gen 13312
mp 2777 13134 13313
intro 13314
imp 13194 89
= 112 4458
imp 13317 89
imp 5830 13318
imp 13319 89
imp 13320 89
all 13321
imp 13322 89
* 635 17
s 13324
= 7 13325
imp 13326 89
all 13327
imp 13328 89
* 1 13325
+ 13330 5
= 112 13331
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
imp 13329 13336
imp 13337 89
imp 13338 89
all 13339
= 274 266
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
imp 264 13345
imp 13346 89
imp 13347 89
all 13348
imp 13349 89
all 13350
spec 410 5 3729
spec 13351 1 13352
spec 408 112 13353
= 127 6949
imp 13355 89
imp 4740 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
spec 13359 1 3729
= 127 247
imp 13363 89
all 13364
imp 13365 89
imp 13366 89
imp 245 13367
imp 13368 89
= 584 266
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
imp 264 13374
imp 13375 89
= 584 3024
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
imp 3023 13381
imp 13382 89
imp 13376 13383
imp 1069 13384
all 13385
all 13386
= 169 1074
imp 13388 89
all 13389
imp 13390 89
+ 1079 17
= 127 13392
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
imp 13391 13397
imp 13398 89
imp 13399 89
imp 13387 13400
imp 13401 89
imp 13402 89
imp 13369 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
spec 5828 17 3729
= 239 5670
imp 13410 89
all 13411
imp 13412 89
* 1 5670
+ 13414 51
= 112 13415
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
imp 13413 13420
imp 13421 89
* 278 127
s 13423
= 2721 13424
imp 13425 89
all 13426
imp 13427 89
* 1 13424
+ 13429 2719
= 274 13430
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
imp 13428 13435
imp 13436 89
imp 819 13437
imp 1472 13438
all 13439
all 13440
imp 13441 13339
imp 13442 89
imp 13443 89
imp 13422 13444
imp 13445 89
spec 13406 5 3729
mp 13422 3729 3729
= 7 456
imp 13449 89
all 13450
imp 13451 89
* 1 456
+ 13453 5
= 584 13454
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
imp 13452 13459
imp 13460 89
* 5219 274
s 13462
= 3019 13463
imp 13464 89
all 13465
imp 13466 89
* 1 13463
+ 13468 3017
= 584 13469
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
imp 13467 13474
imp 13475 89
imp 13461 13476
imp 8420 13477
* 278 584
s 13479
= 4430 13480
imp 13481 89
all 13482
imp 13483 89
* 1 13480
+ 13485 4428
= 591 13486
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 13484 13491
imp 13492 89
imp 600 13493
imp 5924 13494
all 13495
spec 13496 5 3729
spec 13478 1 13497
= 5297 1038
imp 13499 89
all 13500
imp 13501 89
= 11070 5
imp 13503 89
all 13504
imp 13505 89
imp 13506 3500
imp 10759 13507
spec 5664 584 5666
spec 13508 861 13509
mp 1472 13510 3729
spec 102 584 3729
mp 13502 13511 13512
mp 2781 13498 13513
mp 819 13514 3729
intro 13515
intro 13516
gen 13517
gen 13518
mp 13441 3729 13519
mp 13338 13520 3729
intro 13521
mp 13443 13448 13522
intro 13523
mp 13446 13447 13524
intro 13525
mp 13408 13409 13526
intro 13527
mp 5830 3729 13528
* 1743 17
s 13530
= 2408 13531
imp 13532 89
all 13533
imp 13534 89
* 1 13531
+ 13536 2406
= 112 13537
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
imp 13535 13542
imp 13543 89
= 634 13531
imp 13545 89
all 13546
imp 13547 89
+ 13536 127
= 112 13549
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
imp 13548 13554
imp 13555 89
* 5889 112
s 13557
= 1002 13558
imp 13559 89
all 13560
imp 13561 89
* 1 13558
+ 13563 274
= 127 13564
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 13562 13569
imp 13570 89
= 7 13558
imp 13572 89
all 13573
imp 13574 89
+ 13563 5
= 127 13576
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
imp 13575 13581
imp 13582 89
imp 13583 12755
imp 13571 13584
* 5931 127
s 13586
= 169 13587
imp 13588 89
all 13589
imp 13590 89
* 1 13587
+ 13592 17
= 274 13593
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
imp 13591 13598
imp 13599 89
= 7 13587
imp 13601 89
all 13602
imp 13603 89
+ 13592 5
= 274 13605
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
imp 13604 13610
imp 13611 89
imp 13612 104
imp 13600 13613
all 13614
= 169 456
imp 13616 89
all 13617
imp 13618 89
+ 13453 17
= 584 13620
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
imp 13619 13625
imp 13626 89
imp 13461 104
imp 13627 13628
all 13629
all 13630
= 591 534
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
imp 532 13636
imp 13637 89
= 591 689
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
imp 688 13643
imp 13644 89
imp 13645 104
imp 13638 13646
all 13647
all 13648
all 13649
spec 702 17 3729
spec 13650 5 13651
spec 13631 633 13652
spec 13615 112 13653
spec 13585 4458 13654
mp 13556 13655 3729
= 1002 635
imp 13657 89
all 13658
imp 13659 89
= 2256 861
imp 13661 89
all 13662
imp 13663 89
* 861 112
s 13665
= 7 13666
imp 13667 89
all 13668
imp 13669 89
* 1 13666
+ 13671 5
= 127 13672
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 13670 13677
imp 13678 89
= 832 13558
imp 13680 89
all 13681
imp 13682 89
+ 13563 830
= 127 13684
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
imp 13683 13689
imp 13690 89
imp 13679 13691
imp 13664 13692
imp 2781 13438
all 13694
spec 13695 127 3729
spec 13693 1 13696
spec 92 633 3729
mp 13660 13697 13698
mp 13338 13699 3729
mp 13544 13656 13700
mp 13317 13529 13701
intro 13702
mp 13320 13362 13703
intro 13704
mp 13361 3729 13705
intro 13706
gen 13707
mp 13340 13354 13708
intro 13709
dne 13710
intro 13711
mp 1456 3729 3729
intro 13713
intro 13714
mp 2708 3729 13715
intro 13716
dne 13717
mp 1456 13712 13718
intro 13719
mp 868 3729 3729
intro 13721
intro 13722
mp 2708 3729 13723
intro 13724
dne 13725
mp 868 13720 13726
intro 13727
mp 2709 3729 3729
intro 13729
intro 13730
mp 2711 3729 13731
intro 13732
dne 13733
mp 2709 13728 13734
intro 13735
mp 254 3729 3729
intro 13737
intro 13738
mp 2711 3729 13739
intro 13740
dne 13741
mp 254 13736 13742
intro 13743
mp 2712 13744 3729
mp 13323 3729 13745
intro 13746
gen 13747
mp 2714 3729 13748
intro 13749
dne 13750
mp 13316 3729 13751
intro 13752
gen 13753
mp 2717 3729 13754
intro 13755
dne 13756
intro 13757
gen 13758
gen 13759
gen 13760
mp 2760 13315 13761
intro 13762
imp 117 89
= 13 17
spec 352 5 3729
+ 5 17
= 13767 1
mp 2439 3729 3729
intro 13769
intro 13770
mp 2442 3729 13771
intro 13772
dne 13773
imp 707 89
imp 13775 436
spec 206 17 3729
spec 13776 5 13777
mp 13764 13778 3729
mp 447 13774 13779
spec 15 1 3729
spec 14 5 13781
subst 13768 8 17 13780 13782
mp 13765 13766 13783
intro 13784
mp 354 3729 13785
intro 13786
mp 2440 3729 3729
intro 13788
intro 13789
mp 2442 3729 13790
intro 13791
dne 13792
mp 117 13793 3729
subst 4344 1 0 13794 4364
subst 436 0 1 13795 3758
mp 354 3729 13796
intro 13797
mp 13764 13787 13798
intro 13799
dne 13800
intro 13801
gen 13802
gen 13803
gen 13804
mp 2707 13763 13805
intro 13806
imp 1037 5400
imp 13808 89
imp 13809 89
imp 254 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
all 13819
spec 988 112 3729
= 112 69
imp 2234 89
all 13823
= 10685 17
imp 13825 89
all 13826
imp 13827 89
imp 13828 191
= 1133 1135
imp 10729 1835
imp 13831 89
imp 13832 89
imp 13830 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
all 13845
imp 13846 89
imp 11546 13847
imp 13848 89
imp 13829 13849
imp 13850 89
imp 13851 89
all 13852
imp 13853 89
spec 2141 274 3729
spec 13854 127 13855
= 127 421
+ 591 51
= 10685 13858
imp 13859 89
all 13860
imp 13861 89
imp 13862 191
+ 13858 1
= 13864 762
imp 13865 89
all 13866
imp 13867 89
+ 2556 112
= 13869 1135
imp 12171 1718
imp 13871 89
imp 13872 89
imp 10729 13873
imp 13874 89
imp 13875 89
imp 13870 13876
imp 13877 89
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
imp 13868 13890
imp 13891 89
imp 13863 13892
imp 13893 89
imp 13894 89
all 13895
= 11064 17
imp 13897 89
all 13898
imp 13899 89
imp 13900 191
= 1133 1256
imp 11110 1835
imp 13903 89
imp 13904 89
imp 13902 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 12670 13919
imp 13920 89
imp 13901 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
spec 2141 584 3729
spec 13926 7184 13927
= 274 4750
= 584 1
* 7803 1
* 1038 112
* 13932 5
= 13933 1
* 1 861
* 17 13935
* 5 1038
* 112 13937
= 13938 1
* 17 5665
* 274 127
= 1 13941
* 112 5632
= 4622 13943
imp 11020 1561
imp 10729 5330
imp 13946 89
imp 13947 89
imp 11026 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
all 13954
imp 13955 89
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 11025 13962
imp 13963 89
imp 13945 13964
imp 13965 89
imp 11927 89
imp 11915 13967
imp 13968 89
imp 13969 89
imp 2316 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
imp 12121 11712
imp 13979 89
imp 13980 89
imp 1284 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
imp 1610 9554
imp 13990 89
imp 13991 89
imp 254 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
all 13998
imp 13999 89
= 127 328
imp 11158 14001
imp 14000 14002
imp 13989 14003
imp 12360 11834
imp 14005 89
imp 14006 89
imp 5327 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 11915 11927
imp 2316 14016
imp 14015 14017
all 14018
= 12377 1256
imp 14020 89
all 14021
imp 14022 89
imp 14023 191
+ 1256 1
= 14025 1219
imp 14026 89
all 14027
imp 14028 89
+ 1211 112
= 14030 8348
= 634 12193
imp 14032 89
all 14033
imp 14034 89
+ 12198 127
= 17 14036
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
imp 14035 14041
imp 14042 89
imp 14043 89
imp 12191 14044
imp 14045 89
imp 14046 89
imp 254 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 14055 1718
imp 14056 89
imp 14057 89
imp 12422 14058
imp 14059 89
imp 14060 89
imp 14031 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
all 14073
imp 14074 89
imp 14029 14075
imp 14076 89
imp 14024 14077
imp 14078 89
imp 14079 2236
imp 14080 89
imp 14081 89
imp 11134 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 12121 2192
imp 1284 14091
imp 14090 14092
all 14093
all 14094
+ 8357 1
= 14096 584
imp 14097 89
all 14098
imp 14099 89
imp 14100 191
= 1204 1248
imp 14102 89
all 14103
imp 14104 89
= 1209 8456
v n22
= 169 14107
imp 14108 89
all 14109
imp 14110 89
imp 14111 924
all 14112
all 14113
* 9218 5
s 14115
= 1002 14116
imp 14117 89
all 14118
imp 14119 89
* 1 14116
+ 14121 274
= 17 14122
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
imp 14120 14127
imp 14128 89
imp 14129 89
imp 14114 14130
imp 14131 89
imp 14132 89
imp 254 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 14141 2213
imp 14142 89
imp 14143 89
imp 14106 14144
imp 14145 89
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
all 14156
imp 14157 89
imp 14105 14158
imp 14159 89
imp 14101 14160
imp 14161 89
imp 14162 2236
imp 14163 89
imp 14164 89
imp 1194 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
all 14171
imp 14172 89
= 12172 127
imp 14174 89
all 14175
imp 14176 89
imp 14177 191
= 128 1256
imp 14179 89
all 14180
imp 14181 89
= 1567 1211
imp 12218 2170
imp 14184 89
imp 14185 89
imp 14183 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 14182 14200
imp 14201 89
imp 14178 14202
imp 14203 89
imp 14204 2192
imp 2166 14205
imp 14173 14206
all 14207
all 14208
all 14209
spec 2254 591 3729
spec 14210 584 14211
spec 14095 112 14212
spec 14019 17 14213
spec 14004 5 14214
mp 13978 14215 3729
mp 1170 14216 3729
mp 13966 14217 3729
subst 12754 112 69 14218 12910
* 274 421
= 14220 1
* 5 4599
= 1 13943
= 13943 1
* 11562 127
* 11572 1
* 17 328
= 14226 14227
* 148 1
* 112 59
= 14229 14230
all 14231
spec 86 5 3729
spec 14232 17 14233
spec 14228 127 14234
* 69 127
* 421 274
= 14237 4458
= 328 2749
spec 66 17 3729
spec 14239 5 14240
refl 14236
law 14242
subst 14238 69 11562 14241 14243
= 1 14237
* 421 1
* 112 70
= 14246 14247
all 7087
spec 86 17 3729
spec 14249 5 14250
spec 14248 127 14251
subst 14245 14236 13940 14252 14243
subst 14224 14236 14225 14244 14253
subst 14224 14225 14222 14235 14254
refl 13940
law 14256
subst 14223 13940 14222 14255 14257
* 127 11562
* 274 11572
= 14260 1
* 5 146
* 17 3055
= 14263 70
refl 14262
law 14265
subst 14264 146 4599 4625 14266
* 5665 17
* 5632 1
* 17 4622
= 14269 14270
spec 14232 127 14233
spec 14271 17 14272
* 5770 17
* 5734 112
= 14275 2749
refl 14274
law 14277
subst 14276 5770 5665 5877 14278
= 1 14275
* 5734 1
* 274 70
= 14281 14282
* 4640 1
* 584 59
= 14284 14285
all 14286
spec 86 127 3729
spec 14287 5 14288
spec 14283 17 14289
subst 14280 14274 14259 14290 14278
subst 14261 14274 14268 14279 14291
subst 14261 14268 14262 14273 14292
subst 14261 14262 14222 14267 14293
= 14220 4622
* 127 69
refl 14296
law 14297
subst 14295 69 11562 14241 14298
subst 14221 14259 14222 14294 14299
subst 14221 14222 13940 14258 14300
subst 13944 69 112 14219 14301
refl 4750
law 14303
subst 13942 4750 13940 14302 14304
= 13938 328
= 3058 591
imp 11025 14307
imp 11851 1202
imp 14309 89
imp 14308 14310
imp 14311 89
= 10685 1038
imp 14313 89
all 14314
imp 14315 89
imp 14316 191
= 1197 762
imp 14318 89
all 14319
imp 14320 89
+ 1611 112
= 14322 1135
= 634 8288
imp 14324 89
all 14325
imp 14326 89
+ 8293 127
= 17 14328
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
imp 14327 14333
imp 14334 89
imp 14335 89
imp 8285 14336
imp 14337 89
imp 14338 89
imp 254 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
imp 14347 1718
imp 14348 89
imp 14349 89
imp 10729 14350
imp 14351 89
imp 14352 89
imp 14323 14353
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 14321 14367
imp 14368 89
imp 14317 14369
imp 14370 89
imp 11068 2480
imp 11134 2487
imp 14373 89
imp 14374 89
imp 11110 14375
imp 14376 89
imp 14377 89
imp 11076 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
all 14390
imp 14391 89
imp 11074 14392
imp 14393 89
imp 14372 14394
imp 14395 89
= 11064 1003
imp 14397 89
all 14398
imp 14399 89
imp 14400 1561
= 10685 795
imp 14402 89
all 14403
imp 14404 89
+ 1576 112
= 14406 1256
= 634 8360
imp 14408 89
all 14409
imp 14410 89
+ 8365 127
= 17 14412
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
imp 14411 14417
imp 14418 89
imp 14419 89
imp 8356 14420
imp 14421 89
imp 14422 89
imp 254 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
imp 14431 1644
imp 14432 89
imp 14433 89
imp 11110 14434
imp 14435 89
imp 14436 89
imp 14407 14437
imp 14438 89
imp 14439 89
all 14440
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
all 14449
imp 14450 89
imp 14405 14451
imp 14452 89
imp 14401 14453
imp 14454 89
imp 11074 11022
imp 12057 191
imp 14457 89
imp 14456 14458
imp 14459 89
= 13937 70
imp 14460 14461
imp 14455 14462
imp 14396 14463
imp 11859 5147
imp 11891 5194
imp 14466 89
imp 14467 89
imp 11217 14468
imp 14469 89
imp 14470 89
imp 11867 14471
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
imp 11865 14485
imp 14486 89
imp 14465 14487
imp 14488 89
= 11173 1143
imp 14490 89
all 14491
imp 14492 89
imp 14493 1561
= 11064 994
imp 14495 89
all 14496
imp 14497 89
+ 1257 112
= 14499 1219
= 634 8467
imp 14501 89
all 14502
imp 14503 89
+ 8472 127
= 17 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 14504 14510
imp 14511 89
imp 14512 89
imp 8464 14513
imp 14514 89
imp 14515 89
imp 254 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
imp 14524 1644
imp 14525 89
imp 14526 89
imp 11217 14527
imp 14528 89
imp 14529 89
imp 14500 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
imp 14498 14544
imp 14545 89
imp 14494 14546
imp 14547 89
imp 11865 11071
imp 12296 191
imp 14550 89
imp 14549 14551
imp 14552 89
* 5 1003
= 14554 328
imp 14553 14555
imp 14548 14556
imp 14489 14557
all 14558
imp 12065 2480
imp 12097 2487
imp 14561 89
imp 14562 89
imp 11977 14563
imp 14564 89
imp 14565 89
imp 12073 14566
imp 14567 89
imp 14568 89
all 14569
imp 14570 89
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
all 14578
imp 14579 89
imp 12071 14580
imp 14581 89
imp 14560 14582
imp 14583 89
= 11931 1611
imp 14585 89
all 14586
imp 14587 89
imp 14588 1561
= 11173 1135
imp 14590 89
all 14591
imp 14592 89
+ 1220 112
= 14594 1248
= 634 8902
imp 14596 89
all 14597
imp 14598 89
+ 8907 127
= 17 14600
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 14599 14605
imp 14606 89
imp 14607 89
imp 8900 14608
imp 14609 89
imp 14610 89
imp 254 14611
imp 14612 89
imp 14613 89
all 14614
imp 14615 89
imp 14616 89
all 14617
imp 14618 89
imp 14619 1644
imp 14620 89
imp 14621 89
imp 11977 14622
imp 14623 89
imp 14624 89
imp 14595 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 14593 14639
imp 14640 89
imp 14589 14641
imp 14642 89
imp 12071 11862
= 12306 994
imp 14645 89
all 14646
imp 14647 89
imp 14648 191
imp 14649 89
imp 14644 14650
imp 14651 89
* 5 1143
= 14653 70
imp 14652 14654
imp 14643 14655
imp 14584 14656
all 14657
all 14658
imp 14177 2480
imp 12218 2490
imp 14661 89
imp 14662 89
imp 14183 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
all 14675
imp 14676 89
imp 14182 14677
imp 14678 89
imp 14660 14679
imp 14680 89
= 12172 633
imp 14682 89
all 14683
imp 14684 89
imp 14685 1561
= 634 1256
imp 14687 89
all 14688
imp 14689 89
= 1678 1211
imp 12218 2515
imp 14692 89
imp 14693 89
imp 14691 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 14690 14708
imp 14709 89
imp 14686 14710
imp 14711 89
= 113 1135
imp 14182 14713
= 14025 127
imp 14715 89
all 14716
imp 14717 89
imp 14718 191
imp 14719 89
imp 14714 14720
imp 14721 89
imp 14722 2547
imp 14712 14723
imp 14681 14724
all 14725
all 14726
all 14727
spec 2554 591 3729
spec 14728 584 14729
spec 14659 5 14730
spec 14559 1 14731
spec 14464 127 14732
mp 13966 14733 3729
= 11064 5
imp 14735 89
all 14736
imp 14737 89
imp 14738 1561
= 992 1256
imp 1065 1644
imp 14741 89
imp 14742 89
imp 11110 14743
imp 14744 89
imp 14745 89
imp 14740 14746
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
all 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
all 14758
imp 14759 89
imp 12683 14760
imp 14761 89
imp 14739 14762
imp 14763 89
= 13858 1
+ 51 584
= 1 1038
= 1038 1
+ 1 591
= 5297 14769
spec 15 584 3729
spec 14770 51 14771
= 1 13858
s 6785
= 14774 193
add0 584
law 14776
refl 6834
law 14778
subst 14775 6833 584 14777 14779
addS 584 0
law 14781
subst 14765 6834 861 14780 14782
refl 2593
law 14784
subst 14773 2593 861 14783 14785
subst 14768 2593 14766 14772 14786
refl 861
law 14788
subst 14767 861 14766 14787 14789
subst 14765 14766 861 14790 14772
subst 14764 2593 861 14791 3729
mp 14371 14734 14792
mp 14312 14793 3729
refl 13936
law 14795
subst 14306 13935 5665 14794 14796
subst 13939 13940 4750 14305 14797
* 1 12756
+ 7756 14799
= 1 13938
+ 1 6949
* 17 14802
+ 5 830
* 112 14804
= 14805 1
* 17 6949
+ 70 14807
* 112 830
+ 148 14809
= 14810 1
+ 7756 14807
+ 2812 14809
+ 2812 1
= 14813 14814
= 14809 1
* 7756 584
* 2812 1
* 5 328
= 14818 14819
spec 85 17 7074
spec 14820 584 14821
* 70 584
* 148 591
= 14824 6969
spec 14239 1 14240
refl 14823
law 14827
subst 14825 70 7756 14826 14828
= 1 14824
spec 14249 1 14250
spec 14231 584 14831
subst 14830 14823 14807 14832 14828
subst 14816 14823 14817 14829 14833
subst 14816 14817 14799 14822 14834
refl 14812
law 14836
subst 14815 14807 14799 14835 14837
+ 1 14809
= 14810 14839
refl 14808
law 14841
subst 14840 70 7756 14826 14842
subst 14811 14812 14800 14838 14843
* 112 8
+ 148 328
= 14845 14846
* 127 8
+ 5770 6303
= 14848 14849
all 14850
spec 74 17 3729
spec 14851 1 14852
spec 14847 6949 14853
subst 14806 14808 14800 14844 14854
= 13937 1
* 1 14766
+ 51 591
* 5 14858
= 14859 1
+ 52 6949
+ 2844 830
+ 1 830
= 14862 14863
spec 53 1 3729
refl 14861
law 14866
subst 14864 52 1 14865 14867
* 5 231
+ 2844 59
= 14869 14870
spec 74 1 3729
spec 73 51 14872
spec 14871 584 14873
subst 14860 14861 14802 14868 14874
= 13937 59
refl 13935
law 14877
subst 14876 861 14766 14787 14878
subst 14856 14857 14802 14875 14879
subst 14306 13935 14802 14880 14796
subst 13939 14803 14800 14855 14881
subst 14801 13936 14800 14882 14796
+ 17 12756
* 14884 1
+ 112 12837
* 14886 5
= 14887 1
* 12756 1
+ 70 14889
* 12837 5
+ 148 14891
= 14892 1
+ 7756 14889
+ 2812 14891
= 14895 14814
= 14891 1
* 17 4641
* 112 5793
= 14899 328
spec 12759 1 12760
refl 14898
law 14902
subst 14900 4641 6949 14901 14903
* 12837 1
* 112 12758
= 14905 14906
spec 14249 584 14250
spec 14907 1 14908
subst 14897 14898 14807 14904 14909
subst 14897 14807 14799 14835 14910
refl 14894
law 14912
subst 14896 14889 14799 14911 14913
+ 1 14891
= 14892 14915
refl 14890
law 14917
subst 14916 70 7756 14826 14918
subst 14893 14894 14800 14914 14919
* 14886 1
+ 328 14905
= 14921 14922
* 7194 1
+ 6303 59
= 14924 14925
all 14926
spec 80 17 3729
spec 14927 12756 14928
spec 14923 1 14929
subst 14888 14890 14800 14920 14930
= 13933 64
= 13932 1
* 14766 17
* 14858 112
= 14935 1
+ 5669 12626
+ 5680 6489
= 14938 1
+ 17 12626
+ 112 6489
= 14941 113
refl 14940
law 14943
subst 14942 12626 12756 12761 14944
+ 1 6489
= 14938 14946
spec 56 17 3729
refl 14937
law 14949
subst 14947 5669 17 14948 14950
subst 14939 14940 14884 14945 14951
* 14858 1
+ 55 12758
= 14953 14954
spec 4106 584 4107
spec 14955 17 14956
subst 14936 14937 14884 14952 14957
= 13932 2749
refl 7803
law 14960
subst 14959 861 14766 14787 14961
subst 14933 14934 14884 14958 14962
refl 13931
law 14964
subst 14932 7803 14884 14963 14965
subst 13934 14885 14800 14931 14966
subst 13934 14800 13936 14883 14967
subst 13934 13936 4750 14798 14968
= 169 11648
imp 14970 89
all 14971
imp 14972 89
imp 14973 924
all 14974
all 14975
* 1143 274
s 14977
+ 14978 1
s 2604
* 14980 5
s 14981
= 14979 14982
imp 14983 89
all 14984
imp 14985 89
* 1 14982
+ 14987 14977
= 17 14988
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
imp 14986 14993
imp 14994 89
imp 14995 89
imp 14976 14996
imp 14997 89
imp 14998 89
imp 254 14999
imp 15000 89
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
all 15005
imp 15006 89
* 1611 584
s 15008
+ 15009 1
= 15010 11612
imp 15011 89
all 15012
imp 15013 89
+ 11617 15008
= 17 15015
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
imp 15014 15020
imp 15021 89
imp 15022 89
imp 11609 15023
imp 15024 89
imp 15025 89
imp 254 15026
imp 15027 89
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
* 13932 1
= 584 15035
imp 11710 15036
imp 15034 15037
imp 12050 15038
= 795 59
imp 15040 89
imp 12278 15041
imp 15042 89
imp 15043 89
imp 12171 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
imp 11832 11833
imp 11759 15053
imp 15052 15054
all 15055
= 12377 2615
imp 15057 89
all 15058
imp 15059 89
imp 15060 191
+ 2615 1
= 15062 1219
imp 15063 89
all 15064
imp 15065 89
+ 11780 112
= 15067 8348
+ 9217 51
= 169 15069
imp 15070 89
all 15071
imp 15072 89
imp 15073 924
all 15074
all 15075
s 11978
* 15077 5
s 15078
= 634 15079
imp 15080 89
all 15081
imp 15082 89
* 1 15079
+ 15084 127
= 17 15085
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 15083 15090
imp 15091 89
imp 15092 89
imp 15076 15093
imp 15094 89
imp 15095 89
imp 254 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15104 1718
imp 15105 89
imp 15106 89
imp 12422 15107
imp 15108 89
imp 15109 89
imp 15068 15110
imp 15111 89
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
all 15119
imp 15120 89
imp 15121 89
all 15122
imp 15123 89
imp 15066 15124
imp 15125 89
imp 15061 15126
imp 15127 89
imp 15128 2236
imp 15129 89
imp 15130 89
imp 11686 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
all 15137
imp 15138 89
imp 12037 2192
imp 2643 15140
imp 15139 15141
all 15142
all 15143
spec 14210 2593 14211
spec 15144 274 15145
spec 15056 7803 15146
spec 15039 1 15147
mp 11845 15148 3729
imp 583 924
all 15150
all 15151
= 15010 2863
imp 15153 89
all 15154
imp 15155 89
+ 2868 15008
= 17 15157
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
imp 15156 15162
imp 15163 89
imp 15164 89
imp 15152 15165
imp 15166 89
imp 15167 89
imp 254 15168
imp 15169 89
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
all 15174
imp 15175 89
subst 14773 2593 14766 14772 14785
subst 14768 14766 2593 15177 14787
imp 1610 5550
imp 15179 89
imp 15180 89
imp 254 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
* 1611 112
s 15190
+ 15191 1
= 15192 1689
imp 15193 89
all 15194
imp 15195 89
+ 1694 15190
= 17 15197
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
imp 15196 15202
imp 15203 89
imp 15204 89
imp 1686 15205
imp 15206 89
imp 15207 89
imp 254 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
all 15214
imp 15215 89
imp 15189 15216
spec 984 584 3729
spec 15217 17 15218
mp 1170 15219 3729
subst 15176 861 2593 15178 15220
mp 15007 15149 15221
mp 13894 15222 3729
subst 13930 13931 4750 14969 15223
mp 13929 3729 15224
intro 15225
gen 15226
mp 13896 13928 15227
intro 15228
dne 15229
mp 13857 3729 15230
intro 15231
gen 15232
mp 13824 13856 15233
intro 15234
dne 15235
mp 13822 3729 15236
intro 15237
gen 15238
mp 13820 13821 15239
intro 15240
dne 15241
intro 15242
intro 15243
intro 15244
gen 15245
gen 15246
gen 15247
gen 15248
gen 15249
mp 2703 13807 15250
intro 15251
imp 1560 89
* 17 373
+ 2546 15254
+ 70 15254
= 15255 15256
* 17 633
+ 15258 1
= 15259 7438
= 15258 148
imp 15260 15261
* 112 635
+ 15263 1
= 15264 8
= 15263 5
imp 15265 15266
all 15267
spec 40 2546 3729
spec 15268 70 15269
spec 15262 15254 15270
* 112 633
+ 15258 15272
= 15273 1
* 18 373
* 9423 633
= 15276 1
* 193 112
+ 148 15272
= 15278 15279
= 1 7194
mp 2537 3729 3729
intro 15282
intro 15283
mp 2544 3729 15284
intro 15285
dne 15286
imp 5124 89
imp 15288 8522
spec 1416 127 3729
spec 15289 112 15290
mp 15253 15291 3729
mp 1566 15287 15292
refl 113
law 15294
subst 15281 113 127 15293 15295
subst 9430 127 113 15296 9432
s 7194
* 15298 112
= 15299 1
+ 17 11572
+ 7756 15301
= 1 15279
= 15279 1
+ 7756 15254
+ 2812 15272
= 15306 14814
= 15272 1
* 17 4606
* 112 7170
= 15310 1
* 17 51
+ 15312 11572
+ 9761 4156
+ 1 4156
= 15314 15315
spec 53 17 3729
refl 15313
law 15318
subst 15316 15312 17 15317 15319
* 112 231
+ 9761 328
= 15321 15322
spec 14851 51 14852
spec 15323 112 15324
subst 15311 15313 15301 15320 15325
= 15272 328
refl 15254
law 15328
subst 15327 373 4606 7779 15329
subst 15308 15309 15301 15326 15330
refl 15305
law 15332
subst 15307 15254 15301 15331 15333
+ 1 15272
= 15279 15335
refl 15256
law 15337
subst 15336 70 7756 14826 15338
subst 15304 15305 15302 15334 15339
subst 15303 15256 15302 15340 15338
+ 51 4653
* 15342 17
+ 5 127
+ 51 15344
* 15345 112
= 15346 1
+ 7756 11572
+ 17 15348
+ 112 14814
+ 2812 113
= 15350 15351
spec 7178 7756 7179
spec 15352 11572 15353
* 4653 17
+ 5669 15355
* 15344 112
+ 5680 15357
= 15358 1
+ 17 15355
+ 112 15357
= 15361 113
= 15357 1
+ 7756 421
+ 2812 4750
= 15365 14814
spec 7078 17 7079
refl 15364
law 15368
subst 15366 421 11572 15367 15369
* 15344 1
+ 59 6303
= 15371 15372
spec 80 1 3729
spec 79 112 15374
spec 15373 17 15375
subst 15363 15364 15348 15370 15376
refl 15360
law 15378
subst 15362 15355 15348 15377 15379
+ 1 15357
= 15358 15381
refl 15356
law 15383
subst 15382 5669 17 14948 15384
subst 15359 15360 15349 15380 15385
* 15345 1
+ 55 15371
= 15387 15388
spec 4106 4653 4107
spec 15389 17 15390
subst 15347 15356 15349 15386 15391
subst 15347 15349 15302 15354 15392
= 15299 2749
s 113
= 15298 1
+ 4653 51
+ 15344 51
= 15398 1
+ 1 4606
+ 5 231
= 15401 3977
spec 34 1 3729
spec 33 51 15403
spec 15402 112 15404
+ 1 4657
+ 5 7182
= 15407 8
refl 15406
law 15409
subst 15408 4657 4606 7762 15410
+ 15344 1
= 15412 7176
spec 23 1 3729
spec 22 112 15414
spec 15413 51 15415
subst 15399 15406 15400 15411 15416
subst 15399 15400 15342 15405 15417
s 4653
= 1 15398
+ 4653 0
s 15421
+ 15344 0
s 15423
= 15424 193
add0 4653
law 15426
refl 15422
law 15428
subst 15425 15421 4653 15427 15429
addS 4653 0
law 15431
subst 15399 15422 15419 15430 15432
refl 15397
law 15434
subst 15420 15397 15419 15433 15435
= 15298 193
spec 7760 1 7761
refl 15395
law 15439
subst 15437 113 4653 15438 15440
subst 15396 15419 15397 15436 15441
subst 15396 15397 15342 15418 15442
* 15395 17
refl 15444
law 15445
subst 15394 15395 15342 15443 15446
subst 15300 15343 15302 15393 15447
subst 15300 15302 15256 15341 15448
subst 15280 113 127 15297 15449
= 1 7524
= 18 0
imp 1748 15452
+ 584 274
* 59 15454
= 15455 17
imp 15456 89
imp 1099 15457
imp 15458 89
imp 15459 89
imp 1714 15460
imp 15461 89
imp 15462 89
imp 1785 15463
imp 15464 89
imp 15465 89
imp 1750 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
imp 639 15480
imp 15481 89
imp 15453 15482
imp 15483 89
* 1 633
= 7524 15485
imp 10421 15486
imp 11016 15487
* 1 635
= 1073 15489
imp 10479 15490
imp 10625 15491
all 15492
= 1039 2472
imp 8442 15494
imp 10750 15495
all 15496
all 15497
spec 2478 127 3729
spec 15498 112 15499
spec 15493 17 15500
spec 15488 18 15501
mp 2511 15502 3729
= 113 0
imp 10345 15504
+ 591 127
* 59 15506
= 15507 17
imp 15508 89
imp 1099 15509
imp 15510 89
imp 15511 89
imp 8852 15512
imp 15513 89
imp 15514 89
imp 10375 15515
imp 15516 89
imp 15517 89
imp 10351 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
all 15530
imp 15531 89
imp 10350 15532
imp 15533 89
imp 15505 15534
imp 15535 89
imp 10569 15536
imp 11016 15537
spec 10684 17 10809
spec 15538 5 15539
mp 2511 15540 3729
mp 2536 15541 3729
mp 15484 15503 15542
refl 7514
law 15544
subst 15451 7514 15275 15543 15545
subst 15277 7514 15256 15450 15546
+ 2812 15301
+ 5 15548
= 1 15276
* 13767 4606
+ 17 112
* 15552 7170
= 15553 1
+ 7729 15301
+ 17 4599
+ 15556 1
+ 17 7589
= 15557 15558
+ 112 8
= 159 15560
all 15561
spec 23 5 3729
spec 15562 2812 15563
spec 15559 15301 15564
* 5 4606
+ 15566 15309
* 17 7170
+ 15568 15310
= 15569 1
+ 7729 15309
+ 15556 15310
= 15572 15557
refl 15571
law 15574
subst 15573 15309 15301 15326 15575
+ 1 15310
= 15569 15577
= 15568 1
+ 2844 2812
+ 15312 4599
= 15581 7590
refl 15580
law 15583
subst 15582 2844 5 6883 15584
* 17 231
+ 15312 70
= 15586 15587
all 14847
spec 74 5 3729
spec 15589 51 15590
spec 15588 112 15591
subst 15579 15580 7729 15585 15592
refl 15567
law 15594
subst 15578 15566 7729 15593 15595
subst 15570 15571 15555 15576 15596
* 15552 1
+ 70 328
= 15598 15599
* 135 1
+ 328 59
= 15601 15602
all 15603
spec 80 5 3729
spec 15604 17 15605
spec 15600 4606 15606
subst 15554 15567 15555 15597 15607
subst 15554 15555 15549 15565 15608
* 13767 373
* 15552 633
= 15611 15598
refl 15610
law 15613
subst 15612 373 4606 7779 15614
= 15276 15485
spec 4654 5 4655
refl 15275
law 15618
subst 15616 18 13767 15617 15619
subst 15277 15610 15551 15615 15620
subst 15277 15551 15549 15609 15621
subst 15550 15275 15549 15622 15619
+ 7729 15254
+ 15556 15272
= 15625 15557
refl 15624
law 15627
subst 15626 15254 15301 15331 15628
= 15273 15335
= 15258 1
= 15258 70
refl 2546
law 15633
subst 15632 373 4606 7779 15634
subst 15631 15566 7729 15593 15635
refl 15255
law 15637
subst 15630 2546 7729 15636 15638
subst 15274 15624 15555 15629 15639
subst 15274 15555 15549 15565 15640
subst 15274 15549 15275 15623 15641
subst 15274 15275 15256 15547 15642
mp 15257 15271 15643
mp 2547 3729 15644
intro 15645
= 15258 64
imp 2340 191
imp 2260 15648
= 1197 17
imp 15650 89
all 15651
imp 15652 89
imp 15653 191
= 25 591
imp 15655 89
all 15656
imp 15657 89
= 1133 994
imp 1247 1835
imp 15660 89
imp 15661 89
imp 15659 15662
imp 15663 89
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
imp 15658 15676
imp 15677 89
imp 15654 15678
imp 15679 89
imp 15680 191
imp 15653 15681
all 15682
spec 1860 127 3729
spec 15683 112 15684
spec 15649 17 15685
mp 1560 15686 3729
mp 2511 15687 3729
subst 9820 17 0 15688 10204
* 0 5
= 15485 15690
imp 10569 191
imp 10542 15692
spec 15683 373 15684
spec 15693 5 15694
= 128 633
imp 15696 89
all 15697
imp 15698 89
imp 5134 5124
imp 2260 15700
= 1197 5
imp 15702 89
all 15703
imp 15704 89
imp 108 15705
imp 15653 15706
all 15707
spec 125 633 3729
spec 15708 112 15709
spec 15701 373 15710
mp 1560 15711 3729
spec 102 112 3729
mp 15699 15712 15713
mp 1672 15695 15714
mp 2536 15715 3729
subst 4561 5 0 15716 4563
* 0 633
= 15718 1
= 1 15690
spec 49 1 3729
refl 48
law 15722
subst 15720 48 0 15721 15723
* 0 4606
spec 49 4606 3729
= 15718 48
* 0 373
refl 15728
law 15729
subst 15727 373 4606 7779 15730
subst 15719 15725 0 15726 15731
subst 15719 0 48 15724 15732
subst 15691 0 5 15717 15733
subst 15647 0 17 15689 15734
mp 2547 3729 15735
intro 15736
mp 15253 15646 15737
intro 15738
dne 15739
intro 15740
intro 15741
intro 15742
gen 15743
gen 15744
gen 15745
gen 15746
gen 15747
mp 2555 15252 15748
intro 15749
imp 1865 89
imp 5114 89
= 8 274
imp 15753 89
all 15754
imp 15755 89
imp 15752 15756
spec 1416 112 3729
spec 15757 17 15758
mp 15751 15759 3729
= 7514 2546
imp 1001 4729
imp 15762 89
imp 15763 89
imp 254 15764
imp 15765 89
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
all 15770
imp 15771 89
imp 15772 89
all 15773
spec 988 127 3729
= 7524 15258
* 861 127
= 15777 15263
imp 1099 89
all 15779
spec 988 17 3729
* 1038 274
* 127 861
= 15782 15783
= 69 193
imp 15785 89
all 15786
= 59 0
imp 15788 89
spec 198 59 3729
= 0 59
spec 6272 59 6273
= 231 148
imp 15793 89
all 15794
imp 15795 89
imp 235 15796
imp 565 15797
spec 326 5 3729
spec 15798 1 15799
imp 15189 235
spec 1826 584 3729
spec 15801 5 15802
mp 1920 15803 3729
mp 319 15800 15804
imp 13818 235
spec 1826 112 3729
spec 15806 1 15807
mp 1099 15808 3729
mp 235 15805 15809
mp 323 15792 15810
subst 6862 59 0 3729 6886
mp 15791 15811 15812
intro 15813
mp 15789 15790 15814
* 1003 584
* 274 1038
= 15816 15817
* 15816 193
* 15817 193
= 15819 15820
* 1143 591
* 15822 193
* 584 1003
* 15824 193
= 15823 15825
= 15822 15824
imp 15826 15827
* 1611 762
* 15829 193
= 15830 221
= 15829 5
imp 15831 15832
all 15833
spec 229 15816 3729
spec 15834 15817 15835
spec 15828 1 15836
* 15822 1
* 15824 1
= 15838 15839
* 15822 421
= 15841 1
* 69 584
* 1003 15843
* 15817 69
* 421 591
* 1143 15846
= 15847 1
* 1003 112
* 1143 127
= 15850 1
* 7812 5
* 15852 274
* 15849 17
* 15854 584
= 15855 1
* 5 5632
* 274 591
* 17 15858
* 5 15859
+ 15857 15860
* 15824 421
= 1 15862
= 15862 1
+ 274 15858
* 15865 11562
* 584 762
+ 584 15867
* 15868 11572
= 15869 1
* 274 11562
* 15858 11562
+ 15871 15872
* 584 11572
* 15867 11572
+ 15874 15875
= 15876 1
+ 15857 15872
* 17 5642
+ 15879 15875
+ 15879 1
= 15880 15881
= 15875 1
* 17 591
* 5 15884
* 274 15885
* 17 6115
* 584 15887
= 15888 1
* 274 15884
* 5 15890
* 584 6115
* 17 15892
= 15893 70
= 15892 1
* 5632 591
* 5642 1
* 112 4641
= 15897 15898
spec 14249 274 14250
spec 15899 591 15900
* 5734 591
* 5744 762
* 1 762
= 15903 15904
= 4641 6949
spec 66 274 3729
spec 15906 17 15907
refl 15902
law 15909
subst 15905 5734 5632 15908 15910
= 1 15903
* 5744 1
* 584 328
= 15913 15914
* 5793 1
* 591 59
= 15916 15917
all 15918
spec 86 274 3729
spec 15919 17 15920
spec 15915 591 15921
subst 15912 15902 15890 15922 15910
subst 15895 15902 15896 15911 15923
subst 15895 15896 15859 15901 15924
refl 15891
law 15926
subst 15894 15890 15859 15925 15927
* 275 15884
= 14889 14898
spec 14232 274 14233
spec 15930 15884 15931
* 7088 15884
* 12626 6115
* 1 6115
= 15934 15935
spec 15906 5 15907
refl 15933
law 15938
subst 15936 7088 275 15937 15939
= 1 15934
* 12626 1
* 584 70
= 15942 15943
spec 15919 5 15920
spec 15944 15884 15945
subst 15941 15933 15886 15946 15939
subst 15889 15933 15929 15940 15947
subst 15889 15929 15891 15932 15948
subst 15889 15891 15860 15928 15949
* 591 11562
* 274 15951
* 762 11572
* 584 15953
= 15954 4641
= 15953 1
* 591 17
* 5 15957
* 17 6530
= 15959 70
* 762 1
= 15961 15904
spec 66 591 3729
spec 15962 17 15963
refl 15958
law 15965
subst 15960 15957 15884 15964 15966
* 830 17
* 17 762
* 15969 1
* 17 15961
= 15970 15971
spec 14232 591 14233
spec 15972 17 15973
* 5793 17
* 762 17
* 15976 112
= 15977 2749
spec 15962 5 15963
refl 15975
law 15980
subst 15978 5793 830 15979 15981
= 1 15977
* 15976 1
* 762 70
= 15984 15985
* 12645 1
* 795 59
= 15987 15988
all 15989
spec 86 591 3729
spec 15990 5 15991
spec 15986 17 15992
subst 15983 15975 15951 15993 15981
subst 15956 15975 15968 15982 15994
subst 15956 15968 15958 15974 15995
subst 15956 15958 15885 15967 15996
refl 15952
law 15998
subst 15955 15951 15885 15997 15999
* 15867 1
* 584 15961
= 16001 16002
spec 15919 591 15920
spec 16003 11562 16004
subst 15883 15952 15886 16000 16005
subst 15883 15886 15860 15950 16006
refl 15878
law 16008
subst 15882 15872 15860 16007 16009
+ 1 15875
= 15876 16011
= 15874 1
* 5 5734
* 17 5744
= 16015 70
refl 16014
law 16017
subst 16016 5734 5632 15908 16018
* 275 17
spec 15930 17 15931
* 7088 17
* 12626 112
= 16023 2749
refl 16022
law 16025
subst 16024 7088 275 15937 16026
= 1 16023
spec 15944 17 15945
subst 16028 16022 15871 16029 16026
subst 16013 16022 16020 16027 16030
subst 16013 16020 16014 16021 16031
subst 16013 16014 15857 16019 16032
refl 15873
law 16034
subst 16012 15871 15857 16033 16035
subst 15877 15878 15861 16010 16036
* 15868 1
+ 4641 16001
= 16038 16039
* 12051 1
+ 12758 59
= 16041 16042
all 16043
spec 80 274 3729
spec 16044 15858 16045
spec 16040 11562 16046
subst 15870 15873 15861 16037 16047
* 15865 69
* 15868 421
= 16050 16038
refl 16049
law 16052
subst 16051 69 11562 14241 16053
* 1 421
= 15862 16055
= 15824 1
* 274 14858
+ 51 762
* 584 16059
= 16060 1
+ 4616 15858
* 584 51
+ 16063 15867
+ 1 15867
= 16064 16065
spec 53 274 3729
refl 16062
law 16068
subst 16066 4616 274 16067 16069
* 584 231
+ 16063 4641
= 16071 16072
* 591 8
+ 5793 12758
= 16074 16075
all 16076
spec 74 274 3729
spec 16077 51 16078
spec 16073 591 16079
subst 16061 16062 15865 16070 16080
= 15824 4641
= 1003 1
+ 1 762
= 11070 16084
spec 15 591 3729
spec 16085 51 16086
= 1 2564
= 2564 1
s 6825
= 16090 193
add0 591
law 16092
refl 14774
law 16094
subst 16091 6785 591 16093 16095
addS 591 0
law 16097
subst 16089 14774 1038 16096 16098
refl 13858
law 16100
subst 16088 13858 1038 16099 16101
subst 16083 13858 14858 16087 16102
refl 15817
law 16104
subst 16082 1038 14858 16103 16105
subst 16057 16058 15865 16081 16106
refl 15845
law 16108
subst 16056 15817 15865 16107 16109
subst 15864 16049 15866 16054 16110
subst 15864 15866 15861 16048 16111
subst 15863 15845 15861 16112 16109
+ 11562 15885
* 16114 274
+ 11572 15887
* 16116 584
= 16117 1
* 11562 274
* 15885 274
+ 16119 16120
* 11572 584
* 15887 584
+ 16122 16123
= 16124 1
+ 15857 16120
+ 15879 16123
= 16127 15881
= 16123 1
* 15884 274
* 5 16130
* 6115 584
* 17 16132
= 16133 70
= 16132 1
* 17 4861
* 112 3163
= 16137 328
spec 15962 274 15963
refl 16136
law 16140
subst 16138 4861 15858 16139 16141
* 6115 1
* 112 15961
= 16143 16144
spec 14249 591 14250
spec 16145 274 16146
subst 16135 16136 15859 16142 16147
refl 16131
law 16149
subst 16134 16130 15859 16148 16150
* 15887 1
* 17 16143
= 16152 16153
spec 14232 15884 14233
spec 16154 274 16155
subst 16129 16131 15860 16151 16156
refl 16126
law 16158
subst 16128 16120 15860 16157 16159
+ 1 16123
= 16124 16161
spec 14228 274 14234
refl 16121
law 16164
subst 16162 16119 15857 16163 16165
subst 16125 16126 15861 16160 16166
* 16116 1
+ 14226 16152
= 16168 16169
+ 4156 5
* 16171 1
* 4156 1
+ 16173 59
= 16172 16174
all 16175
spec 80 11562 3729
spec 16176 15885 16177
spec 16170 274 16178
subst 16118 16121 15861 16167 16179
= 15855 6949
= 15854 1
+ 17 15884
* 16183 5
+ 112 6115
* 16185 17
= 16186 1
* 15884 5
+ 69 16188
* 6115 17
+ 421 16190
= 16191 1
+ 11562 16188
+ 11572 16190
= 16194 11577
= 16190 1
* 17 830
* 112 15969
= 16198 1
* 11562 591
spec 14228 591 14234
* 69 591
* 421 762
= 16203 15904
refl 16202
law 16205
subst 16204 69 11562 14241 16206
= 1 16203
spec 14248 591 14251
subst 16208 16202 16197 16209 16206
subst 16199 16202 16200 16207 16210
subst 16199 16200 15885 16201 16211
* 17 5793
* 112 15976
= 16214 328
refl 16213
law 16216
subst 16215 5793 830 15979 16217
spec 16145 5 16146
subst 16196 16213 16197 16218 16219
subst 16196 16197 15885 16212 16220
refl 16193
law 16222
subst 16195 16188 15885 16221 16223
+ 1 16190
= 16191 16225
refl 16189
law 16227
subst 16226 69 11562 14241 16228
subst 16192 16193 16114 16224 16229
* 16185 1
+ 328 16143
= 16231 16232
spec 14927 15884 14928
spec 16233 5 16234
subst 16187 16189 16114 16230 16235
= 15854 7756
= 15849 1
* 14858 17
* 16059 112
= 16240 1
+ 5669 15957
+ 5680 6530
= 16243 1
+ 17 15957
+ 112 6530
= 16246 113
refl 16245
law 16248
subst 16247 15957 15884 15964 16249
+ 1 6530
= 16243 16251
refl 16242
law 16253
subst 16252 5669 17 14948 16254
subst 16244 16245 16183 16250 16255
* 16059 1
+ 55 15961
= 16257 16258
spec 4106 591 4107
spec 16259 17 16260
subst 16241 16242 16183 16256 16261
= 15849 2749
refl 7812
law 16264
subst 16263 1038 14858 16103 16265
subst 16238 16239 16183 16262 16266
refl 15852
law 16268
subst 16237 7812 16183 16267 16269
subst 16182 16184 16114 16236 16270
refl 15853
law 16272
subst 16181 15852 16114 16271 16273
subst 15856 16115 15861 16180 16274
subst 15856 15861 15845 16113 16275
= 1 15855
* 1611 274
s 16278
+ 16279 1
= 16280 1689
imp 16281 89
all 16282
imp 16283 89
+ 1694 16278
= 17 16285
imp 16286 89
all 16287
imp 16288 89
imp 16289 89
imp 16284 16290
imp 16291 89
imp 16292 89
imp 1686 16293
imp 16294 89
imp 16295 89
imp 254 16296
imp 16297 89
imp 16298 89
all 16299
imp 16300 89
imp 16301 89
all 16302
imp 16303 89
* 1576 584
s 16305
+ 16306 1
= 16307 1760
imp 16308 89
all 16309
imp 16310 89
+ 1765 16305
= 17 16312
imp 16313 89
all 16314
imp 16315 89
imp 16316 89
imp 16311 16317
imp 16318 89
imp 16319 89
imp 1757 16320
imp 16321 89
imp 16322 89
imp 254 16323
imp 16324 89
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
all 16329
imp 16330 89
+ 1038 127
= 16332 1003
= 8445 1003
imp 16334 89
all 16335
imp 16336 89
imp 16337 8560
= 10685 1143
imp 16339 89
all 16340
imp 16341 89
= 14406 1257
imp 14431 8608
imp 16344 89
imp 16345 89
imp 8492 16346
imp 16347 89
imp 16348 89
imp 16343 16349
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 16342 16363
imp 16364 89
imp 16338 16365
imp 16366 89
= 8883 1143
imp 16368 89
all 16369
imp 16370 89
imp 16371 8639
= 11064 1611
imp 16373 89
all 16374
imp 16375 89
= 14499 1220
imp 14524 8687
imp 16378 89
imp 16379 89
imp 8927 16380
imp 16381 89
imp 16382 89
imp 16377 16383
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
all 16392
imp 16393 89
imp 16394 89
all 16395
imp 16396 89
imp 16376 16397
imp 16398 89
imp 16372 16399
imp 16400 89
+ 1003 274
= 16402 1143
* 1257 591
s 16404
+ 16405 1
= 16406 9047
imp 16407 89
all 16408
imp 16409 89
+ 9052 16404
= 17 16411
imp 16412 89
all 16413
imp 16414 89
imp 16415 89
imp 16410 16416
imp 16417 89
imp 16418 89
imp 9045 16419
imp 16420 89
imp 16421 89
imp 254 16422
imp 16423 89
imp 16424 89
all 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
* 15849 1
* 16431 584
= 16432 15850
imp 15772 16433
imp 16331 16434
imp 16430 16435
imp 16403 16436
imp 16401 16437
= 9097 1611
imp 16439 89
all 16440
imp 16441 89
imp 16442 8783
= 11173 1576
imp 16444 89
all 16445
imp 16446 89
= 14594 8357
imp 14619 8858
imp 16449 89
imp 16450 89
imp 9141 16451
imp 16452 89
imp 16453 89
imp 16448 16454
imp 16455 89
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
all 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 16447 16468
imp 16469 89
imp 16443 16470
imp 16471 89
+ 1143 584
= 16473 1611
* 1220 762
s 16475
+ 16476 1
= 16477 8288
imp 16478 89
all 16479
imp 16480 89
+ 8293 16475
= 17 16482
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
imp 16481 16487
imp 16488 89
imp 16489 89
imp 8285 16490
imp 16491 89
imp 16492 89
imp 254 16493
imp 16494 89
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
all 16499
imp 16500 89
imp 1142 5504
imp 16502 89
imp 16503 89
imp 254 16504
imp 16505 89
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
all 16510
imp 16511 89
= 5189 16278
imp 16512 16513
imp 9072 16514
imp 16501 16515
imp 16474 16516
imp 16472 16517
all 16518
= 9276 1576
imp 16520 89
all 16521
imp 16522 89
= 762 0
imp 16523 16524
= 11931 1257
imp 16526 89
all 16527
imp 16528 89
+ 8357 112
= 16530 8278
= 634 9116
imp 16532 89
all 16533
imp 16534 89
+ 9121 127
= 17 16536
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 16535 16541
imp 16542 89
imp 16543 89
imp 9114 16544
imp 16545 89
imp 16546 89
imp 254 16547
imp 16548 89
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
* 59 1256
= 16556 17
imp 16557 89
imp 1099 16558
imp 16559 89
imp 16560 89
imp 16555 16561
imp 16562 89
imp 16563 89
imp 9320 16564
imp 16565 89
imp 16566 89
imp 16531 16567
imp 16568 89
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 16529 16581
imp 16582 89
imp 16525 16583
imp 16584 89
+ 1611 591
= 16586 1576
imp 15189 1286
imp 14347 16588
imp 8385 16589
imp 16587 16590
imp 16585 16591
all 16592
all 16593
+ 8286 1
= 16595 1257
imp 16596 89
all 16597
imp 16598 89
= 795 0
imp 16599 16600
= 12172 1220
imp 16602 89
all 16603
imp 16604 89
+ 8278 112
= 16606 8349
s 12388
= 169 16608
imp 16609 89
all 16610
imp 16611 89
imp 16612 924
all 16613
all 16614
* 9003 5
s 16616
= 1002 16617
imp 16618 89
all 16619
imp 16620 89
* 1 16617
+ 16622 274
= 17 16623
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
imp 16621 16628
imp 16629 89
imp 16630 89
imp 16615 16631
imp 16632 89
imp 16633 89
imp 254 16634
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
all 16640
imp 16641 89
= 634 9295
imp 16643 89
all 16644
imp 16645 89
+ 9300 127
= 17 16647
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
imp 16646 16652
imp 16653 89
imp 16654 89
imp 9293 16655
imp 16656 89
imp 16657 89
imp 254 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
* 59 1219
= 16667 17
imp 16668 89
imp 1099 16669
imp 16670 89
imp 16671 89
imp 16666 16672
imp 16673 89
imp 16674 89
imp 16642 16675
imp 16676 89
imp 16677 89
imp 16607 16678
imp 16679 89
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
all 16690
imp 16691 89
imp 16605 16692
imp 16693 89
imp 16601 16694
imp 16695 89
imp 1099 8604
imp 14431 16697
imp 8492 16698
imp 16343 16699
imp 16696 16700
all 16701
all 16702
all 16703
+ 8358 1
= 16705 1220
imp 16706 89
all 16707
imp 16708 89
imp 16709 1202
= 12377 8357
imp 16711 89
all 16712
imp 16713 89
+ 8349 112
= 16715 8457
s 14107
= 169 16717
imp 16718 89
all 16719
imp 16720 89
imp 16721 924
all 16722
all 16723
* 9219 5
s 16725
= 1002 16726
imp 16727 89
all 16728
imp 16729 89
* 1 16726
+ 16731 274
= 17 16732
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
imp 16730 16737
imp 16738 89
imp 16739 89
imp 16724 16740
imp 16741 89
imp 16742 89
imp 254 16743
imp 16744 89
imp 16745 89
all 16746
imp 16747 89
imp 16748 89
all 16749
imp 16750 89
= 634 16617
imp 16752 89
all 16753
imp 16754 89
+ 16622 127
= 17 16756
imp 16757 89
all 16758
imp 16759 89
imp 16760 89
imp 16755 16761
imp 16762 89
imp 16763 89
imp 16615 16764
imp 16765 89
imp 16766 89
imp 254 16767
imp 16768 89
imp 16769 89
all 16770
imp 16771 89
imp 16772 89
all 16773
imp 16774 89
imp 16775 1290
imp 16776 89
imp 16777 89
imp 16751 16778
imp 16779 89
imp 16780 89
imp 16716 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
all 16793
imp 16794 89
imp 16714 16795
imp 16796 89
imp 16710 16797
imp 16798 89
imp 14524 1543
imp 8927 16800
imp 16377 16801
imp 16799 16802
all 16803
all 16804
all 16805
all 16806
+ 8465 1
= 16808 584
imp 16809 89
all 16810
imp 16811 89
imp 16812 1202
= 1204 8278
imp 16814 89
all 16815
imp 16816 89
= 1209 8792
v n23
s 16819
= 169 16820
imp 16821 89
all 16822
imp 16823 89
imp 16824 924
all 16825
all 16826
s 16608
* 16828 5
s 16829
= 1002 16830
imp 16831 89
all 16832
imp 16833 89
* 1 16830
+ 16835 274
= 17 16836
imp 16837 89
all 16838
imp 16839 89
imp 16840 89
imp 16834 16841
imp 16842 89
imp 16843 89
imp 16827 16844
imp 16845 89
imp 16846 89
imp 254 16847
imp 16848 89
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
all 16853
imp 16854 89
imp 16855 1293
imp 16856 89
imp 16857 89
imp 16818 16858
imp 16859 89
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
all 16864
imp 16865 89
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
imp 16817 16872
imp 16873 89
imp 16813 16874
imp 16875 89
= 1133 8357
imp 9141 1544
imp 16877 16878
imp 16876 16879
all 16880
all 16881
all 16882
all 16883
all 16884
spec 1553 1003 3729
spec 16885 1038 16886
spec 16807 274 16887
spec 16704 127 16888
spec 16594 15849 16889
spec 16519 7812 16890
spec 16438 5 16891
mp 16367 16892 3729
= 16402 1
s 15506
+ 762 274
s 16896
= 16897 193
refl 16895
law 16899
subst 16898 15506 762 3729 16900
+ 127 591
+ 51 16902
= 1 16897
= 16897 1
+ 16902 51
+ 274 762
+ 16907 51
= 16908 1
+ 127 14858
spec 7151 591 7157
+ 127 13858
+ 274 2564
= 16913 2262
refl 16912
law 16915
subst 16914 13858 14858 16087 16916
+ 16907 1
+ 274 11070
= 16918 16919
+ 9516 1
= 16921 7152
all 16922
spec 23 127 3729
spec 16923 591 16924
spec 16920 51 16925
subst 16909 16912 16910 16917 16926
subst 16909 16910 16903 16911 16927
s 16902
= 1 16908
+ 16902 0
s 16931
+ 16907 0
s 16933
= 16934 193
add0 16902
law 16936
refl 16932
law 16938
subst 16935 16931 16902 16937 16939
addS 16902 0
law 16941
subst 16909 16932 16929 16940 16942
refl 16906
law 16944
subst 16930 16906 16929 16943 16945
spec 16085 127 16086
subst 16898 15506 16902 16947 16900
subst 16905 16929 16906 16946 16948
subst 16905 16906 16903 16928 16949
subst 16904 16895 16903 16950 16900
+ 14858 127
+ 16059 274
= 16953 1
+ 51 15506
+ 51 16896
= 16956 231
refl 16955
law 16958
subst 16957 15506 16902 16947 16959
+ 16059 1
+ 51 11070
= 16961 16962
spec 3979 591 3980
spec 16963 127 16964
subst 16954 16955 16903 16960 16965
= 16402 4610
refl 16332
law 16968
subst 16967 1038 14858 16103 16969
subst 16894 16952 16903 16966 16970
subst 16894 16903 16895 16951 16971
subst 16894 16895 1003 16901 16972
mp 16333 16893 16973
= 2256 1578
imp 16975 89
all 16976
imp 16977 89
+ 1583 584
= 17 16979
imp 16980 89
all 16981
imp 16982 89
imp 16983 89
imp 16978 16984
imp 16985 89
imp 16986 89
imp 1575 16987
imp 16988 89
imp 16989 89
imp 254 16990
imp 16991 89
imp 16992 89
all 16993
imp 16994 89
imp 16995 89
all 16996
imp 16997 89
imp 1255 9610
imp 16999 89
imp 17000 89
imp 254 17001
imp 17002 89
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
all 17007
imp 17008 89
* 1257 112
s 17010
+ 17011 1
= 17012 9047
imp 17013 89
all 17014
imp 17015 89
+ 9052 17010
= 17 17017
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
imp 17016 17022
imp 17023 89
imp 17024 89
imp 9045 17025
imp 17026 89
imp 17027 89
imp 254 17028
imp 17029 89
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
imp 17009 17036
spec 984 762 3729
spec 17037 112 17038
mp 16998 17039 3729
mp 16331 16974 17040
imp 1575 9581
imp 17042 89
imp 17043 89
imp 254 17044
imp 17045 89
imp 17046 89
all 17047
imp 17048 89
imp 17049 89
all 17050
imp 17051 89
* 1576 112
s 17053
+ 17054 1
= 17055 1760
imp 17056 89
all 17057
imp 17058 89
+ 1765 17053
= 17 17060
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
imp 17059 17065
imp 17066 89
imp 17067 89
imp 1757 17068
imp 17069 89
imp 17070 89
imp 254 17071
imp 17072 89
imp 17073 89
all 17074
imp 17075 89
imp 17076 89
all 17077
imp 17078 89
imp 17052 17079
spec 984 591 3729
spec 17080 17 17081
mp 1896 17082 3729
mp 16304 17041 17083
mp 1065 17084 3729
subst 16277 15853 15849 17085 16273
subst 15851 15853 15845 16276 17086
* 1143 1
= 15847 17088
= 15506 762
imp 11068 8639
imp 11134 8687
imp 17092 89
imp 17093 89
imp 11110 17094
imp 17095 89
imp 17096 89
imp 11076 17097
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
all 17106
imp 17107 89
imp 17108 89
all 17109
imp 17110 89
imp 11074 17111
imp 17112 89
imp 17091 17113
imp 17114 89
imp 11859 8783
imp 11891 8858
imp 17117 89
imp 17118 89
imp 11217 17119
imp 17120 89
imp 17121 89
imp 11867 17122
imp 17123 89
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
imp 11865 17136
imp 17137 89
imp 17116 17138
imp 17139 89
= 16896 795
= 1197 1259
imp 17142 89
all 17143
imp 17144 89
+ 1264 591
= 17 17146
imp 17147 89
all 17148
imp 17149 89
imp 17150 89
imp 17145 17151
imp 17152 89
imp 17153 89
imp 1255 17154
imp 17155 89
imp 17156 89
imp 254 17157
imp 17158 89
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
all 17163
imp 17164 89
* 328 591
= 17166 127
imp 15772 17167
imp 16998 17168
imp 17165 17169
imp 17141 17170
imp 17140 17171
imp 12065 16524
imp 12097 16561
imp 17174 89
imp 17175 89
imp 11977 17176
imp 17177 89
imp 17178 89
imp 12073 17179
imp 17180 89
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
all 17185
imp 17186 89
imp 17187 89
all 17188
imp 17189 89
imp 17190 89
all 17191
imp 17192 89
imp 12071 17193
imp 17194 89
imp 17173 17195
imp 17196 89
+ 795 584
= 17198 994
= 10685 1222
imp 17200 89
all 17201
imp 17202 89
+ 1227 762
= 17 17204
imp 17205 89
all 17206
imp 17207 89
imp 17208 89
imp 17203 17209
imp 17210 89
imp 17211 89
imp 1218 17212
imp 17213 89
imp 17214 89
imp 254 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
imp 17220 89
all 17221
imp 17222 89
= 1285 274
imp 16512 17224
imp 1284 17225
imp 17223 17226
imp 17199 17227
imp 17197 17228
all 17229
imp 12304 16600
imp 12336 16672
imp 17232 89
imp 17233 89
imp 12218 17234
imp 17235 89
imp 17236 89
imp 12312 17237
imp 17238 89
imp 17239 89
all 17240
imp 17241 89
imp 17242 89
all 17243
imp 17244 89
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
all 17249
imp 17250 89
imp 12310 17251
imp 17252 89
imp 17231 17253
imp 17254 89
+ 994 591
= 17256 1135
imp 15189 8604
imp 5327 17258
imp 10729 17259
imp 17257 17260
imp 17255 17261
all 17262
all 17263
= 994 0
imp 14023 17265
* 59 1248
= 17267 17
imp 17268 89
imp 1099 17269
imp 17270 89
imp 17271 89
imp 14055 17272
imp 17273 89
imp 17274 89
imp 12422 17275
imp 17276 89
imp 17277 89
imp 14031 17278
imp 17279 89
imp 17280 89
all 17281
imp 17282 89
imp 17283 89
all 17284
imp 17285 89
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
all 17290
imp 17291 89
imp 14029 17292
imp 17293 89
imp 17266 17294
imp 17295 89
imp 1099 8683
imp 11134 17297
imp 11110 17298
imp 11076 17299
imp 17296 17300
all 17301
all 17302
all 17303
= 14096 1219
imp 17305 89
all 17306
imp 17307 89
imp 17308 1202
+ 1219 1
= 17310 1248
imp 17311 89
all 17312
imp 17313 89
+ 8348 112
= 17315 8456
= 634 12397
imp 17317 89
all 17318
imp 17319 89
+ 12402 127
= 17 17321
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
imp 17320 17326
imp 17327 89
imp 17328 89
imp 12395 17329
imp 17330 89
imp 17331 89
imp 254 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
imp 17340 1290
imp 17341 89
imp 17342 89
imp 14141 17343
imp 17344 89
imp 17345 89
imp 17316 17346
imp 17347 89
imp 17348 89
all 17349
imp 17350 89
imp 17351 89
all 17352
imp 17353 89
imp 17354 89
all 17355
imp 17356 89
imp 17357 89
all 17358
imp 17359 89
imp 17314 17360
imp 17361 89
imp 17309 17362
imp 17363 89
imp 11891 1543
imp 11217 17365
imp 11867 17366
imp 17364 17367
all 17368
all 17369
all 17370
all 17371
+ 8278 1
= 17373 584
imp 17374 89
all 17375
imp 17376 89
imp 17377 1202
= 1204 1211
imp 17379 89
all 17380
imp 17381 89
= 1209 8791
= 169 16819
imp 17384 89
all 17385
imp 17386 89
imp 17387 924
all 17388
all 17389
* 16608 5
s 17391
= 1002 17392
imp 17393 89
all 17394
imp 17395 89
* 1 17392
+ 17397 274
= 17 17398
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
imp 17396 17403
imp 17404 89
imp 17405 89
imp 17390 17406
imp 17407 89
imp 17408 89
imp 254 17409
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
imp 17414 89
all 17415
imp 17416 89
imp 17417 1293
imp 17418 89
imp 17419 89
imp 17383 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 17425 89
all 17426
imp 17427 89
imp 17428 89
all 17429
imp 17430 89
imp 17431 89
all 17432
imp 17433 89
imp 17382 17434
imp 17435 89
imp 17378 17436
imp 17437 89
= 1133 1248
imp 11977 1544
imp 17439 17440
imp 17438 17441
all 17442
all 17443
all 17444
all 17445
all 17446
spec 1553 762 3729
spec 17447 591 17448
spec 17372 584 17449
spec 17304 127 17450
spec 17264 112 17451
spec 17230 17 17452
spec 17172 5 17453
mp 17115 17454 3729
mp 17090 17455 3729
mp 16998 17456 3729
mp 1896 17457 3729
mp 1065 17458 3729
refl 15844
law 17460
subst 17089 15843 112 17459 17461
subst 15848 15849 15845 17087 17462
* 5 12756
* 17 15867
* 5 17465
+ 17464 17466
= 1 15847
* 16059 17464
+ 51 795
* 17 12837
* 17470 17471
= 17472 1
* 51 17464
* 762 17464
+ 17474 17475
* 51 17471
* 795 17471
+ 17477 17478
= 17479 1
+ 17464 17475
+ 17471 17478
+ 17471 1
= 17482 17483
= 17478 1
* 762 12756
* 5 17486
* 795 12837
* 17 17488
= 17489 70
= 17488 1
* 17 3163
* 112 4822
= 17493 328
* 795 1
* 1 795
= 17495 17496
spec 66 762 3729
spec 17497 584 17498
refl 17492
law 17500
subst 17494 3163 15867 17499 17501
* 15969 584
* 6146 1
* 112 17495
= 17504 17505
spec 14249 762 14250
spec 17506 584 17507
* 15976 584
* 795 112
* 17510 591
= 17511 6969
spec 17497 17 17498
refl 17509
law 17514
subst 17512 15976 15969 17513 17515
= 1 17511
* 17510 1
* 795 328
= 17518 17519
* 994 5
* 17521 1
* 994 59
= 17522 17523
all 17524
spec 86 762 3729
spec 17525 17 17526
spec 17520 584 17527
subst 17517 17509 17486 17528 17515
subst 17491 17509 17503 17516 17529
subst 17491 17503 17492 17508 17530
subst 17491 17492 17465 17502 17531
refl 17487
law 17533
subst 17490 17486 17465 17532 17534
* 2719 12756
* 17 795
* 17537 1
* 17 17495
= 17538 17539
spec 14232 762 14233
spec 17540 12756 17541
* 12633 12756
* 795 17
* 17544 12837
* 1 12837
= 17545 17546
spec 17497 5 17498
refl 17543
law 17549
subst 17547 12633 2719 17548 17550
= 1 17545
* 17544 1
* 795 70
= 17553 17554
spec 17525 5 17526
spec 17555 12756 17556
subst 17552 17543 17475 17557 17550
subst 17485 17543 17536 17551 17558
subst 17485 17536 17487 17542 17559
subst 17485 17487 17466 17535 17560
refl 17481
law 17562
subst 17484 17475 17466 17561 17563
+ 1 17478
= 17479 17565
spec 56 17464 3729
refl 17476
law 17568
subst 17566 17474 17464 17567 17569
subst 17480 17481 17467 17564 17570
* 17470 1
+ 55 17495
= 17572 17573
spec 4106 762 4107
spec 17574 17464 17575
subst 17473 17476 17467 17571 17576
* 16059 15843
* 17470 15846
= 17579 17572
= 15846 1
* 11562 584
spec 14228 584 14234
= 15846 6969
refl 15843
law 17585
subst 17584 69 11562 14241 17586
subst 17581 17582 17464 17583 17587
refl 17578
law 17589
subst 17580 15843 17464 17588 17590
* 1 15846
= 15847 17592
= 1143 1
+ 1 795
= 11861 17595
spec 15 762 3729
spec 17596 51 17597
= 1 2604
= 2604 1
+ 795 0
s 17601
= 17602 193
add0 762
law 17604
refl 16090
law 17606
subst 17603 6825 762 17605 17607
addS 762 0
law 17609
subst 17600 16090 1003 17608 17610
refl 2564
law 17612
subst 17599 2564 1003 17611 17613
subst 17594 2564 16059 17598 17614
subst 17593 1003 16059 17615 17461
subst 15848 17578 17469 17591 17616
subst 15848 17469 17467 17577 17617
subst 17468 15844 17467 17618 17461
* 15868 11562
* 591 795
+ 591 17621
* 17622 11572
= 17623 1
* 584 11562
* 15867 11562
+ 17625 17626
* 591 11572
* 17621 11572
+ 17628 17629
= 17630 1
+ 17464 17626
+ 17471 17629
= 17633 17483
= 17629 1
* 5 15969
* 584 17636
* 17 6146
* 591 17638
= 17639 1
* 584 15969
* 5 17641
* 591 6146
* 17 17643
= 17644 70
= 17643 1
* 12756 762
spec 14907 762 14908
* 12626 762
* 6489 795
= 17650 17496
refl 17649
law 17652
subst 17651 12626 12756 12761 17653
= 1 17650
* 6489 1
* 591 328
= 17656 17657
* 12633 1
* 762 59
= 17659 17660
all 17661
spec 86 584 3729
spec 17662 17 17663
spec 17658 762 17664
subst 17655 17649 17641 17665 17653
subst 17646 17649 17647 17654 17666
subst 17646 17647 17465 17648 17667
refl 17642
law 17669
subst 17645 17641 17465 17668 17670
* 2406 15969
* 15884 1
* 17 12758
= 17673 17674
spec 14232 584 14233
spec 17675 15969 17676
* 4640 15969
* 15957 6146
* 1 6146
= 17679 17680
spec 12759 5 12760
refl 17678
law 17683
subst 17681 4640 2406 17682 17684
= 1 17679
* 15957 1
* 591 70
= 17687 17688
spec 17662 5 17663
spec 17689 15969 17690
subst 17686 17678 17637 17691 17684
subst 17640 17678 17672 17685 17692
subst 17640 17672 17642 17677 17693
subst 17640 17642 17466 17671 17694
* 762 11562
* 584 17696
* 795 11572
* 591 17698
= 17699 12758
= 17698 1
* 5 15976
* 17 17510
= 17703 70
refl 17702
law 17705
subst 17704 15976 15969 17513 17706
* 2719 17
spec 17540 17 17541
* 12633 17
* 17544 112
= 17711 2749
refl 17710
law 17713
subst 17712 12633 2719 17548 17714
= 1 17711
spec 17555 17 17556
subst 17716 17710 17696 17717 17714
subst 17701 17710 17708 17715 17718
subst 17701 17708 17702 17709 17719
subst 17701 17702 17636 17707 17720
refl 17697
law 17722
subst 17700 17696 17636 17721 17723
* 17621 1
* 591 17495
= 17725 17726
spec 17662 762 17663
spec 17727 11562 17728
subst 17635 17697 17637 17724 17729
subst 17635 17637 17466 17695 17730
refl 17632
law 17732
subst 17634 17626 17466 17731 17733
+ 1 17629
= 17630 17735
= 17628 1
* 5 12626
* 17 6489
= 17739 70
refl 17738
law 17741
subst 17740 12626 12756 12761 17742
* 2406 17
spec 17675 17 17676
* 4640 17
* 15957 112
= 17747 2749
refl 17746
law 17749
subst 17748 4640 2406 17682 17750
= 1 17747
spec 17689 17 17690
subst 17752 17746 17625 17753 17750
subst 17737 17746 17744 17751 17754
subst 17737 17744 17738 17745 17755
subst 17737 17738 17464 17743 17756
refl 17627
law 17758
subst 17736 17625 17464 17757 17759
subst 17631 17632 17467 17734 17760
* 17622 1
+ 12758 17725
= 17762 17763
* 12290 1
+ 15961 59
= 17765 17766
all 17767
spec 80 584 3729
spec 17768 15867 17769
spec 17764 11562 17770
subst 17624 17627 17467 17761 17771
* 15868 69
* 17622 421
= 17774 17762
refl 17773
law 17776
subst 17775 69 11562 14241 17777
= 15841 16055
= 15822 1
* 16059 584
* 17470 591
= 17782 1
* 51 584
+ 17784 3163
* 51 591
+ 17786 4822
= 17787 1
+ 584 3163
+ 591 4822
= 17790 5297
refl 17789
law 17792
subst 17791 3163 15867 17499 17793
+ 1 4822
= 17787 17795
spec 56 584 3729
refl 17785
law 17798
subst 17796 17784 584 17797 17799
subst 17788 17789 15868 17794 17800
spec 17574 584 17575
subst 17783 17785 15868 17801 17802
= 15822 6969
refl 15816
law 17805
subst 17804 1003 16059 17615 17806
subst 17780 17781 15868 17803 17807
* 15816 69
refl 17809
law 17810
subst 17779 15816 15868 17808 17811
subst 15842 17773 17620 17778 17812
subst 15842 17620 17467 17772 17813
subst 15842 17467 15844 17619 17814
subst 15842 15844 15845 17463 17815
subst 15840 69 193 3729 17816
mp 15821 15837 17817
mp 15818 3729 17818
intro 17819
gen 17820
mp 15787 15815 17821
intro 17822
dne 17823
mp 15784 3729 17824
intro 17825
gen 17826
mp 15780 15781 17827
intro 17828
dne 17829
mp 15778 3729 17830
intro 17831
gen 17832
mp 15774 15775 17833
intro 17834
dne 17835
mp 15776 3729 17836
intro 17837
gen 17838
mp 15774 15775 17839
intro 17840
dne 17841
mp 15761 3729 17842
intro 17843
gen 17844
mp 1869 15760 17845
intro 17846
dne 17847
mp 2473 3729 17848
intro 17849
= 643 2546
imp 2191 191
imp 1560 17852
imp 5120 191
= 25 584
imp 17855 89
all 17856
imp 17857 89
= 1133 795
imp 2292 1835
imp 17860 89
imp 17861 89
imp 17859 17862
imp 17863 89
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
all 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
imp 17873 89
all 17874
imp 17875 89
imp 17858 17876
imp 17877 89
imp 17854 17878
imp 17879 89
imp 17880 191
imp 5120 17881
all 17882
spec 1860 112 3729
spec 17883 17 17884
spec 17853 5 17885
mp 1865 17886 3729
mp 1944 17887 3729
subst 4561 5 0 17888 4563
* 633 0
* 1 373
= 17890 17891
imp 1748 191
imp 1785 1721
imp 17894 89
imp 17895 89
imp 1750 17896
imp 17897 89
imp 17898 89
all 17899
imp 17900 89
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
all 17908
imp 17909 89
imp 639 17910
imp 17911 89
imp 17893 17912
imp 17913 89
imp 17914 191
imp 1748 17915
= 10341 17
imp 17917 89
all 17918
imp 17919 89
imp 17920 191
= 25 861
imp 17922 89
all 17923
imp 17924 89
= 1133 1143
imp 10375 1835
imp 17927 89
imp 17928 89
imp 17926 17929
imp 17930 89
imp 17931 89
all 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
imp 17937 89
all 17938
imp 17939 89
imp 17940 89
all 17941
imp 17942 89
imp 17925 17943
imp 17944 89
imp 17921 17945
imp 17946 89
imp 17947 191
imp 17920 17948
all 17949
spec 1860 373 3729
spec 17950 168 17951
spec 17916 1 17952
= 1744 6
imp 17954 89
all 17955
imp 17956 89
imp 5114 17957
spec 175 373 3729
spec 17958 17 17959
mp 1865 17960 3729
mp 2077 17953 17961
mp 2470 17962 3729
subst 4344 1 0 17963 4364
= 17890 1
* 0 168
= 1 15728
= 15728 1
* 0 4604
spec 49 4604 3729
= 15728 48
refl 17966
law 17972
subst 17971 168 4604 4676 17973
subst 17968 17969 0 17970 17974
subst 17967 17966 0 17975 17973
* 4606 0
mul0 4606
law 17978
* 1 0
= 17890 17980
* 373 0
refl 17982
law 17983
subst 17981 373 4606 7779 17984
subst 17965 17977 0 17979 17985
subst 17965 0 17966 17976 17986
subst 17892 0 1 17964 17987
subst 17851 0 5 17889 17988
mp 2473 3729 17989
intro 17990
mp 15751 17850 17991
intro 17992
dne 17993
intro 17994
intro 17995
gen 17996
gen 17997
gen 17998
gen 17999
mp 2479 15750 18000
intro 18001
imp 362 354
spec 206 5 3729
spec 18003 1 18004
mp 200 18005 3729
imp 1870 444
imp 132 191
imp 18008 89
imp 18007 18009
imp 18010 89
imp 18011 89
all 18012
imp 18013 89
spec 18012 1 3729
intro 3729
mp 2439 3729 18016
mp 117 3729 3729
intro 18018
dne 18019
intro 18020
mp 2440 18017 18021
intro 18022
mp 2443 18015 18023
intro 18024
mp 18014 3729 18025
intro 18026
gen 18027
mp 203 18006 18028
intro 18029
dne 18030
mp 2446 3729 18031
intro 18032
+ 1 0
= 18034 5
imp 204 18035
imp 108 990
imp 18037 89
imp 18036 18038
imp 18039 89
spec 2444 0 3729
= 5708 1
spec 214 1 3729
spec 213 5 18043
mp 204 18044 3729
mp 108 18045 3729
add0 1
law 18047
subst 18042 1 5 18046 18048
intro 18049
mp 18036 3729 18050
intro 3761
mp 18037 18051 18052
intro 18053
mp 18040 18041 18054
intro 18055
mp 2446 3729 18056
intro 18057
mp 200 18033 18058
intro 18059
dne 18060
gen 18061
gen 18062
mp 2448 18002 18063
intro 18064
= 5 51
= 17 51
= 634 5670
imp 18068 89
all 18069
imp 18070 89
+ 13414 127
= 112 18072
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
imp 18071 18077
imp 18078 89
= 7 5670
imp 18080 89
all 18081
imp 18082 89
+ 13414 5
= 112 18084
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
imp 18083 18089
imp 18090 89
imp 18091 10005
imp 18079 18092
= 169 5681
imp 18094 89
all 18095
imp 18096 89
* 1 5681
+ 18098 17
= 127 18099
imp 18100 89
all 18101
imp 18102 89
imp 18103 89
imp 18097 18104
imp 18105 89
= 7 5681
imp 18107 89
all 18108
imp 18109 89
+ 18098 5
= 127 18111
imp 18112 89
all 18113
imp 18114 89
imp 18115 89
imp 18110 18116
imp 18117 89
imp 18118 104
imp 18106 18119
all 18120
= 584 534
imp 18122 89
all 18123
imp 18124 89
imp 18125 89
imp 532 18126
imp 18127 89
= 584 689
imp 18129 89
all 18130
imp 18131 89
imp 18132 89
imp 688 18133
imp 18134 89
imp 18135 104
imp 18128 18136
all 18137
all 18138
all 18139
spec 702 5 3729
spec 18140 1 18141
spec 700 0 18142
spec 18121 17 18143
spec 18093 51 18144
mp 1429 18145 3729
mp 254 18146 3729
intro 18147
mp 1429 3729 3729
intro 18149
intro 18150
mp 2425 3729 18151
intro 18152
dne 18153
mp 1429 18148 18154
intro 18155
mp 2424 3729 3729
intro 18157
intro 18158
mp 2425 3729 18159
intro 18160
dne 18161
mp 2424 18156 18162
intro 18163
mp 2426 3729 3729
intro 18165
intro 18166
mp 2428 3729 18167
intro 18168
dne 18169
mp 2426 18164 18170
intro 18171
mp 2428 3729 13739
intro 18173
dne 18174
mp 254 18172 18175
intro 18176
mp 2429 18177 3729
mp 18067 3729 18178
intro 18179
gen 18180
mp 2431 3729 18181
intro 18182
dne 18183
mp 18066 3729 18184
intro 18185
gen 18186
mp 2434 3729 18187
intro 18188
dne 18189
intro 18190
gen 18191
gen 18192
mp 2438 18065 18193
intro 18194
imp 258 1331
= 2 17
imp 18197 89
all 18198
imp 18199 89
= 1333 274
imp 1030 1391
imp 18202 89
imp 18203 89
imp 18201 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
all 18216
imp 18217 89
imp 18200 18218
imp 18219 89
imp 18196 18220
imp 18221 89
= 737 0
imp 18223 89
all 18224
imp 18225 89
imp 18226 191
= 1333 584
imp 1170 2370
imp 18229 89
imp 18230 89
imp 18228 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
imp 3751 18245
imp 18246 89
imp 18227 18247
imp 18248 89
= 5 55
imp 18249 18250
imp 938 18251
imp 11395 18252
imp 11439 2236
imp 18254 89
imp 18255 89
imp 1382 18256
imp 18257 89
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
all 18262
imp 18263 89
imp 2391 2192
imp 1382 18265
imp 18264 18266
all 18267
= 1197 0
imp 18269 89
all 18270
imp 18271 89
imp 18272 191
= 2 591
imp 18274 89
all 18275
imp 18276 89
= 1333 994
imp 1247 2370
imp 18279 89
imp 18280 89
imp 18278 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
imp 18289 89
all 18290
imp 18291 89
imp 18292 89
all 18293
imp 18294 89
imp 18277 18295
imp 18296 89
imp 18273 18297
imp 18298 89
imp 18299 2236
imp 18300 89
imp 18301 89
imp 1382 18302
imp 18303 89
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
imp 11384 2192
imp 1382 18311
imp 18310 18312
all 18313
all 18314
= 10685 584
imp 18316 89
all 18317
imp 18318 89
imp 18319 191
= 1204 762
imp 18321 89
all 18322
imp 18323 89
= 1209 1135
imp 10729 2213
imp 18326 89
imp 18327 89
imp 18325 18328
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
all 18334
imp 18335 89
imp 18336 89
all 18337
imp 18338 89
imp 18339 89
all 18340
imp 18341 89
imp 18324 18342
imp 18343 89
imp 18320 18344
imp 18345 89
imp 18346 2236
imp 18347 89
imp 18348 89
imp 1194 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
all 18355
imp 18356 89
= 2256 127
imp 18358 89
all 18359
imp 18360 89
imp 18361 191
= 1567 795
imp 2292 2170
imp 18364 89
imp 18365 89
imp 18363 18366
imp 18367 89
imp 18368 89
all 18369
imp 18370 89
imp 18371 89
all 18372
imp 18373 89
imp 18374 89
all 18375
imp 18376 89
imp 18377 89
all 18378
imp 18379 89
imp 9515 18380
imp 18381 89
imp 18362 18382
imp 18383 89
imp 18384 2192
imp 2166 18385
imp 18357 18386
all 18387
all 18388
all 18389
spec 2254 5 3729
spec 18390 0 18391
spec 18315 1 18392
spec 18268 51 18393
spec 18253 51 18394
mp 2402 18395 3729
mp 938 18396 3729
spec 1412 5 3729
mp 18222 18397 18398
subst 104 4065 51 4070 18399
intro 18400
gen 18401
gen 18402
mp 2405 18195 18403
intro 18404
+ 5680 1
= 18406 17
imp 18407 89
all 18408
imp 18409 89
= 113 5680
imp 18411 89
all 18412
imp 18413 89
= 128 5756
imp 18415 89
all 18416
imp 18417 89
+ 5756 1
= 18419 5
imp 18420 89
all 18421
imp 18422 89
imp 18423 707
imp 18418 18424
spec 7463 5669 7464
spec 18425 5 18426
= 17 5669
imp 10005 707
spec 110 17 3729
spec 18429 5669 18430
= 1 5680
refl 5669
law 18433
subst 18432 5669 17 14948 18434
mp 18428 18431 18435
mp 18414 18427 18436
= 14814 17
imp 18438 89
all 18439
imp 18440 89
= 18406 2812
imp 18442 89
all 18443
imp 18444 89
= 18419 4599
imp 18446 89
all 18447
imp 18448 89
= 7589 5
imp 18450 89
all 18451
imp 18452 89
imp 18453 18423
imp 18449 18454
* 51 274
+ 18456 1
= 18457 17
imp 18458 89
all 18459
imp 18460 89
= 18457 5
imp 18462 89
all 18463
imp 18464 89
imp 108 18465
imp 18461 18466
all 18467
spec 125 5669 3729
spec 18468 7756 18469
spec 18455 5 18470
= 113 112
imp 18472 89
all 18473
imp 18474 89
= 18419 69
imp 18476 89
all 18477
imp 18478 89
imp 707 18479
imp 319 18480
+ 5669 1
= 18482 148
imp 18483 89
all 18484
imp 18485 89
imp 108 18486
imp 565 18487
all 18488
all 18489
spec 157 51 3729
spec 18490 1 18491
spec 18489 17 18492
spec 18481 17 18493
mp 235 18494 15809
spec 92 17 3729
mp 18475 18495 18496
mp 18445 18471 18497
= 7756 5
= 2812 1
imp 18500 18453
spec 110 7756 3729
spec 18501 5 18502
imp 2234 2821
imp 18504 89
imp 18505 89
imp 1194 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
all 18512
imp 18513 89
imp 11050 2236
imp 18515 89
imp 18516 89
imp 1920 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
imp 2340 2192
imp 1065 18526
imp 18525 18527
imp 11158 13967
imp 18529 89
imp 18530 89
imp 1638 18531
imp 18532 89
imp 18533 89
all 18534
imp 18535 89
imp 18536 89
all 18537
imp 18538 89
imp 2234 2820
imp 1194 18540
imp 18539 18541
all 18542
imp 11050 2192
imp 1920 18544
imp 12712 18545
all 18546
all 18547
= 11931 584
imp 18549 89
all 18550
imp 18551 89
imp 18552 191
= 1204 1135
imp 18554 89
all 18555
imp 18556 89
= 1209 1248
imp 11977 2213
imp 18559 89
imp 18560 89
imp 18558 18561
imp 18562 89
imp 18563 89
all 18564
imp 18565 89
imp 18566 89
all 18567
imp 18568 89
imp 18569 89
all 18570
imp 18571 89
imp 18572 89
all 18573
imp 18574 89
imp 18557 18575
imp 18576 89
imp 18553 18577
imp 18578 89
imp 18579 2236
imp 18580 89
imp 18581 89
imp 1194 18582
imp 18583 89
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
all 18588
imp 18589 89
imp 11515 2192
imp 2166 18591
imp 18590 18592
all 18593
all 18594
all 18595
spec 2254 127 3729
spec 18596 112 18597
spec 18548 5 18598
spec 18543 1 18599
spec 18528 17 18600
mp 18514 18601 3729
mp 1099 18602 3729
mp 2511 18603 3729
subst 4561 5 7756 18604 4563
mp 18499 18503 18605
mp 18441 18498 18606
mp 18410 18437 18607
mp 117 3729 18608
intro 18609
gen 18610
mp 15780 15781 18611
intro 18612
dne 18613
intro 18614
intro 18615
gen 18616
gen 18617
gen 18618
gen 18619
mp 2357 18405 18620
intro 18621
= 64 4750
imp 1001 6576
imp 18624 89
imp 18625 89
imp 254 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 18631 89
all 18632
imp 18633 89
imp 16512 7490
imp 1170 18635
imp 15189 104
imp 1638 18637
all 18638
spec 1541 274 3729
spec 18639 5 18640
spec 18636 112 18641
mp 1194 18642 3729
mp 18634 18643 3729
subst 4561 5 112 18644 4563
= 6303 4750
imp 1201 2480
imp 1284 2487
imp 18648 89
imp 18649 89
imp 1247 18650
imp 18651 89
imp 18652 89
imp 1210 18653
imp 18654 89
imp 18655 89
all 18656
imp 18657 89
imp 18658 89
all 18659
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
imp 18664 89
all 18665
imp 18666 89
imp 1208 18667
imp 18668 89
imp 18647 18669
imp 18670 89
imp 11050 104
imp 13966 18672
imp 11068 1561
imp 11134 1644
imp 18675 89
imp 18676 89
imp 11110 18677
imp 18678 89
imp 18679 89
imp 11076 18680
imp 18681 89
imp 18682 89
all 18683
imp 18684 89
imp 18685 89
all 18686
imp 18687 89
imp 18688 89
all 18689
imp 18690 89
imp 18691 89
all 18692
imp 18693 89
imp 11074 18694
imp 18695 89
imp 18674 18696
imp 18697 89
imp 11158 104
imp 18698 18699
all 18700
imp 12525 1561
imp 11217 1923
imp 18703 89
imp 18704 89
imp 12531 18705
imp 18706 89
imp 18707 89
all 18708
imp 18709 89
imp 18710 89
all 18711
imp 18712 89
imp 18713 89
all 18714
imp 18715 89
imp 18716 89
all 18717
imp 18718 89
imp 12530 18719
imp 18720 89
imp 18702 18721
imp 18722 89
imp 12552 104
imp 18723 18724
all 18725
all 18726
spec 1974 584 3729
spec 18727 274 18728
spec 18701 1 18729
spec 18673 17 18730
mp 2234 18731 3729
mp 18671 18732 3729
subst 4344 1 17 18733 4364
refl 421
law 18735
subst 18646 17 1 18734 18736
subst 18623 112 5 18645 18737
subst 11599 59 421 18738 3729
intro 18739
mp 2235 3729 3729
intro 18741
intro 18742
mp 2237 3729 18743
intro 18744
dne 18745
mp 2235 18740 18746
intro 18747
mp 2234 3729 3729
intro 18749
intro 18750
mp 2237 3729 18751
intro 18752
dne 18753
mp 2234 18748 18754
intro 18755
mp 2238 3729 3729
intro 18757
intro 18758
mp 2240 3729 18759
intro 18760
dne 18761
mp 2238 18756 18762
intro 18763
mp 1194 3729 3729
intro 18765
intro 18766
mp 2240 3729 18767
intro 18768
dne 18769
mp 1194 18764 18770
intro 18771
mp 2241 18772 3729
mp 13857 3729 18773
intro 18774
gen 18775
mp 2243 3729 18776
intro 18777
dne 18778
mp 13822 3729 18779
intro 18780
gen 18781
mp 2246 3729 18782
intro 18783
dne 18784
intro 18785
intro 18786
intro 18787
gen 18788
gen 18789
gen 18790
gen 18791
gen 18792
mp 2255 18622 18793
intro 18794
spec 988 1 3729
imp 2351 89
all 18797
imp 18798 89
imp 1969 89
all 18800
= 1002 17
imp 18802 89
all 18803
imp 18804 89
imp 18805 191
= 25 274
imp 18807 89
all 18808
imp 18809 89
= 1133 762
imp 1603 1835
imp 18812 89
imp 18813 89
imp 18811 18814
imp 18815 89
imp 18816 89
all 18817
imp 18818 89
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
all 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 18810 18828
imp 18829 89
imp 18806 18830
imp 18831 89
imp 18832 89
all 18833
imp 18834 89
spec 2141 17 3729
spec 18835 5 18836
imp 10945 89
= 421 59
imp 18839 89
imp 2340 18840
imp 18841 89
imp 18842 89
imp 1065 18843
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
imp 18848 89
all 18849
imp 18850 89
spec 10944 59 3729
= 1002 1074
imp 18853 89
all 18854
imp 18855 89
+ 1079 274
= 17 18857
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
imp 18856 18862
imp 18863 89
imp 18864 89
imp 1072 18865
imp 18866 89
imp 18867 89
imp 254 18868
imp 18869 89
imp 18870 89
all 18871
imp 18872 89
imp 18873 89
all 18874
imp 18875 89
= 69 70
imp 18877 89
imp 2191 18878
imp 18879 89
imp 18880 89
imp 18876 18881
imp 18882 89
imp 18883 89
all 18884
imp 18885 89
spec 18849 5 3729
= 59 59
imp 18888 89
imp 1969 18889
imp 18890 89
imp 18891 89
imp 1537 18892
imp 18893 89
spec 18884 1 3729
mp 1537 3729 3729
mp 1969 3729 3729
mp 18888 18897 6886
intro 18898
mp 18891 18896 18899
intro 18900
mp 18894 18895 18901
intro 18902
mp 18886 18887 18903
intro 18904
mp 18851 18852 18905
intro 18906
mp 18838 3729 18907
intro 18908
gen 18909
mp 18801 18837 18910
intro 18911
dne 18912
mp 18799 3729 18913
intro 18914
gen 18915
mp 987 18796 18916
intro 18917
dne 18918
gen 18919
gen 18920
mp 2209 18795 18921
intro 18922
= 5220 17
imp 18924 89
all 18925
imp 18926 89
imp 18927 191
= 25 373
imp 18929 89
all 18930
imp 18931 89
= 1133 861
imp 5254 1835
imp 18934 89
imp 18935 89
imp 18933 18936
imp 18937 89
imp 18938 89
all 18939
imp 18940 89
imp 18941 89
all 18942
imp 18943 89
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
all 18948
imp 18949 89
imp 18932 18950
imp 18951 89
imp 18928 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
all 18957
imp 2141 18958
all 18959
imp 319 191
imp 10570 89
all 18962
imp 18963 89
= 1133 0
= 1002 241
imp 18966 89
all 18967
imp 18968 89
+ 246 274
= 17 18970
imp 18971 89
all 18972
imp 18973 89
imp 18974 89
imp 18969 18975
imp 18976 89
imp 18977 89
imp 927 18978
imp 18979 89
imp 18980 89
imp 254 18981
imp 18982 89
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
all 18987
imp 18988 89
imp 18989 1835
imp 18990 89
imp 18991 89
imp 18965 18992
imp 18993 89
imp 18994 89
all 18995
imp 18996 89
imp 18997 89
all 18998
imp 18999 89
imp 19000 89
all 19001
imp 19002 89
imp 19003 89
all 19004
imp 19005 89
imp 18964 19006
imp 19007 89
imp 18961 19008
imp 19009 89
imp 19010 89
all 19011
imp 19012 89
all 19013
ind 2141
imp 235 990
imp 216 89
all 19017
imp 19018 89
= 992 0
imp 18989 1108
imp 19021 89
imp 19022 89
imp 19020 19023
imp 19024 89
imp 19025 89
all 19026
imp 19027 89
imp 19028 89
all 19029
imp 19030 89
imp 19031 89
all 19032
imp 19033 89
imp 19034 89
all 19035
imp 19036 89
imp 19019 19037
imp 19038 89
imp 19016 19039
imp 19040 89
spec 19011 0 3729
imp 235 19041
spec 1131 0 3729
spec 19043 1 19044
mp 235 19045 7480
mp 19041 19042 19046
intro 19047
mp 19013 3729 19048
intro 19049
imp 235 1331
imp 18989 1980
imp 19052 89
imp 19053 89
imp 19020 19054
imp 19055 89
imp 19056 89
all 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
all 19066
imp 19067 89
imp 19019 19068
imp 19069 89
imp 19051 19070
imp 19071 89
spec 19011 51 3729
spec 1412 0 3729
subst 19072 0 1 6281 19074
mp 19072 19073 19075
intro 19076
mp 19013 3729 19077
intro 19078
mp 192 19050 19079
intro 19080
dne 19081
gen 19082
mp 19014 19015 19083
spec 198 1 3729
mp 192 19085 3729
imp 2932 191
imp 2107 1948
imp 19088 89
imp 19089 89
imp 2938 19090
imp 19091 89
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
all 19096
imp 19097 89
imp 19098 89
all 19099
imp 19100 89
imp 19101 89
all 19102
imp 19103 89
imp 2937 19104
imp 19105 89
imp 19087 19106
imp 19107 89
imp 19108 89
all 19109
imp 19110 89
imp 5657 191
= 1133 591
imp 1896 1835
imp 19114 89
imp 19115 89
imp 19113 19116
imp 19117 89
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
all 19122
imp 19123 89
imp 19124 89
all 19125
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
imp 9501 19130
imp 19131 89
imp 19112 19132
imp 19133 89
imp 19134 89
all 19135
spec 18835 1 3729
= 1744 127
imp 19138 89
all 19139
imp 19140 89
imp 19141 191
= 128 635
imp 19143 89
all 19144
imp 19145 89
= 1567 1003
imp 1785 2170
imp 19148 89
imp 19149 89
imp 19147 19150
imp 19151 89
imp 19152 89
all 19153
imp 19154 89
imp 19155 89
all 19156
imp 19157 89
imp 19158 89
all 19159
imp 19160 89
imp 19161 89
all 19162
imp 19163 89
imp 19146 19164
imp 19165 89
imp 19142 19166
imp 19167 89
imp 19168 89
all 19169
imp 19170 89
= 1002 373
imp 19172 89
all 19173
imp 19174 89
imp 19175 191
= 737 274
imp 19177 89
all 19178
imp 19179 89
= 2012 762
imp 1603 2051
imp 19182 89
imp 19183 89
imp 19181 19184
imp 19185 89
imp 19186 89
all 19187
imp 19188 89
imp 19189 89
all 19190
imp 19191 89
imp 19192 89
all 19193
imp 19194 89
imp 19195 89
all 19196
imp 19197 89
imp 19180 19198
imp 19199 89
imp 19176 19200
imp 19201 89
imp 19202 89
all 19203
imp 17880 89
all 19205
imp 19206 89
spec 19207 6 3729
= 10341 274
imp 19209 89
all 19210
imp 19211 89
imp 19212 191
= 2262 861
imp 19214 89
all 19215
imp 19216 89
= 2267 1143
imp 10375 2319
imp 19219 89
imp 19220 89
imp 19218 19221
imp 19222 89
imp 19223 89
all 19224
imp 19225 89
imp 19226 89
all 19227
imp 19228 89
imp 19229 89
all 19230
imp 19231 89
imp 19232 89
all 19233
imp 19234 89
imp 19217 19235
imp 19236 89
imp 19213 19237
imp 19238 89
imp 19239 89
all 19240
imp 19241 89
imp 19141 216
imp 1638 1792
imp 19244 89
imp 19245 89
imp 1785 19246
imp 19247 89
imp 19248 89
imp 19147 19249
imp 19250 89
imp 19251 89
all 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
all 19261
imp 19262 89
imp 19146 19263
imp 19264 89
imp 19243 19265
imp 19266 89
spec 19240 8 3729
= 10341 5
imp 19269 89
all 19270
imp 19271 89
imp 19272 15452
= 8 861
imp 19274 89
all 19275
imp 19276 89
= 992 1143
imp 1065 15460
imp 19279 89
imp 19280 89
imp 10375 19281
imp 19282 89
imp 19283 89
imp 19278 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
imp 19289 89
all 19290
imp 19291 89
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
all 19296
imp 19297 89
imp 19277 19298
imp 19299 89
imp 19273 19300
imp 19301 89
subst 12754 112 168 3729 12910
imp 5570 1561
= 1871 762
imp 1603 1923
imp 19306 89
imp 19307 89
imp 19305 19308
imp 19309 89
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
all 19314
imp 19315 89
imp 19316 89
all 19317
imp 19318 89
imp 19319 89
all 19320
imp 19321 89
imp 9505 19322
imp 19323 89
imp 19304 19324
imp 19325 89
imp 18361 2480
imp 2292 2490
imp 19328 89
imp 19329 89
imp 18363 19330
imp 19331 89
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
imp 19338 89
all 19339
imp 19340 89
imp 19341 89
all 19342
imp 19343 89
imp 9515 19344
imp 19345 89
imp 19327 19346
imp 19347 89
= 2256 633
imp 19349 89
all 19350
imp 19351 89
imp 19352 191
= 634 584
imp 19354 89
all 19355
imp 19356 89
= 1678 795
imp 2292 1721
imp 19359 89
imp 19360 89
imp 19358 19361
imp 19362 89
imp 19363 89
all 19364
imp 19365 89
imp 19366 89
all 19367
imp 19368 89
imp 19369 89
all 19370
imp 19371 89
imp 19372 89
all 19373
imp 19374 89
imp 19357 19375
imp 19376 89
imp 19353 19377
imp 19378 89
= 10341 633
imp 19380 89
all 19381
imp 19382 89
imp 19383 10570
= 634 861
imp 19385 89
all 19386
imp 19387 89
= 1678 1143
imp 1714 10577
imp 19390 89
imp 19391 89
imp 10375 19392
imp 19393 89
imp 19394 89
imp 19389 19395
imp 19396 89
imp 19397 89
all 19398
imp 19399 89
imp 19400 89
all 19401
imp 19402 89
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
imp 19388 19409
imp 19410 89
imp 19384 19411
imp 19412 89
imp 19379 19413
imp 19348 19414
= 1197 274
imp 19416 89
all 19417
imp 19418 89
imp 19419 1561
= 2262 591
imp 19421 89
all 19422
imp 19423 89
= 2267 994
imp 1247 3552
imp 19426 89
imp 19427 89
imp 19425 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
all 19434
imp 19435 89
imp 19436 89
all 19437
imp 19438 89
imp 19439 89
all 19440
imp 19441 89
imp 19424 19442
imp 19443 89
imp 19420 19444
imp 19445 89
= 1197 635
imp 19447 89
all 19448
imp 19449 89
imp 19450 191
= 1002 591
imp 19452 89
all 19453
imp 19454 89
= 8789 994
imp 1247 8961
imp 19457 89
imp 19458 89
imp 19456 19459
imp 19460 89
imp 19461 89
all 19462
imp 19463 89
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
imp 19455 19473
imp 19474 89
imp 19451 19475
imp 19476 89
= 8267 635
imp 19478 89
all 19479
imp 19480 89
imp 19481 216
= 1002 1038
imp 19483 89
all 19484
imp 19485 89
= 8789 1611
imp 8852 1792
imp 19488 89
imp 19489 89
imp 8313 19490
imp 19491 89
imp 19492 89
imp 19487 19493
imp 19494 89
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
all 19502
imp 19503 89
imp 19504 89
all 19505
imp 19506 89
imp 19486 19507
imp 19508 89
imp 19482 19509
imp 19510 89
imp 19477 19511
imp 19446 19512
all 19513
spec 10807 17 10808
spec 19514 5 19515
spec 19415 1 19516
mp 19326 19517 3729
mp 19202 19518 3729
subst 19302 168 112 19303 19519
mp 19267 19268 19520
intro 19521
mp 19242 3729 19522
intro 19523
gen 19524
mp 19204 19208 19525
intro 19526
dne 19527
mp 19171 3729 19528
intro 19529
gen 19530
mp 19136 19137 19531
intro 19532
dne 19533
mp 19111 3729 19534
intro 19535
gen 19536
mp 196 19086 19537
intro 19538
dne 19539
mp 18957 3729 19540
intro 19541
= 5142 5
imp 19543 89
all 19544
imp 19545 89
imp 19546 1331
= 8 168
imp 19548 89
all 19549
imp 19550 89
= 992 635
imp 5188 1980
imp 19553 89
imp 19554 89
imp 19552 19555
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
imp 19560 89
all 19561
imp 19562 89
imp 19563 89
all 19564
imp 19565 89
imp 19566 89
all 19567
imp 19568 89
imp 19551 19569
imp 19570 89
imp 19547 19571
imp 19572 89
spec 18955 51 3729
= 5220 5
imp 19575 89
all 19576
imp 19577 89
imp 19578 1331
= 8 373
imp 19580 89
all 19581
imp 19582 89
= 992 861
imp 5254 1980
imp 19585 89
imp 19586 89
imp 19584 19587
imp 19588 89
imp 19589 89
all 19590
imp 19591 89
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 19598 89
all 19599
imp 19600 89
imp 19583 19601
imp 19602 89
imp 19579 19603
imp 19604 89
spec 1412 6 3729
subst 19605 0 1 6281 19606
mp 19573 19574 19607
intro 19608
mp 18957 3729 19609
intro 19610
mp 192 19542 19611
intro 19612
dne 19613
gen 19614
intro 19615
gen 19616
mp 18960 19084 19617
mp 2142 18923 19618
intro 19619
imp 13238 89
= 17 112
imp 19622 89
imp 10005 89
imp 19624 5661
imp 707 19625
spec 210 17 3729
spec 19626 112 19627
mp 1870 19628 15760
subst 9820 17 112 3729 10204
mp 13238 3729 19630
intro 19631
mp 19623 19629 19632
+ 633 5
= 19634 274
imp 19635 15538
+ 635 17
= 19637 584
imp 19638 10683
all 19639
+ 861 17
= 19641 591
= 8337 1038
imp 19643 89
all 19644
imp 19645 89
imp 19646 216
= 1197 1003
imp 19648 89
all 19649
imp 19650 89
= 14322 1576
imp 14347 1792
imp 19653 89
imp 19654 89
imp 8385 19655
imp 19656 89
imp 19657 89
imp 19652 19658
imp 19659 89
imp 19660 89
all 19661
imp 19662 89
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
all 19667
imp 19668 89
imp 19669 89
all 19670
imp 19671 89
imp 19651 19672
imp 19673 89
imp 19647 19674
imp 19675 89
imp 14371 19676
imp 13966 19677
imp 19642 19678
all 19679
all 19680
= 1555 762
imp 11488 1561
imp 11110 1647
imp 19684 89
imp 19685 89
imp 11494 19686
imp 19687 89
imp 19688 89
all 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
all 19695
imp 19696 89
imp 19697 89
all 19698
imp 19699 89
imp 11493 19700
imp 19701 89
imp 19683 19702
imp 19703 89
= 11064 633
imp 19705 89
all 19706
imp 19707 89
imp 19708 191
= 634 795
imp 19710 89
all 19711
imp 19712 89
= 1678 1256
imp 11110 1721
imp 19715 89
imp 19716 89
imp 19714 19717
imp 19718 89
imp 19719 89
all 19720
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
imp 19725 89
all 19726
imp 19727 89
imp 19728 89
all 19729
imp 19730 89
imp 19713 19731
imp 19732 89
imp 19709 19733
imp 19734 89
imp 8746 216
imp 8492 1795
imp 19737 89
imp 19738 89
imp 8752 19739
imp 19740 89
imp 19741 89
all 19742
imp 19743 89
imp 19744 89
all 19745
imp 19746 89
imp 19747 89
all 19748
imp 19749 89
imp 19750 89
all 19751
imp 19752 89
imp 8751 19753
imp 19754 89
imp 19736 19755
imp 19756 89
imp 19735 19757
imp 19704 19758
imp 19682 19759
all 19760
all 19761
all 19762
spec 1823 127 3729
spec 19763 112 19764
spec 19681 1 19765
spec 19640 17 19766
spec 19636 5 19767
mp 2008 19768 3729
mp 2511 19769 3729
mp 2536 19770 3729
mp 15484 3729 19771
intro 19772
gen 19773
mp 2010 19633 19774
intro 19775
dne 19776
mp 2131 3729 19777
intro 19778
= 1 18
= 13 51
= 737 112
imp 19782 89
all 19783
imp 19784 89
imp 19785 1331
= 1871 584
imp 1920 1388
imp 19788 89
imp 19789 89
imp 1170 19790
imp 19791 89
imp 19792 89
imp 19787 19793
imp 19794 89
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
all 19799
imp 19800 89
imp 19801 89
all 19802
imp 19803 89
imp 19804 89
all 19805
imp 19806 89
imp 18475 19807
imp 19808 89
imp 19786 19809
imp 19810 89
imp 19785 1561
imp 1170 1923
imp 19813 89
imp 19814 89
imp 19787 19815
imp 19816 89
imp 19817 89
all 19818
imp 19819 89
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
all 19827
imp 19828 89
imp 18475 19829
imp 19830 89
imp 19812 19831
imp 19832 89
= 634 127
imp 19834 89
all 19835
imp 19836 89
imp 19837 2480
= 128 127
imp 19839 89
all 19840
imp 19841 89
= 1567 591
imp 1896 2490
imp 19844 89
imp 19845 89
imp 19843 19846
imp 19847 89
imp 19848 89
all 19849
imp 19850 89
imp 19851 89
all 19852
imp 19853 89
imp 19854 89
all 19855
imp 19856 89
imp 19857 89
all 19858
imp 19859 89
imp 19842 19860
imp 19861 89
imp 19838 19862
imp 19863 89
imp 19837 191
imp 1896 2170
imp 19866 89
imp 19867 89
imp 19843 19868
imp 19869 89
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
all 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
imp 19879 89
all 19880
imp 19881 89
imp 19842 19882
imp 19883 89
imp 19865 19884
imp 19885 89
imp 19886 7490
imp 19864 19887
= 1002 274
imp 19889 89
all 19890
imp 19891 89
imp 19892 1561
= 2262 274
imp 19894 89
all 19895
imp 19896 89
= 2267 762
imp 1603 3552
imp 19899 89
imp 19900 89
imp 19898 19901
imp 19902 89
imp 19903 89
all 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
imp 19897 19915
imp 19916 89
imp 19893 19917
imp 19918 89
imp 19892 191
imp 1603 2319
imp 19921 89
imp 19922 89
imp 19898 19923
imp 19924 89
imp 19925 89
all 19926
imp 19927 89
imp 19928 89
all 19929
imp 19930 89
imp 19931 89
all 19932
imp 19933 89
imp 19934 89
all 19935
imp 19936 89
imp 19897 19937
imp 19938 89
imp 19920 19939
imp 19940 89
imp 19941 104
imp 19919 19942
all 19943
= 2256 112
imp 19945 89
all 19946
imp 19947 89
imp 19948 1561
= 113 584
imp 19950 89
all 19951
imp 19952 89
= 1871 795
imp 2292 1923
imp 19955 89
imp 19956 89
imp 19954 19957
imp 19958 89
imp 19959 89
all 19960
imp 19961 89
imp 19962 89
all 19963
imp 19964 89
imp 19965 89
all 19966
imp 19967 89
imp 19968 89
all 19969
imp 19970 89
imp 19953 19971
imp 19972 89
imp 19949 19973
imp 19974 89
imp 19948 191
imp 2292 1948
imp 19977 89
imp 19978 89
imp 19954 19979
imp 19980 89
imp 19981 89
all 19982
imp 19983 89
imp 19984 89
all 19985
imp 19986 89
imp 19987 89
all 19988
imp 19989 89
imp 19990 89
all 19991
imp 19992 89
imp 19953 19993
imp 19994 89
imp 19976 19995
imp 19996 89
imp 19997 104
imp 19975 19998
all 19999
all 20000
spec 1974 17 3729
spec 20001 17 20002
spec 19944 5 20003
spec 19888 51 20004
= 7 127
imp 20006 89
all 20007
imp 20008 89
imp 20009 2480
= 1567 127
imp 1358 2490
imp 20012 89
imp 20013 89
imp 20011 20014
imp 20015 89
imp 20016 89
all 20017
imp 20018 89
imp 20019 89
all 20020
imp 20021 89
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
all 20026
imp 20027 89
imp 707 20028
imp 20029 89
imp 20010 20030
imp 20031 89
subst 20032 112 17 3729 3729
mp 19833 20005 20033
spec 2001 17 3729
mp 19811 20034 20035
subst 4561 5 51 20036 4563
= 231 51
imp 1742 191
imp 1672 20039
spec 17883 168 17884
spec 20040 1 20041
= 7 633
imp 20043 89
all 20044
imp 20045 89
subst 12754 112 17 3729 12910
spec 92 168 3729
subst 20046 17 112 20047 20048
mp 2006 20042 20049
mp 2072 20050 3729
subst 4344 1 0 20051 4364
subst 20038 0 1 20052 4034
subst 19781 51 5 20037 20053
subst 19780 8 51 20054 9470
imp 20046 1331
= 1678 127
imp 1714 1388
imp 20058 89
imp 20059 89
imp 1358 20060
imp 20061 89
imp 20062 89
imp 20057 20063
imp 20064 89
imp 20065 89
all 20066
imp 20067 89
imp 20068 89
all 20069
imp 20070 89
imp 20071 89
all 20072
imp 20073 89
imp 20074 89
all 20075
imp 20076 89
imp 5661 20077
imp 20078 89
imp 20056 20079
imp 20080 89
= 373 193
refl 168
law 20083
subst 20082 17 112 20047 20084
spec 2001 168 3729
subst 20081 168 373 20085 20086
subst 17914 51 8 20055 20087
mp 2131 3729 20088
intro 20089
mp 19621 19779 20090
intro 20091
dne 20092
mp 2131 3729 20093
intro 20094
= 13 0
= 2 0
= 113 373
imp 20098 89
all 20099
imp 20100 89
imp 707 5114
imp 1560 20102
spec 5127 17 5128
spec 20103 168 20104
mp 1865 20105 3729
spec 102 17 3729
mp 20101 20106 20107
mp 2006 20042 20108
mp 2072 20109 3729
subst 4344 1 0 20110 4364
add0 0
law 20112
subst 20097 0 1 20111 20113
subst 20096 0 5 17889 20114
subst 19780 8 0 20115 9470
= 1744 5
imp 20117 89
all 20118
imp 20119 89
imp 20120 990
= 8 635
imp 20122 89
all 20123
imp 20124 89
= 992 1003
imp 1785 1108
imp 20127 89
imp 20128 89
imp 20126 20129
imp 20130 89
imp 20131 89
all 20132
imp 20133 89
imp 20134 89
all 20135
imp 20136 89
imp 20137 89
all 20138
imp 20139 89
imp 20140 89
all 20141
imp 20142 89
imp 20125 20143
imp 20144 89
imp 20121 20145
imp 20146 89
imp 20120 20147
spec 1131 373 3729
spec 20148 168 20149
mp 2077 20150 17961
subst 17914 0 8 20116 20151
mp 2131 3729 20152
intro 20153
mp 15751 20095 20154
intro 20155
dne 20156
intro 20157
intro 20158
gen 20159
gen 20160
gen 20161
gen 20162
mp 2137 19620 20163
intro 20164
= 169 17
imp 20166 89
all 20167
imp 20168 89
imp 20169 1331
= 1133 274
imp 1194 1388
imp 20172 89
imp 20173 89
imp 1030 20174
imp 20175 89
imp 20176 89
imp 20171 20177
imp 20178 89
imp 20179 89
all 20180
imp 20181 89
imp 20182 89
all 20183
imp 20184 89
imp 20185 89
all 20186
imp 20187 89
imp 20188 89
all 20189
imp 20190 89
imp 5777 20191
imp 20192 89
imp 20170 20193
imp 20194 89
* 52 51
= 20196 1
= 5708 5
= 4660 17
= 1383 5
imp 20200 19811
imp 1441 20201
imp 1537 20202
imp 1537 20203
imp 20199 20204
= 4662 112
imp 19837 1331
imp 1638 1388
imp 20208 89
imp 20209 89
imp 1896 20210
imp 20211 89
imp 20212 89
imp 19843 20213
imp 20214 89
imp 20215 89
all 20216
imp 20217 89
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
all 20222
imp 20223 89
imp 20224 89
all 20225
imp 20226 89
imp 19842 20227
imp 20228 89
imp 20207 20229
imp 20230 89
imp 1384 20231
imp 1441 20232
imp 2166 20233
imp 18876 20234
imp 20206 20235
all 20236
= 7765 127
imp 19892 1331
imp 2316 1388
imp 20240 89
imp 20241 89
imp 1603 20242
imp 20243 89
imp 20244 89
imp 19898 20245
imp 20246 89
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
all 20254
imp 20255 89
imp 20256 89
all 20257
imp 20258 89
imp 19897 20259
imp 20260 89
imp 20239 20261
imp 20262 89
imp 1384 20263
imp 1441 20264
imp 1065 20265
imp 1358 20266
imp 20238 20267
all 20268
all 20269
= 2256 584
imp 20271 89
all 20272
imp 20273 89
imp 20274 1331
= 1204 584
imp 20276 89
all 20277
imp 20278 89
= 1209 795
imp 1284 1388
imp 20281 89
imp 20282 89
imp 2292 20283
imp 20284 89
imp 20285 89
imp 20280 20286
imp 20287 89
imp 20288 89
all 20289
imp 20290 89
imp 20291 89
all 20292
imp 20293 89
imp 20294 89
all 20295
imp 20296 89
imp 20297 89
all 20298
imp 20299 89
imp 20279 20300
imp 20301 89
imp 20275 20302
imp 20303 89
imp 1384 20304
imp 1099 20305
imp 1194 20306
imp 1030 20307
imp 20171 20308
all 20309
all 20310
all 20311
= 1197 591
imp 20313 89
all 20314
imp 20315 89
imp 20316 1202
= 5297 591
imp 20318 89
all 20319
imp 20320 89
= 5302 994
imp 5327 1290
imp 20323 89
imp 20324 89
imp 1247 20325
imp 20326 89
imp 20327 89
imp 20322 20328
imp 20329 89
imp 20330 89
all 20331
imp 20332 89
imp 20333 89
all 20334
imp 20335 89
imp 20336 89
all 20337
imp 20338 89
imp 20339 89
all 20340
imp 20341 89
imp 20321 20342
imp 20343 89
imp 20317 20344
imp 20345 89
imp 1196 20346
imp 1099 20347
imp 1920 20348
imp 1170 20349
imp 19787 20350
all 20351
all 20352
all 20353
all 20354
imp 18319 1202
imp 10729 1293
imp 20357 89
imp 20358 89
imp 18325 20359
imp 20360 89
imp 20361 89
all 20362
imp 20363 89
imp 20364 89
all 20365
imp 20366 89
imp 20367 89
all 20368
imp 20369 89
imp 20370 89
all 20371
imp 20372 89
imp 18324 20373
imp 20374 89
imp 20356 20375
imp 20376 89
imp 1196 20377
imp 1099 20378
imp 1194 20379
imp 1896 20380
imp 19113 20381
all 20382
all 20383
all 20384
all 20385
all 20386
spec 1325 5 3729
spec 20387 5 20388
spec 20355 51 20389
spec 20312 0 20390
spec 20270 1 20391
spec 20237 1 20392
spec 20205 51 20393
mp 20198 20394 5712
mp 952 20395 3729
mp 952 20396 3729
mp 938 20397 3729
* 2844 51
= 20399 1
= 20399 52
refl 20196
law 20402
subst 20401 52 1 14865 20403
subst 20400 52 1 14865 20404
mp 20197 20398 20405
mp 20195 3729 20406
intro 20407
gen 20408
mp 987 18796 20409
intro 20410
dne 20411
gen 20412
mp 2002 20165 20413
intro 20414
= 127 112
= 274 127
= 584 274
* 584 193
* 274 193
= 20419 20420
* 591 193
= 20422 20419
= 591 584
imp 20423 20424
* 762 193
= 20426 221
= 762 5
imp 20427 20428
all 20429
spec 229 584 3729
spec 20430 274 20431
spec 20425 1 20432
= 12758 4641
* 591 421
= 20435 1
* 274 69
* 69 274
* 421 584
= 20439 1
* 584 421
= 1 20441
= 20441 1
= 20441 4641
refl 20437
law 20445
subst 20444 69 11562 14241 20446
subst 20443 15871 15857 16033 20447
subst 20442 20437 15857 20448 20446
= 20439 6949
refl 20438
law 20451
subst 20450 69 11562 14241 20452
subst 20440 16119 15857 16163 20453
subst 20440 15857 20437 20449 20454
= 1 20439
imp 11068 8560
imp 11134 8608
imp 20458 89
imp 20459 89
imp 11110 20460
imp 20461 89
imp 20462 89
imp 11076 20463
imp 20464 89
imp 20465 89
all 20466
imp 20467 89
imp 20468 89
all 20469
imp 20470 89
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
all 20475
imp 20476 89
imp 11074 20477
imp 20478 89
imp 20457 20479
imp 20480 89
imp 11859 8639
imp 11891 8687
imp 20483 89
imp 20484 89
imp 11217 20485
imp 20486 89
imp 20487 89
imp 11867 20488
imp 20489 89
imp 20490 89
all 20491
imp 20492 89
imp 20493 89
all 20494
imp 20495 89
imp 20496 89
all 20497
imp 20498 89
imp 20499 89
all 20500
imp 20501 89
imp 11865 20502
imp 20503 89
imp 20482 20504
imp 20505 89
* 328 584
= 20507 127
imp 15772 20508
imp 16998 20509
imp 17165 20510
imp 17141 20511
imp 20506 20512
imp 12065 8783
imp 12097 8858
imp 20515 89
imp 20516 89
imp 11977 20517
imp 20518 89
imp 20519 89
imp 12073 20520
imp 20521 89
imp 20522 89
all 20523
imp 20524 89
imp 20525 89
all 20526
imp 20527 89
imp 20528 89
all 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
imp 12071 20534
imp 20535 89
imp 20514 20536
imp 20537 89
= 5189 274
imp 16512 20539
imp 1284 20540
imp 17223 20541
imp 17199 20542
imp 20538 20543
all 20544
imp 12304 16524
imp 12336 16561
imp 20547 89
imp 20548 89
imp 12218 20549
imp 20550 89
imp 20551 89
imp 12312 20552
imp 20553 89
imp 20554 89
all 20555
imp 20556 89
imp 20557 89
all 20558
imp 20559 89
imp 20560 89
all 20561
imp 20562 89
imp 20563 89
all 20564
imp 20565 89
imp 12310 20566
imp 20567 89
imp 20546 20568
imp 20569 89
imp 5327 16588
imp 10729 20571
imp 17257 20572
imp 20570 20573
all 20574
all 20575
imp 14023 16600
imp 14055 16672
imp 20578 89
imp 20579 89
imp 12422 20580
imp 20581 89
imp 20582 89
imp 14031 20583
imp 20584 89
imp 20585 89
all 20586
imp 20587 89
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
all 20595
imp 20596 89
imp 14029 20597
imp 20598 89
imp 20577 20599
imp 20600 89
imp 11134 16697
imp 11110 20602
imp 11076 20603
imp 20601 20604
all 20605
all 20606
all 20607
spec 17372 274 17449
spec 20608 127 20609
spec 20576 112 20610
spec 20545 17 20611
spec 20513 5 20612
mp 20481 20613 3729
mp 17090 20614 3729
mp 16998 20615 3729
mp 1896 20616 3729
mp 1065 20617 3729
subst 20456 20438 112 20618 20452
subst 12755 20438 20437 20455 20619
subst 17581 112 20437 20620 17459
= 1 15846
subst 20622 15843 17464 17588 17586
= 20435 12758
* 584 69
refl 20625
law 20626
subst 20624 69 11562 14241 20627
subst 20436 17625 17464 17757 20628
subst 20436 17464 15843 20623 20629
subst 20436 15843 20437 20621 20630
subst 20434 69 193 3729 20631
mp 20421 20433 20632
mp 20418 3729 20633
intro 20634
gen 20635
mp 15787 15815 20636
intro 20637
dne 20638
mp 20417 3729 20639
intro 20640
gen 20641
mp 15780 15781 20642
intro 20643
dne 20644
mp 20416 3729 20645
intro 20646
gen 20647
mp 15774 15775 20648
intro 20649
dne 20650
mp 13238 3729 20651
intro 20652
gen 20653
mp 15774 15775 20654
intro 20655
dne 20656
mp 37 3729 20657
intro 20658
gen 20659
mp 1869 15760 20660
intro 20661
dne 20662
mp 104 3729 20663
intro 20664
spec 17853 1 17885
mp 1865 20666 3729
mp 1969 20667 3729
subst 4344 1 0 20668 4364
subst 7490 0 1 20669 17888
mp 104 3729 20670
intro 20671
mp 15751 20665 20672
intro 20673
dne 20674
intro 20675
intro 20676
gen 20677
gen 20678
gen 20679
gen 20680
mp 1975 20415 20681
intro 20682
mp 1832 3729 3729
intro 20684
intro 20685
mp 1855 3729 20686
intro 20687
dne 20688
mp 1831 20689 3729
intro 20690
intro 20691
gen 20692
gen 20693
gen 20694
mp 1861 20683 20695
intro 20696
imp 1468 235
all 20698
imp 1826 20699
all 20700
imp 1441 235
all 20702
ind 1826
spec 1443 1 3729
mp 1441 20705 3729
subst 4344 1 51 20706 4364
spec 314 0 3729
subst 235 51 1 20707 20708
intro 20709
gen 20710
mp 20703 20704 20711
imp 2781 924
all 20713
all 20714
imp 20715 2800
imp 20716 89
imp 20717 89
imp 254 20718
imp 20719 89
imp 20720 89
all 20721
imp 20722 89
imp 20723 89
all 20724
imp 20725 89
= 5 378
imp 20727 89
imp 1099 20728
imp 20729 89
imp 20730 89
all 20731
imp 20732 89
imp 20726 20733
spec 1512 5 3729
spec 20734 1 20735
mp 1468 20736 3729
subst 4561 5 1503 3729 4563
= 231 373
imp 20739 89
all 20740
imp 20741 89
= 231 633
imp 20743 89
all 20744
imp 20745 89
= 231 640
imp 20747 89
all 20748
imp 20749 89
imp 235 20750
imp 20746 20751
spec 326 168 3729
spec 20752 1 20753
spec 314 17 3729
mp 20742 20754 20755
imp 1099 235
spec 20757 1 3729
mp 1502 20758 3729
mp 235 20756 20759
subst 235 1503 5 20738 20760
intro 20761
mp 1504 3729 3729
intro 20763
intro 20764
mp 1506 3729 20765
intro 20766
dne 20767
mp 1504 20762 20768
intro 20769
mp 1502 3729 3729
intro 20771
intro 20772
mp 1506 3729 20773
intro 20774
dne 20775
mp 1502 20770 20776
intro 20777
mp 1507 20778 3729
mp 319 3729 20779
intro 20780
gen 20781
mp 1509 20737 20782
intro 20783
dne 20784
intro 20785
gen 20786
intro 20787
gen 20788
mp 20701 20712 20789
mp 1827 20697 20790
intro 20791
imp 10345 15452
imp 8852 15460
imp 20794 89
imp 20795 89
imp 10375 20796
imp 20797 89
imp 20798 89
imp 10351 20799
imp 20800 89
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
all 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
all 20811
imp 20812 89
imp 10350 20813
imp 20814 89
imp 20793 20815
imp 20816 89
= 9423 0
imp 10427 20818
+ 591 584
* 59 20820
= 20821 17
imp 20822 89
imp 1099 20823
imp 20824 89
imp 20825 89
imp 9072 20826
imp 20827 89
imp 20828 89
imp 8313 20829
imp 20830 89
imp 20831 89
imp 10433 20832
imp 20833 89
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
all 20838
imp 20839 89
imp 20840 89
all 20841
imp 20842 89
imp 20843 89
all 20844
imp 20845 89
imp 10432 20846
imp 20847 89
imp 20819 20848
imp 20849 89
imp 19646 19020
+ 762 591
* 59 20852
= 20853 17
imp 20854 89
imp 1099 20855
imp 20856 89
imp 20857 89
imp 14347 20858
imp 20859 89
imp 20860 89
imp 8385 20861
imp 20862 89
imp 20863 89
imp 19652 20864
imp 20865 89
imp 20866 89
all 20867
imp 20868 89
imp 20869 89
all 20870
imp 20871 89
imp 20872 89
all 20873
imp 20874 89
imp 20875 89
all 20876
imp 20877 89
imp 19651 20878
imp 20879 89
imp 20851 20880
imp 20881 89
* 635 1
* 1073 20883
* 20884 992
= 20885 7812
s 15849
+ 20887 1
= 20888 5163
imp 20889 89
all 20890
imp 20891 89
+ 5168 15849
= 17 20893
imp 20894 89
all 20895
imp 20896 89
imp 20897 89
imp 20892 20898
imp 20899 89
imp 20900 89
imp 5160 20901
imp 20902 89
imp 20903 89
imp 254 20904
imp 20905 89
imp 20906 89
all 20907
imp 20908 89
imp 20909 89
all 20910
imp 20911 89
s 15850
+ 20913 1
= 20914 2023
imp 20915 89
all 20916
imp 20917 89
+ 2028 15850
= 17 20919
imp 20920 89
all 20921
imp 20922 89
imp 20923 89
imp 20918 20924
imp 20925 89
imp 20926 89
imp 2020 20927
imp 20928 89
imp 20929 89
imp 254 20930
imp 20931 89
imp 20932 89
all 20933
imp 20934 89
imp 20935 89
all 20936
imp 20937 89
+ 861 635
= 20939 1038
+ 1038 861
= 20941 1003
imp 2020 12825
imp 20943 89
imp 20944 89
imp 254 20945
imp 20946 89
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
all 20951
imp 20952 89
* 7812 1
* 20954 1786
= 20955 15849
= 1786 0
imp 16337 20957
+ 795 762
* 59 20959
= 20960 17
imp 20961 89
imp 1099 20962
imp 20963 89
imp 20964 89
imp 14431 20965
imp 20966 89
imp 20967 89
imp 8492 20968
imp 20969 89
imp 20970 89
imp 16343 20971
imp 20972 89
imp 20973 89
all 20974
imp 20975 89
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
all 20980
imp 20981 89
imp 20982 89
all 20983
imp 20984 89
imp 16342 20985
imp 20986 89
imp 20958 20987
imp 20988 89
imp 20956 20989
imp 20953 20990
imp 16304 20991
imp 16331 20992
imp 20942 20993
+ 1003 1038
= 20995 1143
imp 1686 12867
imp 20997 89
imp 20998 89
imp 254 20999
imp 21000 89
imp 21001 89
all 21002
imp 21003 89
imp 21004 89
all 21005
imp 21006 89
= 15455 15850
= 15454 0
imp 16371 21009
+ 994 795
* 59 21011
= 21012 17
imp 21013 89
imp 1099 21014
imp 21015 89
imp 21016 89
imp 14524 21017
imp 21018 89
imp 21019 89
imp 8927 21020
imp 21021 89
imp 21022 89
imp 16377 21023
imp 21024 89
imp 21025 89
all 21026
imp 21027 89
imp 21028 89
all 21029
imp 21030 89
imp 21031 89
all 21032
imp 21033 89
imp 21034 89
all 21035
imp 21036 89
imp 16376 21037
imp 21038 89
imp 21010 21039
imp 21040 89
imp 21008 21041
imp 21007 21042
imp 8852 21043
imp 16430 21044
imp 20996 21045
all 21046
+ 1143 1003
= 21048 1611
= 737 1760
imp 21050 89
all 21051
imp 21052 89
+ 1765 112
= 17 21054
imp 21055 89
all 21056
imp 21057 89
imp 21058 89
imp 21053 21059
imp 21060 89
imp 21061 89
imp 1757 21062
imp 21063 89
imp 21064 89
imp 254 21065
imp 21066 89
imp 21067 89
all 21068
imp 21069 89
imp 21070 89
all 21071
imp 21072 89
= 20820 0
imp 16442 21074
+ 1135 994
* 59 21076
= 21077 17
imp 21078 89
imp 1099 21079
imp 21080 89
imp 21081 89
imp 14619 21082
imp 21083 89
imp 21084 89
imp 9141 21085
imp 21086 89
imp 21087 89
imp 16448 21088
imp 21089 89
imp 21090 89
all 21091
imp 21092 89
imp 21093 89
all 21094
imp 21095 89
imp 21096 89
all 21097
imp 21098 89
imp 21099 89
all 21100
imp 21101 89
imp 16447 21102
imp 21103 89
imp 21075 21104
imp 21105 89
imp 20822 21106
imp 21073 21107
imp 9072 21108
imp 8313 21109
imp 21049 21110
all 21111
all 21112
= 20852 0
imp 16523 21114
+ 1256 1135
* 59 21116
= 21117 17
imp 21118 89
imp 1099 21119
imp 21120 89
imp 21121 89
imp 16555 21122
imp 21123 89
imp 21124 89
imp 9320 21125
imp 21126 89
imp 21127 89
imp 16531 21128
imp 21129 89
imp 21130 89
all 21131
imp 21132 89
imp 21133 89
all 21134
imp 21135 89
imp 21136 89
all 21137
imp 21138 89
imp 21139 89
all 21140
imp 21141 89
imp 16529 21142
imp 21143 89
imp 21115 21144
imp 21145 89
imp 20854 21146
imp 1099 21147
imp 14347 21148
imp 8385 21149
imp 19652 21150
all 21151
all 21152
all 21153
imp 16599 1202
imp 16666 1290
imp 21156 89
imp 21157 89
imp 16642 21158
imp 21159 89
imp 21160 89
imp 16607 21161
imp 21162 89
imp 21163 89
all 21164
imp 21165 89
imp 21166 89
all 21167
imp 21168 89
imp 21169 89
all 21170
imp 21171 89
imp 21172 89
all 21173
imp 21174 89
imp 16605 21175
imp 21176 89
imp 21155 21177
imp 21178 89
imp 1196 21179
imp 1099 21180
imp 14431 21181
imp 8492 21182
imp 16343 21183
all 21184
all 21185
all 21186
all 21187
= 1133 1220
= 16705 584
imp 21190 89
all 21191
imp 21192 89
imp 21193 1202
= 1204 8357
imp 21195 89
all 21196
imp 21197 89
= 1209 8457
imp 16751 1293
imp 21200 89
imp 21201 89
imp 21199 21202
imp 21203 89
imp 21204 89
all 21205
imp 21206 89
imp 21207 89
all 21208
imp 21209 89
imp 21210 89
all 21211
imp 21212 89
imp 21213 89
all 21214
imp 21215 89
imp 21198 21216
imp 21217 89
imp 21194 21218
imp 21219 89
imp 1196 21220
imp 1099 21221
imp 1194 21222
imp 8927 21223
imp 21189 21224
all 21225
all 21226
all 21227
all 21228
all 21229
spec 1325 1038 3729
spec 21230 861 21231
spec 21188 992 21232
spec 21154 635 21233
spec 21113 7812 21234
spec 21047 1073 21235
spec 20994 20883 21236
= 20941 1
+ 861 274
s 21239
+ 1038 584
s 21241
= 21242 193
refl 21240
law 21244
subst 21243 21239 591 3729 21245
+ 274 584
+ 51 21247
+ 51 21248
= 1 21242
= 21242 1
+ 21248 51
+ 584 591
+ 51 21253
+ 21254 51
= 21255 1
+ 21247 51
+ 51 21257
+ 21253 51
+ 51 21259
= 21260 231
= 21259 1
+ 274 14766
+ 584 231
+ 51 1204
= 21264 21265
+ 591 8
+ 5 5297
= 21267 21268
all 21269
spec 34 274 3729
spec 21270 51 21271
spec 21266 584 21272
+ 274 2593
+ 584 13858
= 21275 1204
refl 21274
law 21277
subst 21276 2593 14766 14772 21278
+ 21253 1
+ 584 5297
= 21280 21281
+ 12051 1
= 21283 21267
all 21284
spec 23 274 3729
spec 21285 584 21286
spec 21282 51 21287
subst 21262 21274 21263 21279 21288
subst 21262 21263 21248 21273 21289
refl 21258
law 21291
subst 21261 21257 21248 21290 21292
+ 21254 1
+ 51 21280
= 21294 21295
spec 3979 21247 3980
spec 21296 51 21297
subst 21256 21258 21249 21293 21298
s 21248
= 1 21255
+ 21248 0
s 21302
+ 21254 0
s 21304
= 21305 193
add0 21248
law 21307
refl 21303
law 21309
subst 21306 21302 21248 21308 21310
addS 21248 0
law 21312
subst 21256 21303 21300 21311 21313
refl 21252
law 21315
subst 21301 21252 21300 21314 21316
= 21241 1
+ 14766 274
+ 14858 584
= 21320 1
+ 51 15454
+ 51 20820
= 21323 231
spec 14770 274 14771
refl 21322
law 21326
subst 21324 15454 21247 21325 21327
+ 14858 1
+ 51 5297
= 21329 21330
spec 3979 584 3980
spec 21331 274 21332
subst 21321 21322 21248 21328 21333
= 21241 12567
refl 21239
law 21336
subst 21335 861 14766 14787 21337
subst 21318 21319 21248 21334 21338
subst 21243 21239 21248 21339 21245
subst 21251 21300 21252 21317 21340
subst 21251 21252 21249 21299 21341
subst 21250 21240 21249 21342 21245
+ 14766 12565
+ 14858 14766
= 21345 1
+ 584 12565
+ 51 21347
+ 591 14766
+ 51 21349
= 21350 231
= 21349 1
+ 591 231
= 21353 21330
+ 762 8
+ 5 11070
= 21355 21356
all 21357
spec 34 584 3729
spec 21358 51 21359
spec 21354 274 21360
subst 21352 21322 21248 21328 21361
refl 21348
law 21363
subst 21351 21347 21248 21362 21364
spec 21331 12565 21332
subst 21346 21348 21249 21365 21366
+ 14766 635
+ 14858 861
= 21369 21329
refl 21368
law 21371
subst 21370 635 12565 12585 21372
+ 1 861
= 20941 21374
refl 20939
law 21376
subst 21375 861 14766 14787 21377
subst 21238 21368 21344 21373 21378
subst 21238 21344 21249 21367 21379
subst 21238 21249 21240 21343 21380
subst 21238 21240 1038 21246 21381
mp 20940 21237 21382
mp 16304 21383 17083
spec 15217 5 15218
mp 1920 21385 3729
mp 20938 21384 21386
* 1143 112
s 21388
+ 21389 1
= 21390 2023
imp 21391 89
all 21392
imp 21393 89
+ 2028 21388
= 17 21395
imp 21396 89
all 21397
imp 21398 89
imp 21399 89
imp 21394 21400
imp 21401 89
imp 21402 89
imp 2020 21403
imp 21404 89
imp 21405 89
imp 254 21406
imp 21407 89
imp 21408 89
all 21409
imp 21410 89
imp 21411 89
all 21412
imp 21413 89
imp 16512 21414
spec 984 274 3729
spec 21415 1 21416
mp 15772 21417 3729
mp 20912 21387 21418
* 7812 1073
* 21420 1786
= 21421 1
* 5 20883
* 21423 127
* 861 21424
* 1073 1
* 21426 112
* 635 21427
+ 21425 21428
* 17 1073
* 21430 274
* 1038 21431
* 15852 127
* 861 21433
+ 21432 21434
= 21435 1
+ 7803 13324
+ 13932 13665
= 21438 15278
= 1 762
= 1 21241
subst 21441 21239 591 3729 21337
refl 591
law 21443
subst 21440 591 21239 21442 21444
= 21438 1
+ 5632 12756
+ 17 21447
+ 17 21448
* 21240 17
* 21242 112
= 1 21451
= 21451 1
* 21249 17
+ 51 21254
* 21455 112
= 21456 1
* 21248 17
+ 5669 21458
* 21254 112
+ 5680 21460
= 21461 1
+ 17 21458
+ 112 21460
= 21464 113
= 21460 1
* 21247 17
+ 5669 21467
* 21253 112
+ 5680 21469
= 21470 1
+ 17 21467
+ 112 21469
= 21473 113
= 21469 1
+ 5734 12626
+ 5744 6489
= 21477 1
+ 5632 12626
+ 5642 6489
= 21480 5647
refl 21479
law 21482
subst 21481 12626 12756 12761 21483
= 21477 14946
refl 21476
law 21486
subst 21485 5734 5632 15908 21487
subst 21478 21479 21447 21484 21488
* 21253 1
+ 4641 12758
= 21490 21491
spec 16044 584 16045
spec 21492 17 21493
subst 21475 21476 21447 21489 21494
refl 21472
law 21496
subst 21474 21467 21447 21495 21497
+ 1 21469
= 21470 21499
refl 21468
law 21501
subst 21500 5669 17 14948 21502
subst 21471 21472 21448 21498 21503
* 21254 1
+ 55 21490
= 21505 21506
spec 4106 21247 4107
spec 21507 17 21508
subst 21466 21468 21448 21504 21509
refl 21463
law 21511
subst 21465 21458 21448 21510 21512
+ 1 21460
= 21461 21514
refl 21459
law 21516
subst 21515 5669 17 14948 21517
subst 21462 21463 21449 21513 21518
* 21455 1
+ 55 21505
= 21520 21521
spec 4106 21248 4107
spec 21522 17 21523
subst 21457 21459 21449 21519 21524
= 21451 2749
refl 21450
law 21527
subst 21526 21240 21249 21342 21528
subst 21453 21454 21449 21525 21529
subst 21452 21450 21449 21530 21528
+ 17 5632
+ 14884 21532
+ 112 5642
+ 14886 21534
= 21535 1
+ 12756 21532
+ 17 21537
+ 12837 21534
+ 112 21539
= 21540 113
= 21539 1
+ 12756 5632
+ 17 21543
+ 12837 5642
+ 112 21545
= 21546 113
+ 12837 1
+ 1 12837
= 21548 21549
spec 15 12756 3729
spec 21550 5632 21551
refl 21544
law 21553
subst 21547 21543 21447 21552 21554
+ 12837 113
+ 112 21548
= 21556 21557
* 127 762
+ 21559 8
+ 21559 1
+ 5 21561
= 21560 21562
all 21563
spec 34 12756 3729
spec 21564 17 21565
spec 21558 5632 21566
subst 21542 21544 21448 21555 21567
refl 21538
law 21569
subst 21541 21537 21448 21568 21570
+ 14886 1
= 21572 21557
spec 7197 12756 7198
spec 21573 21532 21574
subst 21536 21538 21449 21571 21575
+ 14884 13324
+ 14886 13665
= 21578 21572
= 13665 1
* 12565 17
* 14766 112
= 21582 1
+ 5669 5734
+ 5680 5744
= 21585 1
+ 17 5734
+ 112 5744
= 21588 113
refl 21587
law 21590
subst 21589 5734 5632 15908 21591
+ 1 5744
= 21585 21593
refl 21584
law 21595
subst 21594 5669 17 14948 21596
subst 21586 21587 21532 21592 21597
* 14766 1
+ 55 4641
= 21599 21600
spec 4106 274 4107
spec 21601 17 21602
subst 21583 21584 21532 21598 21603
= 13665 2749
refl 13324
law 21606
subst 21605 635 12565 12585 21607
subst 21580 21581 21532 21604 21608
refl 21577
law 21610
subst 21579 13324 21532 21609 21611
+ 1 13665
= 21438 21613
refl 21437
law 21615
subst 21614 7803 14884 14963 21616
subst 21446 21577 21533 21612 21617
subst 21446 21533 21449 21576 21618
subst 21446 21449 21450 21531 21619
subst 21439 21239 591 21445 21620
* 1038 1
+ 21622 21434
= 21623 21438
= 1 21431
+ 584 635
= 21626 591
imp 11020 1202
imp 10729 20325
imp 21629 89
imp 21630 89
imp 11026 21631
imp 21632 89
imp 21633 89
all 21634
imp 21635 89
imp 21636 89
all 21637
imp 21638 89
imp 21639 89
all 21640
imp 21641 89
imp 21642 89
all 21643
imp 21644 89
imp 11025 21645
imp 21646 89
imp 21628 21647
imp 21648 89
+ 591 861
= 21650 762
* 70 274
= 21652 112
imp 20953 21653
imp 1896 21654
imp 16998 21655
imp 21651 21656
imp 20481 21657
+ 762 1038
= 21659 795
= 2482 127
imp 21007 21661
imp 2316 21662
imp 17165 21663
imp 21660 21664
imp 20506 21665
all 21666
+ 795 1003
= 21668 994
imp 21073 5190
imp 1284 21670
imp 1247 21671
imp 21669 21672
imp 20538 21673
all 21674
all 21675
imp 1099 1286
imp 5327 21677
imp 10729 21678
imp 11026 21679
imp 20570 21680
all 21681
all 21682
all 21683
imp 14023 1202
imp 14055 1290
imp 21686 89
imp 21687 89
imp 12422 21688
imp 21689 89
imp 21690 89
imp 14031 21691
imp 21692 89
imp 21693 89
all 21694
imp 21695 89
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
all 21700
imp 21701 89
imp 21702 89
all 21703
imp 21704 89
imp 14029 21705
imp 21706 89
imp 21685 21707
imp 21708 89
imp 11134 1543
imp 11110 21710
imp 11076 21711
imp 21709 21712
all 21713
all 21714
all 21715
all 21716
imp 14100 1202
imp 14141 1293
imp 21719 89
imp 21720 89
imp 14106 21721
imp 21722 89
imp 21723 89
all 21724
imp 21725 89
imp 21726 89
all 21727
imp 21728 89
imp 21729 89
all 21730
imp 21731 89
imp 21732 89
all 21733
imp 21734 89
imp 14105 21735
imp 21736 89
imp 21718 21737
imp 21738 89
= 1133 1219
imp 11217 1544
imp 21740 21741
imp 21739 21742
all 21743
all 21744
all 21745
all 21746
all 21747
spec 1553 591 3729
spec 21748 584 21749
spec 21717 127 21750
spec 21684 635 21751
spec 21676 17 21752
spec 21667 5 21753
spec 21658 20883 21754
mp 21649 21755 3729
= 21650 1
subst 21441 21239 21248 21339 21337
= 21650 5297
refl 21626
law 21760
subst 21759 635 12565 12585 21761
subst 21757 21347 21248 21362 21762
subst 21757 21248 21239 21758 21763
subst 21757 21239 591 3729 21764
mp 21627 21756 21765
mp 1896 21766 3729
mp 1920 21767 3729
mp 20912 21768 21418
refl 21424
law 21770
subst 21625 21424 17 21769 21771
* 861 1
+ 13932 21773
= 21774 21438
= 1 21433
= 21239 591
imp 14316 5147
imp 14347 5194
imp 21779 89
imp 21780 89
imp 10729 21781
imp 21782 89
imp 21783 89
imp 14323 21784
imp 21785 89
imp 21786 89
all 21787
imp 21788 89
imp 21789 89
all 21790
imp 21791 89
imp 21792 89
all 21793
imp 21794 89
imp 21795 89
all 21796
imp 21797 89
imp 14321 21798
imp 21799 89
imp 21778 21800
imp 21801 89
imp 14400 1202
imp 14431 1290
imp 21804 89
imp 21805 89
imp 11110 21806
imp 21807 89
imp 21808 89
imp 14407 21809
imp 21810 89
imp 21811 89
all 21812
imp 21813 89
imp 21814 89
all 21815
imp 21816 89
imp 21817 89
all 21818
imp 21819 89
imp 21820 89
all 21821
imp 21822 89
imp 14405 21823
imp 21824 89
imp 21803 21825
imp 21826 89
= 21241 762
* 20954 127
= 21829 112
imp 16512 21830
imp 16304 21831
imp 16998 21832
imp 21828 21833
imp 21827 21834
imp 14493 8560
imp 14524 8608
imp 21837 89
imp 21838 89
imp 11217 21839
imp 21840 89
imp 21841 89
imp 14500 21842
imp 21843 89
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
all 21848
imp 21849 89
imp 21850 89
all 21851
imp 21852 89
imp 21853 89
all 21854
imp 21855 89
imp 14498 21856
imp 21857 89
imp 21836 21858
imp 21859 89
+ 1003 591
= 21861 795
= 1639 127
imp 15189 21863
imp 8852 21864
imp 17165 21865
imp 21862 21866
imp 21860 21867
all 21868
imp 14588 8639
imp 14619 8687
imp 21871 89
imp 21872 89
imp 11977 21873
imp 21874 89
imp 21875 89
imp 14595 21876
imp 21877 89
imp 21878 89
all 21879
imp 21880 89
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
all 21885
imp 21886 89
imp 21887 89
all 21888
imp 21889 89
imp 14593 21890
imp 21891 89
imp 21870 21892
imp 21893 89
+ 1143 762
= 21895 994
imp 17052 2483
imp 9072 21897
imp 1247 21898
imp 21896 21899
imp 21894 21900
all 21901
all 21902
= 12172 1576
imp 21904 89
all 21905
imp 21906 89
imp 21907 8783
= 11931 1256
imp 21909 89
all 21910
imp 21911 89
= 16530 1211
imp 16555 8858
imp 21914 89
imp 21915 89
imp 12218 21916
imp 21917 89
imp 21918 89
imp 21913 21919
imp 21920 89
imp 21921 89
all 21922
imp 21923 89
imp 21924 89
all 21925
imp 21926 89
imp 21927 89
all 21928
imp 21929 89
imp 21930 89
all 21931
imp 21932 89
imp 21912 21933
imp 21934 89
imp 21908 21935
imp 21936 89
imp 1099 5190
imp 14347 21938
imp 10729 21939
imp 14323 21940
imp 21937 21941
all 21942
all 21943
all 21944
= 12377 1257
imp 21946 89
all 21947
imp 21948 89
imp 21949 1202
= 12172 1219
imp 21951 89
all 21952
imp 21953 89
= 16606 8348
imp 12422 21158
imp 21956 89
imp 21957 89
imp 21955 21958
imp 21959 89
imp 21960 89
all 21961
imp 21962 89
imp 21963 89
all 21964
imp 21965 89
imp 21966 89
all 21967
imp 21968 89
imp 21969 89
all 21970
imp 21971 89
imp 21954 21972
imp 21973 89
imp 21950 21974
imp 21975 89
imp 14431 1543
imp 11110 21977
imp 14407 21978
imp 21976 21979
all 21980
all 21981
all 21982
all 21983
spec 21748 861 21749
spec 21984 112 21985
spec 21945 274 21986
spec 21903 17 21987
spec 21869 1073 21988
spec 21835 1 21989
mp 21802 21990 3729
mp 21777 21991 3729
mp 1896 21992 3729
mp 20938 21993 21386
mp 15772 21994 3729
refl 21427
law 21996
subst 21776 21427 17 21995 21997
subst 21775 17 21427 21998 21616
subst 21624 17 21424 21772 21999
subst 21436 21437 7812 21621 22000
* 1 2812
* 5 869
* 1 22003
* 274 584
* 112 22005
* 5 22006
* 1 22007
* 5 5642
* 1 22009
* 1 5665
* 127 274
* 5 22012
* 1 22013
* 127 22005
* 5 22015
* 1 22016
* 5 12943
* 1 22018
+ 22017 22019
+ 22014 22020
+ 22011 22021
+ 22010 22022
+ 22008 22023
+ 22004 22024
+ 22002 22025
= 1 21435
+ 22008 22010
+ 22004 22028
+ 22002 22029
+ 22022 22030
* 17 22005
* 5 22032
* 584 591
* 274 22034
* 17 22035
* 5 22036
+ 22037 15860
+ 22033 22038
+ 15857 22039
* 17 12943
* 5 22041
* 127 22034
* 17 22043
* 5 22044
* 17 4568
* 5 22046
+ 22045 22047
+ 22042 22048
+ 14222 22049
+ 22040 22050
= 22051 1
+ 22010 22021
+ 22008 22053
+ 22004 22054
+ 22002 22055
+ 22011 22056
+ 22047 22039
+ 22045 22058
+ 22042 22059
+ 14222 22060
+ 15857 22061
= 22062 1
+ 22011 22055
+ 22002 22064
+ 15857 22060
+ 14222 22066
+ 14222 1
= 22067 22068
= 22066 1
+ 22011 22054
+ 22004 22071
+ 15857 22059
+ 22042 22073
+ 22042 1
= 22074 22075
= 22073 1
+ 22011 22053
+ 22008 22078
+ 15857 22058
+ 22045 22080
+ 22045 1
= 22081 22082
+ 22047 1
+ 15857 22084
+ 15857 1
+ 22047 22086
= 22085 22087
+ 15879 8
+ 5 15881
= 22089 22090
all 22091
spec 34 22011 3729
spec 22092 22010 22093
spec 22088 22021 22094
refl 22079
law 22096
subst 22083 22078 22023 22095 22097
+ 15857 22082
+ 22045 22086
= 22099 22100
spec 22092 22008 22093
spec 22101 22053 22102
subst 22077 22079 22024 22098 22103
refl 22072
law 22105
subst 22076 22071 22024 22104 22106
+ 15857 22075
+ 22042 22086
= 22108 22109
spec 22092 22004 22093
spec 22110 22054 22111
subst 22070 22072 22025 22107 22112
refl 22065
law 22114
subst 22069 22064 22025 22113 22115
+ 15857 22068
+ 14222 22086
= 22117 22118
spec 22092 22002 22093
spec 22119 22055 22120
subst 22063 22065 22026 22116 22121
+ 22021 22030
+ 22011 22123
+ 22039 22050
+ 15857 22125
= 22126 22086
= 22125 1
+ 22010 22020
+ 22008 22129
+ 22004 22130
+ 22002 22131
+ 22014 22132
+ 22047 22038
+ 22045 22134
+ 22042 22135
+ 14222 22136
+ 22033 22137
= 22138 1
+ 22014 22131
+ 22002 22140
+ 22033 22136
+ 14222 22142
= 22143 22068
= 22142 1
+ 22014 22130
+ 22004 22146
+ 22033 22135
+ 22042 22148
= 22149 22075
= 22148 1
+ 22014 22129
+ 22008 22152
+ 22033 22134
+ 22045 22154
= 22155 22082
+ 22033 22084
+ 22033 1
+ 22047 22158
= 22157 22159
* 112 22034
* 17 22161
+ 22162 8
+ 22162 1
+ 5 22164
= 22163 22165
all 22166
spec 34 22014 3729
spec 22167 22010 22168
spec 22160 22020 22169
refl 22153
law 22171
subst 22156 22152 22053 22170 22172
+ 22033 22082
+ 22045 22158
= 22174 22175
spec 22167 22008 22168
spec 22176 22129 22177
subst 22151 22153 22054 22173 22178
refl 22147
law 22180
subst 22150 22146 22054 22179 22181
+ 22033 22075
+ 22042 22158
= 22183 22184
spec 22167 22004 22168
spec 22185 22130 22186
subst 22145 22147 22055 22182 22187
refl 22141
law 22189
subst 22144 22140 22055 22188 22190
+ 22033 22068
+ 14222 22158
= 22192 22193
spec 22167 22002 22168
spec 22194 22131 22195
subst 22139 22141 22056 22191 22196
+ 22020 22030
+ 22014 22198
+ 22038 22050
+ 22033 22200
= 22201 22158
= 22200 1
+ 22010 22019
+ 22008 22204
+ 22004 22205
+ 22002 22206
+ 22017 22207
+ 22047 15860
+ 22045 22209
+ 22042 22210
+ 14222 22211
+ 22037 22212
= 22213 1
+ 22017 22206
+ 22002 22215
+ 22037 22211
+ 14222 22217
= 22218 22068
= 22217 1
+ 22017 22205
+ 22004 22221
+ 22037 22210
+ 22042 22223
= 22224 22075
= 22223 1
+ 22017 22204
+ 22008 22227
+ 22037 22209
+ 22045 22229
= 22230 22082
+ 22037 22084
+ 22037 1
+ 22047 22233
= 22232 22234
* 591 762
* 584 22236
* 112 22237
* 17 22238
+ 22239 8
+ 22239 1
+ 5 22241
= 22240 22242
all 22243
spec 34 22017 3729
spec 22244 22010 22245
spec 22235 22019 22246
refl 22228
law 22248
subst 22231 22227 22129 22247 22249
+ 22037 22082
+ 22045 22233
= 22251 22252
spec 22244 22008 22245
spec 22253 22204 22254
subst 22226 22228 22130 22250 22255
refl 22222
law 22257
subst 22225 22221 22130 22256 22258
+ 22037 22075
+ 22042 22233
= 22260 22261
spec 22244 22004 22245
spec 22262 22205 22263
subst 22220 22222 22131 22259 22264
refl 22216
law 22266
subst 22219 22215 22131 22265 22267
+ 22037 22068
+ 14222 22233
= 22269 22270
spec 22244 22002 22245
spec 22271 22206 22272
subst 22214 22216 22132 22268 22273
+ 22019 22030
+ 22017 22275
+ 15860 22050
+ 22037 22277
= 22278 22233
= 22277 1
+ 22019 22029
+ 22002 22281
+ 15860 22049
+ 14222 22283
= 22284 22068
= 22283 1
+ 22019 22028
+ 22004 22287
+ 15860 22048
+ 22042 22289
= 22290 22075
= 22289 1
+ 22019 22010
+ 22008 22293
+ 15860 22047
+ 22045 22295
= 22296 22082
+ 15860 1
+ 1 15860
= 22298 22299
spec 15 22019 3729
spec 22300 22010 22301
refl 22294
law 22303
subst 22297 22293 22204 22302 22304
+ 15860 22082
+ 22045 22298
= 22306 22307
* 112 15867
* 17 22309
+ 22310 8
+ 22310 1
+ 5 22312
= 22311 22313
all 22314
spec 34 22019 3729
spec 22315 22008 22316
spec 22308 22010 22317
subst 22292 22294 22205 22305 22318
refl 22288
law 22320
subst 22291 22287 22205 22319 22321
+ 15860 22075
+ 22042 22298
= 22323 22324
spec 22315 22004 22316
spec 22325 22028 22326
subst 22286 22288 22206 22322 22327
refl 22282
law 22329
subst 22285 22281 22206 22328 22330
+ 15860 22068
+ 14222 22298
= 22332 22333
spec 22315 22002 22316
spec 22334 22029 22335
subst 22280 22282 22207 22331 22336
refl 22276
law 22338
subst 22279 22275 22207 22337 22339
+ 22038 1
+ 22037 22298
= 22341 22342
+ 22239 5
+ 22344 1
= 22345 22240
all 22346
spec 23 22017 3729
spec 22347 22019 22348
spec 22343 22030 22349
subst 22203 22276 22208 22340 22350
subst 22203 22208 22132 22274 22351
refl 22199
law 22353
subst 22202 22198 22132 22352 22354
+ 22039 1
+ 22033 22341
= 22356 22357
+ 22162 5
+ 22359 1
= 22360 22163
all 22361
spec 23 22014 3729
spec 22362 22020 22363
spec 22358 22030 22364
subst 22128 22199 22133 22355 22365
subst 22128 22133 22056 22197 22366
refl 22124
law 22368
subst 22127 22123 22056 22367 22369
+ 22040 1
+ 15857 22356
= 22371 22372
+ 15879 5
+ 22374 1
= 22375 22089
all 22376
spec 23 22011 3729
spec 22377 22021 22378
spec 22373 22030 22379
subst 22052 22124 22057 22370 22380
subst 22052 22057 22026 22122 22381
+ 22022 21428
+ 22040 21434
= 22384 22371
= 21434 1
+ 22002 22010
* 12565 22387
+ 14222 22047
* 14766 22389
= 22390 1
+ 22004 22008
+ 22387 22392
+ 22042 22045
+ 22389 22394
= 22395 1
+ 22010 22392
+ 22002 22397
+ 22047 22394
+ 14222 22399
= 22400 22068
= 22399 1
+ 22010 22008
+ 22004 22403
+ 22047 22045
+ 22042 22405
= 22406 22075
+ 1 22047
= 22084 22408
spec 15 22010 3729
spec 22409 22008 22410
refl 22404
law 22412
subst 22407 22403 22028 22411 22413
+ 22047 22075
+ 22042 22084
= 22415 22416
* 112 5928
* 17 22418
+ 22419 8
+ 22419 1
+ 5 22421
= 22420 22422
all 22423
spec 34 22010 3729
spec 22424 22004 22425
spec 22417 22008 22426
subst 22402 22404 22029 22414 22427
refl 22398
law 22429
subst 22401 22397 22029 22428 22430
+ 22389 1
+ 14222 22084
= 22432 22433
* 17 869
+ 22435 5
+ 22436 1
+ 22435 8
= 22437 22438
all 22439
spec 23 22002 3729
spec 22440 22010 22441
spec 22434 22392 22442
subst 22396 22398 22030 22431 22443
* 51 22387
* 274 22387
+ 22445 22446
* 51 22389
* 584 22389
+ 22448 22449
= 22450 1
+ 22387 22446
+ 22389 22449
= 22453 22432
= 22449 1
* 274 22002
* 274 22010
+ 22456 22457
* 584 14222
* 584 22047
+ 22459 22460
= 22461 1
+ 22004 22457
+ 22042 22460
= 22464 22075
= 22460 1
* 274 22009
* 1 22467
* 584 22046
* 5 22469
= 22470 59
= 22469 1
* 274 5642
* 5 22473
* 584 4568
* 17 22475
= 22476 70
= 22475 1
* 869 584
* 12943 1
* 127 4641
= 22480 22481
spec 7092 274 7093
spec 22482 584 22483
* 3055 584
* 3171 591
= 22486 6969
spec 15906 112 15907
refl 22485
law 22489
subst 22487 3055 869 22488 22490
= 1 22486
* 3171 1
* 584 6303
= 22493 22494
spec 15919 112 15920
spec 22495 584 22496
subst 22492 22485 22473 22497 22490
subst 22478 22485 22479 22491 22498
subst 22478 22479 22006 22484 22499
refl 22474
law 22501
subst 22477 22473 22006 22500 22502
* 275 5642
spec 15930 5642 15931
* 7088 5642
* 12626 4568
* 1 4568
= 22507 22508
refl 22506
law 22510
subst 22509 7088 275 15937 22511
= 1 22507
spec 15944 5642 15945
subst 22513 22506 22467 22514 22511
subst 22472 22506 22504 22512 22515
subst 22472 22504 22474 22505 22516
subst 22472 22474 22007 22503 22517
refl 22468
law 22519
subst 22471 22467 22007 22518 22520
* 4458 22009
* 2406 1
* 5 4641
= 22523 22524
spec 85 274 7074
spec 22525 22009 22526
* 4622 22009
* 4640 22046
* 1 22046
= 22529 22530
spec 15906 1 15907
refl 22528
law 22533
subst 22531 4622 4458 22532 22534
= 1 22529
spec 15919 1 15920
spec 14286 22009 22537
subst 22536 22528 22457 22538 22534
subst 22466 22528 22522 22535 22539
subst 22466 22522 22468 22527 22540
subst 22466 22468 22008 22521 22541
refl 22463
law 22543
subst 22465 22457 22008 22542 22544
+ 1 22460
= 22461 22546
= 22459 1
* 274 2812
* 1 22549
* 584 4599
* 5 22551
= 22552 59
= 22551 1
* 5 3055
* 17 3171
= 22556 70
refl 22555
law 22558
subst 22557 3055 869 22488 22559
* 275 112
spec 15930 112 15931
* 7088 112
* 12626 127
= 22564 4405
refl 22563
law 22566
subst 22565 7088 275 15937 22567
= 1 22564
spec 15944 112 15945
subst 22569 22563 22549 22570 22567
subst 22554 22563 22561 22568 22571
subst 22554 22561 22555 22562 22572
subst 22554 22555 22003 22560 22573
refl 22550
law 22575
subst 22553 22549 22003 22574 22576
* 4458 2812
spec 22525 2812 22526
* 4622 2812
* 4640 4599
* 1 4599
= 22581 22582
refl 22580
law 22584
subst 22583 4622 4458 22532 22585
= 1 22581
spec 14286 2812 22537
subst 22587 22580 22456 22588 22585
subst 22548 22580 22578 22586 22589
subst 22548 22578 22550 22579 22590
subst 22548 22550 22004 22577 22591
refl 22458
law 22593
subst 22547 22456 22004 22592 22594
subst 22462 22463 22392 22545 22595
* 584 22068
+ 22459 4641
= 22597 22598
spec 16077 22002 16078
spec 22599 22010 22600
subst 22455 22458 22392 22596 22601
refl 22452
law 22603
subst 22454 22446 22392 22602 22604
+ 1 22449
= 22450 22606
= 22448 1
* 51 22002
* 51 22010
+ 22609 22610
* 51 14222
* 51 22047
+ 22612 22613
= 22614 1
+ 22002 22610
+ 14222 22613
= 22617 22068
spec 56 22010 3729
refl 22616
law 22620
subst 22618 22610 22010 22619 22621
+ 1 22613
= 22614 22623
spec 56 22002 3729
refl 22611
law 22626
subst 22624 22609 22002 22625 22627
subst 22615 22616 22387 22622 22628
* 51 22068
+ 22612 55
= 22630 22631
spec 4086 22002 4087
spec 22632 22010 22633
subst 22608 22611 22387 22629 22634
refl 22447
law 22636
subst 22607 22445 22387 22635 22637
subst 22451 22452 22393 22605 22638
spec 21601 22387 21602
subst 22391 22447 22393 22639 22640
subst 22391 22393 22030 22444 22641
* 12565 21427
* 14766 21433
= 22644 21599
= 21433 1
* 1 2406
+ 64 22647
* 22648 112
* 16114 127
= 22650 1
* 64 112
* 22647 112
+ 22652 22653
* 15885 127
+ 14225 22655
= 22656 1
+ 22002 22653
+ 14222 22655
= 22659 22068
= 22655 1
* 2406 112
* 1 22662
* 15884 127
* 5 22664
= 22665 59
= 22664 1
* 5 5744
* 17 6352
= 22669 70
spec 12759 112 12760
refl 22668
law 22672
subst 22670 5744 5642 22671 22673
spec 17675 112 17676
subst 22667 22668 22009 22674 22675
refl 22663
law 22677
subst 22666 22662 22009 22676 22678
* 15885 1
* 5 17673
= 22680 22681
spec 85 2406 7074
spec 22682 112 22683
subst 22661 22663 22010 22679 22684
refl 22658
law 22686
subst 22660 22653 22010 22685 22687
+ 1 22655
= 22656 22689
* 11562 1
* 5 70
= 22691 22692
spec 85 5 7074
spec 22693 112 22694
refl 22654
law 22696
subst 22690 22652 22002 22695 22697
subst 22657 22658 22387 22688 22698
* 16114 1
+ 22691 22680
= 22700 22701
+ 11572 5
* 22703 1
+ 14226 59
= 22704 22705
all 22706
spec 80 64 3729
spec 22707 22647 22708
spec 22702 112 22709
subst 22651 22654 22387 22699 22710
= 21433 4405
= 15852 1
+ 5 2406
* 22714 1
= 16184 1
+ 59 22523
= 16189 1
+ 64 22523
= 16193 11563
= 16188 1
* 5 6949
= 16197 1
* 64 584
spec 22693 584 22694
= 16202 6969
= 70 7756
spec 66 5 3729
spec 22727 1 22728
refl 2482
law 22730
subst 22726 59 64 22729 22731
= 1 16202
spec 14232 1 14233
spec 84 584 22734
subst 22733 2482 22722 22735 22731
subst 22723 2482 22724 22732 22736
subst 22723 22724 22647 22725 22737
= 16213 70
refl 22524
law 22740
subst 22739 4641 6949 14901 22741
spec 17675 1 17676
subst 22721 22524 22722 22742 22743
subst 22721 22722 22647 22738 22744
refl 22719
law 22746
subst 22720 22523 22647 22745 22747
+ 1 16188
= 16189 22749
refl 22717
law 22751
subst 22750 59 64 22729 22752
subst 22718 22719 22648 22748 22753
* 16183 1
+ 70 17673
= 22755 22756
spec 15604 2406 15605
spec 22757 1 22758
subst 22716 22717 22648 22754 22759
= 15852 64
= 7812 1
* 14766 5
= 16239 1
+ 240 4640
= 16242 1
+ 5 4640
= 16245 25
refl 22767
law 22769
subst 22768 4640 2406 17682 22770
+ 1 15957
= 16242 22772
refl 22765
law 22774
subst 22773 240 5 5723 22775
subst 22766 22767 22714 22771 22776
spec 14955 5 14956
subst 22764 22765 22714 22777 22778
= 7812 7756
refl 1073
law 22781
subst 22780 861 14766 14787 22782
subst 22762 22763 22714 22779 22783
refl 21426
law 22785
subst 22761 1073 22714 22784 22786
subst 22713 22715 22648 22760 22787
subst 22712 21426 22648 22788 21997
subst 22646 22649 22387 22711 22789
refl 22643
law 22791
subst 22645 21427 22387 22790 22792
* 1 21433
= 21434 22794
refl 21428
law 22796
subst 22795 635 12565 12585 22797
subst 22386 22643 22388 22793 22798
subst 22386 22388 22030 22642 22799
refl 22383
law 22801
subst 22385 21428 22030 22800 22802
+ 1 21434
= 21435 22804
= 21432 1
+ 22011 22014
* 14766 22807
+ 15857 22033
* 14858 22809
= 22810 1
+ 22807 22020
+ 22809 1
+ 15857 22158
= 22813 22814
spec 22377 22014 22378
spec 22815 22020 22816
* 51 22807
* 584 22807
+ 22818 22819
* 51 22809
* 591 22809
+ 22821 22822
= 22823 1
+ 22807 22819
+ 22809 22822
= 22826 22813
= 22822 1
+ 22019 22017
spec 22300 22017 22301
* 584 22011
* 584 22014
+ 22831 22832
* 591 15857
* 591 22033
+ 22834 22835
= 22836 1
+ 22019 22832
+ 15860 22835
= 22839 22298
= 22835 1
* 584 22013
* 1 22842
* 591 22032
* 5 22844
= 22845 59
= 22844 1
* 584 22012
* 5 22848
* 591 22005
* 17 22850
= 22851 70
= 22850 1
* 584 274
* 127 22854
* 591 584
* 274 22856
= 22857 4622
spec 12759 274 12760
refl 22855
law 22860
subst 22858 22854 22005 22859 22861
* 12943 274
* 15858 1
* 274 12758
= 22864 22865
spec 14287 584 14288
spec 22866 274 22867
* 3171 274
* 4861 584
= 22870 6949
spec 12759 127 12760
refl 22869
law 22873
subst 22871 3171 12943 22872 22874
= 1 22870
* 4861 1
* 591 4622
= 22877 22878
spec 17662 127 17663
spec 22879 274 22880
subst 22876 22869 22848 22881 22874
subst 22853 22869 22863 22875 22882
subst 22853 22863 22855 22868 22883
subst 22853 22855 22015 22862 22884
refl 22849
law 22886
subst 22852 22848 22015 22885 22887
* 2406 22012
spec 17675 22012 17676
* 4640 22012
* 15957 22005
* 1 22005
= 22892 22893
refl 22891
law 22895
subst 22894 4640 2406 17682 22896
= 1 22892
spec 17689 22012 17690
subst 22898 22891 22842 22899 22896
subst 22847 22891 22889 22897 22900
subst 22847 22889 22849 22890 22901
subst 22847 22849 22016 22888 22902
refl 22843
law 22904
subst 22846 22842 22016 22903 22905
* 6949 22013
* 830 1
* 5 12758
= 22908 22909
spec 85 584 7074
spec 22910 22013 22911
* 4641 22013
* 5793 22032
* 1 22032
= 22914 22915
refl 22913
law 22917
subst 22916 4641 6949 14901 22918
= 1 22914
spec 17662 1 17663
spec 15918 22013 22921
subst 22920 22913 22832 22922 22918
subst 22841 22913 22907 22919 22923
subst 22841 22907 22843 22912 22924
subst 22841 22843 22017 22906 22925
refl 22838
law 22927
subst 22840 22832 22017 22926 22928
+ 1 22835
= 22836 22930
= 22834 1
* 584 5665
* 1 22933
* 591 5632
* 5 22935
= 22936 59
= 22935 1
* 5 3171
= 16136 70
refl 22939
law 22941
subst 22940 3171 12943 22872 22942
* 2406 127
spec 17675 127 17676
* 4640 127
* 15957 274
= 22947 4458
refl 22946
law 22949
subst 22948 4640 2406 17682 22950
= 1 22947
spec 17689 127 17690
subst 22952 22946 22933 22953 22950
subst 22938 22946 22944 22951 22954
subst 22938 22944 22939 22945 22955
subst 22938 22939 22018 22943 22956
refl 22934
law 22958
subst 22937 22933 22018 22957 22959
* 6949 5665
spec 22910 5665 22911
* 4641 5665
* 5793 5632
* 1 5632
= 22964 22965
refl 22963
law 22967
subst 22966 4641 6949 14901 22968
= 1 22964
spec 15918 5665 22921
subst 22970 22963 22831 22971 22968
subst 22932 22963 22961 22969 22972
subst 22932 22961 22934 22962 22973
subst 22932 22934 22019 22960 22974
refl 22833
law 22976
subst 22931 22831 22019 22975 22977
subst 22837 22838 22829 22929 22978
* 591 22086
+ 22834 12758
= 22980 22981
* 762 8
+ 12633 15961
= 22983 22984
all 22985
spec 74 584 3729
spec 22986 22011 22987
spec 22982 22014 22988
subst 22828 22833 22829 22979 22989
subst 22828 22829 22020 22830 22990
refl 22825
law 22992
subst 22827 22819 22020 22991 22993
+ 1 22822
= 22823 22995
= 22821 1
* 51 22011
* 51 22014
+ 22998 22999
* 51 15857
* 51 22033
+ 23001 23002
= 23003 1
+ 22011 22999
+ 15857 23002
= 23006 22086
spec 56 22014 3729
refl 23005
law 23009
subst 23007 22999 22014 23008 23010
+ 1 23002
= 23003 23012
spec 56 22011 3729
refl 23000
law 23015
subst 23013 22998 22011 23014 23016
subst 23004 23005 22807 23011 23017
* 51 22086
+ 23001 55
= 23019 23020
spec 4086 22011 4087
spec 23021 22014 23022
subst 22997 23000 22807 23018 23023
refl 22820
law 23025
subst 22996 22818 22807 23024 23026
subst 22824 22825 22812 22994 23027
spec 14955 22807 14956
subst 22811 22820 22812 23028 23029
subst 22811 22812 22022 22817 23030
* 14766 21424
* 14858 21431
= 23033 14953
= 21431 1
* 1 275
+ 64 23036
* 23037 127
+ 11562 17464
* 23039 274
= 23040 1
* 64 127
* 23036 127
+ 23042 23043
* 17464 274
+ 16119 23045
= 23046 1
+ 22011 23043
+ 15857 23045
= 23049 22086
= 23045 1
* 275 127
* 1 23052
* 12756 274
* 5 23054
= 23055 59
= 23054 1
* 5 13941
* 17 22854
= 23059 70
spec 15906 127 15907
refl 23058
law 23062
subst 23060 13941 22012 23061 23063
spec 15930 127 15931
subst 23057 23058 22013 23064 23065
refl 23053
law 23067
subst 23056 23052 22013 23066 23068
* 17464 1
* 5 14889
= 23070 23071
spec 85 275 7074
spec 23072 127 23073
subst 23051 23053 22014 23069 23074
refl 23048
law 23076
subst 23050 23043 22014 23075 23077
+ 1 23045
= 23046 23079
spec 22693 127 22694
refl 23044
law 23082
subst 23080 23042 22011 23081 23083
subst 23047 23048 22807 23078 23084
* 23039 1
+ 22691 23070
= 23086 23087
spec 22707 23036 22708
spec 23088 127 23089
subst 23041 23044 22807 23085 23090
= 21431 4458
= 21430 1
+ 1 4458
* 5 23094
* 17 22714
= 23096 1
* 5 4458
+ 59 23098
* 17 2406
+ 69 23100
= 23101 1
+ 64 23098
+ 11562 23100
= 23104 11563
= 23100 1
* 64 274
spec 22693 274 22694
= 15843 6949
refl 1639
law 23110
subst 23109 59 64 22729 23111
= 1 15843
spec 84 274 22734
subst 23113 1639 23098 23114 23111
subst 23106 1639 23107 23112 23115
subst 23106 23107 23036 23108 23116
refl 23103
law 23118
subst 23105 23098 23036 23117 23119
+ 1 23100
= 23101 23121
refl 23099
law 23123
subst 23122 59 64 22729 23124
subst 23102 23103 23037 23120 23125
spec 15589 1 15590
spec 72 4458 23127
subst 23097 23099 23037 23126 23128
= 21430 70
= 1073 1
* 12565 1
= 22763 1
+ 55 4622
= 22765 1
+ 1 4622
= 22767 8
refl 23136
law 23138
subst 23137 4622 4458 22532 23139
+ 1 4640
= 22765 23141
refl 23134
law 23143
subst 23142 55 1 4192 23144
subst 23135 23136 23094 23140 23145
spec 21601 1 21602
subst 23133 23134 23094 23146 23147
= 1073 64
refl 20883
law 23150
subst 23149 635 12565 12585 23151
subst 23131 23132 23094 23148 23152
refl 21423
law 23154
subst 23130 20883 23094 23153 23155
subst 23093 23095 23037 23129 23156
subst 23092 21423 23037 23157 21771
subst 23035 23038 22807 23091 23158
refl 23032
law 23160
subst 23034 21424 22807 23159 23161
* 1 21431
= 21432 23163
refl 21425
law 23165
subst 23164 861 14766 14787 23166
subst 22806 23032 22808 23162 23167
subst 22806 22808 22022 23031 23168
refl 21429
law 23170
subst 22805 21425 22022 23169 23171
subst 21436 22383 22031 22803 23172
subst 21436 22031 22026 22382 23173
subst 22027 21429 22026 23174 23171
* 5 22005
* 1 23176
+ 23177 22647
+ 23036 23178
+ 64 23179
+ 112 127
* 23180 23181
* 17 22034
* 5 23183
+ 23184 15885
+ 17464 23185
+ 11562 23186
+ 127 274
* 23187 23188
= 23189 1
+ 22002 22011
+ 23191 22055
+ 14222 15857
+ 23193 22060
= 23194 1
+ 23193 1
= 23196 22118
spec 22440 22011 22441
spec 23197 22055 23198
subst 23195 22065 22026 22116 23199
* 64 23181
* 23179 23181
+ 23201 23202
* 11562 23188
* 23186 23188
+ 23204 23205
= 23206 1
+ 23191 23202
+ 23193 23205
= 23209 23196
= 23205 1
+ 22004 22014
+ 23212 22130
+ 22042 22033
+ 23214 22135
= 23215 1
+ 23214 1
= 23217 22184
* 112 15858
* 17 23219
+ 23220 5
+ 23221 1
+ 23220 8
= 23222 23223
all 23224
spec 23 22004 3729
spec 23225 22014 23226
spec 23218 22130 23227
subst 23216 22147 22055 22182 23228
* 23036 23181
* 23178 23181
+ 23230 23231
* 17464 23188
* 23185 23188
+ 23233 23234
= 23235 1
+ 23212 23231
+ 23214 23234
= 23238 23217
= 23234 1
+ 22008 22017
+ 23241 22204
+ 22045 22037
+ 23243 22209
= 23244 1
+ 23243 1
= 23246 22252
* 274 22236
* 112 23248
* 17 23249
+ 23250 5
+ 23251 1
+ 23250 8
= 23252 23253
all 23254
spec 23 22008 3729
spec 23255 22017 23256
spec 23247 22204 23257
subst 23245 22228 22130 22250 23258
* 23177 23181
* 22647 23181
+ 23260 23261
* 23184 23188
* 15885 23188
+ 23263 23264
= 23265 1
+ 23241 23261
+ 23243 23264
= 23268 23246
= 23264 1
* 22647 127
+ 22653 23271
+ 22655 16120
= 23273 1
+ 22010 23271
+ 22047 16120
= 23276 22084
= 16120 1
* 1 22944
= 16131 59
= 16130 1
subst 23281 22939 22018 22943 22945
refl 23279
law 23283
subst 23280 22944 22018 23282 23284
spec 22682 127 22683
subst 23278 23279 22019 23285 23286
refl 23275
law 23288
subst 23277 23271 22019 23287 23289
+ 1 16120
= 23273 23291
refl 23272
law 23293
subst 23292 22653 22010 22685 23294
subst 23274 23275 22204 23290 23295
* 15885 128
+ 22655 22680
= 23297 23298
* 15887 8
* 15887 5
+ 23301 16152
= 23300 23302
all 23303
spec 74 22647 3729
spec 23304 112 23305
spec 23299 127 23306
subst 23270 23272 22204 23296 23307
refl 23267
law 23309
subst 23269 23261 22204 23308 23310
+ 1 23264
= 23265 23312
= 23263 1
* 23177 112
* 23177 127
+ 23315 23316
* 23184 127
* 23184 274
+ 23318 23319
= 23320 1
+ 22008 23316
+ 22045 23319
= 23323 22082
= 23319 1
* 23176 127
* 1 23326
* 23183 274
* 5 23328
= 23329 59
= 23328 1
* 22005 127
* 5 23332
* 22034 274
* 17 23334
= 23335 70
= 23334 1
* 274 12943
* 584 15858
= 23339 1
* 22012 584
* 22005 1
* 274 4641
= 23342 23343
spec 14287 274 14288
spec 23344 584 23345
* 13941 584
* 22854 591
= 23348 6969
refl 23347
law 23350
subst 23349 13941 22012 23061 23351
= 1 23348
* 22854 1
* 584 4622
= 23354 23355
spec 15919 127 15920
spec 23356 584 23357
subst 23353 23347 23338 23358 23351
subst 23340 23347 23341 23352 23359
subst 23340 23341 22015 23346 23360
* 274 3171
* 584 4861
= 23363 4641
refl 23362
law 23365
subst 23364 3171 12943 22872 23366
* 22034 1
* 584 12758
= 23368 23369
spec 15919 584 15920
spec 23370 127 23371
subst 23337 23362 23338 23367 23372
subst 23337 23338 22015 23361 23373
refl 23333
law 23375
subst 23336 23332 22015 23374 23376
* 23183 1
* 17 23368
= 23378 23379
spec 14232 22005 14233
spec 23380 127 23381
subst 23331 23333 22016 23377 23382
refl 23327
law 23384
subst 23330 23326 22016 23383 23385
* 23184 1
* 5 23378
= 23387 23388
spec 85 23176 7074
spec 23389 127 23390
subst 23325 23327 22017 23386 23391
refl 23322
law 23393
subst 23324 23316 22017 23392 23394
+ 1 23319
= 23320 23396
= 23318 1
* 23176 112
* 1 23399
* 23183 127
* 5 23401
= 23402 59
= 23401 1
* 22005 112
* 5 23405
* 22034 127
* 17 23407
= 23408 70
= 23407 1
* 274 5744
* 584 6352
= 23412 4641
refl 23411
law 23414
subst 23413 5744 5642 22671 23415
spec 23370 112 23371
subst 23410 23411 22473 23416 23417
subst 23410 22473 22006 22500 23418
refl 23406
law 23420
subst 23409 23405 22006 23419 23421
spec 23380 112 23381
subst 23404 23406 22007 23422 23423
refl 23400
law 23425
subst 23403 23399 22007 23424 23426
spec 23389 112 23390
subst 23398 23400 22008 23427 23428
refl 23317
law 23430
subst 23397 23315 22008 23429 23431
subst 23321 23322 23241 23395 23432
* 23184 128
+ 23318 23387
= 23434 23435
* 112 22236
* 17 23437
* 23438 8
* 23438 5
* 23438 1
+ 23440 23441
= 23439 23442
all 23443
spec 74 23177 3729
spec 23444 112 23445
spec 23436 127 23446
subst 23314 23317 23241 23433 23447
refl 23262
law 23449
subst 23313 23260 23241 23448 23450
subst 23266 23267 23242 23311 23451
* 23185 1
+ 23387 22680
= 23453 23454
+ 23438 5
* 23456 1
+ 23441 59
= 23457 23458
all 23459
spec 80 23177 3729
spec 23460 22647 23461
spec 23455 23181 23462
subst 23240 23262 23242 23452 23463
subst 23240 23242 22130 23259 23464
refl 23237
law 23466
subst 23239 23231 22130 23465 23467
+ 1 23234
= 23235 23469
= 23233 1
* 23036 112
+ 23472 23043
* 17464 127
+ 23474 23045
= 23475 1
+ 22004 23043
+ 22042 23045
= 23478 22075
refl 23477
law 23480
subst 23479 23043 22014 23075 23481
= 23475 23079
= 23474 1
* 1 22561
* 12756 127
* 5 23486
= 23487 59
= 23486 1
subst 23489 22555 22003 22560 22562
refl 23485
law 23491
subst 23488 22561 22003 23490 23492
spec 23072 112 23073
subst 23484 23485 22004 23493 23494
refl 23473
law 23496
subst 23483 23472 22004 23495 23497
subst 23476 23477 23212 23482 23498
* 17464 128
+ 23474 23070
= 23500 23501
* 17471 8
* 17471 5
* 17471 1
+ 23504 23505
= 23503 23506
all 23507
spec 74 23036 3729
spec 23508 112 23509
spec 23502 127 23510
subst 23471 23473 23212 23499 23511
refl 23232
law 23513
subst 23470 23230 23212 23512 23514
subst 23236 23237 23213 23468 23515
* 23186 1
+ 23070 23453
= 23517 23518
+ 17471 5
* 23520 1
+ 23505 59
= 23521 23522
all 23523
spec 80 23036 3729
spec 23524 23178 23525
spec 23519 23181 23526
subst 23211 23232 23213 23516 23527
subst 23211 23213 22055 23229 23528
refl 23208
law 23530
subst 23210 23202 22055 23529 23531
+ 1 23205
= 23206 23533
= 23204 1
+ 22652 23042
+ 14225 16119
= 23537 1
+ 22002 23042
+ 14222 16119
= 23540 22068
refl 23539
law 23542
subst 23541 23042 22011 23081 23543
+ 1 16119
= 23537 23545
refl 23536
law 23547
subst 23546 22652 22002 22695 23548
subst 23538 23539 23191 23544 23549
* 11562 128
+ 14225 22691
= 23551 23552
* 11572 8
* 11572 5
+ 23555 14226
= 23554 23556
all 23557
spec 74 64 3729
spec 23558 112 23559
spec 23553 127 23560
subst 23535 23536 23191 23550 23561
refl 23203
law 23563
subst 23534 23201 23191 23562 23564
subst 23207 23208 23192 23532 23565
* 23187 1
+ 22691 23517
= 23567 23568
spec 22707 23179 22708
spec 23569 23181 23570
subst 23190 23203 23192 23566 23571
subst 23190 23192 22026 23200 23572
* 23180 992
* 23187 1786
= 23575 23567
spec 4611 112 4612
refl 23574
law 23578
subst 23576 992 23181 23577 23579
* 1 1786
= 21421 23581
= 21420 1
* 22714 23094
* 16183 22714
= 23585 1
+ 23037 23178
+ 23039 1
+ 17464 1
+ 11562 23589
= 23588 23590
+ 22703 1
+ 11572 8
= 23592 23593
all 23594
spec 23 64 3729
spec 23595 23036 23596
spec 23591 23178 23597
* 2406 23094
+ 23095 23599
* 15884 22714
+ 23096 23601
= 23602 1
+ 23037 23599
+ 23039 23601
= 23605 23588
= 23601 1
+ 22647 23177
+ 15885 1
+ 1 15885
= 23609 23610
spec 15 22647 3729
spec 23611 23177 23612
* 2406 4458
+ 22523 23614
* 15884 2406
+ 16188 23616
= 23617 1
+ 22647 23614
+ 15885 23616
= 23620 23609
= 23616 1
* 5 22893
* 5 22034
* 17 23624
= 23625 1
* 64 22005
spec 22693 22005 22694
* 59 22005
* 69 22034
* 1 22034
= 23630 23631
refl 23629
law 23633
subst 23632 59 64 22729 23634
= 1 23630
spec 84 22005 22734
subst 23636 23629 23623 23637 23634
subst 23626 23629 23627 23635 23638
subst 23626 23627 23177 23628 23639
* 584 4458
* 5 23641
* 591 2406
* 17 23643
= 23644 70
= 23643 1
* 1 22854
* 5 22856
= 23648 59
refl 23647
law 23650
subst 23649 22854 22005 22859 23651
* 6949 274
spec 22910 274 22911
* 4641 274
* 5793 584
= 23656 6949
refl 23655
law 23658
subst 23657 4641 6949 14901 23659
= 1 23656
spec 15918 274 22921
subst 23661 23655 23641 23662 23659
subst 23646 23655 23653 23660 23663
subst 23646 23653 23647 23654 23664
subst 23646 23647 22893 23652 23665
refl 23642
law 23667
subst 23645 23641 22893 23666 23668
spec 17675 4458 17676
subst 23622 23642 23623 23669 23670
subst 23622 23623 23177 23640 23671
refl 23619
law 23673
subst 23621 23614 23177 23672 23674
+ 1 23616
= 23617 23676
refl 23615
law 23678
subst 23677 22523 22647 22745 23679
subst 23618 23619 23608 23675 23680
* 15884 8
+ 16188 17673
= 23682 23683
* 6115 8
* 6115 5
+ 23686 16143
= 23685 23687
all 23688
spec 74 2406 3729
spec 23689 1 23690
spec 23684 4458 23691
subst 23607 23615 23608 23681 23692
subst 23607 23608 23178 23613 23693
refl 23604
law 23695
subst 23606 23599 23178 23694 23696
+ 1 23601
= 23602 23698
refl 23600
law 23700
subst 23699 23095 23037 23129 23701
subst 23603 23604 23587 23697 23702
spec 22757 23094 22758
subst 23586 23600 23587 23703 23704
subst 23586 23587 23180 23598 23705
* 22714 20883
* 16183 1073
= 23708 22755
refl 23707
law 23710
subst 23709 20883 23094 23153 23711
* 1 1073
= 21420 23713
refl 20884
law 23715
subst 23714 1073 22714 22784 23716
subst 23583 23707 23584 23712 23717
subst 23583 23584 23180 23706 23718
refl 20885
law 23720
subst 23582 20884 23180 23719 23721
subst 21422 23574 23182 23580 23722
subst 21422 23182 22026 23573 23723
subst 21422 22026 21429 23175 23724
subst 21422 21429 7812 22001 23725
mp 20886 21419 23726
mp 20882 3729 23727
intro 23728
gen 23729
mp 15774 15775 23730
intro 23731
dne 23732
mp 20850 3729 23733
intro 23734
gen 23735
mp 15774 15775 23736
intro 23737
dne 23738
mp 20817 3729 23739
intro 23740
gen 23741
mp 15774 15775 23742
intro 23743
dne 23744
intro 23745
intro 23746
intro 23747
gen 23748
gen 23749
gen 23750
gen 23751
gen 23752
mp 1824 20792 23753
intro 23754
mp 1311 3729 3729
intro 23756
intro 23757
mp 1313 3729 23758
intro 23759
dne 23760
spec 1206 112 3729
mp 1134 23762 3729
intro 23763
mp 1208 23761 23764
= 20438 112
= 20439 127
* 4750 591
= 23768 274
* 13941 762
= 23770 584
* 22854 795
= 23772 1
= 1 591
= 11064 1222
imp 23775 89
all 23776
imp 23777 89
+ 1227 795
= 17 23779
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
imp 23778 23784
imp 23785 89
imp 23786 89
imp 1218 23787
imp 23788 89
imp 23789 89
imp 254 23790
imp 23791 89
imp 23792 89
all 23793
imp 23794 89
imp 23795 89
all 23796
imp 23797 89
= 11173 10704
imp 23799 89
all 23800
imp 23801 89
+ 10709 994
= 17 23803
imp 23804 89
all 23805
imp 23806 89
imp 23807 89
imp 23802 23808
imp 23809 89
imp 23810 89
imp 10702 23811
imp 23812 89
imp 23813 89
imp 254 23814
imp 23815 89
imp 23816 89
all 23817
imp 23818 89
imp 23819 89
all 23820
imp 23821 89
= 737 10704
imp 23823 89
all 23824
imp 23825 89
+ 10709 112
= 17 23827
imp 23828 89
all 23829
imp 23830 89
imp 23831 89
imp 23826 23832
imp 23833 89
imp 23834 89
imp 10702 23835
imp 23836 89
imp 23837 89
imp 254 23838
imp 23839 89
imp 23840 89
all 23841
imp 23842 89
imp 23843 89
all 23844
imp 23845 89
= 591 1
imp 23846 23847
imp 23822 23848
= 737 11085
imp 23850 89
all 23851
imp 23852 89
+ 11090 112
= 17 23854
imp 23855 89
all 23856
imp 23857 89
imp 23858 89
imp 23853 23859
imp 23860 89
imp 23861 89
imp 11083 23862
imp 23863 89
imp 23864 89
imp 254 23865
imp 23866 89
imp 23867 89
all 23868
imp 23869 89
imp 23870 89
all 23871
imp 23872 89
imp 23873 104
imp 11891 23874
all 23875
spec 1541 994 3729
spec 23876 584 23877
spec 23849 17 23878
mp 23798 23879 3729
mp 1247 23880 3729
refl 584
law 23882
subst 23774 584 17 23881 23883
* 4458 795
= 23885 112
= 10685 1259
imp 23887 89
all 23888
imp 23889 89
+ 1264 762
= 17 23891
imp 23892 89
all 23893
imp 23894 89
imp 23895 89
imp 23890 23896
imp 23897 89
imp 23898 89
imp 1255 23899
imp 23900 89
imp 23901 89
imp 254 23902
imp 23903 89
imp 23904 89
all 23905
imp 23906 89
imp 23907 89
all 23908
imp 23909 89
imp 1218 9671
imp 23911 89
imp 23912 89
imp 254 23913
imp 23914 89
imp 23915 89
all 23916
imp 23917 89
imp 23918 89
all 23919
imp 23920 89
imp 23921 13930
imp 23798 23922
imp 23846 104
imp 11134 23924
all 23925
spec 1541 795 3729
spec 23926 274 23927
spec 23923 5 23928
mp 23910 23929 3729
mp 1284 23930 3729
subst 5601 274 5 23931 5603
* 70 795
= 23933 112
= 1197 1613
imp 23935 89
all 23936
imp 23937 89
+ 1618 591
= 17 23939
imp 23940 89
all 23941
imp 23942 89
imp 23943 89
imp 23938 23944
imp 23945 89
imp 23946 89
imp 1610 23947
imp 23948 89
imp 23949 89
imp 254 23950
imp 23951 89
imp 23952 89
all 23953
imp 23954 89
imp 23955 89
all 23956
imp 23957 89
= 10685 1578
imp 23959 89
all 23960
imp 23961 89
+ 1583 762
= 17 23963
imp 23964 89
all 23965
imp 23966 89
imp 23967 89
imp 23962 23968
imp 23969 89
imp 23970 89
imp 1575 23971
imp 23972 89
imp 23973 89
imp 254 23974
imp 23975 89
imp 23976 89
all 23977
imp 23978 89
imp 23979 89
all 23980
imp 23981 89
imp 17052 11599
imp 23982 23983
imp 17009 104
imp 1284 23985
all 23986
spec 1541 591 3729
spec 23987 127 23988
spec 23984 1 23989
mp 23958 23990 3729
= 634 2863
imp 23992 89
all 23993
imp 23994 89
+ 2868 127
= 17 23996
imp 23997 89
all 23998
imp 23999 89
imp 24000 89
imp 23995 24001
imp 24002 89
imp 24003 89
imp 15152 24004
imp 24005 89
imp 24006 89
imp 254 24007
imp 24008 89
imp 24009 89
all 24010
imp 24011 89
imp 24012 89
all 24013
imp 24014 89
= 1209 7228
= 7759 16084
= 127 762
imp 24017 24018
= 4610 13
= 274 5
imp 24020 24021
all 24022
spec 46 112 3729
spec 24023 591 24024
spec 24019 795 24025
= 6533 1
= 1 7265
refl 7228
law 24029
subst 24028 7228 994 3729 24030
subst 24027 994 7228 24031 3729
mp 24016 24026 24032
subst 24015 112 591 24033 3729
mp 15189 23991 24034
subst 9430 127 1 24035 9432
subst 23934 1 127 24036 3729
subst 23886 5 274 23932 24037
subst 23773 17 584 23884 24038
intro 24039
mp 1286 3729 3729
intro 24041
intro 24042
mp 1288 3729 24043
intro 24044
dne 24045
mp 1286 24040 24046
intro 24047
mp 1099 3729 3729
intro 24049
intro 24050
mp 1288 3729 24051
intro 24052
dne 24053
mp 1099 24048 24054
intro 24055
mp 1289 3729 3729
intro 24057
intro 24058
mp 1291 3729 24059
intro 24060
dne 24061
mp 1289 24056 24062
intro 24063
mp 1284 3729 3729
intro 24065
intro 24066
mp 1291 3729 24067
intro 24068
dne 24069
mp 1284 24064 24070
intro 24071
mp 1292 3729 3729
intro 24073
intro 24074
mp 1294 3729 24075
intro 24076
dne 24077
mp 1292 24072 24078
intro 24079
mp 1247 3729 3729
intro 24081
intro 24082
mp 1294 3729 24083
intro 24084
dne 24085
mp 1247 24080 24086
intro 24087
mp 1295 3729 3729
intro 24089
intro 24090
mp 1297 3729 24091
intro 24092
dne 24093
mp 1295 24088 24094
intro 24095
mp 1210 3729 3729
intro 24097
intro 24098
mp 1297 3729 24099
intro 24100
dne 24101
mp 1210 24096 24102
intro 24103
mp 1298 24104 3729
mp 23771 3729 24105
intro 24106
gen 24107
mp 1300 3729 24108
intro 24109
dne 24110
mp 23769 3729 24111
intro 24112
gen 24113
mp 1303 3729 24114
intro 24115
dne 24116
mp 23767 3729 24117
intro 24118
gen 24119
mp 1306 3729 24120
intro 24121
dne 24122
mp 23766 3729 24123
intro 24124
gen 24125
mp 1309 23765 24126
intro 24127
dne 24128
intro 24129
intro 24130
intro 24131
intro 24132
intro 24133
gen 24134
gen 24135
gen 24136
gen 24137
gen 24138
gen 24139
gen 24140
mp 1554 23755 24141
intro 24142
imp 20715 13147
imp 24144 89
imp 24145 89
imp 254 24146
imp 24147 89
imp 24148 89
all 24149
imp 24150 89
imp 24151 89
all 24152
imp 24153 89
imp 20726 104
imp 24154 24155
all 24156
all 24157
imp 1541 24158
all 24159
imp 1441 104
imp 1382 24161
all 24162
all 24163
ind 1541
spec 1443 5 3729
mp 1382 24166 3729
subst 7490 51 1 20707 24167
intro 24168
intro 24169
gen 24170
gen 24171
mp 24164 24165 24172
= 17 378
imp 24174 89
imp 1099 24175
imp 24176 89
imp 24177 89
all 24178
imp 5885 924
all 24180
all 24181
imp 24182 7922
imp 24183 89
imp 24184 89
imp 254 24185
imp 24186 89
imp 24187 89
all 24188
imp 24189 89
imp 24190 89
all 24191
imp 24192 89
= 5 643
imp 24194 89
imp 13818 24195
imp 24196 89
imp 24197 89
all 24198
imp 24199 89
imp 24193 24200
spec 1512 17 3729
spec 24201 5 24202
mp 24154 24203 3729
= 17 643
imp 24205 89
imp 13818 24206
imp 24207 89
imp 24208 89
all 24209
imp 24182 12982
imp 24211 89
imp 24212 89
imp 254 24213
imp 24214 89
imp 24215 89
all 24216
imp 24217 89
imp 24218 89
all 24219
imp 24220 89
imp 11325 8210
imp 24222 89
imp 24223 89
imp 254 24224
imp 24225 89
imp 24226 89
all 24227
imp 24228 89
imp 24229 89
all 24230
imp 24231 89
= 5 20883
imp 24233 89
imp 15772 24234
imp 24235 89
imp 24236 89
all 24237
imp 24238 89
imp 24232 24239
spec 1512 112 3729
spec 24240 5 24241
mp 24221 24242 3729
= 13324 1
mp 24205 3729 3729
intro 24245
intro 24246
mp 24207 3729 24247
intro 24248
dne 24249
subst 9820 17 643 24250 10204
= 13324 20883
imp 15772 7490
imp 1030 24253
imp 16512 104
imp 1920 24255
all 24256
spec 24257 5 3729
spec 24254 1 24258
= 112 640
imp 24260 89
imp 1065 24261
mp 1065 3729 3729
intro 24263
intro 24264
mp 24262 3729 24265
intro 24266
dne 24267
mp 1065 24259 24268
mp 13818 3729 3729
intro 24270
intro 24271
mp 24207 3729 24272
intro 24273
dne 24274
mp 13818 24269 24275
refl 640
law 24277
subst 24252 5 1 24276 24278
subst 24244 643 17 24251 24279
mp 24260 3729 3729
intro 24281
intro 24282
mp 24262 3729 24283
intro 24284
dne 24285
subst 12755 640 17 24280 24286
mp 13238 3729 24287
intro 24288
gen 24289
mp 24210 24243 24290
intro 24291
dne 24292
mp 37 3729 24293
intro 24294
gen 24295
mp 24179 24204 24296
intro 24297
dne 24298
intro 24299
intro 24300
gen 24301
gen 24302
intro 24303
gen 24304
mp 24160 24173 24305
mp 1542 24143 24306
intro 24307
imp 24179 89
= 112 643
imp 24310 89
imp 13818 24311
imp 24312 89
imp 24313 89
all 24314
imp 24315 89
= 127 20883
imp 24317 89
imp 15772 24318
imp 24319 89
imp 24320 89
all 24321
imp 24322 89
spec 24321 1 3729
= 584 916
imp 24325 89
all 24326
imp 24327 89
imp 24328 89
imp 915 24329
imp 24330 89
imp 13376 24331
imp 1069 24332
all 24333
all 24334
imp 24335 13400
imp 24336 89
imp 24337 89
imp 13369 24338
imp 24339 89
imp 24340 89
all 24341
imp 24342 89
spec 13816 17 3729
= 911 13424
imp 24345 89
all 24346
imp 24347 89
+ 13429 909
= 274 24349
imp 24350 89
all 24351
imp 24352 89
imp 24353 89
imp 24348 24354
imp 24355 89
imp 819 24356
imp 1472 24357
all 24358
all 24359
imp 24360 13339
imp 24361 89
imp 24362 89
imp 13422 24363
imp 24364 89
spec 24341 5 3729
+ 2863 1
= 24367 13463
imp 24368 89
all 24369
imp 24370 89
+ 13468 2471
= 584 24372
imp 24373 89
all 24374
imp 24375 89
imp 24376 89
imp 24371 24377
imp 24378 89
imp 13461 24379
imp 8420 24380
= 911 13480
imp 24382 89
all 24383
imp 24384 89
+ 13485 909
= 591 24386
imp 24387 89
all 24388
imp 24389 89
imp 24390 89
imp 24385 24391
imp 24392 89
imp 600 24393
imp 5924 24394
all 24395
spec 24396 5 3729
spec 24381 1 24397
mp 2781 24398 13513
mp 819 24399 3729
intro 24400
intro 24401
gen 24402
gen 24403
mp 24360 3729 24404
mp 13338 24405 3729
intro 24406
mp 24362 13448 24407
intro 24408
mp 24365 24366 24409
intro 24410
mp 24343 24344 24411
intro 24412
mp 13818 3729 24413
+ 1477 1
= 24415 13531
imp 24416 89
all 24417
imp 24418 89
+ 13536 1476
= 112 24420
imp 24421 89
all 24422
imp 24423 89
imp 24424 89
imp 24419 24425
imp 24426 89
spec 13585 643 13654
mp 13556 24428 3729
+ 1074 1
= 24430 13558
imp 24431 89
all 24432
imp 24433 89
+ 13563 1073
= 127 24435
imp 24436 89
all 24437
imp 24438 89
imp 24439 89
imp 24434 24440
imp 24441 89
imp 13679 24442
imp 13664 24443
imp 2781 24357
all 24445
spec 24446 127 3729
spec 24444 1 24447
mp 13660 24448 13698
mp 13338 24449 3729
mp 24427 24429 24450
mp 24310 24414 24451
intro 24452
mp 24313 24324 24453
intro 24454
mp 24323 3729 24455
intro 24456
gen 24457
mp 13340 13354 24458
intro 24459
dne 24460
intro 24461
mp 1458 3729 13715
intro 24463
dne 24464
mp 1456 24462 24465
intro 24466
mp 955 3729 3729
intro 24468
intro 24469
mp 1458 3729 24470
intro 24471
dne 24472
mp 955 24467 24473
intro 24474
mp 1459 3729 3729
intro 24476
intro 24477
mp 1461 3729 24478
intro 24479
dne 24480
mp 1459 24475 24481
intro 24482
mp 1461 3729 13739
intro 24484
dne 24485
mp 254 24483 24486
intro 24487
mp 1462 24488 3729
mp 24316 3729 24489
intro 24490
gen 24491
mp 1464 3729 24492
intro 24493
dne 24494
mp 24309 3729 24495
intro 24496
gen 24497
mp 1467 3729 24498
intro 24499
dne 24500
intro 24501
gen 24502
gen 24503
mp 1513 24308 24504
intro 24505
mp 1431 3729 18151
intro 24507
dne 24508
mp 1429 18148 24509
intro 24510
mp 927 3729 3729
intro 24512
intro 24513
mp 1431 3729 24514
intro 24515
dne 24516
mp 927 24511 24517
intro 24518
mp 1432 3729 3729
intro 24520
intro 24521
mp 1434 3729 24522
intro 24523
dne 24524
mp 1432 24519 24525
intro 24526
mp 1434 3729 13739
intro 24528
dne 24529
mp 254 24527 24530
intro 24531
mp 1435 24532 3729
mp 18067 3729 24533
intro 24534
gen 24535
mp 1437 3729 24536
intro 24537
dne 24538
mp 18066 3729 24539
intro 24540
gen 24541
mp 1440 3729 24542
intro 24543
dne 24544
intro 24545
gen 24546
mp 1444 24506 24547
intro 24548
imp 204 89
spec 631 1 3729
spec 630 5 24551
mp 24550 24552 3729
mp 186 3729 24553
intro 24554
dne 24555
intro 24556
gen 24557
gen 24558
mp 1417 24549 24559
intro 24560
* 55 51
= 24562 1
+ 0 5
= 24564 5
+ 0 17
= 24566 17
= 24562 5
imp 18226 1331
imp 1170 1391
imp 24570 89
imp 24571 89
imp 18228 24572
imp 24573 89
imp 24574 89
all 24575
imp 24576 89
imp 24577 89
all 24578
imp 24579 89
imp 24580 89
all 24581
imp 24582 89
imp 24583 89
all 24584
imp 24585 89
imp 3751 24586
imp 24587 89
imp 24569 24588
imp 24589 89
imp 24568 24590
imp 1502 24591
imp 938 24592
imp 1537 24593
imp 24567 24594
= 1333 112
imp 2361 1331
imp 1896 1391
imp 24598 89
imp 24599 89
imp 2367 24600
imp 24601 89
imp 24602 89
all 24603
imp 24604 89
imp 24605 89
all 24606
imp 24607 89
imp 24608 89
all 24609
imp 24610 89
imp 24611 89
all 24612
imp 24613 89
imp 2366 24614
imp 24615 89
imp 24597 24616
imp 24617 89
imp 1384 24618
imp 1099 24619
imp 1382 24620
imp 18876 24621
imp 24596 24622
all 24623
+ 0 127
= 24625 127
imp 11357 1331
imp 1603 1391
imp 24628 89
imp 24629 89
imp 11363 24630
imp 24631 89
imp 24632 89
all 24633
imp 24634 89
imp 24635 89
all 24636
imp 24637 89
imp 24638 89
all 24639
imp 24640 89
imp 24641 89
all 24642
imp 24643 89
imp 11362 24644
imp 24645 89
imp 24627 24646
imp 24647 89
imp 1384 24648
imp 13818 24649
imp 1382 24650
imp 1358 24651
imp 24626 24652
all 24653
all 24654
imp 11412 1331
imp 2292 1391
imp 24657 89
imp 24658 89
imp 11418 24659
imp 24660 89
imp 24661 89
all 24662
imp 24663 89
imp 24664 89
all 24665
imp 24666 89
imp 24667 89
all 24668
imp 24669 89
imp 24670 89
all 24671
imp 24672 89
imp 11417 24673
imp 24674 89
imp 24656 24675
imp 24676 89
imp 1384 24677
imp 1099 24678
imp 1382 24679
imp 1030 24680
imp 18201 24681
all 24682
all 24683
all 24684
imp 18272 1202
imp 1382 1290
imp 24687 89
imp 24688 89
imp 1247 24689
imp 24690 89
imp 24691 89
imp 18278 24692
imp 24693 89
imp 24694 89
all 24695
imp 24696 89
imp 24697 89
all 24698
imp 24699 89
imp 24700 89
all 24701
imp 24702 89
imp 24703 89
all 24704
imp 24705 89
imp 18277 24706
imp 24707 89
imp 24686 24708
imp 24709 89
imp 1196 24710
imp 1099 24711
imp 1382 24712
imp 1170 24713
imp 18228 24714
all 24715
all 24716
all 24717
all 24718
spec 20387 0 20388
spec 24719 51 24720
spec 24685 5 24721
spec 24655 1 24722
spec 24624 51 24723
spec 24595 1 24724
spec 3 5 3729
mp 24565 24725 24726
mp 952 24727 3729
mp 938 24728 3729
mp 952 24729 3729
* 240 51
= 24731 1
= 24731 52
refl 24562
law 24734
subst 24733 55 1 4192 24735
subst 24732 52 1 14865 24736
mp 24563 24730 24737
mp 18222 3729 24738
intro 24739
gen 24740
mp 987 18796 24741
intro 24742
dne 24743
gen 24744
mp 1413 24561 24745
intro 24746
spec 181 584 3729
= 10685 5
imp 24749 89
all 24750
imp 24751 89
imp 11591 24752
imp 11020 24753
imp 108 14738
imp 13900 24755
all 24756
spec 125 861 3729
spec 24757 274 24758
spec 24754 584 24759
mp 1201 24760 3729
mp 1208 24761 23764
mp 20316 24748 24762
intro 24763
dne 24764
intro 24765
mp 1203 3729 24766
= 3047 795
imp 16512 5191
imp 24769 89
imp 24770 89
imp 2316 24771
imp 24772 89
imp 24773 89
imp 2292 24774
imp 24775 89
imp 24776 89
imp 24768 24777
imp 24778 89
imp 24779 89
all 24780
imp 24781 89
imp 24782 89
all 24783
imp 24784 89
imp 24785 89
all 24786
imp 24787 89
spec 1308 112 3729
= 7236 762
= 1197 1578
imp 24791 89
all 24792
imp 24793 89
+ 1583 591
= 17 24795
imp 24796 89
all 24797
imp 24798 89
imp 24799 89
imp 24794 24800
imp 24801 89
imp 24802 89
imp 1575 24803
imp 24804 89
imp 24805 89
imp 254 24806
imp 24807 89
imp 24808 89
all 24809
imp 24810 89
imp 24811 89
all 24812
imp 24813 89
imp 21661 89
imp 15772 24815
imp 24816 89
imp 24817 89
imp 1638 24818
imp 24819 89
imp 24820 89
imp 24814 24821
imp 24822 89
imp 24823 89
imp 24790 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
imp 24829 89
all 24830
imp 24831 89
spec 24786 17 3729
imp 21653 89
imp 13818 24834
imp 24835 89
imp 24836 89
imp 1170 24837
imp 24838 89
imp 24839 89
imp 14000 24840
imp 24841 89
imp 24842 89
imp 14307 24843
imp 24844 89
imp 24845 89
all 24846
imp 24847 89
spec 24830 5 3729
spec 24846 1 3729
mp 1134 3729 3729
mp 1170 3729 3729
mp 1196 24049 3729
intro 24853
mp 1717 18765 24854
intro 24855
mp 1834 24852 24856
intro 24857
mp 1837 24851 24858
intro 24859
mp 1840 24850 24860
intro 24861
mp 24848 24849 24862
intro 24863
mp 24832 24833 24864
intro 24865
mp 24788 24789 24866
intro 24867
intro 24868
mp 1311 24767 24869
intro 24870
intro 24871
intro 24872
intro 24873
intro 24874
intro 24875
gen 24876
gen 24877
gen 24878
gen 24879
gen 24880
gen 24881
gen 24882
mp 1326 24747 24883
intro 24884
mp 991 3729 18052
spec 181 5 3729
imp 108 3500
imp 1831 24888
spec 5664 1 5666
spec 24889 5 24890
mp 186 24891 3729
mp 204 24892 3729
mp 20169 24887 24893
intro 24894
dne 24895
intro 24896
mp 1126 24886 24897
intro 24898
intro 24899
gen 24900
gen 24901
mp 1132 24885 24902
intro 24903
imp 1468 89
all 24905
imp 24906 89
imp 988 24907
all 24908
imp 1441 89
all 24910
imp 24911 89
ind 988
spec 24910 51 3729
mp 938 24914 3729
intro 24915
mp 24912 24913 24916
imp 20726 89
all 24918
imp 24919 89
spec 24918 58 3729
s 7524
+ 24922 1
= 24923 2786
imp 24924 89
all 24925
imp 24926 89
+ 2791 7524
= 17 24928
imp 24929 89
all 24930
imp 24931 89
imp 24932 89
imp 24927 24933
imp 24934 89
imp 24935 89
imp 20715 24936
imp 24937 89
imp 24938 89
imp 254 24939
imp 24940 89
imp 24941 89
all 24942
imp 24943 89
imp 24944 89
all 24945
imp 24946 89
imp 1502 24947
spec 984 5 3729
spec 24948 1 24949
mp 952 24950 3729
mp 982 24921 24951
intro 24952
mp 24920 3729 24953
intro 24954
gen 24955
mp 987 3729 24956
intro 24957
dne 24958
intro 24959
gen 24960
mp 24909 24917 24961
mp 989 24904 24962
intro 24963
* 635 127
s 24965
+ 24966 1
= 24967 2786
imp 24968 89
all 24969
imp 24970 89
+ 2791 24965
= 17 24972
imp 24973 89
all 24974
imp 24975 89
imp 24976 89
imp 24971 24977
imp 24978 89
imp 24979 89
imp 20715 24980
imp 24981 89
imp 24982 89
imp 254 24983
imp 24984 89
imp 24985 89
all 24986
imp 24987 89
imp 24988 89
all 24989
imp 24990 89
* 861 274
s 24992
+ 24993 1
= 24994 5891
imp 24995 89
all 24996
imp 24997 89
+ 5896 24992
= 17 24999
imp 25000 89
all 25001
imp 25002 89
imp 25003 89
imp 24998 25004
imp 25005 89
imp 25006 89
imp 24182 25007
imp 25008 89
imp 25009 89
imp 254 25010
imp 25011 89
imp 25012 89
all 25013
imp 25014 89
imp 25015 89
all 25016
imp 25017 89
= 7 453
imp 25019 89
all 25020
imp 25021 89
* 1 453
+ 25023 5
= 584 25024
imp 25025 89
all 25026
imp 25027 89
imp 25028 89
imp 25022 25029
imp 25030 89
imp 25031 273
imp 5885 25032
all 25033
all 25034
imp 25035 89
imp 25006 25036
imp 25037 89
imp 25038 89
all 25039
imp 25040 89
imp 25041 89
all 25042
imp 600 273
imp 5924 25044
all 25045
all 25046
imp 25047 89
imp 8209 25048
imp 25049 89
imp 25050 89
all 25051
imp 25052 89
imp 25053 89
all 25054
imp 25055 89
* 373 17
= 795 764
imp 25058 89
all 25059
imp 25060 89
imp 25061 89
imp 761 25062
imp 25063 89
imp 25064 273
imp 755 25065
all 25066
all 25067
imp 25068 89
imp 751 25069
imp 25070 89
imp 25071 89
all 25072
imp 25073 89
imp 25074 89
all 25075
imp 25076 89
all 25077
all 25078
spec 787 5 3729
spec 25079 1 25080
spec 785 373 25081
spec 25056 25057 25082
* 1038 584
s 25084
+ 25085 1
= 25086 5933
imp 25087 89
all 25088
imp 25089 89
+ 5938 25084
= 17 25091
imp 25092 89
all 25093
imp 25094 89
imp 25095 89
imp 25090 25096
imp 25097 89
imp 25098 89
imp 11325 25099
imp 25100 89
imp 25101 89
imp 254 25102
imp 25103 89
imp 25104 89
all 25105
imp 25106 89
imp 25107 89
all 25108
imp 25109 89
* 1003 591
s 25111
+ 25112 1
= 25113 5163
imp 25114 89
all 25115
imp 25116 89
+ 5168 25111
= 17 25118
imp 25119 89
all 25120
imp 25121 89
imp 25122 89
imp 25117 25123
imp 25124 89
imp 25125 89
imp 5160 25126
imp 25127 89
imp 25128 89
imp 254 25129
imp 25130 89
imp 25131 89
all 25132
imp 25133 89
imp 25134 89
all 25135
imp 25136 89
= 112 247
imp 25138 89
all 25139
imp 25140 89
imp 25141 89
imp 245 25142
imp 25143 89
= 274 916
imp 25145 89
all 25146
imp 25147 89
imp 25148 89
imp 915 25149
imp 25150 89
imp 13347 25151
imp 5924 25152
all 25153
all 25154
= 112 25091
imp 25156 89
all 25157
imp 25158 89
imp 25159 89
imp 25090 25160
imp 25161 89
imp 25162 89
imp 25155 25163
imp 25164 89
imp 25165 89
imp 25144 25166
imp 25167 89
imp 25168 89
all 25169
imp 25170 89
spec 25135 5 3729
spec 25169 1 3729
= 239 5681
imp 25174 89
all 25175
imp 25176 89
+ 18098 51
= 127 25178
imp 25179 89
all 25180
imp 25181 89
imp 25182 89
imp 25177 25183
imp 25184 89
= 231 861
imp 25186 89
all 25187
imp 25188 89
= 231 1038
imp 25190 89
all 25191
imp 25192 89
= 7 5757
imp 25194 89
all 25195
imp 25196 89
* 1 5757
+ 25198 5
= 274 25199
imp 25200 89
all 25201
imp 25202 89
imp 25203 89
imp 25197 25204
imp 25205 89
imp 25206 18091
imp 25193 25207
spec 25034 0 3729
spec 25208 51 25209
spec 314 274 3729
mp 25189 25210 25211
mp 25185 25212 3729
mp 254 3729 25213
= 5 591
imp 25215 89
* 278 274
s 25217
= 911 25218
imp 25219 89
all 25220
imp 25221 89
* 1 25218
+ 25223 909
= 584 25224
imp 25225 89
all 25226
imp 25227 89
imp 25228 89
imp 25222 25229
imp 25230 89
= 5142 1003
imp 25232 89
all 25233
imp 25234 89
= 5220 1143
imp 25236 89
all 25237
imp 25238 89
* 5219 584
s 25240
= 7 25241
imp 25242 89
all 25243
imp 25244 89
* 1 25241
+ 25246 5
= 591 25247
imp 25248 89
all 25249
imp 25250 89
imp 25251 89
imp 25245 25252
imp 25253 89
* 5219 127
s 25255
= 7 25256
imp 25257 89
all 25258
imp 25259 89
* 1 25256
+ 25261 5
= 274 25262
imp 25263 89
all 25264
imp 25265 89
imp 25266 89
imp 25260 25267
imp 25268 89
imp 25254 25269
imp 25239 25270
imp 771 25031
imp 5157 25272
all 25273
spec 25274 6 3729
spec 25271 58 25275
= 5220 6
imp 25277 89
all 25278
imp 25279 89
imp 3500 25280
spec 175 6 3729
spec 25281 591 25282
mp 1069 25283 3729
mp 25235 25276 25284
= 737 795
imp 25286 89
all 25287
imp 25288 89
* 373 584
s 25290
= 7 25291
imp 25292 89
all 25293
imp 25294 89
* 1 25291
+ 25296 5
= 591 25297
imp 25298 89
all 25299
imp 25300 89
imp 25301 89
imp 25295 25302
imp 25303 89
= 24367 25241
imp 25305 89
all 25306
imp 25307 89
+ 25246 2471
= 591 25309
imp 25310 89
all 25311
imp 25312 89
imp 25313 89
imp 25308 25314
imp 25315 89
imp 25304 25316
imp 25289 25317
* 278 591
s 25319
= 911 25320
imp 25321 89
all 25322
imp 25323 89
* 1 25320
+ 25325 909
= 762 25326
imp 25327 89
all 25328
imp 25329 89
imp 25330 89
imp 25324 25331
imp 25332 89
imp 771 25333
imp 998 25334
all 25335
spec 25336 5 3729
spec 25318 1 25337
mp 1069 25338 3729
all 25274
imp 2017 805
all 25341
all 25342
= 737 1143
imp 25344 89
all 25345
imp 25346 89
imp 696 25304
imp 25347 25348
imp 25343 25349
* 168 795
s 25351
= 7 25352
imp 25353 89
all 25354
imp 25355 89
* 1 25352
+ 25357 5
= 994 25358
imp 25359 89
all 25360
imp 25361 89
imp 25362 89
imp 25356 25363
imp 25364 89
imp 25365 771
imp 1683 25366
all 25367
all 25368
imp 25031 771
imp 5157 25370
imp 25369 25371
all 25372
* 168 994
s 25374
= 7 25375
imp 25376 89
all 25377
imp 25378 89
* 1 25375
+ 25380 5
= 1135 25381
imp 25382 89
all 25383
imp 25384 89
imp 25385 89
imp 25379 25386
imp 25387 89
imp 25388 804
imp 583 25389
all 25390
all 25391
imp 600 804
imp 812 25393
imp 25392 25394
all 25395
all 25396
* 168 1135
s 25398
= 7 25399
imp 25400 89
all 25401
imp 25402 89
* 1 25399
+ 25404 5
= 1256 25405
imp 25406 89
all 25407
imp 25408 89
imp 25409 89
imp 25403 25410
imp 25411 89
= 994 593
imp 25413 89
all 25414
imp 25415 89
imp 25416 89
imp 590 25417
imp 25418 89
imp 25412 25419
imp 583 25420
all 25421
all 25422
= 762 715
imp 25424 89
all 25425
imp 25426 89
imp 25427 89
imp 713 25428
imp 25429 89
imp 25430 25365
imp 812 25431
imp 25423 25432
all 25433
all 25434
all 25435
* 168 1256
s 25437
= 7 25438
imp 25439 89
all 25440
imp 25441 89
* 1 25438
+ 25443 5
= 1219 25444
imp 25445 89
all 25446
imp 25447 89
imp 25448 89
imp 25442 25449
imp 25450 89
imp 25451 600
imp 583 25452
all 25453
all 25454
imp 819 25388
imp 812 25456
imp 25455 25457
all 25458
all 25459
all 25460
all 25461
= 1248 797
imp 25463 89
all 25464
imp 25465 89
imp 25466 89
imp 794 25467
imp 25468 89
imp 25469 600
imp 583 25470
all 25471
all 25472
= 1256 593
imp 25474 89
all 25475
imp 25476 89
imp 25477 89
imp 590 25478
imp 25479 89
imp 819 25480
imp 812 25481
imp 25473 25482
all 25483
all 25484
all 25485
all 25486
all 25487
spec 828 274 3729
spec 25488 127 25489
spec 25462 112 25490
spec 25436 17 25491
spec 25397 1038 25492
spec 25373 5 25493
spec 25350 1 25494
mp 25340 25495 3729
mp 5885 25496 3729
mp 273 25497 3729
mp 25031 25339 25498
mp 25231 25285 25499
intro 25500
imp 7490 89
imp 25502 3500
imp 121 25503
spec 210 5 3729
spec 25504 591 25505
= 737 6
imp 25507 89
all 25508
imp 25509 89
imp 25510 121
spec 342 5 3729
spec 25511 591 25512
mp 5885 25513 3729
mp 11546 25506 25514
mp 25216 25515 3729
mp 1069 25501 25516
mp 923 3729 25517
intro 25518
* 6 17
s 25520
+ 25521 1
s 6
* 25523 127
s 25524
= 25522 25525
imp 25526 89
all 25527
imp 25528 89
* 1 25525
+ 25530 25520
= 274 25531
imp 25532 89
all 25533
imp 25534 89
imp 25535 89
imp 25529 25536
imp 25537 89
subst 4561 5 591 3729 4563
+ 1145 1
* 2021 127
s 25541
= 25540 25542
imp 25543 89
all 25544
imp 25545 89
* 1 25542
+ 25547 1144
= 274 25548
imp 25549 89
all 25550
imp 25551 89
imp 25552 89
imp 25546 25553
imp 25554 89
= 7 20887
imp 25556 89
all 25557
imp 25558 89
* 1 20887
+ 25560 5
= 127 25561
imp 25562 89
all 25563
imp 25564 89
imp 25565 89
imp 25559 25566
imp 25567 89
= 1197 20887
imp 25569 89
all 25570
imp 25571 89
+ 25560 591
= 127 25573
imp 25574 89
all 25575
imp 25576 89
imp 25577 89
imp 25572 25578
imp 25579 89
= 10685 20913
imp 25581 89
all 25582
imp 25583 89
* 1 20913
+ 25585 762
= 274 25586
imp 25587 89
all 25588
imp 25589 89
imp 25590 89
imp 25584 25591
imp 25592 89
= 7 20913
imp 25594 89
all 25595
imp 25596 89
+ 25585 5
= 274 25598
imp 25599 89
all 25600
imp 25601 89
imp 25602 89
imp 25597 25603
imp 25604 89
imp 25605 23847
imp 25593 25606
= 169 16279
imp 25608 89
all 25609
imp 25610 89
* 1 16279
+ 25612 17
= 584 25613
imp 25614 89
all 25615
imp 25616 89
imp 25617 89
imp 25611 25618
imp 25619 89
= 7 16279
imp 25621 89
all 25622
imp 25623 89
+ 25612 5
= 584 25625
imp 25626 89
all 25627
imp 25628 89
imp 25629 89
imp 25624 25630
imp 25631 89
imp 25632 104
imp 25620 25633
all 25634
= 169 25291
imp 25636 89
all 25637
imp 25638 89
+ 25296 17
= 591 25640
imp 25641 89
all 25642
imp 25643 89
imp 25644 89
imp 25639 25645
imp 25646 89
imp 25304 104
imp 25647 25648
all 25649
all 25650
= 762 534
imp 25652 89
all 25653
imp 25654 89
imp 25655 89
imp 532 25656
imp 25657 89
= 762 689
imp 25659 89
all 25660
imp 25661 89
imp 25662 89
imp 688 25663
imp 25664 89
imp 25665 104
imp 25658 25666
all 25667
all 25668
all 25669
spec 702 112 3729
spec 25670 17 25671
spec 25651 591 25672
spec 25635 584 25673
spec 25607 1 25674
* 1003 274
s 25676
= 1197 25677
imp 25678 89
all 25679
imp 25680 89
* 1 25677
+ 25682 591
= 584 25683
imp 25684 89
all 25685
imp 25686 89
imp 25687 89
imp 25681 25688
imp 25689 89
= 10685 1003
imp 25691 89
all 25692
imp 25693 89
= 11064 1143
imp 25695 89
all 25696
imp 25697 89
* 1143 584
s 25699
= 7 25700
imp 25701 89
all 25702
imp 25703 89
* 1 25700
+ 25705 5
= 591 25706
imp 25707 89
all 25708
imp 25709 89
imp 25710 89
imp 25704 25711
imp 25712 89
imp 25713 25605
imp 25698 25714
spec 25274 591 3729
spec 25715 584 25716
spec 92 1038 3729
mp 25694 25717 25718
mp 25690 25719 3729
mp 25580 25675 25720
= 169 497
imp 25722 89
all 25723
imp 25724 89
* 1 497
+ 25726 17
= 274 25727
imp 25728 89
all 25729
imp 25730 89
imp 25731 89
imp 25725 25732
imp 25733 89
subst 25734 5 591 3729 3729
mp 25568 25721 25735
subst 25555 584 1 25736 3729
subst 25538 591 5 25539 25737
mp 923 3729 25738
intro 25739
mp 25216 25519 25740
intro 25741
dne 25742
intro 25743
intro 25744
gen 25745
gen 25746
mp 24182 3729 25747
mp 25006 25748 3729
intro 25749
mp 25009 25214 25750
intro 25751
mp 25012 25173 25752
intro 25753
mp 25171 25172 25754
intro 25755
intro 25756
mp 25035 3729 3729
intro 25758
intro 25759
mp 25037 3729 25760
intro 25761
dne 25762
mp 25035 25757 25763
intro 25764
mp 25006 3729 3729
intro 25766
intro 25767
mp 25037 3729 25768
intro 25769
dne 25770
mp 25006 25765 25771
intro 25772
mp 25038 25773 3729
mp 25137 3729 25774
intro 25775
gen 25776
mp 25040 3729 25777
intro 25778
dne 25779
mp 25110 3729 25780
intro 25781
gen 25782
mp 25043 25083 25783
intro 25784
dne 25785
intro 25786
mp 751 3729 3729
intro 25788
intro 25789
mp 942 3729 25790
intro 25791
dne 25792
mp 751 25787 25793
intro 25794
mp 941 3729 3729
intro 25796
intro 25797
mp 942 3729 25798
intro 25799
dne 25800
mp 941 25795 25801
intro 25802
mp 943 3729 3729
intro 25804
intro 25805
mp 945 3729 25806
intro 25807
dne 25808
mp 943 25803 25809
intro 25810
mp 945 3729 13739
intro 25812
dne 25813
mp 254 25811 25814
intro 25815
mp 946 25816 3729
mp 25018 3729 25817
intro 25818
gen 25819
mp 948 3729 25820
intro 25821
dne 25822
mp 24991 3729 25823
intro 25824
gen 25825
mp 951 3729 25826
intro 25827
dne 25828
intro 25829
gen 25830
gen 25831
mp 985 24964 25832
intro 25833
= 51 247
imp 25835 89
all 25836
imp 25837 89
imp 25838 89
imp 245 25839
imp 25840 89
= 51 266
imp 25842 89
all 25843
imp 25844 89
imp 25845 89
imp 264 25846
imp 25847 89
= 51 916
imp 25849 89
all 25850
imp 25851 89
imp 25852 89
imp 915 25853
imp 25854 89
imp 25848 25855
imp 258 25856
all 25857
all 25858
imp 25841 89
imp 25859 25860
imp 25861 89
imp 25862 89
imp 25841 25863
imp 25864 89
imp 25865 89
all 25866
imp 25867 89
spec 936 51 3729
s 4065
= 239 25870
imp 25871 89
all 25872
imp 25873 89
* 1 25870
+ 25875 51
= 51 25876
imp 25877 89
all 25878
imp 25879 89
imp 25880 89
imp 25874 25881
imp 25882 89
* 168 51
s 25884
= 7 25885
imp 25886 89
all 25887
imp 25888 89
* 1 25885
+ 25890 5
= 51 25891
imp 25892 89
all 25893
imp 25894 89
imp 25895 89
imp 25889 25896
imp 25897 89
* 278 51
s 25899
= 911 25900
imp 25901 89
all 25902
imp 25903 89
* 1 25900
+ 25905 909
= 51 25906
imp 25907 89
all 25908
imp 25909 89
imp 25910 89
imp 25904 25911
imp 25912 89
imp 25898 25913
imp 258 25914
all 25915
all 25916
imp 25883 89
imp 25917 25918
imp 25919 89
imp 25920 89
imp 25883 25921
imp 25922 89
spec 25866 51 3729
+ 238 0
= 25925 25870
spec 25872 0 3729
= 25925 1
= 1 25870
= 25870 1
= 25870 193
refl 25870
law 25932
subst 25931 4065 51 4070 25933
subst 25930 238 3962 4043 25934
subst 25929 25870 3962 25935 25933
= 25925 18034
refl 25925
law 25938
subst 25937 238 3962 4043 25939
subst 25928 4013 3962 4017 25940
subst 25928 3962 25870 25936 25941
mp 25926 25927 25942
intro 25943
mp 25874 3729 25944
* 0 25870
+ 25946 51
= 51 25947
spec 25878 0 3729
= 1 25947
= 25947 1
+ 0 51
spec 3 51 3729
= 25947 7594
= 25946 1
* 0 3962
spec 49 3962 3729
= 25946 48
refl 25946
law 25959
subst 25958 25870 3962 25935 25960
subst 25955 25956 0 25957 25961
refl 25947
law 25963
subst 25954 25946 0 25962 25964
subst 25951 25952 51 25953 25965
subst 25950 25947 51 25966 25964
mp 25948 25949 25967
intro 25968
mp 25880 25945 25969
intro 25970
mp 25883 3729 25971
imp 97 3500
imp 18226 25973
spec 5664 0 5666
spec 25974 5 25975
mp 258 25976 3729
spec 97 5 3729
mp 18200 25977 25978
mp 20169 24887 25979
intro 25980
dne 25981
intro 25982
intro 25983
gen 25984
gen 25985
mp 25917 3729 25986
mp 25883 25987 25971
intro 25988
mp 25920 25972 25989
intro 25990
mp 25923 25924 25991
intro 25992
mp 25868 25869 25993
intro 25994
mp 938 25834 25995
intro 25996
imp 2718 89
all 25998
imp 25999 89
imp 906 26000
all 26001
imp 2435 89
all 26003
imp 26004 89
ind 906
spec 26003 51 3729
mp 309 26007 4220
intro 26008
mp 26005 26006 26009
imp 2811 89
all 26011
imp 26012 89
spec 26011 7756 3729
s 5642
+ 26015 1
= 26016 2786
imp 26017 89
all 26018
imp 26019 89
+ 2791 5642
= 17 26021
imp 26022 89
all 26023
imp 26024 89
imp 26025 89
imp 26020 26026
imp 26027 89
imp 26028 89
imp 2784 26029
imp 26030 89
imp 26031 89
imp 254 26032
imp 26033 89
imp 26034 89
all 26035
imp 26036 89
imp 26037 89
all 26038
imp 26039 89
imp 2748 26040
= 13067 874
imp 26042 89
all 26043
imp 26044 89
+ 879 12837
= 17 26046
imp 26047 89
all 26048
imp 26049 89
imp 26050 89
imp 26045 26051
imp 26052 89
imp 26053 89
imp 4416 26054
imp 26055 89
imp 26056 89
imp 254 26057
imp 26058 89
imp 26059 89
all 26060
imp 26061 89
imp 26062 89
all 26063
imp 26064 89
imp 3046 26065
all 26066
spec 902 17 3729
spec 26067 5 26068
spec 26041 1 26069
mp 860 26070 3729
mp 899 26014 26071
intro 26072
mp 26013 3729 26073
intro 26074
gen 26075
mp 905 3729 26076
intro 26077
dne 26078
intro 26079
gen 26080
mp 26002 26010 26081
gen 26082
mp 908 25997 26083
intro 26084
s 15858
+ 26086 1
= 26087 5891
imp 26088 89
all 26089
imp 26090 89
+ 5896 15858
= 17 26092
imp 26093 89
all 26094
imp 26095 89
imp 26096 89
imp 26091 26097
imp 26098 89
imp 26099 89
imp 5888 26100
imp 26101 89
imp 26102 89
imp 254 26103
imp 26104 89
imp 26105 89
all 26106
imp 26107 89
imp 26108 89
all 26109
imp 26110 89
imp 26099 25036
imp 26112 89
imp 26113 89
all 26114
imp 26115 89
imp 26116 89
all 26117
spec 25056 4599 25082
s 15867
+ 26120 1
= 26121 5933
imp 26122 89
all 26123
imp 26124 89
+ 5938 15867
= 17 26126
imp 26127 89
all 26128
imp 26129 89
imp 26130 89
imp 26125 26131
imp 26132 89
imp 26133 89
imp 5927 26134
imp 26135 89
imp 26136 89
imp 254 26137
imp 26138 89
imp 26139 89
all 26140
imp 26141 89
imp 26142 89
all 26143
imp 26144 89
s 17621
+ 26146 1
= 26147 5163
imp 26148 89
all 26149
imp 26150 89
+ 5168 17621
= 17 26152
imp 26153 89
all 26154
imp 26155 89
imp 26156 89
imp 26151 26157
imp 26158 89
imp 26159 89
imp 5983 26160
imp 26161 89
imp 26162 89
imp 254 26163
imp 26164 89
imp 26165 89
all 26166
imp 26167 89
imp 26168 89
all 26169
imp 26170 89
= 274 4435
imp 26172 89
all 26173
imp 26174 89
imp 26175 89
imp 4434 26176
imp 26177 89
imp 13347 26178
imp 5924 26179
all 26180
all 26181
= 112 26126
imp 26183 89
all 26184
imp 26185 89
imp 26186 89
imp 26125 26187
imp 26188 89
imp 26189 89
imp 26182 26190
imp 26191 89
imp 26192 89
imp 25144 26193
imp 26194 89
imp 26195 89
all 26196
imp 26197 89
spec 26169 5 3729
spec 26196 1 3729
= 3019 25218
imp 26201 89
all 26202
imp 26203 89
+ 25223 3017
= 584 26205
imp 26206 89
all 26207
imp 26208 89
imp 26209 89
imp 26204 26210
imp 26211 89
spec 25271 15904 25275
mp 25235 26213 25284
= 4430 25241
imp 26215 89
all 26216
imp 26217 89
+ 25246 4428
= 591 26219
imp 26220 89
all 26221
imp 26222 89
imp 26223 89
imp 26218 26224
imp 26225 89
imp 25304 26226
imp 25289 26227
= 4516 25320
imp 26229 89
all 26230
imp 26231 89
+ 25325 4514
= 762 26233
imp 26234 89
all 26235
imp 26236 89
imp 26237 89
imp 26232 26238
imp 26239 89
imp 771 26240
imp 998 26241
all 26242
spec 26243 5 3729
spec 26228 1 26244
mp 1069 26245 3729
mp 25031 26246 25498
mp 26212 26214 26247
intro 26248
mp 1069 26249 25516
mp 3031 3729 26250
intro 26251
* 17 994
s 26253
+ 26254 1
= 26255 25525
imp 26256 89
all 26257
imp 26258 89
+ 25530 26253
= 274 26260
imp 26261 89
all 26262
imp 26263 89
imp 26264 89
imp 26259 26265
imp 26266 89
= 4430 25542
imp 26268 89
all 26269
imp 26270 89
+ 25547 4428
= 274 26272
imp 26273 89
all 26274
imp 26275 89
imp 26276 89
imp 26271 26277
imp 26278 89
subst 26279 584 1 25736 3729
subst 26267 591 5 25539 26280
mp 3031 3729 26281
intro 26282
mp 25216 26252 26283
intro 26284
dne 26285
intro 26286
intro 26287
gen 26288
gen 26289
mp 5888 3729 26290
mp 26099 26291 3729
intro 26292
mp 26102 25214 26293
intro 26294
mp 26105 26200 26295
intro 26296
mp 26198 26199 26297
intro 26298
intro 26299
mp 26112 3729 25760
intro 26301
dne 26302
mp 25035 26300 26303
intro 26304
mp 26099 3729 3729
intro 26306
intro 26307
mp 26112 3729 26308
intro 26309
dne 26310
mp 26099 26305 26311
intro 26312
mp 26113 26313 3729
mp 26171 3729 26314
intro 26315
gen 26316
mp 26115 3729 26317
intro 26318
dne 26319
mp 26145 3729 26320
intro 26321
gen 26322
mp 26118 26119 26323
intro 26324
dne 26325
intro 26326
mp 850 3729 25790
intro 26328
dne 26329
mp 751 26327 26330
intro 26331
mp 848 3729 3729
intro 26333
intro 26334
mp 850 3729 26335
intro 26336
dne 26337
mp 848 26332 26338
intro 26339
mp 851 3729 3729
intro 26341
intro 26342
mp 853 3729 26343
intro 26344
dne 26345
mp 851 26340 26346
intro 26347
mp 853 3729 13739
intro 26349
dne 26350
mp 254 26348 26351
intro 26352
mp 854 26353 3729
mp 26111 3729 26354
intro 26355
gen 26356
mp 856 3729 26357
intro 26358
dne 26359
mp 12969 3729 26360
intro 26361
gen 26362
mp 859 3729 26363
intro 26364
dne 26365
intro 26366
gen 26367
gen 26368
gen 26369
mp 903 26085 26370
intro 26371
* 373 591
s 26373
= 7 26374
imp 26375 89
all 26376
imp 26377 89
* 1 26374
+ 26379 5
= 762 26380
imp 26381 89
all 26382
imp 26383 89
imp 26384 89
imp 26378 26385
imp 26386 89
imp 26387 89
all 26388
imp 804 89
all 26390
imp 26391 89
= 994 266
imp 26393 89
all 26394
imp 26395 89
imp 26396 89
imp 264 26397
imp 26398 89
imp 26399 89
all 26400
imp 26401 89
all 26402
spec 410 584 3729
spec 26403 274 26404
spec 26392 5 26405
= 169 26374
imp 26407 89
all 26408
imp 26409 89
+ 26379 17
= 762 26411
imp 26412 89
all 26413
imp 26414 89
imp 26415 89
imp 26410 26416
imp 26417 89
* 633 762
s 26419
= 7 26420
imp 26421 89
all 26422
imp 26423 89
* 1 26420
+ 26425 5
= 795 26426
imp 26427 89
all 26428
imp 26429 89
imp 26430 89
imp 26424 26431
imp 26432 89
* 633 584
s 26434
= 169 26435
imp 26436 89
all 26437
imp 26438 89
* 1 26435
+ 26440 17
= 591 26441
imp 26442 89
all 26443
imp 26444 89
imp 26445 89
imp 26439 26446
imp 26447 89
= 7 26435
imp 26449 89
all 26450
imp 26451 89
+ 26440 5
= 591 26453
imp 26454 89
all 26455
imp 26456 89
imp 26457 89
imp 26452 26458
imp 26459 89
imp 26460 104
imp 26448 26461
* 635 591
s 26463
= 169 26464
imp 26465 89
all 26466
imp 26467 89
* 1 26464
+ 26469 17
= 762 26470
imp 26471 89
all 26472
imp 26473 89
imp 26474 89
imp 26468 26475
imp 26476 89
= 7 26464
imp 26478 89
all 26479
imp 26480 89
+ 26469 5
= 762 26482
imp 26483 89
all 26484
imp 26485 89
imp 26486 89
imp 26481 26487
imp 26488 89
imp 26489 104
imp 26477 26490
all 26491
* 373 762
s 26493
= 169 26494
imp 26495 89
all 26496
imp 26497 89
* 1 26494
+ 26499 17
= 795 26500
imp 26501 89
all 26502
imp 26503 89
imp 26504 89
imp 26498 26505
imp 26506 89
= 7 26494
imp 26508 89
all 26509
imp 26510 89
+ 26499 5
= 795 26512
imp 26513 89
all 26514
imp 26515 89
imp 26516 89
imp 26511 26517
imp 26518 89
imp 26519 104
imp 26507 26520
all 26521
all 26522
= 994 534
imp 26524 89
all 26525
imp 26526 89
imp 26527 89
imp 532 26528
imp 26529 89
= 994 689
imp 26531 89
all 26532
imp 26533 89
imp 26534 89
imp 688 26535
imp 26536 89
imp 26537 104
imp 26530 26538
all 26539
all 26540
all 26541
spec 702 274 3729
spec 26542 127 26543
spec 26523 17 26544
spec 26492 1 26545
spec 26462 5 26546
imp 26433 26460
imp 1677 26548
imp 755 25366
all 26550
spec 26551 17 3729
spec 26549 1 26552
mp 2011 26553 3729
mp 26387 26554 3729
mp 13461 26547 26555
mp 13627 26556 3729
subst 26433 1 5 26557 3729
mp 26418 3729 26558
intro 26559
gen 26560
mp 26389 26406 26561
intro 26562
dne 26563
intro 26564
intro 26565
intro 26566
gen 26567
gen 26568
gen 26569
gen 26570
gen 26571
gen 26572
gen 26573
mp 829 26372 26574
intro 26575
imp 436 358
imp 235 26577
all 26578
= 9529 5
imp 26580 89
all 26581
imp 26582 89
imp 26583 89
imp 26579 26584
imp 26585 89
imp 26586 89
imp 235 26587
imp 26588 89
imp 26589 89
all 26590
+ 1871 1
= 26592 5
imp 26593 89
all 26594
imp 26595 89
imp 26596 89
imp 361 26597
imp 26598 89
imp 26599 89
imp 235 26600
imp 26601 89
imp 26602 89
all 26603
imp 26604 89
spec 371 113 3729
spec 26605 5 26606
imp 804 273
imp 1472 26608
all 26609
all 26610
imp 26611 89
imp 1525 26612
imp 26613 89
imp 26614 89
all 26615
imp 26616 89
imp 26617 89
all 26618
imp 26619 89
imp 771 722
imp 755 26621
all 26622
all 26623
imp 26624 89
all 26625
imp 15756 358
imp 235 26627
all 26628
imp 804 722
imp 1472 26630
all 26631
all 26632
imp 26633 89
all 26634
imp 26635 89
imp 5428 26636
imp 26629 26637
imp 235 26638
imp 25365 722
imp 583 26640
all 26641
all 26642
imp 26643 89
all 26644
imp 26645 89
imp 11591 26646
imp 361 26647
imp 235 26648
all 26649
= 1135 593
imp 26651 89
all 26652
imp 26653 89
imp 26654 89
imp 590 26655
imp 26656 89
imp 26657 722
imp 583 26658
all 26659
all 26660
imp 26661 89
all 26662
imp 26663 89
imp 13506 26664
imp 361 26665
imp 235 26666
all 26667
all 26668
spec 735 127 3729
spec 26669 112 26670
spec 26650 17 26671
spec 26639 1 26672
mp 235 26673 3729
mp 26579 26674 3729
= 2262 9528
imp 26676 89
all 26677
imp 26678 89
= 1204 1871
imp 26680 89
all 26681
imp 26682 89
imp 26596 5428
imp 26683 26684
spec 11594 7194 11595
spec 26685 1 26686
= 7194 7194
spec 26677 5 3729
refl 7194
law 26690
mp 26688 26689 26691
intro 26692
mp 26679 26687 26693
mp 26583 26694 3729
mp 5134 26675 26695
imp 25365 273
imp 1069 26697
all 26698
all 26699
imp 26700 89
imp 18864 26701
imp 26702 89
imp 26703 89
all 26704
imp 26705 89
imp 26706 89
all 26707
imp 26708 89
= 634 24922
imp 26710 89
all 26711
imp 26712 89
* 1 24922
+ 26714 127
= 5 26715
imp 26716 89
all 26717
imp 26718 89
imp 26719 89
imp 26713 26720
imp 26721 89
= 127 25024
imp 26723 89
all 26724
imp 26725 89
imp 26726 89
imp 25022 26727
imp 26728 89
= 112 25024
imp 26730 89
all 26731
imp 26732 89
imp 26733 89
imp 25022 26734
imp 26735 89
imp 26729 26736
imp 1472 26737
all 26738
all 26739
imp 26740 89
imp 26722 26741
imp 26742 89
imp 26743 89
all 26744
imp 15756 488
imp 235 26746
all 26747
imp 8522 569
imp 235 26749
all 26750
s 15777
= 169 26752
imp 26753 89
all 26754
imp 26755 89
* 1 26752
+ 26757 17
= 5 26758
imp 26759 89
all 26760
imp 26761 89
imp 26762 89
imp 26756 26763
imp 26764 89
= 274 593
imp 26766 89
all 26767
imp 26768 89
imp 26769 89
imp 590 26770
imp 26771 89
imp 26772 607
imp 1069 26773
all 26774
all 26775
imp 26776 89
imp 26765 26777
imp 26778 89
imp 26779 89
all 26780
imp 26781 89
imp 354 26782
imp 26751 26783
imp 565 26784
imp 354 440
imp 235 26786
all 26787
= 5 13620
imp 26789 89
all 26790
imp 26791 89
imp 26792 89
imp 13619 26793
imp 26794 89
= 584 764
imp 26796 89
all 26797
imp 26798 89
imp 26799 89
imp 761 26800
imp 26801 89
= 112 764
imp 26803 89
all 26804
imp 26805 89
imp 26806 89
imp 761 26807
imp 26808 89
imp 26802 26809
imp 583 26810
all 26811
all 26812
imp 26813 89
imp 26795 26814
imp 26815 89
imp 26816 89
all 26817
imp 26818 89
imp 436 26819
imp 26788 26820
imp 432 26821
all 26822
spec 623 1 3729
spec 622 5 26824
spec 26823 112 26825
spec 26785 17 26826
mp 319 26827 3729
mp 26748 26828 3729
= 26592 17
imp 26830 89
all 26831
imp 26832 89
= 113 1871
imp 26834 89
all 26835
imp 26836 89
= 128 15506
imp 26838 89
all 26839
imp 26840 89
+ 15506 1
= 26842 5
imp 26843 89
all 26844
imp 26845 89
imp 26846 707
imp 26841 26847
spec 7463 9528 7464
spec 26848 5 26849
+ 17 274
= 26851 9528
spec 26835 274 3729
spec 4654 274 4655
mp 26852 26853 26854
intro 26855
mp 26837 26850 26856
mp 26833 26857 3729
mp 117 26829 26858
imp 25388 273
imp 1034 26860
all 26861
all 26862
imp 26863 89
imp 4701 26864
imp 26865 89
imp 26866 89
all 26867
imp 26868 89
imp 26869 89
all 26870
imp 26871 89
spec 26870 1 3729
imp 804 26736
imp 1472 26874
all 26875
all 26876
imp 26877 89
imp 26722 26878
imp 26879 89
spec 26704 17 3729
mp 26722 3729 3729
= 274 25297
imp 26883 89
all 26884
imp 26885 89
imp 26886 89
imp 25295 26887
imp 26888 89
= 127 25297
imp 26890 89
all 26891
imp 26892 89
imp 26893 89
imp 25295 26894
imp 26895 89
imp 26889 26896
imp 10759 26897
= 274 764
imp 26899 89
all 26900
imp 26901 89
imp 26902 89
imp 761 26903
imp 26904 89
imp 26802 26905
imp 1034 26906
all 26907
spec 26908 5 3729
spec 26898 1 26909
mp 1472 26910 3729
* 373 795
s 26912
= 7 26913
imp 26914 89
all 26915
imp 26916 89
* 1 26913
+ 26918 5
= 994 26919
imp 26920 89
all 26921
imp 26922 89
imp 26923 89
imp 26917 26924
imp 26925 89
imp 26926 26889
imp 10759 26927
imp 25388 26802
imp 1034 26929
all 26930
spec 26931 5 3729
spec 26928 1 26932
mp 1472 26933 3729
mp 804 26934 3729
mp 26729 26911 26935
intro 26936
intro 26937
gen 26938
gen 26939
mp 26877 26882 26940
intro 26941
mp 26880 26881 26942
intro 26943
mp 26706 26873 26944
intro 26945
intro 26946
mp 26740 3729 3729
intro 26948
intro 26949
mp 26742 3729 26950
intro 26951
dne 26952
mp 26740 26947 26953
intro 26954
intro 26882
intro 26956
mp 26742 3729 26957
intro 26958
dne 26959
mp 26722 26955 26960
intro 26961
mp 26743 26962 3729
mp 26872 3729 26963
intro 26964
gen 26965
mp 26745 26859 26966
intro 26967
dne 26968
mp 26709 3729 26969
intro 26970
gen 26971
mp 26626 26696 26972
intro 26973
dne 26974
intro 26975
mp 26583 3729 3729
intro 26977
intro 26978
mp 26585 3729 26979
intro 26980
dne 26981
mp 26583 26976 26982
intro 26983
mp 26579 3729 3729
intro 26985
intro 26986
mp 26585 3729 26987
intro 26988
dne 26989
mp 26579 26984 26990
intro 26991
mp 26586 3729 3729
intro 26993
intro 26994
mp 26588 3729 26995
intro 26996
dne 26997
mp 26586 26992 26998
intro 26999
mp 235 3729 3729
intro 27001
intro 27002
mp 26588 3729 27003
intro 27004
dne 27005
mp 235 27000 27006
intro 27007
mp 26589 27008 3729
mp 26620 3729 27009
intro 27010
gen 27011
mp 26591 26607 27012
intro 27013
dne 27014
gen 27015
gen 27016
gen 27017
gen 27018
mp 788 26576 27019
intro 27020
= 169 127
imp 27022 89
all 27023
imp 27024 89
imp 771 26736
imp 27025 27026
all 27027
all 27028
imp 27029 89
all 27030
imp 27031 89
imp 354 27032
all 27033
spec 27033 5 3729
mp 5777 27035 5869
intro 27036
= 169 633
imp 27038 89
all 27039
imp 27040 89
imp 27041 27026
all 27042
all 27043
imp 27044 89
all 27045
imp 27046 89
imp 495 27047
imp 27033 27048
all 27049
imp 258 723
all 27051
all 27052
imp 27053 89
all 27054
imp 27055 89
imp 18200 27056
ind 27033
= 0 266
imp 27059 89
all 27060
imp 27061 89
imp 27062 89
imp 264 27063
imp 27064 89
imp 25031 27065
imp 258 27066
all 27067
all 27068
spec 27054 0 3729
mp 27069 27070 25986
intro 27071
intro 27072
mp 27057 27058 27073
mp 354 3729 3729
imp 804 607
imp 10828 27076
all 27077
all 27078
imp 27079 89
all 27080
imp 27081 89
imp 25304 89
all 27083
imp 771 89
all 27085
imp 27086 89
= 795 266
imp 27088 89
all 27089
imp 27090 89
imp 27091 89
imp 264 27092
imp 27093 89
imp 27094 89
all 27095
imp 27096 89
all 27097
spec 410 274 3729
spec 27098 127 27099
spec 27087 5 27100
imp 25365 26809
imp 865 27102
all 27103
all 27104
imp 27105 89
all 27106
imp 27107 89
* 633 274
s 27109
= 169 27110
imp 27111 89
all 27112
imp 27113 89
* 1 27110
+ 27115 17
= 5 27116
imp 27117 89
all 27118
imp 27119 89
imp 27120 89
imp 27114 27121
imp 27122 89
imp 26905 26809
imp 755 27124
all 27125
all 27126
imp 27127 89
imp 27123 27128
imp 27129 89
imp 27130 89
all 27131
= 59 584
imp 27133 89
all 27134
imp 27135 89
imp 15756 27136
imp 235 27137
all 27138
* 635 584
s 27140
= 169 27141
imp 27142 89
all 27143
imp 27144 89
* 1 27141
+ 27146 17
= 5 27147
imp 27148 89
all 27149
imp 27150 89
imp 27151 89
imp 27145 27152
imp 27153 89
= 584 797
imp 27155 89
all 27156
imp 27157 89
imp 27158 89
imp 794 27159
imp 27160 89
= 112 797
imp 27162 89
all 27163
imp 27164 89
imp 27165 89
imp 794 27166
imp 27167 89
imp 27161 27168
imp 1472 27169
all 27170
all 27171
imp 27172 89
imp 27154 27173
imp 27174 89
imp 27175 89
all 27176
imp 27177 89
imp 15756 27178
imp 27139 27179
imp 3133 27180
= 59 591
imp 27182 89
all 27183
imp 27184 89
imp 354 27185
imp 235 27186
all 27187
= 5 26411
imp 27189 89
all 27190
imp 27191 89
imp 27192 89
imp 26410 27193
imp 27194 89
= 591 25358
imp 27196 89
all 27197
imp 27198 89
imp 27199 89
imp 25356 27200
imp 27201 89
= 112 25358
imp 27203 89
all 27204
imp 27205 89
imp 27206 89
imp 25356 27207
imp 27208 89
imp 27202 27209
imp 583 27210
all 27211
all 27212
imp 27213 89
imp 27195 27214
imp 27215 89
imp 27216 89
all 27217
imp 27218 89
imp 8522 27219
imp 27188 27220
imp 5920 27221
all 27222
= 762 593
imp 27224 89
all 27225
imp 27226 89
imp 27227 89
imp 590 27228
imp 27229 89
imp 27230 607
imp 583 27231
all 27232
all 27233
imp 27234 89
imp 579 27235
imp 27236 89
imp 27237 89
all 27238
imp 27239 89
imp 354 27240
imp 572 27241
imp 565 27242
all 27243
all 27244
spec 623 5 3729
spec 27245 112 27246
spec 27223 17 27247
spec 27181 1 27248
mp 432 27249 3729
imp 12632 27136
imp 235 27251
spec 27252 1 3729
mp 235 27253 3729
imp 5134 108
imp 18810 27255
spec 125 1 3729
spec 124 112 27257
spec 27256 274 27258
mp 436 27259 3729
mp 9515 27260 3729
mp 8522 27254 27261
intro 27262
intro 27263
gen 27264
mp 443 27250 27265
= 5297 127
imp 27267 89
all 27268
imp 27269 89
imp 13506 108
imp 11546 27271
spec 124 584 27257
spec 27272 112 27273
* 633 591
s 27275
= 7 27276
imp 27277 89
all 27278
imp 27279 89
* 1 27276
+ 27281 5
= 762 27282
imp 27283 89
all 27284
imp 27285 89
imp 27286 89
imp 27280 27287
imp 27288 89
imp 27289 12665
imp 804 12683
all 27291
= 8 994
imp 27293 89
all 27294
imp 27295 89
imp 26399 27296
all 27297
all 27298
spec 628 584 3729
spec 27299 274 27300
spec 27292 17 27301
spec 27290 1 27302
mp 25304 27303 3729
mp 12632 27274 27304
mp 27270 27305 3729
mp 436 27266 27306
imp 25388 27168
imp 2781 27308
all 27309
all 27310
imp 27311 89
all 27312
imp 27313 89
spec 27312 1 3729
= 5 274
imp 27316 89
= 584 26512
imp 27318 89
all 27319
imp 27320 89
imp 27321 89
imp 26511 27322
imp 27323 89
= 127 26512
imp 27325 89
all 27326
imp 27327 89
imp 27328 89
imp 26511 27329
imp 27330 89
imp 27324 27331
imp 5477 27332
= 274 25358
imp 27334 89
all 27335
imp 27336 89
imp 27337 89
imp 25356 27338
imp 27339 89
imp 27202 27340
imp 1069 27341
all 27342
spec 27343 5 3729
spec 27333 1 27344
mp 755 27345 3729
* 373 994
s 27347
= 7 27348
imp 27349 89
all 27350
imp 27351 89
* 1 27348
+ 27353 5
= 1135 27354
imp 27355 89
all 27356
imp 27357 89
imp 27358 89
imp 27352 27359
imp 27360 89
imp 27361 27324
imp 5477 27362
imp 25412 27202
imp 1069 27364
all 27365
spec 27366 5 3729
spec 27363 1 27367
mp 755 27368 3729
mp 25365 27369 3729
mp 26905 27346 27370
intro 27371
spec 25504 274 25505
spec 25511 274 25512
mp 865 27374 3729
mp 17858 27373 27375
mp 27317 27376 3729
mp 755 27372 27377
mp 26809 3729 27378
intro 27379
* 6 762
s 27381
= 169 27382
imp 27383 89
all 27384
imp 27385 89
* 1 27382
+ 27387 17
= 127 27388
imp 27389 89
all 27390
imp 27391 89
imp 27392 89
imp 27386 27393
imp 27394 89
subst 4561 5 274 3729 4563
* 861 795
s 27397
= 7 27398
imp 27399 89
all 27400
imp 27401 89
* 1 27398
+ 27403 5
= 994 27404
imp 27405 89
all 27406
imp 27407 89
imp 27408 89
imp 27402 27409
imp 27410 89
* 1038 762
s 27412
= 7 27413
imp 27414 89
all 27415
imp 27416 89
* 1 27413
+ 27418 5
= 127 27419
imp 27420 89
all 27421
imp 27422 89
imp 27423 89
imp 27417 27424
imp 27425 89
= 634 27398
imp 27427 89
all 27428
imp 27429 89
+ 27403 127
= 994 27431
imp 27432 89
all 27433
imp 27434 89
imp 27435 89
imp 27430 27436
imp 27437 89
* 1038 994
s 27439
= 1002 27440
imp 27441 89
all 27442
imp 27443 89
* 1 27440
+ 27445 274
= 1135 27446
imp 27447 89
all 27448
imp 27449 89
imp 27450 89
imp 27444 27451
imp 27452 89
= 7 27440
imp 27454 89
all 27455
imp 27456 89
+ 27445 5
= 1135 27458
imp 27459 89
all 27460
imp 27461 89
imp 27462 89
imp 27457 27463
imp 27464 89
imp 27465 12755
imp 27453 27466
* 1003 1135
s 27468
= 169 27469
imp 27470 89
all 27471
imp 27472 89
* 1 27469
+ 27474 17
= 1256 27475
imp 27476 89
all 27477
imp 27478 89
imp 27479 89
imp 27473 27480
imp 27481 89
= 7 27469
imp 27483 89
all 27484
imp 27485 89
+ 27474 5
= 1256 27487
imp 27488 89
all 27489
imp 27490 89
imp 27491 89
imp 27486 27492
imp 27493 89
imp 27494 104
imp 27482 27495
all 27496
* 373 1256
s 27498
= 169 27499
imp 27500 89
all 27501
imp 27502 89
* 1 27499
+ 27504 17
= 1219 27505
imp 27506 89
all 27507
imp 27508 89
imp 27509 89
imp 27503 27510
imp 27511 89
= 7 27499
imp 27513 89
all 27514
imp 27515 89
+ 27504 5
= 1219 27517
imp 27518 89
all 27519
imp 27520 89
imp 27521 89
imp 27516 27522
imp 27523 89
imp 27524 104
imp 27512 27525
all 27526
all 27527
= 1248 534
imp 27529 89
all 27530
imp 27531 89
imp 27532 89
imp 532 27533
imp 27534 89
= 1248 689
imp 27536 89
all 27537
imp 27538 89
imp 27539 89
imp 688 27540
imp 27541 89
imp 27542 104
imp 27535 27543
all 27544
all 27545
all 27546
spec 702 795 3729
spec 27547 762 27548
spec 27528 274 27549
spec 27497 112 27550
spec 27467 1 27551
mp 27438 27552 3729
mp 27411 27553 3729
subst 27426 112 1 27554 3729
intro 27555
* 6 994
s 27557
= 169 27558
imp 27559 89
all 27560
imp 27561 89
* 1 27558
+ 27563 17
= 1135 27564
imp 27565 89
all 27566
imp 27567 89
imp 27568 89
imp 27562 27569
imp 27570 89
subst 5601 274 5 27396 5603
subst 27571 5 274 27572 3729
mp 27411 27556 27573
subst 27395 274 5 27396 27574
mp 26809 3729 27575
intro 27576
mp 27317 27380 27577
intro 27578
dne 27579
intro 27580
intro 27581
gen 27582
gen 27583
mp 27105 27315 27584
intro 27585
intro 27586
mp 27127 3729 3729
intro 27588
intro 27589
mp 27129 3729 27590
intro 27591
dne 27592
mp 27127 27587 27593
intro 27594
mp 27123 3729 3729
intro 27596
intro 27597
mp 27129 3729 27598
intro 27599
dne 27600
mp 27123 27595 27601
intro 27602
mp 27130 27603 3729
mp 27314 3729 27604
intro 27605
gen 27606
mp 27132 27307 27607
intro 27608
dne 27609
mp 27108 3729 27610
intro 27611
gen 27612
mp 27084 27101 27613
intro 27614
dne 27615
mp 27082 3729 27616
intro 27617
gen 27618
mp 27031 27075 27619
intro 27620
dne 27621
intro 27622
= 25 168
imp 27624 89
all 27625
imp 27626 89
imp 186 108
imp 27627 27628
spec 124 193 27257
spec 27629 17 27630
spec 102 1 3729
mp 102 27631 27632
mp 495 27633 3729
mp 354 27623 27634
intro 27635
intro 27636
gen 27637
mp 27050 27074 27638
mp 27034 27037 27639
intro 27640
intro 27641
intro 27642
gen 27643
gen 27644
gen 27645
gen 27646
mp 736 27021 27647
intro 27648
+ 542 5
= 27650 274
imp 27651 89
all 27652
imp 27653 89
imp 27654 89
imp 688 27655
imp 27656 89
+ 542 17
= 27658 274
imp 27659 89
all 27660
imp 27661 89
imp 27662 89
imp 532 27663
imp 27664 89
= 737 27110
imp 27666 89
all 27667
imp 27668 89
* 27110 1
+ 27670 112
= 27671 584
imp 27672 89
all 27673
imp 27674 89
imp 27675 89
imp 27669 27676
imp 27677 89
= 7 27110
imp 27679 89
all 27680
imp 27681 89
+ 27670 5
= 27683 584
imp 27684 89
all 27685
imp 27686 89
imp 27687 89
imp 27682 27688
imp 27689 89
imp 27690 7490
imp 27678 27691
* 27141 1
+ 27693 17
= 27694 591
imp 27695 89
all 27696
imp 27697 89
imp 27698 89
imp 27145 27699
imp 27700 89
= 7 27141
imp 27702 89
all 27703
imp 27704 89
+ 27693 5
= 27706 591
imp 27707 89
all 27708
imp 27709 89
imp 27710 89
imp 27705 27711
imp 27712 89
imp 27713 104
imp 27701 27714
all 27715
= 659 762
imp 27717 89
all 27718
imp 27719 89
imp 27720 89
imp 658 27721
imp 27722 89
= 379 762
imp 27724 89
all 27725
imp 27726 89
imp 27727 89
imp 377 27728
imp 27729 89
imp 27730 104
imp 27723 27731
all 27732
all 27733
spec 678 127 3729
spec 27734 259 27735
spec 27716 5 27736
spec 27692 1 27737
+ 27115 5
= 584 27739
imp 27740 89
all 27741
imp 27742 89
imp 27743 89
imp 27682 27744
imp 27745 89
imp 27746 27690
* 586 1
+ 27748 5
= 27749 591
imp 27750 89
all 27751
imp 27752 89
imp 27753 89
imp 590 27754
imp 27755 89
imp 600 27756
all 27757
= 762 266
imp 27759 89
all 27760
imp 27761 89
imp 27762 89
imp 264 27763
imp 27764 89
= 393 762
imp 27766 89
all 27767
imp 27768 89
imp 27769 89
imp 264 27770
imp 27771 89
imp 27765 27772
all 27773
all 27774
spec 683 127 3729
spec 27775 112 27776
spec 27758 17 27777
spec 27747 5 27778
mp 541 27779 3729
mp 27665 27738 27780
spec 27747 1 27778
mp 696 27782 3729
mp 27657 27781 27783
intro 27784
intro 27785
gen 27786
gen 27787
gen 27788
gen 27789
gen 27790
mp 703 27649 27791
intro 27792
mp 264 3729 3729
intro 27794
intro 27795
mp 272 3729 27796
intro 27797
dne 27798
mp 264 3729 27799
mp 270 3729 3729
intro 27801
intro 27802
mp 272 3729 27803
intro 27804
dne 27805
spec 27660 1 3729
* 500 5
+ 27808 17
= 27809 1
subst 9430 127 266 3729 9432
= 27809 42
= 542 533
spec 66 260 3729
spec 27813 1 27814
refl 393
law 27816
subst 27812 392 265 27815 27817
subst 27810 266 127 27811 27818
mp 394 27807 27819
intro 27820
mp 27662 3729 27821
intro 27822
gen 27823
mp 269 27806 27824
intro 27825
dne 27826
mp 397 27800 27827
intro 27828
intro 27829
gen 27830
gen 27831
gen 27832
gen 27833
mp 684 27793 27834
intro 27835
imp 645 89
all 27837
+ 640 17
= 641 27839
= 7759 4653
imp 27841 20416
spec 24023 17 24024
spec 27842 640 27843
+ 13324 127
= 27845 1
+ 20883 112
+ 13324 112
= 27847 27848
imp 354 7490
imp 121 27850
spec 214 5 3729
spec 27851 1 27852
= 737 635
imp 27854 89
all 27855
imp 27856 89
+ 1476 112
= 27858 584
+ 20883 127
= 27860 584
imp 27861 204
imp 27859 27862
imp 19388 27863
+ 1073 127
= 27865 591
+ 21773 274
= 27867 591
imp 27868 204
imp 27866 27869
imp 19486 27870
all 27871
= 2256 1003
imp 27873 89
all 27874
imp 27875 89
+ 1039 274
= 27877 762
+ 21622 17
= 27879 762
imp 27880 204
imp 27878 27881
imp 27876 27882
all 27883
all 27884
+ 1004 112
= 27886 795
* 1003 1
+ 27888 17
= 27889 795
imp 27890 204
imp 27887 27891
imp 8751 27892
all 27893
all 27894
all 27895
= 641 994
= 644 994
imp 27898 204
imp 27897 27899
imp 639 27900
all 27901
all 27902
all 27903
all 27904
spec 653 274 3729
spec 27905 127 27906
spec 27896 17 27907
spec 27885 112 27908
spec 27872 1 27909
spec 27864 5 27910
mp 27857 27911 3729
mp 645 27912 3729
mp 642 27913 3729
mp 108 27853 27914
= 27845 584
= 27847 584
imp 27917 354
imp 27916 27918
imp 10350 27919
+ 1073 274
= 27921 591
+ 21773 127
= 27923 591
imp 27924 204
imp 27922 27925
imp 10432 27926
all 27927
+ 1039 584
= 27929 762
imp 27930 27881
imp 19651 27931
all 27932
all 27933
spec 27896 112 27907
spec 27934 17 27935
spec 27928 5 27936
spec 27920 1 27937
mp 639 27938 3729
mp 642 27939 3729
mp 645 27940 3729
mp 204 27915 27941
subst 4561 5 1 27942 4563
subst 4344 1 5 27943 4364
refl 27839
law 27945
subst 27849 5 1 27944 27946
= 1 27858
refl 644
law 27949
subst 27948 644 274 3729 27950
subst 13930 644 27839 27947 27951
subst 27846 274 27839 27952 3729
mp 27840 27844 27953
mp 13238 3729 27954
intro 27955
gen 27956
mp 27838 3729 27957
intro 27958
dne 27959
mp 37 3729 27960
intro 27961
gen 27962
mp 662 3729 27963
intro 27964
dne 27965
intro 27966
mp 670 3729 3729
intro 27968
intro 27969
mp 672 3729 27970
intro 27971
dne 27972
mp 670 27967 27973
intro 27974
mp 377 3729 3729
intro 27976
intro 27977
mp 672 3729 27978
intro 27979
dne 27980
mp 377 27975 27981
intro 27982
mp 673 27983 3729
intro 27984
mp 663 3729 3729
intro 27986
intro 27987
mp 665 3729 27988
intro 27989
dne 27990
mp 663 27985 27991
intro 27992
mp 658 3729 3729
intro 27994
intro 27995
mp 665 3729 27996
intro 27997
dne 27998
mp 658 27993 27999
intro 28000
mp 666 28001 3729
intro 28002
intro 28003
gen 28004
gen 28005
gen 28006
gen 28007
mp 679 27836 28008
intro 28009
s 27845
+ 28011 1
= 28012 27845
imp 28013 89
all 28014
imp 28015 89
spec 181 641 3729
+ 27858 1
= 28018 27845
imp 28019 89
all 28020
imp 28021 89
= 28012 27858
imp 28023 89
all 28024
imp 28025 89
+ 13665 274
s 28027
+ 28028 1
+ 7803 127
= 28029 28030
imp 28031 89
all 28032
imp 28033 89
+ 28030 1
= 28035 5
imp 28036 89
all 28037
imp 28038 89
= 28029 5
imp 28040 89
all 28041
imp 28042 89
imp 28039 28043
imp 28034 28044
* 1038 127
+ 28046 584
s 28047
+ 28048 1
= 28049 17
imp 28050 89
all 28051
imp 28052 89
= 28049 5
imp 28054 89
all 28055
imp 28056 89
imp 108 28057
imp 28053 28058
all 28059
s 641
spec 125 28061 3729
spec 28060 644 28062
spec 28045 641 28063
+ 13324 635
+ 28065 1
= 28066 27858
imp 28067 89
all 28068
imp 28069 89
= 28012 28065
imp 28071 89
all 28072
imp 28073 89
+ 13665 861
= 28029 28075
imp 28076 89
all 28077
imp 28078 89
+ 28075 1
= 28080 5
imp 28081 89
all 28082
imp 28083 89
imp 28084 28043
imp 28079 28085
+ 640 633
spec 28060 28087 28062
spec 28086 644 28088
+ 13324 633
+ 28090 1
= 28091 28065
imp 28092 89
all 28093
imp 28094 89
= 28012 28090
imp 28096 89
all 28097
imp 28098 89
+ 13665 635
= 28029 28100
imp 28101 89
all 28102
imp 28103 89
+ 28100 1
= 28105 5
imp 28106 89
all 28107
imp 28108 89
imp 28109 28043
imp 28104 28110
+ 640 373
spec 28060 28112 28062
spec 28111 28087 28113
= 28061 28112
= 28011 1
imp 28116 28043
spec 110 28061 3729
spec 28117 28112 28118
= 1 28090
addS 640 112
law 28121
refl 28112
law 28123
subst 28120 28112 28061 28122 28124
mp 28115 28119 28125
mp 28099 28114 28126
+ 13324 1
= 28128 13324
imp 28129 89
all 28130
imp 28131 89
+ 13665 1
= 28133 13665
imp 28134 89
all 28135
imp 28136 89
+ 13665 5
= 28105 28138
imp 28139 89
all 28140
imp 28141 89
imp 5114 28142
imp 28137 28143
+ 28046 1
= 28145 28046
imp 28146 89
all 28147
imp 28148 89
+ 28046 17
+ 28150 1
+ 28046 5
= 28151 28152
imp 28153 89
all 28154
imp 28155 89
imp 108 28156
imp 28149 28157
all 28158
+ 25676 1
= 28160 112
imp 28161 89
all 28162
imp 28163 89
+ 25676 17
+ 28165 1
= 28166 135
imp 28167 89
all 28168
imp 28169 89
imp 108 28170
imp 28164 28171
all 28172
all 28173
spec 144 640 3729
spec 28174 640 28175
spec 28159 373 28176
spec 28144 633 28177
spec 92 640 3729
mp 28132 28178 28179
mp 639 28180 3729
mp 28095 28127 28181
mp 28074 28089 28182
+ 1476 1
= 28184 27858
imp 28185 89
all 28186
imp 28187 89
= 28066 1476
imp 28189 89
all 28190
imp 28191 89
= 28080 7803
imp 28193 89
all 28194
imp 28195 89
= 7804 5
imp 28197 89
all 28198
imp 28199 89
imp 28200 28084
imp 28196 28201
+ 28046 1038
+ 28203 1
= 28204 17
imp 28205 89
all 28206
imp 28207 89
= 28204 5
imp 28209 89
all 28210
imp 28211 89
imp 108 28212
imp 28208 28213
all 28214
spec 125 28087 3729
spec 28215 643 28216
spec 28202 644 28217
* 635 168
+ 28219 1
= 28220 1476
imp 28221 89
all 28222
imp 28223 89
= 28066 28219
imp 28225 89
all 28226
imp 28227 89
* 861 373
= 28080 28229
imp 28230 89
all 28231
imp 28232 89
+ 28229 1
= 28234 5
imp 28235 89
all 28236
imp 28237 89
imp 28238 28084
imp 28233 28239
* 633 6
spec 28215 28241 28216
spec 28240 643 28242
= 28087 28241
= 28065 1
imp 28245 28084
spec 110 28087 3729
spec 28246 28241 28247
= 1 28219
mulS 633 5
law 28250
refl 28241
law 28252
subst 28249 28241 28087 28251 28253
mp 28244 28248 28254
mp 28228 28243 28255
= 28234 1073
imp 28257 89
all 28258
imp 28259 89
imp 3500 28260
imp 13664 28261
= 1197 1038
imp 28263 89
all 28264
imp 28265 89
= 7813 1039
imp 28267 89
all 28268
imp 28269 89
imp 108 28270
imp 28266 28271
all 28272
* 1003 17
+ 28274 1
= 28275 148
imp 28276 89
all 28277
imp 28278 89
imp 108 28279
imp 10689 28280
all 28281
all 28282
spec 157 633 3729
spec 28283 633 28284
spec 28273 6 28285
spec 28262 1 28286
mp 13660 28287 13698
mp 186 28288 3729
mp 28224 28256 28289
mp 28192 28218 28290
= 644 644
spec 28186 17 3729
mp 28292 28293 27950
intro 28294
mp 28188 28291 28295
mp 28070 28183 28296
mp 28026 28064 28297
= 644 641
= 27858 1
imp 28300 28039
spec 110 644 3729
spec 28301 641 28302
= 1 27845
refl 641
law 28305
subst 28304 641 274 3729 28306
subst 28300 274 641 28307 3729
mp 28299 28303 28308
mp 28022 28298 28309
mp 28016 28017 28310
intro 28311
mp 186 28312 24553
intro 28313
dne 28314
intro 28315
intro 28316
intro 28317
gen 28318
gen 28319
gen 28320
gen 28321
gen 28322
gen 28323
mp 654 28010 28324
intro 28325
imp 4344 89
spec 210 1 3729
spec 209 5 28328
mp 204 28329 18006
subst 4344 1 5 3729 4364
mp 104 11403 28331
mp 108 3729 28332
intro 28333
mp 28327 28330 28334
intro 28335
gen 28336
gen 28337
mp 632 28326 28338
intro 28339
+ 5 265
= 28341 127
spec 18808 265 3729
* 5 500
+ 17 28344
= 28345 1
spec 5703 265 5704
subst 28346 266 127 27811 28347
mp 28342 28343 28348
intro 28349
mp 18810 3729 28350
intro 28351
gen 28352
mp 269 27806 28353
intro 28354
dne 28355
intro 28356
gen 28357
gen 28358
gen 28359
gen 28360
mp 629 28340 28361
intro 28362
* 6 274
s 28364
* 28365 1
* 27110 17
s 28367
= 28366 28368
imp 28369 89
all 28370
imp 28371 89
imp 20009 28372
all 28373
imp 28374 89
all 28375
imp 204 440
imp 235 28377
all 28378
* 6 584
s 28380
* 28381 1
* 25291 17
s 28383
= 28382 28384
imp 28385 89
all 28386
imp 28387 89
imp 495 28388
all 28389
imp 28390 89
all 28391
imp 28392 89
imp 28379 28393
imp 432 28394
spec 514 17 3729
spec 28395 5 28396
mp 565 28397 3729
mp 572 28398 3729
+ 27115 112
= 5 28400
imp 28401 89
all 28402
imp 28403 89
imp 28404 89
imp 27669 28405
imp 28406 89
imp 771 26809
imp 755 28408
all 28409
all 28410
imp 28411 89
imp 28407 28412
imp 28413 89
imp 28414 89
all 28415
imp 28416 89
s 27808
* 499 274
+ 28419 17
* 28418 28420
+ 274 28421
= 28422 534
imp 28423 89
all 28424
imp 28425 89
imp 28426 89
imp 532 28427
imp 28428 89
* 27141 112
s 28430
* 27140 591
+ 28432 127
* 28431 28433
+ 591 28434
= 28435 593
imp 28436 89
all 28437
imp 28438 89
imp 28439 89
imp 590 28440
imp 28441 89
imp 600 28442
imp 583 28443
all 28444
all 28445
imp 28446 89
imp 28429 28447
imp 28448 89
s 392
* 259 127
+ 28451 5
* 28450 28452
+ 127 28453
spec 28415 28454 3729
= 25 499
imp 28456 89
all 28457
imp 28458 89
imp 121 25510
spec 175 5 3729
spec 28460 259 28461
= 128 499
imp 28463 89
all 28464
imp 28465 89
imp 5134 121
imp 9505 28467
spec 8027 112 8028
spec 28468 259 28469
mp 9501 28470 3729
= 18419 499
imp 28472 89
all 28473
imp 28474 89
= 2262 18456
imp 28476 89
all 28477
imp 28478 89
imp 18465 5134
imp 28479 28480
= 1204 17
imp 28482 89
all 28483
imp 28484 89
imp 108 5428
imp 28485 28486
all 28487
spec 125 112 3729
spec 28488 5680 28489
spec 28481 259 28490
= 112 5680
imp 12755 5134
spec 110 112 3729
spec 28493 5680 28494
= 1 5756
spec 56 112 3729
refl 5680
law 28498
subst 28496 5680 112 28497 28499
mp 28492 28495 28500
mp 18418 28491 28501
= 18457 640
imp 28503 89
all 28504
imp 28505 89
imp 5134 28506
imp 20746 28507
= 231 635
imp 28509 89
all 28510
imp 28511 89
= 18482 1476
imp 28513 89
all 28514
imp 28515 89
imp 108 28516
imp 28512 28517
all 28518
spec 18490 168 18491
spec 28519 112 28520
spec 28508 112 28521
mp 20742 28522 20755
spec 92 112 3729
mp 19842 28523 28524
mp 28475 28502 28525
mp 28466 28471 28526
mp 28459 28462 28527
mp 532 3729 28528
* 1 28452
+ 28530 127
* 28531 260
+ 28532 5
= 28454 28533
spec 28424 28531 3729
s 542
* 28536 28420
+ 274 28537
* 1 28420
+ 28539 274
* 28540 500
+ 28541 17
= 28538 28542
s 27670
* 27109 584
+ 28545 5
* 28544 28546
+ 584 28547
* 1 28546
+ 28549 584
* 28550 27110
+ 28551 5
= 28548 28552
all 28553
s 27693
* 27140 17
+ 28556 5
* 28555 28557
+ 17 28558
* 1 28557
+ 28560 17
* 28561 27141
+ 28562 5
= 28559 28563
all 28564
all 28565
spec 527 259 3729
spec 28566 127 28567
spec 28554 5 28568
spec 28543 1 28569
mp 28534 28535 28570
intro 28571
mp 28426 28529 28572
intro 28573
mp 28429 3729 28574
= 27748 28434
imp 28576 89
all 28577
imp 28578 89
* 26374 1
= 28580 5
imp 28581 89
all 28582
imp 28583 89
= 12290 26411
imp 28585 89
all 28586
imp 28587 89
imp 28588 89
imp 26410 28589
imp 28590 89
imp 28584 28591
imp 26418 28592
+ 28545 112
* 28368 28594
= 169 26420
imp 28596 89
all 28597
imp 28598 89
+ 26425 17
= 795 28600
imp 28601 89
all 28602
imp 28603 89
imp 28604 89
imp 28599 28605
imp 28606 89
* 26420 1
= 28608 5
imp 28609 89
all 28610
imp 28611 89
+ 795 5
= 28613 28600
imp 28614 89
all 28615
imp 28616 89
imp 28617 89
imp 28599 28618
imp 28619 89
imp 28612 28620
imp 28607 28621
all 28622
= 169 26913
imp 28624 89
all 28625
imp 28626 89
+ 26918 17
= 994 28628
imp 28629 89
all 28630
imp 28631 89
imp 28632 89
imp 28627 28633
imp 28634 89
* 26913 1
= 28636 5
imp 28637 89
all 28638
imp 28639 89
+ 994 5
= 28641 28628
imp 28642 89
all 28643
imp 28644 89
imp 28645 89
imp 28627 28646
imp 28647 89
imp 28640 28648
imp 28635 28649
all 28650
all 28651
= 1135 534
imp 28653 89
all 28654
imp 28655 89
imp 28656 89
imp 532 28657
imp 28658 89
+ 1135 5
= 28660 534
imp 28661 89
all 28662
imp 28663 89
imp 28664 89
imp 532 28665
imp 28666 89
imp 546 28667
imp 28659 28668
all 28669
all 28670
all 28671
spec 560 584 3729
spec 28672 274 28673
spec 28652 5 28674
spec 28623 1 28675
spec 28593 28595 28676
mp 600 28677 3729
= 27748 28431
imp 28679 89
all 28680
imp 28681 89
* 861 591
s 28683
* 28684 127
s 28685
= 28580 28686
imp 28687 89
all 28688
imp 28689 89
* 28686 5
= 28580 28691
imp 28692 89
all 28693
imp 28694 89
imp 28690 28695
= 28608 17
imp 28697 89
all 28698
imp 28699 89
= 28608 69
imp 28701 89
all 28702
imp 28703 89
imp 28700 28704
all 28705
spec 339 28365 3729
spec 28706 28368 28707
spec 28696 28594 28708
* 6 591
s 28710
* 28711 1
= 28712 28686
imp 28713 89
all 28714
imp 28715 89
imp 5423 28716
spec 28717 5 3729
mp 583 28718 3729
mp 28682 28709 28719
mp 28579 28678 28720
intro 28721
intro 28722
gen 28723
gen 28724
mp 28446 28575 28725
intro 28726
mp 28449 28455 28727
intro 28728
mp 28417 3729 28729
intro 28730
gen 28731
mp 28376 28399 28732
intro 28733
dne 28734
intro 28735
intro 28736
intro 28737
gen 28738
gen 28739
gen 28740
gen 28741
mp 624 28363 28742
intro 28743
mp 532 3729 3729
intro 28745
intro 28746
mp 540 3729 28747
intro 28748
dne 28749
mp 532 3729 28750
mp 538 3729 3729
intro 28752
intro 28753
mp 540 3729 28754
intro 28755
dne 28756
+ 584 17
= 28758 28400
imp 28759 89
all 28760
imp 28761 89
= 27670 17
imp 28763 89
all 28764
+ 27146 127
= 1567 28766
imp 28767 89
all 28768
imp 28769 89
* 8 27110
+ 28771 112
= 28758 28772
spec 28768 8 3729
* 18 27141
+ 28775 127
= 4653 28776
* 5 27110
+ 28778 112
subst 23774 584 28779 3729 23883
* 17 27141
+ 28781 127
+ 28782 1
= 28783 28776
* 27141 5
= 1 28785
refl 27670
law 28787
subst 28786 27670 17 3729 28788
subst 9820 17 27670 28789 10204
+ 28782 28785
= 28791 1
* 1 22012
+ 275 112
+ 22013 28794
+ 5 28795
+ 4458 28796
+ 28793 28797
+ 1 28798
= 1 28776
= 28776 1
+ 22013 275
+ 5 28802
+ 4458 28803
+ 28793 28804
+ 1 28805
+ 28806 112
+ 22032 12756
+ 17 28808
+ 2406 28809
+ 23176 28810
+ 5 28811
+ 28812 127
= 28813 1
+ 28805 112
+ 1 28815
+ 28811 127
+ 5 28817
= 28818 8
= 28817 1
+ 28804 112
+ 28793 28821
+ 28810 127
+ 23176 28823
+ 23176 1
= 28824 28825
= 28823 1
+ 28803 112
+ 4458 28828
+ 28809 127
+ 2406 28830
+ 2406 1
= 28831 28832
= 28830 1
+ 28802 112
+ 5 28835
+ 28808 127
+ 17 28837
= 28838 25
+ 28808 1
+ 12756 1
+ 22032 28841
= 28840 28842
+ 22161 5
+ 28844 1
+ 22161 8
= 28845 28846
all 28847
spec 23 22013 3729
spec 28848 275 28849
spec 28843 112 28850
refl 28836
law 28852
subst 28839 28835 28795 28851 28853
+ 28809 1
+ 17 28840
= 28855 28856
spec 15562 28802 15563
spec 28857 112 28858
subst 28834 28836 28796 28854 28859
refl 28829
law 28861
subst 28833 28828 28796 28860 28862
+ 28810 1
+ 2406 28855
= 28864 28865
+ 15884 5
+ 28867 1
+ 15884 8
= 28868 28869
all 28870
spec 23 4458 3729
spec 28871 28803 28872
spec 28866 112 28873
subst 28827 28829 28797 28863 28874
refl 28822
law 28876
subst 28826 28821 28797 28875 28877
+ 28811 1
+ 23176 28864
= 28879 28880
+ 23183 5
+ 28882 1
+ 23183 8
= 28883 28884
all 28885
spec 23 28793 3729
spec 28886 28804 28887
spec 28881 112 28888
subst 28820 28822 28798 28878 28889
refl 28816
law 28891
subst 28819 28815 28798 28890 28892
+ 28812 1
+ 5 28879
= 28894 28895
spec 22 28805 15414
spec 28896 112 28897
subst 28814 28816 28799 28893 28898
= 28776 7759
= 28775 1
+ 22012 274
+ 51 28902
* 13 28903
+ 22005 584
+ 51 28905
* 13767 28906
= 28907 1
+ 28793 4458
+ 1 28909
+ 28910 28803
+ 23176 2406
+ 5 28912
+ 28913 28809
= 28914 1
+ 28909 28803
+ 1 28916
+ 28912 28809
+ 5 28918
= 28919 8
+ 28912 1
+ 23176 28832
= 28921 28922
spec 28886 4458 28887
spec 28923 28803 28924
refl 28917
law 28926
subst 28920 28916 28805 28925 28927
+ 28913 1
+ 5 28921
= 28929 28930
spec 22 28909 15414
spec 28931 28803 28932
subst 28915 28917 28806 28928 28933
* 1 28903
* 5 28903
+ 28935 28936
* 5 28906
* 17 28906
+ 28938 28939
= 28940 1
+ 28910 28936
+ 28913 28939
= 28943 28929
= 28939 1
* 5 28902
+ 2844 28946
* 17 28905
+ 15312 28948
= 28949 1
+ 5 28946
+ 17 28948
= 28952 25
+ 22005 1
* 17 28954
+ 22032 70
= 28955 28956
spec 15589 22012 15590
spec 28957 274 28958
refl 28951
law 28960
subst 28953 28946 28802 28959 28961
+ 1 28948
= 28949 28963
refl 28947
law 28965
subst 28964 2844 5 6883 28966
subst 28950 28951 28803 28962 28967
spec 15588 28902 15591
subst 28945 28947 28803 28968 28969
refl 28942
law 28971
subst 28944 28936 28803 28970 28972
+ 1 28939
= 28940 28974
= 28938 1
* 1 28902
+ 52 28977
* 5 28905
+ 2844 28979
= 28980 1
+ 1 28977
+ 5 28979
= 28983 8
* 5 28954
+ 23176 59
= 28985 28986
spec 73 22012 14872
spec 28987 274 28988
refl 28982
law 28990
subst 28984 28977 28909 28989 28991
+ 1 28979
= 28980 28993
refl 28978
law 28995
subst 28994 52 1 14865 28996
subst 28981 28982 28910 28992 28997
spec 14871 28902 14873
subst 28976 28978 28910 28998 28999
refl 28937
law 29001
subst 28975 28935 28910 29000 29002
subst 28941 28942 28911 28973 29003
* 13767 1
+ 59 70
= 29005 29006
spec 79 5 15374
spec 29007 28903 29008
subst 28908 28937 28911 29004 29009
subst 28908 28911 28806 28934 29010
* 13 27110
* 13767 27141
= 29013 29005
= 27141 1
+ 28902 51
+ 28905 51
= 29017 1
+ 22012 12565
+ 22005 231
+ 51 28954
= 29020 29021
+ 22034 8
+ 22034 1
+ 5 29024
= 29023 29025
all 29026
spec 34 22012 3729
spec 29027 51 29028
spec 29022 274 29029
+ 22012 7184
+ 22005 2593
= 29032 28954
refl 29031
law 29034
subst 29033 7184 12565 12570 29035
+ 28905 1
+ 22005 1204
= 29037 29038
+ 22034 5
+ 29040 1
= 29041 29023
all 29042
spec 23 22012 3729
spec 29043 274 29044
spec 29039 51 29045
subst 29018 29031 29019 29036 29046
subst 29018 29019 28903 29030 29047
s 28902
= 1 29017
+ 28902 0
s 29051
+ 28905 0
s 29053
= 29054 193
add0 28902
law 29056
refl 29052
law 29058
subst 29055 29051 28902 29057 29059
addS 28902 0
law 29061
subst 29018 29052 29049 29060 29062
refl 29016
law 29064
subst 29050 29016 29049 29063 29065
= 27141 193
= 27140 1
* 7170 274
* 12565 584
= 29070 1
+ 274 22012
spec 12568 22012 12569
+ 18456 22012
+ 17784 22005
+ 1 22005
= 29075 29076
spec 56 274 3729
refl 29074
law 29079
subst 29077 18456 274 29078 29080
= 23132 23134
spec 4106 127 4107
spec 29082 274 29083
subst 29071 29074 29072 29081 29084
subst 29071 29072 28902 29073 29085
= 27140 6949
= 635 1
= 1 7184
= 7184 1
= 6794 193
add0 127
law 29092
refl 7766
law 29094
subst 29091 7765 127 29093 29095
addS 127 0
law 29097
subst 29090 7766 633 29096 29098
refl 7182
law 29100
subst 29089 7182 633 29099 29101
subst 29088 7182 7170 7187 29102
refl 27109
law 29104
subst 29087 633 7170 29103 29105
subst 29068 29069 28902 29086 29106
refl 27110
law 29108
subst 29067 27109 28902 29107 29109
subst 29015 29049 29016 29066 29110
subst 29015 29016 28903 29048 29111
refl 29012
law 29113
subst 29014 27110 28903 29112 29114
= 28775 27146
spec 5703 1 5704
refl 28771
law 29118
subst 29116 8 13 29117 29119
subst 28901 29012 28904 29115 29120
subst 28901 28904 28806 29011 29121
refl 28772
law 29123
subst 28900 28771 28806 29122 29124
subst 28801 28807 28799 28899 29125
subst 28800 28772 28799 29126 29124
+ 28796 28910
+ 12756 127
+ 22032 29129
+ 17 29130
+ 29131 28913
= 29132 1
+ 4458 28795
+ 28793 29134
+ 1 29135
+ 5 29136
+ 2406 29130
+ 23176 29138
+ 5 29139
+ 17 29140
= 29141 1
+ 5 29135
+ 1 29143
+ 17 29139
+ 5 29145
= 29146 8
= 29145 1
+ 5 29134
+ 28793 29149
+ 17 29138
+ 23176 29151
= 29152 28825
+ 17 28832
+ 2406 25
= 29154 29155
+ 5 113
= 15560 29157
all 29158
spec 34 5 3729
spec 29159 4458 29160
spec 29156 28795 29161
refl 29150
law 29163
subst 29153 29149 28797 29162 29164
+ 17 28825
+ 23176 25
= 29166 29167
spec 29159 28793 29160
spec 29168 29134 29169
subst 29148 29150 28798 29165 29170
refl 29144
law 29172
subst 29147 29143 28798 29171 29173
spec 29159 1 29160
spec 32 29135 29175
subst 29142 29144 28799 29174 29176
+ 28795 28910
+ 5 29178
+ 29130 28913
+ 17 29180
= 29181 25
= 29180 1
+ 4458 28794
+ 28793 29184
+ 1 29185
+ 22013 29186
+ 2406 29129
+ 23176 29188
+ 5 29189
+ 22032 29190
= 29191 1
+ 22013 29185
+ 1 29193
+ 22032 29189
+ 5 29195
= 29196 8
= 29195 1
+ 22013 29184
+ 28793 29199
+ 22032 29188
+ 23176 29201
= 29202 28825
+ 22032 28832
+ 22032 1
+ 2406 29205
= 29204 29206
+ 22161 1
+ 5 29208
= 28846 29209
all 29210
spec 34 22013 3729
spec 29211 4458 29212
spec 29207 28794 29213
refl 29200
law 29215
subst 29203 29199 29134 29214 29216
+ 22032 28825
+ 23176 29205
= 29218 29219
spec 29211 28793 29212
spec 29220 29184 29221
subst 29198 29200 29135 29217 29222
refl 29194
law 29224
subst 29197 29193 29135 29223 29225
+ 22032 8
+ 5 29205
= 29227 29228
spec 29211 1 29212
spec 29229 29185 29230
subst 29192 29194 29136 29226 29231
+ 28794 28910
+ 22013 29233
+ 29129 28913
+ 22032 29235
= 29236 29205
= 29235 1
+ 4458 112
+ 28793 29239
+ 1 29240
+ 275 29241
+ 2406 127
+ 23176 29243
+ 5 29244
+ 12756 29245
= 29246 1
+ 275 29240
+ 1 29248
+ 12756 29244
+ 5 29250
= 29251 8
= 29250 1
+ 275 29239
+ 28793 29254
+ 12756 29243
+ 23176 29256
= 29257 28825
+ 12756 28832
+ 2406 28841
= 29259 29260
+ 12837 8
+ 5 21548
= 29262 29263
all 29264
spec 34 275 3729
spec 29265 4458 29266
spec 29261 112 29267
refl 29255
law 29269
subst 29258 29254 29184 29268 29270
+ 12756 28825
+ 23176 28841
= 29272 29273
spec 29265 28793 29266
spec 29274 29239 29275
subst 29253 29255 29185 29271 29276
refl 29249
law 29278
subst 29252 29248 29185 29277 29279
+ 12756 8
+ 5 28841
= 29281 29282
spec 29265 1 29266
spec 29283 29240 29284
subst 29247 29249 29186 29280 29285
+ 112 28910
+ 275 29287
+ 127 28913
+ 12756 29289
= 29290 28841
= 29289 1
+ 112 28909
+ 1 29293
+ 127 28912
+ 5 29295
= 29296 8
= 29295 1
+ 112 4458
+ 28793 29299
+ 127 2406
+ 23176 29301
= 29302 28825
spec 7760 4458 7761
refl 29300
law 29305
subst 29303 29299 29239 29304 29306
+ 127 28825
+ 23176 128
= 29308 29309
+ 274 8
+ 5 2262
= 29311 29312
all 29313
spec 34 112 3729
spec 29314 28793 29315
spec 29310 4458 29316
subst 29298 29300 29240 29307 29317
refl 29294
law 29319
subst 29297 29293 29240 29318 29320
spec 29314 1 29315
spec 7177 28909 29322
subst 29292 29294 29241 29321 29323
refl 29288
law 29325
subst 29291 29287 29241 29324 29326
+ 29129 1
+ 12756 128
= 29328 29329
+ 12837 5
+ 29331 1
= 29332 29262
all 29333
spec 23 275 3729
spec 29334 112 29335
spec 29330 28910 29336
subst 29238 29288 29242 29327 29337
subst 29238 29242 29186 29286 29338
refl 29234
law 29340
subst 29237 29233 29186 29339 29341
+ 29130 1
+ 22032 29328
= 29343 29344
spec 28848 28794 28849
spec 29345 28910 29346
subst 29183 29234 29187 29342 29347
subst 29183 29187 29136 29232 29348
refl 29179
law 29350
subst 29182 29178 29136 29349 29351
+ 29131 1
+ 17 29343
= 29353 29354
spec 15562 28795 15563
spec 29355 28910 29356
subst 29133 29179 29137 29352 29357
subst 29133 29137 28799 29177 29358
+ 28796 27670
+ 29131 28785
= 29361 29353
= 28785 1
* 28903 1
* 28906 5
= 29365 1
* 28902 1
+ 55 29367
* 28905 5
+ 240 29369
= 29370 1
+ 1 29367
+ 5 29369
= 29373 8
= 29369 1
* 22012 1
+ 29376 4622
* 22005 5
+ 29378 4640
= 29379 1
+ 28793 4622
+ 23176 4640
= 29382 28825
refl 29381
law 29384
subst 29383 4622 4458 22532 29385
= 29379 23141
= 29378 1
* 127 4458
* 274 2406
= 29390 1
* 4405 274
* 275 1
* 5 4622
= 29393 29394
spec 85 127 7074
spec 29395 274 29396
* 6303 274
* 7088 584
= 29399 6949
spec 4623 1 4624
refl 29398
law 29402
subst 29400 6303 4405 29401 29403
= 1 29399
spec 14287 1 14288
spec 7091 274 29406
subst 29405 29398 29389 29407 29403
subst 29391 29398 29392 29404 29408
subst 29391 29392 28793 29397 29409
* 127 4622
* 274 4640
= 29412 4622
refl 29411
law 29414
subst 29413 4622 4458 22532 29415
spec 23344 1 23345
subst 29388 29411 29389 29416 29417
subst 29388 29389 28793 29410 29418
refl 29377
law 29420
subst 29387 29376 28793 29419 29421
subst 29380 29381 28909 29386 29422
* 28905 1
+ 23342 4641
= 29424 29425
* 29040 1
+ 23368 59
= 29427 29428
all 29429
spec 80 22012 3729
spec 29430 274 29431
spec 29426 1 29432
subst 29375 29377 28909 29423 29433
refl 29372
law 29435
subst 29374 29367 28909 29434 29436
+ 1 29369
= 29370 29438
refl 29368
law 29440
subst 29439 55 1 4192 29441
subst 29371 29372 28910 29437 29442
* 28906 1
+ 55 29424
= 29444 29445
spec 4106 28902 4107
spec 29446 1 29447
subst 29366 29368 28910 29443 29448
= 28785 64
subst 29450 27110 28903 29112 28788
subst 29363 29364 28910 29449 29451
refl 29360
law 29453
subst 29362 27670 28910 29452 29454
+ 1 28785
= 28791 29456
= 28782 1
= 28782 7759
= 28781 1
= 28781 70
refl 28778
law 29462
subst 29461 27110 28903 29112 29463
subst 29460 28936 28803 28970 29464
refl 28779
law 29466
subst 29459 28778 28803 29465 29467
subst 29458 28828 28796 28860 29468
+ 28779 27670
refl 29470
law 29471
subst 29457 28779 28796 29469 29472
subst 28792 29360 29128 29455 29473
subst 28792 29128 28799 29359 29474
subst 28792 28799 28772 29127 29475
subst 28784 27670 17 28790 29476
subst 28777 28779 584 28780 29477
mp 28773 28774 29478
intro 29479
mp 28770 3729 29480
intro 29481
gen 29482
mp 28765 3729 29483
intro 29484
dne 29485
mp 28762 3729 29486
intro 29487
gen 29488
mp 537 28757 29489
intro 29490
dne 29491
mp 551 28751 29492
intro 29493
intro 29494
intro 29495
gen 29496
gen 29497
gen 29498
gen 29499
gen 29500
mp 561 28744 29501
intro 29502
+ 4750 17
* 738 29504
+ 112 29505
= 29506 1
* 1 11572
* 17 3249
* 1 29509
+ 5 15301
+ 29510 29511
+ 29508 29512
+ 22002 29513
+ 64 29514
* 5 29504
+ 29516 112
* 29517 633
+ 29518 17
= 1 29519
= 29519 1
+ 29510 15301
+ 29508 29522
+ 22002 29523
+ 64 29524
+ 29525 5
* 5 4156
* 127 127
* 112 29528
* 5 29529
+ 112 4156
+ 29530 29531
+ 29527 29532
+ 14222 29533
+ 11562 29534
+ 29535 17
= 29536 1
+ 29524 5
+ 64 29538
+ 29534 17
+ 11562 29540
= 29541 11563
= 29540 1
+ 29523 5
+ 22002 29544
+ 29533 17
+ 14222 29546
= 29547 22068
= 29546 1
+ 29522 5
+ 29508 29550
+ 29532 17
+ 29527 29552
+ 29527 1
= 29553 29554
= 29552 1
+ 15301 5
+ 29510 29557
+ 29531 17
+ 29530 29559
+ 29530 1
= 29560 29561
= 29559 1
+ 5 11572
+ 17 29564
+ 112 25
+ 17 113
= 29566 29567
spec 7178 5 7179
spec 29568 11572 29569
+ 17 22703
+ 4156 17
+ 112 29572
= 29573 113
= 12614 15315
spec 15 11572 3729
spec 29575 5 29576
refl 29571
law 29578
subst 29574 22703 29564 29577 29579
+ 29531 1
+ 112 12614
= 29581 29582
spec 7197 11572 7198
spec 29583 5 29584
subst 29563 29571 29565 29580 29585
subst 29563 29565 29511 29570 29586
refl 29558
law 29588
subst 29562 29557 29511 29587 29589
+ 29532 1
+ 29530 29581
= 29591 29592
* 274 274
* 127 29594
* 17 29595
+ 29596 5
+ 29597 1
+ 29596 8
= 29598 29599
all 29600
spec 23 29510 3729
spec 29601 15301 29602
spec 29593 5 29603
subst 29556 29558 29512 29590 29604
refl 29551
law 29606
subst 29555 29550 29512 29605 29607
+ 29533 1
+ 29527 29591
= 29609 29610
* 17 22012
+ 29612 5
+ 29613 1
+ 29612 8
= 29614 29615
all 29616
spec 23 29508 3729
spec 29617 29522 29618
spec 29611 5 29619
subst 29549 29551 29513 29608 29620
refl 29545
law 29622
subst 29548 29544 29513 29621 29623
+ 29534 1
+ 14222 29609
= 29625 29626
spec 22440 29523 22441
spec 29627 5 29628
subst 29543 29545 29514 29624 29629
refl 29539
law 29631
subst 29542 29538 29514 29630 29632
+ 29535 1
+ 11562 29625
= 29634 29635
spec 23595 29524 23596
spec 29636 5 29637
subst 29537 29539 29515 29633 29638
= 29519 42
= 29518 1
+ 29508 17
+ 64 29642
* 29643 4606
+ 29527 112
+ 11562 29645
* 29646 7170
= 29647 1
+ 64 22002
+ 29649 29523
+ 11562 14222
+ 29651 1
+ 11562 22068
= 29652 29653
spec 23595 22002 23596
spec 29654 29523 29655
* 64 4606
* 29642 4606
+ 29657 29658
* 11562 7170
* 29645 7170
+ 29660 29661
= 29662 1
+ 29649 29658
+ 29651 29661
= 29665 29652
= 29661 1
+ 29508 29510
+ 29668 15301
+ 29527 29530
+ 29670 1
+ 29527 29561
= 29671 29672
spec 29617 29510 29618
spec 29673 15301 29674
* 29508 4606
+ 29676 15309
* 29527 7170
+ 29678 15310
= 29679 1
+ 29668 15309
+ 29670 15310
= 29682 29671
refl 29681
law 29684
subst 29683 15309 15301 15326 29685
= 29679 15577
= 29678 1
* 29508 51
* 29508 112
+ 29689 29690
* 29527 51
* 29527 127
+ 29692 29693
= 29694 1
+ 29508 29690
+ 29527 29693
= 29697 29554
= 29693 1
* 11572 112
* 1 29700
* 4156 127
* 5 29702
= 29703 59
* 112 6303
= 16173 29705
spec 14249 112 14250
spec 29706 112 29707
refl 29701
law 29709
subst 29704 29700 29509 29708 29710
* 29527 1
* 5 16173
= 29712 29713
spec 85 11572 7074
spec 29714 112 29715
subst 29699 29701 29510 29711 29716
refl 29696
law 29718
subst 29698 29690 29510 29717 29719
+ 1 29693
= 29694 29721
spec 53 29508 3729
refl 29691
law 29724
subst 29722 29689 29508 29723 29725
subst 29695 29696 29668 29720 29726
* 29527 231
+ 29692 29712
= 29728 29729
* 29612 8
* 29612 5
* 29612 1
+ 29732 29733
= 29731 29734
all 29735
spec 74 29508 3729
spec 29736 51 29737
spec 29730 112 29738
subst 29688 29691 29668 29727 29739
refl 29677
law 29741
subst 29687 29676 29668 29740 29742
subst 29680 29681 29669 29686 29743
* 29645 1
+ 29712 328
= 29745 29746
* 29613 1
+ 29733 59
= 29748 29749
all 29750
spec 80 29508 3729
spec 29751 17 29752
spec 29747 4606 29753
subst 29667 29677 29669 29744 29754
subst 29667 29669 29523 29675 29755
refl 29664
law 29757
subst 29666 29658 29523 29756 29758
+ 1 29661
= 29662 29760
= 29660 1
* 64 51
+ 29763 22652
* 11562 51
+ 29765 14225
= 29766 1
+ 64 22652
+ 11562 14225
= 29769 11563
refl 29768
law 29771
subst 29770 22652 22002 22695 29772
+ 1 14225
= 29766 29774
spec 53 64 3729
refl 29764
law 29777
subst 29775 29763 64 29776 29778
subst 29767 29768 29649 29773 29779
* 11562 231
+ 29765 22691
= 29781 29782
spec 23558 51 23559
spec 29783 112 29784
subst 29762 29764 29649 29780 29785
refl 29659
law 29787
subst 29761 29657 29649 29786 29788
subst 29663 29664 29650 29759 29789
* 29646 1
+ 22691 29745
= 29791 29792
spec 22707 29642 22708
spec 29793 4606 29794
subst 29648 29659 29650 29790 29795
subst 29648 29650 29525 29656 29796
* 29643 373
* 29646 633
= 29799 29791
refl 29798
law 29801
subst 29800 373 4606 7779 29802
= 29518 15485
= 29517 1
+ 64 29508
+ 29806 17
+ 11562 29527
+ 29808 1
+ 11562 29554
= 29809 29810
spec 23595 29508 23596
spec 29811 17 29812
= 29517 4653
= 29516 1
* 1 29564
* 5 25
+ 11562 59
= 29817 29818
spec 73 5 14872
spec 29819 11572 29820
= 29516 59
= 29504 1
= 29504 42
refl 517
law 29825
subst 29824 421 11572 15367 29826
subst 29823 22703 29564 29577 29827
refl 520
law 29829
subst 29822 517 29564 29828 29830
subst 29815 29816 29806 29821 29831
refl 521
law 29833
subst 29814 520 29806 29832 29834
subst 29805 29807 29643 29813 29835
refl 522
law 29837
subst 29804 521 29643 29836 29838
subst 29641 29798 29644 29803 29839
subst 29641 29644 29525 29797 29840
refl 523
law 29842
subst 29640 522 29525 29841 29843
subst 29521 29526 29515 29639 29844
subst 29520 523 29515 29845 29843
+ 29510 29564
+ 29508 29847
+ 22002 29848
+ 64 29849
+ 17 29850
+ 17 4156
+ 29530 29852
+ 29527 29853
+ 14222 29854
+ 11562 29855
+ 112 29856
= 29857 1
+ 17 29849
+ 64 29859
+ 112 29855
+ 11562 29861
= 29862 11563
= 29861 1
+ 17 29848
+ 22002 29865
+ 112 29854
+ 14222 29867
= 29868 22068
= 29867 1
+ 17 29847
+ 29508 29871
+ 112 29853
+ 29527 29873
= 29874 29554
= 29873 1
+ 29510 29565
+ 112 29852
+ 29530 29878
= 29879 29561
refl 29877
law 29881
subst 29880 29565 29511 29570 29882
+ 112 29561
+ 29530 113
= 29884 29885
spec 7178 29510 7179
spec 29886 29564 29887
subst 29876 29877 29512 29883 29888
refl 29872
law 29890
subst 29875 29871 29512 29889 29891
+ 112 29554
+ 29527 113
= 29893 29894
spec 7178 29508 7179
spec 29895 29847 29896
subst 29870 29872 29513 29892 29897
refl 29866
law 29899
subst 29869 29865 29513 29898 29900
+ 112 22068
+ 14222 113
= 29902 29903
spec 7178 22002 7179
spec 29904 29848 29905
subst 29864 29866 29514 29901 29906
refl 29860
law 29908
subst 29863 29859 29514 29907 29909
+ 112 11563
+ 11562 113
= 29911 29912
spec 7178 64 7179
spec 29913 29849 29914
subst 29858 29860 29515 29910 29915
= 29506 113
= 29505 1
+ 1 2749
+ 51 29919
* 29920 29564
+ 5 5665
+ 51 29922
* 29923 29852
= 29924 1
+ 22002 29668
+ 64 29926
+ 29564 29927
+ 14222 29670
+ 11562 29929
+ 29852 29930
= 29931 1
+ 29510 11572
+ 29508 29933
+ 22002 29934
+ 64 29935
+ 5 29936
+ 29530 4156
+ 29527 29938
+ 14222 29939
+ 11562 29940
+ 17 29941
= 29942 1
+ 5 29935
+ 64 29944
+ 17 29940
+ 11562 29946
= 29947 11563
= 29946 1
+ 5 29934
+ 22002 29950
+ 17 29939
+ 14222 29952
= 29953 22068
= 29952 1
+ 5 29933
+ 29508 29956
+ 17 29938
+ 29527 29958
= 29959 29554
+ 17 29561
+ 29530 25
= 29961 29962
spec 29159 29510 29160
spec 29963 11572 29964
refl 29957
law 29966
subst 29960 29956 29847 29965 29967
+ 17 29554
+ 29527 25
= 29969 29970
spec 29159 29508 29160
spec 29971 29933 29972
subst 29955 29957 29848 29968 29973
refl 29951
law 29975
subst 29954 29950 29848 29974 29976
+ 17 22068
+ 14222 25
= 29978 29979
spec 29159 22002 29160
spec 29980 29934 29981
subst 29949 29951 29849 29977 29982
refl 29945
law 29984
subst 29948 29944 29849 29983 29985
+ 17 11563
+ 11562 25
= 29987 29988
spec 29159 64 29160
spec 29989 29935 29990
subst 29943 29945 29850 29986 29991
+ 11572 29927
+ 5 29993
+ 4156 29930
+ 17 29995
= 29996 25
= 29995 1
+ 11572 29926
+ 64 29999
+ 4156 29929
+ 11562 30001
= 30002 11563
= 30001 1
+ 11572 29668
+ 22002 30005
+ 4156 29670
+ 14222 30007
= 30008 22068
= 30007 1
+ 11572 29510
+ 29508 30011
+ 4156 29530
+ 29527 30013
= 30014 29554
spec 29575 29510 29576
refl 30012
law 30017
subst 30015 30011 29933 30016 30018
+ 4156 29554
+ 29527 12614
= 30020 30021
+ 22012 8
+ 22012 1
+ 5 30024
= 30023 30025
all 30026
spec 34 11572 3729
spec 30027 29508 30028
spec 30022 29510 30029
subst 30010 30012 29934 30019 30030
refl 30006
law 30032
subst 30009 30005 29934 30031 30033
+ 4156 22068
+ 14222 12614
= 30035 30036
spec 30027 22002 30028
spec 30037 29668 30038
subst 30004 30006 29935 30034 30039
refl 30000
law 30041
subst 30003 29999 29935 30040 30042
+ 4156 11563
+ 11562 12614
= 30044 30045
spec 30027 64 30028
spec 30046 29926 30047
subst 29998 30000 29936 30043 30048
refl 29994
law 30050
subst 29997 29993 29936 30049 30051
+ 29852 1
+ 17 12614
= 30053 30054
spec 15562 11572 15563
spec 30055 29927 30056
subst 29932 29994 29937 30052 30057
subst 29932 29937 29850 29992 30058
* 51 29564
* 29919 29564
+ 30060 30061
* 51 29852
* 29922 29852
+ 30063 30064
= 30065 1
+ 29564 30061
+ 29852 30064
= 30068 30053
= 30064 1
+ 22002 29510
+ 29806 30071
+ 14222 29530
+ 29808 30073
= 30074 1
+ 29508 30071
+ 64 30076
+ 29527 30073
+ 11562 30078
= 30079 11563
+ 29527 22068
+ 14222 29554
= 30081 30082
+ 29612 1
+ 5 30084
= 29615 30085
all 30086
spec 34 29508 3729
spec 30087 22002 30088
spec 30083 29510 30089
refl 30077
law 30091
subst 30080 30076 29926 30090 30092
spec 29811 30071 29812
subst 30075 30077 29927 30093 30094
* 2749 29564
+ 29816 30096
* 5 29852
* 5665 29852
+ 30098 30099
= 30100 1
+ 29806 30096
+ 29808 30099
= 30103 29809
= 30099 1
* 2749 5
* 2749 11572
+ 30106 30107
* 5665 4156
+ 14268 30109
= 30110 1
+ 22002 30107
+ 14222 30109
= 30113 22068
= 30109 1
* 112 11572
* 1 30116
* 127 4156
* 5 30118
= 30119 59
= 30118 1
* 421 112
* 4750 127
= 30123 4405
refl 30122
law 30125
subst 30124 421 11572 15367 30126
= 1 30123
* 4750 1
* 127 328
= 30129 30130
spec 7092 17 7093
spec 30131 112 30132
subst 30128 30122 30116 30133 30126
subst 30121 30122 29700 30127 30134
subst 30121 29700 29509 29708 30135
refl 30117
law 30137
subst 30120 30116 29509 30136 30138
spec 7073 11572 7075
subst 30115 30117 29510 30139 30140
refl 30112
law 30142
subst 30114 30107 29510 30141 30143
+ 1 30109
= 30110 30145
= 14268 1
* 1 148
= 14262 59
refl 30148
law 30150
subst 30149 148 2812 7596 30151
spec 7073 5 7075
subst 30147 30148 22002 30152 30153
refl 30108
law 30155
subst 30146 30106 22002 30154 30156
subst 30111 30112 30071 30144 30157
* 5665 25
+ 14268 7071
= 30159 30160
* 5632 8
* 5632 5
+ 30163 14269
= 30162 30164
all 30165
spec 74 2749 3729
spec 30166 5 30167
spec 30161 11572 30168
subst 30105 30108 30071 30158 30169
refl 30102
law 30171
subst 30104 30096 30071 30170 30172
+ 1 30099
= 30100 30174
refl 30097
law 30176
subst 30175 29816 29806 29821 30177
subst 30101 30102 30072 30173 30178
* 29922 1
+ 59 7071
= 30180 30181
spec 79 2749 15374
spec 30182 29564 30183
subst 30070 30097 30072 30179 30184
subst 30070 30072 29927 30095 30185
refl 30067
law 30187
subst 30069 30061 29927 30186 30188
+ 1 30064
= 30065 30190
= 30063 1
* 51 11572
+ 240 30193
* 51 4156
+ 5669 30195
= 30196 1
+ 5 30193
+ 17 30195
= 30199 25
spec 56 11572 3729
refl 30198
law 30202
subst 30200 30193 11572 30201 30203
+ 1 30195
= 30196 30205
refl 30194
law 30207
subst 30206 240 5 5723 30208
subst 30197 30198 29564 30204 30209
* 51 25
+ 5669 55
= 30211 30212
spec 4086 5 4087
spec 30213 11572 30214
subst 30192 30194 29564 30210 30215
refl 30062
law 30217
subst 30191 30060 29564 30216 30218
subst 30066 30067 29928 30189 30219
* 29923 1
+ 55 30180
= 30221 30222
spec 4106 29919 4107
spec 30223 29564 30224
subst 29925 30062 29928 30220 30225
subst 29925 29928 29850 30059 30226
* 29920 517
* 29923 29504
= 30229 30221
refl 30228
law 30231
subst 30230 517 29564 29828 30232
* 1 29504
= 29505 30234
= 738 1
+ 29919 51
+ 29922 51
= 30238 1
+ 51 2749
+ 1 30240
spec 15402 2749 15404
+ 2749 51
+ 1 30243
+ 5665 51
+ 5 30245
= 30246 8
+ 5665 1
+ 1 5665
= 30248 30249
spec 15 2749 3729
spec 30250 51 30251
refl 30244
law 30253
subst 30247 30243 30240 30252 30254
+ 29922 1
+ 5 30248
= 30256 30257
spec 22 2749 15414
spec 30258 51 30259
subst 30239 30244 30241 30255 30260
subst 30239 30241 29920 30242 30261
s 29919
= 1 30238
+ 29919 0
s 30265
+ 29922 0
s 30267
= 30268 193
add0 29919
law 30270
refl 30266
law 30272
subst 30269 30265 29919 30271 30273
addS 29919 0
law 30275
subst 30239 30266 30263 30274 30276
refl 30237
law 30278
subst 30264 30237 30263 30277 30279
= 738 193
= 640 1
* 4606 1
* 7170 5
= 30284 1
+ 55 328
+ 240 5770
= 30287 1
+ 1 328
+ 5 5770
= 30290 8
refl 30289
law 30292
subst 30291 328 2749 7080 30293
+ 1 5770
= 30287 30295
refl 30286
law 30297
subst 30296 55 1 4192 30298
subst 30288 30289 29919 30294 30299
spec 7752 1 7753
subst 30285 30286 29919 30300 30301
= 640 64
refl 378
law 30304
subst 30303 373 4606 7779 30305
subst 30282 30283 29919 30302 30306
refl 516
law 30308
subst 30281 378 29919 30307 30309
subst 30236 30263 30237 30280 30310
subst 30236 30237 29920 30262 30311
refl 518
law 30313
subst 30235 516 29920 30312 30314
subst 29918 30228 29921 30233 30315
subst 29918 29921 29850 30227 30316
refl 519
law 30318
subst 29917 518 29850 30317 30319
subst 29507 29851 29515 29916 30320
subst 29507 29515 523 29846 30321
gen 30322
gen 30323
gen 30324
gen 30325
mp 528 29503 30326
intro 30327
imp 495 28372
all 30329
imp 30330 89
all 30331
imp 30332 89
imp 204 30333
all 30334
spec 30334 1 3729
spec 92 1 3729
mp 92 30336 30337
intro 30338
imp 377 28372
all 30340
imp 30341 89
all 30342
imp 30343 89
imp 451 30344
imp 30334 30345
all 30346
imp 1330 506
all 30348
imp 30349 89
all 30350
imp 30351 89
imp 97 30352
ind 30334
* 6 112
s 30355
* 30356 1
* 260 0
s 30358
= 30357 30359
imp 30360 89
all 30361
imp 30362 89
imp 1330 30363
all 30364
spec 30350 0 3729
spec 181 1 3729
imp 97 186
imp 258 30368
all 24889
spec 125 193 3729
spec 30370 0 30371
spec 30369 1 30372
mp 1330 30373 3729
mp 97 30374 7475
mp 180 30367 30375
intro 30376
dne 30377
intro 30378
gen 30379
mp 30365 30366 30380
intro 30381
intro 30382
mp 30353 30354 30383
spec 27629 5 27630
mp 102 30385 27632
mp 451 30386 3729
mp 204 3729 30387
* 27141 17
s 30389
= 28382 30390
imp 30391 89
all 30392
imp 30393 89
imp 20046 30394
all 30395
imp 30396 89
all 30397
imp 30398 89
* 456 5
= 30400 28544
imp 30401 89
all 30402
imp 30403 89
imp 30404 89
all 30405
* 586 5
= 30407 28555
imp 30408 89
all 30409
imp 30410 89
imp 30411 89
all 30412
imp 30413 89
imp 20009 30414
imp 19842 30415
imp 27139 30416
imp 3133 30417
imp 8522 27185
imp 235 30419
all 30420
* 757 5
s 28580
= 30422 30423
imp 30424 89
all 30425
imp 30426 89
imp 30427 89
all 30428
imp 30429 89
imp 451 30430
imp 18810 30431
imp 30421 30432
imp 5920 30433
all 30434
= 59 762
imp 30436 89
all 30437
imp 30438 89
imp 436 30439
imp 235 30440
all 30441
* 790 5
* 26494 1
s 30444
= 30443 30445
imp 30446 89
all 30447
imp 30448 89
imp 30449 89
all 30450
imp 30451 89
imp 451 30452
imp 447 30453
imp 30442 30454
imp 5980 30455
all 30456
all 30457
spec 472 112 3729
spec 30458 17 30459
spec 30435 17 30460
spec 30418 5 30461
mp 432 30462 3729
mp 443 30463 3729
mp 18475 30464 18496
mp 812 30465 3729
= 7 635
imp 30467 89
all 30468
imp 30469 89
* 28684 17
s 30471
= 28712 30472
imp 30473 89
all 30474
imp 30475 89
imp 30470 30476
all 30477
imp 30478 89
all 30479
imp 30480 89
= 7 861
imp 30482 89
all 30483
imp 30484 89
* 27382 1
* 27413 17
s 30487
= 30486 30488
imp 30489 89
all 30490
imp 30491 89
imp 30485 30492
all 30493
imp 30494 89
all 30495
imp 30496 89
* 127 30472
+ 30498 17
* 28684 30499
s 30500
= 28712 30501
imp 30502 89
all 30503
imp 30504 89
imp 30470 30505
all 30506
* 17 28544
+ 30508 1
spec 30495 30509 3729
* 790 1
= 30511 5
imp 30512 89
all 30513
imp 30514 89
s 28785
* 28431 30516
* 112 30516
+ 30518 5
* 27141 30519
s 30520
= 1 30501
* 28684 1
s 30523
* 127 30524
+ 30525 1
* 28684 30526
s 30527
* 28686 30524
= 30528 30529
* 27413 1
s 30531
* 5 30532
+ 30533 1
* 27413 30534
s 30535
* 27413 5
s 30537
* 30538 30532
= 30536 30539
all 30540
spec 483 27141 3729
spec 30541 112 30542
spec 30530 5 30543
refl 30521
law 30545
subst 30522 30521 30517 30544 30546
imp 12754 89
* 28686 30472
= 28712 30549
imp 30550 89
all 30551
imp 30552 89
* 27413 274
s 30554
= 30511 30555
imp 30556 89
all 30557
imp 30558 89
* 30555 5
= 30511 30560
imp 30561 89
all 30562
imp 30563 89
imp 30559 30564
= 28636 17
imp 30566 89
all 30567
imp 30568 89
= 28636 69
imp 30570 89
all 30571
imp 30572 89
imp 30569 30573
all 30574
* 193 584
s 30576
spec 339 30577 3729
spec 30575 28431 30578
spec 30565 30516 30579
= 7 274
imp 30581 89
all 30582
imp 30583 89
= 30486 30555
imp 30585 89
all 30586
imp 30587 89
imp 5423 30588
spec 30589 1 3729
spec 209 127 28328
spec 342 1 3729
spec 341 127 30592
mp 30470 30593 3729
mp 15756 30591 30594
mp 30548 30595 3729
mp 30584 30590 30596
mp 28716 30580 30597
mp 30553 3729 30598
intro 30599
* 27413 112
s 30601
* 30555 30602
= 30486 30603
imp 30604 89
all 30605
imp 30606 89
subst 4344 1 127 3729 4364
* 861 762
s 30609
* 30610 1
= 30611 5
imp 30612 89
all 30613
imp 30614 89
* 30516 28431
= 1 30549
* 28686 1
* 1 28686
= 30618 30619
spec 66 28431 3729
spec 30620 30516 30621
refl 30517
law 30623
subst 30617 30517 30616 30622 30624
* 26464 1
= 30626 30472
imp 30627 89
all 30628
imp 30629 89
= 30611 30602
imp 30631 89
all 30632
imp 30633 89
* 30602 5
= 30611 30635
imp 30636 89
all 30637
imp 30638 89
imp 30634 30639
* 1038 795
s 30641
* 30642 1
= 30643 17
imp 30644 89
all 30645
imp 30646 89
= 30643 69
imp 30648 89
all 30649
imp 30650 89
imp 30647 30651
all 30652
spec 339 26435 3729
spec 30653 30516 30654
spec 30640 28431 30655
* 26435 17
= 30657 30516
spec 30628 17 3729
mp 30658 30659 3729
intro 30660
mp 30630 30656 30661
subst 30615 30616 30517 30625 30662
subst 30607 127 1 30608 30663
mp 30553 3729 30664
intro 30665
mp 30548 30600 30666
intro 30667
dne 30668
subst 30515 30517 30521 30547 30669
intro 30670
gen 30671
mp 30507 30510 30672
intro 30673
mp 30497 3729 30674
intro 30675
gen 30676
mp 30403 3729 30677
intro 30678
dne 30679
mp 30481 3729 30680
intro 30681
gen 30682
mp 30406 30466 30683
intro 30684
dne 30685
mp 30399 3729 30686
intro 30687
gen 30688
mp 30332 30388 30689
intro 30690
dne 30691
intro 30692
intro 30693
gen 30694
mp 30347 30384 30695
mp 30335 30339 30696
intro 30697
intro 30698
gen 30699
gen 30700
mp 515 30328 30701
intro 30702
* 17 7551
+ 30704 5
* 112 30705
s 30706
= 30707 1
* 17 17
* 5 30709
* 1 30710
+ 7756 11562
+ 30711 30712
+ 51 30713
s 421
* 30715 7551
= 1 30716
= 30716 1
+ 51 11562
+ 51 7756
* 30719 30720
+ 51 11572
* 30722 7585
= 30723 1
+ 30711 11562
+ 30720 30725
* 5 29509
+ 30727 11572
+ 7585 30728
= 30729 1
+ 7756 30725
+ 51 30731
+ 2812 30728
+ 51 30733
= 30734 231
+ 30727 1
+ 2812 30736
+ 30727 14814
= 30737 30738
+ 4599 8
+ 5 7589
= 30740 30741
all 30742
spec 34 7756 3729
spec 30743 30711 30744
spec 30739 11562 30745
refl 30732
law 30747
subst 30735 30731 30713 30746 30748
+ 7585 1
+ 51 14814
= 30750 30751
spec 3979 7756 3980
spec 30752 30725 30753
subst 30730 30732 30714 30749 30754
* 51 30720
* 11562 30720
+ 30756 30757
* 51 7585
* 11572 7585
+ 30759 30760
= 30761 1
+ 30720 30757
+ 7585 30760
= 30764 30750
= 30760 1
+ 11562 30711
+ 1 11572
= 11577 30768
spec 15 11562 3729
spec 30769 30711 30770
* 11562 7756
+ 29765 30772
* 11572 51
* 11572 2812
+ 30774 30775
= 30776 1
+ 11562 30772
+ 11572 30775
= 30779 11577
= 30775 1
* 1 30709
* 5 30782
* 5 3249
* 17 30784
= 30785 1
* 64 30709
spec 22693 30709 22694
* 59 30709
* 69 3249
* 1 3249
= 30790 30791
refl 30789
law 30793
subst 30792 59 64 22729 30794
= 1 30790
spec 84 30709 22734
subst 30796 30789 30783 30797 30794
subst 30786 30789 30787 30795 30798
subst 30786 30787 30711 30788 30799
* 17 7756
* 5 30801
* 112 2812
* 17 30803
= 30804 70
= 30803 1
* 7756 17
spec 14820 17 14821
* 70 17
* 148 112
= 30810 2749
refl 30809
law 30812
subst 30811 70 7756 14826 30813
= 1 30810
spec 14231 17 14831
subst 30815 30809 30801 30816 30813
subst 30806 30809 30807 30814 30817
subst 30806 30807 30782 30808 30818
refl 30802
law 30820
subst 30805 30801 30782 30819 30821
spec 14228 7756 14234
subst 30781 30802 30783 30822 30823
subst 30781 30783 30711 30800 30824
refl 30778
law 30826
subst 30780 30772 30711 30825 30827
+ 1 30775
= 30776 30829
spec 53 11562 3729
refl 30773
law 30832
subst 30830 29765 11562 30831 30833
subst 30777 30778 30767 30828 30834
* 11572 231
+ 30774 14226
= 30836 30837
* 4156 8
* 4156 5
+ 30840 16173
= 30839 30841
all 30842
spec 74 11562 3729
spec 30843 51 30844
spec 30838 7756 30845
subst 30766 30773 30767 30835 30846
subst 30766 30767 30725 30771 30847
refl 30763
law 30849
subst 30765 30757 30725 30848 30850
+ 1 30760
= 30761 30852
= 30759 1
* 51 7756
+ 4065 30855
* 51 2812
+ 4065 30857
= 30858 1
+ 51 30855
+ 51 30857
= 30861 231
spec 56 7756 3729
refl 30860
law 30864
subst 30862 30855 7756 30863 30865
+ 1 30857
= 30858 30867
refl 30856
law 30869
subst 30868 4065 51 4070 30870
subst 30859 30860 30720 30866 30871
spec 4082 7756 4088
subst 30854 30856 30720 30872 30873
refl 30758
law 30875
subst 30853 30756 30720 30874 30876
subst 30762 30763 30726 30851 30877
* 30722 1
+ 55 14226
= 30879 30880
spec 4106 11562 4107
spec 30881 30720 30882
subst 30724 30758 30726 30878 30883
subst 30724 30726 30714 30755 30884
* 30719 474
* 30722 7551
= 30887 30879
= 7551 1
+ 7756 51
+ 1 2812
= 14814 30891
spec 15 7756 3729
spec 30892 51 30893
s 7756
= 1 7588
= 7588 1
+ 7756 0
s 30898
= 7607 193
add0 7756
law 30901
refl 30899
law 30903
subst 30900 30898 7756 30902 30904
addS 7756 0
law 30906
subst 30897 30899 30895 30905 30907
refl 30890
law 30909
subst 30896 30890 30895 30908 30910
= 7551 193
refl 474
law 30913
subst 30912 70 7756 14826 30914
subst 30889 30895 30890 30911 30915
subst 30889 30890 30720 30894 30916
refl 30886
law 30918
subst 30888 474 30720 30917 30919
* 1 7551
= 30716 30921
= 30715 1
+ 11562 51
spec 30769 51 30770
s 11562
+ 11572 51
= 1 30927
= 30927 1
+ 11562 0
s 30930
+ 11572 0
s 30932
= 30933 193
add0 11562
law 30935
refl 30931
law 30937
subst 30934 30930 11562 30936 30938
addS 11562 0
law 30940
subst 30929 30931 30926 30939 30941
refl 30924
law 30943
subst 30928 30924 30926 30942 30944
= 30715 193
refl 479
law 30947
subst 30946 69 11562 14241 30948
subst 30923 30926 30924 30945 30949
subst 30923 30924 30719 30925 30950
refl 480
law 30952
subst 30922 479 30719 30951 30953
subst 30718 30886 30721 30920 30954
subst 30718 30721 30714 30885 30955
subst 30717 480 30714 30956 30953
+ 30713 51
+ 2812 11572
+ 30727 30959
+ 30960 51
= 30961 1
+ 51 30712
+ 30711 30963
+ 30727 231
+ 51 30736
= 30965 30966
* 17 29529
+ 30968 8
+ 30968 1
+ 5 30970
= 30969 30971
all 30972
spec 34 30711 3729
spec 30973 51 30974
spec 30967 30712 30975
+ 30712 51
+ 30711 30977
+ 30959 51
+ 30727 30979
= 30980 30736
= 30979 1
+ 7756 30719
+ 2812 231
= 30984 30751
spec 30743 51 30744
spec 30985 11562 30986
+ 7756 30924
+ 2812 30927
= 30989 14814
refl 30988
law 30991
subst 30990 30924 30719 30925 30992
+ 30959 1
+ 2812 11577
= 30994 30995
+ 4599 5
+ 30997 1
= 30998 30740
all 30999
spec 23 7756 3729
spec 31000 11562 31001
spec 30996 51 31002
subst 30982 30988 30983 30993 31003
subst 30982 30983 30963 30987 31004
refl 30978
law 31006
subst 30981 30977 30963 31005 31007
+ 30960 1
+ 30727 30994
= 31009 31010
+ 30968 5
+ 31012 1
= 31013 30969
all 31014
spec 23 30711 3729
spec 31015 30712 31016
spec 31011 51 31017
subst 30962 30978 30964 31008 31018
subst 30962 30964 30714 30976 31019
s 30713
= 1 30961
+ 30713 0
s 31023
+ 30960 0
s 31025
= 31026 193
add0 30713
law 31028
refl 31024
law 31030
subst 31027 31023 30713 31029 31031
addS 30713 0
law 31033
subst 30962 31024 31021 31032 31034
refl 30958
law 31036
subst 31022 30958 31021 31035 31037
= 30707 193
= 30706 1
* 1 11562
+ 31041 5
+ 1 31042
* 17 31043
* 5 11572
+ 31045 17
+ 5 31046
* 112 31047
= 31048 1
* 17 31042
+ 70 31050
* 112 31046
+ 148 31052
= 31053 1
+ 7756 31050
+ 2812 31052
= 31056 14814
= 31052 1
* 17 31041
+ 31059 69
* 112 31045
+ 31061 421
= 31062 1
+ 30711 69
+ 30727 421
= 31065 30736
refl 31064
law 31067
subst 31066 69 11562 14241 31068
+ 1 421
= 31062 31070
= 31061 1
* 17 11562
* 1 31073
* 5 30116
= 31075 59
= 30116 1
* 11562 17
spec 14228 17 14234
* 69 17
= 30122 2749
refl 31080
law 31082
subst 31081 69 11562 14241 31083
= 1 30122
spec 14248 17 14251
subst 31085 31080 31073 31086 31083
subst 31077 31080 31078 31084 31087
subst 31077 31078 30710 31079 31088
refl 31074
law 31090
subst 31076 31073 30710 31089 31091
* 7756 11562
spec 14820 11562 14821
* 70 11562
* 148 11572
= 31096 29508
refl 31095
law 31098
subst 31097 70 7756 14826 31099
= 1 31096
spec 14231 11562 14831
subst 31101 31095 31059 31102 31099
subst 31072 31095 31093 31100 31103
subst 31072 31093 31074 31094 31104
subst 31072 31074 30711 31092 31105
refl 31060
law 31107
subst 31071 31059 30711 31106 31108
subst 31063 31064 30725 31069 31109
+ 31045 1
* 112 31111
+ 31061 328
= 31112 31113
spec 14851 31041 14852
spec 31114 5 31115
subst 31058 31060 30725 31110 31116
refl 31055
law 31118
subst 31057 31050 30725 31117 31119
+ 1 31052
= 31053 31121
refl 31051
law 31123
subst 31122 70 7756 14826 31124
subst 31054 31055 30731 31120 31125
spec 14847 31042 14853
subst 31049 31051 30731 31126 31127
subst 31049 30731 30713 30746 31128
= 30706 328
= 30705 1
+ 31042 1
+ 31046 5
= 31133 1
+ 31041 13
+ 31045 8
+ 5 31111
= 31136 31137
* 17 4156
+ 31139 8
+ 31139 1
+ 5 31141
= 31140 31142
all 31143
spec 34 31041 3729
spec 31144 1 31145
spec 31138 5 31146
+ 31041 8
+ 31045 18
= 31149 31111
refl 31148
law 31151
subst 31150 8 13 29117 31152
+ 31046 1
+ 31045 25
= 31154 31155
+ 31139 5
+ 31157 1
= 31158 31140
all 31159
spec 23 31041 3729
spec 31160 5 31161
spec 31156 1 31162
subst 31134 31148 31135 31153 31163
subst 31134 31135 31043 31147 31164
= 30705 13
= 30704 1
* 5 30720
* 17 7585
= 31169 1
+ 5 31041
spec 5703 31041 5704
* 5 7756
+ 2844 31173
* 17 2812
+ 15312 31175
= 31176 1
+ 5 31173
+ 17 31175
= 31179 25
= 31175 1
* 64 17
spec 22693 17 22694
* 59 17
* 69 112
= 31185 2749
refl 31184
law 31187
subst 31186 59 64 22729 31188
= 1 31185
spec 84 17 22734
subst 31190 31184 31173 31191 31188
subst 31181 31184 31182 31189 31192
subst 31181 31182 31041 31183 31193
refl 31178
law 31195
subst 31180 31173 31041 31194 31196
+ 1 31175
= 31176 31198
refl 31174
law 31200
subst 31199 2844 5 6883 31201
subst 31177 31178 31171 31197 31202
spec 15588 7756 15591
subst 31170 31174 31171 31203 31204
subst 31170 31171 31042 31172 31205
= 30704 70
refl 475
law 31208
subst 31207 474 30720 30917 31209
subst 31167 31168 31042 31206 31210
refl 476
law 31212
subst 31166 475 31042 31211 31213
subst 31131 31132 31043 31165 31214
refl 477
law 31216
subst 31130 476 31043 31215 31217
subst 31040 31044 30713 31129 31218
refl 478
law 31220
subst 31039 477 30713 31219 31221
subst 30708 31021 30958 31038 31222
subst 30708 30958 30714 31020 31223
subst 30708 30714 480 30957 31224
gen 31225
gen 31226
gen 31227
mp 484 30703 31228
intro 31229
* 25291 5
* 26435 1
s 31232
= 31231 31233
imp 31234 89
all 31235
imp 31236 89
imp 31237 89
all 31238
imp 31239 89
= 58 274
imp 31241 89
all 31242
spec 27138 193 3729
spec 314 1 3729
mp 314 31244 31245
imp 707 186
imp 27025 31247
spec 30370 17 30371
spec 31248 112 31249
+ 193 5
= 31251 17
spec 493 5 3729
+ 6 17
= 31254 1
+ 51 13
+ 168 5
= 1 31257
= 31257 1
+ 4604 5
= 31260 1
+ 51 18
= 31262 231
refl 3977
law 31264
subst 31263 8 13 29117 31265
+ 4604 1
+ 51 25
= 31267 31268
spec 3979 5 3980
spec 31269 1 31270
subst 31261 3977 31256 31266 31271
= 31257 13
refl 7
law 31274
subst 31273 6 3975 5730 31275
subst 31259 3976 31256 31272 31276
subst 31258 7 31256 31277 31275
+ 231 5
spec 3979 1 3980
spec 3978 5 31280
= 31254 42
= 6 1
spec 14 51 13781
= 1 5702
= 5702 1
s 18034
= 5709 193
refl 31287
law 31289
subst 31288 18034 1 18048 31290
addS 1 0
law 31292
subst 31286 31287 193 31291 31293
refl 7594
law 31295
subst 31285 7594 193 31294 31296
subst 31283 7594 231 31284 31297
refl 31251
law 31299
subst 31282 193 231 31298 31300
subst 31255 31279 31256 31281 31301
subst 31255 31256 7 31278 31302
subst 31255 7 17 3729 31303
mp 31252 31253 31304
intro 31305
mp 495 31250 31306
mp 1870 31307 3729
mp 20009 31246 31308
* 27276 5
s 30626
= 31310 31311
imp 31312 89
all 31313
imp 31314 89
imp 31315 89
all 31316
imp 31317 89
* 25291 1
* 25290 25290
* 25290 31320
s 31321
= 31319 31322
imp 31323 89
all 31324
= 231 25290
imp 31326 89
all 31327
imp 31328 89
spec 419 452 3729
spec 20752 274 20753
mp 20742 31331 20755
mp 5920 31332 3729
mp 31329 31330 31333
* 635 762
s 31335
* 31336 5
s 30611
= 31337 31338
imp 31339 89
all 31340
imp 31341 89
imp 31342 89
all 31343
imp 31344 89
* 633 27275
* 7514 31346
+ 31347 5
* 27276 31348
= 31349 31311
imp 31350 89
all 31351
imp 31352 89
* 373 25290
* 2471 31354
+ 31355 1
spec 31343 31356 3729
* 25291 31356
* 26435 31355
s 31359
= 31358 31360
spec 31351 31355 3729
= 31349 1
* 25291 31355
+ 31364 31319
* 27276 31347
+ 31366 31310
= 31367 1
+ 31364 31322
* 27275 27275
* 27275 31370
s 31371
+ 31366 31372
= 31373 1
* 585 31355
s 31375
+ 31364 31376
* 26373 31347
s 31378
+ 31366 31379
= 31380 1
+ 25291 585
* 31382 31355
s 31383
+ 27276 26373
* 31385 31347
s 31386
* 1 31347
s 31388
= 31387 31389
= 1 26464
= 26464 1
+ 373 168
* 31393 584
s 31394
+ 633 373
* 31396 591
s 31397
= 31398 1
+ 25290 585
s 31400
= 1 31385
+ 27276 1
+ 27275 1
s 31404
= 31403 31405
spec 11 25290 3729
spec 31406 585 31407
refl 31382
law 31409
subst 31402 31382 31401 31408 31410
= 31398 193
* 31396 1
+ 643 378
= 31413 31414
+ 635 5
* 31416 1
+ 20883 59
= 31417 31418
all 31419
spec 80 373 3729
spec 31420 168 31421
spec 31415 584 31422
refl 31395
law 31424
subst 31412 31394 31400 31423 31425
subst 31399 31401 31382 31411 31426
s 6969
= 26464 31428
s 1555
= 1 31396
addS 373 17
law 31432
refl 31393
law 31434
subst 31431 31393 31430 31433 31435
= 635 193
+ 633 112
= 1 31438
refl 1555
law 31440
subst 31439 1555 127 3729 31441
refl 633
law 31443
subst 31437 127 1555 31442 31444
subst 29088 31430 31393 31436 31445
refl 26435
law 31447
subst 31429 633 31393 31446 31448
subst 31392 31395 31382 31427 31449
subst 31391 26435 31382 31450 31448
refl 31384
law 31452
subst 31390 31382 26435 31451 31453
+ 31364 31375
s 31455
+ 31366 31378
s 31457
= 31458 193
= 1 31386
* 31385 1
* 27276 1
* 26373 1
+ 31462 31463
= 31461 31464
+ 31336 5
* 31466 1
* 31336 1
+ 31468 59
= 31467 31469
all 31470
spec 80 25291 3729
spec 31471 585 31472
spec 31465 31355 31473
refl 31383
law 31475
subst 31460 31383 31455 31474 31476
refl 31456
law 31478
subst 31459 31455 31383 31477 31479
addS 31364 31375
law 31481
subst 31381 31456 31384 31480 31482
subst 31381 31384 31360 31454 31483
+ 31366 193
= 31373 31485
= 1 31378
= 31378 1
* 168 2471
* 584 31354
* 31489 31490
* 591 31346
* 1 31492
= 31493 31371
* 373 7514
= 1 31495
= 31495 1
* 373 909
* 633 25057
= 31499 643
refl 31498
law 31501
subst 31500 909 584 3729 31502
+ 31045 2812
+ 11562 31504
+ 5 31505
= 1 31499
= 31499 1
+ 5 11562
* 4606 31509
* 7170 15301
= 31511 1
+ 31509 31504
+ 15301 1
+ 17 11577
= 31514 31515
spec 15562 11562 15563
spec 31516 31504 31517
* 51 31509
* 112 31509
+ 31519 31520
* 51 15301
* 127 15301
+ 31522 31523
= 31524 1
+ 31509 31520
+ 15301 31523
= 31527 31514
= 31523 1
+ 2812 31045
spec 7591 31045 7592
* 112 11562
+ 148 31532
* 127 11572
+ 146 31534
= 31535 1
+ 2812 31532
+ 4599 31534
= 31538 7589
= 31534 1
* 5 421
* 17 4750
= 31542 70
refl 31541
law 31544
subst 31543 421 11572 15367 31545
* 2812 17
* 4599 1
* 17 6303
= 31548 31549
spec 14232 112 14233
spec 31550 17 31551
* 148 17
* 146 112
= 31554 2749
refl 31553
law 31556
subst 31555 148 2812 7596 31557
= 1 31554
* 146 1
* 127 70
= 31560 31561
spec 7092 5 7093
spec 31562 17 31563
subst 31559 31553 31532 31564 31557
subst 31540 31553 31547 31558 31565
subst 31540 31547 31541 31552 31566
subst 31540 31541 31045 31546 31567
refl 31537
law 31569
subst 31539 31532 31045 31568 31570
+ 1 31534
= 31535 31572
refl 31533
law 31574
subst 31573 148 2812 7596 31575
subst 31536 31537 31530 31571 31576
* 127 25
+ 146 6303
= 31578 31579
spec 9784 5 9785
spec 31580 11562 31581
subst 31529 31533 31530 31577 31582
subst 31529 31530 31504 31531 31583
refl 31526
law 31585
subst 31528 31520 31504 31584 31586
+ 1 31523
= 31524 31588
= 31522 1
* 51 11562
+ 240 31591
+ 5669 30193
= 31593 1
+ 5 31591
+ 17 30193
= 31596 25
spec 56 11562 3729
refl 31595
law 31599
subst 31597 31591 11562 31598 31600
+ 1 30193
= 31593 31602
refl 31592
law 31604
subst 31603 240 5 5723 31605
subst 31594 31595 31509 31601 31606
spec 30213 11562 30214
subst 31590 31592 31509 31607 31608
refl 31521
law 31610
subst 31589 31519 31509 31609 31611
subst 31525 31526 31513 31587 31612
spec 7752 31509 7753
subst 31512 31521 31513 31613 31614
subst 31512 31513 31506 31518 31615
* 4606 909
* 7170 25057
= 31618 7750
= 25057 1
* 4604 5
* 4606 17
= 31622 1
+ 240 69
+ 5669 421
= 31625 1
+ 5 69
+ 17 421
= 31628 25
refl 31627
law 31630
subst 31629 69 11562 14241 31631
= 31625 31070
refl 31624
law 31634
subst 31633 240 5 5723 31635
subst 31626 31627 31509 31632 31636
= 30283 30286
spec 4106 17 4107
spec 31638 5 31639
subst 31623 31624 31509 31637 31640
= 25057 7756
refl 909
law 31643
subst 31642 168 4604 4676 31644
subst 31620 31621 31509 31641 31645
refl 31617
law 31647
subst 31619 909 31509 31646 31648
* 1 25057
= 31499 31650
subst 31651 373 4606 7779 31502
subst 31508 31617 31510 31649 31652
subst 31508 31510 31506 31616 31653
subst 31507 31498 31506 31654 31502
* 4604 7729
* 4606 15556
= 31657 1
+ 11562 31045
+ 7729 31659
+ 11572 31139
+ 15556 31661
= 31662 1
+ 2812 31659
+ 5 31664
+ 4599 31661
+ 17 31666
= 31667 25
= 31666 1
+ 11562 31530
+ 4599 31139
+ 11572 31671
= 31672 11577
refl 31670
law 31674
subst 31673 31530 31504 31531 31675
+ 4599 11577
+ 11572 7589
= 31677 31678
+ 869 8
+ 869 1
+ 5 31681
= 31680 31682
all 31683
spec 34 2812 3729
spec 31684 11562 31685
spec 31679 31045 31686
subst 31669 31670 31505 31676 31687
refl 31665
law 31689
subst 31668 31664 31505 31688 31690
spec 15559 31659 15564
subst 31663 31665 31506 31691 31692
* 51 7729
* 17 7729
+ 31694 31695
* 51 15556
* 112 15556
+ 31697 31698
= 31699 1
+ 7729 31695
+ 15556 31698
= 31702 15557
= 31698 1
+ 69 31175
* 112 4599
+ 421 31706
= 31707 1
+ 11562 31175
+ 11572 31706
= 31710 11577
= 31706 1
* 11562 112
spec 14228 112 14234
* 421 127
= 31715 4405
refl 31185
law 31717
subst 31716 69 11562 14241 31718
= 1 31715
spec 14248 112 14251
subst 31720 31185 31175 31721 31718
subst 31712 31185 31713 31719 31722
subst 31712 31713 31045 31714 31723
refl 31709
law 31725
subst 31711 31175 31045 31724 31726
+ 1 31706
= 31707 31728
refl 31705
law 31730
subst 31729 69 11562 14241 31731
subst 31708 31709 31659 31727 31732
* 112 25
+ 421 328
= 31734 31735
spec 14851 5 14852
spec 31736 2812 31737
subst 31704 31705 31659 31733 31738
refl 31701
law 31740
subst 31703 31695 31659 31739 31741
+ 1 31698
= 31699 31743
= 31697 1
+ 240 30857
* 51 4599
+ 5669 31747
= 31748 1
+ 5 30857
+ 17 31747
= 31751 25
spec 56 2812 3729
refl 31750
law 31754
subst 31752 30857 2812 31753 31755
+ 1 31747
= 31748 31757
refl 31746
law 31759
subst 31758 240 5 5723 31760
subst 31749 31750 7729 31756 31761
spec 30213 2812 30214
subst 31745 31746 7729 31762 31763
refl 31696
law 31765
subst 31744 31694 7729 31764 31766
subst 31700 31701 31660 31742 31767
spec 31638 7729 31639
subst 31658 31696 31660 31768 31769
subst 31658 31660 31506 31693 31770
* 4604 2471
* 4606 7514
= 31773 30283
refl 31772
law 31775
subst 31774 2471 7729 7783 31776
* 1 7514
= 31495 31778
refl 31489
law 31780
subst 31779 168 4604 4676 31781
subst 31497 31772 31656 31777 31782
subst 31497 31656 31506 31771 31783
subst 31497 31506 31498 31655 31784
subst 31497 31498 25290 31503 31785
subst 31496 31489 25290 31786 31781
* 27275 1
= 31788 31371
= 1 31492
= 31492 1
* 584 373
* 31792 25290
* 591 633
* 31794 27275
* 1 27275
= 31795 31796
spec 12759 373 12760
refl 31793
law 31799
subst 31797 31792 25290 31798 31800
= 1 31795
* 31794 1
* 591 643
= 31803 31804
spec 17662 373 17663
spec 31805 25290 31806
subst 31802 31793 31490 31807 31800
subst 31791 31793 31320 31801 31808
refl 31490
law 31810
subst 31790 31490 31320 31809 31811
refl 31321
law 31813
subst 31789 31320 31490 31812 31814
subst 31494 25290 31489 31787 31815
* 7514 1
* 26373 31817
* 31495 12758
= 31818 31819
* 26419 59
* 640 15961
= 31821 31822
all 31823
* 13324 59
* 1476 70
= 31825 31826
all 31827
all 31828
spec 427 168 3729
spec 31829 584 31830
spec 31824 2471 31831
spec 31820 31354 31832
subst 31488 31491 31321 31816 31833
refl 31375
law 31835
subst 31487 31375 31321 31834 31836
refl 31369
law 31838
subst 31486 31321 31375 31837 31839
subst 31374 31377 31360 31484 31840
+ 31366 1
= 31367 31842
refl 31365
law 31844
subst 31843 31319 31322 3729 31845
subst 31368 31369 31360 31841 31846
+ 31347 1
* 27276 31848
+ 31366 31462
= 31849 31850
* 31336 8
+ 31337 31468
= 31852 31853
all 31854
spec 74 25291 3729
spec 31855 31355 31856
spec 31851 1 31857
subst 31363 31365 31360 31847 31858
mp 31361 31362 31859
intro 31860
mp 31353 31357 31861
intro 31862
mp 31345 3729 31863
intro 31864
gen 31865
mp 31325 31334 31866
intro 31867
dne 31868
mp 31318 3729 31869
intro 31870
gen 31871
mp 31243 31309 31872
intro 31873
dne 31874
mp 31240 3729 31875
intro 31876
gen 31877
mp 450 3729 31878
intro 31879
dne 31880
intro 31881
intro 31882
intro 31883
intro 31884
gen 31885
gen 31886
gen 31887
gen 31888
mp 473 31230 31889
intro 31890
* 4750 69
= 31892 1
* 112 83
* 112 69
* 127 31895
= 31896 1
* 112 22692
* 146 148
= 1 31899
spec 31562 70 31563
refl 423
law 31902
subst 31900 423 31898 31901 31903
= 31896 6303
= 31895 1
* 17 148
= 1 31907
= 31907 1
= 31907 70
refl 22692
law 31911
subst 31910 70 7756 14826 31912
subst 31909 31173 31041 31194 31913
subst 31908 22692 31041 31914 31912
* 17 64
= 31532 1
* 1 69
= 31541 59
refl 31918
law 31920
subst 31919 69 11562 14241 31921
* 7756 5
spec 14820 5 14821
* 70 5
= 31553 7756
refl 31925
law 31927
subst 31926 70 7756 14826 31928
= 1 31553
spec 14231 5 14831
subst 31930 31925 31916 31931 31928
subst 31917 31925 31923 31929 31932
subst 31917 31923 31918 31924 31933
subst 31917 31918 31041 31922 31934
= 31895 328
refl 83
law 31937
subst 31936 59 64 22729 31938
subst 31906 31916 31041 31935 31939
subst 31906 31041 22692 31915 31940
refl 31894
law 31942
subst 31905 83 22692 31941 31943
subst 31897 31898 423 31904 31944
spec 30131 59 30132
subst 31893 31894 423 31945 31946
gen 31947
gen 31948
gen 31949
gen 31950
mp 428 31891 31951
intro 31952
spec 236 1 3729
mp 235 31954 3729
* 17 30709
s 31956
= 1503 31957
imp 31958 89
all 31959
imp 31960 89
s 59
* 6 31962
= 31963 414
spec 31959 31962 3729
s 64
* 193 31966
* 1 1
* 1 31968
s 31969
= 31967 31970
subst 4561 5 193 3729 4563
* 6 5
s 31973
* 25523 31974
= 31975 1
+ 31968 31969
+ 31968 31977
+ 31968 31978
+ 1 31979
+ 1 31980
+ 1 31981
+ 51 31982
+ 51 31983
* 193 193
* 193 31985
s 31986
* 6 6
* 6 31988
s 31989
= 1 31990
= 31990 1
+ 31983 51
+ 412 413
+ 412 31994
+ 412 31995
+ 5 31996
+ 5 31997
+ 5 31998
+ 51 31999
+ 32000 51
= 32001 1
+ 31982 51
+ 51 32003
+ 31999 51
+ 51 32005
= 32006 231
= 32005 1
+ 51 31981
+ 1 32009
spec 15402 31981 15404
+ 31981 51
+ 1 32012
+ 31998 51
+ 5 32014
= 32015 8
= 32014 1
+ 51 31980
+ 1 32018
spec 15402 31980 15404
+ 31980 51
+ 1 32021
+ 31997 51
+ 5 32023
= 32024 8
= 32023 1
+ 51 31979
+ 1 32027
spec 15402 31979 15404
+ 31979 51
+ 1 32030
+ 31996 51
+ 5 32032
= 32033 8
= 32032 1
+ 51 31978
+ 31968 32036
+ 412 231
+ 412 1
+ 51 32039
= 32038 32040
+ 30709 8
+ 30709 1
+ 5 32043
= 32042 32044
all 32045
spec 34 31968 3729
spec 32046 51 32047
spec 32041 31978 32048
+ 31978 51
+ 31968 32050
+ 31995 51
+ 412 32052
= 32053 32039
= 32052 1
+ 51 31977
+ 31968 32056
spec 32041 31977 32048
+ 31977 51
+ 31968 32059
+ 31994 51
+ 412 32061
= 32062 32039
= 32061 1
+ 51 31969
+ 31968 32065
spec 32041 31969 32048
+ 31969 51
+ 31968 32068
+ 413 51
+ 412 32070
= 32071 32039
+ 413 1
+ 1 413
= 32073 32074
spec 15 31969 3729
spec 32075 51 32076
refl 32069
law 32078
subst 32072 32068 32065 32077 32079
+ 31994 1
+ 412 32073
= 32081 32082
+ 30709 5
+ 32084 1
= 32085 32042
all 32086
spec 23 31968 3729
spec 32087 31969 32088
spec 32083 51 32089
subst 32064 32069 32066 32080 32090
subst 32064 32066 32056 32067 32091
refl 32060
law 32093
subst 32063 32059 32056 32092 32094
+ 31995 1
+ 412 32081
= 32096 32097
spec 32087 31977 32088
spec 32098 51 32099
subst 32055 32060 32057 32095 32100
subst 32055 32057 32036 32058 32101
refl 32051
law 32103
subst 32054 32050 32036 32102 32104
+ 31996 1
+ 412 32096
= 32106 32107
spec 32087 31978 32088
spec 32108 51 32109
subst 32035 32051 32037 32105 32110
subst 32035 32037 32027 32049 32111
refl 32031
law 32113
subst 32034 32030 32027 32112 32114
+ 31997 1
+ 5 32106
= 32116 32117
spec 22 31979 15414
spec 32118 51 32119
subst 32026 32031 32028 32115 32120
subst 32026 32028 32018 32029 32121
refl 32022
law 32123
subst 32025 32021 32018 32122 32124
+ 31998 1
+ 5 32116
= 32126 32127
spec 22 31980 15414
spec 32128 51 32129
subst 32017 32022 32019 32125 32130
subst 32017 32019 32009 32020 32131
refl 32013
law 32133
subst 32016 32012 32009 32132 32134
+ 31999 1
+ 5 32126
= 32136 32137
spec 22 31981 15414
spec 32138 51 32139
subst 32008 32013 32010 32135 32140
subst 32008 32010 31983 32011 32141
refl 32004
law 32143
subst 32007 32003 31983 32142 32144
+ 32000 1
+ 51 32136
= 32146 32147
spec 3979 31982 3980
spec 32148 51 32149
subst 32002 32004 31984 32145 32150
s 31983
= 1 32001
+ 31983 0
s 32154
+ 32000 0
s 32156
= 32157 193
add0 31983
law 32159
refl 32155
law 32161
subst 32158 32154 31983 32160 32162
addS 31983 0
law 32164
subst 32002 32155 32152 32163 32165
refl 31993
law 32167
subst 32153 31993 32152 32166 32168
= 31990 193
= 31989 1
+ 1 31968
+ 1 32172
+ 51 32173
* 231 32174
+ 5 412
+ 5 32176
+ 51 32177
* 3975 32178
= 32179 1
+ 1 31978
+ 32174 32181
+ 5 31995
+ 32178 32183
= 32184 1
+ 32173 32181
+ 51 32186
+ 32177 32183
+ 51 32188
= 32189 231
= 32188 1
+ 32172 32181
+ 1 32192
+ 32176 32183
+ 5 32194
= 32195 8
= 32194 1
+ 31968 32181
+ 1 32198
+ 412 32183
+ 5 32200
= 32201 8
+ 412 8
+ 5 32039
= 32203 32204
spec 32046 1 32047
spec 32205 31978 32206
refl 32199
law 32208
subst 32202 32198 31980 32207 32209
+ 32176 1
= 32211 32204
spec 22 31968 15414
spec 32212 32181 32213
subst 32197 32199 31981 32210 32214
refl 32193
law 32216
subst 32196 32192 31981 32215 32217
+ 32177 1
+ 5 32211
= 32219 32220
spec 22 32172 15414
spec 32221 32181 32222
subst 32191 32193 31982 32218 32223
refl 32187
law 32225
subst 32190 32186 31982 32224 32226
+ 32178 1
+ 51 32219
= 32228 32229
spec 3979 32173 3980
spec 32230 32181 32231
subst 32185 32187 31983 32227 32232
* 51 32174
* 1 32174
+ 32234 32235
* 51 32178
* 5 32178
+ 32237 32238
= 32239 1
+ 32174 32235
+ 32178 32238
= 32242 32228
= 32238 1
* 1 32173
+ 52 32245
* 5 32177
+ 2844 32247
= 32248 1
+ 1 32245
+ 5 32247
= 32251 8
= 32247 1
* 1 32172
+ 31968 32254
* 5 32176
+ 412 32256
= 32257 32039
* 5 8
+ 412 59
= 32259 32260
spec 73 1 14872
spec 32261 31968 32262
refl 32255
law 32264
subst 32258 32254 31977 32263 32265
spec 32261 32172 32262
subst 32253 32255 31978 32266 32267
refl 32250
law 32269
subst 32252 32245 31978 32268 32270
+ 1 32247
= 32248 32272
refl 32246
law 32274
subst 32273 52 1 14865 32275
subst 32249 32250 32181 32271 32276
spec 14871 32173 14873
subst 32244 32246 32181 32277 32278
refl 32241
law 32280
subst 32243 32235 32181 32279 32281
+ 1 32238
= 32239 32283
= 32237 1
* 51 32173
+ 4065 32286
* 51 32177
+ 4065 32288
= 32289 1
+ 51 32286
+ 51 32288
= 32292 231
= 32288 1
* 51 32172
+ 55 32295
* 51 32176
+ 240 32297
= 32298 1
+ 1 32295
+ 5 32297
= 32301 8
= 32297 1
* 51 31968
+ 55 32304
* 51 412
+ 240 32306
= 32307 1
+ 1 32304
+ 5 32306
= 32310 8
spec 56 31968 3729
refl 32309
law 32313
subst 32311 32304 31968 32312 32314
+ 1 32306
= 32307 32316
refl 32305
law 32318
subst 32317 55 1 4192 32319
subst 32308 32309 32172 32315 32320
spec 4086 1 4087
spec 4085 31968 32322
subst 32303 32305 32172 32321 32323
refl 32300
law 32325
subst 32302 32295 32172 32324 32326
+ 1 32297
= 32298 32328
refl 32296
law 32330
subst 32329 55 1 4192 32331
subst 32299 32300 32173 32327 32332
spec 4085 32172 32322
subst 32294 32296 32173 32333 32334
refl 32291
law 32336
subst 32293 32286 32173 32335 32337
+ 1 32288
= 32289 32339
refl 32287
law 32341
subst 32340 4065 51 4070 32342
subst 32290 32291 32174 32338 32343
spec 4082 32173 4088
subst 32285 32287 32174 32344 32345
refl 32236
law 32347
subst 32284 32234 32174 32346 32348
subst 32240 32241 32182 32282 32349
spec 4106 1 4107
spec 4105 32174 32351
subst 32180 32236 32182 32350 32352
subst 32180 32182 31983 32233 32353
* 231 31985
* 3975 31988
= 32356 4103
= 31988 1
* 231 231
* 3975 3975
= 32360 1
+ 231 32172
spec 3978 32172 31280
* 1 231
+ 4080 32364
* 51 3975
* 5 3975
+ 32366 32367
= 32368 1
+ 231 32364
+ 3975 32367
= 32371 3976
= 32367 1
+ 52 31968
+ 2844 412
+ 1 412
= 32375 32376
refl 32374
law 32378
subst 32377 52 1 14865 32379
spec 14871 1 14873
subst 32373 32374 32172 32380 32381
refl 32370
law 32383
subst 32372 32364 32172 32382 32384
+ 1 32367
= 32368 32386
= 32366 1
+ 4065 240
= 32389 1
+ 51 55
+ 51 240
= 32392 231
refl 32391
law 32394
subst 32393 55 1 4192 32395
+ 1 240
= 32389 32397
refl 4081
law 32399
subst 32398 4065 51 4070 32400
subst 32390 32391 231 32396 32401
spec 4082 1 4088
subst 32388 4081 231 32402 32403
refl 32365
law 32405
subst 32387 4080 231 32404 32406
subst 32369 32370 32362 32385 32407
spec 4105 231 32351
subst 32361 32365 32362 32408 32409
subst 32361 32362 32174 32363 32410
* 231 193
* 3975 6
= 32413 4103
refl 32412
law 32415
subst 32414 193 231 31298 32416
* 1 6
= 31988 32418
refl 31985
law 32420
subst 32419 193 231 31298 32421
subst 32358 32412 32359 32417 32422
subst 32358 32359 32174 32411 32423
refl 32355
law 32425
subst 32357 31985 32174 32424 32426
* 1 31988
= 31989 32428
refl 31986
law 32430
subst 32429 193 231 31298 32431
subst 32171 32355 32175 32427 32432
subst 32171 32175 31983 32354 32433
refl 31987
law 32435
subst 32170 31986 31983 32434 32436
subst 31992 32152 31993 32169 32437
subst 31992 31993 31984 32151 32438
subst 31991 31987 31984 32439 32436
+ 51 32172
* 3973 32441
+ 51 3975
+ 51 32176
* 32443 32444
= 32445 1
+ 1 32181
+ 51 32447
+ 32441 32448
+ 5 32183
+ 51 32450
+ 32444 32451
= 32452 1
+ 32172 32448
+ 51 32454
+ 32176 32451
+ 51 32456
= 32457 231
= 32456 1
+ 31968 32448
+ 1 32460
+ 412 32451
+ 5 32462
= 32463 8
= 32462 1
+ 31968 32447
+ 51 32466
+ 412 32450
+ 51 32468
= 32469 231
= 32468 1
spec 32205 32181 32206
subst 32471 32199 31981 32210 32472
refl 32467
law 32474
subst 32470 32466 31981 32473 32475
spec 32041 32447 32048
subst 32465 32467 32009 32476 32477
refl 32461
law 32479
subst 32464 32460 32009 32478 32480
spec 32212 32448 32213
subst 32459 32461 32010 32481 32482
subst 32459 32010 31983 32011 32483
refl 32455
law 32485
subst 32458 32454 31983 32484 32486
+ 32444 1
+ 51 32211
= 32488 32489
spec 3979 32172 3980
spec 32490 32448 32491
subst 32453 32455 31984 32487 32492
* 51 32441
* 231 32441
+ 32494 32495
* 51 32444
* 3975 32444
+ 32497 32498
= 32499 1
+ 32441 32495
+ 32444 32498
= 32502 32488
= 32498 1
+ 1 31977
+ 32441 32505
+ 5 31994
+ 32444 32507
= 32508 1
+ 32172 32505
+ 51 32510
+ 32176 32507
+ 51 32512
= 32513 231
= 32512 1
+ 31968 32505
+ 1 32516
+ 412 32507
+ 5 32518
= 32519 8
spec 32205 31977 32206
refl 32517
law 32522
subst 32520 32516 32181 32521 32523
spec 32212 32505 32213
subst 32515 32517 32447 32524 32525
refl 32511
law 32527
subst 32514 32510 32447 32526 32528
spec 32490 32505 32491
subst 32509 32511 32448 32529 32530
* 1 32441
+ 32494 32532
* 5 32444
+ 32497 32534
= 32535 1
+ 32441 32532
+ 32444 32534
= 32538 32488
= 32534 1
+ 52 32254
+ 2844 32256
= 32542 1
+ 1 32254
+ 5 32256
= 32545 8
refl 32544
law 32547
subst 32546 32254 31977 32263 32548
+ 1 32256
= 32542 32550
refl 32541
law 32552
subst 32551 52 1 14865 32553
subst 32543 32544 32505 32549 32554
spec 14871 32172 14873
subst 32540 32541 32505 32555 32556
refl 32537
law 32558
subst 32539 32532 32505 32557 32559
+ 1 32534
= 32535 32561
= 32497 1
+ 4065 32295
+ 4065 32297
= 32565 1
+ 51 32295
+ 51 32297
= 32568 231
refl 32567
law 32570
subst 32569 32295 32172 32324 32571
= 32565 32328
refl 32564
law 32574
subst 32573 4065 51 4070 32575
subst 32566 32567 32441 32572 32576
spec 4082 32172 4088
subst 32563 32564 32441 32577 32578
refl 32533
law 32580
subst 32562 32494 32441 32579 32581
subst 32536 32537 32506 32560 32582
spec 4105 32441 32351
subst 32504 32533 32506 32583 32584
subst 32504 32506 32448 32531 32585
refl 32501
law 32587
subst 32503 32495 32448 32586 32588
+ 1 32498
= 32499 32590
refl 32496
law 32592
subst 32591 32494 32441 32579 32593
subst 32500 32501 32449 32589 32594
* 32443 1
+ 55 4103
= 32596 32597
spec 4106 231 4107
spec 32598 32441 32599
subst 32446 32496 32449 32595 32600
subst 32446 32449 31984 32493 32601
* 193 1
s 32603
* 3973 32604
* 32443 31974
= 32606 32596
= 31974 1
+ 32172 51
+ 32176 51
= 32610 1
+ 51 31968
+ 1 32612
spec 15402 31968 15404
+ 31968 51
+ 1 32615
+ 412 51
+ 5 32617
= 32618 8
= 32039 32376
spec 15 31968 3729
spec 32620 51 32621
refl 32616
law 32623
subst 32619 32615 32612 32622 32624
spec 32212 51 32213
subst 32611 32616 32613 32625 32626
subst 32611 32613 32441 32614 32627
s 32172
= 1 32610
+ 32172 0
s 32631
+ 32176 0
s 32633
= 32634 193
add0 32172
law 32636
refl 32632
law 32638
subst 32635 32631 32172 32637 32639
addS 32172 0
law 32641
subst 32611 32632 32629 32640 32642
refl 32609
law 32644
subst 32630 32609 32629 32643 32645
= 31974 193
= 31973 1
* 231 1
* 3975 5
= 32650 1
+ 55 31968
+ 240 412
= 32653 32376
refl 32652
law 32655
subst 32654 55 1 4192 32656
spec 4105 1 32351
subst 32651 32652 32172 32657 32658
= 31973 64
refl 32603
law 32661
subst 32660 193 231 31298 32662
subst 32648 32649 32172 32659 32663
refl 32604
law 32665
subst 32647 32603 32172 32664 32666
subst 32608 32629 32609 32646 32667
subst 32608 32609 32441 32628 32668
refl 32605
law 32670
subst 32607 32604 32441 32669 32671
* 1 31974
= 31975 32673
s 193
= 25523 1
+ 231 51
+ 3975 51
= 32678 1
+ 51 7594
+ 51 5702
= 32681 231
refl 32680
law 32683
subst 32682 7594 231 31284 32684
spec 3978 51 31280
subst 32679 32680 3973 32685 32686
s 231
= 1 32678
+ 231 0
s 32690
+ 3975 0
s 32692
= 32693 193
add0 231
law 32695
refl 32691
law 32697
subst 32694 32690 231 32696 32698
addS 231 0
law 32700
subst 32679 32691 32688 32699 32701
refl 32677
law 32703
subst 32689 32677 32688 32702 32704
= 25523 193
refl 32675
law 32707
subst 32706 193 231 31298 32708
subst 32676 32688 32677 32705 32709
subst 32676 32677 3973 32687 32710
* 32675 32604
refl 32712
law 32713
subst 32674 32675 3973 32711 32714
subst 31976 32605 32442 32672 32715
subst 31976 32442 31984 32602 32716
subst 31976 31984 31987 32440 32717
subst 31971 193 5 31972 32718
mp 31964 31965 32719
intro 32720
mp 31961 3729 32721
intro 32722
gen 32723
mp 196 31955 32724
intro 32725
dne 32726
intro 32727
gen 32728
mp 420 31953 32729
intro 32730
imp 400 89
all 32732
= 27650 17
imp 32734 89
all 32735
imp 32736 89
imp 32737 89
imp 688 32738
imp 32739 89
imp 32740 89
all 32741
imp 32742 89
* 193 5
spec 390 32744 3729
spec 32743 17 32745
imp 696 89
all 32747
imp 32748 89
spec 32747 1 3729
imp 27657 696
* 453 1
+ 32752 5
= 32753 584
imp 32754 89
all 32755
imp 32756 89
imp 32757 89
imp 25022 32758
imp 32759 89
imp 32760 25031
all 32761
= 393 591
imp 32763 89
all 32764
imp 32765 89
imp 32766 89
imp 264 32767
imp 32768 89
= 591 266
imp 32770 89
all 32771
imp 32772 89
imp 32773 89
imp 264 32774
imp 32775 89
imp 32769 32776
all 32777
all 32778
spec 404 112 3729
spec 32779 17 32780
spec 32762 5 32781
spec 32751 1 32782
mp 400 32783 3729
mp 273 32750 32784
intro 32785
mp 32749 3729 32786
intro 32787
gen 32788
mp 32733 32746 32789
intro 32790
dne 32791
gen 32792
gen 32793
gen 32794
mp 411 32731 32795
intro 32796
mp 399 3729 27796
intro 32798
dne 32799
mp 264 3729 32800
mp 397 3729 3729
intro 32802
intro 32803
mp 399 3729 32804
intro 32805
dne 32806
spec 536 1 3729
= 1 27809
subst 32809 393 127 3729 27817
subst 11599 393 266 27818 32810
mp 267 32808 32811
intro 32812
mp 538 3729 32813
intro 32814
gen 32815
mp 396 32807 32816
intro 32817
dne 32818
mp 270 32801 32819
intro 32820
intro 32821
gen 32822
gen 32823
gen 32824
gen 32825
mp 405 32797 32826
intro 32827
= 379 168
imp 32829 89
all 32830
imp 32831 89
imp 32832 89
imp 377 32833
imp 32834 89
imp 32835 89
all 32836
imp 32837 89
imp 389 32838
all 32839
= 7 168
imp 32841 89
all 32842
imp 32843 89
+ 1503 5
= 32845 0
imp 32846 89
all 32847
imp 32848 89
imp 32849 89
imp 32844 32850
imp 32851 89
imp 32852 89
all 32853
imp 32854 89
ind 389
+ 58 0
= 32857 0
imp 32858 89
all 32859
imp 32860 89
imp 32861 89
imp 314 32862
imp 32863 89
spec 32853 0 3729
mp 314 3729 31245
* 193 0
+ 32867 0
= 32868 0
spec 32859 0 3729
* 6 0
+ 32871 0
= 32872 1
mul0 193
law 32874
add0 32867
law 32876
subst 32873 32867 0 32875 32877
mp 32869 32870 32878
intro 32879
mp 32861 32866 32880
intro 32881
mp 32864 32865 32882
intro 32883
mp 32855 32856 32884
+ 643 5
= 32886 373
imp 32887 89
all 32888
imp 32889 89
imp 32890 89
imp 20046 32891
imp 32892 89
imp 32893 89
all 32894
imp 32895 89
mp 383 3729 3729
intro 32897
intro 32898
mp 385 3729 32899
intro 32900
dne 32901
+ 20883 5
= 32903 633
imp 32904 89
all 32905
imp 32906 89
imp 32907 89
imp 30470 32908
imp 32909 89
imp 32910 89
all 32911
imp 32912 89
= 6 373
imp 32914 89
= 5142 633
imp 32916 89
all 32917
imp 32918 89
+ 643 168
= 32920 373
imp 32921 89
all 32922
imp 32923 89
imp 32924 89
imp 32919 32925
imp 32926 89
spec 32911 6 3729
imp 5696 89
imp 32929 19578
imp 3500 32930
spec 210 6 3729
spec 32931 373 32932
mp 27041 32933 3729
mp 32915 32934 3729
mp 32919 3729 32935
+ 378 6
= 32937 168
spec 32922 1 3729
+ 640 168
= 32940 1
s 379
s 27839
= 32943 193
refl 32942
law 32945
subst 32944 379 17 3729 32946
addS 378 5
law 32948
subst 32941 32942 168 32947 32949
mp 32938 32939 32950
intro 32951
mp 32924 32936 32952
intro 32953
mp 32927 32928 32954
intro 32955
mp 32913 3729 32956
intro 32957
+ 643 0
= 32959 373
imp 32960 89
all 32961
imp 32962 89
imp 32963 89
imp 20746 32964
imp 32965 89
spec 32911 0 3729
spec 314 112 3729
mp 20746 3729 32968
* 373 193
+ 32970 0
= 32971 168
spec 32961 193 3729
+ 28241 0
= 32974 1
+ 378 373
= 28087 1
+ 64 1
+ 64 168
= 32978 32979
= 1 633
= 1 168
refl 6
law 32983
subst 32982 6 373 3729 32984
refl 373
law 32986
subst 32981 373 6 32985 32987
+ 58 6
refl 32989
law 32990
subst 32980 6 373 32988 32991
subst 32977 32937 168 32950 32992
mulS 373 1
law 32994
add0 32970
law 32996
subst 32975 32970 32976 32995 32997
subst 32975 32976 168 32993 32998
mp 32972 32973 32999
intro 33000
mp 32963 32969 33001
intro 33002
mp 32966 32967 33003
intro 33004
mp 32913 3729 33005
intro 33006
mp 32915 32958 33007
intro 33008
dne 33009
mp 32913 3729 33010
intro 33011
gen 33012
mp 382 32902 33013
intro 33014
dne 33015
intro 33016
mp 385 3729 27978
intro 33018
dne 33019
mp 377 33017 33020
mp 32896 3729 33021
intro 33022
gen 33023
mp 388 3729 33024
intro 33025
dne 33026
intro 33027
gen 33028
mp 32840 32885 33029
gen 33030
mp 391 32828 33031
intro 33032
imp 19583 358
imp 235 33034
all 33035
imp 33036 362
imp 33037 89
imp 33038 89
imp 235 33039
imp 33040 89
imp 33041 89
all 33042
imp 33043 89
imp 370 33044
all 33045
imp 19019 358
imp 235 33047
all 33048
imp 33049 200
imp 33050 89
imp 33051 89
imp 235 33052
imp 33053 89
imp 33054 89
all 33055
imp 33056 89
ind 370
= 59 168
imp 33059 89
all 33060
imp 33061 89
imp 19019 33062
imp 235 33063
all 33064
imp 102 89
imp 33065 33066
imp 33067 89
imp 33068 89
imp 314 33069
imp 33070 89
spec 33055 193 3729
= 231 0
imp 33073 89
all 33074
imp 33075 89
spec 181 0 3729
spec 5857 1 5858
spec 5856 0 33078
mp 235 33079 3729
mp 19019 33080 3729
mp 33076 33077 33081
intro 33082
dne 33083
intro 33084
intro 33085
gen 33086
mp 33065 3729 33087
mp 102 33088 27632
intro 33089
mp 33068 32866 33090
intro 33091
mp 33071 33072 33092
intro 33093
mp 33057 33058 33094
= 8 633
imp 33096 89
all 33097
imp 33098 89
imp 33099 358
imp 235 33100
all 33101
imp 33102 13775
imp 33103 89
imp 33104 89
imp 235 33105
imp 33106 89
imp 33107 89
all 33108
imp 33109 89
* 5 168
= 231 33111
imp 33112 89
all 33113
imp 33114 89
= 59 15254
imp 33116 89
all 33117
imp 33118 89
imp 19583 33119
imp 235 33120
all 33121
= 113 33111
imp 33123 89
all 33124
imp 33125 89
imp 33126 89
imp 33122 33127
imp 33128 89
imp 33129 89
imp 33115 33130
imp 33131 89
spec 33108 32418 3729
= 231 168
imp 33134 89
all 33135
imp 33136 89
spec 325 6 10318
mp 235 33138 3729
spec 314 5 3729
mp 33137 33139 33140
mp 33115 3729 33141
imp 32982 89
= 70 112
imp 33144 89
all 33145
imp 33146 89
= 70 148
imp 33148 89
all 33149
imp 33150 89
imp 33147 33151
spec 339 1 3729
spec 338 5 33153
spec 33152 168 33154
imp 436 488
imp 235 33156
spec 33157 1 3729
mp 235 33158 3729
spec 341 17 30592
spec 209 168 28328
mp 19583 33161 3729
mp 33143 33162 3729
mp 377 33160 33163
mp 354 33159 33164
mp 358 33155 33165
mp 33119 3729 33166
intro 33167
= 64 33111
spec 33117 5 3729
= 7756 15254
subst 4344 1 168 3729 4364
= 378 17891
spec 66 168 3729
spec 33173 5 33174
subst 33171 168 1 33172 33175
mp 33169 33170 33176
intro 33177
mp 33119 3729 33178
intro 33179
mp 33143 33168 33180
intro 33181
dne 33182
intro 33183
intro 33184
gen 33185
mp 33122 3729 33186
= 8 33111
imp 33188 89
all 33189
imp 33190 89
spec 8026 32418 10993
mp 121 33192 3729
spec 349 1 3729
spec 348 6 33194
mp 33137 33195 33140
mp 33191 33193 33196
mp 33126 33187 33197
intro 33198
mp 33129 33142 33199
intro 33200
mp 33132 33133 33201
intro 33202
intro 33203
mp 121 3729 3729
intro 33205
intro 33206
mp 363 3729 33207
intro 33208
dne 33209
mp 121 33204 33210
intro 33211
mp 361 3729 3729
intro 33213
intro 33214
mp 363 3729 33215
intro 33216
dne 33217
mp 361 33212 33218
intro 33219
mp 364 3729 3729
intro 33221
intro 33222
mp 366 3729 33223
intro 33224
dne 33225
mp 364 33220 33226
intro 33227
mp 366 3729 27003
intro 33229
dne 33230
mp 235 33228 33231
intro 33232
mp 367 33233 3729
mp 33110 3729 33234
intro 33235
gen 33236
mp 369 3729 33237
intro 33238
dne 33239
intro 33240
gen 33241
mp 33046 33095 33242
gen 33243
mp 372 33033 33244
intro 33245
+ 15312 1
= 33247 69
imp 33248 89
all 33249
imp 33250 89
= 25 15312
imp 33252 89
all 33253
imp 33254 89
= 113 9761
imp 33256 89
all 33257
imp 33258 89
+ 9761 1
= 33260 5
imp 33261 89
all 33262
imp 33263 89
imp 33264 121
imp 33259 33265
spec 8027 2844 8028
spec 33266 59 33267
= 5 2844
spec 11401 2844 11402
= 1 15312
refl 2844
law 33272
subst 33271 2844 5 6883 33273
mp 33269 33270 33274
mp 33255 33268 33275
= 33260 148
imp 33277 89
all 33278
imp 33279 89
imp 235 33280
imp 18475 33281
= 147 5770
imp 33283 89
all 33284
imp 33285 89
imp 108 33286
imp 19842 33287
all 33288
= 5735 148
imp 33290 89
all 33291
imp 33292 89
imp 108 33293
imp 9527 33294
all 33295
all 33296
spec 157 5 3729
spec 33297 5 33298
spec 33289 51 33299
spec 33282 1 33300
mp 5777 33301 5869
mp 235 33302 3729
mp 33251 33276 33303
intro 33304
gen 33305
gen 33306
mp 350 33246 33307
intro 33308
+ 4652 1
= 33310 5702
imp 33311 89
all 33312
imp 33313 89
= 7195 18
imp 33315 89
all 33316
imp 33317 89
imp 33318 8024
all 33319
spec 166 5 3729
spec 33320 1 33321
spec 164 51 33322
= 169 5702
imp 33324 89
all 33325
imp 33326 89
= 33310 168
imp 33328 89
all 33329
imp 33330 89
+ 4657 1
= 33332 373
imp 33333 89
all 33334
imp 33335 89
= 33332 5
imp 33337 89
all 33338
imp 33339 89
imp 3500 33340
imp 33336 33341
+ 7182 1
= 33343 17
imp 33344 89
all 33345
imp 33346 89
= 33343 5
imp 33348 89
all 33349
imp 33350 89
imp 108 33351
imp 33347 33352
all 33353
spec 125 5702 3729
spec 33354 6 33355
spec 33342 7594 33356
= 5702 6
imp 5707 33340
spec 110 5702 3729
spec 33359 6 33360
subst 32982 6 3975 5730 32984
subst 5707 3975 6 33362 5705
mp 33358 33361 33363
mp 33331 33357 33364
= 7 5702
imp 33366 89
all 33367
imp 33368 89
= 737 168
imp 33370 89
all 33371
imp 33372 89
imp 186 3500
imp 33373 33374
spec 5664 193 5666
spec 33375 7594 33376
mp 173 33377 3729
= 193 7594
imp 31283 186
spec 110 193 3729
spec 33380 7594 33381
subst 31285 7594 231 31284 31296
subst 31283 231 7594 33383 31298
mp 33379 33382 33384
mp 33369 33378 33385
mp 33327 33365 33386
mp 33314 33323 33387
intro 33388
gen 33389
gen 33390
mp 343 33309 33391
intro 33392
= 6303 421
imp 33394 89
all 33395
imp 33396 89
* 112 64
= 33398 69
spec 33395 64 3729
= 14259 1
* 328 5
= 14274 7756
refl 33402
law 33404
subst 33403 328 17 3729 33405
= 1 14274
spec 7087 5 7094
subst 33407 33402 33398 33408 33405
subst 33401 33402 69 33406 33409
mp 33399 33400 33410
intro 33411
mp 33397 3729 33412
intro 33413
gen 33414
mp 331 3729 33415
intro 33416
dne 33417
intro 33418
gen 33419
gen 33420
gen 33421
mp 340 33393 33422
intro 33423
+ 4065 1
= 33425 69
imp 33426 89
all 33427
imp 33428 89
= 231 4065
imp 33430 89
all 33431
imp 33432 89
= 33425 5
imp 33434 89
all 33435
imp 33436 89
imp 33437 235
imp 33433 33438
spec 5857 4065 5858
spec 33439 59 33440
= 51 4065
spec 8173 4065 8174
= 1 4065
refl 4065
law 33445
subst 33444 4065 51 4070 33446
mp 33442 33443 33447
mp 33433 33441 33448
= 33425 148
imp 33450 89
all 33451
imp 33452 89
imp 235 33453
imp 565 33454
= 18482 5770
imp 33456 89
all 33457
imp 33458 89
imp 108 33459
imp 432 33460
all 33461
spec 18490 5 18491
spec 33462 51 33463
spec 33455 1 33464
mp 319 33465 3729
mp 235 33466 3729
mp 33429 33449 33467
intro 33468
intro 33469
gen 33470
gen 33471
mp 327 33424 33472
intro 33473
imp 97 314
spec 175 0 3729
spec 33475 1 33476
mp 97 33477 7475
gen 33478
mp 315 33474 33479
intro 33480
s 5665
+ 33482 1
= 33483 280
imp 33484 89
all 33485
imp 33486 89
+ 285 5665
= 51 33488
imp 33489 89
all 33490
imp 33491 89
imp 33492 89
imp 33487 33493
imp 33494 89
imp 25848 33495
imp 258 33496
all 33497
all 33498
imp 33499 25860
imp 33500 89
imp 33501 89
imp 25841 33502
imp 33503 89
imp 33504 89
all 33505
imp 33506 89
spec 307 51 3729
+ 7602 1
= 33509 25900
imp 33510 89
all 33511
imp 33512 89
+ 25905 2812
= 51 33514
imp 33515 89
all 33516
imp 33517 89
imp 33518 89
imp 33513 33519
imp 33520 89
imp 25898 33521
imp 258 33522
all 33523
all 33524
imp 33525 25918
imp 33526 89
imp 33527 89
imp 25883 33528
imp 33529 89
spec 33505 51 3729
mp 33525 3729 25986
mp 25883 33532 25971
intro 33533
mp 33527 25972 33534
intro 33535
mp 33530 33531 33536
intro 33537
mp 33507 33508 33538
intro 33539
gen 33540
mp 310 33481 33541
intro 33542
mp 235 6274 3729
mp 3752 33544 6281
intro 33545
mp 192 19085 33546
intro 33547
gen 33548
mp 237 33543 33549
intro 33550
= 221 220
* 112 193
= 220 33553
imp 33554 19622
imp 1870 33555
= 33553 221
= 112 5
imp 33557 33558
imp 8024 33559
all 33560
spec 226 5 3729
spec 33561 17 33562
spec 33556 1 33563
mp 447 33564 13779
* 112 6
= 1 33566
refl 220
law 33568
subst 33567 220 221 3729 33569
mp 33552 33565 33570
subst 4561 5 17 33571 4563
mp 37 3729 33572
intro 33573
= 33553 220
imp 33575 13238
imp 132 33576
* 127 193
= 33578 221
= 127 5
imp 33579 33580
imp 7460 33581
all 33582
spec 226 17 3729
spec 33583 5 33584
spec 33577 1 33585
mp 117 33586 3729
mp 222 33587 3729
mp 37 3729 33588
intro 33589
mp 13764 33574 33590
intro 33591
dne 33592
intro 33593
gen 33594
gen 33595
gen 33596
mp 230 33551 33597
intro 33598
= 32418 0
= 127 128
= 1 7765
refl 4662
law 33603
subst 33602 4662 112 7769 33604
subst 33601 0 1 6281 33605
subst 12755 113 17 3729 33606
intro 33607
= 32978 0
= 11563 0
imp 33610 191
spec 218 64 3729
spec 33611 1 33612
+ 11562 5
= 33614 1
= 1 33111
mulS 1 5
law 33617
refl 32418
law 33619
subst 33616 32418 32978 33618 33620
subst 33615 32418 0 3729 33621
mp 33609 33613 33622
mp 191 33608 33623
intro 33624
+ 33566 32418
+ 33566 0
= 33626 33627
+ 1 33111
= 33629 18034
= 33111 0
imp 33630 33631
+ 1 15254
= 33633 13
= 15254 5
imp 33634 33635
all 33636
spec 46 32418 3729
spec 33637 0 33638
spec 33632 33566 33639
+ 4596 33111
= 33641 1
* 113 6
* 7194 168
= 33644 1
* 17 6
* 112 168
= 33647 1
+ 4596 0
= 1 33649
add0 33566
law 33651
refl 33627
law 33653
subst 33650 33627 33566 33652 33654
= 1 4596
refl 33566
law 33657
subst 33656 33566 33646 3729 33658
subst 33648 33566 33627 33655 33659
= 33644 2472
refl 33643
law 33662
subst 33661 113 17 3729 33663
subst 33645 33646 33627 33660 33664
+ 2812 112
+ 64 33666
+ 1 33667
= 1 33644
* 4653 3975
* 15344 4604
= 33671 1
+ 1 64
+ 33673 33666
+ 31509 1
+ 5 11563
= 33675 33676
spec 22 64 15414
spec 33677 33666 33678
* 1 3975
* 112 3975
+ 33680 33681
* 5 4604
+ 33683 4605
= 33684 1
+ 33673 33681
+ 31509 4605
= 33687 33675
= 4605 1
+ 112 2812
spec 7760 2812 7761
+ 9761 148
= 4615 1
+ 112 148
= 4619 128
refl 33694
law 33696
subst 33695 148 2812 7596 33697
= 4615 7744
refl 33692
law 33700
subst 33699 9761 112 9768 33701
subst 33693 33694 33690 33698 33702
spec 9780 5 9786
subst 33689 33692 33690 33703 33704
subst 33689 33690 33666 33691 33705
refl 33686
law 33707
subst 33688 33681 33666 33706 33708
+ 1 4605
= 33684 33710
= 33683 1
+ 52 64
+ 2844 11562
+ 1 11562
= 33714 33715
refl 33713
law 33717
subst 33716 52 1 14865 33718
spec 14871 5 14873
subst 33712 33713 33673 33719 33720
refl 33682
law 33722
subst 33711 33680 33673 33721 33723
subst 33685 33686 33674 33709 33724
spec 15373 3975 15375
subst 33672 33682 33674 33725 33726
subst 33672 33674 33668 33679 33727
* 4653 6
* 15344 168
= 33730 15371
refl 33729
law 33732
subst 33731 6 3975 5730 33733
subst 33661 113 4653 15438 33663
subst 33645 33729 33670 33734 33735
subst 33645 33670 33668 33728 33736
subst 33669 33643 33668 33737 33663
+ 33666 33673
+ 4600 31509
= 33740 1
+ 64 112
+ 1 33742
+ 2812 33743
+ 11562 127
+ 5 33745
+ 4599 33746
= 33747 1
+ 2812 33742
+ 1 33749
+ 4599 33745
+ 5 33751
= 33752 8
+ 4599 11563
+ 11562 7589
= 33754 33755
spec 31684 64 31685
spec 33756 112 33757
refl 33750
law 33759
subst 33753 33749 33667 33758 33760
spec 31684 1 31685
spec 30742 33742 33762
subst 33748 33750 33668 33761 33763
+ 112 33673
+ 2812 33765
+ 127 31509
+ 4599 33767
= 33768 7589
= 33767 1
+ 112 64
+ 1 33771
+ 127 11562
+ 5 33773
= 33774 8
spec 7760 64 7761
refl 33772
law 33777
subst 33775 33771 33742 33776 33778
spec 7177 64 29322
subst 33770 33772 33743 33779 33780
refl 33766
law 33782
subst 33769 33765 33743 33781 33783
+ 4600 1
+ 4599 128
= 33785 33786
+ 869 5
+ 33788 1
= 33789 31680
all 33790
spec 23 2812 3729
spec 33791 112 33792
spec 33787 33673 33793
subst 33741 33766 33744 33784 33794
subst 33741 33744 33668 33764 33795
+ 33666 32418
+ 4600 33111
= 33798 33785
= 33111 1
= 33111 59
subst 33801 6 3975 5730 33620
subst 33800 33680 33673 33721 33802
refl 33797
law 33804
subst 33799 32418 33673 33803 33805
= 33641 33629
= 4596 1
= 4596 6303
subst 33809 6 3975 5730 33658
subst 33808 33681 33666 33706 33810
refl 33626
law 33812
subst 33807 33566 33666 33811 33813
subst 33642 33797 33739 33806 33814
subst 33642 33739 33668 33796 33815
subst 33642 33668 33643 33738 33816
subst 33642 33643 33627 33665 33817
mp 33628 33640 33818
mp 33600 33625 33819
mp 13238 3729 33820
intro 33821
gen 33822
mp 116 3729 33823
intro 33824
dne 33825
intro 33826
intro 33827
gen 33828
gen 33829
gen 33830
mp 227 33599 33831
intro 33832
+ 5 193
= 33834 0
= 193 0
imp 33835 33836
imp 217 33837
all 33838
= 18034 0
imp 33840 990
ind 217
mp 33841 33842 18052
= 9 0
nz 8
law 33845
s 18
= 33847 1
+ 17 6
= 1 33849
addS 5 1
law 33851
refl 33834
law 33853
subst 33850 33834 9 33852 33854
subst 33848 33834 0 3729 33855
mp 33844 33846 33856
intro 33857
dne 33858
intro 33859
intro 33860
gen 33861
mp 33839 33843 33862
gen 33863
mp 219 33833 33864
intro 33865
spec 25504 1 25505
mp 108 33867 3729
mp 187 33868 3729
mp 186 24891 33869
mp 204 33870 3729
mp 20169 24887 33871
intro 33872
dne 33873
intro 33874
intro 33875
gen 33876
gen 33877
mp 215 33866 33878
intro 33879
spec 1863 1 3729
= 19634 1
= 1 133
refl 135
law 33884
subst 33883 135 17 3729 33885
subst 9820 17 135 33886 10204
= 19634 128
+ 112 193
+ 127 6
= 1 33890
= 33890 1
+ 127 3975
= 33893 1
+ 51 7194
= 33895 231
refl 7173
law 33897
subst 33896 113 4653 15438 33898
+ 127 231
+ 51 128
= 33900 33901
spec 29314 51 29315
spec 33902 1 33903
subst 33894 7173 15342 33899 33904
= 33890 128
refl 33889
law 33907
subst 33906 193 231 31298 33908
subst 33892 7172 15342 33905 33909
subst 33891 33889 15342 33910 33908
+ 4606 1
+ 7170 5
= 33913 1
+ 7170 1
= 33915 33901
spec 3979 112 3980
spec 33916 1 33917
subst 33914 7173 15342 33899 33918
= 19634 13
refl 737
law 33921
subst 33920 373 4606 7779 33922
subst 33882 33912 15342 33919 33923
subst 33882 15342 33889 33911 33924
subst 33888 193 5 31972 33925
subst 33882 135 17 33887 33926
mp 1828 33881 33927
intro 33928
mp 1865 3729 33929
intro 33930
gen 33931
mp 196 19086 33932
intro 33933
dne 33934
mp 1831 3729 33935
intro 33936
= 112 113
subst 33938 0 1 6281 6915
subst 10005 25 5 3729 33939
mp 37 3729 33940
intro 33941
dne 33942
mp 1831 3729 33943
intro 33944
mp 192 33937 33945
intro 33946
dne 33947
mp 1831 3729 33948
intro 33949
gen 33950
mp 107 3729 33951
intro 33952
dne 33953
intro 33954
intro 33955
gen 33956
gen 33957
mp 211 33880 33958
intro 33959
imp 1414 19551
all 33961
imp 206 33962
all 33963
imp 97 89
imp 33965 19019
all 33966
ind 206
mp 97 3729 7475
intro 33969
dne 33970
intro 33971
gen 33972
mp 33967 33968 33973
spec 175 1 3729
spec 174 17 33975
spec 13776 1 3729
imp 707 5106
spec 175 17 3729
spec 33978 1 33979
mp 121 33980 3729
subst 5661 193 5 31972 33981
mp 1831 3729 33982
intro 33983
mp 362 33977 33984
mp 354 33976 33985
subst 33099 193 5 31972 33986
mp 18932 3729 33987
intro 33988
gen 33989
mp 196 19086 33990
intro 33991
dne 33992
mp 19551 3729 33993
intro 33994
spec 97 6 3729
subst 19583 0 1 6281 33996
mp 19551 3729 33997
intro 33998
mp 192 33995 33999
intro 34000
dne 34001
intro 34002
gen 34003
intro 34004
gen 34005
mp 33964 33974 34006
mp 207 33960 34007
intro 34008
imp 33836 89
= 6 193
imp 34011 89
all 34012
imp 34013 89
imp 34010 34014
imp 198 34015
all 34016
imp 990 89
= 0 193
imp 34019 89
all 34020
imp 34021 89
imp 34018 34022
ind 198
mp 990 3729 3761
intro 34025
dne 34026
intro 34027
mp 34023 34024 34028
= 193 193
spec 34012 1 3729
refl 193
law 34032
mp 34030 34031 34033
intro 34034
intro 34035
intro 34036
gen 34037
mp 34017 34029 34038
mp 199 34009 34039
intro 34040
spec 110 1 3729
spec 109 5 34042
subst 4561 5 1 3729 4563
mp 4344 34043 34044
mp 204 24892 34045
mp 20169 24887 34046
intro 34047
intro 34048
gen 34049
gen 34050
mp 190 34041 34051
intro 34052
nz 1
law 34054
= 33834 5708
+ 1 6
= 34057 18034
= 6 0
imp 34058 34059
+ 1 168
= 34061 13
= 168 5
imp 34062 34063
all 34064
spec 46 193 3729
spec 34065 0 34066
spec 34060 5 34067
= 33849 1
= 1 4660
refl 5708
law 34071
subst 34070 5708 5 5712 34072
subst 31259 5 5708 34073 3729
+ 17 3975
= 34075 1
+ 17 231
= 34077 31268
spec 29159 51 29160
spec 34078 1 34079
subst 34076 3977 31256 31266 34080
= 33849 25
subst 34082 193 231 31298 33854
subst 34069 15401 31256 34081 34083
subst 34069 31256 7 31278 34084
subst 34069 7 5708 34074 34085
mp 34056 34068 34086
mp 33836 34055 34087
mp 89 3729 34088
intro 34089
gen 34090
mp 179 3729 34091
intro 34092
dne 34093
intro 34094
gen 34095
mp 182 34053 34096
intro 34097
spec 33371 1 3729
+ 373 5
= 34100 193
= 1 135
refl 25
law 34103
subst 34102 25 5 3729 34104
subst 4561 5 25 34105 4563
= 34100 1
+ 51 42
s 25
s 135
= 1 34110
= 34110 1
+ 42 51
+ 5 112
+ 34114 51
= 34115 1
+ 1 4604
spec 15402 17 15404
+ 1 4652
+ 5 4657
= 34120 8
refl 34119
law 34122
subst 34121 4652 4604 4656 34123
+ 34114 1
= 34125 29157
spec 22 17 15414
spec 34126 51 34127
subst 34116 34119 34117 34124 34128
subst 34116 34117 34108 34118 34129
s 42
= 1 34115
+ 42 0
s 34133
+ 34114 0
s 34135
= 34136 193
add0 42
law 34138
refl 34134
law 34140
subst 34137 34133 42 34139 34141
addS 42 0
law 34143
subst 34116 34134 34131 34142 34144
refl 34113
law 34146
subst 34132 34113 34131 34145 34147
= 34110 193
spec 4654 1 4655
refl 34109
law 34151
subst 34149 25 42 34150 34152
subst 34112 34131 34113 34148 34153
subst 34112 34113 34108 34130 34154
subst 34111 34109 34108 34155 34152
+ 4606 5
= 34157 1
+ 51 135
= 34159 231
refl 31268
law 34161
subst 34160 25 42 34150 34162
= 33912 7173
spec 3979 17 3980
spec 34164 1 34165
subst 34158 31268 34108 34163 34166
= 34100 13
refl 169
law 34169
subst 34168 168 4604 4676 34170
subst 34107 31267 34108 34167 34171
subst 34107 34108 34109 34156 34172
subst 34101 25 5 34106 34173
mp 170 34099 34174
intro 34175
mp 33373 3729 34176
intro 34177
gen 34178
mp 107 3729 34179
intro 34180
dne 34181
intro 34182
gen 34183
gen 34184
mp 176 34098 34185
intro 34186
spec 130 1 3729
+ 113 5
= 34189 18
= 7195 113
= 7194 112
imp 34191 34192
= 9529 8
= 9528 5
imp 34194 34195
all 34196
spec 40 113 3729
spec 34197 17 34198
spec 34193 5 34199
+ 7194 17
= 34201 1
+ 1 34114
+ 133 5
= 1 34204
= 34204 1
+ 7134 5
= 34207 1
+ 5 4653
spec 32 112 29175
+ 17 7194
= 34211 25
refl 29157
law 34213
subst 34212 113 4653 15438 34214
+ 7134 1
+ 17 128
= 34216 34217
spec 15562 112 15563
spec 34218 1 34219
subst 34208 29157 34209 34215 34220
subst 34208 34209 34203 34210 34221
= 34204 13
spec 7760 5 7761
refl 159
law 34225
subst 34223 135 34114 34224 34226
subst 34206 34125 34203 34222 34227
subst 34205 159 34203 34228 34226
+ 4653 5
+ 15344 17
= 34231 1
+ 1 135
+ 5 133
= 34234 8
refl 34233
law 34236
subst 34235 135 34114 34224 34237
spec 15413 5 15415
subst 34232 34233 34203 34238 34239
= 34201 42
refl 34189
law 34242
subst 34241 113 4653 15438 34243
subst 34202 34230 34203 34240 34244
subst 34202 34203 159 34229 34245
subst 34202 159 18 3729 34246
mp 34190 34200 34247
mp 114 34188 34248
intro 34249
mp 132 3729 34250
intro 34251
gen 34252
mp 162 3729 34253
intro 34254
dne 34255
intro 34256
gen 34257
gen 34258
gen 34259
mp 167 34187 34260
intro 34261
= 7674 146
imp 34263 89
all 34264
imp 34265 89
= 7686 3055
imp 34267 89
all 34268
imp 34269 89
+ 2812 6303
+ 3055 34271
= 34272 146
spec 34268 34271 3729
+ 4599 64
+ 3171 34275
= 34276 2749
= 1 28758
refl 547
law 34279
subst 34278 547 127 3729 34280
subst 9430 127 547 34281 9432
* 28758 5
+ 4599 34283
+ 3171 34284
* 28758 1
= 34285 34286
subst 15281 113 17 3729 15295
subst 9820 17 113 34288 10204
= 34285 1
+ 2812 869
+ 4458 34291
+ 64 34292
* 547 113
* 28758 7194
= 1 34295
= 34295 1
+ 5 274
* 34298 4653
+ 17 584
* 34300 15344
= 34301 1
+ 64 2812
+ 4458 869
+ 34303 34304
+ 11562 4599
+ 2406 12943
+ 34306 34307
= 34308 1
+ 2812 34304
+ 64 34310
+ 4599 34307
+ 11562 34312
= 34313 11563
+ 4599 28832
+ 2406 7589
= 34315 34316
spec 31684 4458 31685
spec 34317 869 34318
refl 34311
law 34320
subst 34314 34310 34292 34319 34321
+ 34306 1
= 34323 33755
spec 23595 2812 23596
spec 34324 34304 34325
subst 34309 34311 34293 34322 34326
* 5 4653
* 274 4653
+ 34328 34329
* 17 15344
* 584 15344
+ 34331 34332
= 34333 1
+ 34303 34329
+ 34306 34332
= 34336 34323
= 34332 1
+ 4622 3055
+ 4640 3171
= 34340 1
+ 4458 3055
+ 2406 3171
= 34343 28832
refl 34342
law 34345
subst 34344 3055 869 22488 34346
+ 1 3171
= 34340 34348
refl 34339
law 34350
subst 34349 4622 4458 22532 34351
subst 34341 34342 34304 34347 34352
spec 16077 1 16078
spec 4643 112 34354
subst 34338 34339 34304 34353 34355
refl 34335
law 34357
subst 34337 34329 34304 34356 34358
+ 1 34332
= 34333 34360
= 34331 1
+ 59 2812
+ 69 4599
= 34364 7590
refl 34363
law 34366
subst 34365 59 64 22729 34367
spec 72 112 23127
subst 34362 34363 34303 34368 34369
refl 34330
law 34371
subst 34361 34328 34303 34370 34372
subst 34334 34335 34305 34359 34373
* 34300 1
+ 70 4641
= 34375 34376
spec 15604 274 15605
spec 34377 4653 34378
subst 34302 34330 34305 34374 34379
subst 34302 34305 34293 34327 34380
* 34298 113
* 34300 7194
= 34383 34375
refl 34382
law 34385
subst 34384 113 4653 15438 34386
* 1 7194
= 34295 34388
spec 12568 5 12569
refl 34294
law 34391
subst 34389 547 34298 34390 34392
subst 34297 34382 34299 34387 34393
subst 34297 34299 34293 34381 34394
subst 34296 34294 34293 34395 34392
+ 4458 2812
+ 64 34397
+ 869 34398
+ 2406 4599
+ 11562 34400
+ 12943 34401
= 34402 1
+ 869 34397
+ 64 34404
+ 12943 34400
+ 11562 34406
= 34407 11563
= 34406 1
+ 869 2812
+ 4458 34410
+ 12943 4599
+ 2406 34412
= 34413 28832
+ 12943 1
+ 1 12943
= 34415 34416
spec 15 869 3729
spec 34417 2812 34418
refl 34411
law 34420
subst 34414 34410 34291 34419 34421
+ 12943 28832
+ 2406 34415
= 34423 34424
+ 15858 8
+ 15858 1
+ 5 34427
= 34426 34428
all 34429
spec 34 869 3729
spec 34430 4458 34431
spec 34425 2812 34432
subst 34409 34411 34292 34422 34433
refl 34405
law 34435
subst 34408 34404 34292 34434 34436
+ 12943 11563
+ 11562 34415
= 34438 34439
spec 34430 64 34431
spec 34440 34397 34441
subst 34403 34405 34293 34437 34442
* 547 1
+ 2812 34444
+ 869 34445
+ 12943 34284
= 34447 34415
= 34284 1
+ 64 4458
+ 2812 34450
+ 11562 2406
+ 4599 34452
= 34453 1
+ 2812 4458
+ 64 34455
+ 4599 2406
+ 11562 34457
= 34458 11563
spec 7591 4458 7592
refl 34456
law 34461
subst 34459 34455 34397 34460 34462
spec 33756 4458 33757
subst 34454 34456 34398 34463 34464
= 34284 7589
= 34283 1
* 34298 1
* 34300 5
= 34469 1
+ 59 4622
+ 69 4640
= 34472 1
+ 64 4622
+ 11562 4640
= 34475 11563
refl 34474
law 34477
subst 34476 4622 4458 22532 34478
= 34472 23141
refl 34471
law 34481
subst 34480 59 64 22729 34482
subst 34473 34474 34450 34479 34483
spec 34377 1 34378
subst 34470 34471 34450 34484 34485
= 34283 64
refl 34444
law 34488
subst 34487 547 34298 34390 34489
subst 34467 34468 34450 34486 34490
refl 34445
law 34492
subst 34466 34444 34450 34491 34493
subst 34449 34451 34398 34465 34494
refl 34446
law 34496
subst 34448 34445 34398 34495 34497
+ 1 34284
= 34285 34499
+ 3055 34445
refl 34501
law 34502
subst 34500 3055 869 22488 34503
subst 34290 34446 34399 34498 34504
subst 34290 34399 34293 34443 34505
subst 34290 34293 34294 34396 34506
subst 34287 113 17 34289 34507
subst 34277 547 127 34282 34508
mp 34273 34274 34509
intro 34510
mp 34270 3729 34511
intro 34512
gen 34513
mp 116 3729 34514
intro 34515
dne 34516
mp 34266 3729 34517
intro 34518
gen 34519
mp 131 3729 34520
intro 34521
dne 34522
intro 34523
intro 34524
gen 34525
gen 34526
gen 34527
gen 34528
mp 158 34262 34529
intro 34530
+ 1133 1
= 34532 133
imp 34533 89
all 34534
imp 34535 89
+ 3058 1
= 34537 1133
imp 34538 89
all 34539
imp 34540 89
+ 1133 8
= 34542 133
spec 34539 8 3729
+ 3058 18
= 34545 4653
+ 28758 1
= 34545 34547
= 34545 1
+ 5 7167
+ 1 34550
+ 547 113
+ 28758 7194
= 1 34553
= 34553 1
+ 34298 4653
+ 34300 15344
= 34557 1
+ 1 7167
+ 5 34559
spec 32 7167 29175
+ 274 4653
+ 5 34562
+ 584 15344
+ 17 34564
= 34565 25
= 34564 1
+ 1 1133
+ 5 3058
= 34569 8
spec 12568 112 12569
refl 34568
law 34572
subst 34570 1133 7167 34571 34573
spec 21270 1 21271
spec 7154 112 34575
subst 34567 34568 34559 34574 34576
refl 34563
law 34578
subst 34566 34562 34559 34577 34579
+ 34300 1
+ 17 1204
= 34581 34582
spec 15562 274 15563
spec 34583 4653 34584
subst 34558 34563 34560 34580 34585
subst 34558 34560 34551 34561 34586
+ 34298 113
+ 34300 7194
= 34589 34581
refl 34588
law 34591
subst 34590 113 4653 15438 34592
+ 1 7194
= 34553 34594
refl 34552
law 34596
subst 34595 547 34298 34390 34597
subst 34555 34588 34556 34593 34598
subst 34555 34556 34551 34587 34599
subst 34554 34552 34551 34600 34597
+ 7167 13
+ 127 584
+ 34603 13767
= 34604 1
+ 1 34298
+ 112 34606
+ 5 34300
+ 127 34608
= 34609 1
+ 112 34298
+ 1 34611
+ 127 34300
+ 5 34613
= 34614 8
+ 127 25
= 34616 34217
spec 29314 5 29315
spec 34617 274 34618
refl 34612
law 34620
subst 34615 34611 34550 34619 34621
spec 7177 34298 29322
subst 34610 34612 34551 34622 34623
+ 274 13
+ 112 34625
+ 584 13767
+ 127 34627
= 34628 128
= 34627 1
+ 1 547
+ 5 28758
= 34632 8
refl 34631
law 34634
subst 34633 547 34298 34390 34635
spec 7154 5 34575
subst 34630 34631 34606 34636 34637
refl 34626
law 34639
subst 34629 34625 34606 34638 34640
+ 34603 1
+ 127 1204
= 34642 34643
+ 547 1
= 34645 29311
all 34646
spec 23 112 3729
spec 34647 274 34648
spec 34644 13 34649
subst 34605 34626 34607 34641 34650
subst 34605 34607 34551 34624 34651
+ 7167 8
+ 34603 18
= 34654 34642
refl 34653
law 34656
subst 34655 8 13 29117 34657
+ 1 18
= 34545 34659
refl 34542
law 34661
subst 34660 1133 7167 34571 34662
subst 34549 34653 34602 34658 34663
subst 34549 34602 34551 34652 34664
subst 34549 34551 34552 34601 34665
subst 34548 113 17 34289 34666
subst 34546 547 127 34282 34667
mp 34543 34544 34668
intro 34669
mp 34541 3729 34670
intro 34671
gen 34672
mp 116 3729 34673
intro 34674
dne 34675
mp 34536 3729 34676
intro 34677
gen 34678
mp 131 3729 34679
intro 34680
dne 34681
intro 34682
intro 34683
gen 34684
gen 34685
gen 34686
gen 34687
mp 145 34531 34688
intro 34689
= 7175 17
spec 9525 8 3729
+ 274 18
= 34693 1
= 34693 13
= 1 9528
subst 34696 7194 112 3729 26691
subst 12754 112 7194 34697 12910
+ 1 15344
+ 9528 5
= 1 34700
= 34700 1
+ 26851 5
= 34703 1
+ 5 7759
spec 32 127 29175
+ 17 547
= 34707 25
spec 4611 1 4612
refl 7176
law 34710
subst 34708 128 7759 34709 34711
+ 26851 1
+ 17 2262
= 34713 34714
spec 15562 127 15563
spec 34715 1 34716
subst 34704 7176 34705 34712 34717
subst 34704 34705 34699 34706 34718
= 34700 13
spec 4611 5 4612
refl 7195
law 34722
subst 34720 7194 15344 34721 34723
subst 34702 15412 34699 34719 34724
subst 34701 7195 34699 34725 34723
+ 127 13
+ 274 13767
= 34728 1
+ 5 9528
= 34730 8
refl 34594
law 34732
subst 34731 7194 15344 34721 34733
spec 7155 1 7156
spec 29313 5 34735
subst 34729 34594 34699 34734 34736
= 34693 2262
refl 7175
law 34739
subst 34738 8 13 29117 34740
subst 34694 34727 34699 34737 34741
subst 34694 34699 7195 34726 34742
subst 34695 7194 112 34698 34743
subst 34694 113 17 34289 34744
mp 34691 34692 34745
intro 34746
mp 9527 3729 34747
intro 34748
gen 34749
mp 116 3729 34750
intro 34751
dne 34752
mp 8024 3729 34753
intro 34754
gen 34755
mp 116 3729 34756
intro 34757
dne 34758
intro 34759
intro 34760
gen 34761
gen 34762
gen 34763
mp 126 34690 34764
intro 34765
spec 106 0 3729
= 4660 1
subst 34768 5 1 3729 5712
mp 18042 34767 34769
intro 34770
intro 34771
gen 34772
gen 34773
mp 111 34766 34774
intro 34775
= 7594 193
spec 100 51 3729
= 1 6
subst 34779 193 231 31298 34033
subst 31286 231 193 34780 31284
mp 34777 34778 34781
intro 34782
gen 34783
mp 103 34776 34784
intro 34785
spec 95 1 3729
spec 3 1 3729
mp 3 34787 34788
intro 34789
gen 34790
mp 98 34786 34791
intro 34792
= 18034 1
spec 90 0 3729
mp 34794 34795 18048
intro 34796
gen 34797
mp 93 34793 34798
intro 34799
* 69 193
* 17 221
= 34801 34802
imp 84 34803
all 34804
* 5 17980
= 1100 34806
ind 84
* 69 0
= 34809 1
* 5 0
= 4380 70
= 1 34811
mul0 1
law 34814
refl 17980
law 34816
subst 34813 17980 0 34815 34817
refl 34811
law 34819
subst 34812 0 17980 34818 34820
= 1 4380
mul0 5
law 34823
subst 34822 34811 0 34824 34820
subst 3752 34811 34806 34821 34825
mul0 59
law 34827
subst 34810 0 34806 34826 34828
mp 34807 34808 34829
* 421 6
= 34831 1
+ 82 69
* 421 5
+ 34834 421
= 34835 1
+ 83 69
+ 31895 421
= 34838 1
+ 59 5
* 17 34840
+ 69 17
* 112 34842
= 34843 328
= 1 33646
mulS 5 1
law 34846
refl 221
law 34848
subst 34845 221 34840 34847 34849
refl 34841
law 34851
subst 34844 34840 221 34850 34852
= 1 34843
+ 69 1
* 112 34855
+ 31895 328
= 34856 34857
spec 14851 59 14852
spec 34858 5 34859
subst 34854 34841 34837 34860 34852
subst 34839 34841 34802 34853 34861
= 34835 31070
refl 34833
law 34864
subst 34863 82 83 3729 34865
subst 34836 34837 34802 34862 34866
mulS 69 1
law 34868
subst 34832 34833 34802 34867 34869
intro 34870
gen 34871
mp 34805 34830 34872
gen 34873
gen 34874
mp 87 34800 34875
intro 34876
* 9423 5
= 34878 1
* 1 18
* 5 9423
= 34881 1
+ 7756 64
+ 2812 11562
= 34884 1
+ 70 64
+ 148 11562
= 34887 7438
spec 66 1 3729
spec 65 5 34889
refl 34886
law 34891
subst 34888 64 59 34890 34892
= 34884 33715
spec 65 17 34889
refl 34883
law 34896
subst 34894 7756 70 34895 34897
subst 34885 34886 77 34893 34898
* 5 113
+ 2812 59
= 34900 34901
spec 73 17 14872
spec 34902 5 34903
subst 34882 34883 77 34899 34904
* 9423 1
* 1 9423
= 34906 34907
spec 66 18 3729
spec 34908 1 34909
subst 34879 34880 77 34905 34910
gen 34911
gen 34912
gen 34913
mp 81 34877 34914
intro 34915
* 17 33834
+ 69 220
= 34917 34918
imp 72 34919
all 34920
* 5 18034
+ 59 34811
= 34922 34923
ind 72
* 17 5708
= 34926 1
= 69 1
+ 59 0
+ 69 0
= 34930 34855
refl 34929
law 34932
subst 34931 0 34811 34825 34933
= 1 34930
add0 59
law 34936
subst 34935 34929 59 34937 34933
subst 34928 34929 34923 34934 34938
= 34926 70
refl 34922
law 34941
subst 34940 18034 1 18048 34942
subst 34927 59 34923 34939 34943
mp 34924 34925 34944
* 112 33849
= 34946 1
* 17 9
* 112 33847
= 34949 1
+ 68 17
* 112 18
+ 34952 112
= 34953 1
+ 71 17
+ 421 148
+ 34956 112
= 34957 1
+ 70 17
+ 69 34959
+ 148 112
+ 421 34961
= 34962 12644
mulS 17 1
law 34964
subst 33567 220 34959 34965 33569
refl 34960
law 34967
subst 34963 34959 220 34966 34968
+ 34956 1
+ 421 7438
= 34970 34971
+ 4750 5
+ 34973 1
+ 4750 8
= 34974 34975
all 34976
spec 23 69 3729
spec 34977 70 34978
spec 34972 17 34979
subst 34958 34960 34918 34969 34980
= 34953 4653
refl 34951
law 34983
subst 34982 68 71 3729 34984
subst 34954 34955 34918 34981 34985
mulS 17 8
law 34987
subst 34950 34951 34918 34986 34988
= 34946 328
refl 34917
law 34991
subst 34990 33834 9 33852 34992
subst 34947 34948 34918 34989 34993
intro 34994
gen 34995
mp 34921 34945 34996
gen 34997
gen 34998
mp 75 34916 34999
intro 35000
= 221 32744
imp 65 35002
all 35003
= 17980 48
ind 65
= 34811 1
subst 35007 0 48 15724 34815
mp 35005 35006 35008
= 33646 1
= 34842 1
+ 64 5
= 1 25520
spec 62 1 3729
spec 61 5 35014
refl 32744
law 35016
subst 35013 32744 35012 35015 35017
= 34842 42
refl 34840
law 35020
subst 35019 59 64 3729 35021
subst 35011 35012 32744 35018 35022
subst 35010 34840 32744 35023 34847
intro 35024
gen 35025
mp 35004 35009 35026
gen 35027
mp 67 35001 35028
intro 35029
* 6 193
+ 221 193
= 35031 35032
imp 61 35033
all 35034
+ 17980 0
= 32867 35036
ind 61
= 32871 1
+ 34811 0
= 1 35040
add0 17980
law 35042
refl 35036
law 35044
subst 35041 35036 17980 35043 35045
subst 3752 17980 35036 35046 34818
subst 35039 0 35036 35047 32875
mp 35037 35038 35048
* 168 6
= 35050 1
+ 909 168
= 35052 1
+ 60 6
+ 69 5
+ 35055 168
= 35056 1
+ 60 5
s 35058
+ 35055 17
s 35060
= 35061 1
+ 34840 1
s 35063
+ 34842 5
s 35065
= 35066 1
+ 34840 193
+ 34842 6
= 35069 34057
refl 35068
law 35071
subst 35070 34840 221 34850 35072
= 1 35069
addS 34840 1
law 35075
subst 35074 35068 35064 35076 35072
subst 35067 35068 35032 35073 35077
= 35061 193
+ 35055 1
+ 34855 5
= 35080 35081
+ 517 1
+ 12644 5
= 35083 35084
all 35085
spec 29 59 3729
spec 35086 1 35087
spec 35082 5 35088
refl 35059
law 35090
subst 35079 35058 35063 35089 35091
subst 35062 35064 35032 35078 35092
addS 60 5
law 35094
subst 35057 35059 35032 35093 35095
= 35052 34061
subst 35097 58 60 3729 32991
subst 35053 35054 35032 35096 35098
mulS 6 1
law 35100
subst 35051 32989 35032 35099 35101
intro 35102
gen 35103
mp 35035 35049 35104
gen 35105
mp 63 35030 35106
intro 35107
* 51 193
= 35109 193
imp 56 35110
all 35111
* 51 0
= 35113 0
ind 56
mul0 51
law 35116
mp 35114 35115 35117
* 51 6
= 35119 1
+ 55 51
+ 240 51
= 35122 1
+ 55 0
s 35124
+ 240 0
s 35126
= 35127 1
s 55
= 241 193
refl 35129
law 35131
subst 35130 55 1 3729 35132
= 35127 193
add0 55
law 35135
refl 35125
law 35137
subst 35134 35124 55 35136 35138
subst 35128 35129 193 35133 35139
addS 55 0
law 35141
subst 35123 35125 193 35140 35142
mulS 51 1
law 35144
subst 35120 35121 193 35143 35145
intro 35146
gen 35147
mp 35112 35118 35148
mp 57 35108 35149
intro 35150
= 2844 1
+ 17980 1
+ 34811 5
= 35154 1
= 35154 13
refl 35153
law 35157
subst 35156 17980 0 34815 35158
subst 35155 2 1 34788 35159
mulS 1 0
law 35161
subst 35152 35153 1 35160 35162
gen 35163
mp 54 35151 35164
intro 35165
* 0 193
= 35167 0
imp 49 35168
all 35169
* 0 0
= 35171 0
ind 49
mul0 0
law 35174
mp 35172 35173 35175
* 0 6
= 35177 1
+ 48 0
+ 15690 0
= 35180 1
add0 48
law 35182
subst 35181 48 0 3729 35183
mulS 0 1
law 35185
subst 35178 35179 0 35184 35186
intro 35187
gen 35188
mp 35170 35176 35189
mp 50 35166 35190
intro 35191
= 113 25
imp 35193 13238
= 128 8
imp 35195 33580
all 35196
spec 40 17 3729
spec 35197 5 35198
spec 35194 1 35199
= 135 1
= 34114 1
subst 35202 13 8 13782 3729
subst 35201 42 8 35203 34150
mp 36 35200 35204
intro 35205
gen 35206
gen 35207
gen 35208
mp 47 35192 35209
intro 35210
+ 17 193
= 35212 33834
imp 35213 37
imp 38 35214
all 35215
= 5708 18034
imp 35217 104
ind 38
subst 34768 18034 1 18048 3729
subst 7490 5708 1 35220 34073
intro 35221
mp 35218 35219 35222
= 34109 9
inj 25 8
law 35225
+ 112 6
= 35227 1
subst 35228 33834 9 33852 3729
= 1 35227
addS 17 1
law 35231
refl 35212
law 35233
subst 35230 35212 34109 35232 35234
subst 34112 35212 9 35229 35235
mp 35224 35226 35236
mp 36 3729 35237
intro 35238
intro 35239
gen 35240
mp 35216 35223 35241
gen 35242
gen 35243
mp 41 35211 35244
intro 35245
+ 112 18
= 35247 1
+ 9423 5
= 35249 1
+ 13767 1
+ 15552 1
= 35252 29567
spec 15562 17 15563
spec 35253 1 35254
= 35249 13
refl 19
law 35257
subst 35256 18 13767 15617 35258
subst 35250 35251 31 35255 35259
= 1 35249
= 9424 29566
spec 7197 5 7198
spec 35262 1 35263
subst 35261 19 20 35264 35258
subst 35248 19 31 35260 35265
gen 35266
gen 35267
gen 35268
mp 35 35246 35269
intro 35270
+ 17 13
+ 135 17
= 1 35273
spec 7197 1 7198
spec 15561 5 35275
refl 26
law 35277
subst 35274 26 35272 35276 35278
= 35247 113
refl 20
law 35281
subst 35280 8 13 29117 35282
subst 35248 35272 26 35279 35283
subst 35250 20 26 35284 35264
gen 35285
gen 35286
gen 35287
mp 30 35271 35288
intro 35289
+ 18 193
+ 17 33834
= 35291 35292
imp 21 35293
all 35294
+ 8 0
+ 5 18034
= 35296 35297
ind 21
+ 18 0
= 35300 1
= 18 25
= 1 5708
refl 18034
law 35304
subst 35303 18034 1 18048 35305
subst 35302 1 18034 35306 9470
add0 8
law 35308
subst 35301 8 35297 35307 35309
mp 35298 35299 35310
+ 9423 6
= 35312 1
s 19
s 35249
= 35315 1
s 20
s 35247
= 35318 1
+ 17 9
+ 112 33847
= 35321 113
refl 35320
law 35323
subst 35322 9 33834 33855 35324
= 1 35321
addS 17 8
law 35327
subst 35326 35320 35317 35328 35324
subst 35319 35320 35292 35325 35329
= 35315 193
refl 35314
law 35332
subst 35331 19 20 3729 35333
subst 35316 35317 35292 35330 35334
addS 18 1
law 35336
subst 35313 35314 35292 35335 35337
intro 35338
gen 35339
mp 35295 35311 35340
gen 35341
gen 35342
mp 24 35290 35343
intro 35344
= 33834 31251
imp 14 35346
all 35347
= 18034 2
ind 14
= 1 24564
refl 2
law 35352
subst 35351 2 1 34788 35353
subst 18042 1 2 35354 18048
mp 35349 35350 35355
s 13
= 1 31254
spec 11 1 3729
spec 10 5 35359
subst 35358 31251 35357 35360 31300
= 33847 193
refl 9
law 35363
subst 35362 8 13 3729 35364
subst 33848 35357 31251 35361 35365
subst 34069 9 31251 35366 33852
intro 35367
gen 35368
mp 35348 35356 35369
gen 35370
mp 16 35345 35371
intro 35372
+ 6 193
s 33834
= 35374 35375
imp 10 35376
all 35377
+ 193 0
= 35379 31287
ind 10
+ 6 0
= 35382 1
subst 34011 1 18034 35306 34033
add0 193
law 35385
subst 35383 193 31287 35384 35386
mp 35380 35381 35387
+ 168 6
= 35389 1
s 7
s 31257
= 35392 1
s 9
s 33847
= 35395 193
refl 35394
law 35397
subst 35396 9 33834 33855 35398
= 35392 193
refl 35391
law 35401
subst 35400 7 9 3729 35402
subst 35393 35394 35375 35399 35403
addS 6 1
law 35405
subst 35390 35391 35375 35404 35406
intro 35407
gen 35408
mp 35378 35388 35409
gen 35410
mp 12 35373 35411
intro 35412
+ 0 193
= 35414 193
imp 3 35415
all 35416
+ 0 0
= 35418 0
ind 3
mp 35419 35420 20113
+ 0 6
= 35422 1
s 2
s 24564
= 35425 193
refl 35424
law 35427
subst 35426 2 1 3729 35428
addS 0 1
law 35430
subst 35423 35424 193 35429 35431
intro 35432
gen 35433
mp 35417 35421 35434
mp 4 35413 35435"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 9
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 10
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 4 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 3 result14
    (link Peanis.Theory.pa target part14.rest 9 result15
    (link Peanis.Theory.pa target part15.rest 10 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = 0) → False) → (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0) → False)) → False) → (n1 = 0)) → ((((∀ n3 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n1) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = 0) → False) → (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = n0)) → (n1 = 0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n3) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n1) = n4))))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)))))))) :=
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
