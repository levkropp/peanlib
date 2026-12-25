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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
v n6
+ 19 4
v n7
= 20 21
s 11
s 23
+ 24 2
* 23 10
s 26
= 25 27
imp 28 6
all 29
imp 30 6
v n2
* 2 27
+ 33 23
= 32 34
imp 35 6
all 36
imp 37 6
imp 38 6
imp 31 39
imp 40 6
s 32
+ 42 2
v n12
= 43 44
imp 45 6
all 46
imp 47 6
s 10
+ 49 2
* 42 4
s 51
= 50 52
imp 53 6
all 54
imp 55 6
* 2 52
+ 57 10
= 0 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 56 63
imp 64 6
* 42 10
s 66
+ 67 2
s 42
* 69 4
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 0 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 48 85
all 86
all 87
v n5
s 89
+ 90 2
v n10
s 92
* 93 10
s 94
= 91 95
imp 96 6
all 97
imp 98 6
* 2 95
+ 100 89
= 32 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 99 106
imp 107 6
imp 108 6
imp 88 109
imp 110 6
imp 111 6
imp 41 112
imp 113 6
imp 114 6
all 115
imp 116 6
imp 117 6
all 118
imp 119 6
v n11
= 43 121
imp 122 6
all 123
imp 124 6
imp 125 85
all 126
all 127
v n9
s 129
* 130 10
s 131
= 3 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 0
= 32 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 128 146
imp 147 6
imp 148 6
imp 41 149
imp 150 6
imp 151 6
all 152
imp 153 6
imp 154 6
all 155
imp 156 6
v n8
= 43 158
imp 159 6
all 160
imp 161 6
imp 162 85
all 163
all 164
s 4
+ 166 2
s 19
* 168 10
s 169
= 167 170
imp 171 6
all 172
imp 173 6
* 2 170
+ 175 4
= 32 176
imp 177 6
all 178
imp 179 6
imp 180 6
imp 174 181
imp 182 6
imp 183 6
imp 165 184
imp 185 6
imp 186 6
imp 41 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
* 10 2
* 196 89
= 197 32
imp 198 6
imp 195 199
imp 200 6
imp 201 6
imp 157 202
imp 203 6
imp 204 6
imp 120 205
imp 206 6
imp 207 6
imp 22 208
imp 209 6
imp 210 6
all 211
imp 212 6
imp 213 6
all 214
imp 215 6
imp 216 6
all 217
imp 218 6
imp 219 6
all 220
imp 221 6
imp 18 222
imp 223 6
imp 13 224
imp 225 6
* 10 24
s 227
+ 228 2
= 229 71
imp 230 6
all 231
imp 232 6
+ 76 227
= 0 234
imp 235 6
all 236
imp 237 6
imp 238 6
imp 233 239
imp 240 6
imp 65 241
imp 162 242
all 243
all 244
imp 245 184
imp 246 6
imp 247 6
imp 41 248
imp 249 6
imp 250 6
all 251
imp 252 6
imp 253 6
all 254
imp 255 6
+ 32 2
= 257 10
imp 258 6
all 259
imp 260 6
imp 256 261
imp 226 262
all 263
all 264
all 265
all 266"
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
= 112 0
imp 3156 89
hyp
= 127 193
imp 3159 89
all 3160
spec 236 112 3158
= 0 112
imp 3163 89
= 0 1
imp 3165 89
imp 3166 235
imp 97 3167
spec 210 0 3158
spec 3168 112 3169
spec 97 112 3158
mp 2366 3170 3171
refl 0
law 3173
subst 191 0 112 3158 3174
mp 3156 3158 3175
intro 3176
mp 3164 3172 3177
mp 432 3162 3178
imp 755 2975
all 3180
all 3181
imp 3182 849
imp 3183 89
imp 3184 89
imp 254 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
spec 907 238 3158
spec 3196 1 3197
= 2262 17
imp 3199 89
all 3200
imp 3201 89
= 2262 5
imp 3203 89
all 3204
imp 3205 89
imp 108 3206
imp 3202 3207
= 1204 17
imp 3209 89
all 3210
imp 3211 89
= 1204 5
imp 3213 89
all 3214
imp 3215 89
imp 108 3216
imp 3212 3217
all 3218
spec 125 112 3158
spec 3219 1 3220
spec 3208 17 3221
+ 278 1
= 3223 274
imp 3224 89
all 3225
imp 3226 89
imp 3227 3156
= 2262 168
imp 3229 89
all 3230
imp 3231 89
= 2267 635
= 169 1611
imp 3234 89
all 3235
imp 3236 89
imp 3237 924
all 3238
all 3239
s 1003
* 3241 5
s 3242
= 1002 3243
imp 3244 89
all 3245
imp 3246 89
* 1 3243
+ 3248 274
= 17 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3247 3254
imp 3255 89
imp 3256 89
imp 3240 3257
imp 3258 89
imp 3259 89
imp 254 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
* 59 591
= 3269 17
imp 3270 89
imp 1099 3271
imp 3272 89
imp 3273 89
imp 2316 3274
imp 3275 89
imp 3276 89
imp 3268 3277
imp 3278 89
imp 3279 89
imp 3233 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3232 3294
imp 3295 89
imp 3228 3296
imp 3297 89
s 373
+ 3299 1
= 3300 584
imp 3301 89
all 3302
imp 3303 89
imp 3304 1202
= 1204 373
imp 3306 89
all 3307
imp 3308 89
= 1209 861
= 1002 2023
imp 3311 89
all 3312
imp 3313 89
+ 2028 274
= 17 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3314 3320
imp 3321 89
imp 3322 89
imp 2020 3323
imp 3324 89
imp 3325 89
imp 254 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 1293
imp 3335 89
imp 3336 89
imp 3310 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3309 3351
imp 3352 89
imp 3305 3353
imp 3354 89
imp 1472 2975
all 3356
all 3357
imp 3358 1491
imp 3359 89
imp 3360 89
imp 254 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 3206
imp 3355 3370
= 2073 591
imp 3372 89
all 3373
imp 3374 89
imp 3375 1561
+ 591 1
= 3377 633
imp 3378 89
all 3379
imp 3380 89
+ 994 112
= 3382 1038
= 634 1222
imp 3384 89
all 3385
imp 3386 89
+ 1227 127
= 17 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3387 3393
imp 3394 89
imp 3395 89
imp 1218 3396
imp 3397 89
imp 3398 89
imp 254 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 1644
imp 3408 89
imp 3409 89
imp 2107 3410
imp 3411 89
imp 3412 89
imp 3383 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3381 3427
imp 3428 89
imp 3376 3429
imp 3430 89
imp 3431 2990
all 3432
= 1744 112
imp 3434 89
all 3435
imp 3436 89
imp 3437 1561
= 113 635
imp 3439 89
all 3440
imp 3441 89
= 1871 1003
imp 1785 1923
imp 3444 89
imp 3445 89
imp 3443 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3442 3460
imp 3461 89
imp 3438 3462
imp 3463 89
imp 1034 2975
all 3465
all 3466
= 737 1040
imp 3468 89
all 3469
imp 3470 89
+ 1045 112
= 17 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3471 3477
imp 3478 89
imp 3479 89
imp 3467 3480
imp 3481 89
imp 3482 89
imp 254 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 108
imp 3464 3492
all 3493
all 3494
spec 2994 5 3158
spec 3495 127 3496
spec 3433 112 3497
spec 3371 1 3498
= 7 584
imp 3500 89
all 3501
imp 3502 89
imp 3503 1202
= 1209 127
imp 1358 1293
imp 3506 89
imp 3507 89
imp 3505 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3216 3522
imp 3523 89
imp 3504 3524
imp 3525 89
subst 3526 274 6 3158 3158
mp 3298 3499 3527
mp 3193 3528 3158
mp 707 3222 3529
= 25 168
imp 3531 89
all 3532
imp 3533 89
imp 186 108
imp 3534 3535
spec 125 1 3158
spec 124 193 3537
spec 3536 17 3538
spec 102 1 3158
mp 102 3539 3540
imp 998 2975
all 3542
all 3543
imp 3544 1019
imp 3545 89
imp 3546 89
imp 254 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
= 239 238
imp 3556 89
all 3557
imp 3558 89
= 737 591
imp 3560 89
all 3561
imp 3562 89
imp 3358 1526
imp 3564 89
imp 3565 89
imp 254 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 1139 2975
all 3575
all 3576
= 737 1145
imp 3578 89
all 3579
imp 3580 89
+ 1150 112
= 17 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3581 3587
imp 3588 89
imp 3589 89
imp 3577 3590
imp 3591 89
imp 3592 89
imp 254 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 186
imp 3574 3602
imp 3563 3603
imp 3559 3604
= 634 762
imp 3606 89
all 3607
imp 3608 89
imp 2978 2155
imp 3610 89
imp 3611 89
imp 254 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 1607 2975
all 3621
all 3622
= 737 1613
imp 3624 89
all 3625
imp 3626 89
+ 1618 112
= 17 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3627 3633
imp 3634 89
imp 3635 89
imp 3623 3636
imp 3637 89
imp 3638 89
imp 254 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 186
imp 3620 3648
imp 3609 3649
imp 3559 3650
all 3651
= 1002 112
imp 3653 89
all 3654
imp 3655 89
imp 3467 1054
imp 3657 89
imp 3658 89
imp 254 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3369 186
imp 3667 3668
imp 3656 3669
imp 3559 3670
all 3671
all 3672
imp 3620 3668
imp 1865 3674
imp 3559 3675
all 3676
all 3677
all 3678
spec 3154 238 3158
spec 3679 5 3680
spec 3673 274 3681
spec 3652 1 3682
spec 3605 17 3683
spec 92 238 3158
mp 3559 3684 3685
= 737 5
imp 3687 89
all 3688
imp 3689 89
= 1 584
refl 274
law 3692
subst 3691 274 6 3158 3693
spec 92 6 3158
subst 3690 6 274 3694 3695
mp 755 3686 3696
mp 3193 3697 3158
mp 3555 3698 3158
mp 495 3541 3699
mp 354 3530 3700
mp 132 3158 3701
intro 3702
gen 3703
mp 3195 3198 3704
intro 3705
dne 3706
mp 117 3158 3707
intro 3708
gen 3709
mp 3161 3179 3710
intro 3711
dne 3712
mp 108 3158 3713
intro 3714
imp 2480 89
= 1 17
imp 565 1561
= 113 0
imp 3719 89
all 3720
imp 3721 89
= 1871 0
= 1002 241
imp 3724 89
all 3725
imp 3726 89
+ 246 274
= 17 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3727 3733
imp 3734 89
imp 3735 89
imp 927 3736
imp 3737 89
imp 3738 89
imp 254 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 1923
imp 3748 89
imp 3749 89
imp 3723 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3722 3764
imp 3765 89
imp 3718 3766
imp 3767 89
imp 432 191
= 128 0
imp 3770 89
all 3771
imp 3772 89
= 1567 0
imp 3747 2170
imp 3775 89
imp 3776 89
imp 3774 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3773 3791
imp 3792 89
imp 3769 3793
imp 3794 89
imp 3795 191
imp 432 3796
imp 319 191
= 25 0
imp 3799 89
all 3800
imp 3801 89
= 1133 0
imp 3747 1835
imp 3804 89
imp 3805 89
imp 3803 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3802 3820
imp 3821 89
imp 3798 3822
imp 3823 89
imp 3824 191
imp 319 3825
all 3826
spec 1860 0 3158
spec 3827 17 3828
spec 3797 5 3829
= 0 17
imp 3831 89
= 2 112
imp 3833 89
all 3834
imp 3835 89
spec 3168 17 3169
spec 97 17 3158
mp 3836 3837 3838
subst 191 0 17 3158 3174
mp 2480 3158 3840
intro 3841
mp 3832 3839 3842
mp 565 3830 3843
= 7 127
imp 3845 89
all 3846
imp 3847 89
imp 3848 2480
= 1567 127
imp 1358 2490
imp 3851 89
imp 3852 89
imp 3850 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 707 3867
imp 3868 89
imp 3849 3869
imp 3870 89
subst 3871 112 0 3158 3158
mp 3768 3844 3872
refl 5
law 3874
subst 3717 5 0 3873 3875
spec 97 1 3158
subst 204 0 5 3876 3877
mp 108 3158 3878
intro 3879
= 231 0
imp 3881 89
all 3882
imp 3883 89
imp 3884 1331
= 2 0
imp 3886 89
all 3887
imp 3888 89
= 1333 0
imp 3747 1391
imp 3891 89
imp 3892 89
imp 3890 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3889 3907
imp 3908 89
imp 3885 3909
imp 3910 89
imp 3884 1561
imp 1382 1644
imp 3913 89
imp 3914 89
imp 3747 3915
imp 3916 89
imp 3917 89
imp 3890 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3889 3932
imp 3933 89
imp 3912 3934
imp 3935 89
imp 3884 2480
imp 1382 2487
imp 3938 89
imp 3939 89
imp 3747 3940
imp 3941 89
imp 3942 89
imp 3890 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3889 3957
imp 3958 89
imp 3937 3959
imp 3960 89
imp 3884 191
imp 3747 2370
imp 3963 89
imp 3964 89
imp 3890 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3889 3979
imp 3980 89
imp 3962 3981
imp 3982 89
= 17 1
imp 3983 3984
imp 3961 3985
imp 3983 104
imp 3936 3987
all 3988
imp 565 191
imp 3747 1948
imp 3991 89
imp 3992 89
imp 3723 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 3722 4007
imp 4008 89
imp 3990 4009
imp 4010 89
imp 4011 104
imp 3768 4012
all 4013
all 4014
spec 1974 0 3158
spec 4015 0 4016
spec 3989 5 4017
spec 3986 51 4018
imp 235 2480
imp 216 89
all 4021
imp 4022 89
= 992 0
imp 1065 2487
imp 4025 89
imp 4026 89
imp 3747 4027
imp 4028 89
imp 4029 89
imp 4024 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4023 4044
imp 4045 89
imp 4020 4046
imp 4047 89
subst 4048 17 0 3158 3872
mp 3936 4019 4049
spec 1412 0 3158
mp 3911 4050 4051
subst 3717 5 51 4052 3875
= 1 5
imp 258 2975
all 4055
all 4056
imp 4057 1430
imp 4058 89
imp 4059 89
imp 254 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 1442
spec 2437 238 3158
spec 4069 1 4070
imp 583 2975
all 4072
all 4073
= 634 2863
imp 4075 89
all 4076
imp 4077 89
+ 2868 127
= 17 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 4078 4084
imp 4085 89
imp 4086 89
imp 4074 4087
imp 4088 89
imp 4089 89
imp 254 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
subst 4098 112 0 3158 3158
mp 4068 4071 4099
refl 1
law 4101
subst 4054 1 51 4100 4102
spec 92 51 3158
subst 235 51 1 4103 4104
subst 204 51 5 4053 4105
mp 108 3158 4106
intro 4107
mp 3716 3880 4108
intro 4109
dne 4110
mp 108 3158 4111
intro 4112
mp 3157 3715 4113
intro 4114
dne 4115
intro 4116
intro 4117
gen 4118
gen 4119
gen 4120
gen 4121
intro 4122
* 17 274
+ 4124 1
= 4125 5
imp 4126 89
all 4127
imp 4128 89
= 169 4124
imp 4130 89
all 4131
imp 4132 89
* 112 584
= 737 4134
imp 4135 89
all 4136
imp 4137 89
+ 4134 1
= 4139 5
imp 4140 89
all 4141
imp 4142 89
imp 4143 3690
imp 4138 4144
= 634 17
imp 4146 89
all 4147
imp 4148 89
= 634 5
imp 4150 89
all 4151
imp 4152 89
imp 108 4153
imp 4149 4154
all 4155
* 5 127
spec 125 6 3158
spec 4156 4157 4158
spec 4145 1 4159
* 51 17
s 4161
+ 4162 1
= 4163 4124
imp 4164 89
all 4165
imp 4166 89
= 169 4162
imp 4168 89
all 4169
imp 4170 89
* 51 112
s 4172
= 737 4173
imp 4174 89
all 4175
imp 4176 89
+ 4173 1
= 4178 5
imp 4179 89
all 4180
imp 4181 89
imp 4182 3690
imp 4177 4183
spec 4156 241 4158
spec 4184 4157 4185
= 6 241
= 168 1
imp 4188 3690
spec 110 6 3158
spec 4189 241 4190
+ 51 5
= 1 4162
= 4162 1
+ 5 51
= 25 42
spec 15 5 3158
spec 4196 51 4197
+ 17 51
= 1 4199
= 4199 1
+ 5 0
s 4202
+ 17 0
s 4204
= 4205 193
add0 5
law 4207
refl 4203
law 4209
subst 4206 4202 5 4208 4210
addS 5 0
law 4212
subst 4201 4203 6 4211 4213
refl 4195
law 4215
subst 4200 4195 6 4214 4216
= 4162 193
spec 56 5 3158
refl 241
law 4220
subst 4218 240 5 4219 4221
subst 4194 6 4195 4217 4222
subst 4194 4195 4192 4198 4223
subst 4193 241 4192 4224 4221
subst 4188 4195 4192 4198 4217
subst 4188 4192 241 4225 4226
mp 4187 4191 4227
mp 4171 4186 4228
* 274 17
+ 4230 1
= 4231 4124
imp 4232 89
all 4233
imp 4234 89
= 4163 4230
imp 4236 89
all 4237
imp 4238 89
* 584 112
= 4178 4240
imp 4241 89
all 4242
imp 4243 89
+ 4240 1
= 4245 5
imp 4246 89
all 4247
imp 4248 89
imp 4249 4182
imp 4244 4250
* 51 127
s 4252
+ 4253 1
= 4254 17
imp 4255 89
all 4256
imp 4257 89
= 4254 5
imp 4259 89
all 4260
imp 4261 89
imp 108 4262
imp 4258 4263
all 4264
* 127 5
spec 125 241 3158
spec 4265 4266 4267
spec 4251 4157 4268
= 25 17
imp 4270 89
all 4271
imp 4272 89
= 239 584
imp 4274 89
all 4275
imp 4276 89
* 584 5
= 4178 4278
imp 4279 89
all 4280
imp 4281 89
imp 121 4282
imp 565 4283
imp 4277 4284
= 239 591
imp 4286 89
all 4287
imp 4288 89
* 591 5
= 4163 4290
imp 4291 89
all 4292
imp 4293 89
imp 108 4294
imp 319 4295
imp 4289 4296
all 4297
= 239 112
imp 4299 89
all 4300
imp 4301 89
= 4163 148
imp 4303 89
all 4304
imp 4305 89
imp 108 4306
imp 319 4307
imp 4302 4308
all 4309
all 4310
spec 3007 51 3158
spec 4311 127 4312
spec 4298 5 4313
spec 4285 5 4314
mp 3146 4315 3158
* 5 994
s 4317
+ 4318 1
= 4319 280
imp 4320 89
all 4321
imp 4322 89
+ 285 4317
= 127 4324
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
imp 4323 4329
imp 4330 89
imp 273 4331
imp 1034 4332
all 4333
all 4334
imp 4335 3480
imp 4336 89
imp 4337 89
imp 254 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 235
* 5 1135
s 4348
+ 4349 1
= 4350 280
imp 4351 89
all 4352
imp 4353 89
+ 285 4348
= 127 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
imp 273 4362
imp 755 4363
all 4364
all 4365
imp 4366 849
imp 4367 89
imp 4368 89
imp 254 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 235
all 4378
spec 2927 127 3158
= 231 238
imp 4381 89
all 4382
imp 4383 89
= 239 5
imp 4385 89
all 4386
imp 4387 89
imp 4388 235
imp 4384 4389
imp 108 235
imp 319 4391
all 4392
spec 125 51 3158
spec 4393 238 4394
spec 4390 127 4395
spec 102 51 3158
mp 4384 4396 4397
mp 3146 4398 3158
mp 3133 4380 4399
spec 4379 112 4400
spec 4347 5 4401
mp 3107 4402 3158
mp 319 4316 4403
spec 92 5 3158
mp 4273 4404 4405
mp 4239 4269 4406
= 4266 4157
= 4230 1
imp 4409 4249
spec 110 4266 3158
spec 4410 4157 4411
* 274 1
* 1 274
= 4413 4414
spec 66 127 3158
spec 4415 5 4416
mp 4408 4412 4417
mp 4235 4407 4418
mp 4167 4229 4419
mp 4133 4160 4420
= 169 1003
imp 4422 89
all 4423
imp 4424 89
imp 4425 3032
all 4426
all 4427
* 127 591
s 4429
+ 4430 1
s 861
* 4432 5
s 4433
= 4431 4434
imp 4435 89
all 4436
imp 4437 89
* 1 4434
+ 4439 4429
= 17 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4438 4445
imp 4446 89
imp 4447 89
imp 4428 4448
imp 4449 89
imp 4450 89
imp 254 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
= 231 584
imp 4460 89
all 4461
imp 4462 89
= 169 1143
imp 4464 89
all 4465
imp 4466 89
imp 4467 4332
all 4468
all 4469
* 274 762
s 4471
+ 4472 1
s 1038
* 4474 5
s 4475
= 4473 4476
imp 4477 89
all 4478
imp 4479 89
* 1 4476
+ 4481 4471
= 17 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
imp 4480 4487
imp 4488 89
imp 4489 89
imp 4470 4490
imp 4491 89
imp 4492 89
imp 254 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 1069 4332
all 4502
all 4503
imp 4504 1088
imp 4505 89
imp 4506 89
imp 254 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 4143
imp 4501 4516
imp 1560 4517
imp 4463 4518
= 231 591
imp 4520 89
all 4521
imp 4522 89
imp 3237 4363
all 4524
all 4525
= 634 3243
imp 4527 89
all 4528
imp 4529 89
+ 3248 127
= 17 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4530 4536
imp 4537 89
imp 4538 89
imp 4526 4539
imp 4540 89
imp 4541 89
imp 254 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 1034 4363
all 4551
all 4552
imp 4553 3480
imp 4554 89
imp 4555 89
imp 254 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 108
imp 4550 4565
imp 2260 4566
imp 4523 4567
all 4568
= 231 762
imp 4570 89
all 4571
imp 4572 89
= 1197 112
imp 4574 89
all 4575
imp 4576 89
* 5 1256
s 4578
+ 4579 1
= 4580 280
imp 4581 89
all 4582
imp 4583 89
+ 285 4578
= 127 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4584 4590
imp 4591 89
imp 273 4592
imp 2017 4593
all 4594
all 4595
imp 4596 2037
imp 4597 89
imp 4598 89
imp 254 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 1472 4593
all 4608
all 4609
imp 4610 1491
imp 4611 89
imp 4612 89
imp 254 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 108
imp 4607 4622
imp 4577 4623
imp 4573 4624
all 4625
all 4626
= 231 795
imp 4628 89
all 4629
imp 4630 89
* 5 1219
s 4632
+ 4633 1
= 4634 280
imp 4635 89
all 4636
imp 4637 89
+ 285 4632
= 127 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4638 4644
imp 4645 89
imp 273 4646
imp 1069 4647
all 4648
all 4649
imp 4650 2155
imp 4651 89
imp 4652 89
imp 254 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 1472 4647
all 4662
all 4663
imp 4664 1491
imp 4665 89
imp 4666 89
imp 254 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 108
imp 4661 4676
imp 132 4677
imp 4631 4678
all 4679
all 4680
all 4681
spec 3141 127 3158
spec 4682 373 4683
spec 4627 17 4684
spec 4569 4157 4685
spec 4519 1 4686
mp 3133 4687 4399
mp 1865 4688 3158
* 112 762
s 4690
+ 4691 1
= 4692 4476
imp 4693 89
all 4694
imp 4695 89
+ 4481 4690
= 17 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4696 4702
imp 4703 89
imp 4704 89
imp 4470 4705
imp 4706 89
imp 4707 89
imp 254 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4346 4716
imp 865 4363
all 4718
all 4719
* 112 795
s 4721
+ 4722 1
= 4723 874
imp 4724 89
all 4725
imp 4726 89
+ 879 4721
= 17 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 4727 4733
imp 4734 89
imp 4735 89
imp 4720 4736
imp 4737 89
imp 4738 89
imp 254 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4377 4747
all 4748
spec 902 127 3158
spec 4749 112 4750
spec 4717 5 4751
mp 3107 4752 3158
mp 4459 4689 4753
mp 3121 4754 3158
mp 4129 4421 4755
intro 4756
intro 4757
intro 4758
intro 4759
gen 4760
gen 4761
gen 4762
gen 4763
gen 4764
mp 3155 4123 4765
intro 4766
= 328 5
imp 4768 89
all 4769
imp 4770 89
imp 192 121
imp 4771 4772
spec 3015 5 3158
spec 4773 1 4774
imp 4335 1347
imp 4776 89
imp 4777 89
imp 254 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4515 4771
imp 4786 4787
imp 2541 4788
= 1204 274
imp 4790 89
all 4791
imp 4792 89
imp 998 4363
all 4794
all 4795
imp 4796 1183
imp 4797 89
imp 4798 89
imp 254 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4564 3012
imp 4807 4808
imp 4793 4809
all 4810
= 3377 112
imp 4812 89
all 4813
imp 4814 89
imp 1139 4593
all 4816
all 4817
imp 4818 1909
imp 4819 89
imp 4820 89
imp 254 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4621 3012
imp 4829 4830
imp 4815 4831
all 4832
all 4833
imp 4675 3012
imp 4661 4835
imp 132 4836
all 4837
all 4838
all 4839
spec 3128 127 3158
spec 4840 112 4841
spec 4834 17 4842
spec 4811 5 4843
spec 4789 1 4844
mp 132 4845 3158
mp 3107 4846 3158
mp 3121 4847 3158
mp 3012 4775 4848
imp 235 3166
spec 189 0 3158
spec 4850 1 4851
imp 4515 235
mp 3133 4380 3158
spec 4379 17 4854
spec 4853 1 4855
mp 3121 4856 3158
mp 235 4852 4857
subst 4054 1 0 3158 4102
mp 3165 4858 4859
intro 4860
mp 192 4849 4861
intro 4862
intro 4863
intro 4864
intro 4865
gen 4866
gen 4867
gen 4868
gen 4869
gen 4870
mp 3142 4767 4871
intro 4872
imp 4377 89
all 4874
imp 755 4593
all 4876
all 4877
imp 4878 849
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
imp 4889 89
all 4890
imp 4891 89
spec 907 274 3158
spec 4892 1 4893
* 127 1
= 4895 112
imp 4896 89
all 4897
imp 4898 89
= 4413 5
imp 4900 89
all 4901
imp 4902 89
imp 4553 1347
imp 4904 89
imp 4905 89
imp 254 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
s 4240
+ 4915 1
= 4916 1040
imp 4917 89
all 4918
imp 4919 89
+ 1045 4240
= 17 4921
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4920 4926
imp 4927 89
imp 4928 89
imp 4553 4929
imp 4930 89
imp 4931 89
imp 254 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 998 4593
all 4941
all 4942
* 591 127
s 4944
+ 4945 1
= 4946 1005
imp 4947 89
all 4948
imp 4949 89
+ 1010 4944
= 17 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4950 4956
imp 4957 89
imp 4958 89
imp 4943 4959
imp 4960 89
imp 4961 89
imp 254 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
= 737 1005
imp 4971 89
all 4972
imp 4973 89
+ 1010 112
= 17 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4974 4980
imp 4981 89
imp 4982 89
imp 4943 4983
imp 4984 89
imp 4985 89
imp 254 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
= 4266 1
imp 4994 4995
imp 4970 4996
imp 1139 4647
all 4998
all 4999
imp 5000 1909
imp 5001 89
imp 5002 89
imp 254 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5000 3590
imp 5012 89
imp 5013 89
imp 254 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 104
imp 5011 5023
all 5024
* 5 1248
s 5026
+ 5027 1
= 5028 280
imp 5029 89
all 5030
imp 5031 89
+ 285 5026
= 127 5033
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 5032 5038
imp 5039 89
imp 273 5040
imp 1472 5041
all 5042
all 5043
imp 5044 1526
imp 5045 89
imp 5046 89
imp 254 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5044 1491
imp 5056 89
imp 5057 89
imp 254 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 104
imp 5055 5067
all 5068
all 5069
spec 2776 584 3158
spec 5070 127 5071
spec 5025 328 5072
spec 4997 17 5073
imp 583 4593
all 5075
all 5076
= 4946 2863
imp 5078 89
all 5079
imp 5080 89
+ 2868 4944
= 17 5082
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 5081 5087
imp 5088 89
imp 5089 89
imp 5077 5090
imp 5091 89
imp 5092 89
imp 254 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
+ 1135 591
= 169 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 4593
all 5107
all 5108
* 591 112
s 5110
+ 5111 1
+ 795 274
s 5113
* 5114 5
s 5115
= 5112 5116
imp 5117 89
all 5118
imp 5119 89
* 1 5116
+ 5121 5110
= 17 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5120 5127
imp 5128 89
imp 5129 89
imp 5109 5130
imp 5131 89
imp 5132 89
imp 254 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 4621 5141
imp 755 4647
all 5143
all 5144
imp 5145 849
imp 5146 89
imp 5147 89
imp 254 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
+ 1256 584
= 169 5157
imp 5158 89
all 5159
imp 5160 89
imp 5161 4647
all 5162
all 5163
* 762 112
s 5165
+ 5166 1
+ 994 127
s 5168
* 5169 5
s 5170
= 5167 5171
imp 5172 89
all 5173
imp 5174 89
* 1 5171
+ 5176 5165
= 17 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5175 5182
imp 5183 89
imp 5184 89
imp 5164 5185
imp 5186 89
imp 5187 89
imp 254 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5156 5196
all 5197
= 2256 1005
imp 5199 89
all 5200
imp 5201 89
+ 1010 584
= 17 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5202 5208
imp 5209 89
imp 5210 89
imp 4796 5211
imp 5212 89
imp 5213 89
imp 254 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 4818 3590
imp 5223 89
imp 5224 89
imp 254 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 755 5041
all 5234
all 5235
imp 5236 849
imp 5237 89
imp 5238 89
imp 254 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
+ 1219 584
= 169 5248
imp 5249 89
all 5250
imp 5251 89
imp 5252 5041
all 5253
all 5254
+ 1135 127
s 5256
* 5257 5
s 5258
= 3057 5259
imp 5260 89
all 5261
imp 5262 89
* 1 5259
+ 5264 3055
= 17 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5263 5270
imp 5271 89
imp 5272 89
imp 5255 5273
imp 5274 89
imp 5275 89
imp 254 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5247 5284
all 5285
all 5286
imp 5233 5287
* 5 1211
s 5289
+ 5290 1
= 5291 280
imp 5292 89
all 5293
imp 5294 89
+ 285 5289
= 127 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5295 5301
imp 5302 89
imp 273 5303
imp 755 5304
all 5305
all 5306
imp 5307 849
imp 5308 89
imp 5309 89
imp 254 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 3051 5304
all 5319
all 5320
imp 5321 3075
imp 5322 89
imp 5323 89
imp 254 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5318 5332
all 5333
all 5334
imp 5156 5335
all 5336
spec 3092 584 3158
spec 5337 274 5338
spec 5288 112 5339
mp 5222 5340 3158
spec 5198 5 5341
spec 5142 1 5342
mp 4377 5343 3158
subst 5101 547 127 3158 5344
mp 4940 5074 5345
mp 4914 5346 3158
= 328 328
= 4895 4266
imp 5349 89
spec 5350 1 3158
refl 328
law 5352
mp 5348 5351 5353
intro 5354
subst 4903 328 17 5347 5355
mp 4899 3158 5356
intro 5357
gen 5358
mp 4875 4894 5359
intro 5360
dne 5361
mp 332 3158 5362
intro 5363
gen 5364
mp 131 3158 5365
intro 5366
dne 5367
intro 5368
intro 5369
intro 5370
gen 5371
gen 5372
gen 5373
gen 5374
gen 5375
mp 3129 4873 5376
intro 5377
imp 865 3032
all 5379
all 5380
imp 5381 1457
imp 5382 89
imp 5383 89
imp 254 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
+ 762 861
= 169 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 3032
all 5398
all 5399
+ 584 633
s 5401
* 5402 5
s 5403
= 3057 5404
imp 5405 89
all 5406
imp 5407 89
* 1 5404
+ 5409 3055
= 17 5410
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
imp 5408 5415
imp 5416 89
imp 5417 89
imp 5400 5418
imp 5419 89
imp 5420 89
imp 254 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5392 5429
all 5430
imp 3088 5431
all 5432
imp 258 2734
all 5434
all 5435
imp 5436 1430
imp 5437 89
imp 5438 89
imp 254 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
+ 591 0
= 169 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 2734
all 5453
all 5454
* 127 112
s 5456
+ 5457 1
+ 274 0
s 5459
* 5460 5
s 5461
= 5458 5462
imp 5463 89
all 5464
imp 5465 89
* 1 5462
+ 5467 5456
= 17 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 5466 5473
imp 5474 89
imp 5475 89
imp 5455 5476
imp 5477 89
imp 5478 89
imp 254 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5447 5487
all 5488
ind 3088
+ 762 0
= 169 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 3032
all 5496
all 5497
+ 584 0
s 5499
* 5500 5
s 5501
= 737 5502
imp 5503 89
all 5504
imp 5505 89
* 1 5502
+ 5507 112
= 17 5508
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 5506 5513
imp 5514 89
imp 5515 89
imp 5498 5516
imp 5517 89
imp 5518 89
imp 254 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
= 1 69
= 70 17
imp 258 3032
all 5530
all 5531
imp 5532 1430
imp 5533 89
imp 5534 89
imp 254 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 1442
spec 2437 112 3158
spec 5544 1 5545
mp 5447 5546 3158
subst 4054 1 51 5547 4102
spec 53 5 3158
subst 5529 51 1 5548 5549
refl 59
law 5551
subst 5528 59 5 5550 5552
imp 583 3032
all 5554
all 5555
= 1002 2863
imp 5557 89
all 5558
imp 5559 89
+ 2868 274
= 17 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 5560 5566
imp 5567 89
imp 5568 89
imp 5556 5569
imp 5570 89
imp 5571 89
imp 254 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
+ 112 0
= 1 5581
add0 17
law 5583
refl 4204
law 5585
subst 5582 4204 17 5584 5586
subst 5580 17 4204 5587 3158
subst 5527 5 59 5553 5588
intro 5589
gen 5590
mp 5489 5490 5591
imp 1472 4332
all 5593
all 5594
imp 5595 1491
imp 5596 89
imp 5597 89
imp 254 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
= 5 4414
imp 5607 89
imp 5606 5608
imp 5609 89
imp 5610 89
all 5611
imp 2781 4332
all 5613
all 5614
imp 5615 2800
imp 5616 89
imp 5617 89
imp 254 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 1069 4363
all 5627
all 5628
imp 5629 1088
imp 5630 89
imp 5631 89
imp 254 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
* 1 584
= 5 5641
imp 5642 89
imp 5640 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5626 5648
imp 4720 1457
imp 5650 89
imp 5651 89
imp 254 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
* 1 591
= 5 5661
imp 5662 89
imp 4621 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5660 5668
all 5669
spec 2759 127 3158
spec 5670 5 5671
spec 5649 1 5672
mp 5392 5673 3158
+ 795 1038
= 169 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 4332
all 5680
all 5681
* 584 127
s 5683
+ 5684 1
+ 591 635
s 5686
* 5687 5
s 5688
= 5685 5689
imp 5690 89
all 5691
imp 5692 89
* 1 5689
+ 5694 5683
= 17 5695
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
imp 5693 5700
imp 5701 89
imp 5702 89
imp 5682 5703
imp 5704 89
imp 5705 89
imp 254 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
+ 994 1003
= 169 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 4363
all 5720
all 5721
s 5393
* 5723 5
s 5724
= 737 5725
imp 5726 89
all 5727
imp 5728 89
* 1 5725
+ 5730 112
= 17 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 5729 5736
imp 5737 89
imp 5738 89
imp 5722 5739
imp 5740 89
imp 5741 89
imp 254 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
* 328 274
* 4266 584
= 5752 1
* 112 4414
* 127 2406
= 5755 4895
subst 3717 5 4414 3158 3875
refl 5754
law 5758
subst 5756 4414 5 5757 5759
* 1 869
= 1 5755
= 5755 1
* 2749 274
* 4157 1
* 5 4895
= 5765 5766
spec 86 1 3158
spec 85 112 5768
spec 5767 274 5769
= 5752 5641
* 1 127
= 4895 5772
spec 66 112 3158
spec 5773 1 5774
refl 5751
law 5776
subst 5771 328 2749 5775 5777
= 1 5752
* 4266 1
* 127 59
= 5780 5781
* 274 5
* 5783 1
* 274 59
= 5784 5785
all 5786
spec 86 112 3158
spec 5787 1 5788
spec 5782 274 5789
subst 5779 5751 5754 5790 5777
subst 5763 5751 5764 5778 5791
subst 5763 5764 5761 5770 5792
subst 5762 5754 5761 5793 5759
subst 5753 5764 5761 5770 5778
subst 5753 5761 5754 5794 5795
subst 5753 5754 148 5760 5796
imp 583 4363
all 5798
all 5799
* 4944 795
s 5801
+ 5802 1
= 5803 2863
imp 5804 89
all 5805
imp 5806 89
+ 2868 5801
= 17 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 5807 5813
imp 5814 89
imp 5815 89
imp 5800 5816
imp 5817 89
imp 5818 89
imp 254 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
s 133
+ 127 168
s 1133
= 5830 1
+ 17 127
+ 51 5832
+ 274 373
= 1 5834
= 5834 1
+ 51 17
+ 127 5837
+ 51 112
+ 274 5839
= 5840 1
+ 51 133
+ 51 1133
= 5843 231
+ 1 274
= 2262 5845
spec 15 127 3158
spec 5846 17 5847
refl 5842
law 5849
subst 5844 133 5832 5848 5850
+ 274 231
+ 51 2262
= 5852 5853
+ 584 8
+ 5 1204
= 5855 5856
all 5857
spec 34 127 3158
spec 5858 51 5859
spec 5854 17 5860
subst 5841 5842 5833 5851 5861
= 5834 2262
= 373 1
+ 1 112
= 113 5865
spec 15 17 3158
spec 5866 51 5867
+ 112 51
= 1 5869
= 5869 1
s 5581
= 5872 193
refl 4205
law 5874
subst 5873 4204 17 5584 5875
addS 17 0
law 5877
subst 5871 4205 168 5876 5878
refl 4199
law 5880
subst 5870 4199 168 5879 5881
subst 5864 4199 5837 5868 5882
refl 5829
law 5884
subst 5863 168 5837 5883 5885
subst 5836 5838 5833 5862 5886
subst 5835 5829 5833 5887 5885
+ 5832 51
+ 112 274
+ 5890 51
= 5891 1
+ 51 127
+ 17 5893
+ 112 231
+ 51 113
= 5895 5896
+ 127 8
+ 5 128
= 5898 5899
all 5900
spec 34 17 3158
spec 5901 51 5902
spec 5897 127 5903
+ 127 51
+ 17 5905
+ 274 51
+ 112 5907
= 5908 113
spec 5846 51 5847
refl 5906
law 5911
subst 5909 5905 5893 5910 5912
+ 5890 1
+ 112 2262
= 5914 5915
+ 127 5
+ 5917 1
= 5918 5898
all 5919
spec 23 17 3158
spec 5920 127 5921
spec 5916 51 5922
subst 5892 5906 5894 5913 5923
subst 5892 5894 5833 5904 5924
s 5832
= 1 5891
+ 5832 0
s 5928
+ 5890 0
s 5930
= 5931 193
add0 5832
law 5933
refl 5929
law 5935
subst 5932 5928 5832 5934 5936
addS 5832 0
law 5938
subst 5892 5929 5926 5937 5939
refl 5889
law 5941
subst 5927 5889 5926 5940 5942
= 5830 193
refl 5828
law 5945
subst 5944 133 5832 5848 5946
subst 5831 5926 5889 5943 5947
subst 5831 5889 5833 5925 5948
subst 5831 5833 5829 5888 5949
+ 795 591
= 169 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 4332
all 5956
all 5957
+ 591 274
s 5959
* 5960 5
s 5961
= 4916 5962
imp 5963 89
all 5964
imp 5965 89
* 1 5962
+ 5967 4240
= 17 5968
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
imp 5966 5973
imp 5974 89
imp 5975 89
imp 5958 5976
imp 5977 89
imp 5978 89
imp 254 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
+ 994 762
= 169 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 4363
all 5993
all 5994
s 3047
* 5996 5
s 5997
= 737 5998
imp 5999 89
all 6000
imp 6001 89
* 1 5998
+ 6003 112
= 17 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6002 6009
imp 6010 89
imp 6011 89
imp 5995 6012
imp 6013 89
imp 6014 89
imp 254 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
s 5988
= 169 6024
imp 6025 89
all 6026
imp 6027 89
imp 6028 4363
all 6029
all 6030
s 5996
* 6032 5
s 6033
= 4723 6034
imp 6035 89
all 6036
imp 6037 89
* 1 6034
+ 6039 4721
= 17 6040
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 6038 6045
imp 6046 89
imp 6047 89
imp 6031 6048
imp 6049 89
imp 6050 89
imp 254 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6023 6059
imp 865 4593
all 6061
all 6062
* 112 994
s 6064
+ 6065 1
= 6066 874
imp 6067 89
all 6068
imp 6069 89
+ 879 6064
= 17 6071
imp 6072 89
all 6073
imp 6074 89
imp 6075 89
imp 6070 6076
imp 6077 89
imp 6078 89
imp 6063 6079
imp 6080 89
imp 6081 89
imp 254 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 4889 6090
all 6091
spec 902 274 3158
spec 6092 133 6093
spec 6060 328 6094
= 5112 5998
imp 6096 89
all 6097
imp 6098 89
+ 6003 5110
= 17 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6099 6105
imp 6106 89
imp 6107 89
imp 5995 6108
imp 6109 89
imp 6110 89
imp 254 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 5640 6119
spec 6120 1 3158
mp 5606 6121 3158
mp 5987 6095 6122
subst 5827 5828 5829 5950 6123
subst 5750 5751 148 5797 6124
intro 6125
mp 5607 3158 3158
intro 6127
intro 6128
mp 5609 3158 6129
intro 6130
dne 6131
mp 5607 6126 6132
intro 6133
mp 5606 3158 3158
intro 6135
intro 6136
mp 5609 3158 6137
intro 6138
dne 6139
mp 5606 6134 6140
intro 6141
mp 5610 6142 3158
mp 5714 3158 6143
intro 6144
gen 6145
mp 5612 5674 6146
intro 6147
dne 6148
intro 6149
gen 6150
intro 6151
gen 6152
mp 5433 5592 6153
intro 6154
gen 6155
gen 6156
gen 6157
mp 3093 5378 6158
intro 6159
+ 148 1
= 6161 17
imp 6162 89
all 6163
imp 6164 89
= 113 148
imp 6166 89
all 6167
imp 6168 89
= 128 146
imp 6170 89
all 6171
imp 6172 89
= 147 5
imp 6174 89
all 6175
imp 6176 89
imp 6177 707
imp 6173 6178
all 3208
spec 125 17 3158
spec 6180 70 6181
spec 6179 5 6182
= 128 4266
imp 6184 89
all 6185
imp 6186 89
imp 235 6187
spec 349 17 3158
spec 6188 1 6189
spec 3168 1 3169
mp 97 6191 3877
subst 191 0 1 3158 3174
mp 191 3158 6193
intro 6194
mp 3166 6192 6195
mp 235 6190 6196
mp 6169 6183 6197
= 148 1
imp 6199 6177
spec 110 70 3158
spec 6200 5 6201
mp 3009 6202 3158
mp 6165 6198 6203
intro 6204
* 17 0
mul0 17
law 6207
= 148 328
refl 70
law 6210
subst 6209 1 0 3158 6211
subst 6199 6206 0 6208 6212
= 1 148
subst 6214 70 5 3158 6211
subst 3984 70 0 6213 6215
mp 1561 3158 6216
intro 6217
mp 192 6205 6218
mp 117 3158 6219
intro 6220
gen 6221
mp 3011 3158 6222
intro 6223
dne 6224
intro 6225
intro 6226
gen 6227
gen 6228
mp 3016 6160 6229
intro 6230
* 633 17
+ 6232 1
= 6233 148
imp 6234 89
all 6235
imp 6236 89
= 2997 6232
imp 6238 89
all 6239
imp 6240 89
* 635 112
= 3057 6242
imp 6243 89
all 6244
imp 6245 89
+ 6242 1
= 6247 5
imp 6248 89
all 6249
imp 6250 89
= 3057 5
imp 6252 89
all 6253
imp 6254 89
imp 6251 6255
imp 6246 6256
= 5685 17
imp 6258 89
all 6259
imp 6260 89
= 5685 5
imp 6262 89
all 6263
imp 6264 89
imp 108 6265
imp 6261 6266
all 6267
s 148
spec 125 6269 3158
spec 6268 2471 6270
spec 6257 70 6271
+ 146 51
+ 6273 1
= 6274 6232
imp 6275 89
all 6276
imp 6277 89
= 2997 6273
imp 6279 89
all 6280
imp 6281 89
+ 3055 51
= 3057 6283
imp 6284 89
all 6285
imp 6286 89
+ 6283 1
= 6288 5
imp 6289 89
all 6290
imp 6291 89
imp 6292 6255
imp 6287 6293
+ 148 51
spec 6268 6295 6270
spec 6294 2471 6296
= 6269 6295
= 2996 1
imp 6299 6255
spec 110 6269 3158
spec 6300 6295 6301
+ 51 2812
= 1 6273
= 6273 1
+ 2812 51
* 17 127
+ 6307 1
+ 1 6307
= 6308 6309
spec 15 2812 3158
spec 6310 51 6311
+ 1 51
= 6273 6313
spec 5773 5 5774
refl 6295
law 6316
subst 6314 148 2812 6315 6317
subst 6305 6306 6303 6312 6318
subst 6304 6295 6303 6319 6317
s 2812
+ 6307 51
= 1 6322
= 6322 1
+ 2812 0
s 6325
+ 6307 0
s 6327
= 6328 193
add0 2812
law 6330
refl 6326
law 6332
subst 6329 6325 2812 6331 6333
addS 2812 0
law 6335
subst 6324 6326 6321 6334 6336
refl 6306
law 6338
subst 6323 6306 6321 6337 6339
= 2996 193
refl 6269
law 6342
subst 6341 148 2812 6315 6343
subst 6299 6321 6306 6340 6344
subst 6299 6306 6303 6312 6345
subst 6299 6303 6295 6320 6346
mp 6298 6302 6347
mp 6282 6297 6348
+ 146 17
+ 6350 1
= 6351 6232
imp 6352 89
all 6353
imp 6354 89
= 6274 6350
imp 6356 89
all 6357
imp 6358 89
+ 3055 112
= 6288 6360
imp 6361 89
all 6362
imp 6363 89
+ 6360 1
= 6365 5
imp 6366 89
all 6367
imp 6368 89
imp 6369 6292
imp 6364 6370
+ 5683 51
+ 6372 1
= 6373 17
imp 6374 89
all 6375
imp 6376 89
= 6373 5
imp 6378 89
all 6379
imp 6380 89
imp 108 6381
imp 6377 6382
all 6383
+ 148 5
spec 125 6295 3158
spec 6384 6385 6386
spec 6371 2471 6387
= 147 146
imp 6389 89
all 6390
imp 6391 89
+ 3055 1
= 6393 3055
imp 6394 89
all 6395
imp 6396 89
+ 3055 5
= 6288 6398
imp 6399 89
all 6400
imp 6401 89
imp 235 6402
imp 6397 6403
+ 5683 1
= 6405 5683
imp 6406 89
all 6407
imp 6408 89
+ 5683 17
+ 6410 1
+ 5683 5
= 6411 6412
imp 6413 89
all 6414
imp 6415 89
imp 108 6416
imp 6409 6417
all 6418
* 591 274
+ 6420 1
= 6421 112
imp 6422 89
all 6423
imp 6424 89
+ 6420 17
+ 6426 1
= 6427 135
imp 6428 89
all 6429
imp 6430 89
imp 108 6431
imp 6425 6432
all 6433
all 6434
spec 144 148 3158
spec 6435 148 6436
spec 6419 51 6437
spec 6404 5 6438
spec 92 148 3158
mp 6392 6439 6440
mp 319 6441 3158
mp 6359 6388 6442
= 6385 2471
= 6350 1
imp 6445 6369
spec 110 6385 3158
spec 6446 2471 6447
+ 5 2812
= 1 6232
= 6232 1
* 5839 5
* 5893 17
= 6453 1
+ 240 148
+ 4161 146
= 6456 1
+ 5 148
+ 17 146
= 6459 25
refl 6458
law 6461
subst 6460 148 2812 6315 6462
+ 1 146
= 6456 6464
refl 6455
law 6466
subst 6465 240 5 4219 6467
subst 6457 6458 6449 6463 6468
* 5893 1
+ 55 4895
= 6470 6471
* 4192 1
+ 55 59
= 6473 6474
all 6475
spec 80 51 3158
spec 6476 112 6477
spec 6472 5 6478
subst 6454 6455 6449 6469 6479
* 1 17
= 6232 6481
= 633 1
+ 1 127
= 128 6484
spec 15 112 3158
spec 6485 51 6486
= 1 5905
= 5905 1
+ 127 0
s 6490
= 6491 193
add0 112
law 6493
refl 5872
law 6495
subst 6492 5581 112 6494 6496
addS 112 0
law 6498
subst 6489 5872 373 6497 6499
refl 5869
law 6501
subst 6488 5869 373 6500 6502
subst 6483 5869 5839 6487 6503
refl 2471
law 6505
subst 6482 373 5839 6504 6506
subst 6451 6452 6449 6480 6507
subst 6450 2471 6449 6508 6506
+ 2812 5
spec 6310 5 6311
= 6350 42
refl 6385
law 6513
subst 6512 148 2812 6315 6514
subst 6445 6510 6449 6511 6515
subst 6445 6449 2471 6509 6516
mp 6444 6448 6517
mp 6355 6443 6518
mp 6278 6349 6519
mp 6241 6272 6520
= 6247 4266
imp 6522 89
all 6523
imp 6524 89
imp 121 6525
imp 1560 6526
* 861 17
+ 6528 1
= 6529 5783
imp 6530 89
all 6531
imp 6532 89
imp 108 6533
imp 2260 6534
all 6535
* 1038 17
+ 6537 1
= 6538 148
imp 6539 89
all 6540
imp 6541 89
imp 108 6542
imp 4577 6543
all 6544
all 6545
spec 157 373 3158
spec 6546 17 6547
spec 6536 5 6548
spec 6527 1 6549
mp 1865 6550 3158
mp 108 6551 3158
mp 6237 6521 6552
intro 6553
intro 6554
intro 6555
gen 6556
gen 6557
gen 6558
gen 6559
mp 3008 6231 6560
intro 6561
s 872
+ 6563 1
= 6564 112
imp 6565 89
all 6566
imp 6567 89
imp 6568 1561
= 113 872
imp 6570 89
all 6571
imp 6572 89
= 1871 4474
s 1257
= 169 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 924
all 6580
all 6581
s 1687
* 6583 5
s 6584
= 1002 6585
imp 6586 89
all 6587
imp 6588 89
* 1 6585
+ 6590 274
= 17 6591
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 6589 6596
imp 6597 89
imp 6598 89
imp 6582 6599
imp 6600 89
imp 6601 89
imp 254 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6610 1923
imp 6611 89
imp 6612 89
imp 6574 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6573 6627
imp 6628 89
imp 6569 6629
imp 6630 89
imp 4425 2975
all 6632
all 6633
= 737 4434
imp 6635 89
all 6636
imp 6637 89
+ 4439 112
= 17 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6638 6644
imp 6645 89
imp 6646 89
imp 6634 6647
imp 6648 89
imp 6649 89
imp 254 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6658 108
imp 6631 6659
all 6660
all 6661
all 6662
imp 2994 6663
all 6664
imp 4302 1561
= 113 51
imp 6667 89
all 6668
imp 6669 89
= 1871 51
= 169 51
imp 6672 89
all 6673
imp 6674 89
imp 6675 924
all 6676
all 6677
* 238 5
s 6679
= 1002 6680
imp 6681 89
all 6682
imp 6683 89
* 1 6680
+ 6685 274
= 17 6686
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 6684 6691
imp 6692 89
imp 6693 89
imp 6678 6694
imp 6695 89
imp 6696 89
imp 254 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 1923
imp 6706 89
imp 6707 89
imp 6671 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6670 6722
imp 6723 89
imp 6666 6724
imp 6725 89
imp 4068 108
imp 6726 6727
all 6728
all 6729
all 6730
ind 2994
= 25 51
imp 6733 89
all 6734
imp 6735 89
imp 235 121
imp 6670 6737
= 128 17
imp 6739 89
all 6740
imp 6741 89
imp 108 707
imp 6742 6743
all 6744
spec 125 5 3158
spec 6745 51 6746
spec 6738 1 6747
imp 1472 2859
all 6749
all 6750
= 239 1477
imp 6752 89
all 6753
imp 6754 89
+ 1482 51
= 17 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6755 6761
imp 6762 89
imp 6763 89
imp 6751 6764
imp 6765 89
imp 6766 89
imp 254 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
= 239 127
imp 6776 89
all 6777
imp 6778 89
imp 6779 2480
= 128 51
imp 6781 89
all 6782
imp 6783 89
= 1567 51
imp 6705 2490
imp 6786 89
imp 6787 89
imp 6785 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6784 6802
imp 6803 89
imp 6780 6804
imp 6805 89
imp 1069 2859
all 6807
all 6808
imp 6809 1088
imp 6810 89
imp 6811 89
imp 254 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 121
imp 6806 6821
imp 3146 1561
= 2262 51
imp 6824 89
all 6825
imp 6826 89
= 2267 51
imp 2316 1644
imp 6829 89
imp 6830 89
imp 6705 6831
imp 6832 89
imp 6833 89
imp 6828 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6827 6848
imp 6849 89
imp 6823 6850
imp 6851 89
imp 1034 2859
all 6853
all 6854
imp 6855 3480
imp 6856 89
imp 6857 89
imp 254 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 108
imp 6852 6867
all 6868
imp 6751 1491
imp 6870 89
imp 6871 89
imp 254 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 108
imp 6726 6881
all 6882
all 6883
spec 2842 51 3158
spec 6884 17 6885
spec 6869 5 6886
spec 6822 51 6887
mp 6726 6888 3158
spec 2888 17 3158
mp 6775 6889 6890
mp 6736 6748 6891
= 51 1
imp 6893 235
spec 110 51 3158
spec 6894 1 6895
mp 4068 4071 3158
subst 4054 1 51 6897 4102
mp 6893 6896 6898
mp 235 6892 6899
intro 6900
intro 6901
gen 6902
gen 6903
gen 6904
mp 6731 6732 6905
* 1 238
= 5 6907
imp 6908 89
imp 3491 6909
imp 6910 89
imp 6911 89
all 6912
imp 4467 2975
all 6914
all 6915
= 737 4476
imp 6917 89
all 6918
imp 6919 89
+ 4481 112
= 17 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6920 6926
imp 6927 89
imp 6928 89
imp 6916 6929
imp 6930 89
imp 6931 89
imp 254 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 3544 4983
imp 6941 89
imp 6942 89
imp 254 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 6909
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6940 6956
imp 865 2975
all 6958
all 6959
imp 6960 1457
imp 6961 89
imp 6962 89
imp 254 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 3369 6909
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6971 6976
all 6977
spec 2759 238 3158
spec 6978 112 6979
spec 6957 1 6980
mp 6658 6981 3158
spec 198 112 3158
mp 3157 6983 3158
+ 4474 1
= 6985 17
imp 6986 89
all 6987
imp 6988 89
imp 6989 191
= 25 1038
imp 6991 89
all 6992
imp 6993 89
= 1133 1611
s 1211
= 169 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 924
all 7001
all 7002
s 1220
* 7004 5
s 7005
= 1002 7006
imp 7007 89
all 7008
imp 7009 89
* 1 7006
+ 7011 274
= 17 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 7010 7017
imp 7018 89
imp 7019 89
imp 7003 7020
imp 7021 89
imp 7022 89
imp 254 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 1835
imp 7032 89
imp 7033 89
imp 6995 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 6994 7048
imp 7049 89
imp 6990 7050
imp 7051 89
imp 7052 89
all 7053
+ 3241 1
= 7055 17
imp 7056 89
all 7057
imp 7058 89
imp 7059 191
= 25 1003
imp 7061 89
all 7062
imp 7063 89
= 1133 1576
v n16
s 7066
= 169 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 924
all 7072
all 7073
s 1248
s 7075
* 7076 5
s 7077
= 1002 7078
imp 7079 89
all 7080
imp 7081 89
* 1 7078
+ 7083 274
= 17 7084
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
imp 7082 7089
imp 7090 89
imp 7091 89
imp 7074 7092
imp 7093 89
imp 7094 89
imp 254 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 1835
imp 7104 89
imp 7105 89
imp 7065 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7064 7120
imp 7121 89
imp 7060 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
spec 2141 635 3158
spec 7127 1 7128
= 7055 373
imp 7130 89
all 7131
imp 7132 89
imp 7133 191
= 737 1003
imp 7135 89
all 7136
imp 7137 89
= 2012 1576
imp 7103 2051
imp 7140 89
imp 7141 89
imp 7139 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7138 7156
imp 7157 89
imp 7134 7158
imp 7159 89
imp 7160 89
all 7161
+ 2021 1
= 7163 17
imp 7164 89
all 7165
imp 7166 89
imp 7167 191
= 25 1143
imp 7169 89
all 7170
imp 7171 89
= 1133 1257
v n17
s 7174
= 169 7175
imp 7176 89
all 7177
imp 7178 89
imp 7179 924
all 7180
all 7181
s 6996
* 7183 5
s 7184
= 1002 7185
imp 7186 89
all 7187
imp 7188 89
* 1 7185
+ 7190 274
= 17 7191
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 7189 7196
imp 7197 89
imp 7198 89
imp 7182 7199
imp 7200 89
imp 7201 89
imp 254 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 1835
imp 7211 89
imp 7212 89
imp 7173 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7172 7227
imp 7228 89
imp 7168 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
spec 2141 861 3158
spec 7234 6 7235
= 8 584
imp 7237 89
all 7238
imp 7239 89
= 7055 112
imp 7241 89
all 7242
imp 7243 89
imp 7244 1561
= 113 1003
imp 7246 89
all 7247
imp 7248 89
= 1871 1576
imp 7103 1923
imp 7251 89
imp 7252 89
imp 7250 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7249 7267
imp 7268 89
imp 7245 7269
imp 7270 89
s 3241
+ 7272 1
= 7273 373
imp 7274 89
all 7275
imp 7276 89
= 274 0
imp 7277 7278
= 737 3241
imp 7280 89
all 7281
imp 7282 89
= 2012 1758
s 7067
= 169 7285
imp 7286 89
all 7287
imp 7288 89
imp 7289 924
all 7290
all 7291
s 7076
* 7293 5
s 7294
= 1002 7295
imp 7296 89
all 7297
imp 7298 89
* 1 7295
+ 7300 274
= 17 7301
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 7299 7306
imp 7307 89
imp 7308 89
imp 7292 7309
imp 7310 89
imp 7311 89
imp 254 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
* 59 795
= 7321 17
imp 7322 89
imp 1099 7323
imp 7324 89
imp 7325 89
imp 2048 7326
imp 7327 89
imp 7328 89
imp 7320 7329
imp 7330 89
imp 7331 89
imp 7284 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7283 7346
imp 7347 89
imp 7279 7348
imp 7349 89
s 2021
+ 7351 1
= 7352 633
imp 7353 89
all 7354
imp 7355 89
= 584 0
imp 7356 7357
= 634 2021
imp 7359 89
all 7360
imp 7361 89
= 1678 6575
s 7175
= 169 7364
imp 7365 89
all 7366
imp 7367 89
imp 7368 924
all 7369
all 7370
s 7183
* 7372 5
s 7373
= 1002 7374
imp 7375 89
all 7376
imp 7377 89
* 1 7374
+ 7379 274
= 17 7380
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 7378 7385
imp 7386 89
imp 7387 89
imp 7371 7388
imp 7389 89
imp 7390 89
imp 254 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
* 59 994
= 7400 17
imp 7401 89
imp 1099 7402
imp 7403 89
imp 7404 89
imp 1714 7405
imp 7406 89
imp 7407 89
imp 7399 7408
imp 7409 89
imp 7410 89
imp 7363 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
imp 7362 7425
imp 7426 89
imp 7358 7427
imp 7428 89
= 7163 127
imp 7430 89
all 7431
imp 7432 89
imp 7433 2480
= 128 1143
imp 7435 89
all 7436
imp 7437 89
= 1567 1257
imp 7210 2490
imp 7440 89
imp 7441 89
imp 7439 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7438 7456
imp 7457 89
imp 7434 7458
imp 7459 89
= 7163 633
imp 7461 89
all 7462
imp 7463 89
imp 7464 191
= 634 1143
imp 7466 89
all 7467
imp 7468 89
= 1678 1257
imp 7210 1721
imp 7471 89
imp 7472 89
imp 7470 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7469 7487
imp 7488 89
imp 7465 7489
imp 7490 89
= 584 25
imp 7491 7492
imp 7460 7493
imp 7429 7494
+ 6583 1
= 7496 635
imp 7497 89
all 7498
imp 7499 89
= 591 0
imp 7500 7501
= 1002 1687
imp 7503 89
all 7504
imp 7505 89
+ 1003 112
= 7507 7004
v n18
s 7509
s 7510
= 169 7511
imp 7512 89
all 7513
imp 7514 89
imp 7515 924
all 7516
all 7517
s 7285
* 7519 5
s 7520
= 1002 7521
imp 7522 89
all 7523
imp 7524 89
* 1 7521
+ 7526 274
= 17 7527
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 7525 7532
imp 7533 89
imp 7534 89
imp 7518 7535
imp 7536 89
imp 7537 89
imp 254 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
= 634 1760
imp 7547 89
all 7548
imp 7549 89
+ 1765 127
= 17 7551
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 7550 7556
imp 7557 89
imp 7558 89
imp 1757 7559
imp 7560 89
imp 7561 89
imp 254 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
* 59 1135
= 7571 17
imp 7572 89
imp 1099 7573
imp 7574 89
imp 7575 89
imp 7570 7576
imp 7577 89
imp 7578 89
imp 7546 7579
imp 7580 89
imp 7581 89
imp 7508 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7506 7596
imp 7597 89
imp 7502 7598
imp 7599 89
+ 1687 1
= 7601 274
imp 7602 89
all 7603
imp 7604 89
imp 7605 1561
= 2262 1611
imp 7607 89
all 7608
imp 7609 89
= 2267 1220
= 169 7510
imp 7612 89
all 7613
imp 7614 89
imp 7615 924
all 7616
all 7617
* 7285 5
s 7619
= 1002 7620
imp 7621 89
all 7622
imp 7623 89
* 1 7620
+ 7625 274
= 17 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7624 7631
imp 7632 89
imp 7633 89
imp 7618 7634
imp 7635 89
imp 7636 89
imp 254 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 6831
imp 7646 89
imp 7647 89
imp 7611 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7610 7662
imp 7663 89
imp 7606 7664
imp 7665 89
= 7601 635
imp 7667 89
all 7668
imp 7669 89
imp 7670 191
= 1002 1611
imp 7672 89
all 7673
imp 7674 89
= 7507 1220
imp 7570 1718
imp 7677 89
imp 7678 89
imp 7645 7679
imp 7680 89
imp 7681 89
imp 7676 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7675 7696
imp 7697 89
imp 7671 7698
imp 7699 89
= 591 8
imp 7700 7701
imp 7666 7702
imp 7600 7703
all 7704
s 1758
+ 7706 1
= 7707 861
imp 7708 89
all 7709
imp 7710 89
imp 7711 2480
= 2256 1758
imp 7713 89
all 7714
imp 7715 89
+ 1143 112
= 7717 7076
v n19
s 7719
s 7720
= 169 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 924
all 7726
all 7727
s 7364
* 7729 5
s 7730
= 1002 7731
imp 7732 89
all 7733
imp 7734 89
* 1 7731
+ 7736 274
= 17 7737
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 7735 7742
imp 7743 89
imp 7744 89
imp 7728 7745
imp 7746 89
imp 7747 89
imp 254 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
= 169 7075
imp 7757 89
all 7758
imp 7759 89
imp 7760 924
all 7761
all 7762
* 6575 5
s 7764
= 634 7765
imp 7766 89
all 7767
imp 7768 89
* 1 7765
+ 7770 127
= 17 7771
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 7769 7776
imp 7777 89
imp 7778 89
imp 7763 7779
imp 7780 89
imp 7781 89
imp 254 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7790 2487
imp 7791 89
imp 7792 89
imp 7756 7793
imp 7794 89
imp 7795 89
imp 7718 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7716 7810
imp 7811 89
imp 7712 7812
imp 7813 89
+ 1758 1
= 7815 584
imp 7816 89
all 7817
imp 7818 89
imp 7819 1561
= 1204 1576
imp 7821 89
all 7822
imp 7823 89
= 1209 7075
= 169 7720
imp 7826 89
all 7827
imp 7828 89
imp 7829 924
all 7830
all 7831
* 7364 5
s 7833
= 1002 7834
imp 7835 89
all 7836
imp 7837 89
* 1 7834
+ 7839 274
= 17 7840
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 7838 7845
imp 7846 89
imp 7847 89
imp 7832 7848
imp 7849 89
imp 7850 89
imp 254 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 1284 1644
imp 7860 89
imp 7861 89
imp 7859 7862
imp 7863 89
imp 7864 89
imp 7825 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7824 7879
imp 7880 89
imp 7820 7881
imp 7882 89
= 7815 861
imp 7884 89
all 7885
imp 7886 89
imp 7887 191
= 2256 1576
imp 7889 89
all 7890
imp 7891 89
= 7717 7075
imp 7790 1718
imp 7894 89
imp 7895 89
imp 7859 7896
imp 7897 89
imp 7898 89
imp 7893 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7892 7913
imp 7914 89
imp 7888 7915
imp 7916 89
imp 7917 2915
imp 7883 7918
imp 7814 7919
all 7920
all 7921
s 6575
+ 7923 1
= 7924 633
imp 7925 89
all 7926
imp 7927 89
imp 7928 2480
= 634 6575
imp 7930 89
all 7931
imp 7932 89
= 1678 7183
v n20
s 7935
s 7936
= 169 7937
imp 7938 89
all 7939
imp 7940 89
imp 7941 924
all 7942
all 7943
s 7511
* 7945 5
s 7946
= 1002 7947
imp 7948 89
all 7949
imp 7950 89
* 1 7947
+ 7952 274
= 17 7953
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
imp 7951 7958
imp 7959 89
imp 7960 89
imp 7944 7961
imp 7962 89
imp 7963 89
imp 254 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 2893
imp 7973 89
imp 7974 89
imp 7934 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7933 7989
imp 7990 89
imp 7929 7991
imp 7992 89
+ 6575 1
= 7994 127
imp 7995 89
all 7996
imp 7997 89
imp 7998 1561
= 128 1257
imp 8000 89
all 8001
imp 8002 89
= 1567 6996
= 169 7936
imp 8005 89
all 8006
imp 8007 89
imp 8008 924
all 8009
all 8010
* 7511 5
s 8012
= 1002 8013
imp 8014 89
all 8015
imp 8016 89
* 1 8013
+ 8018 274
= 17 8019
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
imp 8017 8024
imp 8025 89
imp 8026 89
imp 8011 8027
imp 8028 89
imp 8029 89
imp 254 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 8038 1647
imp 8039 89
imp 8040 89
imp 8004 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8003 8055
imp 8056 89
imp 7999 8057
imp 8058 89
= 7994 633
imp 8060 89
all 8061
imp 8062 89
imp 8063 191
= 634 1257
imp 8065 89
all 8066
imp 8067 89
= 1678 6996
imp 8038 1721
imp 8070 89
imp 8071 89
imp 8069 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 8068 8086
imp 8087 89
imp 8064 8088
imp 8089 89
imp 8090 2915
imp 8059 8091
imp 7993 8092
all 8093
all 8094
all 8095
spec 2922 1038 3158
spec 8096 17 8097
spec 7922 274 8098
spec 7705 5 8099
spec 7495 1 8100
= 7352 5
imp 8102 89
all 8103
imp 8104 89
imp 8105 7357
= 8 2021
imp 8107 89
all 8108
imp 8109 89
= 992 6575
imp 1065 7405
imp 8112 89
imp 8113 89
imp 7399 8114
imp 8115 89
imp 8116 89
imp 8111 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8110 8131
imp 8132 89
imp 8106 8133
imp 8134 89
subst 8135 584 168 3158 3158
mp 7350 8101 8136
mp 7271 8137 3158
mp 7160 8138 3158
subst 3691 274 8 8139 3693
+ 112 17
+ 8141 1
= 8142 5
imp 8143 89
all 8144
imp 8145 89
* 112 238
= 1 274
refl 127
law 8149
subst 8148 127 8147 3158 8150
* 127 238
= 19 8152
imp 8153 89
all 8154
imp 8155 89
= 19 18
imp 8157 89
all 8158
imp 8159 89
= 8142 8141
imp 8161 89
all 8162
imp 8163 89
imp 8146 8146
imp 8164 8165
+ 992 1
= 8167 17
imp 8168 89
all 8169
imp 8170 89
= 8167 5
imp 8172 89
all 8173
imp 8174 89
imp 108 8175
imp 8171 8176
all 8177
spec 125 8 3158
spec 8178 8 8179
spec 8166 8147 8180
= 8 8
= 18 1
imp 8183 8146
spec 110 8 3158
spec 8184 8 8185
refl 8
law 8187
mp 8182 8186 8188
mp 8160 8181 8189
+ 127 127
+ 8191 1
= 8192 8152
imp 8193 89
all 8194
imp 8195 89
= 19 8191
imp 8197 89
all 8198
imp 8199 89
+ 274 274
= 8142 8201
imp 8202 89
all 8203
imp 8204 89
+ 8201 1
= 8206 5
imp 8207 89
all 8208
imp 8209 89
imp 8210 8146
imp 8205 8211
+ 112 112
spec 8178 8213 8179
spec 8212 8147 8214
= 25 127
imp 8216 89
all 8217
imp 8218 89
= 113 274
imp 8220 89
all 8221
imp 8222 89
= 8142 547
imp 8224 89
all 8225
imp 8226 89
imp 108 8227
imp 8223 8228
= 128 584
imp 8230 89
all 8231
imp 8232 89
+ 584 5
= 134 8234
imp 8235 89
all 8236
imp 8237 89
imp 108 8238
imp 8233 8239
all 8240
= 2262 112
imp 8242 89
all 8243
imp 8244 89
+ 274 17
+ 8246 1
= 8247 135
imp 8248 89
all 8249
imp 8250 89
imp 108 8251
imp 8245 8252
all 8253
all 8254
spec 144 5 3158
spec 8255 112 8256
spec 8241 1 8257
spec 8229 112 8258
= 2256 1613
imp 8260 89
all 8261
imp 8262 89
+ 1618 584
= 17 8264
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 8263 8269
imp 8270 89
imp 8271 89
imp 3623 8272
imp 8273 89
imp 8274 89
imp 254 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
imp 1572 2975
all 8284
all 8285
= 737 1578
imp 8287 89
all 8288
imp 8289 89
+ 1583 112
= 17 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 8290 8296
imp 8297 89
imp 8298 89
imp 8286 8299
imp 8300 89
imp 8301 89
imp 254 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8310 121
imp 7460 8311
imp 1252 2975
all 8313
all 8314
= 737 1259
imp 8316 89
all 8317
imp 8318 89
+ 1264 112
= 17 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8319 8325
imp 8326 89
imp 8327 89
imp 8315 8328
imp 8329 89
imp 8330 89
imp 254 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8339 108
imp 7666 8340
all 8341
= 7815 112
imp 8343 89
all 8344
imp 8345 89
imp 8346 1561
= 113 1576
imp 8348 89
all 8349
imp 8350 89
= 1871 7075
imp 7859 1923
imp 8353 89
imp 8354 89
imp 8352 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8351 8369
imp 8370 89
imp 8347 8371
imp 8372 89
imp 1215 2975
all 8374
all 8375
= 737 1222
imp 8377 89
all 8378
imp 8379 89
+ 1227 112
= 17 8381
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
imp 8380 8386
imp 8387 89
imp 8388 89
imp 8376 8389
imp 8390 89
imp 8391 89
imp 254 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 108
imp 8373 8401
all 8402
all 8403
spec 8404 17 3158
spec 8342 5 8405
spec 8312 112 8406
mp 7271 8407 3158
mp 8283 8408 3158
mp 8219 8259 8409
imp 7464 1561
imp 7210 2515
imp 8412 89
imp 8413 89
imp 7470 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 7469 8428
imp 8429 89
imp 8411 8430
imp 8431 89
imp 8310 108
imp 8432 8433
imp 7670 1561
imp 7570 1644
imp 8436 89
imp 8437 89
imp 7645 8438
imp 8439 89
imp 8440 89
imp 7676 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 7675 8455
imp 8456 89
imp 8435 8457
imp 8458 89
imp 8459 8340
all 8460
spec 8404 168 3158
spec 8461 1 8462
spec 8434 112 8463
mp 7160 8464 3158
mp 8283 8465 3158
mp 436 8410 8466
mp 8200 8215 8467
= 8213 8147
= 8191 1
imp 8470 8210
spec 110 8213 3158
spec 8471 8147 8472
= 1 8152
= 8152 1
+ 51 51
* 112 8476
* 127 8476
= 8478 1
* 112 51
+ 8480 8480
* 127 51
+ 8482 8482
= 8483 1
+ 112 8480
+ 127 8482
= 8486 128
spec 53 112 3158
refl 8485
law 8489
subst 8487 8480 112 8488 8490
+ 1 8482
= 8483 8492
refl 8481
law 8494
subst 8493 8480 112 8488 8495
subst 8484 8485 8213 8491 8496
* 127 231
+ 8482 4895
= 8498 8499
* 274 8
+ 5783 4413
= 8501 8502
all 8503
spec 74 112 3158
spec 8504 51 8505
spec 8500 51 8506
subst 8479 8481 8213 8497 8507
= 8152 4895
= 1 8476
= 8476 1
+ 51 0
s 8512
= 8513 193
add0 51
law 8515
refl 8513
law 8517
subst 8514 8512 51 8516 8518
addS 51 0
law 8520
subst 8511 8513 238 8519 8521
refl 8476
law 8523
subst 8510 8476 238 8522 8524
refl 8147
law 8526
subst 8509 238 8476 8525 8527
subst 8475 8477 8213 8508 8528
subst 8474 8147 8213 8529 8527
mp 8469 8473 8530
mp 8196 8468 8531
mp 8156 8190 8532
subst 8146 8147 127 8151 8533
subst 7240 8 274 8140 8534
mp 4793 3158 8535
intro 8536
gen 8537
mp 7162 7236 8538
intro 8539
dne 8540
mp 2541 3158 8541
intro 8542
gen 8543
mp 7054 7129 8544
intro 8545
dne 8546
mp 132 3158 8547
intro 8548
gen 8549
mp 3161 6984 8550
intro 8551
dne 8552
mp 117 3158 8553
intro 8554
= 1 112
s 1743
+ 8557 1
= 8558 0
imp 8559 89
all 8560
imp 8561 89
imp 8562 1331
= 2 1743
imp 8564 89
all 8565
imp 8566 89
= 1333 3241
= 169 7004
imp 8569 89
all 8570
imp 8571 89
imp 8572 924
all 8573
all 8574
* 7706 5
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
imp 8575 8591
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
imp 8602 1391
imp 8603 89
imp 8604 89
imp 8568 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8567 8619
imp 8620 89
imp 8563 8621
imp 8622 89
imp 8562 2480
imp 8602 3940
imp 8625 89
imp 8626 89
imp 8568 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8567 8641
imp 8642 89
imp 8624 8643
imp 8644 89
s 4432
+ 8646 1
= 8647 0
imp 8648 89
all 8649
imp 8650 89
imp 8651 3156
= 2 4432
imp 8653 89
all 8654
imp 8655 89
= 1333 2021
= 169 7076
imp 8658 89
all 8659
imp 8660 89
imp 8661 924
all 8662
all 8663
* 7923 5
s 8665
= 1002 8666
imp 8667 89
all 8668
imp 8669 89
* 1 8666
+ 8671 274
= 17 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 8670 8677
imp 8678 89
imp 8679 89
imp 8664 8680
imp 8681 89
imp 8682 89
imp 254 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 1382 3274
imp 8692 89
imp 8693 89
imp 8691 8694
imp 8695 89
imp 8696 89
imp 8657 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
imp 8656 8711
imp 8712 89
imp 8652 8713
imp 8714 89
imp 8651 191
imp 8691 2370
imp 8717 89
imp 8718 89
imp 8657 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8656 8733
imp 8734 89
imp 8716 8735
imp 8736 89
= 112 1
imp 8737 8738
imp 8715 8739
s 4474
+ 8741 1
= 8742 0
imp 8743 89
all 8744
imp 8745 89
imp 8746 1561
= 2 4474
imp 8748 89
all 8749
imp 8750 89
= 1333 1687
= 169 7183
imp 8753 89
all 8754
imp 8755 89
imp 8756 924
all 8757
all 8758
s 7004
* 8760 5
s 8761
= 1002 8762
imp 8763 89
all 8764
imp 8765 89
* 1 8762
+ 8767 274
= 17 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8766 8773
imp 8774 89
imp 8775 89
imp 8759 8776
imp 8777 89
imp 8778 89
imp 254 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 3915
imp 8788 89
imp 8789 89
imp 8752 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
imp 8751 8804
imp 8805 89
imp 8747 8806
imp 8807 89
imp 8746 191
imp 8787 2370
imp 8810 89
imp 8811 89
imp 8752 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8751 8826
imp 8827 89
imp 8809 8828
imp 8829 89
imp 8830 104
imp 8808 8831
all 8832
= 7273 112
imp 8834 89
all 8835
imp 8836 89
imp 8837 1561
= 113 3241
imp 8839 89
all 8840
imp 8841 89
= 1871 1758
imp 7320 1923
imp 8844 89
imp 8845 89
imp 8843 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8842 8860
imp 8861 89
imp 8838 8862
imp 8863 89
imp 8837 191
imp 7320 1948
imp 8866 89
imp 8867 89
imp 8843 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 8842 8882
imp 8883 89
imp 8865 8884
imp 8885 89
imp 8886 104
imp 8864 8887
all 8888
all 8889
spec 1974 872 3158
spec 8890 0 8891
spec 8833 17 8892
spec 8740 51 8893
= 8647 5
imp 8895 89
all 8896
imp 8897 89
imp 8898 3156
= 8 4432
imp 8900 89
all 8901
imp 8902 89
= 992 2021
imp 1065 3274
imp 8905 89
imp 8906 89
imp 8691 8907
imp 8908 89
imp 8909 89
imp 8904 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 8903 8924
imp 8925 89
imp 8899 8926
imp 8927 89
subst 8928 112 0 3158 3158
mp 8645 8894 8929
spec 1412 872 3158
mp 8623 8930 8931
refl 17
law 8933
subst 8556 17 51 8932 8934
= 634 4476
imp 8936 89
all 8937
imp 8938 89
+ 4481 127
= 17 8940
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 8939 8945
imp 8946 89
imp 8947 89
imp 6916 8948
imp 8949 89
imp 8950 89
imp 254 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 3237 2975
all 8960
all 8961
= 737 3243
imp 8963 89
all 8964
imp 8965 89
+ 3248 112
= 17 8967
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 8966 8972
imp 8973 89
imp 8974 89
imp 8962 8975
imp 8976 89
imp 8977 89
imp 254 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 8986 235
imp 3193 235
all 8988
spec 2927 238 3158
spec 314 51 3158
mp 4384 8990 8991
spec 8989 633 8992
spec 8987 5 8993
mp 8959 8994 3158
subst 354 51 17 8935 8995
mp 117 3158 8996
intro 8997
mp 3157 8555 8998
intro 8999
dne 9000
intro 9001
mp 6908 3158 3158
intro 9003
intro 9004
mp 6910 3158 9005
intro 9006
dne 9007
mp 6908 9002 9008
intro 9009
mp 3491 3158 3158
intro 9011
intro 9012
mp 6910 3158 9013
intro 9014
dne 9015
mp 3491 9010 9016
intro 9017
mp 6911 9018 3158
mp 117 3158 9019
intro 9020
gen 9021
mp 6913 6982 9022
intro 9023
dne 9024
intro 9025
intro 9026
gen 9027
gen 9028
gen 9029
intro 9030
gen 9031
mp 6665 6906 9032
mp 2995 6562 9033
intro 9034
imp 2718 235
all 9036
imp 2925 9037
all 9038
imp 2435 235
all 9040
ind 2925
imp 258 845
all 9043
all 9044
imp 9045 1430
imp 9046 89
imp 9047 89
imp 254 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 1442
spec 2437 5 3158
spec 9057 1 9058
mp 2435 9059 3158
subst 4054 1 51 9060 4102
subst 235 51 1 9061 4104
intro 9062
gen 9063
mp 9041 9042 9064
imp 3096 1088
imp 9066 89
imp 9067 89
imp 254 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
= 5 5772
imp 9077 89
imp 9076 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 2811 9083
imp 5612 89
imp 5392 9085
all 9086
spec 2759 17 3158
spec 9087 5 9088
spec 9084 1 9089
mp 2718 9090 3158
mp 2750 3158 3158
intro 9092
intro 9093
mp 2752 3158 9094
intro 9095
dne 9096
subst 3717 5 2749 9097 3875
spec 326 1 3158
spec 325 112 9099
imp 9076 235
spec 9101 1 3158
mp 2748 3158 3158
intro 9103
intro 9104
mp 2752 3158 9105
intro 9106
dne 9107
mp 2748 9102 9108
mp 235 9100 9109
mp 432 9110 3158
subst 235 2749 5 9098 9111
mp 319 3158 9112
intro 9113
gen 9114
mp 2755 9091 9115
intro 9116
dne 9117
intro 9118
gen 9119
intro 9120
gen 9121
mp 9039 9065 9122
intro 9123
gen 9124
mp 2928 9035 9125
intro 9126
+ 4432 1
= 9128 635
imp 9129 89
all 9130
imp 9131 89
imp 9132 3156
= 1002 861
imp 9134 89
all 9135
imp 9136 89
= 7507 1143
= 1002 7765
imp 9139 89
all 9140
imp 9141 89
+ 7770 274
= 17 9143
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
imp 9142 9148
imp 9149 89
imp 9150 89
imp 7763 9151
imp 9152 89
imp 9153 89
imp 254 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 7570 3274
imp 9163 89
imp 9164 89
imp 9162 9165
imp 9166 89
imp 9167 89
imp 9138 9168
imp 9169 89
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9137 9182
imp 9183 89
imp 9133 9184
imp 9185 89
imp 9132 191
imp 9162 7679
imp 9188 89
imp 9189 89
imp 9138 9190
imp 9191 89
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 9137 9204
imp 9205 89
imp 9187 9206
imp 9207 89
imp 9208 8738
imp 9186 9209
= 6985 861
imp 9211 89
all 9212
imp 9213 89
imp 9214 1561
= 2256 1038
imp 9216 89
all 9217
imp 9218 89
= 7717 1611
imp 7790 1644
imp 9221 89
imp 9222 89
imp 7031 9223
imp 9224 89
imp 9225 89
imp 9220 9226
imp 9227 89
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 9219 9240
imp 9241 89
imp 9215 9242
imp 9243 89
imp 9214 191
imp 7031 7896
imp 9246 89
imp 9247 89
imp 9220 9248
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9219 9262
imp 9263 89
imp 9245 9264
imp 9265 89
imp 9266 104
imp 9244 9267
all 9268
imp 7244 191
imp 7103 1948
imp 9271 89
imp 9272 89
imp 7250 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 7249 9287
imp 9288 89
imp 9270 9289
imp 9290 89
imp 9291 104
imp 7271 9292
all 9293
all 9294
spec 1974 633 3158
spec 9295 373 9296
spec 9269 17 9297
spec 9210 8 9298
mp 2914 9299 3158
imp 2260 2480
imp 2316 2487
imp 9302 89
imp 9303 89
imp 2292 9304
imp 9305 89
imp 9306 89
imp 2268 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 2266 9321
imp 9322 89
imp 9301 9323
imp 9324 89
= 2256 635
imp 9326 89
all 9327
imp 9328 89
imp 9329 191
= 1002 584
imp 9331 89
all 9332
imp 9333 89
= 7507 795
imp 2292 7679
imp 9336 89
imp 9337 89
imp 9335 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9334 9352
imp 9353 89
imp 9330 9354
imp 9355 89
imp 9132 3799
* 59 3058
= 9358 17
imp 9359 89
imp 1099 9360
imp 9361 89
imp 9362 89
imp 7570 9363
imp 9364 89
imp 9365 89
imp 9162 9366
imp 9367 89
imp 9368 89
imp 9138 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 9137 9383
imp 9384 89
imp 9357 9385
imp 9386 89
imp 9356 9387
imp 9325 9388
imp 1201 1561
imp 1247 7862
imp 9391 89
imp 9392 89
imp 1210 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 1208 9407
imp 9408 89
imp 9390 9409
imp 9410 89
= 1197 861
imp 9412 89
all 9413
imp 9414 89
imp 9415 191
= 2256 591
imp 9417 89
all 9418
imp 9419 89
= 7717 994
imp 1247 7896
imp 9422 89
imp 9423 89
imp 9421 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9420 9438
imp 9439 89
imp 9416 9440
imp 9441 89
imp 9214 216
imp 7790 1792
imp 9444 89
imp 9445 89
imp 7031 9446
imp 9447 89
imp 9448 89
imp 9220 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9219 9463
imp 9464 89
imp 9443 9465
imp 9466 89
imp 9442 9467
imp 9411 9468
all 9469
+ 1003 1
= 9471 112
imp 9472 89
all 9473
imp 9474 89
imp 9475 1561
= 113 762
imp 9477 89
all 9478
imp 9479 89
= 1871 1135
= 169 7066
imp 9482 89
all 9483
imp 9484 89
imp 9485 924
all 9486
all 9487
* 7075 5
s 9489
= 1002 9490
imp 9491 89
all 9492
imp 9493 89
* 1 9490
+ 9495 274
= 17 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 9494 9501
imp 9502 89
imp 9503 89
imp 9488 9504
imp 9505 89
imp 9506 89
imp 254 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9515 1923
imp 9516 89
imp 9517 89
imp 9481 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9480 9532
imp 9533 89
imp 9476 9534
imp 9535 89
= 9471 373
imp 9537 89
all 9538
imp 9539 89
imp 9540 191
= 737 762
imp 9542 89
all 9543
imp 9544 89
= 2012 1135
imp 9515 2051
imp 9547 89
imp 9548 89
imp 9546 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 9545 9563
imp 9564 89
imp 9541 9565
imp 9566 89
imp 7133 216
imp 7103 2110
imp 9569 89
imp 9570 89
imp 7139 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 7138 9585
imp 9586 89
imp 9568 9587
imp 9588 89
imp 9567 9589
imp 9536 9590
all 9591
all 9592
spec 2136 127 3158
spec 9593 112 9594
spec 9470 5 9595
spec 9389 1 9596
mp 1668 9597 3158
mp 1742 9598 3158
mp 1816 9300 9599
intro 9600
intro 9601
intro 9602
gen 9603
gen 9604
gen 9605
gen 9606
gen 9607
mp 2923 9127 9608
intro 9609
= 169 635
imp 9611 89
all 9612
imp 9613 89
imp 9614 2859
all 9615
all 9616
* 3299 5
s 9618
= 239 9619
imp 9620 89
all 9621
imp 9622 89
* 1 9619
+ 9624 51
= 17 9625
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
imp 9623 9630
imp 9631 89
imp 9632 89
imp 9617 9633
imp 9634 89
imp 9635 89
imp 254 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 2888 9644
all 9645
imp 258 2859
all 9647
all 9648
imp 9649 298
imp 9650 89
imp 9651 89
imp 254 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
ind 2888
spec 309 51 3158
mp 9660 9661 9662
imp 865 2859
all 9664
all 9665
imp 9666 1457
imp 9667 89
imp 9668 89
imp 254 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
* 51 51
spec 56 51 3158
imp 755 2859
all 9680
all 9681
imp 9682 849
imp 9683 89
imp 9684 89
imp 254 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
s 8480
+ 9694 1
= 9695 874
imp 9696 89
all 9697
imp 9698 89
+ 879 8480
= 17 9700
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
imp 9699 9705
imp 9706 89
imp 9707 89
imp 9666 9708
imp 9709 89
imp 9710 89
imp 254 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 9693 9719
all 9720
spec 902 51 3158
spec 9721 1 9722
spec 9720 51 9723
mp 2888 9724 3158
subst 9677 9678 51 9679 9725
intro 9726
gen 9727
mp 9646 9663 9728
mp 2889 9610 9729
intro 9730
imp 2695 89
all 9732
= 9471 127
imp 9734 89
all 9735
imp 9736 89
imp 9737 191
= 128 762
imp 9739 89
all 9740
imp 9741 89
= 1567 1135
imp 9515 2170
imp 9744 89
imp 9745 89
imp 9743 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9742 9760
imp 9761 89
imp 9738 9762
imp 9763 89
imp 9764 2193
imp 9765 89
imp 9766 89
imp 2166 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
spec 2208 112 3158
spec 9778 17 9779
spec 6180 1 6181
spec 6744 5 9781
imp 2260 3156
imp 2292 3277
imp 9784 89
imp 9785 89
imp 2268 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 2266 9800
imp 9801 89
imp 9783 9802
imp 9803 89
= 9471 591
imp 9805 89
all 9806
imp 9807 89
imp 9808 191
= 3377 762
imp 9810 89
all 9811
imp 9812 89
= 3382 1135
imp 3407 1718
imp 9815 89
imp 9816 89
imp 9515 9817
imp 9818 89
imp 9819 89
imp 9814 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9813 9834
imp 9835 89
imp 9809 9836
imp 9837 89
imp 9838 2193
imp 9839 89
imp 9840 89
imp 1920 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9849 707
imp 9804 9850
+ 1143 1
= 9852 762
imp 9853 89
all 9854
imp 9855 89
imp 9856 191
+ 762 1
= 9858 795
imp 9859 89
all 9860
imp 9861 89
+ 1135 112
= 9863 1256
= 169 7174
imp 9865 89
all 9866
imp 9867 89
imp 9868 924
all 9869
all 9870
* 6996 5
s 9872
= 1002 9873
imp 9874 89
all 9875
imp 9876 89
* 1 9873
+ 9878 274
= 17 9879
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
imp 9877 9884
imp 9885 89
imp 9886 89
imp 9871 9887
imp 9888 89
imp 9889 89
imp 254 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
= 634 9490
imp 9899 89
all 9900
imp 9901 89
+ 9495 127
= 17 9903
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
imp 9902 9908
imp 9909 89
imp 9910 89
imp 9488 9911
imp 9912 89
imp 9913 89
imp 254 9914
imp 9915 89
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
imp 9922 1718
imp 9923 89
imp 9924 89
imp 9898 9925
imp 9926 89
imp 9927 89
imp 9864 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9862 9942
imp 9943 89
imp 9857 9944
imp 9945 89
imp 9946 2193
imp 9947 89
imp 9948 89
imp 1638 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 9957 108
imp 9411 9958
all 9959
+ 1611 1
= 9961 274
imp 9962 89
all 9963
imp 9964 89
imp 9965 191
= 2262 994
imp 9967 89
all 9968
imp 9969 89
= 2267 1219
= 169 7509
imp 9972 89
all 9973
imp 9974 89
imp 9975 924
all 9976
all 9977
* 7067 5
s 9979
= 1002 9980
imp 9981 89
all 9982
imp 9983 89
* 1 9980
+ 9985 274
= 17 9986
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 9984 9991
imp 9992 89
imp 9993 89
imp 9978 9994
imp 9995 89
imp 9996 89
imp 254 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 10005 2319
imp 10006 89
imp 10007 89
imp 9971 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
all 10020
imp 10021 89
imp 9970 10022
imp 10023 89
imp 9966 10024
imp 10025 89
imp 10026 2193
imp 10027 89
imp 10028 89
imp 1065 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 10037 108
imp 9536 10038
all 10039
all 10040
spec 2356 127 3158
spec 10041 112 10042
spec 9960 17 10043
spec 9851 1 10044
mp 2511 10045 3158
mp 2695 10046 3158
mp 121 9782 10047
imp 9838 2821
imp 10049 89
imp 10050 89
imp 1920 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 4346 108
imp 10059 10060
imp 9946 2821
imp 10062 89
imp 10063 89
imp 1638 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 4796 4983
imp 10073 89
imp 10074 89
imp 254 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 10083 108
imp 10072 10084
all 10085
imp 10026 2821
imp 10087 89
imp 10088 89
imp 1065 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 4622
all 10098
all 10099
spec 2837 127 3158
spec 10100 112 10101
spec 10086 1 10102
spec 10061 5 10103
mp 2695 10104 3158
mp 3107 10105 3158
mp 204 10048 10106
mp 117 3158 10107
intro 10108
gen 10109
mp 9733 9780 10110
intro 10111
dne 10112
intro 10113
intro 10114
gen 10115
gen 10116
gen 10117
gen 10118
mp 2843 9731 10119
intro 10120
imp 4467 924
all 10122
all 10123
imp 10124 8948
imp 10125 89
imp 10126 89
imp 254 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 9356 2821
imp 10136 89
imp 10137 89
imp 10135 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 2811 108
imp 10146 10147
all 10148
all 10149
imp 2836 10150
all 10151
= 1002 0
imp 10153 89
all 10154
imp 10155 89
imp 10156 191
= 2 274
imp 10158 89
all 10159
imp 10160 89
= 1333 762
imp 1603 2370
imp 10163 89
imp 10164 89
imp 10162 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 10161 10179
imp 10180 89
imp 10157 10181
imp 10182 89
imp 10183 2821
imp 10184 89
imp 10185 89
imp 1382 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 9056 108
imp 10194 10195
all 10196
all 10197
ind 2836
imp 3984 121
spec 110 5 3158
spec 10200 1 10201
imp 5447 1442
spec 2437 17 3158
spec 10203 1 10204
mp 9056 10205 3158
subst 4054 1 51 10206 4102
= 2256 0
imp 10208 89
all 10209
imp 10210 89
imp 10211 191
= 2 584
imp 10213 89
all 10214
imp 10215 89
= 1333 795
imp 2292 2370
imp 10218 89
imp 10219 89
imp 10217 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10216 10234
imp 10235 89
imp 10212 10236
imp 10237 89
imp 10238 2193
imp 10239 89
imp 10240 89
imp 1382 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 1442
spec 2404 17 3158
spec 10250 5 10251
mp 10194 10252 3158
subst 3984 51 1 10207 10253
mp 104 10202 10254
intro 10255
intro 10256
gen 10257
gen 10258
mp 10198 10199 10259
imp 9076 89
all 10261
imp 755 4332
all 10263
all 10264
imp 10265 849
imp 10266 89
imp 10267 89
imp 254 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
spec 907 112 3158
spec 10279 17 10280
imp 9849 89
all 10282
= 9852 127
imp 10284 89
all 10285
imp 10286 89
imp 10287 191
= 128 795
imp 10289 89
all 10290
imp 10291 89
= 1567 1256
imp 9898 2170
imp 10294 89
imp 10295 89
imp 10293 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
imp 10292 10310
imp 10311 89
imp 10288 10312
imp 10313 89
imp 10314 2193
imp 10315 89
imp 10316 89
imp 2166 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
spec 2208 127 3158
spec 10328 112 10329
imp 1208 2263
= 3377 584
imp 10332 89
all 10333
imp 10334 89
imp 10335 191
imp 10336 89
imp 10331 10337
imp 10338 89
imp 10339 89
all 10340
= 25 762
imp 10342 89
all 10343
imp 10344 89
= 8 591
imp 10345 10346
= 9858 17
imp 10348 89
all 10349
imp 10350 89
imp 10351 191
imp 10352 89
imp 10347 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
spec 2447 274 3158
spec 10358 127 10359
* 5 17
+ 10361 1
= 10362 127
imp 10363 89
all 10364
imp 10365 89
= 2262 10361
imp 10367 89
all 10368
imp 10369 89
* 17 112
= 1204 10371
imp 10372 89
all 10373
imp 10374 89
+ 10371 1
= 10376 5
imp 10377 89
all 10378
imp 10379 89
imp 10380 3216
imp 10375 10381
= 3377 17
imp 10383 89
all 10384
imp 10385 89
= 3377 5
imp 10387 89
all 10388
imp 10389 89
imp 108 10390
imp 10386 10391
all 10392
spec 125 127 3158
spec 10393 64 10394
spec 10382 112 10395
= 127 64
= 274 1
imp 10398 3216
spec 110 127 3158
spec 10399 64 10400
= 169 2615
imp 10402 89
all 10403
imp 10404 89
imp 10405 924
all 10406
all 10407
s 2556
* 10409 5
s 10410
= 634 10411
imp 10412 89
all 10413
imp 10414 89
* 1 10411
+ 10416 127
= 17 10417
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 10415 10422
imp 10423 89
imp 10424 89
imp 10408 10425
imp 10426 89
imp 10427 89
imp 254 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
= 9852 2564
imp 10437 89
all 10438
imp 10439 89
imp 10440 191
+ 2564 1
= 10442 795
imp 10443 89
all 10444
imp 10445 89
+ 1135 51
+ 10447 112
= 10448 1256
+ 7066 51
= 169 10450
imp 10451 89
all 10452
imp 10453 89
imp 10454 924
all 10455
all 10456
s 2607
* 10458 5
s 10459
= 634 10460
imp 10461 89
all 10462
imp 10463 89
* 1 10460
+ 10465 127
= 17 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 10464 10471
imp 10472 89
imp 10473 89
imp 10457 10474
imp 10475 89
imp 10476 89
imp 254 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10485 1718
imp 10486 89
imp 10487 89
imp 9898 10488
imp 10489 89
imp 10490 89
imp 10449 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
imp 10446 10505
imp 10506 89
imp 10441 10507
imp 10508 89
= 584 59
imp 10510 89
imp 10509 10511
imp 10512 89
imp 10513 89
imp 10436 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
+ 1219 51
= 169 10523
imp 10524 89
all 10525
imp 10526 89
imp 10527 924
all 10528
all 10529
s 10447
* 10531 5
s 10532
= 634 10533
imp 10534 89
all 10535
imp 10536 89
* 1 10533
+ 10538 127
= 17 10539
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 10537 10544
imp 10545 89
imp 10546 89
imp 10530 10547
imp 10548 89
imp 10549 89
imp 254 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
= 9961 2604
imp 10559 89
all 10560
imp 10561 89
imp 10562 191
+ 2604 1
= 10564 994
imp 10565 89
all 10566
imp 10567 89
+ 2615 112
= 10569 1219
+ 7174 51
= 169 10571
imp 10572 89
all 10573
imp 10574 89
imp 10575 924
all 10576
all 10577
+ 1211 51
s 10579
* 10580 5
s 10581
= 634 10582
imp 10583 89
all 10584
imp 10585 89
* 1 10582
+ 10587 127
= 17 10588
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 10586 10593
imp 10594 89
imp 10595 89
imp 10578 10596
imp 10597 89
imp 10598 89
imp 254 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10607 1718
imp 10608 89
imp 10609 89
imp 10005 10610
imp 10611 89
imp 10612 89
imp 10570 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10568 10627
imp 10628 89
imp 10563 10629
imp 10630 89
= 591 59
imp 10632 89
imp 10631 10633
imp 10634 89
imp 10635 89
imp 10558 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
= 8234 591
imp 9813 10645
= 9858 591
imp 10647 89
all 10648
imp 10649 89
imp 10650 1561
imp 10651 89
imp 10646 10652
imp 10653 89
= 9961 795
imp 10655 89
all 10656
imp 10657 89
imp 10658 191
+ 795 1
= 10660 994
imp 10661 89
all 10662
imp 10663 89
+ 1256 112
= 10665 1219
= 634 9873
imp 10667 89
all 10668
imp 10669 89
+ 9878 127
= 17 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 10670 10676
imp 10677 89
imp 10678 89
imp 9871 10679
imp 10680 89
imp 10681 89
imp 254 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 10690 1718
imp 10691 89
imp 10692 89
imp 10005 10693
imp 10694 89
imp 10695 89
imp 10666 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
imp 10664 10710
imp 10711 89
imp 10659 10712
imp 10713 89
imp 10714 2193
imp 10715 89
imp 10716 89
imp 2316 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
all 10723
imp 10724 89
= 274 59
imp 10725 10726
imp 10654 10727
imp 10644 10728
+ 1576 1
= 10730 2556
imp 10731 89
all 10732
imp 10733 89
imp 10734 191
+ 2556 1
= 10736 1135
imp 10737 89
all 10738
imp 10739 89
+ 10523 112
= 10741 1248
= 169 7719
imp 10743 89
all 10744
imp 10745 89
imp 10746 924
all 10747
all 10748
* 7175 5
s 10750
= 1002 10751
imp 10752 89
all 10753
imp 10754 89
* 1 10751
+ 10756 274
= 17 10757
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
imp 10755 10762
imp 10763 89
imp 10764 89
imp 10749 10765
imp 10766 89
imp 10767 89
imp 254 10768
imp 10769 89
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
+ 7509 51
= 169 10777
imp 10778 89
all 10779
imp 10780 89
imp 10781 924
all 10782
all 10783
s 10450
* 10785 5
s 10786
= 634 10787
imp 10788 89
all 10789
imp 10790 89
* 1 10787
+ 10792 127
= 17 10793
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 10791 10798
imp 10799 89
imp 10800 89
imp 10784 10801
imp 10802 89
imp 10803 89
imp 254 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 1718
imp 10813 89
imp 10814 89
imp 10776 10815
imp 10816 89
imp 10817 89
imp 10742 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 10740 10832
imp 10833 89
imp 10735 10834
imp 10835 89
= 762 59
imp 10837 89
imp 10836 10838
imp 10839 89
imp 10840 89
imp 2643 10841
imp 10842 89
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
+ 591 5
= 10850 762
imp 9862 10851
= 10660 762
imp 10853 89
all 10854
imp 10855 89
imp 10856 1561
imp 10857 89
imp 10852 10858
imp 10859 89
= 10730 994
imp 10861 89
all 10862
imp 10863 89
imp 10864 191
+ 994 1
= 10866 1135
imp 10867 89
all 10868
imp 10869 89
+ 1219 112
= 10871 1248
= 634 9980
imp 10873 89
all 10874
imp 10875 89
+ 9985 127
= 17 10877
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
imp 10876 10882
imp 10883 89
imp 10884 89
imp 9978 10885
imp 10886 89
imp 10887 89
imp 254 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 10896 1718
imp 10897 89
imp 10898 89
imp 10776 10899
imp 10900 89
imp 10901 89
imp 10872 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10870 10916
imp 10917 89
imp 10865 10918
imp 10919 89
imp 10920 2193
imp 10921 89
imp 10922 89
imp 1284 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 10510
imp 10860 10932
imp 10849 10933
all 10934
= 169 10579
imp 10936 89
all 10937
imp 10938 89
imp 10939 924
all 10940
all 10941
s 10523
* 10943 5
s 10944
= 634 10945
imp 10946 89
all 10947
imp 10948 89
* 1 10945
+ 10950 127
= 17 10951
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
imp 10949 10956
imp 10957 89
imp 10958 89
imp 10942 10959
imp 10960 89
imp 10961 89
imp 254 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
+ 1257 1
= 10971 10447
imp 10972 89
all 10973
imp 10974 89
imp 10975 191
+ 10447 1
= 10977 1256
imp 10978 89
all 10979
imp 10980 89
+ 2607 112
= 10982 1211
= 169 7935
imp 10984 89
all 10985
imp 10986 89
imp 10987 924
all 10988
all 10989
* 7510 5
s 10991
= 1002 10992
imp 10993 89
all 10994
imp 10995 89
* 1 10992
+ 10997 274
= 17 10998
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
imp 10996 11003
imp 11004 89
imp 11005 89
imp 10990 11006
imp 11007 89
imp 11008 89
imp 254 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
+ 7719 51
= 169 11018
imp 11019 89
all 11020
imp 11021 89
imp 11022 924
all 11023
all 11024
s 10571
* 11026 5
s 11027
= 634 11028
imp 11029 89
all 11030
imp 11031 89
* 1 11028
+ 11033 127
= 17 11034
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 11032 11039
imp 11040 89
imp 11041 89
imp 11025 11042
imp 11043 89
imp 11044 89
imp 254 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 11053 1718
imp 11054 89
imp 11055 89
imp 11017 11056
imp 11057 89
imp 11058 89
imp 10983 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
imp 10981 11073
imp 11074 89
imp 10976 11075
imp 11076 89
imp 11077 2236
imp 11078 89
imp 11079 89
imp 10970 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
+ 762 5
= 11089 795
imp 10664 11090
= 10866 795
imp 11092 89
all 11093
imp 11094 89
imp 11095 1561
imp 11096 89
imp 11091 11097
imp 11098 89
= 10971 1135
imp 11100 89
all 11101
imp 11102 89
imp 11103 191
+ 1135 1
= 11105 1256
imp 11106 89
all 11107
imp 11108 89
+ 1248 112
= 11110 1211
= 634 10751
imp 11112 89
all 11113
imp 11114 89
+ 10756 127
= 17 11116
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 11115 11121
imp 11122 89
imp 11123 89
imp 10749 11124
imp 11125 89
imp 11126 89
imp 254 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11135 1718
imp 11136 89
imp 11137 89
imp 11017 11138
imp 11139 89
imp 11140 89
imp 11111 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 11109 11155
imp 11156 89
imp 11104 11157
imp 11158 89
imp 11159 2193
imp 11160 89
imp 11161 89
imp 3407 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 2192
imp 11099 11171
imp 11088 11172
all 11173
all 11174
+ 1220 1
= 11176 2593
imp 11177 89
all 11178
imp 11179 89
imp 11180 191
= 2599 1219
imp 11182 89
all 11183
imp 11184 89
= 2605 7066
v n21
= 169 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 924
all 11192
all 11193
* 7720 5
s 11195
= 1002 11196
imp 11197 89
all 11198
imp 11199 89
* 1 11196
+ 11201 274
= 17 11202
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
imp 11200 11207
imp 11208 89
imp 11209 89
imp 11194 11210
imp 11211 89
imp 11212 89
imp 254 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 11221 2646
imp 11222 89
imp 11223 89
imp 11186 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 11185 11238
imp 11239 89
imp 11181 11240
imp 11241 89
imp 11242 2236
imp 11243 89
imp 11244 89
imp 2592 11245
imp 11246 89
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
= 128 1135
imp 11254 89
all 11255
imp 11256 89
= 135 994
imp 11257 11258
= 11105 127
imp 11260 89
all 11261
imp 11262 89
imp 11263 1561
imp 11264 89
imp 11259 11265
imp 11266 89
= 11176 584
imp 11268 89
all 11269
imp 11270 89
imp 11271 191
= 1204 1219
imp 11273 89
all 11274
imp 11275 89
= 1209 7066
imp 11221 2213
imp 11278 89
imp 11279 89
imp 11277 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11276 11294
imp 11295 89
imp 11272 11296
imp 11297 89
imp 11298 2193
imp 11299 89
imp 11300 89
imp 1194 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11309 2192
imp 11267 11310
imp 11253 11311
all 11312
all 11313
all 11314
spec 2702 584 3158
spec 11315 274 11316
spec 11175 127 11317
spec 10935 1 11318
spec 10729 5 11319
= 9961 112
imp 11321 89
all 11322
imp 11323 89
imp 11324 191
= 113 994
imp 11326 89
all 11327
imp 11328 89
= 1871 1219
imp 10005 1948
imp 11331 89
imp 11332 89
imp 11330 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11329 11347
imp 11348 89
imp 11325 11349
imp 11350 89
imp 11351 10633
imp 11352 89
imp 11353 89
imp 1537 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
= 861 1
+ 51 274
= 1 2593
+ 1 584
= 1204 11366
spec 15 274 3158
spec 11367 51 11368
refl 5907
law 11370
subst 11365 5907 11364 11369 11371
= 2593 1
= 5500 193
add0 274
law 11375
refl 5460
law 11377
subst 11374 5459 274 11376 11378
addS 274 0
law 11380
subst 11373 5460 635 11379 11381
subst 11365 5907 635 11382 11371
subst 11363 5907 11364 11369 11383
subst 11363 11364 5907 11372 11384
subst 11362 635 5907 11385 3158
mp 10522 11320 11386
mp 10339 11387 3158
mp 10072 11388 3158
mp 10397 10401 11389
mp 10370 10396 11390
+ 5110 1
= 11392 127
imp 11393 89
all 11394
imp 11395 89
= 10362 5110
imp 11397 89
all 11398
imp 11399 89
* 762 127
= 10376 11401
imp 11402 89
all 11403
imp 11404 89
+ 11401 1
= 11406 5
imp 11407 89
all 11408
imp 11409 89
imp 11410 10380
imp 11405 11411
* 112 127
+ 11413 1
= 11414 17
imp 11415 89
all 11416
imp 11417 89
= 11414 5
imp 11419 89
all 11420
imp 11421 89
imp 108 11422
imp 11418 11423
all 11424
* 584 17
spec 125 64 3158
spec 11425 11426 11427
spec 11412 112 11428
imp 10346 89
all 11430
imp 11431 89
* 762 5
= 10376 11433
imp 11434 89
all 11435
imp 11436 89
imp 121 11437
imp 10345 11438
= 113 795
imp 11440 89
all 11441
imp 11442 89
+ 421 1
* 795 5
= 11444 11445
imp 11446 89
all 11447
imp 11448 89
imp 108 11449
imp 11443 11450
all 11451
spec 157 1 3158
spec 156 584 11453
spec 11452 5 11454
spec 11439 17 11455
imp 9813 1205
imp 10650 191
imp 11458 89
imp 11457 11459
imp 11460 89
= 8 762
imp 11462 89
all 11463
imp 11464 89
imp 11461 11465
= 25 795
imp 11467 89
all 11468
imp 11469 89
imp 11470 11462
= 10660 17
imp 11472 89
all 11473
imp 11474 89
imp 11475 191
imp 11476 89
imp 11471 11477
imp 11478 89
= 8 795
imp 11480 89
all 11481
imp 11482 89
imp 11479 11483
all 11484
spec 2706 584 3158
spec 11485 274 11486
spec 11466 1 11487
mp 10339 11488 3158
mp 11432 11456 11489
imp 4796 1019
imp 11491 89
imp 11492 89
imp 254 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 10714 2236
imp 11502 89
imp 11503 89
imp 2316 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 5233 121
imp 11512 11513
imp 10920 2821
imp 11515 89
imp 11516 89
imp 1284 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 1607 4647
all 11526
all 11527
imp 11528 3636
imp 11529 89
imp 11530 89
imp 254 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 108
imp 11525 11540
all 11541
spec 11542 5 3158
spec 11514 17 11543
mp 10072 11544 3158
mp 11501 11545 3158
mp 447 11490 11546
mp 11400 11429 11547
= 11426 112
= 5110 1
imp 11550 11410
spec 110 11426 3158
spec 11551 112 11552
= 1 127
= 127 1
* 17 584
= 1 5110
* 591 1
= 11558 5661
spec 66 584 3158
spec 11559 17 11560
refl 11426
law 11562
subst 11557 11426 11556 11561 11563
= 2256 3243
imp 11565 89
all 11566
imp 11567 89
+ 3248 584
= 17 11569
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
imp 11568 11574
imp 11575 89
imp 11576 89
imp 4526 11577
imp 11578 89
imp 11579 89
imp 254 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
all 11586
imp 11587 89
= 2256 1145
imp 11589 89
all 11590
imp 11591 89
+ 1150 584
= 17 11593
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
imp 11592 11598
imp 11599 89
imp 11600 89
imp 4818 11601
imp 11602 89
imp 11603 89
imp 254 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
= 737 2023
imp 11613 89
all 11614
imp 11615 89
+ 2028 112
= 17 11617
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
imp 11616 11622
imp 11623 89
imp 11624 89
imp 4596 11625
imp 11626 89
imp 11627 89
imp 254 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
* 112 591
= 1 11637
imp 11636 11638
imp 11612 11639
imp 11528 1627
imp 11641 89
imp 11642 89
imp 254 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 1683 4647
all 11652
all 11653
= 737 1689
imp 11655 89
all 11656
imp 11657 89
+ 1694 112
= 17 11659
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
imp 11658 11664
imp 11665 89
imp 11666 89
imp 11654 11667
imp 11668 89
imp 11669 89
imp 254 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
= 1 2719
imp 11678 11679
imp 11651 11680
all 11681
imp 2781 5041
all 11683
all 11684
imp 11685 2800
imp 11686 89
imp 11687 89
imp 254 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
= 1 3017
imp 11696 11697
imp 5055 11698
all 11699
all 11700
spec 2818 584 3158
spec 11701 274 11702
spec 11682 17 11703
spec 11640 112 11704
mp 11501 11705 3158
mp 11588 11706 3158
subst 11555 11556 11426 11564 11707
refl 112
law 11709
subst 11554 112 11426 11708 11710
mp 11549 11553 11711
mp 11396 11548 11712
mp 10366 11391 11713
mp 2541 3158 11714
intro 11715
gen 11716
mp 10341 10360 11717
intro 11718
dne 11719
mp 132 3158 11720
intro 11721
gen 11722
mp 10283 10330 11723
intro 11724
dne 11725
mp 117 3158 11726
intro 11727
gen 11728
mp 10262 10281 11729
intro 11730
dne 11731
intro 11732
intro 11733
gen 11734
gen 11735
intro 11736
gen 11737
mp 10152 10260 11738
gen 11739
mp 2838 10121 11740
intro 11741
* 127 584
s 11743
+ 11744 1
= 11745 2786
imp 11746 89
all 11747
imp 11748 89
+ 2791 11743
= 17 11750
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 11749 11755
imp 11756 89
imp 11757 89
imp 2784 11758
imp 11759 89
imp 11760 89
imp 254 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
= 634 4434
imp 11770 89
all 11771
imp 11772 89
+ 4439 127
= 17 11774
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 11773 11779
imp 11780 89
imp 11781 89
imp 4428 11782
imp 11783 89
imp 11784 89
imp 254 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 4428 6647
imp 11794 89
imp 11795 89
imp 254 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11804 104
imp 11793 11805
imp 4470 8948
imp 11807 89
imp 11808 89
imp 254 11809
imp 11810 89
imp 11811 89
all 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 4470 6929
imp 11818 89
imp 11819 89
imp 254 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 104
imp 11817 11829
all 11830
imp 1472 4363
all 11832
all 11833
imp 11834 1526
imp 11835 89
imp 11836 89
imp 254 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11834 1491
imp 11846 89
imp 11847 89
imp 254 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11856 104
imp 11845 11857
all 11858
all 11859
spec 2776 112 3158
spec 11860 168 11861
spec 11831 1 11862
spec 11806 2812 11863
mp 2811 11864 3158
s 11637
+ 11866 1
= 11867 4434
imp 11868 89
all 11869
imp 11870 89
+ 4439 11637
= 17 11872
imp 11873 89
all 11874
imp 11875 89
imp 11876 89
imp 11871 11877
imp 11878 89
imp 11879 89
imp 4428 11880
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
imp 9076 11891
imp 865 4332
all 11893
all 11894
= 4692 874
imp 11896 89
all 11897
imp 11898 89
+ 879 4690
= 17 11900
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
imp 11899 11905
imp 11906 89
imp 11907 89
imp 11895 11908
imp 11909 89
imp 11910 89
imp 254 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
all 11917
imp 11918 89
imp 10276 11919
all 11920
spec 902 112 3158
spec 11921 17 11922
spec 11892 5 11923
mp 2771 11924 3158
mp 11769 11865 11925
intro 11926
intro 11927
gen 11928
gen 11929
gen 11930
gen 11931
mp 2819 11742 11932
intro 11933
= 634 2786
imp 11935 89
all 11936
imp 11937 89
+ 2791 127
= 17 11939
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
imp 11938 11944
imp 11945 89
imp 11946 89
imp 2784 11947
imp 11948 89
imp 11949 89
imp 254 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 2811 104
imp 11958 11959
all 11960
all 11961
imp 2775 11962
all 11963
imp 9045 1371
imp 11965 89
imp 11966 89
imp 254 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 9056 104
imp 11975 11976
all 11977
all 11978
ind 2775
spec 10203 5 10204
mp 11975 11981 3158
subst 3984 51 1 10207 11982
intro 11983
intro 11984
gen 11985
gen 11986
mp 11979 11980 11987
= 17 5772
imp 11989 89
imp 9076 11990
imp 11991 89
imp 11992 89
all 11993
imp 4346 5608
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
imp 11804 11999
imp 11895 1457
imp 12001 89
imp 12002 89
imp 254 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 11856 5643
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 12011 12016
all 12017
spec 2759 112 3158
spec 12018 17 12019
spec 12000 5 12020
mp 11958 12021 3158
= 17 4414
imp 12023 89
imp 4346 12024
imp 12025 89
imp 12026 89
all 12027
imp 10083 5643
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 11828 12033
spec 5670 112 5671
spec 12034 5 12035
mp 11793 12036 3158
= 112 17
= 11556 1
mp 12023 3158 3158
intro 12040
intro 12041
mp 12025 3158 12042
intro 12043
dne 12044
subst 8556 17 4414 12045 8934
= 11556 5641
imp 4335 1054
imp 12048 89
imp 12049 89
imp 254 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
imp 10083 3984
imp 11501 12059
imp 5233 104
imp 4829 12061
all 12062
spec 12063 5 3158
spec 12060 1 12064
= 112 275
imp 12066 89
imp 12058 12067
mp 12058 3158 3158
intro 12069
intro 12070
mp 12068 3158 12071
intro 12072
dne 12073
mp 12058 12065 12074
mp 4346 3158 3158
intro 12076
intro 12077
mp 12025 3158 12078
intro 12079
dne 12080
mp 4346 12075 12081
refl 275
law 12083
subst 12047 5 1 12082 12084
subst 12039 4414 17 12046 12085
mp 12066 3158 3158
intro 12087
intro 12088
mp 12068 3158 12089
intro 12090
dne 12091
subst 11555 275 17 12086 12092
mp 12038 3158 12093
intro 12094
gen 12095
mp 12028 12037 12096
intro 12097
dne 12098
mp 37 3158 12099
intro 12100
gen 12101
mp 11994 12022 12102
intro 12103
dne 12104
intro 12105
intro 12106
gen 12107
gen 12108
intro 12109
gen 12110
mp 11964 11988 12111
gen 12112
mp 2777 11934 12113
intro 12114
imp 11994 89
= 112 4414
imp 12117 89
imp 4346 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
* 635 17
s 12124
= 7 12125
imp 12126 89
all 12127
imp 12128 89
* 1 12125
+ 12130 5
= 112 12131
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 12129 12136
imp 12137 89
imp 12138 89
all 12139
= 274 266
imp 12141 89
all 12142
imp 12143 89
imp 12144 89
imp 264 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
all 12150
spec 410 5 3158
spec 12151 1 12152
spec 408 112 12153
= 127 5641
imp 12155 89
imp 10083 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
spec 12159 1 3158
= 127 247
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
imp 245 12167
imp 12168 89
= 584 266
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
imp 264 12174
imp 12175 89
= 584 3024
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
imp 3023 12181
imp 12182 89
imp 12176 12183
imp 1069 12184
all 12185
all 12186
= 169 1074
imp 12188 89
all 12189
imp 12190 89
+ 1079 17
= 127 12192
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
imp 12191 12197
imp 12198 89
imp 12199 89
imp 12187 12200
imp 12201 89
imp 12202 89
imp 12169 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
spec 4344 17 3158
= 239 4162
imp 12210 89
all 12211
imp 12212 89
* 1 4162
+ 12214 51
= 112 12215
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 12213 12220
imp 12221 89
* 278 127
s 12223
= 2721 12224
imp 12225 89
all 12226
imp 12227 89
* 1 12224
+ 12229 2719
= 274 12230
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 12228 12235
imp 12236 89
imp 819 12237
imp 1472 12238
all 12239
all 12240
imp 12241 12139
imp 12242 89
imp 12243 89
imp 12222 12244
imp 12245 89
spec 12206 5 3158
mp 12222 3158 3158
= 7 456
imp 12249 89
all 12250
imp 12251 89
* 1 456
+ 12253 5
= 584 12254
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
imp 12252 12259
imp 12260 89
* 3299 274
s 12262
= 3019 12263
imp 12264 89
all 12265
imp 12266 89
* 1 12263
+ 12268 3017
= 584 12269
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 12267 12274
imp 12275 89
imp 12261 12276
imp 7138 12277
* 278 584
s 12279
= 4319 12280
imp 12281 89
all 12282
imp 12283 89
* 1 12280
+ 12285 4317
= 591 12286
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 12284 12291
imp 12292 89
imp 600 12293
imp 4467 12294
all 12295
spec 12296 5 3158
spec 12278 1 12297
= 3377 1038
imp 12299 89
all 12300
imp 12301 89
= 9858 5
imp 12303 89
all 12304
imp 12305 89
imp 12306 3690
imp 9545 12307
spec 4156 584 4158
spec 12308 861 12309
mp 1472 12310 3158
spec 102 584 3158
mp 12302 12311 12312
mp 2781 12298 12313
mp 819 12314 3158
intro 12315
intro 12316
gen 12317
gen 12318
mp 12241 3158 12319
mp 12138 12320 3158
intro 12321
mp 12243 12248 12322
intro 12323
mp 12246 12247 12324
intro 12325
mp 12208 12209 12326
intro 12327
mp 4346 3158 12328
* 1743 17
s 12330
= 2408 12331
imp 12332 89
all 12333
imp 12334 89
* 1 12331
+ 12336 2406
= 112 12337
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
imp 12335 12342
imp 12343 89
= 634 12331
imp 12345 89
all 12346
imp 12347 89
+ 12336 127
= 112 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 12348 12354
imp 12355 89
* 4432 112
s 12357
= 1002 12358
imp 12359 89
all 12360
imp 12361 89
* 1 12358
+ 12363 274
= 127 12364
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
imp 12362 12369
imp 12370 89
= 7 12358
imp 12372 89
all 12373
imp 12374 89
+ 12363 5
= 127 12376
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
imp 12375 12381
imp 12382 89
imp 12383 11555
imp 12371 12384
* 4474 127
s 12386
= 169 12387
imp 12388 89
all 12389
imp 12390 89
* 1 12387
+ 12392 17
= 274 12393
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
imp 12391 12398
imp 12399 89
= 7 12387
imp 12401 89
all 12402
imp 12403 89
+ 12392 5
= 274 12405
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
imp 12404 12410
imp 12411 89
imp 12412 104
imp 12400 12413
all 12414
= 169 456
imp 12416 89
all 12417
imp 12418 89
+ 12253 17
= 584 12420
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 12419 12425
imp 12426 89
imp 12261 104
imp 12427 12428
all 12429
all 12430
= 591 534
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 532 12436
imp 12437 89
= 591 689
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 688 12443
imp 12444 89
imp 12445 104
imp 12438 12446
all 12447
all 12448
all 12449
spec 702 17 3158
spec 12450 5 12451
spec 12431 633 12452
spec 12415 112 12453
spec 12385 4414 12454
mp 12356 12455 3158
= 1002 635
imp 12457 89
all 12458
imp 12459 89
= 2256 861
imp 12461 89
all 12462
imp 12463 89
* 861 112
s 12465
= 7 12466
imp 12467 89
all 12468
imp 12469 89
* 1 12466
+ 12471 5
= 127 12472
imp 12473 89
all 12474
imp 12475 89
imp 12476 89
imp 12470 12477
imp 12478 89
= 832 12358
imp 12480 89
all 12481
imp 12482 89
+ 12363 830
= 127 12484
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
imp 12483 12489
imp 12490 89
imp 12479 12491
imp 12464 12492
imp 2781 12238
all 12494
spec 12495 127 3158
spec 12493 1 12496
spec 92 633 3158
mp 12460 12497 12498
mp 12138 12499 3158
mp 12344 12456 12500
mp 12117 12329 12501
intro 12502
mp 12120 12162 12503
intro 12504
mp 12161 3158 12505
intro 12506
gen 12507
mp 12140 12154 12508
intro 12509
dne 12510
intro 12511
mp 1456 3158 3158
intro 12513
intro 12514
mp 2708 3158 12515
intro 12516
dne 12517
mp 1456 12512 12518
intro 12519
mp 868 3158 3158
intro 12521
intro 12522
mp 2708 3158 12523
intro 12524
dne 12525
mp 868 12520 12526
intro 12527
mp 2709 3158 3158
intro 12529
intro 12530
mp 2711 3158 12531
intro 12532
dne 12533
mp 2709 12528 12534
intro 12535
mp 254 3158 3158
intro 12537
intro 12538
mp 2711 3158 12539
intro 12540
dne 12541
mp 254 12536 12542
intro 12543
mp 2712 12544 3158
mp 12123 3158 12545
intro 12546
gen 12547
mp 2714 3158 12548
intro 12549
dne 12550
mp 12116 3158 12551
intro 12552
gen 12553
mp 2717 3158 12554
intro 12555
dne 12556
intro 12557
gen 12558
gen 12559
gen 12560
mp 2760 12115 12561
intro 12562
imp 117 89
= 13 17
spec 352 5 3158
+ 5 17
= 12567 1
mp 2439 3158 3158
intro 12569
intro 12570
mp 2442 3158 12571
intro 12572
dne 12573
imp 707 89
imp 12575 436
spec 206 17 3158
spec 12576 5 12577
mp 12564 12578 3158
mp 447 12574 12579
spec 15 1 3158
spec 14 5 12581
subst 12568 8 17 12580 12582
mp 12565 12566 12583
intro 12584
mp 354 3158 12585
intro 12586
mp 2440 3158 3158
intro 12588
intro 12589
mp 2442 3158 12590
intro 12591
dne 12592
mp 117 12593 3158
subst 4054 1 0 12594 4102
subst 436 0 1 12595 3838
mp 354 3158 12596
intro 12597
mp 12564 12587 12598
intro 12599
dne 12600
intro 12601
gen 12602
gen 12603
gen 12604
mp 2707 12563 12605
intro 12606
imp 1037 3480
imp 12608 89
imp 12609 89
imp 254 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
all 12619
spec 988 112 3158
= 112 69
imp 2234 89
all 12623
= 9471 17
imp 12625 89
all 12626
imp 12627 89
imp 12628 191
= 1133 1135
imp 9515 1835
imp 12631 89
imp 12632 89
imp 12630 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
imp 10345 12647
imp 12648 89
imp 12629 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
spec 2141 274 3158
spec 12654 127 12655
= 127 421
+ 591 51
= 9471 12658
imp 12659 89
all 12660
imp 12661 89
imp 12662 191
+ 12658 1
= 12664 762
imp 12665 89
all 12666
imp 12667 89
+ 2556 112
= 12669 1135
imp 10970 1718
imp 12671 89
imp 12672 89
imp 9515 12673
imp 12674 89
imp 12675 89
imp 12670 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
imp 12668 12690
imp 12691 89
imp 12663 12692
imp 12693 89
imp 12694 89
all 12695
= 9852 17
imp 12697 89
all 12698
imp 12699 89
imp 12700 191
= 1133 1256
imp 9898 1835
imp 12703 89
imp 12704 89
imp 12702 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 11470 12719
imp 12720 89
imp 12701 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
spec 2141 584 3158
spec 12726 5907 12727
= 274 5456
= 584 1
* 6528 1
* 1038 112
* 12732 5
= 12733 1
* 1 861
* 17 12735
* 5 1038
* 112 12737
= 12738 1
* 17 4157
* 274 127
= 1 12741
* 112 4124
= 4413 12743
imp 9808 1561
imp 9515 3410
imp 12746 89
imp 12747 89
imp 9814 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
all 12760
imp 12761 89
imp 9813 12762
imp 12763 89
imp 12745 12764
imp 12765 89
imp 10726 89
imp 10714 12767
imp 12768 89
imp 12769 89
imp 2316 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
imp 10920 10511
imp 12779 89
imp 12780 89
imp 1284 12781
imp 12782 89
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
all 12787
imp 12788 89
imp 1610 8272
imp 12790 89
imp 12791 89
imp 254 12792
imp 12793 89
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
= 127 328
imp 9946 12801
imp 12800 12802
imp 12789 12803
imp 11159 10633
imp 12805 89
imp 12806 89
imp 3407 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 10714 10726
imp 2316 12816
imp 12815 12817
all 12818
= 11176 1256
imp 12820 89
all 12821
imp 12822 89
imp 12823 191
+ 1256 1
= 12825 1219
imp 12826 89
all 12827
imp 12828 89
+ 1211 112
= 12830 7066
= 634 10992
imp 12832 89
all 12833
imp 12834 89
+ 10997 127
= 17 12836
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 12835 12841
imp 12842 89
imp 12843 89
imp 10990 12844
imp 12845 89
imp 12846 89
imp 254 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 12855 1718
imp 12856 89
imp 12857 89
imp 11221 12858
imp 12859 89
imp 12860 89
imp 12831 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12829 12875
imp 12876 89
imp 12824 12877
imp 12878 89
imp 12879 2236
imp 12880 89
imp 12881 89
imp 9922 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
imp 10920 2192
imp 1284 12891
imp 12890 12892
all 12893
all 12894
+ 7075 1
= 12896 584
imp 12897 89
all 12898
imp 12899 89
imp 12900 191
= 1204 1248
imp 12902 89
all 12903
imp 12904 89
= 1209 7174
v n22
= 169 12907
imp 12908 89
all 12909
imp 12910 89
imp 12911 924
all 12912
all 12913
* 7936 5
s 12915
= 1002 12916
imp 12917 89
all 12918
imp 12919 89
* 1 12916
+ 12921 274
= 17 12922
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 12920 12927
imp 12928 89
imp 12929 89
imp 12914 12930
imp 12931 89
imp 12932 89
imp 254 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 12941 2213
imp 12942 89
imp 12943 89
imp 12906 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
imp 12905 12958
imp 12959 89
imp 12901 12960
imp 12961 89
imp 12962 2236
imp 12963 89
imp 12964 89
imp 1194 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
= 10971 127
imp 12974 89
all 12975
imp 12976 89
imp 12977 191
= 128 1256
imp 12979 89
all 12980
imp 12981 89
= 1567 1211
imp 11017 2170
imp 12984 89
imp 12985 89
imp 12983 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 12982 13000
imp 13001 89
imp 12978 13002
imp 13003 89
imp 13004 2192
imp 2166 13005
imp 12973 13006
all 13007
all 13008
all 13009
spec 2254 591 3158
spec 13010 584 13011
spec 12895 112 13012
spec 12819 17 13013
spec 12804 5 13014
mp 12778 13015 3158
mp 1170 13016 3158
mp 12766 13017 3158
subst 11554 112 69 13018 11710
* 274 421
= 13020 1
* 5 6307
= 1 12743
= 12743 1
* 10361 127
* 10371 1
* 17 328
= 13026 13027
* 148 1
* 112 59
= 13029 13030
all 13031
spec 86 5 3158
spec 13032 17 13033
spec 13028 127 13034
* 69 127
* 421 274
= 13037 4414
= 328 2749
spec 66 17 3158
spec 13039 5 13040
refl 13036
law 13042
subst 13038 69 10361 13041 13043
= 1 13037
* 421 1
* 112 70
= 13046 13047
all 5782
spec 86 17 3158
spec 13049 5 13050
spec 13048 127 13051
subst 13045 13036 12740 13052 13043
subst 13024 13036 13025 13044 13053
subst 13024 13025 13022 13035 13054
refl 12740
law 13056
subst 13023 12740 13022 13055 13057
* 127 10361
* 274 10371
= 13060 1
* 5 146
* 17 3055
= 13063 70
spec 4415 17 4416
refl 13062
law 13066
subst 13064 146 6307 13065 13067
* 4157 17
* 4124 1
* 17 4413
= 13070 13071
spec 13032 127 13033
spec 13072 17 13073
* 4266 17
* 4230 112
= 13076 2749
refl 13075
law 13078
subst 13077 4266 4157 4417 13079
= 1 13076
* 4230 1
* 274 70
= 13082 13083
* 4278 1
* 584 59
= 13085 13086
all 13087
spec 86 127 3158
spec 13088 5 13089
spec 13084 17 13090
subst 13081 13075 13059 13091 13079
subst 13061 13075 13069 13080 13092
subst 13061 13069 13062 13074 13093
subst 13061 13062 13022 13068 13094
= 13020 4413
* 127 69
refl 13097
law 13098
subst 13096 69 10361 13041 13099
subst 13021 13059 13022 13095 13100
subst 13021 13022 12740 13058 13101
subst 12744 69 112 13019 13102
refl 5456
law 13104
subst 12742 5456 12740 13103 13105
= 12738 328
= 3058 591
imp 9813 13108
imp 10650 1202
imp 13110 89
imp 13109 13111
imp 13112 89
= 9471 1038
imp 13114 89
all 13115
imp 13116 89
imp 13117 191
= 1197 762
imp 13119 89
all 13120
imp 13121 89
+ 1611 112
= 13123 1135
= 634 7006
imp 13125 89
all 13126
imp 13127 89
+ 7011 127
= 17 13129
imp 13130 89
all 13131
imp 13132 89
imp 13133 89
imp 13128 13134
imp 13135 89
imp 13136 89
imp 7003 13137
imp 13138 89
imp 13139 89
imp 254 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
imp 13148 1718
imp 13149 89
imp 13150 89
imp 9515 13151
imp 13152 89
imp 13153 89
imp 13124 13154
imp 13155 89
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13122 13168
imp 13169 89
imp 13118 13170
imp 13171 89
imp 9856 2480
imp 9922 2487
imp 13174 89
imp 13175 89
imp 9898 13176
imp 13177 89
imp 13178 89
imp 9864 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
all 13191
imp 13192 89
imp 9862 13193
imp 13194 89
imp 13173 13195
imp 13196 89
= 9852 1003
imp 13198 89
all 13199
imp 13200 89
imp 13201 1561
= 9471 795
imp 13203 89
all 13204
imp 13205 89
+ 1576 112
= 13207 1256
= 634 7078
imp 13209 89
all 13210
imp 13211 89
+ 7083 127
= 17 13213
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
imp 13212 13218
imp 13219 89
imp 13220 89
imp 7074 13221
imp 13222 89
imp 13223 89
imp 254 13224
imp 13225 89
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
all 13230
imp 13231 89
imp 13232 1644
imp 13233 89
imp 13234 89
imp 9898 13235
imp 13236 89
imp 13237 89
imp 13208 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
imp 13206 13252
imp 13253 89
imp 13202 13254
imp 13255 89
imp 9862 9810
imp 10856 191
imp 13258 89
imp 13257 13259
imp 13260 89
= 12737 70
imp 13261 13262
imp 13256 13263
imp 13197 13264
imp 10658 3156
imp 10690 3274
imp 13267 89
imp 13268 89
imp 10005 13269
imp 13270 89
imp 13271 89
imp 10666 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 10664 13286
imp 13287 89
imp 13266 13288
imp 13289 89
= 9961 1143
imp 13291 89
all 13292
imp 13293 89
imp 13294 1561
= 9852 994
imp 13296 89
all 13297
imp 13298 89
+ 1257 112
= 13300 1219
= 634 7185
imp 13302 89
all 13303
imp 13304 89
+ 7190 127
= 17 13306
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
imp 13305 13311
imp 13312 89
imp 13313 89
imp 7182 13314
imp 13315 89
imp 13316 89
imp 254 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 13325 1644
imp 13326 89
imp 13327 89
imp 10005 13328
imp 13329 89
imp 13330 89
imp 13301 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 13299 13345
imp 13346 89
imp 13295 13347
imp 13348 89
imp 10664 9859
imp 11095 191
imp 13351 89
imp 13350 13352
imp 13353 89
* 5 1003
= 13355 328
imp 13354 13356
imp 13349 13357
imp 13290 13358
all 13359
imp 10864 2480
imp 10896 2487
imp 13362 89
imp 13363 89
imp 10776 13364
imp 13365 89
imp 13366 89
imp 10872 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 10870 13381
imp 13382 89
imp 13361 13383
imp 13384 89
= 10730 1611
imp 13386 89
all 13387
imp 13388 89
imp 13389 1561
= 9961 1135
imp 13391 89
all 13392
imp 13393 89
+ 1220 112
= 13395 1248
= 634 7620
imp 13397 89
all 13398
imp 13399 89
+ 7625 127
= 17 13401
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 13400 13406
imp 13407 89
imp 13408 89
imp 7618 13409
imp 13410 89
imp 13411 89
imp 254 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
imp 13420 1644
imp 13421 89
imp 13422 89
imp 10776 13423
imp 13424 89
imp 13425 89
imp 13396 13426
imp 13427 89
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
imp 13394 13440
imp 13441 89
imp 13390 13442
imp 13443 89
imp 10870 10661
= 11105 994
imp 13446 89
all 13447
imp 13448 89
imp 13449 191
imp 13450 89
imp 13445 13451
imp 13452 89
* 5 1143
= 13454 70
imp 13453 13455
imp 13444 13456
imp 13385 13457
all 13458
all 13459
imp 12977 2480
imp 11017 2490
imp 13462 89
imp 13463 89
imp 12983 13464
imp 13465 89
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
imp 12982 13478
imp 13479 89
imp 13461 13480
imp 13481 89
= 10971 633
imp 13483 89
all 13484
imp 13485 89
imp 13486 1561
= 634 1256
imp 13488 89
all 13489
imp 13490 89
= 1678 1211
imp 11017 2515
imp 13493 89
imp 13494 89
imp 13492 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 13491 13509
imp 13510 89
imp 13487 13511
imp 13512 89
= 113 1135
imp 12982 13514
= 12825 127
imp 13516 89
all 13517
imp 13518 89
imp 13519 191
imp 13520 89
imp 13515 13521
imp 13522 89
imp 13523 2547
imp 13513 13524
imp 13482 13525
all 13526
all 13527
all 13528
spec 2554 591 3158
spec 13529 584 13530
spec 13460 5 13531
spec 13360 1 13532
spec 13265 127 13533
mp 12766 13534 3158
= 9852 5
imp 13536 89
all 13537
imp 13538 89
imp 13539 1561
= 992 1256
imp 1065 1644
imp 13542 89
imp 13543 89
imp 9898 13544
imp 13545 89
imp 13546 89
imp 13541 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 11483 13561
imp 13562 89
imp 13540 13563
imp 13564 89
= 12658 1
+ 51 584
= 1 1038
= 1038 1
+ 1 591
= 3377 13570
spec 15 584 3158
spec 13571 51 13572
= 1 12658
s 5448
= 13575 193
add0 584
law 13577
refl 5500
law 13579
subst 13576 5499 584 13578 13580
addS 584 0
law 13582
subst 13566 5500 861 13581 13583
refl 2593
law 13585
subst 13574 2593 861 13584 13586
subst 13569 2593 13567 13573 13587
refl 861
law 13589
subst 13568 861 13567 13588 13590
subst 13566 13567 861 13591 13573
subst 13565 2593 861 13592 3158
mp 13172 13535 13593
mp 13113 13594 3158
refl 12736
law 13596
subst 13107 12735 4157 13595 13597
subst 12739 12740 5456 13106 13598
* 1 11556
+ 6481 13600
= 1 12738
+ 1 5641
* 17 13603
+ 5 830
* 112 13605
= 13606 1
* 17 5641
+ 70 13608
* 112 830
+ 148 13610
= 13611 1
+ 6481 13608
+ 2812 13610
+ 2812 1
= 13614 13615
= 13610 1
* 6481 584
* 2812 1
* 5 328
= 13619 13620
spec 85 17 5768
spec 13621 584 13622
* 70 584
* 148 591
= 13625 5661
spec 13039 1 13040
refl 13624
law 13628
subst 13626 70 6481 13627 13629
= 1 13625
spec 13049 1 13050
spec 13031 584 13632
subst 13631 13624 13608 13633 13629
subst 13617 13624 13618 13630 13634
subst 13617 13618 13600 13623 13635
refl 13613
law 13637
subst 13616 13608 13600 13636 13638
+ 1 13610
= 13611 13640
refl 13609
law 13642
subst 13641 70 6481 13627 13643
subst 13612 13613 13601 13639 13644
* 112 8
+ 148 328
= 13646 13647
* 127 8
+ 4266 4895
= 13649 13650
all 13651
spec 74 17 3158
spec 13652 1 13653
spec 13648 5641 13654
subst 13607 13609 13601 13645 13655
= 12737 1
* 1 13567
+ 51 591
* 5 13659
= 13660 1
+ 52 5641
+ 2844 830
+ 1 830
= 13663 13664
spec 53 1 3158
refl 13662
law 13667
subst 13665 52 1 13666 13668
* 5 231
+ 2844 59
= 13670 13671
spec 74 1 3158
spec 73 51 13673
spec 13672 584 13674
subst 13661 13662 13603 13669 13675
= 12737 59
refl 12735
law 13678
subst 13677 861 13567 13588 13679
subst 13657 13658 13603 13676 13680
subst 13107 12735 13603 13681 13597
subst 12739 13604 13601 13656 13682
subst 13602 12736 13601 13683 13597
+ 17 11556
* 13685 1
+ 112 11637
* 13687 5
= 13688 1
* 11556 1
+ 70 13690
* 11637 5
+ 148 13692
= 13693 1
+ 6481 13690
+ 2812 13692
= 13696 13615
= 13692 1
* 584 1
* 17 13699
* 112 4290
= 13701 328
spec 11559 1 11560
refl 13700
law 13704
subst 13702 13699 5641 13703 13705
* 11637 1
* 112 11558
= 13707 13708
spec 13049 584 13050
spec 13709 1 13710
subst 13698 13700 13608 13706 13711
subst 13698 13608 13600 13636 13712
refl 13695
law 13714
subst 13697 13690 13600 13713 13715
+ 1 13692
= 13693 13717
refl 13691
law 13719
subst 13718 70 6481 13627 13720
subst 13694 13695 13601 13716 13721
* 13687 1
+ 328 13707
= 13723 13724
* 5917 1
+ 4895 59
= 13726 13727
all 13728
spec 80 17 3158
spec 13729 11556 13730
spec 13725 1 13731
subst 13689 13691 13601 13722 13732
= 12733 64
= 12732 1
* 13567 17
* 13659 112
= 13737 1
+ 4161 11426
+ 4172 5110
= 13740 1
+ 17 11426
+ 112 5110
= 13743 113
refl 13742
law 13745
subst 13744 11426 11556 11561 13746
+ 1 5110
= 13740 13748
spec 56 17 3158
refl 13739
law 13751
subst 13749 4161 17 13750 13752
subst 13741 13742 13685 13747 13753
* 13659 1
+ 55 11558
= 13755 13756
spec 6476 584 6477
spec 13757 17 13758
subst 13738 13739 13685 13754 13759
= 12732 2749
refl 6528
law 13762
subst 13761 861 13567 13588 13763
subst 13735 13736 13685 13760 13764
refl 12731
law 13766
subst 13734 6528 13685 13765 13767
subst 12734 13686 13601 13733 13768
subst 12734 13601 12736 13684 13769
subst 12734 12736 5456 13599 13770
= 169 10447
imp 13772 89
all 13773
imp 13774 89
imp 13775 924
all 13776
all 13777
* 1143 274
s 13779
+ 13780 1
s 2604
* 13782 5
s 13783
= 13781 13784
imp 13785 89
all 13786
imp 13787 89
* 1 13784
+ 13789 13779
= 17 13790
imp 13791 89
all 13792
imp 13793 89
imp 13794 89
imp 13788 13795
imp 13796 89
imp 13797 89
imp 13778 13798
imp 13799 89
imp 13800 89
imp 254 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
* 1611 584
s 13810
+ 13811 1
= 13812 10411
imp 13813 89
all 13814
imp 13815 89
+ 10416 13810
= 17 13817
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
imp 13816 13822
imp 13823 89
imp 13824 89
imp 10408 13825
imp 13826 89
imp 13827 89
imp 254 13828
imp 13829 89
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
* 12732 1
= 584 13837
imp 10509 13838
imp 13836 13839
imp 10849 13840
= 795 59
imp 13842 89
imp 11077 13843
imp 13844 89
imp 13845 89
imp 10970 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
imp 13851 89
all 13852
imp 13853 89
imp 10631 10632
imp 10558 13855
imp 13854 13856
all 13857
= 11176 2615
imp 13859 89
all 13860
imp 13861 89
imp 13862 191
+ 2615 1
= 13864 1219
imp 13865 89
all 13866
imp 13867 89
+ 10579 112
= 13869 7066
+ 7935 51
= 169 13871
imp 13872 89
all 13873
imp 13874 89
imp 13875 924
all 13876
all 13877
s 10777
* 13879 5
s 13880
= 634 13881
imp 13882 89
all 13883
imp 13884 89
* 1 13881
+ 13886 127
= 17 13887
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
imp 13885 13892
imp 13893 89
imp 13894 89
imp 13878 13895
imp 13896 89
imp 13897 89
imp 254 13898
imp 13899 89
imp 13900 89
all 13901
imp 13902 89
imp 13903 89
all 13904
imp 13905 89
imp 13906 1718
imp 13907 89
imp 13908 89
imp 11221 13909
imp 13910 89
imp 13911 89
imp 13870 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13868 13926
imp 13927 89
imp 13863 13928
imp 13929 89
imp 13930 2236
imp 13931 89
imp 13932 89
imp 10485 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
all 13939
imp 13940 89
imp 10836 2192
imp 2643 13942
imp 13941 13943
all 13944
all 13945
spec 13010 2593 13011
spec 13946 274 13947
spec 13858 6528 13948
spec 13841 1 13949
mp 10644 13950 3158
imp 583 924
all 13952
all 13953
= 13812 2863
imp 13955 89
all 13956
imp 13957 89
+ 2868 13810
= 17 13959
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 13958 13964
imp 13965 89
imp 13966 89
imp 13954 13967
imp 13968 89
imp 13969 89
imp 254 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
subst 13574 2593 13567 13573 13586
subst 13569 13567 2593 13979 13588
imp 1610 3636
imp 13981 89
imp 13982 89
imp 254 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
all 13989
imp 13990 89
* 1611 112
s 13992
+ 13993 1
= 13994 1689
imp 13995 89
all 13996
imp 13997 89
+ 1694 13992
= 17 13999
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
imp 13998 14004
imp 14005 89
imp 14006 89
imp 1686 14007
imp 14008 89
imp 14009 89
imp 254 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 13991 14018
spec 984 584 3158
spec 14019 17 14020
mp 1170 14021 3158
subst 13978 861 2593 13980 14022
mp 13809 13951 14023
mp 12694 14024 3158
subst 12730 12731 5456 13771 14025
mp 12729 3158 14026
intro 14027
gen 14028
mp 12696 12728 14029
intro 14030
dne 14031
mp 12657 3158 14032
intro 14033
gen 14034
mp 12624 12656 14035
intro 14036
dne 14037
mp 12622 3158 14038
intro 14039
gen 14040
mp 12620 12621 14041
intro 14042
dne 14043
intro 14044
intro 14045
intro 14046
gen 14047
gen 14048
gen 14049
gen 14050
gen 14051
mp 2703 12607 14052
intro 14053
imp 1560 89
* 17 373
+ 2546 14056
+ 70 14056
= 14057 14058
* 17 633
+ 14060 1
= 14061 6161
= 14060 148
imp 14062 14063
* 112 635
+ 14065 1
= 14066 8
= 14065 5
imp 14067 14068
all 14069
spec 40 2546 3158
spec 14070 70 14071
spec 14064 14056 14072
* 112 633
+ 14060 14074
= 14075 1
* 18 373
* 8141 633
= 14078 1
* 193 112
+ 148 14074
= 14080 14081
= 1 5917
mp 2537 3158 3158
intro 14084
intro 14085
mp 2544 3158 14086
intro 14087
dne 14088
= 2256 5
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 14094 7240
spec 1416 127 3158
spec 14095 112 14096
mp 14055 14097 3158
mp 1566 14089 14098
refl 113
law 14100
subst 14083 113 127 14099 14101
subst 8148 127 113 14102 8150
s 5917
* 14104 112
= 14105 1
+ 17 10371
+ 6481 14107
= 1 14081
= 14081 1
+ 6481 14056
+ 2812 14074
= 14112 13615
= 14074 1
* 17 5839
* 112 5893
= 14116 1
* 17 51
+ 14118 10371
+ 8480 11413
+ 1 11413
= 14120 14121
spec 53 17 3158
refl 14119
law 14124
subst 14122 14118 17 14123 14125
* 112 231
+ 8480 328
= 14127 14128
spec 13652 51 13653
spec 14129 112 14130
subst 14117 14119 14107 14126 14131
= 14074 328
refl 14056
law 14134
subst 14133 373 5839 6504 14135
subst 14114 14115 14107 14132 14136
refl 14111
law 14138
subst 14113 14056 14107 14137 14139
+ 1 14074
= 14081 14141
refl 14058
law 14143
subst 14142 70 6481 13627 14144
subst 14110 14111 14108 14140 14145
subst 14109 14058 14108 14146 14144
+ 51 5865
* 14148 17
+ 5 127
+ 51 14150
* 14151 112
= 14152 1
+ 6481 10371
+ 17 14154
+ 112 13615
+ 2812 113
= 14156 14157
spec 5901 6481 5902
spec 14158 10371 14159
* 5865 17
+ 4161 14161
* 14150 112
+ 4172 14163
= 14164 1
+ 17 14161
+ 112 14163
= 14167 113
= 14163 1
+ 6481 421
+ 2812 5456
= 14171 13615
spec 5773 17 5774
refl 14170
law 14174
subst 14172 421 10371 14173 14175
* 14150 1
+ 59 4895
= 14177 14178
spec 80 1 3158
spec 79 112 14180
spec 14179 17 14181
subst 14169 14170 14154 14176 14182
refl 14166
law 14184
subst 14168 14161 14154 14183 14185
+ 1 14163
= 14164 14187
refl 14162
law 14189
subst 14188 4161 17 13750 14190
subst 14165 14166 14155 14186 14191
* 14151 1
+ 55 14177
= 14193 14194
spec 6476 5865 6477
spec 14195 17 14196
subst 14153 14162 14155 14192 14197
subst 14153 14155 14108 14160 14198
= 14105 2749
s 113
= 14104 1
+ 5865 51
+ 14150 51
= 14204 1
+ 1 5839
+ 5 231
+ 51 8
= 14207 14208
spec 34 1 3158
spec 33 51 14210
spec 14209 112 14211
+ 1 5869
+ 5 5905
= 14214 8
refl 14213
law 14216
subst 14215 5869 5839 6487 14217
+ 14150 1
= 14219 5899
spec 23 1 3158
spec 22 112 14221
spec 14220 51 14222
subst 14205 14213 14206 14218 14223
subst 14205 14206 14148 14212 14224
s 5865
= 1 14204
+ 5865 0
s 14228
+ 14150 0
s 14230
= 14231 193
add0 5865
law 14233
refl 14229
law 14235
subst 14232 14228 5865 14234 14236
addS 5865 0
law 14238
subst 14205 14229 14226 14237 14239
refl 14203
law 14241
subst 14227 14203 14226 14240 14242
= 14104 193
spec 6485 1 6486
refl 14201
law 14246
subst 14244 113 5865 14245 14247
subst 14202 14226 14203 14243 14248
subst 14202 14203 14148 14225 14249
* 14201 17
refl 14251
law 14252
subst 14200 14201 14148 14250 14253
subst 14106 14149 14108 14199 14254
subst 14106 14108 14058 14147 14255
subst 14082 113 127 14103 14256
= 1 6242
= 18 0
imp 1748 14259
+ 584 274
* 59 14261
= 14262 17
imp 14263 89
imp 1099 14264
imp 14265 89
imp 14266 89
imp 1714 14267
imp 14268 89
imp 14269 89
imp 1785 14270
imp 14271 89
imp 14272 89
imp 1750 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
all 14285
imp 14286 89
imp 639 14287
imp 14288 89
imp 14260 14289
imp 14290 89
* 1 633
= 6242 14292
imp 9208 14293
imp 9804 14294
* 1 635
= 1073 14296
imp 9266 14297
imp 9411 14298
all 14299
= 1039 2472
imp 7160 14301
imp 9536 14302
all 14303
all 14304
spec 2478 127 3158
spec 14305 112 14306
spec 14300 17 14307
spec 14295 18 14308
mp 2511 14309 3158
imp 9132 3719
+ 591 127
* 59 14312
= 14313 17
imp 14314 89
imp 1099 14315
imp 14316 89
imp 14317 89
imp 7570 14318
imp 14319 89
imp 14320 89
imp 9162 14321
imp 14322 89
imp 14323 89
imp 9138 14324
imp 14325 89
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 9137 14338
imp 14339 89
imp 14311 14340
imp 14341 89
imp 9356 14342
imp 9804 14343
spec 9470 17 9595
spec 14344 5 14345
mp 2511 14346 3158
mp 2536 14347 3158
mp 14291 14310 14348
refl 6232
law 14350
subst 14258 6232 14077 14349 14351
subst 14079 6232 14058 14257 14352
+ 2812 14107
+ 5 14354
= 1 14078
* 12567 5839
+ 17 112
* 14358 5893
= 14359 1
+ 6449 14107
+ 17 6307
+ 14362 1
+ 17 6308
= 14363 14364
+ 112 8
= 159 14366
all 14367
spec 23 5 3158
spec 14368 2812 14369
spec 14365 14107 14370
* 5 5839
+ 14372 14115
* 17 5893
+ 14374 14116
= 14375 1
+ 6449 14115
+ 14362 14116
= 14378 14363
refl 14377
law 14380
subst 14379 14115 14107 14132 14381
+ 1 14116
= 14375 14383
= 14374 1
+ 2844 2812
+ 14118 6307
= 14387 6309
refl 14386
law 14389
subst 14388 2844 5 5549 14390
* 17 231
+ 14118 70
= 14392 14393
all 13648
spec 74 5 3158
spec 14395 51 14396
spec 14394 112 14397
subst 14385 14386 6449 14391 14398
refl 14373
law 14400
subst 14384 14372 6449 14399 14401
subst 14376 14377 14361 14382 14402
* 14358 1
+ 70 328
= 14404 14405
* 135 1
+ 328 59
= 14407 14408
all 14409
spec 80 5 3158
spec 14410 17 14411
spec 14406 5839 14412
subst 14360 14373 14361 14403 14413
subst 14360 14361 14355 14371 14414
* 12567 373
* 14358 633
= 14417 14404
refl 14416
law 14419
subst 14418 373 5839 6504 14420
= 14078 14292
spec 5866 5 5867
refl 14077
law 14424
subst 14422 18 12567 14423 14425
subst 14079 14416 14357 14421 14426
subst 14079 14357 14355 14415 14427
subst 14356 14077 14355 14428 14425
+ 6449 14056
+ 14362 14074
= 14431 14363
refl 14430
law 14433
subst 14432 14056 14107 14137 14434
= 14075 14141
= 14060 1
= 14060 70
refl 2546
law 14439
subst 14438 373 5839 6504 14440
subst 14437 14372 6449 14399 14441
refl 14057
law 14443
subst 14436 2546 6449 14442 14444
subst 14076 14430 14361 14435 14445
subst 14076 14361 14355 14371 14446
subst 14076 14355 14077 14429 14447
subst 14076 14077 14058 14353 14448
mp 14059 14073 14449
mp 2547 3158 14450
intro 14451
= 14060 64
imp 2340 191
imp 2260 14454
= 1197 17
imp 14456 89
all 14457
imp 14458 89
imp 14459 191
= 25 591
imp 14461 89
all 14462
imp 14463 89
= 1133 994
imp 1247 1835
imp 14466 89
imp 14467 89
imp 14465 14468
imp 14469 89
imp 14470 89
all 14471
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
imp 14464 14482
imp 14483 89
imp 14460 14484
imp 14485 89
imp 14486 191
imp 14459 14487
all 14488
spec 1860 127 3158
spec 14489 112 14490
spec 14455 17 14491
mp 1560 14492 3158
mp 2511 14493 3158
subst 8556 17 0 14494 8934
* 0 5
= 14292 14496
imp 9356 191
imp 9329 14498
spec 14489 373 14490
spec 14499 5 14500
= 128 633
imp 14502 89
all 14503
imp 14504 89
imp 3206 14093
imp 2260 14506
= 1197 5
imp 14508 89
all 14509
imp 14510 89
imp 108 14511
imp 14459 14512
all 14513
spec 125 633 3158
spec 14514 112 14515
spec 14507 373 14516
mp 1560 14517 3158
spec 102 112 3158
mp 14505 14518 14519
mp 1672 14501 14520
mp 2536 14521 3158
subst 3717 5 0 14522 3875
* 0 633
= 14524 1
= 1 14496
spec 49 1 3158
refl 48
law 14528
subst 14526 48 0 14527 14529
* 0 5839
spec 49 5839 3158
= 14524 48
* 0 373
refl 14534
law 14535
subst 14533 373 5839 6504 14536
subst 14525 14531 0 14532 14537
subst 14525 0 48 14530 14538
subst 14497 0 5 14523 14539
subst 14453 0 17 14495 14540
mp 2547 3158 14541
intro 14542
mp 14055 14452 14543
intro 14544
dne 14545
intro 14546
intro 14547
intro 14548
gen 14549
gen 14550
gen 14551
gen 14552
gen 14553
mp 2555 14054 14554
intro 14555
imp 1865 89
= 1002 5
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
= 8 274
imp 14563 89
all 14564
imp 14565 89
imp 14562 14566
spec 1416 112 3158
spec 14567 17 14568
mp 14557 14569 3158
= 6232 2546
imp 1001 4983
imp 14572 89
imp 14573 89
imp 254 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
all 14583
spec 988 127 3158
= 6242 14060
* 861 127
= 14587 14065
imp 1099 89
all 14589
spec 988 17 3158
* 1038 274
* 127 861
= 14592 14593
= 69 193
imp 14595 89
all 14596
= 59 0
imp 14598 89
spec 198 59 3158
= 0 59
spec 4850 59 4851
= 231 148
imp 14603 89
all 14604
imp 14605 89
imp 235 14606
imp 565 14607
spec 326 5 3158
spec 14608 1 14609
imp 13991 235
spec 1826 584 3158
spec 14611 5 14612
mp 1920 14613 3158
mp 319 14610 14614
imp 12618 235
spec 1826 112 3158
spec 14616 1 14617
mp 1099 14618 3158
mp 235 14615 14619
mp 323 14602 14620
subst 5528 59 0 3158 5552
mp 14601 14621 14622
intro 14623
mp 14599 14600 14624
* 1003 584
* 274 1038
= 14626 14627
* 14626 193
* 14627 193
= 14629 14630
* 1143 591
* 14632 193
* 584 1003
* 14634 193
= 14633 14635
= 14632 14634
imp 14636 14637
* 1611 762
* 14639 193
= 14640 221
= 14639 5
imp 14641 14642
all 14643
spec 229 14626 3158
spec 14644 14627 14645
spec 14638 1 14646
* 14632 1
* 14634 1
= 14648 14649
* 14632 421
= 14651 1
* 69 584
* 1003 14653
* 14627 69
* 421 591
* 1143 14656
= 14657 1
* 1003 112
* 1143 127
= 14660 1
* 6537 5
* 14662 274
* 14659 17
* 14664 584
= 14665 1
* 5 4124
* 274 591
* 17 14668
* 5 14669
+ 14667 14670
* 14634 421
= 1 14672
= 14672 1
+ 274 14668
* 14675 10361
* 584 762
+ 584 14677
* 14678 10371
= 14679 1
* 274 10361
* 14668 10361
+ 14681 14682
* 584 10371
* 14677 10371
+ 14684 14685
= 14686 1
+ 14667 14682
* 17 4134
+ 14689 14685
+ 14689 1
= 14690 14691
= 14685 1
* 17 591
* 5 14694
* 274 14695
* 17 4690
* 584 14697
= 14698 1
* 274 14694
* 5 14700
* 584 4690
* 17 14702
= 14703 70
= 14702 1
* 4124 591
* 4134 1
* 112 13699
= 14707 14708
spec 13049 274 13050
spec 14709 591 14710
* 4230 591
* 4240 762
* 1 762
= 14713 14714
= 13699 5641
spec 66 274 3158
spec 14716 17 14717
refl 14712
law 14719
subst 14715 4230 4124 14718 14720
= 1 14713
* 4240 1
* 584 328
= 14723 14724
* 4290 1
* 591 59
= 14726 14727
all 14728
spec 86 274 3158
spec 14729 17 14730
spec 14725 591 14731
subst 14722 14712 14700 14732 14720
subst 14705 14712 14706 14721 14733
subst 14705 14706 14669 14711 14734
refl 14701
law 14736
subst 14704 14700 14669 14735 14737
* 275 14694
= 13690 13700
spec 13032 274 13033
spec 14740 14694 14741
* 5783 14694
* 11426 4690
* 1 4690
= 14744 14745
spec 14716 5 14717
refl 14743
law 14748
subst 14746 5783 275 14747 14749
= 1 14744
* 11426 1
* 584 70
= 14752 14753
spec 14729 5 14730
spec 14754 14694 14755
subst 14751 14743 14696 14756 14749
subst 14699 14743 14739 14750 14757
subst 14699 14739 14701 14742 14758
subst 14699 14701 14670 14738 14759
* 591 10361
* 274 14761
* 762 10371
* 584 14763
= 14764 13699
= 14763 1
* 591 17
* 5 14767
* 17 5165
= 14769 70
* 762 1
= 14771 14714
spec 66 591 3158
spec 14772 17 14773
refl 14768
law 14775
subst 14770 14767 14694 14774 14776
* 830 17
* 17 762
* 14779 1
* 17 14771
= 14780 14781
spec 13032 591 13033
spec 14782 17 14783
* 4290 17
* 762 17
* 14786 112
= 14787 2749
spec 14772 5 14773
refl 14785
law 14790
subst 14788 4290 830 14789 14791
= 1 14787
* 14786 1
* 762 70
= 14794 14795
* 11445 1
* 795 59
= 14797 14798
all 14799
spec 86 591 3158
spec 14800 5 14801
spec 14796 17 14802
subst 14793 14785 14761 14803 14791
subst 14766 14785 14778 14792 14804
subst 14766 14778 14768 14784 14805
subst 14766 14768 14695 14777 14806
refl 14762
law 14808
subst 14765 14761 14695 14807 14809
* 14677 1
* 584 14771
= 14811 14812
spec 14729 591 14730
spec 14813 10361 14814
subst 14693 14762 14696 14810 14815
subst 14693 14696 14670 14760 14816
refl 14688
law 14818
subst 14692 14682 14670 14817 14819
+ 1 14685
= 14686 14821
= 14684 1
* 5 4230
* 17 4240
= 14825 70
refl 14824
law 14827
subst 14826 4230 4124 14718 14828
* 275 17
spec 14740 17 14741
* 5783 17
* 11426 112
= 14833 2749
refl 14832
law 14835
subst 14834 5783 275 14747 14836
= 1 14833
spec 14754 17 14755
subst 14838 14832 14681 14839 14836
subst 14823 14832 14830 14837 14840
subst 14823 14830 14824 14831 14841
subst 14823 14824 14667 14829 14842
refl 14683
law 14844
subst 14822 14681 14667 14843 14845
subst 14687 14688 14671 14820 14846
* 14678 1
+ 13699 14811
= 14848 14849
* 10850 1
+ 11558 59
= 14851 14852
all 14853
spec 80 274 3158
spec 14854 14668 14855
spec 14850 10361 14856
subst 14680 14683 14671 14847 14857
* 14675 69
* 14678 421
= 14860 14848
refl 14859
law 14862
subst 14861 69 10361 13041 14863
* 1 421
= 14672 14865
= 14634 1
* 274 13659
+ 51 762
* 584 14869
= 14870 1
* 274 51
+ 14872 14668
* 584 51
+ 14874 14677
+ 1 14677
= 14875 14876
spec 53 274 3158
refl 14873
law 14879
subst 14877 14872 274 14878 14880
* 584 231
+ 14874 13699
= 14882 14883
* 591 8
+ 4290 11558
= 14885 14886
all 14887
spec 74 274 3158
spec 14888 51 14889
spec 14884 591 14890
subst 14871 14873 14675 14881 14891
= 14634 13699
= 1003 1
+ 1 762
= 9858 14895
spec 15 591 3158
spec 14896 51 14897
= 1 2564
= 2564 1
s 5491
= 14901 193
add0 591
law 14903
refl 13575
law 14905
subst 14902 5448 591 14904 14906
addS 591 0
law 14908
subst 14900 13575 1038 14907 14909
refl 12658
law 14911
subst 14899 12658 1038 14910 14912
subst 14894 12658 13659 14898 14913
refl 14627
law 14915
subst 14893 1038 13659 14914 14916
subst 14867 14868 14675 14892 14917
refl 14655
law 14919
subst 14866 14627 14675 14918 14920
subst 14674 14859 14676 14864 14921
subst 14674 14676 14671 14858 14922
subst 14673 14655 14671 14923 14920
+ 10361 14695
* 14925 274
+ 10371 14697
* 14927 584
= 14928 1
* 10361 274
* 14695 274
+ 14930 14931
* 10371 584
* 14697 584
+ 14933 14934
= 14935 1
+ 14667 14931
+ 14689 14934
= 14938 14691
= 14934 1
* 14694 274
* 5 14941
* 4690 584
* 17 14943
= 14944 70
= 14943 1
* 17 6420
* 762 584
* 112 14948
= 14949 328
spec 14772 274 14773
refl 14947
law 14952
subst 14950 6420 14668 14951 14953
* 4690 1
* 112 14771
= 14955 14956
spec 13049 591 13050
spec 14957 274 14958
subst 14946 14947 14669 14954 14959
refl 14942
law 14961
subst 14945 14941 14669 14960 14962
* 14697 1
* 17 14955
= 14964 14965
spec 13032 14694 13033
spec 14966 274 14967
subst 14940 14942 14670 14963 14968
refl 14937
law 14970
subst 14939 14931 14670 14969 14971
+ 1 14934
= 14935 14973
spec 13028 274 13034
refl 14932
law 14976
subst 14974 14930 14667 14975 14977
subst 14936 14937 14671 14972 14978
* 14927 1
+ 13026 14964
= 14980 14981
+ 11413 5
* 14983 1
* 11413 1
+ 14985 59
= 14984 14986
all 14987
spec 80 10361 3158
spec 14988 14695 14989
spec 14982 274 14990
subst 14929 14932 14671 14979 14991
= 14665 5641
= 14664 1
+ 17 14694
* 14995 5
+ 112 4690
* 14997 17
= 14998 1
* 14694 5
+ 69 15000
* 4690 17
+ 421 15002
= 15003 1
+ 10361 15000
+ 10371 15002
= 15006 10376
= 15002 1
* 17 830
* 112 14779
= 15010 1
* 10361 591
spec 13028 591 13034
* 69 591
* 421 762
= 15015 14714
refl 15014
law 15017
subst 15016 69 10361 13041 15018
= 1 15015
spec 13048 591 13051
subst 15020 15014 15009 15021 15018
subst 15011 15014 15012 15019 15022
subst 15011 15012 14695 15013 15023
* 17 4290
* 112 14786
= 15026 328
refl 15025
law 15028
subst 15027 4290 830 14789 15029
spec 14957 5 14958
subst 15008 15025 15009 15030 15031
subst 15008 15009 14695 15024 15032
refl 15005
law 15034
subst 15007 15000 14695 15033 15035
+ 1 15002
= 15003 15037
refl 15001
law 15039
subst 15038 69 10361 13041 15040
subst 15004 15005 14925 15036 15041
* 14997 1
+ 328 14955
= 15043 15044
spec 13729 14694 13730
spec 15045 5 15046
subst 14999 15001 14925 15042 15047
= 14664 6481
= 14659 1
* 13659 17
* 14869 112
= 15052 1
+ 4161 14767
+ 4172 5165
= 15055 1
+ 17 14767
+ 112 5165
= 15058 113
refl 15057
law 15060
subst 15059 14767 14694 14774 15061
+ 1 5165
= 15055 15063
refl 15054
law 15065
subst 15064 4161 17 13750 15066
subst 15056 15057 14995 15062 15067
* 14869 1
+ 55 14771
= 15069 15070
spec 6476 591 6477
spec 15071 17 15072
subst 15053 15054 14995 15068 15073
= 14659 2749
refl 6537
law 15076
subst 15075 1038 13659 14914 15077
subst 15050 15051 14995 15074 15078
refl 14662
law 15080
subst 15049 6537 14995 15079 15081
subst 14994 14996 14925 15048 15082
refl 14663
law 15084
subst 14993 14662 14925 15083 15085
subst 14666 14926 14671 14992 15086
subst 14666 14671 14655 14924 15087
= 1 14665
* 1611 274
s 15090
+ 15091 1
= 15092 1689
imp 15093 89
all 15094
imp 15095 89
+ 1694 15090
= 17 15097
imp 15098 89
all 15099
imp 15100 89
imp 15101 89
imp 15096 15102
imp 15103 89
imp 15104 89
imp 1686 15105
imp 15106 89
imp 15107 89
imp 254 15108
imp 15109 89
imp 15110 89
all 15111
imp 15112 89
imp 15113 89
all 15114
imp 15115 89
* 1576 584
s 15117
+ 15118 1
= 15119 1760
imp 15120 89
all 15121
imp 15122 89
+ 1765 15117
= 17 15124
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
imp 15123 15129
imp 15130 89
imp 15131 89
imp 1757 15132
imp 15133 89
imp 15134 89
imp 254 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
+ 1038 127
= 15144 1003
= 7163 1003
imp 15146 89
all 15147
imp 15148 89
imp 15149 7278
= 9471 1143
imp 15151 89
all 15152
imp 15153 89
= 13207 1257
imp 13232 7326
imp 15156 89
imp 15157 89
imp 7210 15158
imp 15159 89
imp 15160 89
imp 15155 15161
imp 15162 89
imp 15163 89
all 15164
imp 15165 89
imp 15166 89
all 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15154 15175
imp 15176 89
imp 15150 15177
imp 15178 89
= 7601 1143
imp 15180 89
all 15181
imp 15182 89
imp 15183 7357
= 9852 1611
imp 15185 89
all 15186
imp 15187 89
= 13300 1220
imp 13325 7405
imp 15190 89
imp 15191 89
imp 7645 15192
imp 15193 89
imp 15194 89
imp 15189 15195
imp 15196 89
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15188 15209
imp 15210 89
imp 15184 15211
imp 15212 89
+ 1003 274
= 15214 1143
* 1257 591
s 15216
+ 15217 1
= 15218 7765
imp 15219 89
all 15220
imp 15221 89
+ 7770 15216
= 17 15223
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
imp 15222 15228
imp 15229 89
imp 15230 89
imp 7763 15231
imp 15232 89
imp 15233 89
imp 254 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
* 14659 1
* 15243 584
= 15244 14660
imp 14582 15245
imp 15143 15246
imp 15242 15247
imp 15215 15248
imp 15213 15249
= 7815 1611
imp 15251 89
all 15252
imp 15253 89
imp 15254 7501
= 9961 1576
imp 15256 89
all 15257
imp 15258 89
= 13395 7075
imp 13420 7576
imp 15261 89
imp 15262 89
imp 7859 15263
imp 15264 89
imp 15265 89
imp 15260 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
all 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
imp 15259 15280
imp 15281 89
imp 15255 15282
imp 15283 89
+ 1143 584
= 15285 1611
* 1220 762
s 15287
+ 15288 1
= 15289 7006
imp 15290 89
all 15291
imp 15292 89
+ 7011 15287
= 17 15294
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
imp 15293 15299
imp 15300 89
imp 15301 89
imp 7003 15302
imp 15303 89
imp 15304 89
imp 254 15305
imp 15306 89
imp 15307 89
all 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
imp 1142 3590
imp 15314 89
imp 15315 89
imp 254 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
all 15322
imp 15323 89
= 3269 15090
imp 15324 15325
imp 7790 15326
imp 15313 15327
imp 15286 15328
imp 15284 15329
all 15330
= 7994 1576
imp 15332 89
all 15333
imp 15334 89
= 762 0
imp 15335 15336
= 10730 1257
imp 15338 89
all 15339
imp 15340 89
+ 7075 112
= 15342 6996
= 634 7834
imp 15344 89
all 15345
imp 15346 89
+ 7839 127
= 17 15348
imp 15349 89
all 15350
imp 15351 89
imp 15352 89
imp 15347 15353
imp 15354 89
imp 15355 89
imp 7832 15356
imp 15357 89
imp 15358 89
imp 254 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
imp 15364 89
all 15365
imp 15366 89
* 59 1256
= 15368 17
imp 15369 89
imp 1099 15370
imp 15371 89
imp 15372 89
imp 15367 15373
imp 15374 89
imp 15375 89
imp 8038 15376
imp 15377 89
imp 15378 89
imp 15343 15379
imp 15380 89
imp 15381 89
all 15382
imp 15383 89
imp 15384 89
all 15385
imp 15386 89
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 15341 15393
imp 15394 89
imp 15337 15395
imp 15396 89
+ 1611 591
= 15398 1576
imp 13991 1286
imp 13148 15400
imp 7103 15401
imp 15399 15402
imp 15397 15403
all 15404
all 15405
+ 7004 1
= 15407 1257
imp 15408 89
all 15409
imp 15410 89
= 795 0
imp 15411 15412
= 10971 1220
imp 15414 89
all 15415
imp 15416 89
+ 6996 112
= 15418 7067
s 11187
= 169 15420
imp 15421 89
all 15422
imp 15423 89
imp 15424 924
all 15425
all 15426
* 7721 5
s 15428
= 1002 15429
imp 15430 89
all 15431
imp 15432 89
* 1 15429
+ 15434 274
= 17 15435
imp 15436 89
all 15437
imp 15438 89
imp 15439 89
imp 15433 15440
imp 15441 89
imp 15442 89
imp 15427 15443
imp 15444 89
imp 15445 89
imp 254 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
all 15452
imp 15453 89
= 634 8013
imp 15455 89
all 15456
imp 15457 89
+ 8018 127
= 17 15459
imp 15460 89
all 15461
imp 15462 89
imp 15463 89
imp 15458 15464
imp 15465 89
imp 15466 89
imp 8011 15467
imp 15468 89
imp 15469 89
imp 254 15470
imp 15471 89
imp 15472 89
all 15473
imp 15474 89
imp 15475 89
all 15476
imp 15477 89
* 59 1219
= 15479 17
imp 15480 89
imp 1099 15481
imp 15482 89
imp 15483 89
imp 15478 15484
imp 15485 89
imp 15486 89
imp 15454 15487
imp 15488 89
imp 15489 89
imp 15419 15490
imp 15491 89
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
imp 15417 15504
imp 15505 89
imp 15413 15506
imp 15507 89
imp 1099 7322
imp 13232 15509
imp 7210 15510
imp 15155 15511
imp 15508 15512
all 15513
all 15514
all 15515
+ 7076 1
= 15517 1220
imp 15518 89
all 15519
imp 15520 89
imp 15521 1202
= 11176 7075
imp 15523 89
all 15524
imp 15525 89
+ 7067 112
= 15527 7175
s 12907
= 169 15529
imp 15530 89
all 15531
imp 15532 89
imp 15533 924
all 15534
all 15535
* 7937 5
s 15537
= 1002 15538
imp 15539 89
all 15540
imp 15541 89
* 1 15538
+ 15543 274
= 17 15544
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
imp 15542 15549
imp 15550 89
imp 15551 89
imp 15536 15552
imp 15553 89
imp 15554 89
imp 254 15555
imp 15556 89
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
all 15561
imp 15562 89
= 634 15429
imp 15564 89
all 15565
imp 15566 89
+ 15434 127
= 17 15568
imp 15569 89
all 15570
imp 15571 89
imp 15572 89
imp 15567 15573
imp 15574 89
imp 15575 89
imp 15427 15576
imp 15577 89
imp 15578 89
imp 254 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
all 15585
imp 15586 89
imp 15587 1290
imp 15588 89
imp 15589 89
imp 15563 15590
imp 15591 89
imp 15592 89
imp 15528 15593
imp 15594 89
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
all 15605
imp 15606 89
imp 15526 15607
imp 15608 89
imp 15522 15609
imp 15610 89
imp 13325 1543
imp 7645 15612
imp 15189 15613
imp 15611 15614
all 15615
all 15616
all 15617
all 15618
+ 7183 1
= 15620 584
imp 15621 89
all 15622
imp 15623 89
imp 15624 1202
= 1204 6996
imp 15626 89
all 15627
imp 15628 89
= 1209 7510
v n23
s 15631
= 169 15632
imp 15633 89
all 15634
imp 15635 89
imp 15636 924
all 15637
all 15638
s 15420
* 15640 5
s 15641
= 1002 15642
imp 15643 89
all 15644
imp 15645 89
* 1 15642
+ 15647 274
= 17 15648
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
imp 15646 15653
imp 15654 89
imp 15655 89
imp 15639 15656
imp 15657 89
imp 15658 89
imp 254 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
all 15665
imp 15666 89
imp 15667 1293
imp 15668 89
imp 15669 89
imp 15630 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
imp 15681 89
all 15682
imp 15683 89
imp 15629 15684
imp 15685 89
imp 15625 15686
imp 15687 89
= 1133 7075
imp 7859 1544
imp 15689 15690
imp 15688 15691
all 15692
all 15693
all 15694
all 15695
all 15696
spec 1553 1003 3158
spec 15697 1038 15698
spec 15619 274 15699
spec 15516 127 15700
spec 15406 14659 15701
spec 15331 6537 15702
spec 15250 5 15703
mp 15179 15704 3158
= 15214 1
s 14312
+ 762 274
s 15708
= 15709 193
refl 15707
law 15711
subst 15710 14312 762 3158 15712
+ 127 591
+ 51 15714
= 1 15709
= 15709 1
+ 15714 51
+ 274 762
+ 15719 51
= 15720 1
+ 127 13659
spec 5854 591 5860
+ 127 12658
+ 274 2564
= 15725 2262
refl 15724
law 15727
subst 15726 12658 13659 14898 15728
+ 15719 1
+ 274 9858
= 15730 15731
+ 8234 1
= 15733 5855
all 15734
spec 23 127 3158
spec 15735 591 15736
spec 15732 51 15737
subst 15721 15724 15722 15729 15738
subst 15721 15722 15715 15723 15739
s 15714
= 1 15720
+ 15714 0
s 15743
+ 15719 0
s 15745
= 15746 193
add0 15714
law 15748
refl 15744
law 15750
subst 15747 15743 15714 15749 15751
addS 15714 0
law 15753
subst 15721 15744 15741 15752 15754
refl 15718
law 15756
subst 15742 15718 15741 15755 15757
spec 14896 127 14897
subst 15710 14312 15714 15759 15712
subst 15717 15741 15718 15758 15760
subst 15717 15718 15715 15740 15761
subst 15716 15707 15715 15762 15712
+ 13659 127
+ 14869 274
= 15765 1
+ 51 14312
+ 51 15708
= 15768 231
refl 15767
law 15770
subst 15769 14312 15714 15759 15771
+ 14869 1
+ 51 9858
= 15773 15774
+ 4192 1
= 15776 14208
all 15777
spec 23 51 3158
spec 15778 591 15779
spec 15775 127 15780
subst 15766 15767 15715 15772 15781
= 15214 5845
refl 15144
law 15784
subst 15783 1038 13659 14914 15785
subst 15706 15764 15715 15782 15786
subst 15706 15715 15707 15763 15787
subst 15706 15707 1003 15713 15788
mp 15145 15705 15789
= 2256 1578
imp 15791 89
all 15792
imp 15793 89
+ 1583 584
= 17 15795
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
imp 15794 15800
imp 15801 89
imp 15802 89
imp 1575 15803
imp 15804 89
imp 15805 89
imp 254 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 1255 8328
imp 15815 89
imp 15816 89
imp 254 15817
imp 15818 89
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
all 15823
imp 15824 89
* 1257 112
s 15826
+ 15827 1
= 15828 7765
imp 15829 89
all 15830
imp 15831 89
+ 7770 15826
= 17 15833
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
imp 15832 15838
imp 15839 89
imp 15840 89
imp 7763 15841
imp 15842 89
imp 15843 89
imp 254 15844
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
all 15850
imp 15851 89
imp 15825 15852
spec 984 762 3158
spec 15853 112 15854
mp 15814 15855 3158
mp 15143 15790 15856
imp 1575 8299
imp 15858 89
imp 15859 89
imp 254 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
* 1576 112
s 15869
+ 15870 1
= 15871 1760
imp 15872 89
all 15873
imp 15874 89
+ 1765 15869
= 17 15876
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
imp 15875 15881
imp 15882 89
imp 15883 89
imp 1757 15884
imp 15885 89
imp 15886 89
imp 254 15887
imp 15888 89
imp 15889 89
all 15890
imp 15891 89
imp 15892 89
all 15893
imp 15894 89
imp 15868 15895
spec 984 591 3158
spec 15896 17 15897
mp 1896 15898 3158
mp 15116 15857 15899
mp 1065 15900 3158
subst 15089 14663 14659 15901 15085
subst 14661 14663 14655 15088 15902
* 1143 1
= 14657 15904
= 14312 762
imp 9856 7357
imp 9922 7405
imp 15908 89
imp 15909 89
imp 9898 15910
imp 15911 89
imp 15912 89
imp 9864 15913
imp 15914 89
imp 15915 89
all 15916
imp 15917 89
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
imp 9862 15927
imp 15928 89
imp 15907 15929
imp 15930 89
imp 10658 7501
imp 10690 7576
imp 15933 89
imp 15934 89
imp 10005 15935
imp 15936 89
imp 15937 89
imp 10666 15938
imp 15939 89
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
all 15950
imp 15951 89
imp 10664 15952
imp 15953 89
imp 15932 15954
imp 15955 89
= 15708 795
= 1197 1259
imp 15958 89
all 15959
imp 15960 89
+ 1264 591
= 17 15962
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
imp 15961 15967
imp 15968 89
imp 15969 89
imp 1255 15970
imp 15971 89
imp 15972 89
imp 254 15973
imp 15974 89
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
all 15979
imp 15980 89
* 328 591
= 15982 127
imp 14582 15983
imp 15814 15984
imp 15981 15985
imp 15957 15986
imp 15956 15987
imp 10864 15336
imp 10896 15373
imp 15990 89
imp 15991 89
imp 10776 15992
imp 15993 89
imp 15994 89
imp 10872 15995
imp 15996 89
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
all 16007
imp 16008 89
imp 10870 16009
imp 16010 89
imp 15989 16011
imp 16012 89
+ 795 584
= 16014 994
= 9471 1222
imp 16016 89
all 16017
imp 16018 89
+ 1227 762
= 17 16020
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
imp 16019 16025
imp 16026 89
imp 16027 89
imp 1218 16028
imp 16029 89
imp 16030 89
imp 254 16031
imp 16032 89
imp 16033 89
all 16034
imp 16035 89
imp 16036 89
all 16037
imp 16038 89
= 1285 274
imp 15324 16040
imp 1284 16041
imp 16039 16042
imp 16015 16043
imp 16013 16044
all 16045
imp 11103 15412
imp 11135 15484
imp 16048 89
imp 16049 89
imp 11017 16050
imp 16051 89
imp 16052 89
imp 11111 16053
imp 16054 89
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
all 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
imp 11109 16067
imp 16068 89
imp 16047 16069
imp 16070 89
+ 994 591
= 16072 1135
imp 13991 7322
imp 3407 16074
imp 9515 16075
imp 16073 16076
imp 16071 16077
all 16078
all 16079
= 994 0
imp 12823 16081
* 59 1248
= 16083 17
imp 16084 89
imp 1099 16085
imp 16086 89
imp 16087 89
imp 12855 16088
imp 16089 89
imp 16090 89
imp 11221 16091
imp 16092 89
imp 16093 89
imp 12831 16094
imp 16095 89
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
all 16106
imp 16107 89
imp 12829 16108
imp 16109 89
imp 16082 16110
imp 16111 89
imp 1099 7401
imp 9922 16113
imp 9898 16114
imp 9864 16115
imp 16112 16116
all 16117
all 16118
all 16119
= 12896 1219
imp 16121 89
all 16122
imp 16123 89
imp 16124 1202
+ 1219 1
= 16126 1248
imp 16127 89
all 16128
imp 16129 89
+ 7066 112
= 16131 7174
= 634 11196
imp 16133 89
all 16134
imp 16135 89
+ 11201 127
= 17 16137
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
imp 16136 16142
imp 16143 89
imp 16144 89
imp 11194 16145
imp 16146 89
imp 16147 89
imp 254 16148
imp 16149 89
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 16156 1290
imp 16157 89
imp 16158 89
imp 12941 16159
imp 16160 89
imp 16161 89
imp 16132 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
imp 16130 16176
imp 16177 89
imp 16125 16178
imp 16179 89
imp 10690 1543
imp 10005 16181
imp 10666 16182
imp 16180 16183
all 16184
all 16185
all 16186
all 16187
+ 6996 1
= 16189 584
imp 16190 89
all 16191
imp 16192 89
imp 16193 1202
= 1204 1211
imp 16195 89
all 16196
imp 16197 89
= 1209 7509
= 169 15631
imp 16200 89
all 16201
imp 16202 89
imp 16203 924
all 16204
all 16205
* 15420 5
s 16207
= 1002 16208
imp 16209 89
all 16210
imp 16211 89
* 1 16208
+ 16213 274
= 17 16214
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
imp 16212 16219
imp 16220 89
imp 16221 89
imp 16206 16222
imp 16223 89
imp 16224 89
imp 254 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
all 16231
imp 16232 89
imp 16233 1293
imp 16234 89
imp 16235 89
imp 16199 16236
imp 16237 89
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
imp 16198 16250
imp 16251 89
imp 16194 16252
imp 16253 89
= 1133 1248
imp 10776 1544
imp 16255 16256
imp 16254 16257
all 16258
all 16259
all 16260
all 16261
all 16262
spec 1553 762 3158
spec 16263 591 16264
spec 16188 584 16265
spec 16120 127 16266
spec 16080 112 16267
spec 16046 17 16268
spec 15988 5 16269
mp 15931 16270 3158
mp 15906 16271 3158
mp 15814 16272 3158
mp 1896 16273 3158
mp 1065 16274 3158
refl 14654
law 16276
subst 15905 14653 112 16275 16277
subst 14658 14659 14655 15903 16278
* 5 11556
* 17 14677
* 5 16281
+ 16280 16282
= 1 14657
* 14869 16280
+ 51 795
* 17 11637
* 16286 16287
= 16288 1
* 51 16280
* 762 16280
+ 16290 16291
* 51 16287
* 795 16287
+ 16293 16294
= 16295 1
+ 16280 16291
+ 16287 16294
+ 16287 1
= 16298 16299
= 16294 1
* 762 11556
* 5 16302
* 795 11637
* 17 16304
= 16305 70
= 16304 1
* 17 14948
* 795 591
* 112 16309
= 16310 328
* 795 1
* 1 795
= 16312 16313
spec 66 762 3158
spec 16314 584 16315
refl 16308
law 16317
subst 16311 14948 14677 16316 16318
* 14779 584
* 4721 1
* 112 16312
= 16321 16322
spec 13049 762 13050
spec 16323 584 16324
* 14786 584
* 795 112
* 16327 591
= 16328 5661
spec 16314 17 16315
refl 16326
law 16331
subst 16329 14786 14779 16330 16332
= 1 16328
* 16327 1
* 795 328
= 16335 16336
* 994 5
* 16338 1
* 994 59
= 16339 16340
all 16341
spec 86 762 3158
spec 16342 17 16343
spec 16337 584 16344
subst 16334 16326 16302 16345 16332
subst 16307 16326 16320 16333 16346
subst 16307 16320 16308 16325 16347
subst 16307 16308 16281 16319 16348
refl 16303
law 16350
subst 16306 16302 16281 16349 16351
* 2719 11556
* 17 795
* 16354 1
* 17 16312
= 16355 16356
spec 13032 762 13033
spec 16357 11556 16358
* 11433 11556
* 795 17
* 16361 11637
* 1 11637
= 16362 16363
spec 16314 5 16315
refl 16360
law 16366
subst 16364 11433 2719 16365 16367
= 1 16362
* 16361 1
* 795 70
= 16370 16371
spec 16342 5 16343
spec 16372 11556 16373
subst 16369 16360 16291 16374 16367
subst 16301 16360 16353 16368 16375
subst 16301 16353 16303 16359 16376
subst 16301 16303 16282 16352 16377
refl 16297
law 16379
subst 16300 16291 16282 16378 16380
+ 1 16294
= 16295 16382
spec 56 16280 3158
refl 16292
law 16385
subst 16383 16290 16280 16384 16386
subst 16296 16297 16283 16381 16387
* 16286 1
+ 55 16312
= 16389 16390
spec 6476 762 6477
spec 16391 16280 16392
subst 16289 16292 16283 16388 16393
* 14869 14653
* 16286 14656
= 16396 16389
= 14656 1
* 10361 584
spec 13028 584 13034
= 14656 5661
refl 14653
law 16402
subst 16401 69 10361 13041 16403
subst 16398 16399 16280 16400 16404
refl 16395
law 16406
subst 16397 14653 16280 16405 16407
* 1 14656
= 14657 16409
= 1143 1
+ 1 795
= 10660 16412
spec 15 762 3158
spec 16413 51 16414
= 1 2604
= 2604 1
+ 795 0
s 16418
= 16419 193
add0 762
law 16421
refl 14901
law 16423
subst 16420 5491 762 16422 16424
addS 762 0
law 16426
subst 16417 14901 1003 16425 16427
refl 2564
law 16429
subst 16416 2564 1003 16428 16430
subst 16411 2564 14869 16415 16431
subst 16410 1003 14869 16432 16277
subst 14658 16395 16285 16408 16433
subst 14658 16285 16283 16394 16434
subst 16284 14654 16283 16435 16277
* 14678 10361
* 591 795
+ 591 16438
* 16439 10371
= 16440 1
* 584 10361
* 14677 10361
+ 16442 16443
* 591 10371
* 16438 10371
+ 16445 16446
= 16447 1
+ 16280 16443
+ 16287 16446
= 16450 16299
= 16446 1
* 5 14779
* 584 16453
* 17 4721
* 591 16455
= 16456 1
* 584 14779
* 5 16458
* 591 4721
* 17 16460
= 16461 70
= 16460 1
* 11556 762
spec 13709 762 13710
* 11426 762
* 5110 795
= 16467 16313
refl 16466
law 16469
subst 16468 11426 11556 11561 16470
= 1 16467
* 5110 1
* 591 328
= 16473 16474
* 11433 1
* 762 59
= 16476 16477
all 16478
spec 86 584 3158
spec 16479 17 16480
spec 16475 762 16481
subst 16472 16466 16458 16482 16470
subst 16463 16466 16464 16471 16483
subst 16463 16464 16281 16465 16484
refl 16459
law 16486
subst 16462 16458 16281 16485 16487
* 2406 14779
* 14694 1
* 17 11558
= 16490 16491
spec 13032 584 13033
spec 16492 14779 16493
* 4278 14779
* 14767 4721
* 1 4721
= 16496 16497
spec 11559 5 11560
refl 16495
law 16500
subst 16498 4278 2406 16499 16501
= 1 16496
* 14767 1
* 591 70
= 16504 16505
spec 16479 5 16480
spec 16506 14779 16507
subst 16503 16495 16454 16508 16501
subst 16457 16495 16489 16502 16509
subst 16457 16489 16459 16494 16510
subst 16457 16459 16282 16488 16511
* 762 10361
* 584 16513
* 795 10371
* 591 16515
= 16516 11558
= 16515 1
* 5 14786
* 17 16327
= 16520 70
refl 16519
law 16522
subst 16521 14786 14779 16330 16523
* 2719 17
spec 16357 17 16358
* 11433 17
* 16361 112
= 16528 2749
refl 16527
law 16530
subst 16529 11433 2719 16365 16531
= 1 16528
spec 16372 17 16373
subst 16533 16527 16513 16534 16531
subst 16518 16527 16525 16532 16535
subst 16518 16525 16519 16526 16536
subst 16518 16519 16453 16524 16537
refl 16514
law 16539
subst 16517 16513 16453 16538 16540
* 16438 1
* 591 16312
= 16542 16543
spec 16479 762 16480
spec 16544 10361 16545
subst 16452 16514 16454 16541 16546
subst 16452 16454 16282 16512 16547
refl 16449
law 16549
subst 16451 16443 16282 16548 16550
+ 1 16446
= 16447 16552
= 16445 1
* 5 11426
* 17 5110
= 16556 70
refl 16555
law 16558
subst 16557 11426 11556 11561 16559
* 2406 17
spec 16492 17 16493
* 4278 17
* 14767 112
= 16564 2749
refl 16563
law 16566
subst 16565 4278 2406 16499 16567
= 1 16564
spec 16506 17 16507
subst 16569 16563 16442 16570 16567
subst 16554 16563 16561 16568 16571
subst 16554 16561 16555 16562 16572
subst 16554 16555 16280 16560 16573
refl 16444
law 16575
subst 16553 16442 16280 16574 16576
subst 16448 16449 16283 16551 16577
* 16439 1
+ 11558 16542
= 16579 16580
* 11089 1
+ 14771 59
= 16582 16583
all 16584
spec 80 584 3158
spec 16585 14677 16586
spec 16581 10361 16587
subst 16441 16444 16283 16578 16588
* 14678 69
* 16439 421
= 16591 16579
refl 16590
law 16593
subst 16592 69 10361 13041 16594
= 14651 14865
= 14632 1
* 14869 584
* 16286 591
= 16599 1
* 51 584
+ 16601 14948
* 51 591
+ 16603 16309
= 16604 1
+ 584 14948
+ 591 16309
= 16607 3377
refl 16606
law 16609
subst 16608 14948 14677 16316 16610
+ 1 16309
= 16604 16612
spec 56 584 3158
refl 16602
law 16615
subst 16613 16601 584 16614 16616
subst 16605 16606 14678 16611 16617
spec 16391 584 16392
subst 16600 16602 14678 16618 16619
= 14632 5661
refl 14626
law 16622
subst 16621 1003 14869 16432 16623
subst 16597 16598 14678 16620 16624
* 14626 69
refl 16626
law 16627
subst 16596 14626 14678 16625 16628
subst 14652 16590 16437 16595 16629
subst 14652 16437 16283 16589 16630
subst 14652 16283 14654 16436 16631
subst 14652 14654 14655 16279 16632
subst 14650 69 193 3158 16633
mp 14631 14647 16634
mp 14628 3158 16635
intro 16636
gen 16637
mp 14597 14625 16638
intro 16639
dne 16640
mp 14594 3158 16641
intro 16642
gen 16643
mp 14590 14591 16644
intro 16645
dne 16646
mp 14588 3158 16647
intro 16648
gen 16649
mp 14584 14585 16650
intro 16651
dne 16652
mp 14586 3158 16653
intro 16654
gen 16655
mp 14584 14585 16656
intro 16657
dne 16658
mp 14571 3158 16659
intro 16660
gen 16661
mp 1869 14570 16662
intro 16663
dne 16664
mp 2473 3158 16665
intro 16666
= 643 2546
imp 2191 191
imp 1560 16669
= 2256 17
imp 16671 89
all 16672
imp 16673 89
imp 16674 191
= 25 584
imp 16676 89
all 16677
imp 16678 89
= 1133 795
imp 2292 1835
imp 16681 89
imp 16682 89
imp 16680 16683
imp 16684 89
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
all 16692
imp 16693 89
imp 16694 89
all 16695
imp 16696 89
imp 16679 16697
imp 16698 89
imp 16675 16699
imp 16700 89
imp 16701 191
imp 16674 16702
all 16703
spec 1860 112 3158
spec 16704 17 16705
spec 16670 5 16706
mp 1865 16707 3158
mp 1944 16708 3158
subst 3717 5 0 16709 3875
* 633 0
* 1 373
= 16711 16712
imp 1748 191
imp 1785 1721
imp 16715 89
imp 16716 89
imp 1750 16717
imp 16718 89
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
all 16729
imp 16730 89
imp 639 16731
imp 16732 89
imp 16714 16733
imp 16734 89
imp 16735 191
imp 1748 16736
= 9128 17
imp 16738 89
all 16739
imp 16740 89
imp 16741 191
= 25 861
imp 16743 89
all 16744
imp 16745 89
= 1133 1143
imp 9162 1835
imp 16748 89
imp 16749 89
imp 16747 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
imp 16746 16764
imp 16765 89
imp 16742 16766
imp 16767 89
imp 16768 191
imp 16741 16769
all 16770
spec 1860 373 3158
spec 16771 168 16772
spec 16737 1 16773
= 1744 6
imp 16775 89
all 16776
imp 16777 89
imp 14561 16778
spec 175 373 3158
spec 16779 17 16780
mp 1865 16781 3158
mp 2077 16774 16782
mp 2470 16783 3158
subst 4054 1 0 16784 4102
= 16711 1
* 0 168
= 1 14534
= 14534 1
* 0 5837
spec 49 5837 3158
= 14534 48
refl 16787
law 16793
subst 16792 168 5837 5883 16794
subst 16789 16790 0 16791 16795
subst 16788 16787 0 16796 16794
* 5839 0
mul0 5839
law 16799
* 1 0
= 16711 16801
* 373 0
refl 16803
law 16804
subst 16802 373 5839 6504 16805
subst 16786 16798 0 16800 16806
subst 16786 0 16787 16797 16807
subst 16713 0 1 16785 16808
subst 16668 0 5 16710 16809
mp 2473 3158 16810
intro 16811
mp 14557 16667 16812
intro 16813
dne 16814
intro 16815
intro 16816
gen 16817
gen 16818
gen 16819
gen 16820
mp 2479 14556 16821
intro 16822
imp 362 354
spec 206 5 3158
spec 16824 1 16825
mp 200 16826 3158
imp 1870 444
imp 132 191
imp 16829 89
imp 16828 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
spec 16833 1 3158
intro 3158
mp 2439 3158 16837
mp 117 3158 3158
intro 16839
dne 16840
intro 16841
mp 2440 16838 16842
intro 16843
mp 2443 16836 16844
intro 16845
mp 16835 3158 16846
intro 16847
gen 16848
mp 203 16827 16849
intro 16850
dne 16851
mp 2446 3158 16852
intro 16853
+ 1 0
= 16855 5
imp 204 16856
imp 108 990
imp 16858 89
imp 16857 16859
imp 16860 89
spec 2444 0 3158
= 4202 1
spec 214 1 3158
spec 213 5 16864
mp 204 16865 3158
mp 108 16866 3158
add0 1
law 16868
subst 16863 1 5 16867 16869
intro 16870
mp 16857 3158 16871
intro 3174
mp 16858 16872 16873
intro 16874
mp 16861 16862 16875
intro 16876
mp 2446 3158 16877
intro 16878
mp 200 16854 16879
intro 16880
dne 16881
gen 16882
gen 16883
mp 2448 16823 16884
intro 16885
= 5 51
= 17 51
= 634 4162
imp 16889 89
all 16890
imp 16891 89
+ 12214 127
= 112 16893
imp 16894 89
all 16895
imp 16896 89
imp 16897 89
imp 16892 16898
imp 16899 89
= 7 4162
imp 16901 89
all 16902
imp 16903 89
+ 12214 5
= 112 16905
imp 16906 89
all 16907
imp 16908 89
imp 16909 89
imp 16904 16910
imp 16911 89
imp 16912 8738
imp 16900 16913
= 169 4173
imp 16915 89
all 16916
imp 16917 89
* 1 4173
+ 16919 17
= 127 16920
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
imp 16918 16925
imp 16926 89
= 7 4173
imp 16928 89
all 16929
imp 16930 89
+ 16919 5
= 127 16932
imp 16933 89
all 16934
imp 16935 89
imp 16936 89
imp 16931 16937
imp 16938 89
imp 16939 104
imp 16927 16940
all 16941
= 584 534
imp 16943 89
all 16944
imp 16945 89
imp 16946 89
imp 532 16947
imp 16948 89
= 584 689
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
imp 688 16954
imp 16955 89
imp 16956 104
imp 16949 16957
all 16958
all 16959
all 16960
spec 702 5 3158
spec 16961 1 16962
spec 700 0 16963
spec 16942 17 16964
spec 16914 51 16965
mp 1429 16966 3158
mp 254 16967 3158
intro 16968
mp 1429 3158 3158
intro 16970
intro 16971
mp 2425 3158 16972
intro 16973
dne 16974
mp 1429 16969 16975
intro 16976
mp 2424 3158 3158
intro 16978
intro 16979
mp 2425 3158 16980
intro 16981
dne 16982
mp 2424 16977 16983
intro 16984
mp 2426 3158 3158
intro 16986
intro 16987
mp 2428 3158 16988
intro 16989
dne 16990
mp 2426 16985 16991
intro 16992
mp 2428 3158 12539
intro 16994
dne 16995
mp 254 16993 16996
intro 16997
mp 2429 16998 3158
mp 16888 3158 16999
intro 17000
gen 17001
mp 2431 3158 17002
intro 17003
dne 17004
mp 16887 3158 17005
intro 17006
gen 17007
mp 2434 3158 17008
intro 17009
dne 17010
intro 17011
gen 17012
gen 17013
mp 2438 16886 17014
intro 17015
imp 258 1331
= 2 17
imp 17018 89
all 17019
imp 17020 89
= 1333 274
imp 1030 1391
imp 17023 89
imp 17024 89
imp 17022 17025
imp 17026 89
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
imp 17036 89
all 17037
imp 17038 89
imp 17021 17039
imp 17040 89
imp 17017 17041
imp 17042 89
= 737 0
imp 17044 89
all 17045
imp 17046 89
imp 17047 191
= 1333 584
imp 1170 2370
imp 17050 89
imp 17051 89
imp 17049 17052
imp 17053 89
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
all 17058
imp 17059 89
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
all 17064
imp 17065 89
imp 3836 17066
imp 17067 89
imp 17048 17068
imp 17069 89
= 5 55
imp 17070 17071
imp 938 17072
imp 10194 17073
imp 10238 2236
imp 17075 89
imp 17076 89
imp 1382 17077
imp 17078 89
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
all 17083
imp 17084 89
imp 2391 2192
imp 1382 17086
imp 17085 17087
all 17088
= 1197 0
imp 17090 89
all 17091
imp 17092 89
imp 17093 191
= 2 591
imp 17095 89
all 17096
imp 17097 89
= 1333 994
imp 1247 2370
imp 17100 89
imp 17101 89
imp 17099 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
imp 17107 89
all 17108
imp 17109 89
imp 17110 89
all 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 17098 17116
imp 17117 89
imp 17094 17118
imp 17119 89
imp 17120 2236
imp 17121 89
imp 17122 89
imp 1382 17123
imp 17124 89
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
imp 10183 2192
imp 1382 17132
imp 17131 17133
all 17134
all 17135
= 9471 584
imp 17137 89
all 17138
imp 17139 89
imp 17140 191
= 1204 762
imp 17142 89
all 17143
imp 17144 89
= 1209 1135
imp 9515 2213
imp 17147 89
imp 17148 89
imp 17146 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
all 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
all 17161
imp 17162 89
imp 17145 17163
imp 17164 89
imp 17141 17165
imp 17166 89
imp 17167 2236
imp 17168 89
imp 17169 89
imp 1194 17170
imp 17171 89
imp 17172 89
all 17173
imp 17174 89
imp 17175 89
all 17176
imp 17177 89
= 2256 127
imp 17179 89
all 17180
imp 17181 89
imp 17182 191
= 1567 795
imp 2292 2170
imp 17185 89
imp 17186 89
imp 17184 17187
imp 17188 89
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
all 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
all 17199
imp 17200 89
imp 8233 17201
imp 17202 89
imp 17183 17203
imp 17204 89
imp 17205 2192
imp 2166 17206
imp 17178 17207
all 17208
all 17209
all 17210
spec 2254 5 3158
spec 17211 0 17212
spec 17136 1 17213
spec 17089 51 17214
spec 17074 51 17215
mp 2402 17216 3158
mp 938 17217 3158
spec 1412 5 3158
mp 17043 17218 17219
subst 104 9678 51 9679 17220
intro 17221
gen 17222
gen 17223
mp 2405 17016 17224
intro 17225
+ 4172 1
= 17227 17
imp 17228 89
all 17229
imp 17230 89
= 113 4172
imp 17232 89
all 17233
imp 17234 89
= 128 4252
imp 17236 89
all 17237
imp 17238 89
+ 4252 1
= 17240 5
imp 17241 89
all 17242
imp 17243 89
imp 17244 707
imp 17239 17245
spec 6180 4161 6181
spec 17246 5 17247
= 17 4161
imp 8738 707
spec 110 17 3158
spec 17250 4161 17251
= 1 4172
refl 4161
law 17254
subst 17253 4161 17 13750 17255
mp 17249 17252 17256
mp 17235 17248 17257
= 13615 17
imp 17259 89
all 17260
imp 17261 89
= 17227 2812
imp 17263 89
all 17264
imp 17265 89
= 17240 6307
imp 17267 89
all 17268
imp 17269 89
= 6308 5
imp 17271 89
all 17272
imp 17273 89
imp 17274 17244
imp 17270 17275
* 51 274
+ 17277 1
= 17278 17
imp 17279 89
all 17280
imp 17281 89
= 17278 5
imp 17283 89
all 17284
imp 17285 89
imp 108 17286
imp 17282 17287
all 17288
spec 125 4161 3158
spec 17289 6481 17290
spec 17276 5 17291
= 113 112
imp 17293 89
all 17294
imp 17295 89
= 17240 69
imp 17297 89
all 17298
imp 17299 89
imp 707 17300
imp 319 17301
+ 4161 1
= 17303 148
imp 17304 89
all 17305
imp 17306 89
imp 108 17307
imp 565 17308
all 17309
all 17310
spec 157 51 3158
spec 17311 1 17312
spec 17310 17 17313
spec 17302 17 17314
mp 235 17315 14619
spec 92 17 3158
mp 17296 17316 17317
mp 17266 17292 17318
= 6481 5
= 2812 1
imp 17321 17274
spec 110 6481 3158
spec 17322 5 17323
imp 2234 2821
imp 17325 89
imp 17326 89
imp 1194 17327
imp 17328 89
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
all 17333
imp 17334 89
imp 9838 2236
imp 17336 89
imp 17337 89
imp 1920 17338
imp 17339 89
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
all 17344
imp 17345 89
imp 2340 2192
imp 1065 17347
imp 17346 17348
imp 9946 12767
imp 17350 89
imp 17351 89
imp 1638 17352
imp 17353 89
imp 17354 89
all 17355
imp 17356 89
imp 17357 89
all 17358
imp 17359 89
imp 2234 2820
imp 1194 17361
imp 17360 17362
all 17363
imp 9838 2192
imp 1920 17365
imp 11512 17366
all 17367
all 17368
= 10730 584
imp 17370 89
all 17371
imp 17372 89
imp 17373 191
= 1204 1135
imp 17375 89
all 17376
imp 17377 89
= 1209 1248
imp 10776 2213
imp 17380 89
imp 17381 89
imp 17379 17382
imp 17383 89
imp 17384 89
all 17385
imp 17386 89
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
all 17391
imp 17392 89
imp 17393 89
all 17394
imp 17395 89
imp 17378 17396
imp 17397 89
imp 17374 17398
imp 17399 89
imp 17400 2236
imp 17401 89
imp 17402 89
imp 1194 17403
imp 17404 89
imp 17405 89
all 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
imp 10314 2192
imp 2166 17412
imp 17411 17413
all 17414
all 17415
all 17416
spec 2254 127 3158
spec 17417 112 17418
spec 17369 5 17419
spec 17364 1 17420
spec 17349 17 17421
mp 17335 17422 3158
mp 1099 17423 3158
mp 2511 17424 3158
subst 3717 5 6481 17425 3875
mp 17320 17324 17426
mp 17262 17319 17427
mp 17231 17258 17428
mp 117 3158 17429
intro 17430
gen 17431
mp 14590 14591 17432
intro 17433
dne 17434
intro 17435
intro 17436
gen 17437
gen 17438
gen 17439
gen 17440
mp 2357 17226 17441
intro 17442
= 64 5456
imp 1001 5211
imp 17445 89
imp 17446 89
imp 254 17447
imp 17448 89
imp 17449 89
all 17450
imp 17451 89
imp 17452 89
all 17453
imp 17454 89
imp 15324 3984
imp 1170 17456
imp 13991 104
imp 1638 17458
all 17459
spec 1541 274 3158
spec 17460 5 17461
spec 17457 112 17462
mp 1194 17463 3158
mp 17455 17464 3158
subst 3717 5 112 17465 3875
= 4895 5456
imp 1201 2480
imp 1284 2487
imp 17469 89
imp 17470 89
imp 1247 17471
imp 17472 89
imp 17473 89
imp 1210 17474
imp 17475 89
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
all 17480
imp 17481 89
imp 17482 89
all 17483
imp 17484 89
imp 17485 89
all 17486
imp 17487 89
imp 1208 17488
imp 17489 89
imp 17468 17490
imp 17491 89
imp 9838 104
imp 12766 17493
imp 9856 1561
imp 9922 1644
imp 17496 89
imp 17497 89
imp 9898 17498
imp 17499 89
imp 17500 89
imp 9864 17501
imp 17502 89
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
imp 17512 89
all 17513
imp 17514 89
imp 9862 17515
imp 17516 89
imp 17495 17517
imp 17518 89
imp 9946 104
imp 17519 17520
all 17521
imp 11324 1561
imp 10005 1923
imp 17524 89
imp 17525 89
imp 11330 17526
imp 17527 89
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
all 17535
imp 17536 89
imp 17537 89
all 17538
imp 17539 89
imp 11329 17540
imp 17541 89
imp 17523 17542
imp 17543 89
imp 11351 104
imp 17544 17545
all 17546
all 17547
spec 1974 584 3158
spec 17548 274 17549
spec 17522 1 17550
spec 17494 17 17551
mp 2234 17552 3158
mp 17492 17553 3158
subst 4054 1 17 17554 4102
refl 421
law 17556
subst 17467 17 1 17555 17557
subst 17444 112 5 17466 17558
subst 10398 59 421 17559 3158
intro 17560
mp 2235 3158 3158
intro 17562
intro 17563
mp 2237 3158 17564
intro 17565
dne 17566
mp 2235 17561 17567
intro 17568
mp 2234 3158 3158
intro 17570
intro 17571
mp 2237 3158 17572
intro 17573
dne 17574
mp 2234 17569 17575
intro 17576
mp 2238 3158 3158
intro 17578
intro 17579
mp 2240 3158 17580
intro 17581
dne 17582
mp 2238 17577 17583
intro 17584
mp 1194 3158 3158
intro 17586
intro 17587
mp 2240 3158 17588
intro 17589
dne 17590
mp 1194 17585 17591
intro 17592
mp 2241 17593 3158
mp 12657 3158 17594
intro 17595
gen 17596
mp 2243 3158 17597
intro 17598
dne 17599
mp 12622 3158 17600
intro 17601
gen 17602
mp 2246 3158 17603
intro 17604
dne 17605
intro 17606
intro 17607
intro 17608
gen 17609
gen 17610
gen 17611
gen 17612
gen 17613
mp 2255 17443 17614
intro 17615
spec 988 1 3158
imp 2351 89
all 17618
imp 17619 89
imp 1969 89
all 17621
= 1002 17
imp 17623 89
all 17624
imp 17625 89
imp 17626 191
= 25 274
imp 17628 89
all 17629
imp 17630 89
= 1133 762
imp 1603 1835
imp 17633 89
imp 17634 89
imp 17632 17635
imp 17636 89
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
all 17647
imp 17648 89
imp 17631 17649
imp 17650 89
imp 17627 17651
imp 17652 89
imp 17653 89
all 17654
imp 17655 89
spec 2141 17 3158
spec 17656 5 17657
imp 9733 89
= 421 59
imp 17660 89
imp 2340 17661
imp 17662 89
imp 17663 89
imp 1065 17664
imp 17665 89
imp 17666 89
all 17667
imp 17668 89
imp 17669 89
all 17670
imp 17671 89
spec 9732 59 3158
= 1002 1074
imp 17674 89
all 17675
imp 17676 89
+ 1079 274
= 17 17678
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
imp 17677 17683
imp 17684 89
imp 17685 89
imp 1072 17686
imp 17687 89
imp 17688 89
imp 254 17689
imp 17690 89
imp 17691 89
all 17692
imp 17693 89
imp 17694 89
all 17695
imp 17696 89
= 69 70
imp 17698 89
imp 2191 17699
imp 17700 89
imp 17701 89
imp 17697 17702
imp 17703 89
imp 17704 89
all 17705
imp 17706 89
spec 17670 5 3158
= 59 59
imp 17709 89
imp 1969 17710
imp 17711 89
imp 17712 89
imp 1537 17713
imp 17714 89
spec 17705 1 3158
mp 1537 3158 3158
mp 1969 3158 3158
mp 17709 17718 5552
intro 17719
mp 17712 17717 17720
intro 17721
mp 17715 17716 17722
intro 17723
mp 17707 17708 17724
intro 17725
mp 17672 17673 17726
intro 17727
mp 17659 3158 17728
intro 17729
gen 17730
mp 17622 17658 17731
intro 17732
dne 17733
mp 17620 3158 17734
intro 17735
gen 17736
mp 987 17617 17737
intro 17738
dne 17739
gen 17740
gen 17741
mp 2209 17616 17742
intro 17743
= 3300 17
imp 17745 89
all 17746
imp 17747 89
imp 17748 191
= 25 373
imp 17750 89
all 17751
imp 17752 89
= 1133 861
imp 3334 1835
imp 17755 89
imp 17756 89
imp 17754 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
all 17763
imp 17764 89
imp 17765 89
all 17766
imp 17767 89
imp 17768 89
all 17769
imp 17770 89
imp 17753 17771
imp 17772 89
imp 17749 17773
imp 17774 89
imp 17775 89
all 17776
imp 17777 89
all 17778
imp 2141 17779
all 17780
imp 3824 89
all 17782
imp 17783 89
all 17784
ind 2141
imp 235 990
imp 3747 1108
imp 17788 89
imp 17789 89
imp 4024 17790
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
all 17799
imp 17800 89
imp 17801 89
all 17802
imp 17803 89
imp 4023 17804
imp 17805 89
imp 17787 17806
imp 17807 89
spec 17782 0 3158
imp 235 17808
spec 1131 0 3158
spec 17810 1 17811
mp 235 17812 6196
mp 17808 17809 17813
intro 17814
mp 17784 3158 17815
intro 17816
imp 235 1331
imp 3747 1980
imp 17819 89
imp 17820 89
imp 4024 17821
imp 17822 89
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
all 17827
imp 17828 89
imp 17829 89
all 17830
imp 17831 89
imp 17832 89
all 17833
imp 17834 89
imp 4023 17835
imp 17836 89
imp 17818 17837
imp 17838 89
spec 17782 51 3158
subst 17839 0 1 4859 4051
mp 17839 17840 17841
intro 17842
mp 17784 3158 17843
intro 17844
mp 192 17817 17845
intro 17846
dne 17847
gen 17848
mp 17785 17786 17849
spec 198 1 3158
mp 192 17851 3158
imp 2932 191
imp 2107 1948
imp 17854 89
imp 17855 89
imp 2938 17856
imp 17857 89
imp 17858 89
all 17859
imp 17860 89
imp 17861 89
all 17862
imp 17863 89
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
all 17868
imp 17869 89
imp 2937 17870
imp 17871 89
imp 17853 17872
imp 17873 89
imp 17874 89
all 17875
imp 17876 89
imp 4149 191
= 1133 591
imp 1896 1835
imp 17880 89
imp 17881 89
imp 17879 17882
imp 17883 89
imp 17884 89
all 17885
imp 17886 89
imp 17887 89
all 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
imp 8219 17896
imp 17897 89
imp 17878 17898
imp 17899 89
imp 17900 89
all 17901
spec 17656 1 3158
= 1744 127
imp 17904 89
all 17905
imp 17906 89
imp 17907 191
= 128 635
imp 17909 89
all 17910
imp 17911 89
= 1567 1003
imp 1785 2170
imp 17914 89
imp 17915 89
imp 17913 17916
imp 17917 89
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
imp 17924 89
all 17925
imp 17926 89
imp 17927 89
all 17928
imp 17929 89
imp 17912 17930
imp 17931 89
imp 17908 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
= 1002 373
imp 17938 89
all 17939
imp 17940 89
imp 17941 191
= 737 274
imp 17943 89
all 17944
imp 17945 89
= 2012 762
imp 1603 2051
imp 17948 89
imp 17949 89
imp 17947 17950
imp 17951 89
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
all 17962
imp 17963 89
imp 17946 17964
imp 17965 89
imp 17942 17966
imp 17967 89
imp 17968 89
all 17969
imp 16701 89
all 17971
imp 17972 89
spec 17973 6 3158
= 9128 274
imp 17975 89
all 17976
imp 17977 89
imp 17978 191
= 2262 861
imp 17980 89
all 17981
imp 17982 89
= 2267 1143
imp 9162 2319
imp 17985 89
imp 17986 89
imp 17984 17987
imp 17988 89
imp 17989 89
all 17990
imp 17991 89
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
imp 17983 18001
imp 18002 89
imp 17979 18003
imp 18004 89
imp 18005 89
all 18006
imp 18007 89
imp 17907 216
imp 1638 1792
imp 18010 89
imp 18011 89
imp 1785 18012
imp 18013 89
imp 18014 89
imp 17913 18015
imp 18016 89
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
imp 18023 89
all 18024
imp 18025 89
imp 18026 89
all 18027
imp 18028 89
imp 17912 18029
imp 18030 89
imp 18009 18031
imp 18032 89
spec 18006 8 3158
= 9128 5
imp 18035 89
all 18036
imp 18037 89
imp 18038 14259
= 8 861
imp 18040 89
all 18041
imp 18042 89
= 992 1143
imp 1065 14267
imp 18045 89
imp 18046 89
imp 9162 18047
imp 18048 89
imp 18049 89
imp 18044 18050
imp 18051 89
imp 18052 89
all 18053
imp 18054 89
imp 18055 89
all 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
all 18062
imp 18063 89
imp 18043 18064
imp 18065 89
imp 18039 18066
imp 18067 89
subst 11554 112 168 3158 11710
imp 3656 1561
= 1871 762
imp 1603 1923
imp 18072 89
imp 18073 89
imp 18071 18074
imp 18075 89
imp 18076 89
all 18077
imp 18078 89
imp 18079 89
all 18080
imp 18081 89
imp 18082 89
all 18083
imp 18084 89
imp 18085 89
all 18086
imp 18087 89
imp 8223 18088
imp 18089 89
imp 18070 18090
imp 18091 89
imp 17182 2480
imp 2292 2490
imp 18094 89
imp 18095 89
imp 17184 18096
imp 18097 89
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
imp 18104 89
all 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
imp 8233 18110
imp 18111 89
imp 18093 18112
imp 18113 89
= 2256 633
imp 18115 89
all 18116
imp 18117 89
imp 18118 191
= 634 584
imp 18120 89
all 18121
imp 18122 89
= 1678 795
imp 2292 1721
imp 18125 89
imp 18126 89
imp 18124 18127
imp 18128 89
imp 18129 89
all 18130
imp 18131 89
imp 18132 89
all 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
all 18139
imp 18140 89
imp 18123 18141
imp 18142 89
imp 18119 18143
imp 18144 89
= 9128 633
imp 18146 89
all 18147
imp 18148 89
imp 18149 3799
= 634 861
imp 18151 89
all 18152
imp 18153 89
= 1678 1143
imp 1714 9363
imp 18156 89
imp 18157 89
imp 9162 18158
imp 18159 89
imp 18160 89
imp 18155 18161
imp 18162 89
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
all 18167
imp 18168 89
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
imp 18154 18175
imp 18176 89
imp 18150 18177
imp 18178 89
imp 18145 18179
imp 18114 18180
= 1197 274
imp 18182 89
all 18183
imp 18184 89
imp 18185 1561
= 2262 591
imp 18187 89
all 18188
imp 18189 89
= 2267 994
imp 1247 6831
imp 18192 89
imp 18193 89
imp 18191 18194
imp 18195 89
imp 18196 89
all 18197
imp 18198 89
imp 18199 89
all 18200
imp 18201 89
imp 18202 89
all 18203
imp 18204 89
imp 18205 89
all 18206
imp 18207 89
imp 18190 18208
imp 18209 89
imp 18186 18210
imp 18211 89
= 1197 635
imp 18213 89
all 18214
imp 18215 89
imp 18216 191
= 1002 591
imp 18218 89
all 18219
imp 18220 89
= 7507 994
imp 1247 7679
imp 18223 89
imp 18224 89
imp 18222 18225
imp 18226 89
imp 18227 89
all 18228
imp 18229 89
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
imp 18221 18239
imp 18240 89
imp 18217 18241
imp 18242 89
= 6985 635
imp 18244 89
all 18245
imp 18246 89
imp 18247 216
= 1002 1038
imp 18249 89
all 18250
imp 18251 89
= 7507 1611
imp 7570 1792
imp 18254 89
imp 18255 89
imp 7031 18256
imp 18257 89
imp 18258 89
imp 18253 18259
imp 18260 89
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
all 18268
imp 18269 89
imp 18270 89
all 18271
imp 18272 89
imp 18252 18273
imp 18274 89
imp 18248 18275
imp 18276 89
imp 18243 18277
imp 18212 18278
all 18279
spec 9593 17 9594
spec 18280 5 18281
spec 18181 1 18282
mp 18092 18283 3158
mp 17968 18284 3158
subst 18068 168 112 18069 18285
mp 18033 18034 18286
intro 18287
mp 18008 3158 18288
intro 18289
gen 18290
mp 17970 17974 18291
intro 18292
dne 18293
mp 17937 3158 18294
intro 18295
gen 18296
mp 17902 17903 18297
intro 18298
dne 18299
mp 17877 3158 18300
intro 18301
gen 18302
mp 196 17852 18303
intro 18304
dne 18305
mp 17778 3158 18306
intro 18307
= 3223 5
imp 18309 89
all 18310
imp 18311 89
imp 18312 1331
= 8 168
imp 18314 89
all 18315
imp 18316 89
= 992 635
imp 3268 1980
imp 18319 89
imp 18320 89
imp 18318 18321
imp 18322 89
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
all 18327
imp 18328 89
imp 18329 89
all 18330
imp 18331 89
imp 18332 89
all 18333
imp 18334 89
imp 18317 18335
imp 18336 89
imp 18313 18337
imp 18338 89
spec 17776 51 3158
= 3300 5
imp 18341 89
all 18342
imp 18343 89
imp 18344 1331
= 8 373
imp 18346 89
all 18347
imp 18348 89
= 992 861
imp 3334 1980
imp 18351 89
imp 18352 89
imp 18350 18353
imp 18354 89
imp 18355 89
all 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
imp 18349 18367
imp 18368 89
imp 18345 18369
imp 18370 89
spec 1412 6 3158
subst 18371 0 1 4859 18372
mp 18339 18340 18373
intro 18374
mp 17778 3158 18375
intro 18376
mp 192 18308 18377
intro 18378
dne 18379
gen 18380
intro 18381
gen 18382
mp 17781 17850 18383
mp 2142 17744 18384
intro 18385
imp 12038 89
= 17 112
imp 18388 89
imp 8738 89
imp 18390 4153
imp 707 18391
spec 210 17 3158
spec 18392 112 18393
mp 1870 18394 14570
subst 8556 17 112 3158 8934
mp 12038 3158 18396
intro 18397
mp 18389 18395 18398
+ 633 5
= 18400 274
imp 18401 14344
+ 635 17
= 18403 584
imp 18404 9469
all 18405
+ 861 17
= 18407 591
= 7055 1038
imp 18409 89
all 18410
imp 18411 89
imp 18412 216
= 1197 1003
imp 18414 89
all 18415
imp 18416 89
= 13123 1576
imp 13148 1792
imp 18419 89
imp 18420 89
imp 7103 18421
imp 18422 89
imp 18423 89
imp 18418 18424
imp 18425 89
imp 18426 89
all 18427
imp 18428 89
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
all 18433
imp 18434 89
imp 18435 89
all 18436
imp 18437 89
imp 18417 18438
imp 18439 89
imp 18413 18440
imp 18441 89
imp 13172 18442
imp 12766 18443
imp 18408 18444
all 18445
all 18446
= 1555 762
imp 10287 1561
imp 9898 1647
imp 18450 89
imp 18451 89
imp 10293 18452
imp 18453 89
imp 18454 89
all 18455
imp 18456 89
imp 18457 89
all 18458
imp 18459 89
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
all 18464
imp 18465 89
imp 10292 18466
imp 18467 89
imp 18449 18468
imp 18469 89
= 9852 633
imp 18471 89
all 18472
imp 18473 89
imp 18474 191
= 634 795
imp 18476 89
all 18477
imp 18478 89
= 1678 1256
imp 9898 1721
imp 18481 89
imp 18482 89
imp 18480 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
imp 18491 89
all 18492
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
imp 18479 18497
imp 18498 89
imp 18475 18499
imp 18500 89
imp 7464 216
imp 7210 1795
imp 18503 89
imp 18504 89
imp 7470 18505
imp 18506 89
imp 18507 89
all 18508
imp 18509 89
imp 18510 89
all 18511
imp 18512 89
imp 18513 89
all 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
imp 7469 18519
imp 18520 89
imp 18502 18521
imp 18522 89
imp 18501 18523
imp 18470 18524
imp 18448 18525
all 18526
all 18527
all 18528
spec 1823 127 3158
spec 18529 112 18530
spec 18447 1 18531
spec 18406 17 18532
spec 18402 5 18533
mp 2008 18534 3158
mp 2511 18535 3158
mp 2536 18536 3158
mp 14291 3158 18537
intro 18538
gen 18539
mp 2010 18399 18540
intro 18541
dne 18542
mp 2131 3158 18543
intro 18544
= 1 18
= 13 51
= 737 112
imp 18548 89
all 18549
imp 18550 89
imp 18551 1331
= 1871 584
imp 1920 1388
imp 18554 89
imp 18555 89
imp 1170 18556
imp 18557 89
imp 18558 89
imp 18553 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
imp 18564 89
all 18565
imp 18566 89
imp 18567 89
all 18568
imp 18569 89
imp 18570 89
all 18571
imp 18572 89
imp 17296 18573
imp 18574 89
imp 18552 18575
imp 18576 89
imp 18551 1561
imp 1170 1923
imp 18579 89
imp 18580 89
imp 18553 18581
imp 18582 89
imp 18583 89
all 18584
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 18592 89
all 18593
imp 18594 89
imp 17296 18595
imp 18596 89
imp 18578 18597
imp 18598 89
= 634 127
imp 18600 89
all 18601
imp 18602 89
imp 18603 2480
= 128 127
imp 18605 89
all 18606
imp 18607 89
= 1567 591
imp 1896 2490
imp 18610 89
imp 18611 89
imp 18609 18612
imp 18613 89
imp 18614 89
all 18615
imp 18616 89
imp 18617 89
all 18618
imp 18619 89
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
all 18624
imp 18625 89
imp 18608 18626
imp 18627 89
imp 18604 18628
imp 18629 89
imp 18603 191
imp 1896 2170
imp 18632 89
imp 18633 89
imp 18609 18634
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
all 18643
imp 18644 89
imp 18645 89
all 18646
imp 18647 89
imp 18608 18648
imp 18649 89
imp 18631 18650
imp 18651 89
imp 18652 3984
imp 18630 18653
= 1002 274
imp 18655 89
all 18656
imp 18657 89
imp 18658 1561
= 2262 274
imp 18660 89
all 18661
imp 18662 89
= 2267 762
imp 1603 6831
imp 18665 89
imp 18666 89
imp 18664 18667
imp 18668 89
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
all 18673
imp 18674 89
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
imp 18663 18681
imp 18682 89
imp 18659 18683
imp 18684 89
imp 18658 191
imp 1603 2319
imp 18687 89
imp 18688 89
imp 18664 18689
imp 18690 89
imp 18691 89
all 18692
imp 18693 89
imp 18694 89
all 18695
imp 18696 89
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
all 18701
imp 18702 89
imp 18663 18703
imp 18704 89
imp 18686 18705
imp 18706 89
imp 18707 104
imp 18685 18708
all 18709
= 2256 112
imp 18711 89
all 18712
imp 18713 89
imp 18714 1561
= 113 584
imp 18716 89
all 18717
imp 18718 89
= 1871 795
imp 2292 1923
imp 18721 89
imp 18722 89
imp 18720 18723
imp 18724 89
imp 18725 89
all 18726
imp 18727 89
imp 18728 89
all 18729
imp 18730 89
imp 18731 89
all 18732
imp 18733 89
imp 18734 89
all 18735
imp 18736 89
imp 18719 18737
imp 18738 89
imp 18715 18739
imp 18740 89
imp 18714 191
imp 2292 1948
imp 18743 89
imp 18744 89
imp 18720 18745
imp 18746 89
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
all 18751
imp 18752 89
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
all 18757
imp 18758 89
imp 18719 18759
imp 18760 89
imp 18742 18761
imp 18762 89
imp 18763 104
imp 18741 18764
all 18765
all 18766
spec 1974 17 3158
spec 18767 17 18768
spec 18710 5 18769
spec 18654 51 18770
subst 3871 112 17 3158 3158
mp 18599 18771 18772
spec 2001 17 3158
mp 18577 18773 18774
subst 3717 5 51 18775 3875
= 231 51
imp 1742 191
imp 1672 18778
spec 16704 168 16705
spec 18779 1 18780
= 7 633
imp 18782 89
all 18783
imp 18784 89
subst 11554 112 17 3158 11710
spec 92 168 3158
subst 18785 17 112 18786 18787
mp 2006 18781 18788
mp 2072 18789 3158
subst 4054 1 0 18790 4102
subst 18777 0 1 18791 8516
subst 18547 51 5 18776 18792
subst 18546 8 51 18793 8188
imp 18785 1331
= 1678 127
imp 1714 1388
imp 18797 89
imp 18798 89
imp 1358 18799
imp 18800 89
imp 18801 89
imp 18796 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
imp 18807 89
all 18808
imp 18809 89
imp 18810 89
all 18811
imp 18812 89
imp 18813 89
all 18814
imp 18815 89
imp 4153 18816
imp 18817 89
imp 18795 18818
imp 18819 89
= 373 193
refl 168
law 18822
subst 18821 17 112 18786 18823
spec 2001 168 3158
subst 18820 168 373 18824 18825
subst 16735 51 8 18794 18826
mp 2131 3158 18827
intro 18828
mp 18387 18545 18829
intro 18830
dne 18831
mp 2131 3158 18832
intro 18833
= 13 0
= 113 373
imp 18836 89
all 18837
imp 18838 89
imp 707 14561
imp 1560 18840
imp 108 14093
imp 16674 18842
all 18843
spec 125 373 3158
spec 18844 17 18845
spec 18841 168 18846
mp 1865 18847 3158
spec 102 17 3158
mp 18839 18848 18849
mp 2006 18781 18850
mp 2072 18851 3158
subst 4054 1 0 18852 4102
add0 0
law 18854
subst 3886 0 1 18853 18855
subst 18835 0 5 16710 18856
subst 18546 8 0 18857 8188
= 1744 5
imp 18859 89
all 18860
imp 18861 89
imp 18862 990
= 8 635
imp 18864 89
all 18865
imp 18866 89
= 992 1003
imp 1785 1108
imp 18869 89
imp 18870 89
imp 18868 18871
imp 18872 89
imp 18873 89
all 18874
imp 18875 89
imp 18876 89
all 18877
imp 18878 89
imp 18879 89
all 18880
imp 18881 89
imp 18882 89
all 18883
imp 18884 89
imp 18867 18885
imp 18886 89
imp 18863 18887
imp 18888 89
imp 18862 18889
spec 1131 373 3158
spec 18890 168 18891
mp 2077 18892 16782
subst 16735 0 8 18858 18893
mp 2131 3158 18894
intro 18895
mp 14557 18834 18896
intro 18897
dne 18898
intro 18899
intro 18900
gen 18901
gen 18902
gen 18903
gen 18904
mp 2137 18386 18905
intro 18906
= 169 17
imp 18908 89
all 18909
imp 18910 89
imp 18911 1331
= 1133 274
imp 1194 1388
imp 18914 89
imp 18915 89
imp 1030 18916
imp 18917 89
imp 18918 89
imp 18913 18919
imp 18920 89
imp 18921 89
all 18922
imp 18923 89
imp 18924 89
all 18925
imp 18926 89
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
all 18931
imp 18932 89
imp 4273 18933
imp 18934 89
imp 18912 18935
imp 18936 89
* 52 51
= 18938 1
= 4202 5
= 4204 17
= 1383 5
imp 18942 18577
imp 1441 18943
imp 1537 18944
imp 1537 18945
imp 18941 18946
= 5581 112
imp 18603 1331
imp 1638 1388
imp 18950 89
imp 18951 89
imp 1896 18952
imp 18953 89
imp 18954 89
imp 18609 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
imp 18960 89
all 18961
imp 18962 89
imp 18963 89
all 18964
imp 18965 89
imp 18966 89
all 18967
imp 18968 89
imp 18608 18969
imp 18970 89
imp 18949 18971
imp 18972 89
imp 1384 18973
imp 1441 18974
imp 2166 18975
imp 17697 18976
imp 18948 18977
all 18978
= 6490 127
imp 18658 1331
imp 2316 1388
imp 18982 89
imp 18983 89
imp 1603 18984
imp 18985 89
imp 18986 89
imp 18664 18987
imp 18988 89
imp 18989 89
all 18990
imp 18991 89
imp 18992 89
all 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
imp 18998 89
all 18999
imp 19000 89
imp 18663 19001
imp 19002 89
imp 18981 19003
imp 19004 89
imp 1384 19005
imp 1441 19006
imp 1065 19007
imp 1358 19008
imp 18980 19009
all 19010
all 19011
= 2256 584
imp 19013 89
all 19014
imp 19015 89
imp 19016 1331
= 1204 584
imp 19018 89
all 19019
imp 19020 89
= 1209 795
imp 1284 1388
imp 19023 89
imp 19024 89
imp 2292 19025
imp 19026 89
imp 19027 89
imp 19022 19028
imp 19029 89
imp 19030 89
all 19031
imp 19032 89
imp 19033 89
all 19034
imp 19035 89
imp 19036 89
all 19037
imp 19038 89
imp 19039 89
all 19040
imp 19041 89
imp 19021 19042
imp 19043 89
imp 19017 19044
imp 19045 89
imp 1384 19046
imp 1099 19047
imp 1194 19048
imp 1030 19049
imp 18913 19050
all 19051
all 19052
all 19053
= 1197 591
imp 19055 89
all 19056
imp 19057 89
imp 19058 1202
= 3377 591
imp 19060 89
all 19061
imp 19062 89
= 3382 994
imp 3407 1290
imp 19065 89
imp 19066 89
imp 1247 19067
imp 19068 89
imp 19069 89
imp 19064 19070
imp 19071 89
imp 19072 89
all 19073
imp 19074 89
imp 19075 89
all 19076
imp 19077 89
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
all 19082
imp 19083 89
imp 19063 19084
imp 19085 89
imp 19059 19086
imp 19087 89
imp 1196 19088
imp 1099 19089
imp 1920 19090
imp 1170 19091
imp 18553 19092
all 19093
all 19094
all 19095
all 19096
imp 17140 1202
imp 9515 1293
imp 19099 89
imp 19100 89
imp 17146 19101
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
imp 19106 89
all 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
imp 17145 19115
imp 19116 89
imp 19098 19117
imp 19118 89
imp 1196 19119
imp 1099 19120
imp 1194 19121
imp 1896 19122
imp 17879 19123
all 19124
all 19125
all 19126
all 19127
all 19128
spec 1325 5 3158
spec 19129 5 19130
spec 19097 51 19131
spec 19054 0 19132
spec 19012 1 19133
spec 18979 1 19134
spec 18947 51 19135
mp 18940 19136 4208
mp 952 19137 3158
mp 952 19138 3158
mp 938 19139 3158
* 2844 51
= 19141 1
= 19141 52
refl 18938
law 19144
subst 19143 52 1 13666 19145
subst 19142 52 1 13666 19146
mp 18939 19140 19147
mp 18937 3158 19148
intro 19149
gen 19150
mp 987 17617 19151
intro 19152
dne 19153
gen 19154
mp 2002 18907 19155
intro 19156
= 127 112
= 274 127
= 584 274
* 584 193
* 274 193
= 19161 19162
* 591 193
= 19164 19161
= 591 584
imp 19165 19166
* 762 193
= 19168 221
= 762 5
imp 19169 19170
all 19171
spec 229 584 3158
spec 19172 274 19173
spec 19167 1 19174
= 11558 13699
* 591 421
= 19177 1
* 274 69
* 69 274
* 421 584
= 19181 1
* 584 421
= 1 19183
= 19183 1
= 19183 13699
refl 19179
law 19187
subst 19186 69 10361 13041 19188
subst 19185 14681 14667 14843 19189
subst 19184 19179 14667 19190 19188
= 19181 5641
refl 19180
law 19193
subst 19192 69 10361 13041 19194
subst 19182 14930 14667 14975 19195
subst 19182 14667 19179 19191 19196
= 1 19181
imp 9856 7278
imp 9922 7326
imp 19200 89
imp 19201 89
imp 9898 19202
imp 19203 89
imp 19204 89
imp 9864 19205
imp 19206 89
imp 19207 89
all 19208
imp 19209 89
imp 19210 89
all 19211
imp 19212 89
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
all 19217
imp 19218 89
imp 9862 19219
imp 19220 89
imp 19199 19221
imp 19222 89
imp 10658 7357
imp 10690 7405
imp 19225 89
imp 19226 89
imp 10005 19227
imp 19228 89
imp 19229 89
imp 10666 19230
imp 19231 89
imp 19232 89
all 19233
imp 19234 89
imp 19235 89
all 19236
imp 19237 89
imp 19238 89
all 19239
imp 19240 89
imp 19241 89
all 19242
imp 19243 89
imp 10664 19244
imp 19245 89
imp 19224 19246
imp 19247 89
* 328 584
= 19249 127
imp 14582 19250
imp 15814 19251
imp 15981 19252
imp 15957 19253
imp 19248 19254
imp 10864 7501
imp 10896 7576
imp 19257 89
imp 19258 89
imp 10776 19259
imp 19260 89
imp 19261 89
imp 10872 19262
imp 19263 89
imp 19264 89
all 19265
imp 19266 89
imp 19267 89
all 19268
imp 19269 89
imp 19270 89
all 19271
imp 19272 89
imp 19273 89
all 19274
imp 19275 89
imp 10870 19276
imp 19277 89
imp 19256 19278
imp 19279 89
= 3269 274
imp 15324 19281
imp 1284 19282
imp 16039 19283
imp 16015 19284
imp 19280 19285
all 19286
imp 11103 15336
imp 11135 15373
imp 19289 89
imp 19290 89
imp 11017 19291
imp 19292 89
imp 19293 89
imp 11111 19294
imp 19295 89
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
all 19300
imp 19301 89
imp 19302 89
all 19303
imp 19304 89
imp 19305 89
all 19306
imp 19307 89
imp 11109 19308
imp 19309 89
imp 19288 19310
imp 19311 89
imp 3407 15400
imp 9515 19313
imp 16073 19314
imp 19312 19315
all 19316
all 19317
imp 12823 15412
imp 12855 15484
imp 19320 89
imp 19321 89
imp 11221 19322
imp 19323 89
imp 19324 89
imp 12831 19325
imp 19326 89
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
all 19334
imp 19335 89
imp 19336 89
all 19337
imp 19338 89
imp 12829 19339
imp 19340 89
imp 19319 19341
imp 19342 89
imp 9922 15509
imp 9898 19344
imp 9864 19345
imp 19343 19346
all 19347
all 19348
all 19349
spec 16188 274 16265
spec 19350 127 19351
spec 19318 112 19352
spec 19287 17 19353
spec 19255 5 19354
mp 19223 19355 3158
mp 15906 19356 3158
mp 15814 19357 3158
mp 1896 19358 3158
mp 1065 19359 3158
subst 19198 19180 112 19360 19194
subst 11555 19180 19179 19197 19361
subst 16398 112 19179 19362 16275
= 1 14656
subst 19364 14653 16280 16405 16403
= 19177 11558
* 584 69
refl 19367
law 19368
subst 19366 69 10361 13041 19369
subst 19178 16442 16280 16574 19370
subst 19178 16280 14653 19365 19371
subst 19178 14653 19179 19363 19372
subst 19176 69 193 3158 19373
mp 19163 19175 19374
mp 19160 3158 19375
intro 19376
gen 19377
mp 14597 14625 19378
intro 19379
dne 19380
mp 19159 3158 19381
intro 19382
gen 19383
mp 14590 14591 19384
intro 19385
dne 19386
mp 19158 3158 19387
intro 19388
gen 19389
mp 14584 14585 19390
intro 19391
dne 19392
mp 12038 3158 19393
intro 19394
gen 19395
mp 14584 14585 19396
intro 19397
dne 19398
mp 37 3158 19399
intro 19400
gen 19401
mp 1869 14570 19402
intro 19403
dne 19404
mp 104 3158 19405
intro 19406
spec 16670 1 16706
mp 1865 19408 3158
mp 1969 19409 3158
subst 4054 1 0 19410 4102
subst 3984 0 1 19411 16709
mp 104 3158 19412
intro 19413
mp 14557 19407 19414
intro 19415
dne 19416
intro 19417
intro 19418
gen 19419
gen 19420
gen 19421
gen 19422
mp 1975 19157 19423
intro 19424
mp 1832 3158 3158
intro 19426
intro 19427
mp 1855 3158 19428
intro 19429
dne 19430
mp 1831 19431 3158
intro 19432
intro 19433
gen 19434
gen 19435
gen 19436
mp 1861 19425 19437
intro 19438
imp 1468 235
all 19440
imp 1826 19441
all 19442
imp 1441 235
all 19444
ind 1826
spec 1443 1 3158
mp 1441 19447 3158
subst 4054 1 51 19448 4102
spec 314 0 3158
subst 235 51 1 19449 19450
intro 19451
gen 19452
mp 19445 19446 19453
imp 2781 924
all 19455
all 19456
imp 19457 2800
imp 19458 89
imp 19459 89
imp 254 19460
imp 19461 89
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
all 19466
imp 19467 89
= 5 378
imp 19469 89
imp 1099 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
imp 19468 19475
spec 1512 5 3158
spec 19476 1 19477
mp 1468 19478 3158
subst 3717 5 1503 3158 3875
= 231 373
imp 19481 89
all 19482
imp 19483 89
= 231 633
imp 19485 89
all 19486
imp 19487 89
= 231 640
imp 19489 89
all 19490
imp 19491 89
imp 235 19492
imp 19488 19493
spec 326 168 3158
spec 19494 1 19495
spec 314 17 3158
mp 19484 19496 19497
imp 1099 235
spec 19499 1 3158
mp 1502 19500 3158
mp 235 19498 19501
subst 235 1503 5 19480 19502
intro 19503
mp 1504 3158 3158
intro 19505
intro 19506
mp 1506 3158 19507
intro 19508
dne 19509
mp 1504 19504 19510
intro 19511
mp 1502 3158 3158
intro 19513
intro 19514
mp 1506 3158 19515
intro 19516
dne 19517
mp 1502 19512 19518
intro 19519
mp 1507 19520 3158
mp 319 3158 19521
intro 19522
gen 19523
mp 1509 19479 19524
intro 19525
dne 19526
intro 19527
gen 19528
intro 19529
gen 19530
mp 19443 19454 19531
mp 1827 19439 19532
intro 19533
imp 9132 14259
imp 7570 14267
imp 19536 89
imp 19537 89
imp 9162 19538
imp 19539 89
imp 19540 89
imp 9138 19541
imp 19542 89
imp 19543 89
all 19544
imp 19545 89
imp 19546 89
all 19547
imp 19548 89
imp 19549 89
all 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
imp 9137 19555
imp 19556 89
imp 19535 19557
imp 19558 89
= 8141 0
imp 9214 19560
+ 591 584
* 59 19562
= 19563 17
imp 19564 89
imp 1099 19565
imp 19566 89
imp 19567 89
imp 7790 19568
imp 19569 89
imp 19570 89
imp 7031 19571
imp 19572 89
imp 19573 89
imp 9220 19574
imp 19575 89
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
imp 19582 89
all 19583
imp 19584 89
imp 19585 89
all 19586
imp 19587 89
imp 9219 19588
imp 19589 89
imp 19561 19590
imp 19591 89
imp 18412 4024
+ 762 591
* 59 19594
= 19595 17
imp 19596 89
imp 1099 19597
imp 19598 89
imp 19599 89
imp 13148 19600
imp 19601 89
imp 19602 89
imp 7103 19603
imp 19604 89
imp 19605 89
imp 18418 19606
imp 19607 89
imp 19608 89
all 19609
imp 19610 89
imp 19611 89
all 19612
imp 19613 89
imp 19614 89
all 19615
imp 19616 89
imp 19617 89
all 19618
imp 19619 89
imp 18417 19620
imp 19621 89
imp 19593 19622
imp 19623 89
* 635 1
* 1073 19625
* 19626 992
= 19627 6537
s 14659
+ 19629 1
= 19630 3243
imp 19631 89
all 19632
imp 19633 89
+ 3248 14659
= 17 19635
imp 19636 89
all 19637
imp 19638 89
imp 19639 89
imp 19634 19640
imp 19641 89
imp 19642 89
imp 3240 19643
imp 19644 89
imp 19645 89
imp 254 19646
imp 19647 89
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
all 19652
imp 19653 89
s 14660
+ 19655 1
= 19656 2023
imp 19657 89
all 19658
imp 19659 89
+ 2028 14660
= 17 19661
imp 19662 89
all 19663
imp 19664 89
imp 19665 89
imp 19660 19666
imp 19667 89
imp 19668 89
imp 2020 19669
imp 19670 89
imp 19671 89
imp 254 19672
imp 19673 89
imp 19674 89
all 19675
imp 19676 89
imp 19677 89
all 19678
imp 19679 89
+ 861 635
= 19681 1038
+ 1038 861
= 19683 1003
imp 2020 11625
imp 19685 89
imp 19686 89
imp 254 19687
imp 19688 89
imp 19689 89
all 19690
imp 19691 89
imp 19692 89
all 19693
imp 19694 89
* 6537 1
* 19696 1786
= 19697 14659
= 1786 0
imp 15149 19699
+ 795 762
* 59 19701
= 19702 17
imp 19703 89
imp 1099 19704
imp 19705 89
imp 19706 89
imp 13232 19707
imp 19708 89
imp 19709 89
imp 7210 19710
imp 19711 89
imp 19712 89
imp 15155 19713
imp 19714 89
imp 19715 89
all 19716
imp 19717 89
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
all 19722
imp 19723 89
imp 19724 89
all 19725
imp 19726 89
imp 15154 19727
imp 19728 89
imp 19700 19729
imp 19730 89
imp 19698 19731
imp 19695 19732
imp 15116 19733
imp 15143 19734
imp 19684 19735
+ 1003 1038
= 19737 1143
imp 1686 11667
imp 19739 89
imp 19740 89
imp 254 19741
imp 19742 89
imp 19743 89
all 19744
imp 19745 89
imp 19746 89
all 19747
imp 19748 89
= 14262 14660
= 14261 0
imp 15183 19751
+ 994 795
* 59 19753
= 19754 17
imp 19755 89
imp 1099 19756
imp 19757 89
imp 19758 89
imp 13325 19759
imp 19760 89
imp 19761 89
imp 7645 19762
imp 19763 89
imp 19764 89
imp 15189 19765
imp 19766 89
imp 19767 89
all 19768
imp 19769 89
imp 19770 89
all 19771
imp 19772 89
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
all 19777
imp 19778 89
imp 15188 19779
imp 19780 89
imp 19752 19781
imp 19782 89
imp 19750 19783
imp 19749 19784
imp 7570 19785
imp 15242 19786
imp 19738 19787
all 19788
+ 1143 1003
= 19790 1611
= 737 1760
imp 19792 89
all 19793
imp 19794 89
+ 1765 112
= 17 19796
imp 19797 89
all 19798
imp 19799 89
imp 19800 89
imp 19795 19801
imp 19802 89
imp 19803 89
imp 1757 19804
imp 19805 89
imp 19806 89
imp 254 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 19812 89
all 19813
imp 19814 89
= 19562 0
imp 15254 19816
+ 1135 994
* 59 19818
= 19819 17
imp 19820 89
imp 1099 19821
imp 19822 89
imp 19823 89
imp 13420 19824
imp 19825 89
imp 19826 89
imp 7859 19827
imp 19828 89
imp 19829 89
imp 15260 19830
imp 19831 89
imp 19832 89
all 19833
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
all 19839
imp 19840 89
imp 19841 89
all 19842
imp 19843 89
imp 15259 19844
imp 19845 89
imp 19817 19846
imp 19847 89
imp 19564 19848
imp 19815 19849
imp 7790 19850
imp 7031 19851
imp 19791 19852
all 19853
all 19854
= 19594 0
imp 15335 19856
+ 1256 1135
* 59 19858
= 19859 17
imp 19860 89
imp 1099 19861
imp 19862 89
imp 19863 89
imp 15367 19864
imp 19865 89
imp 19866 89
imp 8038 19867
imp 19868 89
imp 19869 89
imp 15343 19870
imp 19871 89
imp 19872 89
all 19873
imp 19874 89
imp 19875 89
all 19876
imp 19877 89
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
all 19882
imp 19883 89
imp 15341 19884
imp 19885 89
imp 19857 19886
imp 19887 89
imp 19596 19888
imp 1099 19889
imp 13148 19890
imp 7103 19891
imp 18418 19892
all 19893
all 19894
all 19895
imp 15411 1202
imp 15478 1290
imp 19898 89
imp 19899 89
imp 15454 19900
imp 19901 89
imp 19902 89
imp 15419 19903
imp 19904 89
imp 19905 89
all 19906
imp 19907 89
imp 19908 89
all 19909
imp 19910 89
imp 19911 89
all 19912
imp 19913 89
imp 19914 89
all 19915
imp 19916 89
imp 15417 19917
imp 19918 89
imp 19897 19919
imp 19920 89
imp 1196 19921
imp 1099 19922
imp 13232 19923
imp 7210 19924
imp 15155 19925
all 19926
all 19927
all 19928
all 19929
= 1133 1220
= 15517 584
imp 19932 89
all 19933
imp 19934 89
imp 19935 1202
= 1204 7075
imp 19937 89
all 19938
imp 19939 89
= 1209 7175
imp 15563 1293
imp 19942 89
imp 19943 89
imp 19941 19944
imp 19945 89
imp 19946 89
all 19947
imp 19948 89
imp 19949 89
all 19950
imp 19951 89
imp 19952 89
all 19953
imp 19954 89
imp 19955 89
all 19956
imp 19957 89
imp 19940 19958
imp 19959 89
imp 19936 19960
imp 19961 89
imp 1196 19962
imp 1099 19963
imp 1194 19964
imp 7645 19965
imp 19931 19966
all 19967
all 19968
all 19969
all 19970
all 19971
spec 1325 1038 3158
spec 19972 861 19973
spec 19930 992 19974
spec 19896 635 19975
spec 19855 6537 19976
spec 19789 1073 19977
spec 19736 19625 19978
= 19683 1
+ 861 274
s 19981
+ 1038 584
s 19983
= 19984 193
refl 19982
law 19986
subst 19985 19981 591 3158 19987
+ 274 584
+ 51 19989
+ 51 19990
= 1 19984
= 19984 1
+ 19990 51
+ 584 591
+ 51 19995
+ 19996 51
= 19997 1
+ 19989 51
+ 51 19999
+ 19995 51
+ 51 20001
= 20002 231
= 20001 1
+ 274 13567
+ 584 231
+ 51 1204
= 20006 20007
+ 591 8
+ 5 3377
= 20009 20010
all 20011
spec 34 274 3158
spec 20012 51 20013
spec 20008 584 20014
+ 274 2593
+ 584 12658
= 20017 1204
refl 20016
law 20019
subst 20018 2593 13567 13573 20020
+ 19995 1
+ 584 3377
= 20022 20023
+ 10850 1
= 20025 20009
all 20026
spec 23 274 3158
spec 20027 584 20028
spec 20024 51 20029
subst 20004 20016 20005 20021 20030
subst 20004 20005 19990 20015 20031
refl 20000
law 20033
subst 20003 19999 19990 20032 20034
+ 19996 1
+ 51 20022
= 20036 20037
spec 15778 19989 15779
spec 20038 51 20039
subst 19998 20000 19991 20035 20040
s 19990
= 1 19997
+ 19990 0
s 20044
+ 19996 0
s 20046
= 20047 193
add0 19990
law 20049
refl 20045
law 20051
subst 20048 20044 19990 20050 20052
addS 19990 0
law 20054
subst 19998 20045 20042 20053 20055
refl 19994
law 20057
subst 20043 19994 20042 20056 20058
= 19983 1
+ 13567 274
+ 13659 584
= 20062 1
+ 51 14261
+ 51 19562
= 20065 231
spec 13571 274 13572
refl 20064
law 20068
subst 20066 14261 19989 20067 20069
+ 13659 1
+ 51 3377
= 20071 20072
spec 15778 584 15779
spec 20073 274 20074
subst 20063 20064 19990 20070 20075
= 19983 11366
refl 19981
law 20078
subst 20077 861 13567 13588 20079
subst 20060 20061 19990 20076 20080
subst 19985 19981 19990 20081 19987
subst 19993 20042 19994 20059 20082
subst 19993 19994 19991 20041 20083
subst 19992 19982 19991 20084 19987
+ 13567 11364
+ 13659 13567
= 20087 1
+ 584 11364
+ 51 20089
+ 591 13567
+ 51 20091
= 20092 231
= 20091 1
+ 591 231
= 20095 20072
+ 762 8
+ 5 9858
= 20097 20098
all 20099
spec 34 584 3158
spec 20100 51 20101
spec 20096 274 20102
subst 20094 20064 19990 20070 20103
refl 20090
law 20105
subst 20093 20089 19990 20104 20106
spec 20073 11364 20074
subst 20088 20090 19991 20107 20108
+ 13567 635
+ 13659 861
= 20111 20071
refl 20110
law 20113
subst 20112 635 11364 11384 20114
+ 1 861
= 19683 20116
refl 19681
law 20118
subst 20117 861 13567 13588 20119
subst 19980 20110 20086 20115 20120
subst 19980 20086 19991 20109 20121
subst 19980 19991 19982 20085 20122
subst 19980 19982 1038 19988 20123
mp 19682 19979 20124
mp 15116 20125 15899
spec 14019 5 14020
mp 1920 20127 3158
mp 19680 20126 20128
* 1143 112
s 20130
+ 20131 1
= 20132 2023
imp 20133 89
all 20134
imp 20135 89
+ 2028 20130
= 17 20137
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
imp 20136 20142
imp 20143 89
imp 20144 89
imp 2020 20145
imp 20146 89
imp 20147 89
imp 254 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
all 20154
imp 20155 89
imp 15324 20156
spec 984 274 3158
spec 20157 1 20158
mp 14582 20159 3158
mp 19654 20129 20160
* 6537 1073
* 20162 1786
= 20163 1
* 5 19625
* 20165 127
* 861 20166
* 1073 1
* 20168 112
* 635 20169
+ 20167 20170
* 17 1073
* 20172 274
* 1038 20173
* 14662 127
* 861 20175
+ 20174 20176
= 20177 1
+ 6528 12124
+ 12732 12465
= 20180 14080
= 1 762
= 1 19983
subst 20183 19981 591 3158 20079
refl 591
law 20185
subst 20182 591 19981 20184 20186
= 20180 1
+ 4124 11556
+ 17 20189
+ 17 20190
* 19982 17
* 19984 112
= 1 20193
= 20193 1
* 19991 17
+ 51 19996
* 20197 112
= 20198 1
* 19990 17
+ 4161 20200
* 19996 112
+ 4172 20202
= 20203 1
+ 17 20200
+ 112 20202
= 20206 113
= 20202 1
* 19989 17
+ 4161 20209
* 19995 112
+ 4172 20211
= 20212 1
+ 17 20209
+ 112 20211
= 20215 113
= 20211 1
+ 4230 11426
+ 4240 5110
= 20219 1
+ 4124 11426
+ 4134 5110
= 20222 4139
refl 20221
law 20224
subst 20223 11426 11556 11561 20225
= 20219 13748
refl 20218
law 20228
subst 20227 4230 4124 14718 20229
subst 20220 20221 20189 20226 20230
* 19995 1
+ 13699 11558
= 20232 20233
spec 14854 584 14855
spec 20234 17 20235
subst 20217 20218 20189 20231 20236
refl 20214
law 20238
subst 20216 20209 20189 20237 20239
+ 1 20211
= 20212 20241
refl 20210
law 20243
subst 20242 4161 17 13750 20244
subst 20213 20214 20190 20240 20245
* 19996 1
+ 55 20232
= 20247 20248
spec 6476 19989 6477
spec 20249 17 20250
subst 20208 20210 20190 20246 20251
refl 20205
law 20253
subst 20207 20200 20190 20252 20254
+ 1 20202
= 20203 20256
refl 20201
law 20258
subst 20257 4161 17 13750 20259
subst 20204 20205 20191 20255 20260
* 20197 1
+ 55 20247
= 20262 20263
spec 6476 19990 6477
spec 20264 17 20265
subst 20199 20201 20191 20261 20266
= 20193 2749
refl 20192
law 20269
subst 20268 19982 19991 20084 20270
subst 20195 20196 20191 20267 20271
subst 20194 20192 20191 20272 20270
+ 17 4124
+ 13685 20274
+ 112 4134
+ 13687 20276
= 20277 1
+ 11556 20274
+ 17 20279
+ 11637 20276
+ 112 20281
= 20282 113
= 20281 1
+ 11556 4124
+ 17 20285
+ 11637 4134
+ 112 20287
= 20288 113
+ 11637 1
+ 1 11637
= 20290 20291
spec 15 11556 3158
spec 20292 4124 20293
refl 20286
law 20295
subst 20289 20285 20189 20294 20296
+ 11637 113
+ 112 20290
= 20298 20299
* 127 762
+ 20301 8
+ 20301 1
+ 5 20303
= 20302 20304
all 20305
spec 34 11556 3158
spec 20306 17 20307
spec 20300 4124 20308
subst 20284 20286 20190 20297 20309
refl 20280
law 20311
subst 20283 20279 20190 20310 20312
+ 13687 1
= 20314 20299
spec 5920 11556 5921
spec 20315 20274 20316
subst 20278 20280 20191 20313 20317
+ 13685 12124
+ 13687 12465
= 20320 20314
= 12465 1
* 11364 17
* 13567 112
= 20324 1
+ 4161 4230
+ 4172 4240
= 20327 1
+ 17 4230
+ 112 4240
= 20330 113
refl 20329
law 20332
subst 20331 4230 4124 14718 20333
+ 1 4240
= 20327 20335
refl 20326
law 20337
subst 20336 4161 17 13750 20338
subst 20328 20329 20274 20334 20339
* 13567 1
+ 55 13699
= 20341 20342
spec 6476 274 6477
spec 20343 17 20344
subst 20325 20326 20274 20340 20345
= 12465 2749
refl 12124
law 20348
subst 20347 635 11364 11384 20349
subst 20322 20323 20274 20346 20350
refl 20319
law 20352
subst 20321 12124 20274 20351 20353
+ 1 12465
= 20180 20355
refl 20179
law 20357
subst 20356 6528 13685 13765 20358
subst 20188 20319 20275 20354 20359
subst 20188 20275 20191 20318 20360
subst 20188 20191 20192 20273 20361
subst 20181 19981 591 20187 20362
* 1038 1
+ 20364 20176
= 20365 20180
= 1 20173
+ 584 635
= 20368 591
imp 9808 1202
imp 9515 19067
imp 20371 89
imp 20372 89
imp 9814 20373
imp 20374 89
imp 20375 89
all 20376
imp 20377 89
imp 20378 89
all 20379
imp 20380 89
imp 20381 89
all 20382
imp 20383 89
imp 20384 89
all 20385
imp 20386 89
imp 9813 20387
imp 20388 89
imp 20370 20389
imp 20390 89
+ 591 861
= 20392 762
* 70 274
= 20394 112
imp 19695 20395
imp 1896 20396
imp 15814 20397
imp 20393 20398
imp 19223 20399
+ 762 1038
= 20401 795
= 2482 127
imp 19749 20403
imp 2316 20404
imp 15981 20405
imp 20402 20406
imp 19248 20407
all 20408
+ 795 1003
= 20410 994
imp 19815 3270
imp 1284 20412
imp 1247 20413
imp 20411 20414
imp 19280 20415
all 20416
all 20417
imp 1099 1286
imp 3407 20419
imp 9515 20420
imp 9814 20421
imp 19312 20422
all 20423
all 20424
all 20425
imp 12823 1202
imp 12855 1290
imp 20428 89
imp 20429 89
imp 11221 20430
imp 20431 89
imp 20432 89
imp 12831 20433
imp 20434 89
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
all 20439
imp 20440 89
imp 20441 89
all 20442
imp 20443 89
imp 20444 89
all 20445
imp 20446 89
imp 12829 20447
imp 20448 89
imp 20427 20449
imp 20450 89
imp 9922 1543
imp 9898 20452
imp 9864 20453
imp 20451 20454
all 20455
all 20456
all 20457
all 20458
imp 12900 1202
imp 12941 1293
imp 20461 89
imp 20462 89
imp 12906 20463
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
imp 12905 20477
imp 20478 89
imp 20460 20479
imp 20480 89
= 1133 1219
imp 10005 1544
imp 20482 20483
imp 20481 20484
all 20485
all 20486
all 20487
all 20488
all 20489
spec 1553 591 3158
spec 20490 584 20491
spec 20459 127 20492
spec 20426 635 20493
spec 20418 17 20494
spec 20409 5 20495
spec 20400 19625 20496
mp 20391 20497 3158
= 20392 1
subst 20183 19981 19990 20081 20079
= 20392 3377
refl 20368
law 20502
subst 20501 635 11364 11384 20503
subst 20499 20089 19990 20104 20504
subst 20499 19990 19981 20500 20505
subst 20499 19981 591 3158 20506
mp 20369 20498 20507
mp 1896 20508 3158
mp 1920 20509 3158
mp 19654 20510 20160
refl 20166
law 20512
subst 20367 20166 17 20511 20513
* 861 1
+ 12732 20515
= 20516 20180
= 1 20175
= 19981 591
imp 13117 3156
imp 13148 3274
imp 20521 89
imp 20522 89
imp 9515 20523
imp 20524 89
imp 20525 89
imp 13124 20526
imp 20527 89
imp 20528 89
all 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
imp 20534 89
all 20535
imp 20536 89
imp 20537 89
all 20538
imp 20539 89
imp 13122 20540
imp 20541 89
imp 20520 20542
imp 20543 89
imp 13201 1202
imp 13232 1290
imp 20546 89
imp 20547 89
imp 9898 20548
imp 20549 89
imp 20550 89
imp 13208 20551
imp 20552 89
imp 20553 89
all 20554
imp 20555 89
imp 20556 89
all 20557
imp 20558 89
imp 20559 89
all 20560
imp 20561 89
imp 20562 89
all 20563
imp 20564 89
imp 13206 20565
imp 20566 89
imp 20545 20567
imp 20568 89
= 19983 762
* 19696 127
= 20571 112
imp 15324 20572
imp 15116 20573
imp 15814 20574
imp 20570 20575
imp 20569 20576
imp 13294 7278
imp 13325 7326
imp 20579 89
imp 20580 89
imp 10005 20581
imp 20582 89
imp 20583 89
imp 13301 20584
imp 20585 89
imp 20586 89
all 20587
imp 20588 89
imp 20589 89
all 20590
imp 20591 89
imp 20592 89
all 20593
imp 20594 89
imp 20595 89
all 20596
imp 20597 89
imp 13299 20598
imp 20599 89
imp 20578 20600
imp 20601 89
+ 1003 591
= 20603 795
= 1639 127
imp 13991 20605
imp 7570 20606
imp 15981 20607
imp 20604 20608
imp 20602 20609
all 20610
imp 13389 7357
imp 13420 7405
imp 20613 89
imp 20614 89
imp 10776 20615
imp 20616 89
imp 20617 89
imp 13396 20618
imp 20619 89
imp 20620 89
all 20621
imp 20622 89
imp 20623 89
all 20624
imp 20625 89
imp 20626 89
all 20627
imp 20628 89
imp 20629 89
all 20630
imp 20631 89
imp 13394 20632
imp 20633 89
imp 20612 20634
imp 20635 89
+ 1143 762
= 20637 994
imp 15868 2483
imp 7790 20639
imp 1247 20640
imp 20638 20641
imp 20636 20642
all 20643
all 20644
= 10971 1576
imp 20646 89
all 20647
imp 20648 89
imp 20649 7501
= 10730 1256
imp 20651 89
all 20652
imp 20653 89
= 15342 1211
imp 15367 7576
imp 20656 89
imp 20657 89
imp 11017 20658
imp 20659 89
imp 20660 89
imp 20655 20661
imp 20662 89
imp 20663 89
all 20664
imp 20665 89
imp 20666 89
all 20667
imp 20668 89
imp 20669 89
all 20670
imp 20671 89
imp 20672 89
all 20673
imp 20674 89
imp 20654 20675
imp 20676 89
imp 20650 20677
imp 20678 89
imp 1099 3270
imp 13148 20680
imp 9515 20681
imp 13124 20682
imp 20679 20683
all 20684
all 20685
all 20686
= 11176 1257
imp 20688 89
all 20689
imp 20690 89
imp 20691 1202
= 10971 1219
imp 20693 89
all 20694
imp 20695 89
= 15418 7066
imp 11221 19900
imp 20698 89
imp 20699 89
imp 20697 20700
imp 20701 89
imp 20702 89
all 20703
imp 20704 89
imp 20705 89
all 20706
imp 20707 89
imp 20708 89
all 20709
imp 20710 89
imp 20711 89
all 20712
imp 20713 89
imp 20696 20714
imp 20715 89
imp 20692 20716
imp 20717 89
imp 13232 1543
imp 9898 20719
imp 13208 20720
imp 20718 20721
all 20722
all 20723
all 20724
all 20725
spec 20490 861 20491
spec 20726 112 20727
spec 20687 274 20728
spec 20645 17 20729
spec 20611 1073 20730
spec 20577 1 20731
mp 20544 20732 3158
mp 20519 20733 3158
mp 1896 20734 3158
mp 19680 20735 20128
mp 14582 20736 3158
refl 20169
law 20738
subst 20518 20169 17 20737 20739
subst 20517 17 20169 20740 20358
subst 20366 17 20166 20514 20741
subst 20178 20179 6537 20363 20742
* 1 2812
* 5 869
* 1 20745
* 274 584
* 112 20747
* 5 20748
* 1 20749
* 5 4134
* 1 20751
* 1 4157
* 127 274
* 5 20754
* 1 20755
* 127 20747
* 5 20757
* 1 20758
* 5 11743
* 1 20760
+ 20759 20761
+ 20756 20762
+ 20753 20763
+ 20752 20764
+ 20750 20765
+ 20746 20766
+ 20744 20767
= 1 20177
+ 20750 20752
+ 20746 20770
+ 20744 20771
+ 20764 20772
* 17 20747
* 5 20774
* 584 591
* 274 20776
* 17 20777
* 5 20778
+ 20779 14670
+ 20775 20780
+ 14667 20781
* 17 11743
* 5 20783
* 127 20776
* 17 20785
* 5 20786
* 17 4429
* 5 20788
+ 20787 20789
+ 20784 20790
+ 13022 20791
+ 20782 20792
= 20793 1
+ 20752 20763
+ 20750 20795
+ 20746 20796
+ 20744 20797
+ 20753 20798
+ 20789 20781
+ 20787 20800
+ 20784 20801
+ 13022 20802
+ 14667 20803
= 20804 1
+ 20753 20797
+ 20744 20806
+ 14667 20802
+ 13022 20808
+ 13022 1
= 20809 20810
= 20808 1
+ 20753 20796
+ 20746 20813
+ 14667 20801
+ 20784 20815
+ 20784 1
= 20816 20817
= 20815 1
+ 20753 20795
+ 20750 20820
+ 14667 20800
+ 20787 20822
+ 20787 1
= 20823 20824
+ 20789 1
+ 14667 20826
+ 14667 1
+ 20789 20828
= 20827 20829
+ 14689 8
+ 5 14691
= 20831 20832
all 20833
spec 34 20753 3158
spec 20834 20752 20835
spec 20830 20763 20836
refl 20821
law 20838
subst 20825 20820 20765 20837 20839
+ 14667 20824
+ 20787 20828
= 20841 20842
spec 20834 20750 20835
spec 20843 20795 20844
subst 20819 20821 20766 20840 20845
refl 20814
law 20847
subst 20818 20813 20766 20846 20848
+ 14667 20817
+ 20784 20828
= 20850 20851
spec 20834 20746 20835
spec 20852 20796 20853
subst 20812 20814 20767 20849 20854
refl 20807
law 20856
subst 20811 20806 20767 20855 20857
+ 14667 20810
+ 13022 20828
= 20859 20860
spec 20834 20744 20835
spec 20861 20797 20862
subst 20805 20807 20768 20858 20863
+ 20763 20772
+ 20753 20865
+ 20781 20792
+ 14667 20867
= 20868 20828
= 20867 1
+ 20752 20762
+ 20750 20871
+ 20746 20872
+ 20744 20873
+ 20756 20874
+ 20789 20780
+ 20787 20876
+ 20784 20877
+ 13022 20878
+ 20775 20879
= 20880 1
+ 20756 20873
+ 20744 20882
+ 20775 20878
+ 13022 20884
= 20885 20810
= 20884 1
+ 20756 20872
+ 20746 20888
+ 20775 20877
+ 20784 20890
= 20891 20817
= 20890 1
+ 20756 20871
+ 20750 20894
+ 20775 20876
+ 20787 20896
= 20897 20824
+ 20775 20826
+ 20775 1
+ 20789 20900
= 20899 20901
* 112 20776
* 17 20903
+ 20904 8
+ 20904 1
+ 5 20906
= 20905 20907
all 20908
spec 34 20756 3158
spec 20909 20752 20910
spec 20902 20762 20911
refl 20895
law 20913
subst 20898 20894 20795 20912 20914
+ 20775 20824
+ 20787 20900
= 20916 20917
spec 20909 20750 20910
spec 20918 20871 20919
subst 20893 20895 20796 20915 20920
refl 20889
law 20922
subst 20892 20888 20796 20921 20923
+ 20775 20817
+ 20784 20900
= 20925 20926
spec 20909 20746 20910
spec 20927 20872 20928
subst 20887 20889 20797 20924 20929
refl 20883
law 20931
subst 20886 20882 20797 20930 20932
+ 20775 20810
+ 13022 20900
= 20934 20935
spec 20909 20744 20910
spec 20936 20873 20937
subst 20881 20883 20798 20933 20938
+ 20762 20772
+ 20756 20940
+ 20780 20792
+ 20775 20942
= 20943 20900
= 20942 1
+ 20752 20761
+ 20750 20946
+ 20746 20947
+ 20744 20948
+ 20759 20949
+ 20789 14670
+ 20787 20951
+ 20784 20952
+ 13022 20953
+ 20779 20954
= 20955 1
+ 20759 20948
+ 20744 20957
+ 20779 20953
+ 13022 20959
= 20960 20810
= 20959 1
+ 20759 20947
+ 20746 20963
+ 20779 20952
+ 20784 20965
= 20966 20817
= 20965 1
+ 20759 20946
+ 20750 20969
+ 20779 20951
+ 20787 20971
= 20972 20824
+ 20779 20826
+ 20779 1
+ 20789 20975
= 20974 20976
* 591 762
* 584 20978
* 112 20979
* 17 20980
+ 20981 8
+ 20981 1
+ 5 20983
= 20982 20984
all 20985
spec 34 20759 3158
spec 20986 20752 20987
spec 20977 20761 20988
refl 20970
law 20990
subst 20973 20969 20871 20989 20991
+ 20779 20824
+ 20787 20975
= 20993 20994
spec 20986 20750 20987
spec 20995 20946 20996
subst 20968 20970 20872 20992 20997
refl 20964
law 20999
subst 20967 20963 20872 20998 21000
+ 20779 20817
+ 20784 20975
= 21002 21003
spec 20986 20746 20987
spec 21004 20947 21005
subst 20962 20964 20873 21001 21006
refl 20958
law 21008
subst 20961 20957 20873 21007 21009
+ 20779 20810
+ 13022 20975
= 21011 21012
spec 20986 20744 20987
spec 21013 20948 21014
subst 20956 20958 20874 21010 21015
+ 20761 20772
+ 20759 21017
+ 14670 20792
+ 20779 21019
= 21020 20975
= 21019 1
+ 20761 20771
+ 20744 21023
+ 14670 20791
+ 13022 21025
= 21026 20810
= 21025 1
+ 20761 20770
+ 20746 21029
+ 14670 20790
+ 20784 21031
= 21032 20817
= 21031 1
+ 20761 20752
+ 20750 21035
+ 14670 20789
+ 20787 21037
= 21038 20824
+ 14670 1
+ 1 14670
= 21040 21041
spec 15 20761 3158
spec 21042 20752 21043
refl 21036
law 21045
subst 21039 21035 20946 21044 21046
+ 14670 20824
+ 20787 21040
= 21048 21049
* 112 14677
* 17 21051
+ 21052 8
+ 21052 1
+ 5 21054
= 21053 21055
all 21056
spec 34 20761 3158
spec 21057 20750 21058
spec 21050 20752 21059
subst 21034 21036 20947 21047 21060
refl 21030
law 21062
subst 21033 21029 20947 21061 21063
+ 14670 20817
+ 20784 21040
= 21065 21066
spec 21057 20746 21058
spec 21067 20770 21068
subst 21028 21030 20948 21064 21069
refl 21024
law 21071
subst 21027 21023 20948 21070 21072
+ 14670 20810
+ 13022 21040
= 21074 21075
spec 21057 20744 21058
spec 21076 20771 21077
subst 21022 21024 20949 21073 21078
refl 21018
law 21080
subst 21021 21017 20949 21079 21081
+ 20780 1
+ 20779 21040
= 21083 21084
+ 20981 5
+ 21086 1
= 21087 20982
all 21088
spec 23 20759 3158
spec 21089 20761 21090
spec 21085 20772 21091
subst 20945 21018 20950 21082 21092
subst 20945 20950 20874 21016 21093
refl 20941
law 21095
subst 20944 20940 20874 21094 21096
+ 20781 1
+ 20775 21083
= 21098 21099
+ 20904 5
+ 21101 1
= 21102 20905
all 21103
spec 23 20756 3158
spec 21104 20762 21105
spec 21100 20772 21106
subst 20870 20941 20875 21097 21107
subst 20870 20875 20798 20939 21108
refl 20866
law 21110
subst 20869 20865 20798 21109 21111
+ 20782 1
+ 14667 21098
= 21113 21114
+ 14689 5
+ 21116 1
= 21117 20831
all 21118
spec 23 20753 3158
spec 21119 20763 21120
spec 21115 20772 21121
subst 20794 20866 20799 21112 21122
subst 20794 20799 20768 20864 21123
+ 20764 20170
+ 20782 20176
= 21126 21113
= 20176 1
+ 20744 20752
* 11364 21129
+ 13022 20789
* 13567 21131
= 21132 1
+ 20746 20750
+ 21129 21134
+ 20784 20787
+ 21131 21136
= 21137 1
+ 20752 21134
+ 20744 21139
+ 20789 21136
+ 13022 21141
= 21142 20810
= 21141 1
+ 20752 20750
+ 20746 21145
+ 20789 20787
+ 20784 21147
= 21148 20817
+ 1 20789
= 20826 21150
spec 15 20752 3158
spec 21151 20750 21152
refl 21146
law 21154
subst 21149 21145 20770 21153 21155
+ 20789 20817
+ 20784 20826
= 21157 21158
* 112 4471
* 17 21160
+ 21161 8
+ 21161 1
+ 5 21163
= 21162 21164
all 21165
spec 34 20752 3158
spec 21166 20746 21167
spec 21159 20750 21168
subst 21144 21146 20771 21156 21169
refl 21140
law 21171
subst 21143 21139 20771 21170 21172
+ 21131 1
+ 13022 20826
= 21174 21175
* 17 869
+ 21177 5
+ 21178 1
+ 21177 8
= 21179 21180
all 21181
spec 23 20744 3158
spec 21182 20752 21183
spec 21176 21134 21184
subst 21138 21140 20772 21173 21185
* 51 21129
* 274 21129
+ 21187 21188
* 51 21131
* 584 21131
+ 21190 21191
= 21192 1
+ 21129 21188
+ 21131 21191
= 21195 21174
= 21191 1
* 274 20744
* 274 20752
+ 21198 21199
* 584 13022
* 584 20789
+ 21201 21202
= 21203 1
+ 20746 21199
+ 20784 21202
= 21206 20817
= 21202 1
* 274 20751
* 1 21209
* 584 20788
* 5 21211
= 21212 59
= 21211 1
* 274 4134
* 5 21215
* 584 4429
* 17 21217
= 21218 70
= 21217 1
* 869 584
* 11743 1
* 127 13699
= 21222 21223
spec 5787 274 5788
spec 21224 584 21225
* 3055 584
* 5683 591
= 21228 5661
spec 14716 112 14717
refl 21227
law 21231
subst 21229 3055 869 21230 21232
= 1 21228
* 5683 1
* 584 4895
= 21235 21236
spec 14729 112 14730
spec 21237 584 21238
subst 21234 21227 21215 21239 21232
subst 21220 21227 21221 21233 21240
subst 21220 21221 20748 21226 21241
refl 21216
law 21243
subst 21219 21215 20748 21242 21244
* 275 4134
spec 14740 4134 14741
* 5783 4134
* 11426 4429
* 1 4429
= 21249 21250
refl 21248
law 21252
subst 21251 5783 275 14747 21253
= 1 21249
spec 14754 4134 14755
subst 21255 21248 21209 21256 21253
subst 21214 21248 21246 21254 21257
subst 21214 21246 21216 21247 21258
subst 21214 21216 20749 21245 21259
refl 21210
law 21261
subst 21213 21209 20749 21260 21262
* 4414 20751
* 2406 1
* 5 13699
= 21265 21266
spec 85 274 5768
spec 21267 20751 21268
* 4413 20751
* 4278 20788
* 1 20788
= 21271 21272
spec 14716 1 14717
refl 21270
law 21275
subst 21273 4413 4414 21274 21276
= 1 21271
spec 14729 1 14730
spec 13087 20751 21279
subst 21278 21270 21199 21280 21276
subst 21208 21270 21264 21277 21281
subst 21208 21264 21210 21269 21282
subst 21208 21210 20750 21263 21283
refl 21205
law 21285
subst 21207 21199 20750 21284 21286
+ 1 21202
= 21203 21288
= 21201 1
* 274 2812
* 1 21291
* 584 6307
* 5 21293
= 21294 59
= 21293 1
* 5 3055
* 17 5683
= 21298 70
refl 21297
law 21300
subst 21299 3055 869 21230 21301
* 275 112
spec 14740 112 14741
* 5783 112
* 11426 127
= 21306 5772
refl 21305
law 21308
subst 21307 5783 275 14747 21309
= 1 21306
spec 14754 112 14755
subst 21311 21305 21291 21312 21309
subst 21296 21305 21303 21310 21313
subst 21296 21303 21297 21304 21314
subst 21296 21297 20745 21302 21315
refl 21292
law 21317
subst 21295 21291 20745 21316 21318
* 4414 2812
spec 21267 2812 21268
* 4413 2812
* 4278 6307
* 1 6307
= 21323 21324
refl 21322
law 21326
subst 21325 4413 4414 21274 21327
= 1 21323
spec 13087 2812 21279
subst 21329 21322 21198 21330 21327
subst 21290 21322 21320 21328 21331
subst 21290 21320 21292 21321 21332
subst 21290 21292 20746 21319 21333
refl 21200
law 21335
subst 21289 21198 20746 21334 21336
subst 21204 21205 21134 21287 21337
* 584 20810
+ 21201 13699
= 21339 21340
spec 14888 20744 14889
spec 21341 20752 21342
subst 21197 21200 21134 21338 21343
refl 21194
law 21345
subst 21196 21188 21134 21344 21346
+ 1 21191
= 21192 21348
= 21190 1
* 51 20744
* 51 20752
+ 21351 21352
* 51 13022
* 51 20789
+ 21354 21355
= 21356 1
+ 20744 21352
+ 13022 21355
= 21359 20810
spec 56 20752 3158
refl 21358
law 21362
subst 21360 21352 20752 21361 21363
+ 1 21355
= 21356 21365
spec 56 20744 3158
refl 21353
law 21368
subst 21366 21351 20744 21367 21369
subst 21357 21358 21129 21364 21370
* 51 20810
+ 21354 55
= 21372 21373
* 51 8
+ 240 55
= 21375 21376
all 21377
spec 74 51 3158
spec 21378 20744 21379
spec 21374 20752 21380
subst 21350 21353 21129 21371 21381
refl 21189
law 21383
subst 21349 21187 21129 21382 21384
subst 21193 21194 21135 21347 21385
spec 20343 21129 20344
subst 21133 21189 21135 21386 21387
subst 21133 21135 20772 21186 21388
* 11364 20169
* 13567 20175
= 21391 20341
= 20175 1
* 1 2406
+ 64 21394
* 21395 112
* 14925 127
= 21397 1
* 64 112
* 21394 112
+ 21399 21400
* 14695 127
+ 13025 21402
= 21403 1
+ 20744 21400
+ 13022 21402
= 21406 20810
= 21402 1
* 2406 112
* 1 21409
* 14694 127
* 5 21411
= 21412 59
= 21411 1
* 5 4240
* 17 4944
= 21416 70
spec 11559 112 11560
refl 21415
law 21419
subst 21417 4240 4134 21418 21420
spec 16492 112 16493
subst 21414 21415 20751 21421 21422
refl 21410
law 21424
subst 21413 21409 20751 21423 21425
* 14695 1
* 5 16490
= 21427 21428
spec 85 2406 5768
spec 21429 112 21430
subst 21408 21410 20752 21426 21431
refl 21405
law 21433
subst 21407 21400 20752 21432 21434
+ 1 21402
= 21403 21436
* 10361 1
* 5 70
= 21438 21439
spec 85 5 5768
spec 21440 112 21441
refl 21401
law 21443
subst 21437 21399 20744 21442 21444
subst 21404 21405 21129 21435 21445
* 14925 1
+ 21438 21427
= 21447 21448
+ 10371 5
* 21450 1
+ 13026 59
= 21451 21452
all 21453
spec 80 64 3158
spec 21454 21394 21455
spec 21449 112 21456
subst 21398 21401 21129 21446 21457
= 20175 5772
= 14662 1
+ 5 2406
* 21461 1
= 14996 1
+ 59 21265
= 15001 1
+ 64 21265
= 15005 10362
= 15000 1
* 5 5641
= 15009 1
* 64 584
spec 21440 584 21441
= 15014 5661
= 70 6481
spec 66 5 3158
spec 21474 1 21475
refl 2482
law 21477
subst 21473 59 64 21476 21478
= 1 15014
spec 13032 1 13033
spec 84 584 21481
subst 21480 2482 21469 21482 21478
subst 21470 2482 21471 21479 21483
subst 21470 21471 21394 21472 21484
= 15025 70
refl 21266
law 21487
subst 21486 13699 5641 13703 21488
spec 16492 1 16493
subst 21468 21266 21469 21489 21490
subst 21468 21469 21394 21485 21491
refl 21466
law 21493
subst 21467 21265 21394 21492 21494
+ 1 15000
= 15001 21496
refl 21464
law 21498
subst 21497 59 64 21476 21499
subst 21465 21466 21395 21495 21500
* 14995 1
+ 70 16490
= 21502 21503
spec 14410 2406 14411
spec 21504 1 21505
subst 21463 21464 21395 21501 21506
= 14662 64
= 6537 1
* 13567 5
= 15051 1
+ 240 4278
= 15054 1
+ 5 4278
= 15057 25
refl 21514
law 21516
subst 21515 4278 2406 16499 21517
+ 1 14767
= 15054 21519
refl 21512
law 21521
subst 21520 240 5 4219 21522
subst 21513 21514 21461 21518 21523
spec 13757 5 13758
subst 21511 21512 21461 21524 21525
= 6537 6481
refl 1073
law 21528
subst 21527 861 13567 13588 21529
subst 21509 21510 21461 21526 21530
refl 20168
law 21532
subst 21508 1073 21461 21531 21533
subst 21460 21462 21395 21507 21534
subst 21459 20168 21395 21535 20739
subst 21393 21396 21129 21458 21536
refl 21390
law 21538
subst 21392 20169 21129 21537 21539
* 1 20175
= 20176 21541
refl 20170
law 21543
subst 21542 635 11364 11384 21544
subst 21128 21390 21130 21540 21545
subst 21128 21130 20772 21389 21546
refl 21125
law 21548
subst 21127 20170 20772 21547 21549
+ 1 20176
= 20177 21551
= 20174 1
+ 20753 20756
* 13567 21554
+ 14667 20775
* 13659 21556
= 21557 1
+ 21554 20762
+ 21556 1
+ 14667 20900
= 21560 21561
spec 21119 20756 21120
spec 21562 20762 21563
* 51 21554
* 584 21554
+ 21565 21566
* 51 21556
* 591 21556
+ 21568 21569
= 21570 1
+ 21554 21566
+ 21556 21569
= 21573 21560
= 21569 1
+ 20761 20759
spec 21042 20759 21043
* 584 20753
* 584 20756
+ 21578 21579
* 591 14667
* 591 20775
+ 21581 21582
= 21583 1
+ 20761 21579
+ 14670 21582
= 21586 21040
= 21582 1
* 584 20755
* 1 21589
* 591 20774
* 5 21591
= 21592 59
= 21591 1
* 584 20754
* 5 21595
* 591 20747
* 17 21597
= 21598 70
= 21597 1
* 584 274
* 127 21601
* 591 584
* 274 21603
= 21604 4413
spec 11559 274 11560
refl 21602
law 21607
subst 21605 21601 20747 21606 21608
* 11743 274
* 14668 1
* 274 11558
= 21611 21612
spec 13088 584 13089
spec 21613 274 21614
* 5683 274
* 6420 584
= 21617 5641
spec 11559 127 11560
refl 21616
law 21620
subst 21618 5683 11743 21619 21621
= 1 21617
* 6420 1
* 591 4413
= 21624 21625
spec 16479 127 16480
spec 21626 274 21627
subst 21623 21616 21595 21628 21621
subst 21600 21616 21610 21622 21629
subst 21600 21610 21602 21615 21630
subst 21600 21602 20757 21609 21631
refl 21596
law 21633
subst 21599 21595 20757 21632 21634
* 2406 20754
spec 16492 20754 16493
* 4278 20754
* 14767 20747
* 1 20747
= 21639 21640
refl 21638
law 21642
subst 21641 4278 2406 16499 21643
= 1 21639
spec 16506 20754 16507
subst 21645 21638 21589 21646 21643
subst 21594 21638 21636 21644 21647
subst 21594 21636 21596 21637 21648
subst 21594 21596 20758 21635 21649
refl 21590
law 21651
subst 21593 21589 20758 21650 21652
* 5641 20755
* 830 1
* 5 11558
= 21655 21656
spec 85 584 5768
spec 21657 20755 21658
* 13699 20755
* 4290 20774
* 1 20774
= 21661 21662
refl 21660
law 21664
subst 21663 13699 5641 13703 21665
= 1 21661
spec 16479 1 16480
spec 14728 20755 21668
subst 21667 21660 21579 21669 21665
subst 21588 21660 21654 21666 21670
subst 21588 21654 21590 21659 21671
subst 21588 21590 20759 21653 21672
refl 21585
law 21674
subst 21587 21579 20759 21673 21675
+ 1 21582
= 21583 21677
= 21581 1
* 584 4157
* 1 21680
* 591 4124
* 5 21682
= 21683 59
= 21682 1
* 5 5683
= 14947 70
refl 21686
law 21688
subst 21687 5683 11743 21619 21689
* 2406 127
spec 16492 127 16493
* 4278 127
* 14767 274
= 21694 4414
refl 21693
law 21696
subst 21695 4278 2406 16499 21697
= 1 21694
spec 16506 127 16507
subst 21699 21693 21680 21700 21697
subst 21685 21693 21691 21698 21701
subst 21685 21691 21686 21692 21702
subst 21685 21686 20760 21690 21703
refl 21681
law 21705
subst 21684 21680 20760 21704 21706
* 5641 4157
spec 21657 4157 21658
* 13699 4157
* 4290 4124
* 1 4124
= 21711 21712
refl 21710
law 21714
subst 21713 13699 5641 13703 21715
= 1 21711
spec 14728 4157 21668
subst 21717 21710 21578 21718 21715
subst 21679 21710 21708 21716 21719
subst 21679 21708 21681 21709 21720
subst 21679 21681 20761 21707 21721
refl 21580
law 21723
subst 21678 21578 20761 21722 21724
subst 21584 21585 21576 21676 21725
* 591 20828
+ 21581 11558
= 21727 21728
* 762 8
+ 11433 14771
= 21730 21731
all 21732
spec 74 584 3158
spec 21733 20753 21734
spec 21729 20756 21735
subst 21575 21580 21576 21726 21736
subst 21575 21576 20762 21577 21737
refl 21572
law 21739
subst 21574 21566 20762 21738 21740
+ 1 21569
= 21570 21742
= 21568 1
* 51 20753
* 51 20756
+ 21745 21746
* 51 14667
* 51 20775
+ 21748 21749
= 21750 1
+ 20753 21746
+ 14667 21749
= 21753 20828
spec 56 20756 3158
refl 21752
law 21756
subst 21754 21746 20756 21755 21757
+ 1 21749
= 21750 21759
spec 56 20753 3158
refl 21747
law 21762
subst 21760 21745 20753 21761 21763
subst 21751 21752 21554 21758 21764
* 51 20828
+ 21748 55
= 21766 21767
spec 21378 20753 21379
spec 21768 20756 21769
subst 21744 21747 21554 21765 21770
refl 21567
law 21772
subst 21743 21565 21554 21771 21773
subst 21571 21572 21559 21741 21774
spec 13757 21554 13758
subst 21558 21567 21559 21775 21776
subst 21558 21559 20764 21564 21777
* 13567 20166
* 13659 20173
= 21780 13755
= 20173 1
* 1 275
+ 64 21783
* 21784 127
+ 10361 16280
* 21786 274
= 21787 1
* 64 127
* 21783 127
+ 21789 21790
* 16280 274
+ 14930 21792
= 21793 1
+ 20753 21790
+ 14667 21792
= 21796 20828
= 21792 1
* 275 127
* 1 21799
* 11556 274
* 5 21801
= 21802 59
= 21801 1
* 5 12741
* 17 21601
= 21806 70
spec 14716 127 14717
refl 21805
law 21809
subst 21807 12741 20754 21808 21810
spec 14740 127 14741
subst 21804 21805 20755 21811 21812
refl 21800
law 21814
subst 21803 21799 20755 21813 21815
* 16280 1
* 5 13690
= 21817 21818
spec 85 275 5768
spec 21819 127 21820
subst 21798 21800 20756 21816 21821
refl 21795
law 21823
subst 21797 21790 20756 21822 21824
+ 1 21792
= 21793 21826
spec 21440 127 21441
refl 21791
law 21829
subst 21827 21789 20753 21828 21830
subst 21794 21795 21554 21825 21831
* 21786 1
+ 21438 21817
= 21833 21834
spec 21454 21783 21455
spec 21835 127 21836
subst 21788 21791 21554 21832 21837
= 20173 4414
= 20172 1
+ 1 4414
* 5 21841
* 17 21461
= 21843 1
* 5 4414
+ 59 21845
* 17 2406
+ 69 21847
= 21848 1
+ 64 21845
+ 10361 21847
= 21851 10362
= 21847 1
* 64 274
spec 21440 274 21441
= 14653 5641
refl 1639
law 21857
subst 21856 59 64 21476 21858
= 1 14653
spec 84 274 21481
subst 21860 1639 21845 21861 21858
subst 21853 1639 21854 21859 21862
subst 21853 21854 21783 21855 21863
refl 21850
law 21865
subst 21852 21845 21783 21864 21866
+ 1 21847
= 21848 21868
refl 21846
law 21870
subst 21869 59 64 21476 21871
subst 21849 21850 21784 21867 21872
spec 14395 1 14396
spec 72 4414 21874
subst 21844 21846 21784 21873 21875
= 20172 70
= 1073 1
* 11364 1
= 21510 1
+ 55 4413
= 21512 1
+ 1 4413
= 21514 8
refl 21883
law 21885
subst 21884 4413 4414 21274 21886
+ 1 4278
= 21512 21888
spec 56 1 3158
refl 21881
law 21891
subst 21889 55 1 21890 21892
subst 21882 21883 21841 21887 21893
spec 20343 1 20344
subst 21880 21881 21841 21894 21895
= 1073 64
refl 19625
law 21898
subst 21897 635 11364 11384 21899
subst 21878 21879 21841 21896 21900
refl 20165
law 21902
subst 21877 19625 21841 21901 21903
subst 21840 21842 21784 21876 21904
subst 21839 20165 21784 21905 20513
subst 21782 21785 21554 21838 21906
refl 21779
law 21908
subst 21781 20166 21554 21907 21909
* 1 20173
= 20174 21911
refl 20167
law 21913
subst 21912 861 13567 13588 21914
subst 21553 21779 21555 21910 21915
subst 21553 21555 20764 21778 21916
refl 20171
law 21918
subst 21552 20167 20764 21917 21919
subst 20178 21125 20773 21550 21920
subst 20178 20773 20768 21124 21921
subst 20769 20171 20768 21922 21919
* 5 20747
* 1 21924
+ 21925 21394
+ 21783 21926
+ 64 21927
+ 112 127
* 21928 21929
* 17 20776
* 5 21931
+ 21932 14695
+ 16280 21933
+ 10361 21934
+ 127 274
* 21935 21936
= 21937 1
+ 20744 20753
+ 21939 20797
+ 13022 14667
+ 21941 20802
= 21942 1
+ 21941 1
= 21944 20860
spec 21182 20753 21183
spec 21945 20797 21946
subst 21943 20807 20768 20858 21947
* 64 21929
* 21927 21929
+ 21949 21950
* 10361 21936
* 21934 21936
+ 21952 21953
= 21954 1
+ 21939 21950
+ 21941 21953
= 21957 21944
= 21953 1
+ 20746 20756
+ 21960 20872
+ 20784 20775
+ 21962 20877
= 21963 1
+ 21962 1
= 21965 20926
* 112 14668
* 17 21967
+ 21968 5
+ 21969 1
+ 21968 8
= 21970 21971
all 21972
spec 23 20746 3158
spec 21973 20756 21974
spec 21966 20872 21975
subst 21964 20889 20797 20924 21976
* 21783 21929
* 21926 21929
+ 21978 21979
* 16280 21936
* 21933 21936
+ 21981 21982
= 21983 1
+ 21960 21979
+ 21962 21982
= 21986 21965
= 21982 1
+ 20750 20759
+ 21989 20946
+ 20787 20779
+ 21991 20951
= 21992 1
+ 21991 1
= 21994 20994
* 274 20978
* 112 21996
* 17 21997
+ 21998 5
+ 21999 1
+ 21998 8
= 22000 22001
all 22002
spec 23 20750 3158
spec 22003 20759 22004
spec 21995 20946 22005
subst 21993 20970 20872 20992 22006
* 21925 21929
* 21394 21929
+ 22008 22009
* 21932 21936
* 14695 21936
+ 22011 22012
= 22013 1
+ 21989 22009
+ 21991 22012
= 22016 21994
= 22012 1
* 21394 127
+ 21400 22019
+ 21402 14931
= 22021 1
+ 20752 22019
+ 20789 14931
= 22024 20826
= 14931 1
* 1 21691
= 14942 59
= 14941 1
subst 22029 21686 20760 21690 21692
refl 22027
law 22031
subst 22028 21691 20760 22030 22032
spec 21429 127 21430
subst 22026 22027 20761 22033 22034
refl 22023
law 22036
subst 22025 22019 20761 22035 22037
+ 1 14931
= 22021 22039
refl 22020
law 22041
subst 22040 21400 20752 21432 22042
subst 22022 22023 20946 22038 22043
* 14695 128
+ 21402 21427
= 22045 22046
* 14697 8
* 14697 5
+ 22049 14964
= 22048 22050
all 22051
spec 74 21394 3158
spec 22052 112 22053
spec 22047 127 22054
subst 22018 22020 20946 22044 22055
refl 22015
law 22057
subst 22017 22009 20946 22056 22058
+ 1 22012
= 22013 22060
= 22011 1
* 21925 112
* 21925 127
+ 22063 22064
* 21932 127
* 21932 274
+ 22066 22067
= 22068 1
+ 20750 22064
+ 20787 22067
= 22071 20824
= 22067 1
* 21924 127
* 1 22074
* 21931 274
* 5 22076
= 22077 59
= 22076 1
* 20747 127
* 5 22080
* 20776 274
* 17 22082
= 22083 70
= 22082 1
* 274 11743
* 584 14668
= 22087 1
* 20754 584
* 20747 1
* 274 13699
= 22090 22091
spec 13088 274 13089
spec 22092 584 22093
* 12741 584
* 21601 591
= 22096 5661
refl 22095
law 22098
subst 22097 12741 20754 21808 22099
= 1 22096
* 21601 1
* 584 4413
= 22102 22103
spec 14729 127 14730
spec 22104 584 22105
subst 22101 22095 22086 22106 22099
subst 22088 22095 22089 22100 22107
subst 22088 22089 20757 22094 22108
* 274 5683
* 584 6420
= 22111 13699
refl 22110
law 22113
subst 22112 5683 11743 21619 22114
* 20776 1
* 584 11558
= 22116 22117
spec 14729 584 14730
spec 22118 127 22119
subst 22085 22110 22086 22115 22120
subst 22085 22086 20757 22109 22121
refl 22081
law 22123
subst 22084 22080 20757 22122 22124
* 21931 1
* 17 22116
= 22126 22127
spec 13032 20747 13033
spec 22128 127 22129
subst 22079 22081 20758 22125 22130
refl 22075
law 22132
subst 22078 22074 20758 22131 22133
* 21932 1
* 5 22126
= 22135 22136
spec 85 21924 5768
spec 22137 127 22138
subst 22073 22075 20759 22134 22139
refl 22070
law 22141
subst 22072 22064 20759 22140 22142
+ 1 22067
= 22068 22144
= 22066 1
* 21924 112
* 1 22147
* 21931 127
* 5 22149
= 22150 59
= 22149 1
* 20747 112
* 5 22153
* 20776 127
* 17 22155
= 22156 70
= 22155 1
* 274 4240
* 584 4944
= 22160 13699
refl 22159
law 22162
subst 22161 4240 4134 21418 22163
spec 22118 112 22119
subst 22158 22159 21215 22164 22165
subst 22158 21215 20748 21242 22166
refl 22154
law 22168
subst 22157 22153 20748 22167 22169
spec 22128 112 22129
subst 22152 22154 20749 22170 22171
refl 22148
law 22173
subst 22151 22147 20749 22172 22174
spec 22137 112 22138
subst 22146 22148 20750 22175 22176
refl 22065
law 22178
subst 22145 22063 20750 22177 22179
subst 22069 22070 21989 22143 22180
* 21932 128
+ 22066 22135
= 22182 22183
* 112 20978
* 17 22185
* 22186 8
* 22186 5
* 22186 1
+ 22188 22189
= 22187 22190
all 22191
spec 74 21925 3158
spec 22192 112 22193
spec 22184 127 22194
subst 22062 22065 21989 22181 22195
refl 22010
law 22197
subst 22061 22008 21989 22196 22198
subst 22014 22015 21990 22059 22199
* 21933 1
+ 22135 21427
= 22201 22202
+ 22186 5
* 22204 1
+ 22189 59
= 22205 22206
all 22207
spec 80 21925 3158
spec 22208 21394 22209
spec 22203 21929 22210
subst 21988 22010 21990 22200 22211
subst 21988 21990 20872 22007 22212
refl 21985
law 22214
subst 21987 21979 20872 22213 22215
+ 1 21982
= 21983 22217
= 21981 1
* 21783 112
+ 22220 21790
* 16280 127
+ 22222 21792
= 22223 1
+ 20746 21790
+ 20784 21792
= 22226 20817
refl 22225
law 22228
subst 22227 21790 20756 21822 22229
= 22223 21826
= 22222 1
* 1 21303
* 11556 127
* 5 22234
= 22235 59
= 22234 1
subst 22237 21297 20745 21302 21304
refl 22233
law 22239
subst 22236 21303 20745 22238 22240
spec 21819 112 21820
subst 22232 22233 20746 22241 22242
refl 22221
law 22244
subst 22231 22220 20746 22243 22245
subst 22224 22225 21960 22230 22246
* 16280 128
+ 22222 21817
= 22248 22249
* 16287 8
* 16287 5
* 16287 1
+ 22252 22253
= 22251 22254
all 22255
spec 74 21783 3158
spec 22256 112 22257
spec 22250 127 22258
subst 22219 22221 21960 22247 22259
refl 21980
law 22261
subst 22218 21978 21960 22260 22262
subst 21984 21985 21961 22216 22263
* 21934 1
+ 21817 22201
= 22265 22266
+ 16287 5
* 22268 1
+ 22253 59
= 22269 22270
all 22271
spec 80 21783 3158
spec 22272 21926 22273
spec 22267 21929 22274
subst 21959 21980 21961 22264 22275
subst 21959 21961 20797 21977 22276
refl 21956
law 22278
subst 21958 21950 20797 22277 22279
+ 1 21953
= 21954 22281
= 21952 1
+ 21399 21789
+ 13025 14930
= 22285 1
+ 20744 21789
+ 13022 14930
= 22288 20810
refl 22287
law 22290
subst 22289 21789 20753 21828 22291
+ 1 14930
= 22285 22293
refl 22284
law 22295
subst 22294 21399 20744 21442 22296
subst 22286 22287 21939 22292 22297
* 10361 128
+ 13025 21438
= 22299 22300
* 10371 8
* 10371 5
+ 22303 13026
= 22302 22304
all 22305
spec 74 64 3158
spec 22306 112 22307
spec 22301 127 22308
subst 22283 22284 21939 22298 22309
refl 21951
law 22311
subst 22282 21949 21939 22310 22312
subst 21955 21956 21940 22280 22313
* 21935 1
+ 21438 22265
= 22315 22316
spec 21454 21927 21455
spec 22317 21929 22318
subst 21938 21951 21940 22314 22319
subst 21938 21940 20768 21948 22320
* 21928 992
* 21935 1786
= 22323 22315
spec 5846 112 5847
refl 22322
law 22326
subst 22324 992 21929 22325 22327
* 1 1786
= 20163 22329
= 20162 1
* 21461 21841
* 14995 21461
= 22333 1
+ 21784 21926
+ 21786 1
+ 16280 1
+ 10361 22337
= 22336 22338
+ 21450 1
+ 10371 8
= 22340 22341
all 22342
spec 23 64 3158
spec 22343 21783 22344
spec 22339 21926 22345
* 2406 21841
+ 21842 22347
* 14694 21461
+ 21843 22349
= 22350 1
+ 21784 22347
+ 21786 22349
= 22353 22336
= 22349 1
+ 21394 21925
+ 14695 1
+ 1 14695
= 22357 22358
spec 15 21394 3158
spec 22359 21925 22360
* 2406 4414
+ 21265 22362
* 14694 2406
+ 15000 22364
= 22365 1
+ 21394 22362
+ 14695 22364
= 22368 22357
= 22364 1
* 5 21640
* 5 20776
* 17 22372
= 22373 1
* 64 20747
spec 21440 20747 21441
* 59 20747
* 69 20776
* 1 20776
= 22378 22379
refl 22377
law 22381
subst 22380 59 64 21476 22382
= 1 22378
spec 84 20747 21481
subst 22384 22377 22371 22385 22382
subst 22374 22377 22375 22383 22386
subst 22374 22375 21925 22376 22387
* 584 4414
* 5 22389
* 591 2406
* 17 22391
= 22392 70
= 22391 1
* 1 21601
* 5 21603
= 22396 59
refl 22395
law 22398
subst 22397 21601 20747 21606 22399
* 5641 274
spec 21657 274 21658
* 13699 274
* 4290 584
= 22404 5641
refl 22403
law 22406
subst 22405 13699 5641 13703 22407
= 1 22404
spec 14728 274 21668
subst 22409 22403 22389 22410 22407
subst 22394 22403 22401 22408 22411
subst 22394 22401 22395 22402 22412
subst 22394 22395 21640 22400 22413
refl 22390
law 22415
subst 22393 22389 21640 22414 22416
spec 16492 4414 16493
subst 22370 22390 22371 22417 22418
subst 22370 22371 21925 22388 22419
refl 22367
law 22421
subst 22369 22362 21925 22420 22422
+ 1 22364
= 22365 22424
refl 22363
law 22426
subst 22425 21265 21394 21492 22427
subst 22366 22367 22356 22423 22428
* 14694 8
+ 15000 16490
= 22430 22431
* 4690 8
* 4690 5
+ 22434 14955
= 22433 22435
all 22436
spec 74 2406 3158
spec 22437 1 22438
spec 22432 4414 22439
subst 22355 22363 22356 22429 22440
subst 22355 22356 21926 22361 22441
refl 22352
law 22443
subst 22354 22347 21926 22442 22444
+ 1 22349
= 22350 22446
refl 22348
law 22448
subst 22447 21842 21784 21876 22449
subst 22351 22352 22335 22445 22450
spec 21504 21841 21505
subst 22334 22348 22335 22451 22452
subst 22334 22335 21928 22346 22453
* 21461 19625
* 14995 1073
= 22456 21502
refl 22455
law 22458
subst 22457 19625 21841 21901 22459
* 1 1073
= 20162 22461
refl 19626
law 22463
subst 22462 1073 21461 21531 22464
subst 22331 22455 22332 22460 22465
subst 22331 22332 21928 22454 22466
refl 19627
law 22468
subst 22330 19626 21928 22467 22469
subst 20164 22322 21930 22328 22470
subst 20164 21930 20768 22321 22471
subst 20164 20768 20171 21923 22472
subst 20164 20171 6537 20743 22473
mp 19628 20161 22474
mp 19624 3158 22475
intro 22476
gen 22477
mp 14584 14585 22478
intro 22479
dne 22480
mp 19592 3158 22481
intro 22482
gen 22483
mp 14584 14585 22484
intro 22485
dne 22486
mp 19559 3158 22487
intro 22488
gen 22489
mp 14584 14585 22490
intro 22491
dne 22492
intro 22493
intro 22494
intro 22495
gen 22496
gen 22497
gen 22498
gen 22499
gen 22500
mp 1824 19534 22501
intro 22502
mp 1311 3158 3158
intro 22504
intro 22505
mp 1313 3158 22506
intro 22507
dne 22508
spec 1206 112 3158
mp 1134 22510 3158
intro 22511
mp 1208 22509 22512
= 19180 112
= 19181 127
* 5456 591
= 22516 274
* 12741 762
= 22518 584
* 21601 795
= 22520 1
= 1 591
= 9852 1222
imp 22523 89
all 22524
imp 22525 89
+ 1227 795
= 17 22527
imp 22528 89
all 22529
imp 22530 89
imp 22531 89
imp 22526 22532
imp 22533 89
imp 22534 89
imp 1218 22535
imp 22536 89
imp 22537 89
imp 254 22538
imp 22539 89
imp 22540 89
all 22541
imp 22542 89
imp 22543 89
all 22544
imp 22545 89
= 9961 9490
imp 22547 89
all 22548
imp 22549 89
+ 9495 994
= 17 22551
imp 22552 89
all 22553
imp 22554 89
imp 22555 89
imp 22550 22556
imp 22557 89
imp 22558 89
imp 9488 22559
imp 22560 89
imp 22561 89
imp 254 22562
imp 22563 89
imp 22564 89
all 22565
imp 22566 89
imp 22567 89
all 22568
imp 22569 89
= 737 9490
imp 22571 89
all 22572
imp 22573 89
+ 9495 112
= 17 22575
imp 22576 89
all 22577
imp 22578 89
imp 22579 89
imp 22574 22580
imp 22581 89
imp 22582 89
imp 9488 22583
imp 22584 89
imp 22585 89
imp 254 22586
imp 22587 89
imp 22588 89
all 22589
imp 22590 89
imp 22591 89
all 22592
imp 22593 89
= 591 1
imp 22594 22595
imp 22570 22596
= 737 9873
imp 22598 89
all 22599
imp 22600 89
+ 9878 112
= 17 22602
imp 22603 89
all 22604
imp 22605 89
imp 22606 89
imp 22601 22607
imp 22608 89
imp 22609 89
imp 9871 22610
imp 22611 89
imp 22612 89
imp 254 22613
imp 22614 89
imp 22615 89
all 22616
imp 22617 89
imp 22618 89
all 22619
imp 22620 89
imp 22621 104
imp 10690 22622
all 22623
spec 1541 994 3158
spec 22624 584 22625
spec 22597 17 22626
mp 22546 22627 3158
mp 1247 22628 3158
refl 584
law 22630
subst 22522 584 17 22629 22631
* 4414 795
= 22633 112
= 9471 1259
imp 22635 89
all 22636
imp 22637 89
+ 1264 762
= 17 22639
imp 22640 89
all 22641
imp 22642 89
imp 22643 89
imp 22638 22644
imp 22645 89
imp 22646 89
imp 1255 22647
imp 22648 89
imp 22649 89
imp 254 22650
imp 22651 89
imp 22652 89
all 22653
imp 22654 89
imp 22655 89
all 22656
imp 22657 89
imp 1218 8389
imp 22659 89
imp 22660 89
imp 254 22661
imp 22662 89
imp 22663 89
all 22664
imp 22665 89
imp 22666 89
all 22667
imp 22668 89
imp 22669 12730
imp 22546 22670
imp 22594 104
imp 9922 22672
all 22673
spec 1541 795 3158
spec 22674 274 22675
spec 22671 5 22676
mp 22658 22677 3158
mp 1284 22678 3158
subst 3691 274 5 22679 3693
* 70 795
= 22681 112
= 1197 1613
imp 22683 89
all 22684
imp 22685 89
+ 1618 591
= 17 22687
imp 22688 89
all 22689
imp 22690 89
imp 22691 89
imp 22686 22692
imp 22693 89
imp 22694 89
imp 1610 22695
imp 22696 89
imp 22697 89
imp 254 22698
imp 22699 89
imp 22700 89
all 22701
imp 22702 89
imp 22703 89
all 22704
imp 22705 89
= 9471 1578
imp 22707 89
all 22708
imp 22709 89
+ 1583 762
= 17 22711
imp 22712 89
all 22713
imp 22714 89
imp 22715 89
imp 22710 22716
imp 22717 89
imp 22718 89
imp 1575 22719
imp 22720 89
imp 22721 89
imp 254 22722
imp 22723 89
imp 22724 89
all 22725
imp 22726 89
imp 22727 89
all 22728
imp 22729 89
imp 15868 10398
imp 22730 22731
imp 15825 104
imp 1284 22733
all 22734
spec 1541 591 3158
spec 22735 127 22736
spec 22732 1 22737
mp 22706 22738 3158
imp 13954 4087
imp 22740 89
imp 22741 89
imp 254 22742
imp 22743 89
imp 22744 89
all 22745
imp 22746 89
imp 22747 89
all 22748
imp 22749 89
= 1209 5951
= 6484 14895
= 127 762
imp 22752 22753
= 5845 13
= 274 5
imp 22755 22756
all 22757
spec 46 112 3158
spec 22758 591 22759
spec 22754 795 22760
= 5168 1
= 1 5988
refl 5951
law 22764
subst 22763 5951 994 3158 22765
subst 22762 994 5951 22766 3158
mp 22751 22761 22767
subst 22750 112 591 22768 3158
mp 13991 22739 22769
subst 8148 127 1 22770 8150
subst 22682 1 127 22771 3158
subst 22634 5 274 22680 22772
subst 22521 17 584 22632 22773
intro 22774
mp 1286 3158 3158
intro 22776
intro 22777
mp 1288 3158 22778
intro 22779
dne 22780
mp 1286 22775 22781
intro 22782
mp 1099 3158 3158
intro 22784
intro 22785
mp 1288 3158 22786
intro 22787
dne 22788
mp 1099 22783 22789
intro 22790
mp 1289 3158 3158
intro 22792
intro 22793
mp 1291 3158 22794
intro 22795
dne 22796
mp 1289 22791 22797
intro 22798
mp 1284 3158 3158
intro 22800
intro 22801
mp 1291 3158 22802
intro 22803
dne 22804
mp 1284 22799 22805
intro 22806
mp 1292 3158 3158
intro 22808
intro 22809
mp 1294 3158 22810
intro 22811
dne 22812
mp 1292 22807 22813
intro 22814
mp 1247 3158 3158
intro 22816
intro 22817
mp 1294 3158 22818
intro 22819
dne 22820
mp 1247 22815 22821
intro 22822
mp 1295 3158 3158
intro 22824
intro 22825
mp 1297 3158 22826
intro 22827
dne 22828
mp 1295 22823 22829
intro 22830
mp 1210 3158 3158
intro 22832
intro 22833
mp 1297 3158 22834
intro 22835
dne 22836
mp 1210 22831 22837
intro 22838
mp 1298 22839 3158
mp 22519 3158 22840
intro 22841
gen 22842
mp 1300 3158 22843
intro 22844
dne 22845
mp 22517 3158 22846
intro 22847
gen 22848
mp 1303 3158 22849
intro 22850
dne 22851
mp 22515 3158 22852
intro 22853
gen 22854
mp 1306 3158 22855
intro 22856
dne 22857
mp 22514 3158 22858
intro 22859
gen 22860
mp 1309 22513 22861
intro 22862
dne 22863
intro 22864
intro 22865
intro 22866
intro 22867
intro 22868
gen 22869
gen 22870
gen 22871
gen 22872
gen 22873
gen 22874
gen 22875
mp 1554 22503 22876
intro 22877
imp 19457 11947
imp 22879 89
imp 22880 89
imp 254 22881
imp 22882 89
imp 22883 89
all 22884
imp 22885 89
imp 22886 89
all 22887
imp 22888 89
imp 19468 104
imp 22889 22890
all 22891
all 22892
imp 1541 22893
all 22894
imp 1441 104
imp 1382 22896
all 22897
all 22898
ind 1541
spec 1443 5 3158
mp 1382 22901 3158
subst 3984 51 1 19449 22902
intro 22903
intro 22904
gen 22905
gen 22906
mp 22899 22900 22907
= 17 378
imp 22909 89
imp 1099 22910
imp 22911 89
imp 22912 89
all 22913
imp 4425 924
all 22915
all 22916
imp 22917 6647
imp 22918 89
imp 22919 89
imp 254 22920
imp 22921 89
imp 22922 89
all 22923
imp 22924 89
imp 22925 89
all 22926
imp 22927 89
= 5 643
imp 22929 89
imp 12618 22930
imp 22931 89
imp 22932 89
all 22933
imp 22934 89
imp 22928 22935
spec 1512 17 3158
spec 22936 5 22937
mp 22889 22938 3158
= 17 643
imp 22940 89
imp 12618 22941
imp 22942 89
imp 22943 89
all 22944
imp 22917 11782
imp 22946 89
imp 22947 89
imp 254 22948
imp 22949 89
imp 22950 89
all 22951
imp 22952 89
imp 22953 89
all 22954
imp 22955 89
imp 10124 6929
imp 22957 89
imp 22958 89
imp 254 22959
imp 22960 89
imp 22961 89
all 22962
imp 22963 89
imp 22964 89
all 22965
imp 22966 89
= 5 19625
imp 22968 89
imp 14582 22969
imp 22970 89
imp 22971 89
all 22972
imp 22973 89
imp 22967 22974
spec 1512 112 3158
spec 22975 5 22976
mp 22956 22977 3158
= 12124 1
mp 22940 3158 3158
intro 22980
intro 22981
mp 22942 3158 22982
intro 22983
dne 22984
subst 8556 17 643 22985 8934
= 12124 19625
imp 14582 3984
imp 1030 22988
imp 15324 104
imp 1920 22990
all 22991
spec 22992 5 3158
spec 22989 1 22993
= 112 640
imp 22995 89
imp 1065 22996
mp 1065 3158 3158
intro 22998
intro 22999
mp 22997 3158 23000
intro 23001
dne 23002
mp 1065 22994 23003
mp 12618 3158 3158
intro 23005
intro 23006
mp 22942 3158 23007
intro 23008
dne 23009
mp 12618 23004 23010
refl 640
law 23012
subst 22987 5 1 23011 23013
subst 22979 643 17 22986 23014
mp 22995 3158 3158
intro 23016
intro 23017
mp 22997 3158 23018
intro 23019
dne 23020
subst 11555 640 17 23015 23021
mp 12038 3158 23022
intro 23023
gen 23024
mp 22945 22978 23025
intro 23026
dne 23027
mp 37 3158 23028
intro 23029
gen 23030
mp 22914 22939 23031
intro 23032
dne 23033
intro 23034
intro 23035
gen 23036
gen 23037
intro 23038
gen 23039
mp 22895 22908 23040
mp 1542 22878 23041
intro 23042
imp 22914 89
= 112 643
imp 23045 89
imp 12618 23046
imp 23047 89
imp 23048 89
all 23049
imp 23050 89
= 127 19625
imp 23052 89
imp 14582 23053
imp 23054 89
imp 23055 89
all 23056
imp 23057 89
spec 23056 1 3158
= 584 916
imp 23060 89
all 23061
imp 23062 89
imp 23063 89
imp 915 23064
imp 23065 89
imp 12176 23066
imp 1069 23067
all 23068
all 23069
imp 23070 12200
imp 23071 89
imp 23072 89
imp 12169 23073
imp 23074 89
imp 23075 89
all 23076
imp 23077 89
spec 12616 17 3158
= 911 12224
imp 23080 89
all 23081
imp 23082 89
+ 12229 909
= 274 23084
imp 23085 89
all 23086
imp 23087 89
imp 23088 89
imp 23083 23089
imp 23090 89
imp 819 23091
imp 1472 23092
all 23093
all 23094
imp 23095 12139
imp 23096 89
imp 23097 89
imp 12222 23098
imp 23099 89
spec 23076 5 3158
+ 2863 1
= 23102 12263
imp 23103 89
all 23104
imp 23105 89
+ 12268 2471
= 584 23107
imp 23108 89
all 23109
imp 23110 89
imp 23111 89
imp 23106 23112
imp 23113 89
imp 12261 23114
imp 7138 23115
= 911 12280
imp 23117 89
all 23118
imp 23119 89
+ 12285 909
= 591 23121
imp 23122 89
all 23123
imp 23124 89
imp 23125 89
imp 23120 23126
imp 23127 89
imp 600 23128
imp 4467 23129
all 23130
spec 23131 5 3158
spec 23116 1 23132
mp 2781 23133 12313
mp 819 23134 3158
intro 23135
intro 23136
gen 23137
gen 23138
mp 23095 3158 23139
mp 12138 23140 3158
intro 23141
mp 23097 12248 23142
intro 23143
mp 23100 23101 23144
intro 23145
mp 23078 23079 23146
intro 23147
mp 12618 3158 23148
+ 1477 1
= 23150 12331
imp 23151 89
all 23152
imp 23153 89
+ 12336 1476
= 112 23155
imp 23156 89
all 23157
imp 23158 89
imp 23159 89
imp 23154 23160
imp 23161 89
spec 12385 643 12454
mp 12356 23163 3158
+ 1074 1
= 23165 12358
imp 23166 89
all 23167
imp 23168 89
+ 12363 1073
= 127 23170
imp 23171 89
all 23172
imp 23173 89
imp 23174 89
imp 23169 23175
imp 23176 89
imp 12479 23177
imp 12464 23178
imp 2781 23092
all 23180
spec 23181 127 3158
spec 23179 1 23182
mp 12460 23183 12498
mp 12138 23184 3158
mp 23162 23164 23185
mp 23045 23149 23186
intro 23187
mp 23048 23059 23188
intro 23189
mp 23058 3158 23190
intro 23191
gen 23192
mp 12140 12154 23193
intro 23194
dne 23195
intro 23196
mp 1458 3158 12515
intro 23198
dne 23199
mp 1456 23197 23200
intro 23201
mp 955 3158 3158
intro 23203
intro 23204
mp 1458 3158 23205
intro 23206
dne 23207
mp 955 23202 23208
intro 23209
mp 1459 3158 3158
intro 23211
intro 23212
mp 1461 3158 23213
intro 23214
dne 23215
mp 1459 23210 23216
intro 23217
mp 1461 3158 12539
intro 23219
dne 23220
mp 254 23218 23221
intro 23222
mp 1462 23223 3158
mp 23051 3158 23224
intro 23225
gen 23226
mp 1464 3158 23227
intro 23228
dne 23229
mp 23044 3158 23230
intro 23231
gen 23232
mp 1467 3158 23233
intro 23234
dne 23235
intro 23236
gen 23237
gen 23238
mp 1513 23043 23239
intro 23240
mp 1431 3158 16972
intro 23242
dne 23243
mp 1429 16969 23244
intro 23245
mp 927 3158 3158
intro 23247
intro 23248
mp 1431 3158 23249
intro 23250
dne 23251
mp 927 23246 23252
intro 23253
mp 1432 3158 3158
intro 23255
intro 23256
mp 1434 3158 23257
intro 23258
dne 23259
mp 1432 23254 23260
intro 23261
mp 1434 3158 12539
intro 23263
dne 23264
mp 254 23262 23265
intro 23266
mp 1435 23267 3158
mp 16888 3158 23268
intro 23269
gen 23270
mp 1437 3158 23271
intro 23272
dne 23273
mp 16887 3158 23274
intro 23275
gen 23276
mp 1440 3158 23277
intro 23278
dne 23279
intro 23280
gen 23281
mp 1444 23241 23282
intro 23283
imp 204 89
spec 631 1 3158
spec 630 5 23286
mp 23285 23287 3158
mp 186 3158 23288
intro 23289
dne 23290
intro 23291
gen 23292
gen 23293
mp 1417 23284 23294
intro 23295
* 55 51
= 23297 1
+ 0 5
= 23299 5
+ 0 17
= 23301 17
= 23297 5
imp 17047 1331
imp 1170 1391
imp 23305 89
imp 23306 89
imp 17049 23307
imp 23308 89
imp 23309 89
all 23310
imp 23311 89
imp 23312 89
all 23313
imp 23314 89
imp 23315 89
all 23316
imp 23317 89
imp 23318 89
all 23319
imp 23320 89
imp 3836 23321
imp 23322 89
imp 23304 23323
imp 23324 89
imp 23303 23325
imp 1502 23326
imp 938 23327
imp 1537 23328
imp 23302 23329
= 1333 112
imp 2361 1331
imp 1896 1391
imp 23333 89
imp 23334 89
imp 2367 23335
imp 23336 89
imp 23337 89
all 23338
imp 23339 89
imp 23340 89
all 23341
imp 23342 89
imp 23343 89
all 23344
imp 23345 89
imp 23346 89
all 23347
imp 23348 89
imp 2366 23349
imp 23350 89
imp 23332 23351
imp 23352 89
imp 1384 23353
imp 1099 23354
imp 1382 23355
imp 17697 23356
imp 23331 23357
all 23358
+ 0 127
= 23360 127
imp 10156 1331
imp 1603 1391
imp 23363 89
imp 23364 89
imp 10162 23365
imp 23366 89
imp 23367 89
all 23368
imp 23369 89
imp 23370 89
all 23371
imp 23372 89
imp 23373 89
all 23374
imp 23375 89
imp 23376 89
all 23377
imp 23378 89
imp 10161 23379
imp 23380 89
imp 23362 23381
imp 23382 89
imp 1384 23383
imp 12618 23384
imp 1382 23385
imp 1358 23386
imp 23361 23387
all 23388
all 23389
imp 10211 1331
imp 2292 1391
imp 23392 89
imp 23393 89
imp 10217 23394
imp 23395 89
imp 23396 89
all 23397
imp 23398 89
imp 23399 89
all 23400
imp 23401 89
imp 23402 89
all 23403
imp 23404 89
imp 23405 89
all 23406
imp 23407 89
imp 10216 23408
imp 23409 89
imp 23391 23410
imp 23411 89
imp 1384 23412
imp 1099 23413
imp 1382 23414
imp 1030 23415
imp 17022 23416
all 23417
all 23418
all 23419
imp 17093 1202
imp 1382 1290
imp 23422 89
imp 23423 89
imp 1247 23424
imp 23425 89
imp 23426 89
imp 17099 23427
imp 23428 89
imp 23429 89
all 23430
imp 23431 89
imp 23432 89
all 23433
imp 23434 89
imp 23435 89
all 23436
imp 23437 89
imp 23438 89
all 23439
imp 23440 89
imp 17098 23441
imp 23442 89
imp 23421 23443
imp 23444 89
imp 1196 23445
imp 1099 23446
imp 1382 23447
imp 1170 23448
imp 17049 23449
all 23450
all 23451
all 23452
all 23453
spec 19129 0 19130
spec 23454 51 23455
spec 23420 5 23456
spec 23390 1 23457
spec 23359 51 23458
spec 23330 1 23459
spec 3 5 3158
mp 23300 23460 23461
mp 952 23462 3158
mp 938 23463 3158
mp 952 23464 3158
* 240 51
= 23466 1
= 23466 52
refl 23297
law 23469
subst 23468 55 1 21890 23470
subst 23467 52 1 13666 23471
mp 23298 23465 23472
mp 17043 3158 23473
intro 23474
gen 23475
mp 987 17617 23476
intro 23477
dne 23478
gen 23479
mp 1413 23296 23480
intro 23481
spec 181 584 3158
= 9471 5
imp 23484 89
all 23485
imp 23486 89
imp 10390 23487
imp 9808 23488
imp 108 13539
imp 12700 23490
all 23491
spec 125 861 3158
spec 23492 274 23493
spec 23489 584 23494
mp 1201 23495 3158
mp 1208 23496 22512
mp 19058 23483 23497
intro 23498
dne 23499
intro 23500
mp 1203 3158 23501
= 3047 795
imp 15324 3271
imp 23504 89
imp 23505 89
imp 2316 23506
imp 23507 89
imp 23508 89
imp 2292 23509
imp 23510 89
imp 23511 89
imp 23503 23512
imp 23513 89
imp 23514 89
all 23515
imp 23516 89
imp 23517 89
all 23518
imp 23519 89
imp 23520 89
all 23521
imp 23522 89
spec 1308 112 3158
= 5959 762
= 1197 1578
imp 23526 89
all 23527
imp 23528 89
+ 1583 591
= 17 23530
imp 23531 89
all 23532
imp 23533 89
imp 23534 89
imp 23529 23535
imp 23536 89
imp 23537 89
imp 1575 23538
imp 23539 89
imp 23540 89
imp 254 23541
imp 23542 89
imp 23543 89
all 23544
imp 23545 89
imp 23546 89
all 23547
imp 23548 89
imp 20403 89
imp 14582 23550
imp 23551 89
imp 23552 89
imp 1638 23553
imp 23554 89
imp 23555 89
imp 23549 23556
imp 23557 89
imp 23558 89
imp 23525 23559
imp 23560 89
imp 23561 89
all 23562
imp 23563 89
imp 23564 89
all 23565
imp 23566 89
spec 23521 17 3158
imp 20395 89
imp 12618 23569
imp 23570 89
imp 23571 89
imp 1170 23572
imp 23573 89
imp 23574 89
imp 12800 23575
imp 23576 89
imp 23577 89
imp 13108 23578
imp 23579 89
imp 23580 89
all 23581
imp 23582 89
spec 23565 5 3158
spec 23581 1 3158
mp 1134 3158 3158
mp 1170 3158 3158
mp 1196 22784 3158
intro 23588
mp 1717 17586 23589
intro 23590
mp 1834 23587 23591
intro 23592
mp 1837 23586 23593
intro 23594
mp 1840 23585 23595
intro 23596
mp 23583 23584 23597
intro 23598
mp 23567 23568 23599
intro 23600
mp 23523 23524 23601
intro 23602
intro 23603
mp 1311 23502 23604
intro 23605
intro 23606
intro 23607
intro 23608
intro 23609
intro 23610
gen 23611
gen 23612
gen 23613
gen 23614
gen 23615
gen 23616
gen 23617
mp 1326 23482 23618
intro 23619
mp 991 3158 16873
spec 181 5 3158
imp 108 3690
imp 1831 23623
spec 4156 1 4158
spec 23624 5 23625
mp 186 23626 3158
mp 204 23627 3158
mp 18911 23622 23628
intro 23629
dne 23630
intro 23631
mp 1126 23621 23632
intro 23633
intro 23634
gen 23635
gen 23636
mp 1132 23620 23637
intro 23638
imp 1468 89
all 23640
imp 23641 89
imp 988 23642
all 23643
imp 1441 89
all 23645
imp 23646 89
ind 988
spec 23645 51 3158
mp 938 23649 3158
intro 23650
mp 23647 23648 23651
imp 19468 89
all 23653
imp 23654 89
spec 23653 58 3158
s 6242
+ 23657 1
= 23658 2786
imp 23659 89
all 23660
imp 23661 89
+ 2791 6242
= 17 23663
imp 23664 89
all 23665
imp 23666 89
imp 23667 89
imp 23662 23668
imp 23669 89
imp 23670 89
imp 19457 23671
imp 23672 89
imp 23673 89
imp 254 23674
imp 23675 89
imp 23676 89
all 23677
imp 23678 89
imp 23679 89
all 23680
imp 23681 89
imp 1502 23682
spec 984 5 3158
spec 23683 1 23684
mp 952 23685 3158
mp 982 23656 23686
intro 23687
mp 23655 3158 23688
intro 23689
gen 23690
mp 987 3158 23691
intro 23692
dne 23693
intro 23694
gen 23695
mp 23644 23652 23696
mp 989 23639 23697
intro 23698
* 635 127
s 23700
+ 23701 1
= 23702 2786
imp 23703 89
all 23704
imp 23705 89
+ 2791 23700
= 17 23707
imp 23708 89
all 23709
imp 23710 89
imp 23711 89
imp 23706 23712
imp 23713 89
imp 23714 89
imp 19457 23715
imp 23716 89
imp 23717 89
imp 254 23718
imp 23719 89
imp 23720 89
all 23721
imp 23722 89
imp 23723 89
all 23724
imp 23725 89
* 861 274
s 23727
+ 23728 1
= 23729 4434
imp 23730 89
all 23731
imp 23732 89
+ 4439 23727
= 17 23734
imp 23735 89
all 23736
imp 23737 89
imp 23738 89
imp 23733 23739
imp 23740 89
imp 23741 89
imp 22917 23742
imp 23743 89
imp 23744 89
imp 254 23745
imp 23746 89
imp 23747 89
all 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
= 7 453
imp 23754 89
all 23755
imp 23756 89
* 1 453
+ 23758 5
= 584 23759
imp 23760 89
all 23761
imp 23762 89
imp 23763 89
imp 23757 23764
imp 23765 89
imp 23766 273
imp 4425 23767
all 23768
all 23769
imp 23770 89
imp 23741 23771
imp 23772 89
imp 23773 89
all 23774
imp 23775 89
imp 23776 89
all 23777
imp 600 273
imp 4467 23779
all 23780
all 23781
imp 23782 89
imp 6928 23783
imp 23784 89
imp 23785 89
all 23786
imp 23787 89
imp 23788 89
all 23789
imp 23790 89
* 373 17
= 795 764
imp 23793 89
all 23794
imp 23795 89
imp 23796 89
imp 761 23797
imp 23798 89
imp 23799 273
imp 755 23800
all 23801
all 23802
imp 23803 89
imp 751 23804
imp 23805 89
imp 23806 89
all 23807
imp 23808 89
imp 23809 89
all 23810
imp 23811 89
all 23812
all 23813
spec 787 5 3158
spec 23814 1 23815
spec 785 373 23816
spec 23791 23792 23817
* 1038 584
s 23819
+ 23820 1
= 23821 4476
imp 23822 89
all 23823
imp 23824 89
+ 4481 23819
= 17 23826
imp 23827 89
all 23828
imp 23829 89
imp 23830 89
imp 23825 23831
imp 23832 89
imp 23833 89
imp 10124 23834
imp 23835 89
imp 23836 89
imp 254 23837
imp 23838 89
imp 23839 89
all 23840
imp 23841 89
imp 23842 89
all 23843
imp 23844 89
* 1003 591
s 23846
+ 23847 1
= 23848 3243
imp 23849 89
all 23850
imp 23851 89
+ 3248 23846
= 17 23853
imp 23854 89
all 23855
imp 23856 89
imp 23857 89
imp 23852 23858
imp 23859 89
imp 23860 89
imp 3240 23861
imp 23862 89
imp 23863 89
imp 254 23864
imp 23865 89
imp 23866 89
all 23867
imp 23868 89
imp 23869 89
all 23870
imp 23871 89
= 112 247
imp 23873 89
all 23874
imp 23875 89
imp 23876 89
imp 245 23877
imp 23878 89
= 274 916
imp 23880 89
all 23881
imp 23882 89
imp 23883 89
imp 915 23884
imp 23885 89
imp 12147 23886
imp 4467 23887
all 23888
all 23889
= 112 23826
imp 23891 89
all 23892
imp 23893 89
imp 23894 89
imp 23825 23895
imp 23896 89
imp 23897 89
imp 23890 23898
imp 23899 89
imp 23900 89
imp 23879 23901
imp 23902 89
imp 23903 89
all 23904
imp 23905 89
spec 23870 5 3158
spec 23904 1 3158
= 239 4173
imp 23909 89
all 23910
imp 23911 89
+ 16919 51
= 127 23913
imp 23914 89
all 23915
imp 23916 89
imp 23917 89
imp 23912 23918
imp 23919 89
= 231 861
imp 23921 89
all 23922
imp 23923 89
= 231 1038
imp 23925 89
all 23926
imp 23927 89
= 7 4253
imp 23929 89
all 23930
imp 23931 89
* 1 4253
+ 23933 5
= 274 23934
imp 23935 89
all 23936
imp 23937 89
imp 23938 89
imp 23932 23939
imp 23940 89
imp 23941 16912
imp 23928 23942
spec 23769 0 3158
spec 23943 51 23944
spec 314 274 3158
mp 23924 23945 23946
mp 23920 23947 3158
mp 254 3158 23948
= 5 591
imp 23950 89
* 278 274
s 23952
= 911 23953
imp 23954 89
all 23955
imp 23956 89
* 1 23953
+ 23958 909
= 584 23959
imp 23960 89
all 23961
imp 23962 89
imp 23963 89
imp 23957 23964
imp 23965 89
= 3223 1003
imp 23967 89
all 23968
imp 23969 89
= 3300 1143
imp 23971 89
all 23972
imp 23973 89
* 3299 584
s 23975
= 7 23976
imp 23977 89
all 23978
imp 23979 89
* 1 23976
+ 23981 5
= 591 23982
imp 23983 89
all 23984
imp 23985 89
imp 23986 89
imp 23980 23987
imp 23988 89
* 3299 127
s 23990
= 7 23991
imp 23992 89
all 23993
imp 23994 89
* 1 23991
+ 23996 5
= 274 23997
imp 23998 89
all 23999
imp 24000 89
imp 24001 89
imp 23995 24002
imp 24003 89
imp 23989 24004
imp 23974 24005
imp 771 23766
imp 3237 24007
all 24008
spec 24009 6 3158
spec 24006 58 24010
= 3300 6
imp 24012 89
all 24013
imp 24014 89
imp 3690 24015
spec 175 6 3158
spec 24016 591 24017
mp 1069 24018 3158
mp 23970 24011 24019
= 737 795
imp 24021 89
all 24022
imp 24023 89
* 373 584
s 24025
= 7 24026
imp 24027 89
all 24028
imp 24029 89
* 1 24026
+ 24031 5
= 591 24032
imp 24033 89
all 24034
imp 24035 89
imp 24036 89
imp 24030 24037
imp 24038 89
= 23102 23976
imp 24040 89
all 24041
imp 24042 89
+ 23981 2471
= 591 24044
imp 24045 89
all 24046
imp 24047 89
imp 24048 89
imp 24043 24049
imp 24050 89
imp 24039 24051
imp 24024 24052
* 278 591
s 24054
= 911 24055
imp 24056 89
all 24057
imp 24058 89
* 1 24055
+ 24060 909
= 762 24061
imp 24062 89
all 24063
imp 24064 89
imp 24065 89
imp 24059 24066
imp 24067 89
imp 771 24068
imp 998 24069
all 24070
spec 24071 5 3158
spec 24053 1 24072
mp 1069 24073 3158
all 24009
imp 2017 805
all 24076
all 24077
= 737 1143
imp 24079 89
all 24080
imp 24081 89
imp 696 24039
imp 24082 24083
imp 24078 24084
* 168 795
s 24086
= 7 24087
imp 24088 89
all 24089
imp 24090 89
* 1 24087
+ 24092 5
= 994 24093
imp 24094 89
all 24095
imp 24096 89
imp 24097 89
imp 24091 24098
imp 24099 89
imp 24100 771
imp 1683 24101
all 24102
all 24103
imp 23766 771
imp 3237 24105
imp 24104 24106
all 24107
* 168 994
s 24109
= 7 24110
imp 24111 89
all 24112
imp 24113 89
* 1 24110
+ 24115 5
= 1135 24116
imp 24117 89
all 24118
imp 24119 89
imp 24120 89
imp 24114 24121
imp 24122 89
imp 24123 804
imp 583 24124
all 24125
all 24126
imp 600 804
imp 812 24128
imp 24127 24129
all 24130
all 24131
* 168 1135
s 24133
= 7 24134
imp 24135 89
all 24136
imp 24137 89
* 1 24134
+ 24139 5
= 1256 24140
imp 24141 89
all 24142
imp 24143 89
imp 24144 89
imp 24138 24145
imp 24146 89
= 994 593
imp 24148 89
all 24149
imp 24150 89
imp 24151 89
imp 590 24152
imp 24153 89
imp 24147 24154
imp 583 24155
all 24156
all 24157
= 762 715
imp 24159 89
all 24160
imp 24161 89
imp 24162 89
imp 713 24163
imp 24164 89
imp 24165 24100
imp 812 24166
imp 24158 24167
all 24168
all 24169
all 24170
* 168 1256
s 24172
= 7 24173
imp 24174 89
all 24175
imp 24176 89
* 1 24173
+ 24178 5
= 1219 24179
imp 24180 89
all 24181
imp 24182 89
imp 24183 89
imp 24177 24184
imp 24185 89
imp 24186 600
imp 583 24187
all 24188
all 24189
imp 819 24123
imp 812 24191
imp 24190 24192
all 24193
all 24194
all 24195
all 24196
= 1248 797
imp 24198 89
all 24199
imp 24200 89
imp 24201 89
imp 794 24202
imp 24203 89
imp 24204 600
imp 583 24205
all 24206
all 24207
= 1256 593
imp 24209 89
all 24210
imp 24211 89
imp 24212 89
imp 590 24213
imp 24214 89
imp 819 24215
imp 812 24216
imp 24208 24217
all 24218
all 24219
all 24220
all 24221
all 24222
spec 828 274 3158
spec 24223 127 24224
spec 24197 112 24225
spec 24171 17 24226
spec 24132 1038 24227
spec 24108 5 24228
spec 24085 1 24229
mp 24075 24230 3158
mp 4425 24231 3158
mp 273 24232 3158
mp 23766 24074 24233
mp 23966 24020 24234
intro 24235
imp 3984 89
imp 24237 3690
imp 121 24238
spec 210 5 3158
spec 24239 591 24240
= 737 6
imp 24242 89
all 24243
imp 24244 89
imp 24245 121
spec 342 5 3158
spec 24246 591 24247
mp 4425 24248 3158
mp 10345 24241 24249
mp 23951 24250 3158
mp 1069 24236 24251
mp 923 3158 24252
intro 24253
* 6 17
s 24255
+ 24256 1
s 6
* 24258 127
s 24259
= 24257 24260
imp 24261 89
all 24262
imp 24263 89
* 1 24260
+ 24265 24255
= 274 24266
imp 24267 89
all 24268
imp 24269 89
imp 24270 89
imp 24264 24271
imp 24272 89
subst 3717 5 591 3158 3875
+ 1145 1
* 2021 127
s 24276
= 24275 24277
imp 24278 89
all 24279
imp 24280 89
* 1 24277
+ 24282 1144
= 274 24283
imp 24284 89
all 24285
imp 24286 89
imp 24287 89
imp 24281 24288
imp 24289 89
= 7 19629
imp 24291 89
all 24292
imp 24293 89
* 1 19629
+ 24295 5
= 127 24296
imp 24297 89
all 24298
imp 24299 89
imp 24300 89
imp 24294 24301
imp 24302 89
= 1197 19629
imp 24304 89
all 24305
imp 24306 89
+ 24295 591
= 127 24308
imp 24309 89
all 24310
imp 24311 89
imp 24312 89
imp 24307 24313
imp 24314 89
= 9471 19655
imp 24316 89
all 24317
imp 24318 89
* 1 19655
+ 24320 762
= 274 24321
imp 24322 89
all 24323
imp 24324 89
imp 24325 89
imp 24319 24326
imp 24327 89
= 7 19655
imp 24329 89
all 24330
imp 24331 89
+ 24320 5
= 274 24333
imp 24334 89
all 24335
imp 24336 89
imp 24337 89
imp 24332 24338
imp 24339 89
imp 24340 22595
imp 24328 24341
= 169 15091
imp 24343 89
all 24344
imp 24345 89
* 1 15091
+ 24347 17
= 584 24348
imp 24349 89
all 24350
imp 24351 89
imp 24352 89
imp 24346 24353
imp 24354 89
= 7 15091
imp 24356 89
all 24357
imp 24358 89
+ 24347 5
= 584 24360
imp 24361 89
all 24362
imp 24363 89
imp 24364 89
imp 24359 24365
imp 24366 89
imp 24367 104
imp 24355 24368
all 24369
= 169 24026
imp 24371 89
all 24372
imp 24373 89
+ 24031 17
= 591 24375
imp 24376 89
all 24377
imp 24378 89
imp 24379 89
imp 24374 24380
imp 24381 89
imp 24039 104
imp 24382 24383
all 24384
all 24385
= 762 534
imp 24387 89
all 24388
imp 24389 89
imp 24390 89
imp 532 24391
imp 24392 89
= 762 689
imp 24394 89
all 24395
imp 24396 89
imp 24397 89
imp 688 24398
imp 24399 89
imp 24400 104
imp 24393 24401
all 24402
all 24403
all 24404
spec 702 112 3158
spec 24405 17 24406
spec 24386 591 24407
spec 24370 584 24408
spec 24342 1 24409
* 1003 274
s 24411
= 1197 24412
imp 24413 89
all 24414
imp 24415 89
* 1 24412
+ 24417 591
= 584 24418
imp 24419 89
all 24420
imp 24421 89
imp 24422 89
imp 24416 24423
imp 24424 89
= 9471 1003
imp 24426 89
all 24427
imp 24428 89
= 9852 1143
imp 24430 89
all 24431
imp 24432 89
* 1143 584
s 24434
= 7 24435
imp 24436 89
all 24437
imp 24438 89
* 1 24435
+ 24440 5
= 591 24441
imp 24442 89
all 24443
imp 24444 89
imp 24445 89
imp 24439 24446
imp 24447 89
imp 24448 24340
imp 24433 24449
spec 24009 591 3158
spec 24450 584 24451
spec 92 1038 3158
mp 24429 24452 24453
mp 24425 24454 3158
mp 24315 24410 24455
= 169 497
imp 24457 89
all 24458
imp 24459 89
* 1 497
+ 24461 17
= 274 24462
imp 24463 89
all 24464
imp 24465 89
imp 24466 89
imp 24460 24467
imp 24468 89
subst 24469 5 591 3158 3158
mp 24303 24456 24470
subst 24290 584 1 24471 3158
subst 24273 591 5 24274 24472
mp 923 3158 24473
intro 24474
mp 23951 24254 24475
intro 24476
dne 24477
intro 24478
intro 24479
gen 24480
gen 24481
mp 22917 3158 24482
mp 23741 24483 3158
intro 24484
mp 23744 23949 24485
intro 24486
mp 23747 23908 24487
intro 24488
mp 23906 23907 24489
intro 24490
intro 24491
mp 23770 3158 3158
intro 24493
intro 24494
mp 23772 3158 24495
intro 24496
dne 24497
mp 23770 24492 24498
intro 24499
mp 23741 3158 3158
intro 24501
intro 24502
mp 23772 3158 24503
intro 24504
dne 24505
mp 23741 24500 24506
intro 24507
mp 23773 24508 3158
mp 23872 3158 24509
intro 24510
gen 24511
mp 23775 3158 24512
intro 24513
dne 24514
mp 23845 3158 24515
intro 24516
gen 24517
mp 23778 23818 24518
intro 24519
dne 24520
intro 24521
mp 751 3158 3158
intro 24523
intro 24524
mp 942 3158 24525
intro 24526
dne 24527
mp 751 24522 24528
intro 24529
mp 941 3158 3158
intro 24531
intro 24532
mp 942 3158 24533
intro 24534
dne 24535
mp 941 24530 24536
intro 24537
mp 943 3158 3158
intro 24539
intro 24540
mp 945 3158 24541
intro 24542
dne 24543
mp 943 24538 24544
intro 24545
mp 945 3158 12539
intro 24547
dne 24548
mp 254 24546 24549
intro 24550
mp 946 24551 3158
mp 23753 3158 24552
intro 24553
gen 24554
mp 948 3158 24555
intro 24556
dne 24557
mp 23726 3158 24558
intro 24559
gen 24560
mp 951 3158 24561
intro 24562
dne 24563
intro 24564
gen 24565
gen 24566
mp 985 23699 24567
intro 24568
= 51 247
imp 24570 89
all 24571
imp 24572 89
imp 24573 89
imp 245 24574
imp 24575 89
= 51 266
imp 24577 89
all 24578
imp 24579 89
imp 24580 89
imp 264 24581
imp 24582 89
= 51 916
imp 24584 89
all 24585
imp 24586 89
imp 24587 89
imp 915 24588
imp 24589 89
imp 24583 24590
imp 258 24591
all 24592
all 24593
imp 24576 89
imp 24594 24595
imp 24596 89
imp 24597 89
imp 24576 24598
imp 24599 89
imp 24600 89
all 24601
imp 24602 89
spec 936 51 3158
s 9678
= 239 24605
imp 24606 89
all 24607
imp 24608 89
* 1 24605
+ 24610 51
= 51 24611
imp 24612 89
all 24613
imp 24614 89
imp 24615 89
imp 24609 24616
imp 24617 89
* 168 51
s 24619
= 7 24620
imp 24621 89
all 24622
imp 24623 89
* 1 24620
+ 24625 5
= 51 24626
imp 24627 89
all 24628
imp 24629 89
imp 24630 89
imp 24624 24631
imp 24632 89
* 278 51
s 24634
= 911 24635
imp 24636 89
all 24637
imp 24638 89
* 1 24635
+ 24640 909
= 51 24641
imp 24642 89
all 24643
imp 24644 89
imp 24645 89
imp 24639 24646
imp 24647 89
imp 24633 24648
imp 258 24649
all 24650
all 24651
imp 24618 89
imp 24652 24653
imp 24654 89
imp 24655 89
imp 24618 24656
imp 24657 89
spec 24601 51 3158
+ 238 0
= 24660 24605
spec 24607 0 3158
= 24660 1
= 1 24605
= 24605 1
= 24605 193
refl 24605
law 24667
subst 24666 9678 51 9679 24668
subst 24665 238 8476 8525 24669
subst 24664 24605 8476 24670 24668
+ 8476 0
add0 8476
law 24673
= 24660 16855
refl 24660
law 24676
subst 24675 238 8476 8525 24677
subst 24663 24672 8476 24674 24678
subst 24663 8476 24605 24671 24679
mp 24661 24662 24680
intro 24681
mp 24609 3158 24682
* 0 24605
+ 24684 51
= 51 24685
spec 24613 0 3158
= 1 24685
= 24685 1
+ 0 51
spec 3 51 3158
= 24685 6313
= 24684 1
* 0 8476
spec 49 8476 3158
= 24684 48
refl 24684
law 24697
subst 24696 24605 8476 24670 24698
subst 24693 24694 0 24695 24699
refl 24685
law 24701
subst 24692 24684 0 24700 24702
subst 24689 24690 51 24691 24703
subst 24688 24685 51 24704 24702
mp 24686 24687 24705
intro 24706
mp 24615 24683 24707
intro 24708
mp 24618 3158 24709
imp 97 3690
imp 17047 24711
spec 4156 0 4158
spec 24712 5 24713
mp 258 24714 3158
spec 97 5 3158
mp 17021 24715 24716
mp 18911 23622 24717
intro 24718
dne 24719
intro 24720
intro 24721
gen 24722
gen 24723
mp 24652 3158 24724
mp 24618 24725 24709
intro 24726
mp 24655 24710 24727
intro 24728
mp 24658 24659 24729
intro 24730
mp 24603 24604 24731
intro 24732
mp 938 24569 24733
intro 24734
imp 2718 89
all 24736
imp 24737 89
imp 906 24738
all 24739
imp 2435 89
all 24741
imp 24742 89
ind 906
spec 24741 51 3158
spec 309 1 3158
mp 309 24745 24746
intro 24747
mp 24743 24744 24748
imp 2811 89
all 24750
imp 24751 89
spec 24750 6481 3158
s 4134
+ 24754 1
= 24755 2786
imp 24756 89
all 24757
imp 24758 89
+ 2791 4134
= 17 24760
imp 24761 89
all 24762
imp 24763 89
imp 24764 89
imp 24759 24765
imp 24766 89
imp 24767 89
imp 2784 24768
imp 24769 89
imp 24770 89
imp 254 24771
imp 24772 89
imp 24773 89
all 24774
imp 24775 89
imp 24776 89
all 24777
imp 24778 89
imp 2748 24779
= 11867 874
imp 24781 89
all 24782
imp 24783 89
+ 879 11637
= 17 24785
imp 24786 89
all 24787
imp 24788 89
imp 24789 89
imp 24784 24790
imp 24791 89
imp 24792 89
imp 5381 24793
imp 24794 89
imp 24795 89
imp 254 24796
imp 24797 89
imp 24798 89
all 24799
imp 24800 89
imp 24801 89
all 24802
imp 24803 89
imp 3046 24804
all 24805
spec 902 17 3158
spec 24806 5 24807
spec 24780 1 24808
mp 860 24809 3158
mp 899 24753 24810
intro 24811
mp 24752 3158 24812
intro 24813
gen 24814
mp 905 3158 24815
intro 24816
dne 24817
intro 24818
gen 24819
mp 24740 24749 24820
gen 24821
mp 908 24735 24822
intro 24823
s 14668
+ 24825 1
= 24826 4434
imp 24827 89
all 24828
imp 24829 89
+ 4439 14668
= 17 24831
imp 24832 89
all 24833
imp 24834 89
imp 24835 89
imp 24830 24836
imp 24837 89
imp 24838 89
imp 4428 24839
imp 24840 89
imp 24841 89
imp 254 24842
imp 24843 89
imp 24844 89
all 24845
imp 24846 89
imp 24847 89
all 24848
imp 24849 89
imp 24838 23771
imp 24851 89
imp 24852 89
all 24853
imp 24854 89
imp 24855 89
all 24856
spec 23791 6307 23817
s 14677
+ 24859 1
= 24860 4476
imp 24861 89
all 24862
imp 24863 89
+ 4481 14677
= 17 24865
imp 24866 89
all 24867
imp 24868 89
imp 24869 89
imp 24864 24870
imp 24871 89
imp 24872 89
imp 4470 24873
imp 24874 89
imp 24875 89
imp 254 24876
imp 24877 89
imp 24878 89
all 24879
imp 24880 89
imp 24881 89
all 24882
imp 24883 89
s 16438
+ 24885 1
= 24886 3243
imp 24887 89
all 24888
imp 24889 89
+ 3248 16438
= 17 24891
imp 24892 89
all 24893
imp 24894 89
imp 24895 89
imp 24890 24896
imp 24897 89
imp 24898 89
imp 4526 24899
imp 24900 89
imp 24901 89
imp 254 24902
imp 24903 89
imp 24904 89
all 24905
imp 24906 89
imp 24907 89
all 24908
imp 24909 89
= 274 4324
imp 24911 89
all 24912
imp 24913 89
imp 24914 89
imp 4323 24915
imp 24916 89
imp 12147 24917
imp 4467 24918
all 24919
all 24920
= 112 24865
imp 24922 89
all 24923
imp 24924 89
imp 24925 89
imp 24864 24926
imp 24927 89
imp 24928 89
imp 24921 24929
imp 24930 89
imp 24931 89
imp 23879 24932
imp 24933 89
imp 24934 89
all 24935
imp 24936 89
spec 24908 5 3158
spec 24935 1 3158
= 3019 23953
imp 24940 89
all 24941
imp 24942 89
+ 23958 3017
= 584 24944
imp 24945 89
all 24946
imp 24947 89
imp 24948 89
imp 24943 24949
imp 24950 89
spec 24006 14714 24010
mp 23970 24952 24019
= 4319 23976
imp 24954 89
all 24955
imp 24956 89
+ 23981 4317
= 591 24958
imp 24959 89
all 24960
imp 24961 89
imp 24962 89
imp 24957 24963
imp 24964 89
imp 24039 24965
imp 24024 24966
= 4350 24055
imp 24968 89
all 24969
imp 24970 89
+ 24060 4348
= 762 24972
imp 24973 89
all 24974
imp 24975 89
imp 24976 89
imp 24971 24977
imp 24978 89
imp 771 24979
imp 998 24980
all 24981
spec 24982 5 3158
spec 24967 1 24983
mp 1069 24984 3158
mp 23766 24985 24233
mp 24951 24953 24986
intro 24987
mp 1069 24988 24251
mp 3031 3158 24989
intro 24990
* 17 994
s 24992
+ 24993 1
= 24994 24260
imp 24995 89
all 24996
imp 24997 89
+ 24265 24992
= 274 24999
imp 25000 89
all 25001
imp 25002 89
imp 25003 89
imp 24998 25004
imp 25005 89
= 4319 24277
imp 25007 89
all 25008
imp 25009 89
+ 24282 4317
= 274 25011
imp 25012 89
all 25013
imp 25014 89
imp 25015 89
imp 25010 25016
imp 25017 89
subst 25018 584 1 24471 3158
subst 25006 591 5 24274 25019
mp 3031 3158 25020
intro 25021
mp 23951 24991 25022
intro 25023
dne 25024
intro 25025
intro 25026
gen 25027
gen 25028
mp 4428 3158 25029
mp 24838 25030 3158
intro 25031
mp 24841 23949 25032
intro 25033
mp 24844 24939 25034
intro 25035
mp 24937 24938 25036
intro 25037
intro 25038
mp 24851 3158 24495
intro 25040
dne 25041
mp 23770 25039 25042
intro 25043
mp 24838 3158 3158
intro 25045
intro 25046
mp 24851 3158 25047
intro 25048
dne 25049
mp 24838 25044 25050
intro 25051
mp 24852 25052 3158
mp 24910 3158 25053
intro 25054
gen 25055
mp 24854 3158 25056
intro 25057
dne 25058
mp 24884 3158 25059
intro 25060
gen 25061
mp 24857 24858 25062
intro 25063
dne 25064
intro 25065
mp 850 3158 24525
intro 25067
dne 25068
mp 751 25066 25069
intro 25070
mp 848 3158 3158
intro 25072
intro 25073
mp 850 3158 25074
intro 25075
dne 25076
mp 848 25071 25077
intro 25078
mp 851 3158 3158
intro 25080
intro 25081
mp 853 3158 25082
intro 25083
dne 25084
mp 851 25079 25085
intro 25086
mp 853 3158 12539
intro 25088
dne 25089
mp 254 25087 25090
intro 25091
mp 854 25092 3158
mp 24850 3158 25093
intro 25094
gen 25095
mp 856 3158 25096
intro 25097
dne 25098
mp 11769 3158 25099
intro 25100
gen 25101
mp 859 3158 25102
intro 25103
dne 25104
intro 25105
gen 25106
gen 25107
gen 25108
mp 903 24824 25109
intro 25110
* 373 591
s 25112
= 7 25113
imp 25114 89
all 25115
imp 25116 89
* 1 25113
+ 25118 5
= 762 25119
imp 25120 89
all 25121
imp 25122 89
imp 25123 89
imp 25117 25124
imp 25125 89
imp 25126 89
all 25127
imp 804 89
all 25129
imp 25130 89
= 994 266
imp 25132 89
all 25133
imp 25134 89
imp 25135 89
imp 264 25136
imp 25137 89
imp 25138 89
all 25139
imp 25140 89
all 25141
spec 410 584 3158
spec 25142 274 25143
spec 25131 5 25144
= 169 25113
imp 25146 89
all 25147
imp 25148 89
+ 25118 17
= 762 25150
imp 25151 89
all 25152
imp 25153 89
imp 25154 89
imp 25149 25155
imp 25156 89
* 633 762
s 25158
= 7 25159
imp 25160 89
all 25161
imp 25162 89
* 1 25159
+ 25164 5
= 795 25165
imp 25166 89
all 25167
imp 25168 89
imp 25169 89
imp 25163 25170
imp 25171 89
* 633 584
s 25173
= 169 25174
imp 25175 89
all 25176
imp 25177 89
* 1 25174
+ 25179 17
= 591 25180
imp 25181 89
all 25182
imp 25183 89
imp 25184 89
imp 25178 25185
imp 25186 89
= 7 25174
imp 25188 89
all 25189
imp 25190 89
+ 25179 5
= 591 25192
imp 25193 89
all 25194
imp 25195 89
imp 25196 89
imp 25191 25197
imp 25198 89
imp 25199 104
imp 25187 25200
* 635 591
s 25202
= 169 25203
imp 25204 89
all 25205
imp 25206 89
* 1 25203
+ 25208 17
= 762 25209
imp 25210 89
all 25211
imp 25212 89
imp 25213 89
imp 25207 25214
imp 25215 89
= 7 25203
imp 25217 89
all 25218
imp 25219 89
+ 25208 5
= 762 25221
imp 25222 89
all 25223
imp 25224 89
imp 25225 89
imp 25220 25226
imp 25227 89
imp 25228 104
imp 25216 25229
all 25230
* 373 762
s 25232
= 169 25233
imp 25234 89
all 25235
imp 25236 89
* 1 25233
+ 25238 17
= 795 25239
imp 25240 89
all 25241
imp 25242 89
imp 25243 89
imp 25237 25244
imp 25245 89
= 7 25233
imp 25247 89
all 25248
imp 25249 89
+ 25238 5
= 795 25251
imp 25252 89
all 25253
imp 25254 89
imp 25255 89
imp 25250 25256
imp 25257 89
imp 25258 104
imp 25246 25259
all 25260
all 25261
= 994 534
imp 25263 89
all 25264
imp 25265 89
imp 25266 89
imp 532 25267
imp 25268 89
= 994 689
imp 25270 89
all 25271
imp 25272 89
imp 25273 89
imp 688 25274
imp 25275 89
imp 25276 104
imp 25269 25277
all 25278
all 25279
all 25280
spec 702 274 3158
spec 25281 127 25282
spec 25262 17 25283
spec 25231 1 25284
spec 25201 5 25285
imp 25172 25199
imp 1677 25287
imp 755 24101
all 25289
spec 25290 17 3158
spec 25288 1 25291
mp 2011 25292 3158
mp 25126 25293 3158
mp 12261 25286 25294
mp 12427 25295 3158
subst 25172 1 5 25296 3158
mp 25157 3158 25297
intro 25298
gen 25299
mp 25128 25145 25300
intro 25301
dne 25302
intro 25303
intro 25304
intro 25305
gen 25306
gen 25307
gen 25308
gen 25309
gen 25310
gen 25311
gen 25312
mp 829 25111 25313
intro 25314
imp 436 358
imp 235 25316
all 25317
= 8247 5
imp 25319 89
all 25320
imp 25321 89
imp 25322 89
imp 25318 25323
imp 25324 89
imp 25325 89
imp 235 25326
imp 25327 89
imp 25328 89
all 25329
+ 1871 1
= 25331 5
imp 25332 89
all 25333
imp 25334 89
imp 25335 89
imp 361 25336
imp 25337 89
imp 25338 89
imp 235 25339
imp 25340 89
imp 25341 89
all 25342
imp 25343 89
spec 371 113 3158
spec 25344 5 25345
imp 804 273
imp 1472 25347
all 25348
all 25349
imp 25350 89
imp 1525 25351
imp 25352 89
imp 25353 89
all 25354
imp 25355 89
imp 25356 89
all 25357
imp 25358 89
imp 771 722
imp 755 25360
all 25361
all 25362
imp 25363 89
all 25364
imp 14566 358
imp 235 25366
all 25367
imp 804 722
imp 1472 25369
all 25370
all 25371
imp 25372 89
all 25373
imp 25374 89
imp 3216 25375
imp 25368 25376
imp 235 25377
imp 24100 722
imp 583 25379
all 25380
all 25381
imp 25382 89
all 25383
imp 25384 89
imp 10390 25385
imp 361 25386
imp 235 25387
all 25388
= 1135 593
imp 25390 89
all 25391
imp 25392 89
imp 25393 89
imp 590 25394
imp 25395 89
imp 25396 722
imp 583 25397
all 25398
all 25399
imp 25400 89
all 25401
imp 25402 89
imp 12306 25403
imp 361 25404
imp 235 25405
all 25406
all 25407
spec 735 127 3158
spec 25408 112 25409
spec 25389 17 25410
spec 25378 1 25411
mp 235 25412 3158
mp 25318 25413 3158
= 2262 8246
imp 25415 89
all 25416
imp 25417 89
= 1204 1871
imp 25419 89
all 25420
imp 25421 89
imp 25335 3216
imp 25422 25423
spec 10393 5917 10394
spec 25424 1 25425
= 5917 5917
spec 25416 5 3158
refl 5917
law 25429
mp 25427 25428 25430
intro 25431
mp 25418 25426 25432
mp 25322 25433 3158
mp 3206 25414 25434
imp 24100 273
imp 1069 25436
all 25437
all 25438
imp 25439 89
imp 17685 25440
imp 25441 89
imp 25442 89
all 25443
imp 25444 89
imp 25445 89
all 25446
imp 25447 89
= 634 23657
imp 25449 89
all 25450
imp 25451 89
* 1 23657
+ 25453 127
= 5 25454
imp 25455 89
all 25456
imp 25457 89
imp 25458 89
imp 25452 25459
imp 25460 89
= 127 23759
imp 25462 89
all 25463
imp 25464 89
imp 25465 89
imp 23757 25466
imp 25467 89
= 112 23759
imp 25469 89
all 25470
imp 25471 89
imp 25472 89
imp 23757 25473
imp 25474 89
imp 25468 25475
imp 1472 25476
all 25477
all 25478
imp 25479 89
imp 25461 25480
imp 25481 89
imp 25482 89
all 25483
imp 14566 488
imp 235 25485
all 25486
imp 7240 569
imp 235 25488
all 25489
s 14587
= 169 25491
imp 25492 89
all 25493
imp 25494 89
* 1 25491
+ 25496 17
= 5 25497
imp 25498 89
all 25499
imp 25500 89
imp 25501 89
imp 25495 25502
imp 25503 89
= 274 593
imp 25505 89
all 25506
imp 25507 89
imp 25508 89
imp 590 25509
imp 25510 89
imp 25511 607
imp 1069 25512
all 25513
all 25514
imp 25515 89
imp 25504 25516
imp 25517 89
imp 25518 89
all 25519
imp 25520 89
imp 354 25521
imp 25490 25522
imp 565 25523
imp 354 440
imp 235 25525
all 25526
= 5 12420
imp 25528 89
all 25529
imp 25530 89
imp 25531 89
imp 12419 25532
imp 25533 89
= 584 764
imp 25535 89
all 25536
imp 25537 89
imp 25538 89
imp 761 25539
imp 25540 89
= 112 764
imp 25542 89
all 25543
imp 25544 89
imp 25545 89
imp 761 25546
imp 25547 89
imp 25541 25548
imp 583 25549
all 25550
all 25551
imp 25552 89
imp 25534 25553
imp 25554 89
imp 25555 89
all 25556
imp 25557 89
imp 436 25558
imp 25527 25559
imp 432 25560
all 25561
spec 623 1 3158
spec 622 5 25563
spec 25562 112 25564
spec 25524 17 25565
mp 319 25566 3158
mp 25487 25567 3158
= 25331 17
imp 25569 89
all 25570
imp 25571 89
= 113 1871
imp 25573 89
all 25574
imp 25575 89
= 128 14312
imp 25577 89
all 25578
imp 25579 89
+ 14312 1
= 25581 5
imp 25582 89
all 25583
imp 25584 89
imp 25585 707
imp 25580 25586
spec 6180 8246 6181
spec 25587 5 25588
+ 17 274
= 25590 8246
spec 25574 274 3158
spec 5866 274 5867
mp 25591 25592 25593
intro 25594
mp 25576 25589 25595
mp 25572 25596 3158
mp 117 25568 25597
= 2256 1040
imp 25599 89
all 25600
imp 25601 89
+ 1045 584
= 17 25603
imp 25604 89
all 25605
imp 25606 89
imp 25607 89
imp 25602 25608
imp 25609 89
imp 24123 273
imp 1034 25611
all 25612
all 25613
imp 25614 89
imp 25610 25615
imp 25616 89
imp 25617 89
all 25618
imp 25619 89
imp 25620 89
all 25621
imp 25622 89
spec 25621 1 3158
imp 804 25475
imp 1472 25625
all 25626
all 25627
imp 25628 89
imp 25461 25629
imp 25630 89
spec 25443 17 3158
mp 25461 3158 3158
= 274 24032
imp 25634 89
all 25635
imp 25636 89
imp 25637 89
imp 24030 25638
imp 25639 89
= 127 24032
imp 25641 89
all 25642
imp 25643 89
imp 25644 89
imp 24030 25645
imp 25646 89
imp 25640 25647
imp 9545 25648
= 274 764
imp 25650 89
all 25651
imp 25652 89
imp 25653 89
imp 761 25654
imp 25655 89
imp 25541 25656
imp 1034 25657
all 25658
spec 25659 5 3158
spec 25649 1 25660
mp 1472 25661 3158
* 373 795
s 25663
= 7 25664
imp 25665 89
all 25666
imp 25667 89
* 1 25664
+ 25669 5
= 994 25670
imp 25671 89
all 25672
imp 25673 89
imp 25674 89
imp 25668 25675
imp 25676 89
imp 25677 25640
imp 9545 25678
imp 24123 25541
imp 1034 25680
all 25681
spec 25682 5 3158
spec 25679 1 25683
mp 1472 25684 3158
mp 804 25685 3158
mp 25468 25662 25686
intro 25687
intro 25688
gen 25689
gen 25690
mp 25628 25633 25691
intro 25692
mp 25631 25632 25693
intro 25694
mp 25445 25624 25695
intro 25696
intro 25697
mp 25479 3158 3158
intro 25699
intro 25700
mp 25481 3158 25701
intro 25702
dne 25703
mp 25479 25698 25704
intro 25705
intro 25633
intro 25707
mp 25481 3158 25708
intro 25709
dne 25710
mp 25461 25706 25711
intro 25712
mp 25482 25713 3158
mp 25623 3158 25714
intro 25715
gen 25716
mp 25484 25598 25717
intro 25718
dne 25719
mp 25448 3158 25720
intro 25721
gen 25722
mp 25365 25435 25723
intro 25724
dne 25725
intro 25726
mp 25322 3158 3158
intro 25728
intro 25729
mp 25324 3158 25730
intro 25731
dne 25732
mp 25322 25727 25733
intro 25734
mp 25318 3158 3158
intro 25736
intro 25737
mp 25324 3158 25738
intro 25739
dne 25740
mp 25318 25735 25741
intro 25742
mp 25325 3158 3158
intro 25744
intro 25745
mp 25327 3158 25746
intro 25747
dne 25748
mp 25325 25743 25749
intro 25750
mp 235 3158 3158
intro 25752
intro 25753
mp 25327 3158 25754
intro 25755
dne 25756
mp 235 25751 25757
intro 25758
mp 25328 25759 3158
mp 25359 3158 25760
intro 25761
gen 25762
mp 25330 25346 25763
intro 25764
dne 25765
gen 25766
gen 25767
gen 25768
gen 25769
mp 788 25315 25770
intro 25771
= 169 127
imp 25773 89
all 25774
imp 25775 89
imp 771 25475
imp 25776 25777
all 25778
all 25779
imp 25780 89
all 25781
imp 25782 89
imp 354 25783
all 25784
spec 25784 5 3158
mp 4273 25786 4405
intro 25787
= 169 633
imp 25789 89
all 25790
imp 25791 89
imp 25792 25777
all 25793
all 25794
imp 25795 89
all 25796
imp 25797 89
imp 495 25798
imp 25784 25799
all 25800
imp 258 723
all 25802
all 25803
imp 25804 89
all 25805
imp 25806 89
imp 17021 25807
ind 25784
= 0 266
imp 25810 89
all 25811
imp 25812 89
imp 25813 89
imp 264 25814
imp 25815 89
imp 23766 25816
imp 258 25817
all 25818
all 25819
spec 25805 0 3158
mp 25820 25821 24724
intro 25822
intro 25823
mp 25808 25809 25824
mp 354 3158 3158
imp 804 607
imp 9614 25827
all 25828
all 25829
imp 25830 89
all 25831
imp 25832 89
imp 24039 89
all 25834
imp 771 89
all 25836
imp 25837 89
= 795 266
imp 25839 89
all 25840
imp 25841 89
imp 25842 89
imp 264 25843
imp 25844 89
imp 25845 89
all 25846
imp 25847 89
all 25848
spec 410 274 3158
spec 25849 127 25850
spec 25838 5 25851
imp 24100 25548
imp 865 25853
all 25854
all 25855
imp 25856 89
all 25857
imp 25858 89
* 633 274
s 25860
= 169 25861
imp 25862 89
all 25863
imp 25864 89
* 1 25861
+ 25866 17
= 5 25867
imp 25868 89
all 25869
imp 25870 89
imp 25871 89
imp 25865 25872
imp 25873 89
imp 25656 25548
imp 755 25875
all 25876
all 25877
imp 25878 89
imp 25874 25879
imp 25880 89
imp 25881 89
all 25882
= 59 584
imp 25884 89
all 25885
imp 25886 89
imp 14566 25887
imp 235 25888
all 25889
* 635 584
s 25891
= 169 25892
imp 25893 89
all 25894
imp 25895 89
* 1 25892
+ 25897 17
= 5 25898
imp 25899 89
all 25900
imp 25901 89
imp 25902 89
imp 25896 25903
imp 25904 89
= 584 797
imp 25906 89
all 25907
imp 25908 89
imp 25909 89
imp 794 25910
imp 25911 89
= 112 797
imp 25913 89
all 25914
imp 25915 89
imp 25916 89
imp 794 25917
imp 25918 89
imp 25912 25919
imp 1472 25920
all 25921
all 25922
imp 25923 89
imp 25905 25924
imp 25925 89
imp 25926 89
all 25927
imp 25928 89
imp 14566 25929
imp 25890 25930
imp 3133 25931
= 59 591
imp 25933 89
all 25934
imp 25935 89
imp 354 25936
imp 235 25937
all 25938
= 5 25150
imp 25940 89
all 25941
imp 25942 89
imp 25943 89
imp 25149 25944
imp 25945 89
= 591 24093
imp 25947 89
all 25948
imp 25949 89
imp 25950 89
imp 24091 25951
imp 25952 89
= 112 24093
imp 25954 89
all 25955
imp 25956 89
imp 25957 89
imp 24091 25958
imp 25959 89
imp 25953 25960
imp 583 25961
all 25962
all 25963
imp 25964 89
imp 25946 25965
imp 25966 89
imp 25967 89
all 25968
imp 25969 89
imp 7240 25970
imp 25939 25971
imp 4463 25972
all 25973
= 762 593
imp 25975 89
all 25976
imp 25977 89
imp 25978 89
imp 590 25979
imp 25980 89
imp 25981 607
imp 583 25982
all 25983
all 25984
imp 25985 89
imp 579 25986
imp 25987 89
imp 25988 89
all 25989
imp 25990 89
imp 354 25991
imp 572 25992
imp 565 25993
all 25994
all 25995
spec 623 5 3158
spec 25996 112 25997
spec 25974 17 25998
spec 25932 1 25999
mp 432 26000 3158
imp 11432 25887
imp 235 26002
spec 26003 1 3158
mp 235 26004 3158
imp 3206 108
imp 17631 26006
spec 124 112 3537
spec 26007 274 26008
mp 436 26009 3158
mp 8233 26010 3158
mp 7240 26005 26011
intro 26012
intro 26013
gen 26014
mp 443 26001 26015
= 3377 127
imp 26017 89
all 26018
imp 26019 89
imp 12306 108
imp 10345 26021
spec 124 584 3537
spec 26022 112 26023
* 633 591
s 26025
= 7 26026
imp 26027 89
all 26028
imp 26029 89
* 1 26026
+ 26031 5
= 762 26032
imp 26033 89
all 26034
imp 26035 89
imp 26036 89
imp 26030 26037
imp 26038 89
imp 26039 11465
imp 804 11483
all 26041
= 8 994
imp 26043 89
all 26044
imp 26045 89
imp 25138 26046
all 26047
all 26048
spec 628 584 3158
spec 26049 274 26050
spec 26042 17 26051
spec 26040 1 26052
mp 24039 26053 3158
mp 11432 26024 26054
mp 26020 26055 3158
mp 436 26016 26056
imp 24123 25919
imp 2781 26058
all 26059
all 26060
imp 26061 89
all 26062
imp 26063 89
spec 26062 1 3158
= 5 274
imp 26066 89
= 584 25251
imp 26068 89
all 26069
imp 26070 89
imp 26071 89
imp 25250 26072
imp 26073 89
= 127 25251
imp 26075 89
all 26076
imp 26077 89
imp 26078 89
imp 25250 26079
imp 26080 89
imp 26074 26081
imp 3563 26082
= 274 24093
imp 26084 89
all 26085
imp 26086 89
imp 26087 89
imp 24091 26088
imp 26089 89
imp 25953 26090
imp 1069 26091
all 26092
spec 26093 5 3158
spec 26083 1 26094
mp 755 26095 3158
* 373 994
s 26097
= 7 26098
imp 26099 89
all 26100
imp 26101 89
* 1 26098
+ 26103 5
= 1135 26104
imp 26105 89
all 26106
imp 26107 89
imp 26108 89
imp 26102 26109
imp 26110 89
imp 26111 26074
imp 3563 26112
imp 24147 25953
imp 1069 26114
all 26115
spec 26116 5 3158
spec 26113 1 26117
mp 755 26118 3158
mp 24100 26119 3158
mp 25656 26096 26120
intro 26121
spec 24239 274 24240
spec 24246 274 24247
mp 865 26124 3158
mp 16679 26123 26125
mp 26067 26126 3158
mp 755 26122 26127
mp 25548 3158 26128
intro 26129
* 6 762
s 26131
= 169 26132
imp 26133 89
all 26134
imp 26135 89
* 1 26132
+ 26137 17
= 127 26138
imp 26139 89
all 26140
imp 26141 89
imp 26142 89
imp 26136 26143
imp 26144 89
subst 3717 5 274 3158 3875
* 861 795
s 26147
= 7 26148
imp 26149 89
all 26150
imp 26151 89
* 1 26148
+ 26153 5
= 994 26154
imp 26155 89
all 26156
imp 26157 89
imp 26158 89
imp 26152 26159
imp 26160 89
* 1038 762
s 26162
= 7 26163
imp 26164 89
all 26165
imp 26166 89
* 1 26163
+ 26168 5
= 127 26169
imp 26170 89
all 26171
imp 26172 89
imp 26173 89
imp 26167 26174
imp 26175 89
= 634 26148
imp 26177 89
all 26178
imp 26179 89
+ 26153 127
= 994 26181
imp 26182 89
all 26183
imp 26184 89
imp 26185 89
imp 26180 26186
imp 26187 89
* 1038 994
s 26189
= 1002 26190
imp 26191 89
all 26192
imp 26193 89
* 1 26190
+ 26195 274
= 1135 26196
imp 26197 89
all 26198
imp 26199 89
imp 26200 89
imp 26194 26201
imp 26202 89
= 7 26190
imp 26204 89
all 26205
imp 26206 89
+ 26195 5
= 1135 26208
imp 26209 89
all 26210
imp 26211 89
imp 26212 89
imp 26207 26213
imp 26214 89
imp 26215 11555
imp 26203 26216
* 1003 1135
s 26218
= 169 26219
imp 26220 89
all 26221
imp 26222 89
* 1 26219
+ 26224 17
= 1256 26225
imp 26226 89
all 26227
imp 26228 89
imp 26229 89
imp 26223 26230
imp 26231 89
= 7 26219
imp 26233 89
all 26234
imp 26235 89
+ 26224 5
= 1256 26237
imp 26238 89
all 26239
imp 26240 89
imp 26241 89
imp 26236 26242
imp 26243 89
imp 26244 104
imp 26232 26245
all 26246
* 373 1256
s 26248
= 169 26249
imp 26250 89
all 26251
imp 26252 89
* 1 26249
+ 26254 17
= 1219 26255
imp 26256 89
all 26257
imp 26258 89
imp 26259 89
imp 26253 26260
imp 26261 89
= 7 26249
imp 26263 89
all 26264
imp 26265 89
+ 26254 5
= 1219 26267
imp 26268 89
all 26269
imp 26270 89
imp 26271 89
imp 26266 26272
imp 26273 89
imp 26274 104
imp 26262 26275
all 26276
all 26277
= 1248 534
imp 26279 89
all 26280
imp 26281 89
imp 26282 89
imp 532 26283
imp 26284 89
= 1248 689
imp 26286 89
all 26287
imp 26288 89
imp 26289 89
imp 688 26290
imp 26291 89
imp 26292 104
imp 26285 26293
all 26294
all 26295
all 26296
spec 702 795 3158
spec 26297 762 26298
spec 26278 274 26299
spec 26247 112 26300
spec 26217 1 26301
mp 26188 26302 3158
mp 26161 26303 3158
subst 26176 112 1 26304 3158
intro 26305
* 6 994
s 26307
= 169 26308
imp 26309 89
all 26310
imp 26311 89
* 1 26308
+ 26313 17
= 1135 26314
imp 26315 89
all 26316
imp 26317 89
imp 26318 89
imp 26312 26319
imp 26320 89
subst 3691 274 5 26146 3693
subst 26321 5 274 26322 3158
mp 26161 26306 26323
subst 26145 274 5 26146 26324
mp 25548 3158 26325
intro 26326
mp 26067 26130 26327
intro 26328
dne 26329
intro 26330
intro 26331
gen 26332
gen 26333
mp 25856 26065 26334
intro 26335
intro 26336
mp 25878 3158 3158
intro 26338
intro 26339
mp 25880 3158 26340
intro 26341
dne 26342
mp 25878 26337 26343
intro 26344
mp 25874 3158 3158
intro 26346
intro 26347
mp 25880 3158 26348
intro 26349
dne 26350
mp 25874 26345 26351
intro 26352
mp 25881 26353 3158
mp 26064 3158 26354
intro 26355
gen 26356
mp 25883 26057 26357
intro 26358
dne 26359
mp 25859 3158 26360
intro 26361
gen 26362
mp 25835 25852 26363
intro 26364
dne 26365
mp 25833 3158 26366
intro 26367
gen 26368
mp 25782 25826 26369
intro 26370
dne 26371
intro 26372
mp 495 3541 3158
mp 354 26373 26374
intro 26375
intro 26376
gen 26377
mp 25801 25825 26378
mp 25785 25788 26379
intro 26380
intro 26381
intro 26382
gen 26383
gen 26384
gen 26385
gen 26386
mp 736 25772 26387
intro 26388
+ 542 5
= 26390 274
imp 26391 89
all 26392
imp 26393 89
imp 26394 89
imp 688 26395
imp 26396 89
+ 542 17
= 26398 274
imp 26399 89
all 26400
imp 26401 89
imp 26402 89
imp 532 26403
imp 26404 89
= 737 25861
imp 26406 89
all 26407
imp 26408 89
* 25861 1
+ 26410 112
= 26411 584
imp 26412 89
all 26413
imp 26414 89
imp 26415 89
imp 26409 26416
imp 26417 89
= 7 25861
imp 26419 89
all 26420
imp 26421 89
+ 26410 5
= 26423 584
imp 26424 89
all 26425
imp 26426 89
imp 26427 89
imp 26422 26428
imp 26429 89
imp 26430 3984
imp 26418 26431
* 25892 1
+ 26433 17
= 26434 591
imp 26435 89
all 26436
imp 26437 89
imp 26438 89
imp 25896 26439
imp 26440 89
= 7 25892
imp 26442 89
all 26443
imp 26444 89
+ 26433 5
= 26446 591
imp 26447 89
all 26448
imp 26449 89
imp 26450 89
imp 26445 26451
imp 26452 89
imp 26453 104
imp 26441 26454
all 26455
= 659 762
imp 26457 89
all 26458
imp 26459 89
imp 26460 89
imp 658 26461
imp 26462 89
= 379 762
imp 26464 89
all 26465
imp 26466 89
imp 26467 89
imp 377 26468
imp 26469 89
imp 26470 104
imp 26463 26471
all 26472
all 26473
spec 678 127 3158
spec 26474 259 26475
spec 26456 5 26476
spec 26432 1 26477
+ 25866 5
= 584 26479
imp 26480 89
all 26481
imp 26482 89
imp 26483 89
imp 26422 26484
imp 26485 89
imp 26486 26430
* 586 1
+ 26488 5
= 26489 591
imp 26490 89
all 26491
imp 26492 89
imp 26493 89
imp 590 26494
imp 26495 89
imp 600 26496
all 26497
= 762 266
imp 26499 89
all 26500
imp 26501 89
imp 26502 89
imp 264 26503
imp 26504 89
= 393 762
imp 26506 89
all 26507
imp 26508 89
imp 26509 89
imp 264 26510
imp 26511 89
imp 26505 26512
all 26513
all 26514
spec 683 127 3158
spec 26515 112 26516
spec 26498 17 26517
spec 26487 5 26518
mp 541 26519 3158
mp 26405 26478 26520
spec 26487 1 26518
mp 696 26522 3158
mp 26397 26521 26523
intro 26524
intro 26525
gen 26526
gen 26527
gen 26528
gen 26529
gen 26530
mp 703 26389 26531
intro 26532
mp 264 3158 3158
intro 26534
intro 26535
mp 272 3158 26536
intro 26537
dne 26538
mp 264 3158 26539
mp 270 3158 3158
intro 26541
intro 26542
mp 272 3158 26543
intro 26544
dne 26545
spec 26400 1 3158
* 500 5
+ 26548 17
= 26549 1
subst 8148 127 266 3158 8150
= 26549 42
= 542 533
spec 66 260 3158
spec 26553 1 26554
refl 393
law 26556
subst 26552 392 265 26555 26557
subst 26550 266 127 26551 26558
mp 394 26547 26559
intro 26560
mp 26402 3158 26561
intro 26562
gen 26563
mp 269 26546 26564
intro 26565
dne 26566
mp 397 26540 26567
intro 26568
intro 26569
gen 26570
gen 26571
gen 26572
gen 26573
mp 684 26533 26574
intro 26575
imp 645 89
all 26577
+ 640 17
= 641 26579
= 6484 5865
imp 26581 19158
spec 22758 17 22759
spec 26582 640 26583
+ 12124 127
= 26585 1
+ 19625 112
+ 12124 112
= 26587 26588
imp 354 3984
imp 121 26590
spec 214 5 3158
spec 26591 1 26592
= 737 635
imp 26594 89
all 26595
imp 26596 89
+ 1476 112
= 26598 584
+ 19625 127
= 26600 584
imp 26601 204
imp 26599 26602
imp 18154 26603
+ 1073 127
= 26605 591
+ 20515 274
= 26607 591
imp 26608 204
imp 26606 26609
imp 18252 26610
all 26611
= 2256 1003
imp 26613 89
all 26614
imp 26615 89
+ 1039 274
= 26617 762
+ 20364 17
= 26619 762
imp 26620 204
imp 26618 26621
imp 26616 26622
all 26623
all 26624
+ 1004 112
= 26626 795
* 1003 1
+ 26628 17
= 26629 795
imp 26630 204
imp 26627 26631
imp 7469 26632
all 26633
all 26634
all 26635
= 641 994
= 644 994
imp 26638 204
imp 26637 26639
imp 639 26640
all 26641
all 26642
all 26643
all 26644
spec 653 274 3158
spec 26645 127 26646
spec 26636 17 26647
spec 26625 112 26648
spec 26612 1 26649
spec 26604 5 26650
mp 26597 26651 3158
mp 645 26652 3158
mp 642 26653 3158
mp 108 26593 26654
= 26585 584
= 26587 584
imp 26657 354
imp 26656 26658
imp 9137 26659
+ 1073 274
= 26661 591
+ 20515 127
= 26663 591
imp 26664 204
imp 26662 26665
imp 9219 26666
all 26667
+ 1039 584
= 26669 762
imp 26670 26621
imp 18417 26671
all 26672
all 26673
spec 26636 112 26647
spec 26674 17 26675
spec 26668 5 26676
spec 26660 1 26677
mp 639 26678 3158
mp 642 26679 3158
mp 645 26680 3158
mp 204 26655 26681
subst 3717 5 1 26682 3875
subst 4054 1 5 26683 4102
refl 26579
law 26685
subst 26589 5 1 26684 26686
= 1 26598
refl 644
law 26689
subst 26688 644 274 3158 26690
subst 12730 644 26579 26687 26691
subst 26586 274 26579 26692 3158
mp 26580 26584 26693
mp 12038 3158 26694
intro 26695
gen 26696
mp 26578 3158 26697
intro 26698
dne 26699
mp 37 3158 26700
intro 26701
gen 26702
mp 662 3158 26703
intro 26704
dne 26705
intro 26706
mp 670 3158 3158
intro 26708
intro 26709
mp 672 3158 26710
intro 26711
dne 26712
mp 670 26707 26713
intro 26714
mp 377 3158 3158
intro 26716
intro 26717
mp 672 3158 26718
intro 26719
dne 26720
mp 377 26715 26721
intro 26722
mp 673 26723 3158
intro 26724
mp 663 3158 3158
intro 26726
intro 26727
mp 665 3158 26728
intro 26729
dne 26730
mp 663 26725 26731
intro 26732
mp 658 3158 3158
intro 26734
intro 26735
mp 665 3158 26736
intro 26737
dne 26738
mp 658 26733 26739
intro 26740
mp 666 26741 3158
intro 26742
intro 26743
gen 26744
gen 26745
gen 26746
gen 26747
mp 679 26576 26748
intro 26749
s 26585
+ 26751 1
= 26752 26585
imp 26753 89
all 26754
imp 26755 89
spec 181 641 3158
+ 26598 1
= 26758 26585
imp 26759 89
all 26760
imp 26761 89
= 26752 26598
imp 26763 89
all 26764
imp 26765 89
+ 12465 274
s 26767
+ 26768 1
+ 6528 127
= 26769 26770
imp 26771 89
all 26772
imp 26773 89
+ 26770 1
= 26775 5
imp 26776 89
all 26777
imp 26778 89
= 26769 5
imp 26780 89
all 26781
imp 26782 89
imp 26779 26783
imp 26774 26784
* 1038 127
+ 26786 584
s 26787
+ 26788 1
= 26789 17
imp 26790 89
all 26791
imp 26792 89
= 26789 5
imp 26794 89
all 26795
imp 26796 89
imp 108 26797
imp 26793 26798
all 26799
s 641
spec 125 26801 3158
spec 26800 644 26802
spec 26785 641 26803
+ 12124 635
+ 26805 1
= 26806 26598
imp 26807 89
all 26808
imp 26809 89
= 26752 26805
imp 26811 89
all 26812
imp 26813 89
+ 12465 861
= 26769 26815
imp 26816 89
all 26817
imp 26818 89
+ 26815 1
= 26820 5
imp 26821 89
all 26822
imp 26823 89
imp 26824 26783
imp 26819 26825
+ 640 633
spec 26800 26827 26802
spec 26826 644 26828
+ 12124 633
+ 26830 1
= 26831 26805
imp 26832 89
all 26833
imp 26834 89
= 26752 26830
imp 26836 89
all 26837
imp 26838 89
+ 12465 635
= 26769 26840
imp 26841 89
all 26842
imp 26843 89
+ 26840 1
= 26845 5
imp 26846 89
all 26847
imp 26848 89
imp 26849 26783
imp 26844 26850
+ 640 373
spec 26800 26852 26802
spec 26851 26827 26853
= 26801 26852
= 26751 1
imp 26856 26783
spec 110 26801 3158
spec 26857 26852 26858
= 1 26830
addS 640 112
law 26861
refl 26852
law 26863
subst 26860 26852 26801 26862 26864
mp 26855 26859 26865
mp 26839 26854 26866
+ 12124 1
= 26868 12124
imp 26869 89
all 26870
imp 26871 89
+ 12465 1
= 26873 12465
imp 26874 89
all 26875
imp 26876 89
+ 12465 5
= 26845 26878
imp 26879 89
all 26880
imp 26881 89
imp 14561 26882
imp 26877 26883
+ 26786 1
= 26885 26786
imp 26886 89
all 26887
imp 26888 89
+ 26786 17
+ 26890 1
+ 26786 5
= 26891 26892
imp 26893 89
all 26894
imp 26895 89
imp 108 26896
imp 26889 26897
all 26898
+ 24411 1
= 26900 112
imp 26901 89
all 26902
imp 26903 89
+ 24411 17
+ 26905 1
= 26906 135
imp 26907 89
all 26908
imp 26909 89
imp 108 26910
imp 26904 26911
all 26912
all 26913
spec 144 640 3158
spec 26914 640 26915
spec 26899 373 26916
spec 26884 633 26917
spec 92 640 3158
mp 26872 26918 26919
mp 639 26920 3158
mp 26835 26867 26921
mp 26814 26829 26922
+ 1476 1
= 26924 26598
imp 26925 89
all 26926
imp 26927 89
= 26806 1476
imp 26929 89
all 26930
imp 26931 89
= 26820 6528
imp 26933 89
all 26934
imp 26935 89
= 6529 5
imp 26937 89
all 26938
imp 26939 89
imp 26940 26824
imp 26936 26941
+ 26786 1038
+ 26943 1
= 26944 17
imp 26945 89
all 26946
imp 26947 89
= 26944 5
imp 26949 89
all 26950
imp 26951 89
imp 108 26952
imp 26948 26953
all 26954
spec 125 26827 3158
spec 26955 643 26956
spec 26942 644 26957
* 635 168
+ 26959 1
= 26960 1476
imp 26961 89
all 26962
imp 26963 89
= 26806 26959
imp 26965 89
all 26966
imp 26967 89
* 861 373
= 26820 26969
imp 26970 89
all 26971
imp 26972 89
+ 26969 1
= 26974 5
imp 26975 89
all 26976
imp 26977 89
imp 26978 26824
imp 26973 26979
* 633 6
spec 26955 26981 26956
spec 26980 643 26982
= 26827 26981
= 26805 1
imp 26985 26824
spec 110 26827 3158
spec 26986 26981 26987
= 1 26959
mulS 633 5
law 26990
refl 26981
law 26992
subst 26989 26981 26827 26991 26993
mp 26984 26988 26994
mp 26968 26983 26995
= 26974 1073
imp 26997 89
all 26998
imp 26999 89
imp 3690 27000
imp 12464 27001
= 1197 1038
imp 27003 89
all 27004
imp 27005 89
= 6538 1039
imp 27007 89
all 27008
imp 27009 89
imp 108 27010
imp 27006 27011
all 27012
* 1003 17
+ 27014 1
= 27015 148
imp 27016 89
all 27017
imp 27018 89
imp 108 27019
imp 9475 27020
all 27021
all 27022
spec 157 633 3158
spec 27023 633 27024
spec 27013 6 27025
spec 27002 1 27026
mp 12460 27027 12498
mp 186 27028 3158
mp 26964 26996 27029
mp 26932 26958 27030
= 644 644
spec 26926 17 3158
mp 27032 27033 26690
intro 27034
mp 26928 27031 27035
mp 26810 26923 27036
mp 26766 26804 27037
= 644 641
= 26598 1
imp 27040 26779
spec 110 644 3158
spec 27041 641 27042
= 1 26585
refl 641
law 27045
subst 27044 641 274 3158 27046
subst 27040 274 641 27047 3158
mp 27039 27043 27048
mp 26762 27038 27049
mp 26756 26757 27050
intro 27051
mp 186 27052 23288
intro 27053
dne 27054
intro 27055
intro 27056
intro 27057
gen 27058
gen 27059
gen 27060
gen 27061
gen 27062
gen 27063
mp 654 26750 27064
intro 27065
imp 4054 89
spec 210 1 3158
spec 209 5 27068
mp 204 27069 16827
subst 4054 1 5 3158 4102
mp 104 10202 27071
mp 108 3158 27072
intro 27073
mp 27067 27070 27074
intro 27075
gen 27076
gen 27077
mp 632 27066 27078
intro 27079
+ 5 265
= 27081 127
spec 17629 265 3158
* 5 500
+ 17 27084
= 27085 1
spec 4196 265 4197
subst 27086 266 127 26551 27087
mp 27082 27083 27088
intro 27089
mp 17631 3158 27090
intro 27091
gen 27092
mp 269 26546 27093
intro 27094
dne 27095
intro 27096
gen 27097
gen 27098
gen 27099
gen 27100
mp 629 27080 27101
intro 27102
* 6 274
s 27104
* 27105 1
* 25861 17
s 27107
= 27106 27108
imp 27109 89
all 27110
imp 27111 89
imp 3848 27112
all 27113
imp 27114 89
all 27115
imp 204 440
imp 235 27117
all 27118
* 6 584
s 27120
* 27121 1
* 24026 17
s 27123
= 27122 27124
imp 27125 89
all 27126
imp 27127 89
imp 495 27128
all 27129
imp 27130 89
all 27131
imp 27132 89
imp 27119 27133
imp 432 27134
spec 514 17 3158
spec 27135 5 27136
mp 565 27137 3158
mp 572 27138 3158
+ 25866 112
= 5 27140
imp 27141 89
all 27142
imp 27143 89
imp 27144 89
imp 26409 27145
imp 27146 89
imp 771 25548
imp 755 27148
all 27149
all 27150
imp 27151 89
imp 27147 27152
imp 27153 89
imp 27154 89
all 27155
imp 27156 89
s 26548
* 499 274
+ 27159 17
* 27158 27160
+ 274 27161
= 27162 534
imp 27163 89
all 27164
imp 27165 89
imp 27166 89
imp 532 27167
imp 27168 89
* 25892 112
s 27170
* 25891 591
+ 27172 127
* 27171 27173
+ 591 27174
= 27175 593
imp 27176 89
all 27177
imp 27178 89
imp 27179 89
imp 590 27180
imp 27181 89
imp 600 27182
imp 583 27183
all 27184
all 27185
imp 27186 89
imp 27169 27187
imp 27188 89
s 392
* 259 127
+ 27191 5
* 27190 27192
+ 127 27193
spec 27155 27194 3158
= 25 499
imp 27196 89
all 27197
imp 27198 89
imp 121 24245
spec 175 5 3158
spec 27200 259 27201
= 128 499
imp 27203 89
all 27204
imp 27205 89
imp 3206 121
imp 8223 27207
spec 6745 112 6746
spec 27208 259 27209
mp 8219 27210 3158
= 17240 499
imp 27212 89
all 27213
imp 27214 89
= 2262 17277
imp 27216 89
all 27217
imp 27218 89
imp 17286 3206
imp 27219 27220
spec 3219 4172 3220
spec 27221 259 27222
= 112 4172
imp 11555 3206
spec 110 112 3158
spec 27225 4172 27226
= 1 4252
spec 56 112 3158
refl 4172
law 27230
subst 27228 4172 112 27229 27231
mp 27224 27227 27232
mp 17239 27223 27233
= 17278 640
imp 27235 89
all 27236
imp 27237 89
imp 3206 27238
imp 19488 27239
= 231 635
imp 27241 89
all 27242
imp 27243 89
= 17303 1476
imp 27245 89
all 27246
imp 27247 89
imp 108 27248
imp 27244 27249
all 27250
spec 17311 168 17312
spec 27251 112 27252
spec 27240 112 27253
mp 19484 27254 19497
spec 92 112 3158
mp 18608 27255 27256
mp 27215 27234 27257
mp 27206 27211 27258
mp 27199 27202 27259
mp 532 3158 27260
* 1 27192
+ 27262 127
* 27263 260
+ 27264 5
= 27194 27265
spec 27164 27263 3158
s 542
* 27268 27160
+ 274 27269
* 1 27160
+ 27271 274
* 27272 500
+ 27273 17
= 27270 27274
s 26410
* 25860 584
+ 27277 5
* 27276 27278
+ 584 27279
* 1 27278
+ 27281 584
* 27282 25861
+ 27283 5
= 27280 27284
all 27285
s 26433
* 25891 17
+ 27288 5
* 27287 27289
+ 17 27290
* 1 27289
+ 27292 17
* 27293 25892
+ 27294 5
= 27291 27295
all 27296
all 27297
spec 527 259 3158
spec 27298 127 27299
spec 27286 5 27300
spec 27275 1 27301
mp 27266 27267 27302
intro 27303
mp 27166 27261 27304
intro 27305
mp 27169 3158 27306
= 26488 27174
imp 27308 89
all 27309
imp 27310 89
* 25113 1
= 27312 5
imp 27313 89
all 27314
imp 27315 89
= 11089 25150
imp 27317 89
all 27318
imp 27319 89
imp 27320 89
imp 25149 27321
imp 27322 89
imp 27316 27323
imp 25157 27324
+ 27277 112
* 27108 27326
= 169 25159
imp 27328 89
all 27329
imp 27330 89
+ 25164 17
= 795 27332
imp 27333 89
all 27334
imp 27335 89
imp 27336 89
imp 27331 27337
imp 27338 89
* 25159 1
= 27340 5
imp 27341 89
all 27342
imp 27343 89
+ 795 5
= 27345 27332
imp 27346 89
all 27347
imp 27348 89
imp 27349 89
imp 27331 27350
imp 27351 89
imp 27344 27352
imp 27339 27353
all 27354
= 169 25664
imp 27356 89
all 27357
imp 27358 89
+ 25669 17
= 994 27360
imp 27361 89
all 27362
imp 27363 89
imp 27364 89
imp 27359 27365
imp 27366 89
* 25664 1
= 27368 5
imp 27369 89
all 27370
imp 27371 89
+ 994 5
= 27373 27360
imp 27374 89
all 27375
imp 27376 89
imp 27377 89
imp 27359 27378
imp 27379 89
imp 27372 27380
imp 27367 27381
all 27382
all 27383
= 1135 534
imp 27385 89
all 27386
imp 27387 89
imp 27388 89
imp 532 27389
imp 27390 89
+ 1135 5
= 27392 534
imp 27393 89
all 27394
imp 27395 89
imp 27396 89
imp 532 27397
imp 27398 89
imp 546 27399
imp 27391 27400
all 27401
all 27402
all 27403
spec 560 584 3158
spec 27404 274 27405
spec 27384 5 27406
spec 27355 1 27407
spec 27325 27327 27408
mp 600 27409 3158
= 26488 27171
imp 27411 89
all 27412
imp 27413 89
* 861 591
s 27415
* 27416 127
s 27417
= 27312 27418
imp 27419 89
all 27420
imp 27421 89
* 27418 5
= 27312 27423
imp 27424 89
all 27425
imp 27426 89
imp 27422 27427
= 27340 17
imp 27429 89
all 27430
imp 27431 89
= 27340 69
imp 27433 89
all 27434
imp 27435 89
imp 27432 27436
all 27437
spec 339 27105 3158
spec 27438 27108 27439
spec 27428 27326 27440
* 6 591
s 27442
* 27443 1
= 27444 27418
imp 27445 89
all 27446
imp 27447 89
imp 3503 27448
spec 27449 5 3158
mp 583 27450 3158
mp 27414 27441 27451
mp 27311 27410 27452
intro 27453
intro 27454
gen 27455
gen 27456
mp 27186 27307 27457
intro 27458
mp 27189 27195 27459
intro 27460
mp 27157 3158 27461
intro 27462
gen 27463
mp 27116 27139 27464
intro 27465
dne 27466
intro 27467
intro 27468
intro 27469
gen 27470
gen 27471
gen 27472
gen 27473
mp 624 27103 27474
intro 27475
mp 532 3158 3158
intro 27477
intro 27478
mp 540 3158 27479
intro 27480
dne 27481
mp 532 3158 27482
mp 538 3158 3158
intro 27484
intro 27485
mp 540 3158 27486
intro 27487
dne 27488
+ 584 17
= 27490 27140
imp 27491 89
all 27492
imp 27493 89
= 26410 17
imp 27495 89
all 27496
+ 25897 127
= 1567 27498
imp 27499 89
all 27500
imp 27501 89
* 8 25861
+ 27503 112
= 27490 27504
spec 27500 8 3158
* 18 25892
+ 27507 127
= 5865 27508
* 5 25861
+ 27510 112
subst 22522 584 27511 3158 22631
* 17 25892
+ 27513 127
+ 27514 1
= 27515 27508
* 25892 5
= 1 27517
refl 26410
law 27519
subst 27518 26410 17 3158 27520
subst 8556 17 26410 27521 8934
+ 27514 27517
= 27523 1
* 1 20754
+ 275 112
+ 20755 27526
+ 5 27527
+ 4414 27528
+ 27525 27529
+ 1 27530
= 1 27508
= 27508 1
+ 20755 275
+ 5 27534
+ 4414 27535
+ 27525 27536
+ 1 27537
+ 27538 112
+ 20774 11556
+ 17 27540
+ 2406 27541
+ 21924 27542
+ 5 27543
+ 27544 127
= 27545 1
+ 27537 112
+ 1 27547
+ 27543 127
+ 5 27549
= 27550 8
= 27549 1
+ 27536 112
+ 27525 27553
+ 27542 127
+ 21924 27555
+ 21924 1
= 27556 27557
= 27555 1
+ 27535 112
+ 4414 27560
+ 27541 127
+ 2406 27562
+ 2406 1
= 27563 27564
= 27562 1
+ 27534 112
+ 5 27567
+ 27540 127
+ 17 27569
= 27570 25
+ 27540 1
+ 11556 1
+ 20774 27573
= 27572 27574
+ 20903 5
+ 27576 1
+ 20903 8
= 27577 27578
all 27579
spec 23 20755 3158
spec 27580 275 27581
spec 27575 112 27582
refl 27568
law 27584
subst 27571 27567 27527 27583 27585
+ 27541 1
+ 17 27572
= 27587 27588
spec 14368 27534 14369
spec 27589 112 27590
subst 27566 27568 27528 27586 27591
refl 27561
law 27593
subst 27565 27560 27528 27592 27594
+ 27542 1
+ 2406 27587
= 27596 27597
+ 14694 5
+ 27599 1
+ 14694 8
= 27600 27601
all 27602
spec 23 4414 3158
spec 27603 27535 27604
spec 27598 112 27605
subst 27559 27561 27529 27595 27606
refl 27554
law 27608
subst 27558 27553 27529 27607 27609
+ 27543 1
+ 21924 27596
= 27611 27612
+ 21931 5
+ 27614 1
+ 21931 8
= 27615 27616
all 27617
spec 23 27525 3158
spec 27618 27536 27619
spec 27613 112 27620
subst 27552 27554 27530 27610 27621
refl 27548
law 27623
subst 27551 27547 27530 27622 27624
+ 27544 1
+ 5 27611
= 27626 27627
spec 22 27537 14221
spec 27628 112 27629
subst 27546 27548 27531 27625 27630
= 27508 6484
= 27507 1
+ 20754 274
+ 51 27634
* 13 27635
+ 20747 584
+ 51 27637
* 12567 27638
= 27639 1
+ 27525 4414
+ 1 27641
+ 27642 27535
+ 21924 2406
+ 5 27644
+ 27645 27541
= 27646 1
+ 27641 27535
+ 1 27648
+ 27644 27541
+ 5 27650
= 27651 8
+ 27644 1
+ 21924 27564
= 27653 27654
spec 27618 4414 27619
spec 27655 27535 27656
refl 27649
law 27658
subst 27652 27648 27537 27657 27659
+ 27645 1
+ 5 27653
= 27661 27662
spec 22 27641 14221
spec 27663 27535 27664
subst 27647 27649 27538 27660 27665
* 1 27635
* 5 27635
+ 27667 27668
* 5 27638
* 17 27638
+ 27670 27671
= 27672 1
+ 27642 27668
+ 27645 27671
= 27675 27661
= 27671 1
* 5 27634
+ 2844 27678
* 17 27637
+ 14118 27680
= 27681 1
+ 5 27678
+ 17 27680
= 27684 25
+ 20747 1
* 17 27686
+ 20774 70
= 27687 27688
spec 14395 20754 14396
spec 27689 274 27690
refl 27683
law 27692
subst 27685 27678 27534 27691 27693
+ 1 27680
= 27681 27695
refl 27679
law 27697
subst 27696 2844 5 5549 27698
subst 27682 27683 27535 27694 27699
spec 14394 27634 14397
subst 27677 27679 27535 27700 27701
refl 27674
law 27703
subst 27676 27668 27535 27702 27704
+ 1 27671
= 27672 27706
= 27670 1
* 1 27634
+ 52 27709
* 5 27637
+ 2844 27711
= 27712 1
+ 1 27709
+ 5 27711
= 27715 8
* 5 27686
+ 21924 59
= 27717 27718
spec 73 20754 13673
spec 27719 274 27720
refl 27714
law 27722
subst 27716 27709 27641 27721 27723
+ 1 27711
= 27712 27725
refl 27710
law 27727
subst 27726 52 1 13666 27728
subst 27713 27714 27642 27724 27729
spec 13672 27634 13674
subst 27708 27710 27642 27730 27731
refl 27669
law 27733
subst 27707 27667 27642 27732 27734
subst 27673 27674 27643 27705 27735
* 12567 1
+ 59 70
= 27737 27738
spec 79 5 14180
spec 27739 27635 27740
subst 27640 27669 27643 27736 27741
subst 27640 27643 27538 27666 27742
* 13 25861
* 12567 25892
= 27745 27737
= 25892 1
+ 27634 51
+ 27637 51
= 27749 1
+ 20754 11364
+ 20747 231
+ 51 27686
= 27752 27753
+ 20776 8
+ 20776 1
+ 5 27756
= 27755 27757
all 27758
spec 34 20754 3158
spec 27759 51 27760
spec 27754 274 27761
+ 20754 5907
+ 20747 2593
= 27764 27686
refl 27763
law 27766
subst 27765 5907 11364 11369 27767
+ 27637 1
+ 20747 1204
= 27769 27770
+ 20776 5
+ 27772 1
= 27773 27755
all 27774
spec 23 20754 3158
spec 27775 274 27776
spec 27771 51 27777
subst 27750 27763 27751 27768 27778
subst 27750 27751 27635 27762 27779
s 27634
= 1 27749
+ 27634 0
s 27783
+ 27637 0
s 27785
= 27786 193
add0 27634
law 27788
refl 27784
law 27790
subst 27787 27783 27634 27789 27791
addS 27634 0
law 27793
subst 27750 27784 27781 27792 27794
refl 27748
law 27796
subst 27782 27748 27781 27795 27797
= 25892 193
= 25891 1
* 5893 274
* 11364 584
= 27802 1
+ 274 20754
spec 11367 20754 11368
+ 17277 20754
+ 16601 20747
+ 1 20747
= 27807 27808
spec 56 274 3158
refl 27806
law 27811
subst 27809 17277 274 27810 27812
= 21879 21881
spec 6476 127 6477
spec 27814 274 27815
subst 27803 27806 27804 27813 27816
subst 27803 27804 27634 27805 27817
= 25891 5641
= 635 1
= 1 5907
= 5907 1
= 5460 193
add0 127
law 27824
refl 6491
law 27826
subst 27823 6490 127 27825 27827
addS 127 0
law 27829
subst 27822 6491 633 27828 27830
refl 5905
law 27832
subst 27821 5905 633 27831 27833
subst 27820 5905 5893 5910 27834
refl 25860
law 27836
subst 27819 633 5893 27835 27837
subst 27800 27801 27634 27818 27838
refl 25861
law 27840
subst 27799 25860 27634 27839 27841
subst 27747 27781 27748 27798 27842
subst 27747 27748 27635 27780 27843
refl 27744
law 27845
subst 27746 25861 27635 27844 27846
= 27507 25897
spec 4196 1 4197
refl 27503
law 27850
subst 27848 8 13 27849 27851
subst 27633 27744 27636 27847 27852
subst 27633 27636 27538 27743 27853
refl 27504
law 27855
subst 27632 27503 27538 27854 27856
subst 27533 27539 27531 27631 27857
subst 27532 27504 27531 27858 27856
+ 27528 27642
+ 11556 127
+ 20774 27861
+ 17 27862
+ 27863 27645
= 27864 1
+ 4414 27527
+ 27525 27866
+ 1 27867
+ 5 27868
+ 2406 27862
+ 21924 27870
+ 5 27871
+ 17 27872
= 27873 1
+ 5 27867
+ 1 27875
+ 17 27871
+ 5 27877
= 27878 8
= 27877 1
+ 5 27866
+ 27525 27881
+ 17 27870
+ 21924 27883
= 27884 27557
+ 17 27564
+ 2406 25
= 27886 27887
+ 5 113
= 14366 27889
all 27890
spec 34 5 3158
spec 27891 4414 27892
spec 27888 27527 27893
refl 27882
law 27895
subst 27885 27881 27529 27894 27896
+ 17 27557
+ 21924 25
= 27898 27899
spec 27891 27525 27892
spec 27900 27866 27901
subst 27880 27882 27530 27897 27902
refl 27876
law 27904
subst 27879 27875 27530 27903 27905
spec 27891 1 27892
spec 32 27867 27907
subst 27874 27876 27531 27906 27908
+ 27527 27642
+ 5 27910
+ 27862 27645
+ 17 27912
= 27913 25
= 27912 1
+ 4414 27526
+ 27525 27916
+ 1 27917
+ 20755 27918
+ 2406 27861
+ 21924 27920
+ 5 27921
+ 20774 27922
= 27923 1
+ 20755 27917
+ 1 27925
+ 20774 27921
+ 5 27927
= 27928 8
= 27927 1
+ 20755 27916
+ 27525 27931
+ 20774 27920
+ 21924 27933
= 27934 27557
+ 20774 27564
+ 20774 1
+ 2406 27937
= 27936 27938
+ 20903 1
+ 5 27940
= 27578 27941
all 27942
spec 34 20755 3158
spec 27943 4414 27944
spec 27939 27526 27945
refl 27932
law 27947
subst 27935 27931 27866 27946 27948
+ 20774 27557
+ 21924 27937
= 27950 27951
spec 27943 27525 27944
spec 27952 27916 27953
subst 27930 27932 27867 27949 27954
refl 27926
law 27956
subst 27929 27925 27867 27955 27957
+ 20774 8
+ 5 27937
= 27959 27960
spec 27943 1 27944
spec 27961 27917 27962
subst 27924 27926 27868 27958 27963
+ 27526 27642
+ 20755 27965
+ 27861 27645
+ 20774 27967
= 27968 27937
= 27967 1
+ 4414 112
+ 27525 27971
+ 1 27972
+ 275 27973
+ 2406 127
+ 21924 27975
+ 5 27976
+ 11556 27977
= 27978 1
+ 275 27972
+ 1 27980
+ 11556 27976
+ 5 27982
= 27983 8
= 27982 1
+ 275 27971
+ 27525 27986
+ 11556 27975
+ 21924 27988
= 27989 27557
+ 11556 27564
+ 2406 27573
= 27991 27992
+ 11637 8
+ 5 20290
= 27994 27995
all 27996
spec 34 275 3158
spec 27997 4414 27998
spec 27993 112 27999
refl 27987
law 28001
subst 27990 27986 27916 28000 28002
+ 11556 27557
+ 21924 27573
= 28004 28005
spec 27997 27525 27998
spec 28006 27971 28007
subst 27985 27987 27917 28003 28008
refl 27981
law 28010
subst 27984 27980 27917 28009 28011
+ 11556 8
+ 5 27573
= 28013 28014
spec 27997 1 27998
spec 28015 27972 28016
subst 27979 27981 27918 28012 28017
+ 112 27642
+ 275 28019
+ 127 27645
+ 11556 28021
= 28022 27573
= 28021 1
+ 112 27641
+ 1 28025
+ 127 27644
+ 5 28027
= 28028 8
= 28027 1
+ 112 4414
+ 27525 28031
+ 127 2406
+ 21924 28033
= 28034 27557
spec 6485 4414 6486
refl 28032
law 28037
subst 28035 28031 27971 28036 28038
+ 127 27557
+ 21924 128
= 28040 28041
+ 274 8
+ 5 2262
= 28043 28044
all 28045
spec 34 112 3158
spec 28046 27525 28047
spec 28042 4414 28048
subst 28030 28032 27972 28039 28049
refl 28026
law 28051
subst 28029 28025 27972 28050 28052
spec 28046 1 28047
spec 5900 27641 28054
subst 28024 28026 27973 28053 28055
refl 28020
law 28057
subst 28023 28019 27973 28056 28058
+ 27861 1
+ 11556 128
= 28060 28061
+ 11637 5
+ 28063 1
= 28064 27994
all 28065
spec 23 275 3158
spec 28066 112 28067
spec 28062 27642 28068
subst 27970 28020 27974 28059 28069
subst 27970 27974 27918 28018 28070
refl 27966
law 28072
subst 27969 27965 27918 28071 28073
+ 27862 1
+ 20774 28060
= 28075 28076
spec 27580 27526 27581
spec 28077 27642 28078
subst 27915 27966 27919 28074 28079
subst 27915 27919 27868 27964 28080
refl 27911
law 28082
subst 27914 27910 27868 28081 28083
+ 27863 1
+ 17 28075
= 28085 28086
spec 14368 27527 14369
spec 28087 27642 28088
subst 27865 27911 27869 28084 28089
subst 27865 27869 27531 27909 28090
+ 27528 26410
+ 27863 27517
= 28093 28085
= 27517 1
* 27635 1
* 27638 5
= 28097 1
* 27634 1
+ 55 28099
* 27637 5
+ 240 28101
= 28102 1
+ 1 28099
+ 5 28101
= 28105 8
= 28101 1
* 20754 1
+ 28108 4413
* 20747 5
+ 28110 4278
= 28111 1
+ 27525 4413
+ 21924 4278
= 28114 27557
refl 28113
law 28116
subst 28115 4413 4414 21274 28117
= 28111 21888
= 28110 1
* 127 4414
* 274 2406
= 28122 1
* 5772 274
* 275 1
* 5 4413
= 28125 28126
spec 85 127 5768
spec 28127 274 28128
* 4895 274
* 5783 584
= 28131 5641
spec 4415 1 4416
refl 28130
law 28134
subst 28132 4895 5772 28133 28135
= 1 28131
spec 13088 1 13089
spec 5786 274 28138
subst 28137 28130 28121 28139 28135
subst 28123 28130 28124 28136 28140
subst 28123 28124 27525 28129 28141
* 127 4413
* 274 4278
= 28144 4413
refl 28143
law 28146
subst 28145 4413 4414 21274 28147
spec 22092 1 22093
subst 28120 28143 28121 28148 28149
subst 28120 28121 27525 28142 28150
refl 28109
law 28152
subst 28119 28108 27525 28151 28153
subst 28112 28113 27641 28118 28154
* 27637 1
+ 22090 13699
= 28156 28157
* 27772 1
+ 22116 59
= 28159 28160
all 28161
spec 80 20754 3158
spec 28162 274 28163
spec 28158 1 28164
subst 28107 28109 27641 28155 28165
refl 28104
law 28167
subst 28106 28099 27641 28166 28168
+ 1 28101
= 28102 28170
refl 28100
law 28172
subst 28171 55 1 21890 28173
subst 28103 28104 27642 28169 28174
* 27638 1
+ 55 28156
= 28176 28177
spec 6476 27634 6477
spec 28178 1 28179
subst 28098 28100 27642 28175 28180
= 27517 64
subst 28182 25861 27635 27844 27520
subst 28095 28096 27642 28181 28183
refl 28092
law 28185
subst 28094 26410 27642 28184 28186
+ 1 27517
= 27523 28188
= 27514 1
= 27514 6484
= 27513 1
= 27513 70
refl 27510
law 28194
subst 28193 25861 27635 27844 28195
subst 28192 27668 27535 27702 28196
refl 27511
law 28198
subst 28191 27510 27535 28197 28199
subst 28190 27560 27528 27592 28200
+ 27511 26410
refl 28202
law 28203
subst 28189 27511 27528 28201 28204
subst 27524 28092 27860 28187 28205
subst 27524 27860 27531 28091 28206
subst 27524 27531 27504 27859 28207
subst 27516 26410 17 27522 28208
subst 27509 27511 584 27512 28209
mp 27505 27506 28210
intro 28211
mp 27502 3158 28212
intro 28213
gen 28214
mp 27497 3158 28215
intro 28216
dne 28217
mp 27494 3158 28218
intro 28219
gen 28220
mp 537 27489 28221
intro 28222
dne 28223
mp 551 27483 28224
intro 28225
intro 28226
intro 28227
gen 28228
gen 28229
gen 28230
gen 28231
gen 28232
mp 561 27476 28233
intro 28234
+ 5456 17
* 738 28236
+ 112 28237
= 28238 1
* 1 10371
* 112 112
* 17 28241
* 1 28242
+ 5 14107
+ 28243 28244
+ 28240 28245
+ 20744 28246
+ 64 28247
* 5 28236
+ 28249 112
* 28250 633
+ 28251 17
= 1 28252
= 28252 1
+ 28243 14107
+ 28240 28255
+ 20744 28256
+ 64 28257
+ 28258 5
* 5 11413
* 127 127
* 112 28261
* 5 28262
+ 112 11413
+ 28263 28264
+ 28260 28265
+ 13022 28266
+ 10361 28267
+ 28268 17
= 28269 1
+ 28257 5
+ 64 28271
+ 28267 17
+ 10361 28273
= 28274 10362
= 28273 1
+ 28256 5
+ 20744 28277
+ 28266 17
+ 13022 28279
= 28280 20810
= 28279 1
+ 28255 5
+ 28240 28283
+ 28265 17
+ 28260 28285
+ 28260 1
= 28286 28287
= 28285 1
+ 14107 5
+ 28243 28290
+ 28264 17
+ 28263 28292
+ 28263 1
= 28293 28294
= 28292 1
+ 5 10371
+ 17 28297
+ 112 25
+ 17 113
= 28299 28300
spec 5901 5 5902
spec 28301 10371 28302
+ 17 21450
+ 11413 17
+ 112 28305
= 28306 113
= 11414 14121
spec 15 10371 3158
spec 28308 5 28309
refl 28304
law 28311
subst 28307 21450 28297 28310 28312
+ 28264 1
+ 112 11414
= 28314 28315
spec 5920 10371 5921
spec 28316 5 28317
subst 28296 28304 28298 28313 28318
subst 28296 28298 28244 28303 28319
refl 28291
law 28321
subst 28295 28290 28244 28320 28322
+ 28265 1
+ 28263 28314
= 28324 28325
* 274 274
* 127 28327
* 17 28328
+ 28329 5
+ 28330 1
+ 28329 8
= 28331 28332
all 28333
spec 23 28243 3158
spec 28334 14107 28335
spec 28326 5 28336
subst 28289 28291 28245 28323 28337
refl 28284
law 28339
subst 28288 28283 28245 28338 28340
+ 28266 1
+ 28260 28324
= 28342 28343
* 17 20754
+ 28345 5
+ 28346 1
+ 28345 8
= 28347 28348
all 28349
spec 23 28240 3158
spec 28350 28255 28351
spec 28344 5 28352
subst 28282 28284 28246 28341 28353
refl 28278
law 28355
subst 28281 28277 28246 28354 28356
+ 28267 1
+ 13022 28342
= 28358 28359
spec 21182 28256 21183
spec 28360 5 28361
subst 28276 28278 28247 28357 28362
refl 28272
law 28364
subst 28275 28271 28247 28363 28365
+ 28268 1
+ 10361 28358
= 28367 28368
spec 22343 28257 22344
spec 28369 5 28370
subst 28270 28272 28248 28366 28371
= 28252 42
= 28251 1
+ 28240 17
+ 64 28375
* 28376 5839
+ 28260 112
+ 10361 28378
* 28379 5893
= 28380 1
+ 64 20744
+ 28382 28256
+ 10361 13022
+ 28384 1
+ 10361 20810
= 28385 28386
spec 22343 20744 22344
spec 28387 28256 28388
* 64 5839
* 28375 5839
+ 28390 28391
* 10361 5893
* 28378 5893
+ 28393 28394
= 28395 1
+ 28382 28391
+ 28384 28394
= 28398 28385
= 28394 1
+ 28240 28243
+ 28401 14107
+ 28260 28263
+ 28403 1
+ 28260 28294
= 28404 28405
spec 28350 28243 28351
spec 28406 14107 28407
* 28240 5839
+ 28409 14115
* 28260 5893
+ 28411 14116
= 28412 1
+ 28401 14115
+ 28403 14116
= 28415 28404
refl 28414
law 28417
subst 28416 14115 14107 14132 28418
= 28412 14383
= 28411 1
* 28240 51
* 28240 112
+ 28422 28423
* 28260 51
* 28260 127
+ 28425 28426
= 28427 1
+ 28240 28423
+ 28260 28426
= 28430 28287
= 28426 1
* 10371 112
* 1 28433
* 11413 127
* 5 28435
= 28436 59
* 112 4895
= 14985 28438
spec 13049 112 13050
spec 28439 112 28440
refl 28434
law 28442
subst 28437 28433 28242 28441 28443
* 28260 1
* 5 14985
= 28445 28446
spec 85 10371 5768
spec 28447 112 28448
subst 28432 28434 28243 28444 28449
refl 28429
law 28451
subst 28431 28423 28243 28450 28452
+ 1 28426
= 28427 28454
spec 53 28240 3158
refl 28424
law 28457
subst 28455 28422 28240 28456 28458
subst 28428 28429 28401 28453 28459
* 28260 231
+ 28425 28445
= 28461 28462
* 28345 8
* 28345 5
* 28345 1
+ 28465 28466
= 28464 28467
all 28468
spec 74 28240 3158
spec 28469 51 28470
spec 28463 112 28471
subst 28421 28424 28401 28460 28472
refl 28410
law 28474
subst 28420 28409 28401 28473 28475
subst 28413 28414 28402 28419 28476
* 28378 1
+ 28445 328
= 28478 28479
* 28346 1
+ 28466 59
= 28481 28482
all 28483
spec 80 28240 3158
spec 28484 17 28485
spec 28480 5839 28486
subst 28400 28410 28402 28477 28487
subst 28400 28402 28256 28408 28488
refl 28397
law 28490
subst 28399 28391 28256 28489 28491
+ 1 28394
= 28395 28493
= 28393 1
* 64 51
+ 28496 21399
* 10361 51
+ 28498 13025
= 28499 1
+ 64 21399
+ 10361 13025
= 28502 10362
refl 28501
law 28504
subst 28503 21399 20744 21442 28505
+ 1 13025
= 28499 28507
spec 53 64 3158
refl 28497
law 28510
subst 28508 28496 64 28509 28511
subst 28500 28501 28382 28506 28512
* 10361 231
+ 28498 21438
= 28514 28515
spec 22306 51 22307
spec 28516 112 28517
subst 28495 28497 28382 28513 28518
refl 28392
law 28520
subst 28494 28390 28382 28519 28521
subst 28396 28397 28383 28492 28522
* 28379 1
+ 21438 28478
= 28524 28525
spec 21454 28375 21455
spec 28526 5839 28527
subst 28381 28392 28383 28523 28528
subst 28381 28383 28258 28389 28529
* 28376 373
* 28379 633
= 28532 28524
refl 28531
law 28534
subst 28533 373 5839 6504 28535
= 28251 14292
= 28250 1
+ 64 28240
+ 28539 17
+ 10361 28260
+ 28541 1
+ 10361 28287
= 28542 28543
spec 22343 28240 22344
spec 28544 17 28545
= 28250 5865
= 28249 1
* 1 28297
* 5 25
+ 10361 59
= 28550 28551
spec 73 5 13673
spec 28552 10371 28553
= 28249 59
= 28236 1
= 28236 42
refl 517
law 28558
subst 28557 421 10371 14173 28559
subst 28556 21450 28297 28310 28560
refl 520
law 28562
subst 28555 517 28297 28561 28563
subst 28548 28549 28539 28554 28564
refl 521
law 28566
subst 28547 520 28539 28565 28567
subst 28538 28540 28376 28546 28568
refl 522
law 28570
subst 28537 521 28376 28569 28571
subst 28374 28531 28377 28536 28572
subst 28374 28377 28258 28530 28573
refl 523
law 28575
subst 28373 522 28258 28574 28576
subst 28254 28259 28248 28372 28577
subst 28253 523 28248 28578 28576
+ 28243 28297
+ 28240 28580
+ 20744 28581
+ 64 28582
+ 17 28583
+ 17 11413
+ 28263 28585
+ 28260 28586
+ 13022 28587
+ 10361 28588
+ 112 28589
= 28590 1
+ 17 28582
+ 64 28592
+ 112 28588
+ 10361 28594
= 28595 10362
= 28594 1
+ 17 28581
+ 20744 28598
+ 112 28587
+ 13022 28600
= 28601 20810
= 28600 1
+ 17 28580
+ 28240 28604
+ 112 28586
+ 28260 28606
= 28607 28287
= 28606 1
+ 28243 28298
+ 112 28585
+ 28263 28611
= 28612 28294
refl 28610
law 28614
subst 28613 28298 28244 28303 28615
+ 112 28294
+ 28263 113
= 28617 28618
spec 5901 28243 5902
spec 28619 28297 28620
subst 28609 28610 28245 28616 28621
refl 28605
law 28623
subst 28608 28604 28245 28622 28624
+ 112 28287
+ 28260 113
= 28626 28627
spec 5901 28240 5902
spec 28628 28580 28629
subst 28603 28605 28246 28625 28630
refl 28599
law 28632
subst 28602 28598 28246 28631 28633
+ 112 20810
+ 13022 113
= 28635 28636
spec 5901 20744 5902
spec 28637 28581 28638
subst 28597 28599 28247 28634 28639
refl 28593
law 28641
subst 28596 28592 28247 28640 28642
+ 112 10362
+ 10361 113
= 28644 28645
spec 5901 64 5902
spec 28646 28582 28647
subst 28591 28593 28248 28643 28648
= 28238 113
= 28237 1
+ 1 2749
+ 51 28652
* 28653 28297
+ 5 4157
+ 51 28655
* 28656 28585
= 28657 1
+ 20744 28401
+ 64 28659
+ 28297 28660
+ 13022 28403
+ 10361 28662
+ 28585 28663
= 28664 1
+ 28243 10371
+ 28240 28666
+ 20744 28667
+ 64 28668
+ 5 28669
+ 28263 11413
+ 28260 28671
+ 13022 28672
+ 10361 28673
+ 17 28674
= 28675 1
+ 5 28668
+ 64 28677
+ 17 28673
+ 10361 28679
= 28680 10362
= 28679 1
+ 5 28667
+ 20744 28683
+ 17 28672
+ 13022 28685
= 28686 20810
= 28685 1
+ 5 28666
+ 28240 28689
+ 17 28671
+ 28260 28691
= 28692 28287
+ 17 28294
+ 28263 25
= 28694 28695
spec 27891 28243 27892
spec 28696 10371 28697
refl 28690
law 28699
subst 28693 28689 28580 28698 28700
+ 17 28287
+ 28260 25
= 28702 28703
spec 27891 28240 27892
spec 28704 28666 28705
subst 28688 28690 28581 28701 28706
refl 28684
law 28708
subst 28687 28683 28581 28707 28709
+ 17 20810
+ 13022 25
= 28711 28712
spec 27891 20744 27892
spec 28713 28667 28714
subst 28682 28684 28582 28710 28715
refl 28678
law 28717
subst 28681 28677 28582 28716 28718
+ 17 10362
+ 10361 25
= 28720 28721
spec 27891 64 27892
spec 28722 28668 28723
subst 28676 28678 28583 28719 28724
+ 10371 28660
+ 5 28726
+ 11413 28663
+ 17 28728
= 28729 25
= 28728 1
+ 10371 28659
+ 64 28732
+ 11413 28662
+ 10361 28734
= 28735 10362
= 28734 1
+ 10371 28401
+ 20744 28738
+ 11413 28403
+ 13022 28740
= 28741 20810
= 28740 1
+ 10371 28243
+ 28240 28744
+ 11413 28263
+ 28260 28746
= 28747 28287
spec 28308 28243 28309
refl 28745
law 28750
subst 28748 28744 28666 28749 28751
+ 11413 28287
+ 28260 11414
= 28753 28754
+ 20754 8
+ 20754 1
+ 5 28757
= 28756 28758
all 28759
spec 34 10371 3158
spec 28760 28240 28761
spec 28755 28243 28762
subst 28743 28745 28667 28752 28763
refl 28739
law 28765
subst 28742 28738 28667 28764 28766
+ 11413 20810
+ 13022 11414
= 28768 28769
spec 28760 20744 28761
spec 28770 28401 28771
subst 28737 28739 28668 28767 28772
refl 28733
law 28774
subst 28736 28732 28668 28773 28775
+ 11413 10362
+ 10361 11414
= 28777 28778
spec 28760 64 28761
spec 28779 28659 28780
subst 28731 28733 28669 28776 28781
refl 28727
law 28783
subst 28730 28726 28669 28782 28784
+ 28585 1
+ 17 11414
= 28786 28787
spec 14368 10371 14369
spec 28788 28660 28789
subst 28665 28727 28670 28785 28790
subst 28665 28670 28583 28725 28791
* 51 28297
* 28652 28297
+ 28793 28794
* 51 28585
* 28655 28585
+ 28796 28797
= 28798 1
+ 28297 28794
+ 28585 28797
= 28801 28786
= 28797 1
+ 20744 28243
+ 28539 28804
+ 13022 28263
+ 28541 28806
= 28807 1
+ 28240 28804
+ 64 28809
+ 28260 28806
+ 10361 28811
= 28812 10362
+ 28260 20810
+ 13022 28287
= 28814 28815
+ 28345 1
+ 5 28817
= 28348 28818
all 28819
spec 34 28240 3158
spec 28820 20744 28821
spec 28816 28243 28822
refl 28810
law 28824
subst 28813 28809 28659 28823 28825
spec 28544 28804 28545
subst 28808 28810 28660 28826 28827
* 2749 28297
+ 28549 28829
* 5 28585
* 4157 28585
+ 28831 28832
= 28833 1
+ 28539 28829
+ 28541 28832
= 28836 28542
= 28832 1
* 2749 5
* 2749 10371
+ 28839 28840
* 4157 11413
+ 13069 28842
= 28843 1
+ 20744 28840
+ 13022 28842
= 28846 20810
= 28842 1
* 112 10371
* 1 28849
* 127 11413
* 5 28851
= 28852 59
= 28851 1
* 421 112
* 5456 127
= 28856 5772
refl 28855
law 28858
subst 28857 421 10371 14173 28859
= 1 28856
* 5456 1
* 127 328
= 28862 28863
spec 5787 17 5788
spec 28864 112 28865
subst 28861 28855 28849 28866 28859
subst 28854 28855 28433 28860 28867
subst 28854 28433 28242 28441 28868
refl 28850
law 28870
subst 28853 28849 28242 28869 28871
spec 5767 10371 5769
subst 28848 28850 28243 28872 28873
refl 28845
law 28875
subst 28847 28840 28243 28874 28876
+ 1 28842
= 28843 28878
= 13069 1
* 1 148
= 13062 59
refl 28881
law 28883
subst 28882 148 2812 6315 28884
spec 5767 5 5769
subst 28880 28881 20744 28885 28886
refl 28841
law 28888
subst 28879 28839 20744 28887 28889
subst 28844 28845 28804 28877 28890
* 4157 25
+ 13069 5765
= 28892 28893
* 4124 8
* 4124 5
+ 28896 13070
= 28895 28897
all 28898
spec 74 2749 3158
spec 28899 5 28900
spec 28894 10371 28901
subst 28838 28841 28804 28891 28902
refl 28835
law 28904
subst 28837 28829 28804 28903 28905
+ 1 28832
= 28833 28907
refl 28830
law 28909
subst 28908 28549 28539 28554 28910
subst 28834 28835 28805 28906 28911
* 28655 1
+ 59 5765
= 28913 28914
spec 79 2749 14180
spec 28915 28297 28916
subst 28803 28830 28805 28912 28917
subst 28803 28805 28660 28828 28918
refl 28800
law 28920
subst 28802 28794 28660 28919 28921
+ 1 28797
= 28798 28923
= 28796 1
* 51 10371
+ 240 28926
* 51 11413
+ 4161 28928
= 28929 1
+ 5 28926
+ 17 28928
= 28932 25
spec 56 10371 3158
refl 28931
law 28935
subst 28933 28926 10371 28934 28936
+ 1 28928
= 28929 28938
refl 28927
law 28940
subst 28939 240 5 4219 28941
subst 28930 28931 28297 28937 28942
* 51 25
+ 4161 55
= 28944 28945
spec 21378 5 21379
spec 28946 10371 28947
subst 28925 28927 28297 28943 28948
refl 28795
law 28950
subst 28924 28793 28297 28949 28951
subst 28799 28800 28661 28922 28952
* 28656 1
+ 55 28913
= 28954 28955
spec 6476 28652 6477
spec 28956 28297 28957
subst 28658 28795 28661 28953 28958
subst 28658 28661 28583 28792 28959
* 28653 517
* 28656 28236
= 28962 28954
refl 28961
law 28964
subst 28963 517 28297 28561 28965
* 1 28236
= 28237 28967
= 738 1
+ 28652 51
+ 28655 51
= 28971 1
+ 51 2749
+ 1 28973
spec 14209 2749 14211
+ 2749 51
+ 1 28976
+ 4157 51
+ 5 28978
= 28979 8
+ 4157 1
+ 1 4157
= 28981 28982
spec 15 2749 3158
spec 28983 51 28984
refl 28977
law 28986
subst 28980 28976 28973 28985 28987
+ 28655 1
+ 5 28981
= 28989 28990
spec 22 2749 14221
spec 28991 51 28992
subst 28972 28977 28974 28988 28993
subst 28972 28974 28653 28975 28994
s 28652
= 1 28971
+ 28652 0
s 28998
+ 28655 0
s 29000
= 29001 193
add0 28652
law 29003
refl 28999
law 29005
subst 29002 28998 28652 29004 29006
addS 28652 0
law 29008
subst 28972 28999 28996 29007 29009
refl 28970
law 29011
subst 28997 28970 28996 29010 29012
= 738 193
= 640 1
* 5839 1
* 5893 5
= 29017 1
+ 55 328
+ 240 4266
= 29020 1
+ 1 328
+ 5 4266
= 29023 8
refl 29022
law 29025
subst 29024 328 2749 5775 29026
+ 1 4266
= 29020 29028
refl 29019
law 29030
subst 29029 55 1 21890 29031
subst 29021 29022 28652 29027 29032
spec 6472 1 6478
subst 29018 29019 28652 29033 29034
= 640 64
refl 378
law 29037
subst 29036 373 5839 6504 29038
subst 29015 29016 28652 29035 29039
refl 516
law 29041
subst 29014 378 28652 29040 29042
subst 28969 28996 28970 29013 29043
subst 28969 28970 28653 28995 29044
refl 518
law 29046
subst 28968 516 28653 29045 29047
subst 28651 28961 28654 28966 29048
subst 28651 28654 28583 28960 29049
refl 519
law 29051
subst 28650 518 28583 29050 29052
subst 28239 28584 28248 28649 29053
subst 28239 28248 523 28579 29054
gen 29055
gen 29056
gen 29057
gen 29058
mp 528 28235 29059
intro 29060
imp 495 27112
all 29062
imp 29063 89
all 29064
imp 29065 89
imp 204 29066
all 29067
spec 29067 1 3158
spec 92 1 3158
mp 92 29069 29070
intro 29071
imp 377 27112
all 29073
imp 29074 89
all 29075
imp 29076 89
imp 451 29077
imp 29067 29078
all 29079
imp 1330 506
all 29081
imp 29082 89
all 29083
imp 29084 89
imp 97 29085
ind 29067
* 6 112
s 29088
* 29089 1
* 260 0
s 29091
= 29090 29092
imp 29093 89
all 29094
imp 29095 89
imp 1330 29096
all 29097
spec 29083 0 3158
spec 181 1 3158
imp 97 186
imp 258 29101
all 23624
spec 125 193 3158
spec 29103 0 29104
spec 29102 1 29105
mp 1330 29106 3158
mp 97 29107 3877
mp 180 29100 29108
intro 29109
dne 29110
intro 29111
gen 29112
mp 29098 29099 29113
intro 29114
intro 29115
mp 29086 29087 29116
spec 3536 5 3538
mp 102 29118 3540
mp 451 29119 3158
mp 204 3158 29120
* 25892 17
s 29122
= 27122 29123
imp 29124 89
all 29125
imp 29126 89
imp 18785 29127
all 29128
imp 29129 89
all 29130
imp 29131 89
* 456 5
= 29133 27276
imp 29134 89
all 29135
imp 29136 89
imp 29137 89
all 29138
* 586 5
= 29140 27287
imp 29141 89
all 29142
imp 29143 89
imp 29144 89
all 29145
imp 29146 89
imp 3848 29147
imp 18608 29148
imp 25890 29149
imp 3133 29150
imp 7240 25936
imp 235 29152
all 29153
* 757 5
s 27312
= 29155 29156
imp 29157 89
all 29158
imp 29159 89
imp 29160 89
all 29161
imp 29162 89
imp 451 29163
imp 17631 29164
imp 29154 29165
imp 4463 29166
all 29167
= 59 762
imp 29169 89
all 29170
imp 29171 89
imp 436 29172
imp 235 29173
all 29174
* 790 5
* 25233 1
s 29177
= 29176 29178
imp 29179 89
all 29180
imp 29181 89
imp 29182 89
all 29183
imp 29184 89
imp 451 29185
imp 447 29186
imp 29175 29187
imp 4523 29188
all 29189
all 29190
spec 472 112 3158
spec 29191 17 29192
spec 29168 17 29193
spec 29151 5 29194
mp 432 29195 3158
mp 443 29196 3158
mp 17296 29197 17317
mp 812 29198 3158
= 7 635
imp 29200 89
all 29201
imp 29202 89
* 27416 17
s 29204
= 27444 29205
imp 29206 89
all 29207
imp 29208 89
imp 29203 29209
all 29210
imp 29211 89
all 29212
imp 29213 89
= 7 861
imp 29215 89
all 29216
imp 29217 89
* 26132 1
* 26163 17
s 29220
= 29219 29221
imp 29222 89
all 29223
imp 29224 89
imp 29218 29225
all 29226
imp 29227 89
all 29228
imp 29229 89
* 127 29205
+ 29231 17
* 27416 29232
s 29233
= 27444 29234
imp 29235 89
all 29236
imp 29237 89
imp 29203 29238
all 29239
* 17 27276
+ 29241 1
spec 29228 29242 3158
* 790 1
= 29244 5
imp 29245 89
all 29246
imp 29247 89
s 27517
* 27171 29249
* 112 29249
+ 29251 5
* 25892 29252
s 29253
= 1 29234
* 27416 1
s 29256
* 127 29257
+ 29258 1
* 27416 29259
s 29260
* 27418 29257
= 29261 29262
* 26163 1
s 29264
* 5 29265
+ 29266 1
* 26163 29267
s 29268
* 26163 5
s 29270
* 29271 29265
= 29269 29272
all 29273
spec 483 25892 3158
spec 29274 112 29275
spec 29263 5 29276
refl 29254
law 29278
subst 29255 29254 29250 29277 29279
imp 11554 89
* 27418 29205
= 27444 29282
imp 29283 89
all 29284
imp 29285 89
* 26163 274
s 29287
= 29244 29288
imp 29289 89
all 29290
imp 29291 89
* 29288 5
= 29244 29293
imp 29294 89
all 29295
imp 29296 89
imp 29292 29297
= 27368 17
imp 29299 89
all 29300
imp 29301 89
= 27368 69
imp 29303 89
all 29304
imp 29305 89
imp 29302 29306
all 29307
* 193 584
s 29309
spec 339 29310 3158
spec 29308 27171 29311
spec 29298 29249 29312
= 7 274
imp 29314 89
all 29315
imp 29316 89
= 29219 29288
imp 29318 89
all 29319
imp 29320 89
imp 3503 29321
spec 29322 1 3158
spec 209 127 27068
spec 342 1 3158
spec 341 127 29325
mp 29203 29326 3158
mp 14566 29324 29327
mp 29281 29328 3158
mp 29317 29323 29329
mp 27448 29313 29330
mp 29286 3158 29331
intro 29332
* 26163 112
s 29334
* 29288 29335
= 29219 29336
imp 29337 89
all 29338
imp 29339 89
subst 4054 1 127 3158 4102
* 861 762
s 29342
* 29343 1
= 29344 5
imp 29345 89
all 29346
imp 29347 89
* 29249 27171
= 1 29282
* 27418 1
* 1 27418
= 29351 29352
spec 66 27171 3158
spec 29353 29249 29354
refl 29250
law 29356
subst 29350 29250 29349 29355 29357
* 25203 1
= 29359 29205
imp 29360 89
all 29361
imp 29362 89
= 29344 29335
imp 29364 89
all 29365
imp 29366 89
* 29335 5
= 29344 29368
imp 29369 89
all 29370
imp 29371 89
imp 29367 29372
* 1038 795
s 29374
* 29375 1
= 29376 17
imp 29377 89
all 29378
imp 29379 89
= 29376 69
imp 29381 89
all 29382
imp 29383 89
imp 29380 29384
all 29385
spec 339 25174 3158
spec 29386 29249 29387
spec 29373 27171 29388
* 25174 17
= 29390 29249
spec 29361 17 3158
mp 29391 29392 3158
intro 29393
mp 29363 29389 29394
subst 29348 29349 29250 29358 29395
subst 29340 127 1 29341 29396
mp 29286 3158 29397
intro 29398
mp 29281 29333 29399
intro 29400
dne 29401
subst 29248 29250 29254 29280 29402
intro 29403
gen 29404
mp 29240 29243 29405
intro 29406
mp 29230 3158 29407
intro 29408
gen 29409
mp 29136 3158 29410
intro 29411
dne 29412
mp 29214 3158 29413
intro 29414
gen 29415
mp 29139 29199 29416
intro 29417
dne 29418
mp 29132 3158 29419
intro 29420
gen 29421
mp 29065 29121 29422
intro 29423
dne 29424
intro 29425
intro 29426
gen 29427
mp 29080 29117 29428
mp 29068 29072 29429
intro 29430
intro 29431
gen 29432
gen 29433
mp 515 29061 29434
intro 29435
* 17 6269
+ 29437 5
* 112 29438
s 29439
= 29440 1
* 17 17
* 5 29442
* 1 29443
+ 6481 10361
+ 29444 29445
+ 51 29446
s 421
* 29448 6269
= 1 29449
= 29449 1
+ 51 10361
+ 51 6481
* 29452 29453
+ 51 10371
* 29455 6303
= 29456 1
+ 29444 10361
+ 29453 29458
* 5 28242
+ 29460 10371
+ 6303 29461
= 29462 1
+ 6481 29458
+ 51 29464
+ 2812 29461
+ 51 29466
= 29467 231
+ 29460 1
+ 2812 29469
+ 29460 13615
= 29470 29471
+ 6307 8
+ 5 6308
= 29473 29474
all 29475
spec 34 6481 3158
spec 29476 29444 29477
spec 29472 10361 29478
refl 29465
law 29480
subst 29468 29464 29446 29479 29481
+ 6303 1
+ 51 13615
= 29483 29484
spec 15778 6481 15779
spec 29485 29458 29486
subst 29463 29465 29447 29482 29487
* 51 29453
* 10361 29453
+ 29489 29490
* 51 6303
* 10371 6303
+ 29492 29493
= 29494 1
+ 29453 29490
+ 6303 29493
= 29497 29483
= 29493 1
+ 10361 29444
+ 1 10371
= 10376 29501
spec 15 10361 3158
spec 29502 29444 29503
* 10361 6481
+ 28498 29505
* 10371 51
* 10371 2812
+ 29507 29508
= 29509 1
+ 10361 29505
+ 10371 29508
= 29512 10376
= 29508 1
* 1 29442
* 5 29515
* 5 28241
* 17 29517
= 29518 1
* 64 29442
spec 21440 29442 21441
* 59 29442
* 69 28241
* 1 28241
= 29523 29524
refl 29522
law 29526
subst 29525 59 64 21476 29527
= 1 29523
spec 84 29442 21481
subst 29529 29522 29516 29530 29527
subst 29519 29522 29520 29528 29531
subst 29519 29520 29444 29521 29532
* 17 6481
* 5 29534
* 112 2812
* 17 29536
= 29537 70
= 29536 1
* 6481 17
spec 13621 17 13622
* 70 17
* 148 112
= 29543 2749
refl 29542
law 29545
subst 29544 70 6481 13627 29546
= 1 29543
spec 13031 17 13632
subst 29548 29542 29534 29549 29546
subst 29539 29542 29540 29547 29550
subst 29539 29540 29515 29541 29551
refl 29535
law 29553
subst 29538 29534 29515 29552 29554
spec 13028 6481 13034
subst 29514 29535 29516 29555 29556
subst 29514 29516 29444 29533 29557
refl 29511
law 29559
subst 29513 29505 29444 29558 29560
+ 1 29508
= 29509 29562
spec 53 10361 3158
refl 29506
law 29565
subst 29563 28498 10361 29564 29566
subst 29510 29511 29500 29561 29567
* 10371 231
+ 29507 13026
= 29569 29570
* 11413 8
* 11413 5
+ 29573 14985
= 29572 29574
all 29575
spec 74 10361 3158
spec 29576 51 29577
spec 29571 6481 29578
subst 29499 29506 29500 29568 29579
subst 29499 29500 29458 29504 29580
refl 29496
law 29582
subst 29498 29490 29458 29581 29583
+ 1 29493
= 29494 29585
= 29492 1
* 51 6481
+ 9678 29588
* 51 2812
+ 9678 29590
= 29591 1
+ 51 29588
+ 51 29590
= 29594 231
spec 56 6481 3158
refl 29593
law 29597
subst 29595 29588 6481 29596 29598
+ 1 29590
= 29591 29600
refl 29589
law 29602
subst 29601 9678 51 9679 29603
subst 29592 29593 29453 29599 29604
* 51 231
+ 9678 55
= 29606 29607
spec 21378 51 21379
spec 29608 6481 29609
subst 29587 29589 29453 29605 29610
refl 29491
law 29612
subst 29586 29489 29453 29611 29613
subst 29495 29496 29459 29584 29614
* 29455 1
+ 55 13026
= 29616 29617
spec 6476 10361 6477
spec 29618 29453 29619
subst 29457 29491 29459 29615 29620
subst 29457 29459 29447 29488 29621
* 29452 474
* 29455 6269
= 29624 29616
= 6269 1
+ 6481 51
+ 1 2812
= 13615 29628
spec 15 6481 3158
spec 29629 51 29630
s 6481
= 1 6306
= 6306 1
+ 6481 0
s 29635
= 6326 193
add0 6481
law 29638
refl 29636
law 29640
subst 29637 29635 6481 29639 29641
addS 6481 0
law 29643
subst 29634 29636 29632 29642 29644
refl 29627
law 29646
subst 29633 29627 29632 29645 29647
= 6269 193
refl 474
law 29650
subst 29649 70 6481 13627 29651
subst 29626 29632 29627 29648 29652
subst 29626 29627 29453 29631 29653
refl 29623
law 29655
subst 29625 474 29453 29654 29656
* 1 6269
= 29449 29658
= 29448 1
+ 10361 51
spec 29502 51 29503
s 10361
+ 10371 51
= 1 29664
= 29664 1
+ 10361 0
s 29667
+ 10371 0
s 29669
= 29670 193
add0 10361
law 29672
refl 29668
law 29674
subst 29671 29667 10361 29673 29675
addS 10361 0
law 29677
subst 29666 29668 29663 29676 29678
refl 29661
law 29680
subst 29665 29661 29663 29679 29681
= 29448 193
refl 479
law 29684
subst 29683 69 10361 13041 29685
subst 29660 29663 29661 29682 29686
subst 29660 29661 29452 29662 29687
refl 480
law 29689
subst 29659 479 29452 29688 29690
subst 29451 29623 29454 29657 29691
subst 29451 29454 29447 29622 29692
subst 29450 480 29447 29693 29690
+ 29446 51
+ 2812 10371
+ 29460 29696
+ 29697 51
= 29698 1
+ 51 29445
+ 29444 29700
+ 29460 231
+ 51 29469
= 29702 29703
* 17 28262
+ 29705 8
+ 29705 1
+ 5 29707
= 29706 29708
all 29709
spec 34 29444 3158
spec 29710 51 29711
spec 29704 29445 29712
+ 29445 51
+ 29444 29714
+ 29696 51
+ 29460 29716
= 29717 29469
= 29716 1
+ 6481 29452
+ 2812 231
= 29721 29484
spec 29476 51 29477
spec 29722 10361 29723
+ 6481 29661
+ 2812 29664
= 29726 13615
refl 29725
law 29728
subst 29727 29661 29452 29662 29729
+ 29696 1
+ 2812 10376
= 29731 29732
+ 6307 5
+ 29734 1
= 29735 29473
all 29736
spec 23 6481 3158
spec 29737 10361 29738
spec 29733 51 29739
subst 29719 29725 29720 29730 29740
subst 29719 29720 29700 29724 29741
refl 29715
law 29743
subst 29718 29714 29700 29742 29744
+ 29697 1
+ 29460 29731
= 29746 29747
+ 29705 5
+ 29749 1
= 29750 29706
all 29751
spec 23 29444 3158
spec 29752 29445 29753
spec 29748 51 29754
subst 29699 29715 29701 29745 29755
subst 29699 29701 29447 29713 29756
s 29446
= 1 29698
+ 29446 0
s 29760
+ 29697 0
s 29762
= 29763 193
add0 29446
law 29765
refl 29761
law 29767
subst 29764 29760 29446 29766 29768
addS 29446 0
law 29770
subst 29699 29761 29758 29769 29771
refl 29695
law 29773
subst 29759 29695 29758 29772 29774
= 29440 193
= 29439 1
* 1 10361
+ 29778 5
+ 1 29779
* 17 29780
* 5 10371
+ 29782 17
+ 5 29783
* 112 29784
= 29785 1
* 17 29779
+ 70 29787
* 112 29783
+ 148 29789
= 29790 1
+ 6481 29787
+ 2812 29789
= 29793 13615
= 29789 1
* 17 29778
+ 29796 69
* 112 29782
+ 29798 421
= 29799 1
+ 29444 69
+ 29460 421
= 29802 29469
refl 29801
law 29804
subst 29803 69 10361 13041 29805
+ 1 421
= 29799 29807
= 29798 1
* 17 10361
* 1 29810
* 5 28849
= 29812 59
= 28849 1
* 10361 17
spec 13028 17 13034
* 69 17
= 28855 2749
refl 29817
law 29819
subst 29818 69 10361 13041 29820
= 1 28855
spec 13048 17 13051
subst 29822 29817 29810 29823 29820
subst 29814 29817 29815 29821 29824
subst 29814 29815 29443 29816 29825
refl 29811
law 29827
subst 29813 29810 29443 29826 29828
* 6481 10361
spec 13621 10361 13622
* 70 10361
* 148 10371
= 29833 28240
refl 29832
law 29835
subst 29834 70 6481 13627 29836
= 1 29833
spec 13031 10361 13632
subst 29838 29832 29796 29839 29836
subst 29809 29832 29830 29837 29840
subst 29809 29830 29811 29831 29841
subst 29809 29811 29444 29829 29842
refl 29797
law 29844
subst 29808 29796 29444 29843 29845
subst 29800 29801 29458 29806 29846
+ 29782 1
* 112 29848
+ 29798 328
= 29849 29850
spec 13652 29778 13653
spec 29851 5 29852
subst 29795 29797 29458 29847 29853
refl 29792
law 29855
subst 29794 29787 29458 29854 29856
+ 1 29789
= 29790 29858
refl 29788
law 29860
subst 29859 70 6481 13627 29861
subst 29791 29792 29464 29857 29862
spec 13648 29779 13654
subst 29786 29788 29464 29863 29864
subst 29786 29464 29446 29479 29865
= 29439 328
= 29438 1
+ 29779 1
+ 29783 5
= 29870 1
+ 29778 13
+ 29782 8
+ 5 29848
= 29873 29874
* 17 11413
+ 29876 8
+ 29876 1
+ 5 29878
= 29877 29879
all 29880
spec 34 29778 3158
spec 29881 1 29882
spec 29875 5 29883
+ 29778 8
+ 29782 18
= 29886 29848
refl 29885
law 29888
subst 29887 8 13 27849 29889
+ 29783 1
+ 29782 25
= 29891 29892
+ 29876 5
+ 29894 1
= 29895 29877
all 29896
spec 23 29778 3158
spec 29897 5 29898
spec 29893 1 29899
subst 29871 29885 29872 29890 29900
subst 29871 29872 29780 29884 29901
= 29438 13
= 29437 1
* 5 29453
* 17 6303
= 29906 1
+ 5 29778
spec 4196 29778 4197
* 5 6481
+ 2844 29910
* 17 2812
+ 14118 29912
= 29913 1
+ 5 29910
+ 17 29912
= 29916 25
= 29912 1
* 64 17
spec 21440 17 21441
* 59 17
* 69 112
= 29922 2749
refl 29921
law 29924
subst 29923 59 64 21476 29925
= 1 29922
spec 84 17 21481
subst 29927 29921 29910 29928 29925
subst 29918 29921 29919 29926 29929
subst 29918 29919 29778 29920 29930
refl 29915
law 29932
subst 29917 29910 29778 29931 29933
+ 1 29912
= 29913 29935
refl 29911
law 29937
subst 29936 2844 5 5549 29938
subst 29914 29915 29908 29934 29939
spec 14394 6481 14397
subst 29907 29911 29908 29940 29941
subst 29907 29908 29779 29909 29942
= 29437 70
refl 475
law 29945
subst 29944 474 29453 29654 29946
subst 29904 29905 29779 29943 29947
refl 476
law 29949
subst 29903 475 29779 29948 29950
subst 29868 29869 29780 29902 29951
refl 477
law 29953
subst 29867 476 29780 29952 29954
subst 29777 29781 29446 29866 29955
refl 478
law 29957
subst 29776 477 29446 29956 29958
subst 29441 29758 29695 29775 29959
subst 29441 29695 29447 29757 29960
subst 29441 29447 480 29694 29961
gen 29962
gen 29963
gen 29964
mp 484 29436 29965
intro 29966
* 24026 5
* 25174 1
s 29969
= 29968 29970
imp 29971 89
all 29972
imp 29973 89
imp 29974 89
all 29975
imp 29976 89
= 58 274
imp 29978 89
all 29979
spec 25889 193 3158
spec 314 1 3158
mp 314 29981 29982
imp 707 186
imp 25776 29984
spec 29103 17 29104
spec 29985 112 29986
+ 193 5
= 29988 17
spec 493 5 3158
+ 6 17
= 29991 1
+ 51 13
+ 168 5
= 1 29994
= 29994 1
+ 5837 5
= 29997 1
+ 51 18
= 29999 231
refl 14208
law 30001
subst 30000 8 13 27849 30002
+ 5837 1
+ 51 25
= 30004 30005
spec 15778 5 15779
spec 30006 1 30007
subst 29998 14208 29993 30003 30008
= 29994 13
refl 7
law 30011
subst 30010 6 4192 4226 30012
subst 29996 15776 29993 30009 30013
subst 29995 7 29993 30014 30012
+ 231 5
spec 15778 1 15779
spec 15777 5 30017
= 29991 42
= 6 1
spec 14 51 12581
= 1 4195
= 4195 1
s 16855
= 4203 193
refl 30024
law 30026
subst 30025 16855 1 16869 30027
addS 1 0
law 30029
subst 30023 30024 193 30028 30030
refl 6313
law 30032
subst 30022 6313 193 30031 30033
subst 30020 6313 231 30021 30034
refl 29988
law 30036
subst 30019 193 231 30035 30037
subst 29992 30016 29993 30018 30038
subst 29992 29993 7 30015 30039
subst 29992 7 17 3158 30040
mp 29989 29990 30041
intro 30042
mp 495 29987 30043
mp 1870 30044 3158
mp 3848 29983 30045
* 26026 5
s 29359
= 30047 30048
imp 30049 89
all 30050
imp 30051 89
imp 30052 89
all 30053
imp 30054 89
* 24026 1
* 24025 24025
* 24025 30057
s 30058
= 30056 30059
imp 30060 89
all 30061
= 231 24025
imp 30063 89
all 30064
imp 30065 89
spec 419 452 3158
spec 19494 274 19495
mp 19484 30068 19497
mp 4463 30069 3158
mp 30066 30067 30070
* 635 762
s 30072
* 30073 5
s 29344
= 30074 30075
imp 30076 89
all 30077
imp 30078 89
imp 30079 89
all 30080
imp 30081 89
* 633 26025
* 6232 30083
+ 30084 5
* 26026 30085
= 30086 30048
imp 30087 89
all 30088
imp 30089 89
* 373 24025
* 2471 30091
+ 30092 1
spec 30080 30093 3158
* 24026 30093
* 25174 30092
s 30096
= 30095 30097
spec 30088 30092 3158
= 30086 1
* 24026 30092
+ 30101 30056
* 26026 30084
+ 30103 30047
= 30104 1
+ 30101 30059
* 26025 26025
* 26025 30107
s 30108
+ 30103 30109
= 30110 1
* 585 30092
s 30112
+ 30101 30113
* 25112 30084
s 30115
+ 30103 30116
= 30117 1
+ 24026 585
* 30119 30092
s 30120
+ 26026 25112
* 30122 30084
s 30123
* 1 30084
s 30125
= 30124 30126
= 1 25203
= 25203 1
+ 373 168
* 30130 584
s 30131
+ 633 373
* 30133 591
s 30134
= 30135 1
+ 24025 585
s 30137
= 1 30122
+ 26026 1
+ 26025 1
s 30141
= 30140 30142
spec 11 24025 3158
spec 30143 585 30144
refl 30119
law 30146
subst 30139 30119 30138 30145 30147
= 30135 193
* 30133 1
+ 643 378
= 30150 30151
+ 635 5
* 30153 1
+ 19625 59
= 30154 30155
all 30156
spec 80 373 3158
spec 30157 168 30158
spec 30152 584 30159
refl 30132
law 30161
subst 30149 30131 30137 30160 30162
subst 30136 30138 30119 30148 30163
s 5661
= 25203 30165
s 1555
= 1 30133
addS 373 17
law 30169
refl 30130
law 30171
subst 30168 30130 30167 30170 30172
= 635 193
+ 633 112
= 1 30175
refl 1555
law 30177
subst 30176 1555 127 3158 30178
refl 633
law 30180
subst 30174 127 1555 30179 30181
subst 27820 30167 30130 30173 30182
refl 25174
law 30184
subst 30166 633 30130 30183 30185
subst 30129 30132 30119 30164 30186
subst 30128 25174 30119 30187 30185
refl 30121
law 30189
subst 30127 30119 25174 30188 30190
+ 30101 30112
s 30192
+ 30103 30115
s 30194
= 30195 193
= 1 30123
* 30122 1
* 26026 1
* 25112 1
+ 30199 30200
= 30198 30201
+ 30073 5
* 30203 1
* 30073 1
+ 30205 59
= 30204 30206
all 30207
spec 80 24026 3158
spec 30208 585 30209
spec 30202 30092 30210
refl 30120
law 30212
subst 30197 30120 30192 30211 30213
refl 30193
law 30215
subst 30196 30192 30120 30214 30216
addS 30101 30112
law 30218
subst 30118 30193 30121 30217 30219
subst 30118 30121 30097 30191 30220
+ 30103 193
= 30110 30222
= 1 30115
= 30115 1
* 168 2471
* 584 30091
* 30226 30227
* 591 30083
* 1 30229
= 30230 30108
* 373 6232
= 1 30232
= 30232 1
* 373 909
* 633 23792
= 30236 643
refl 30235
law 30238
subst 30237 909 584 3158 30239
+ 29782 2812
+ 10361 30241
+ 5 30242
= 1 30236
= 30236 1
+ 5 10361
* 5839 30246
* 5893 14107
= 30248 1
+ 30246 30241
+ 14107 1
+ 17 10376
= 30251 30252
spec 14368 10361 14369
spec 30253 30241 30254
* 51 30246
* 112 30246
+ 30256 30257
* 51 14107
* 127 14107
+ 30259 30260
= 30261 1
+ 30246 30257
+ 14107 30260
= 30264 30251
= 30260 1
+ 2812 29782
spec 6310 29782 6311
* 112 10361
+ 148 30269
* 127 10371
+ 146 30271
= 30272 1
+ 2812 30269
+ 6307 30271
= 30275 6308
= 30271 1
* 5 421
* 17 5456
= 30279 70
refl 30278
law 30281
subst 30280 421 10371 14173 30282
* 2812 17
* 6307 1
* 17 4895
= 30285 30286
spec 13032 112 13033
spec 30287 17 30288
* 148 17
* 146 112
= 30291 2749
refl 30290
law 30293
subst 30292 148 2812 6315 30294
= 1 30291
* 146 1
* 127 70
= 30297 30298
spec 5787 5 5788
spec 30299 17 30300
subst 30296 30290 30269 30301 30294
subst 30277 30290 30284 30295 30302
subst 30277 30284 30278 30289 30303
subst 30277 30278 29782 30283 30304
refl 30274
law 30306
subst 30276 30269 29782 30305 30307
+ 1 30271
= 30272 30309
refl 30270
law 30311
subst 30310 148 2812 6315 30312
subst 30273 30274 30267 30308 30313
* 127 25
+ 146 4895
= 30315 30316
spec 8504 5 8505
spec 30317 10361 30318
subst 30266 30270 30267 30314 30319
subst 30266 30267 30241 30268 30320
refl 30263
law 30322
subst 30265 30257 30241 30321 30323
+ 1 30260
= 30261 30325
= 30259 1
* 51 10361
+ 240 30328
+ 4161 28926
= 30330 1
+ 5 30328
+ 17 28926
= 30333 25
spec 56 10361 3158
refl 30332
law 30336
subst 30334 30328 10361 30335 30337
+ 1 28926
= 30330 30339
refl 30329
law 30341
subst 30340 240 5 4219 30342
subst 30331 30332 30246 30338 30343
spec 28946 10361 28947
subst 30327 30329 30246 30344 30345
refl 30258
law 30347
subst 30326 30256 30246 30346 30348
subst 30262 30263 30250 30324 30349
spec 6472 30246 6478
subst 30249 30258 30250 30350 30351
subst 30249 30250 30243 30255 30352
* 5839 909
* 5893 23792
= 30355 6470
= 23792 1
* 5837 5
* 5839 17
= 30359 1
+ 240 69
+ 4161 421
= 30362 1
+ 5 69
+ 17 421
= 30365 25
refl 30364
law 30367
subst 30366 69 10361 13041 30368
= 30362 29807
refl 30361
law 30371
subst 30370 240 5 4219 30372
subst 30363 30364 30246 30369 30373
= 29016 29019
spec 6476 17 6477
spec 30375 5 30376
subst 30360 30361 30246 30374 30377
= 23792 6481
refl 909
law 30380
subst 30379 168 5837 5883 30381
subst 30357 30358 30246 30378 30382
refl 30354
law 30384
subst 30356 909 30246 30383 30385
* 1 23792
= 30236 30387
subst 30388 373 5839 6504 30239
subst 30245 30354 30247 30386 30389
subst 30245 30247 30243 30353 30390
subst 30244 30235 30243 30391 30239
* 5837 6449
* 5839 14362
= 30394 1
+ 10361 29782
+ 6449 30396
+ 10371 29876
+ 14362 30398
= 30399 1
+ 2812 30396
+ 5 30401
+ 6307 30398
+ 17 30403
= 30404 25
= 30403 1
+ 10361 30267
+ 6307 29876
+ 10371 30408
= 30409 10376
refl 30407
law 30411
subst 30410 30267 30241 30268 30412
+ 6307 10376
+ 10371 6308
= 30414 30415
+ 869 8
+ 869 1
+ 5 30418
= 30417 30419
all 30420
spec 34 2812 3158
spec 30421 10361 30422
spec 30416 29782 30423
subst 30406 30407 30242 30413 30424
refl 30402
law 30426
subst 30405 30401 30242 30425 30427
spec 14365 30396 14370
subst 30400 30402 30243 30428 30429
* 51 6449
* 17 6449
+ 30431 30432
* 51 14362
* 112 14362
+ 30434 30435
= 30436 1
+ 6449 30432
+ 14362 30435
= 30439 14363
= 30435 1
+ 69 29912
* 112 6307
+ 421 30443
= 30444 1
+ 10361 29912
+ 10371 30443
= 30447 10376
= 30443 1
* 10361 112
spec 13028 112 13034
* 421 127
= 30452 5772
refl 29922
law 30454
subst 30453 69 10361 13041 30455
= 1 30452
spec 13048 112 13051
subst 30457 29922 29912 30458 30455
subst 30449 29922 30450 30456 30459
subst 30449 30450 29782 30451 30460
refl 30446
law 30462
subst 30448 29912 29782 30461 30463
+ 1 30443
= 30444 30465
refl 30442
law 30467
subst 30466 69 10361 13041 30468
subst 30445 30446 30396 30464 30469
* 112 25
+ 421 328
= 30471 30472
spec 13652 5 13653
spec 30473 2812 30474
subst 30441 30442 30396 30470 30475
refl 30438
law 30477
subst 30440 30432 30396 30476 30478
+ 1 30435
= 30436 30480
= 30434 1
+ 240 29590
* 51 6307
+ 4161 30484
= 30485 1
+ 5 29590
+ 17 30484
= 30488 25
spec 56 2812 3158
refl 30487
law 30491
subst 30489 29590 2812 30490 30492
+ 1 30484
= 30485 30494
refl 30483
law 30496
subst 30495 240 5 4219 30497
subst 30486 30487 6449 30493 30498
spec 28946 2812 28947
subst 30482 30483 6449 30499 30500
refl 30433
law 30502
subst 30481 30431 6449 30501 30503
subst 30437 30438 30397 30479 30504
spec 30375 6449 30376
subst 30395 30433 30397 30505 30506
subst 30395 30397 30243 30430 30507
* 5837 2471
* 5839 6232
= 30510 29016
refl 30509
law 30512
subst 30511 2471 6449 6508 30513
* 1 6232
= 30232 30515
refl 30226
law 30517
subst 30516 168 5837 5883 30518
subst 30234 30509 30393 30514 30519
subst 30234 30393 30243 30508 30520
subst 30234 30243 30235 30392 30521
subst 30234 30235 24025 30240 30522
subst 30233 30226 24025 30523 30518
* 26025 1
= 30525 30108
= 1 30229
= 30229 1
* 584 373
* 30529 24025
* 591 633
* 30531 26025
* 1 26025
= 30532 30533
spec 11559 373 11560
refl 30530
law 30536
subst 30534 30529 24025 30535 30537
= 1 30532
* 30531 1
* 591 643
= 30540 30541
spec 16479 373 16480
spec 30542 24025 30543
subst 30539 30530 30227 30544 30537
subst 30528 30530 30057 30538 30545
refl 30227
law 30547
subst 30527 30227 30057 30546 30548
refl 30058
law 30550
subst 30526 30057 30227 30549 30551
subst 30231 24025 30226 30524 30552
* 6232 1
* 25112 30554
* 30232 11558
= 30555 30556
* 25158 59
* 640 14771
= 30558 30559
all 30560
* 12124 59
* 1476 70
= 30562 30563
all 30564
all 30565
spec 427 168 3158
spec 30566 584 30567
spec 30561 2471 30568
spec 30557 30091 30569
subst 30225 30228 30058 30553 30570
refl 30112
law 30572
subst 30224 30112 30058 30571 30573
refl 30106
law 30575
subst 30223 30058 30112 30574 30576
subst 30111 30114 30097 30221 30577
+ 30103 1
= 30104 30579
refl 30102
law 30581
subst 30580 30056 30059 3158 30582
subst 30105 30106 30097 30578 30583
+ 30084 1
* 26026 30585
+ 30103 30199
= 30586 30587
* 30073 8
+ 30074 30205
= 30589 30590
all 30591
spec 74 24026 3158
spec 30592 30092 30593
spec 30588 1 30594
subst 30100 30102 30097 30584 30595
mp 30098 30099 30596
intro 30597
mp 30090 30094 30598
intro 30599
mp 30082 3158 30600
intro 30601
gen 30602
mp 30062 30071 30603
intro 30604
dne 30605
mp 30055 3158 30606
intro 30607
gen 30608
mp 29980 30046 30609
intro 30610
dne 30611
mp 29977 3158 30612
intro 30613
gen 30614
mp 450 3158 30615
intro 30616
dne 30617
intro 30618
intro 30619
intro 30620
intro 30621
gen 30622
gen 30623
gen 30624
gen 30625
mp 473 29967 30626
intro 30627
* 5456 69
= 30629 1
* 112 83
* 112 69
* 127 30632
= 30633 1
* 112 21439
* 146 148
= 1 30636
spec 30299 70 30300
refl 423
law 30639
subst 30637 423 30635 30638 30640
= 30633 4895
= 30632 1
* 17 148
= 1 30644
= 30644 1
= 30644 70
refl 21439
law 30648
subst 30647 70 6481 13627 30649
subst 30646 29910 29778 29931 30650
subst 30645 21439 29778 30651 30649
* 17 64
= 30269 1
* 1 69
= 30278 59
refl 30655
law 30657
subst 30656 69 10361 13041 30658
* 6481 5
spec 13621 5 13622
* 70 5
= 30290 6481
refl 30662
law 30664
subst 30663 70 6481 13627 30665
= 1 30290
spec 13031 5 13632
subst 30667 30662 30653 30668 30665
subst 30654 30662 30660 30666 30669
subst 30654 30660 30655 30661 30670
subst 30654 30655 29778 30659 30671
= 30632 328
refl 83
law 30674
subst 30673 59 64 21476 30675
subst 30643 30653 29778 30672 30676
subst 30643 29778 21439 30652 30677
refl 30631
law 30679
subst 30642 83 21439 30678 30680
subst 30634 30635 423 30641 30681
spec 28864 59 28865
subst 30630 30631 423 30682 30683
gen 30684
gen 30685
gen 30686
gen 30687
mp 428 30628 30688
intro 30689
spec 236 1 3158
mp 235 30691 3158
* 17 29442
s 30693
= 1503 30694
imp 30695 89
all 30696
imp 30697 89
s 59
* 6 30699
= 30700 414
spec 30696 30699 3158
s 64
* 193 30703
* 1 1
* 1 30705
s 30706
= 30704 30707
subst 3717 5 193 3158 3875
* 6 5
s 30710
* 24258 30711
= 30712 1
+ 30705 30706
+ 30705 30714
+ 30705 30715
+ 1 30716
+ 1 30717
+ 1 30718
+ 51 30719
+ 51 30720
* 193 193
* 193 30722
s 30723
* 6 6
* 6 30725
s 30726
= 1 30727
= 30727 1
+ 30720 51
+ 412 413
+ 412 30731
+ 412 30732
+ 5 30733
+ 5 30734
+ 5 30735
+ 51 30736
+ 30737 51
= 30738 1
+ 30719 51
+ 51 30740
+ 30736 51
+ 51 30742
= 30743 231
= 30742 1
+ 51 30718
+ 1 30746
spec 14209 30718 14211
+ 30718 51
+ 1 30749
+ 30735 51
+ 5 30751
= 30752 8
= 30751 1
+ 51 30717
+ 1 30755
spec 14209 30717 14211
+ 30717 51
+ 1 30758
+ 30734 51
+ 5 30760
= 30761 8
= 30760 1
+ 51 30716
+ 1 30764
spec 14209 30716 14211
+ 30716 51
+ 1 30767
+ 30733 51
+ 5 30769
= 30770 8
= 30769 1
+ 51 30715
+ 30705 30773
+ 412 231
+ 412 1
+ 51 30776
= 30775 30777
+ 29442 8
+ 29442 1
+ 5 30780
= 30779 30781
all 30782
spec 34 30705 3158
spec 30783 51 30784
spec 30778 30715 30785
+ 30715 51
+ 30705 30787
+ 30732 51
+ 412 30789
= 30790 30776
= 30789 1
+ 51 30714
+ 30705 30793
spec 30778 30714 30785
+ 30714 51
+ 30705 30796
+ 30731 51
+ 412 30798
= 30799 30776
= 30798 1
+ 51 30706
+ 30705 30802
spec 30778 30706 30785
+ 30706 51
+ 30705 30805
+ 413 51
+ 412 30807
= 30808 30776
+ 413 1
+ 1 413
= 30810 30811
spec 15 30706 3158
spec 30812 51 30813
refl 30806
law 30815
subst 30809 30805 30802 30814 30816
+ 30731 1
+ 412 30810
= 30818 30819
+ 29442 5
+ 30821 1
= 30822 30779
all 30823
spec 23 30705 3158
spec 30824 30706 30825
spec 30820 51 30826
subst 30801 30806 30803 30817 30827
subst 30801 30803 30793 30804 30828
refl 30797
law 30830
subst 30800 30796 30793 30829 30831
+ 30732 1
+ 412 30818
= 30833 30834
spec 30824 30714 30825
spec 30835 51 30836
subst 30792 30797 30794 30832 30837
subst 30792 30794 30773 30795 30838
refl 30788
law 30840
subst 30791 30787 30773 30839 30841
+ 30733 1
+ 412 30833
= 30843 30844
spec 30824 30715 30825
spec 30845 51 30846
subst 30772 30788 30774 30842 30847
subst 30772 30774 30764 30786 30848
refl 30768
law 30850
subst 30771 30767 30764 30849 30851
+ 30734 1
+ 5 30843
= 30853 30854
spec 22 30716 14221
spec 30855 51 30856
subst 30763 30768 30765 30852 30857
subst 30763 30765 30755 30766 30858
refl 30759
law 30860
subst 30762 30758 30755 30859 30861
+ 30735 1
+ 5 30853
= 30863 30864
spec 22 30717 14221
spec 30865 51 30866
subst 30754 30759 30756 30862 30867
subst 30754 30756 30746 30757 30868
refl 30750
law 30870
subst 30753 30749 30746 30869 30871
+ 30736 1
+ 5 30863
= 30873 30874
spec 22 30718 14221
spec 30875 51 30876
subst 30745 30750 30747 30872 30877
subst 30745 30747 30720 30748 30878
refl 30741
law 30880
subst 30744 30740 30720 30879 30881
+ 30737 1
+ 51 30873
= 30883 30884
spec 15778 30719 15779
spec 30885 51 30886
subst 30739 30741 30721 30882 30887
s 30720
= 1 30738
+ 30720 0
s 30891
+ 30737 0
s 30893
= 30894 193
add0 30720
law 30896
refl 30892
law 30898
subst 30895 30891 30720 30897 30899
addS 30720 0
law 30901
subst 30739 30892 30889 30900 30902
refl 30730
law 30904
subst 30890 30730 30889 30903 30905
= 30727 193
= 30726 1
+ 1 30705
+ 1 30909
+ 51 30910
* 231 30911
+ 5 412
+ 5 30913
+ 51 30914
* 4192 30915
= 30916 1
+ 1 30715
+ 30911 30918
+ 5 30732
+ 30915 30920
= 30921 1
+ 30910 30918
+ 51 30923
+ 30914 30920
+ 51 30925
= 30926 231
= 30925 1
+ 30909 30918
+ 1 30929
+ 30913 30920
+ 5 30931
= 30932 8
= 30931 1
+ 30705 30918
+ 1 30935
+ 412 30920
+ 5 30937
= 30938 8
+ 412 8
+ 5 30776
= 30940 30941
spec 30783 1 30784
spec 30942 30715 30943
refl 30936
law 30945
subst 30939 30935 30717 30944 30946
+ 30913 1
= 30948 30941
spec 22 30705 14221
spec 30949 30918 30950
subst 30934 30936 30718 30947 30951
refl 30930
law 30953
subst 30933 30929 30718 30952 30954
+ 30914 1
+ 5 30948
= 30956 30957
spec 22 30909 14221
spec 30958 30918 30959
subst 30928 30930 30719 30955 30960
refl 30924
law 30962
subst 30927 30923 30719 30961 30963
+ 30915 1
+ 51 30956
= 30965 30966
spec 15778 30910 15779
spec 30967 30918 30968
subst 30922 30924 30720 30964 30969
* 51 30911
* 1 30911
+ 30971 30972
* 51 30915
* 5 30915
+ 30974 30975
= 30976 1
+ 30911 30972
+ 30915 30975
= 30979 30965
= 30975 1
* 1 30910
+ 52 30982
* 5 30914
+ 2844 30984
= 30985 1
+ 1 30982
+ 5 30984
= 30988 8
= 30984 1
* 1 30909
+ 30705 30991
* 5 30913
+ 412 30993
= 30994 30776
* 5 8
+ 412 59
= 30996 30997
spec 73 1 13673
spec 30998 30705 30999
refl 30992
law 31001
subst 30995 30991 30714 31000 31002
spec 30998 30909 30999
subst 30990 30992 30715 31003 31004
refl 30987
law 31006
subst 30989 30982 30715 31005 31007
+ 1 30984
= 30985 31009
refl 30983
law 31011
subst 31010 52 1 13666 31012
subst 30986 30987 30918 31008 31013
spec 13672 30910 13674
subst 30981 30983 30918 31014 31015
refl 30978
law 31017
subst 30980 30972 30918 31016 31018
+ 1 30975
= 30976 31020
= 30974 1
* 51 30910
+ 9678 31023
* 51 30914
+ 9678 31025
= 31026 1
+ 51 31023
+ 51 31025
= 31029 231
= 31025 1
* 51 30909
+ 55 31032
* 51 30913
+ 240 31034
= 31035 1
+ 1 31032
+ 5 31034
= 31038 8
= 31034 1
* 51 30705
+ 55 31041
* 51 412
+ 240 31043
= 31044 1
+ 1 31041
+ 5 31043
= 31047 8
spec 56 30705 3158
refl 31046
law 31050
subst 31048 31041 30705 31049 31051
+ 1 31043
= 31044 31053
refl 31042
law 31055
subst 31054 55 1 21890 31056
subst 31045 31046 30909 31052 31057
spec 21378 1 21379
spec 21377 30705 31059
subst 31040 31042 30909 31058 31060
refl 31037
law 31062
subst 31039 31032 30909 31061 31063
+ 1 31034
= 31035 31065
refl 31033
law 31067
subst 31066 55 1 21890 31068
subst 31036 31037 30910 31064 31069
spec 21377 30909 31059
subst 31031 31033 30910 31070 31071
refl 31028
law 31073
subst 31030 31023 30910 31072 31074
+ 1 31025
= 31026 31076
refl 31024
law 31078
subst 31077 9678 51 9679 31079
subst 31027 31028 30911 31075 31080
spec 29608 30910 29609
subst 31022 31024 30911 31081 31082
refl 30973
law 31084
subst 31021 30971 30911 31083 31085
subst 30977 30978 30919 31019 31086
spec 6476 1 6477
spec 6475 30911 31088
subst 30917 30973 30919 31087 31089
subst 30917 30919 30720 30970 31090
* 231 30722
* 4192 30725
= 31093 6473
= 30725 1
* 231 231
* 4192 4192
= 31097 1
+ 231 30909
spec 15777 30909 30017
* 1 231
+ 29606 31101
* 51 4192
* 5 4192
+ 31103 31104
= 31105 1
+ 231 31101
+ 4192 31104
= 31108 15776
= 31104 1
+ 52 30705
+ 2844 412
+ 1 412
= 31112 31113
refl 31111
law 31115
subst 31114 52 1 13666 31116
spec 13672 1 13674
subst 31110 31111 30909 31117 31118
refl 31107
law 31120
subst 31109 31101 30909 31119 31121
+ 1 31104
= 31105 31123
= 31103 1
+ 9678 240
= 31126 1
+ 51 55
+ 51 240
= 31129 231
refl 31128
law 31131
subst 31130 55 1 21890 31132
+ 1 240
= 31126 31134
refl 29607
law 31136
subst 31135 9678 51 9679 31137
subst 31127 31128 231 31133 31138
spec 29608 1 29609
subst 31125 29607 231 31139 31140
refl 31102
law 31142
subst 31124 29606 231 31141 31143
subst 31106 31107 31099 31122 31144
spec 6475 231 31088
subst 31098 31102 31099 31145 31146
subst 31098 31099 30911 31100 31147
* 231 193
* 4192 6
= 31150 6473
refl 31149
law 31152
subst 31151 193 231 30035 31153
* 1 6
= 30725 31155
refl 30722
law 31157
subst 31156 193 231 30035 31158
subst 31095 31149 31096 31154 31159
subst 31095 31096 30911 31148 31160
refl 31092
law 31162
subst 31094 30722 30911 31161 31163
* 1 30725
= 30726 31165
refl 30723
law 31167
subst 31166 193 231 30035 31168
subst 30908 31092 30912 31164 31169
subst 30908 30912 30720 31091 31170
refl 30724
law 31172
subst 30907 30723 30720 31171 31173
subst 30729 30889 30730 30906 31174
subst 30729 30730 30721 30888 31175
subst 30728 30724 30721 31176 31173
+ 51 231
+ 51 30909
* 31178 31179
+ 51 4192
+ 51 30913
* 31181 31182
= 31183 1
+ 1 30918
+ 51 31185
+ 31179 31186
+ 5 30920
+ 51 31188
+ 31182 31189
= 31190 1
+ 30909 31186
+ 51 31192
+ 30913 31189
+ 51 31194
= 31195 231
= 31194 1
+ 30705 31186
+ 1 31198
+ 412 31189
+ 5 31200
= 31201 8
= 31200 1
+ 30705 31185
+ 51 31204
+ 412 31188
+ 51 31206
= 31207 231
= 31206 1
spec 30942 30918 30943
subst 31209 30936 30718 30947 31210
refl 31205
law 31212
subst 31208 31204 30718 31211 31213
spec 30778 31185 30785
subst 31203 31205 30746 31214 31215
refl 31199
law 31217
subst 31202 31198 30746 31216 31218
spec 30949 31186 30950
subst 31197 31199 30747 31219 31220
subst 31197 30747 30720 30748 31221
refl 31193
law 31223
subst 31196 31192 30720 31222 31224
+ 31182 1
+ 51 30948
= 31226 31227
spec 15778 30909 15779
spec 31228 31186 31229
subst 31191 31193 30721 31225 31230
* 51 31179
* 231 31179
+ 31232 31233
* 51 31182
* 4192 31182
+ 31235 31236
= 31237 1
+ 31179 31233
+ 31182 31236
= 31240 31226
= 31236 1
+ 1 30714
+ 31179 31243
+ 5 30731
+ 31182 31245
= 31246 1
+ 30909 31243
+ 51 31248
+ 30913 31245
+ 51 31250
= 31251 231
= 31250 1
+ 30705 31243
+ 1 31254
+ 412 31245
+ 5 31256
= 31257 8
spec 30942 30714 30943
refl 31255
law 31260
subst 31258 31254 30918 31259 31261
spec 30949 31243 30950
subst 31253 31255 31185 31262 31263
refl 31249
law 31265
subst 31252 31248 31185 31264 31266
spec 31228 31243 31229
subst 31247 31249 31186 31267 31268
* 1 31179
+ 31232 31270
* 5 31182
+ 31235 31272
= 31273 1
+ 31179 31270
+ 31182 31272
= 31276 31226
= 31272 1
+ 52 30991
+ 2844 30993
= 31280 1
+ 1 30991
+ 5 30993
= 31283 8
refl 31282
law 31285
subst 31284 30991 30714 31000 31286
+ 1 30993
= 31280 31288
refl 31279
law 31290
subst 31289 52 1 13666 31291
subst 31281 31282 31243 31287 31292
spec 13672 30909 13674
subst 31278 31279 31243 31293 31294
refl 31275
law 31296
subst 31277 31270 31243 31295 31297
+ 1 31272
= 31273 31299
= 31235 1
+ 9678 31032
+ 9678 31034
= 31303 1
+ 51 31032
+ 51 31034
= 31306 231
refl 31305
law 31308
subst 31307 31032 30909 31061 31309
= 31303 31065
refl 31302
law 31312
subst 31311 9678 51 9679 31313
subst 31304 31305 31179 31310 31314
spec 29608 30909 29609
subst 31301 31302 31179 31315 31316
refl 31271
law 31318
subst 31300 31232 31179 31317 31319
subst 31274 31275 31244 31298 31320
spec 6475 31179 31088
subst 31242 31271 31244 31321 31322
subst 31242 31244 31186 31269 31323
refl 31239
law 31325
subst 31241 31233 31186 31324 31326
+ 1 31236
= 31237 31328
refl 31234
law 31330
subst 31329 31232 31179 31317 31331
subst 31238 31239 31187 31327 31332
* 31181 1
+ 55 6473
= 31334 31335
spec 6476 231 6477
spec 31336 31179 31337
subst 31184 31234 31187 31333 31338
subst 31184 31187 30721 31231 31339
* 193 1
s 31341
* 31178 31342
* 31181 30711
= 31344 31334
= 30711 1
+ 30909 51
+ 30913 51
= 31348 1
+ 51 30705
+ 1 31350
spec 14209 30705 14211
+ 30705 51
+ 1 31353
+ 412 51
+ 5 31355
= 31356 8
= 30776 31113
spec 15 30705 3158
spec 31358 51 31359
refl 31354
law 31361
subst 31357 31353 31350 31360 31362
spec 30949 51 30950
subst 31349 31354 31351 31363 31364
subst 31349 31351 31179 31352 31365
s 30909
= 1 31348
+ 30909 0
s 31369
+ 30913 0
s 31371
= 31372 193
add0 30909
law 31374
refl 31370
law 31376
subst 31373 31369 30909 31375 31377
addS 30909 0
law 31379
subst 31349 31370 31367 31378 31380
refl 31347
law 31382
subst 31368 31347 31367 31381 31383
= 30711 193
= 30710 1
* 231 1
* 4192 5
= 31388 1
+ 55 30705
+ 240 412
= 31391 31113
refl 31390
law 31393
subst 31392 55 1 21890 31394
spec 6475 1 31088
subst 31389 31390 30909 31395 31396
= 30710 64
refl 31341
law 31399
subst 31398 193 231 30035 31400
subst 31386 31387 30909 31397 31401
refl 31342
law 31403
subst 31385 31341 30909 31402 31404
subst 31346 31367 31347 31384 31405
subst 31346 31347 31179 31366 31406
refl 31343
law 31408
subst 31345 31342 31179 31407 31409
* 1 30711
= 30712 31411
s 193
= 24258 1
+ 231 51
+ 4192 51
= 31416 1
+ 51 6313
+ 51 4195
= 31419 231
refl 31418
law 31421
subst 31420 6313 231 30021 31422
spec 15777 51 30017
subst 31417 31418 31178 31423 31424
s 231
= 1 31416
+ 231 0
s 31428
+ 4192 0
s 31430
= 31431 193
add0 231
law 31433
refl 31429
law 31435
subst 31432 31428 231 31434 31436
addS 231 0
law 31438
subst 31417 31429 31426 31437 31439
refl 31415
law 31441
subst 31427 31415 31426 31440 31442
= 24258 193
refl 31413
law 31445
subst 31444 193 231 30035 31446
subst 31414 31426 31415 31443 31447
subst 31414 31415 31178 31425 31448
* 31413 31342
refl 31450
law 31451
subst 31412 31413 31178 31449 31452
subst 30713 31343 31180 31410 31453
subst 30713 31180 30721 31340 31454
subst 30713 30721 30724 31177 31455
subst 30708 193 5 30709 31456
mp 30701 30702 31457
intro 31458
mp 30698 3158 31459
intro 31460
gen 31461
mp 196 30692 31462
intro 31463
dne 31464
intro 31465
gen 31466
mp 420 30690 31467
intro 31468
imp 400 89
all 31470
= 26390 17
imp 31472 89
all 31473
imp 31474 89
imp 31475 89
imp 688 31476
imp 31477 89
imp 31478 89
all 31479
imp 31480 89
* 193 5
spec 390 31482 3158
spec 31481 17 31483
imp 696 89
all 31485
imp 31486 89
spec 31485 1 3158
imp 26397 696
* 453 1
+ 31490 5
= 31491 584
imp 31492 89
all 31493
imp 31494 89
imp 31495 89
imp 23757 31496
imp 31497 89
imp 31498 23766
all 31499
= 393 591
imp 31501 89
all 31502
imp 31503 89
imp 31504 89
imp 264 31505
imp 31506 89
= 591 266
imp 31508 89
all 31509
imp 31510 89
imp 31511 89
imp 264 31512
imp 31513 89
imp 31507 31514
all 31515
all 31516
spec 404 112 3158
spec 31517 17 31518
spec 31500 5 31519
spec 31489 1 31520
mp 400 31521 3158
mp 273 31488 31522
intro 31523
mp 31487 3158 31524
intro 31525
gen 31526
mp 31471 31484 31527
intro 31528
dne 31529
gen 31530
gen 31531
gen 31532
mp 411 31469 31533
intro 31534
mp 399 3158 26536
intro 31536
dne 31537
mp 264 3158 31538
mp 397 3158 3158
intro 31540
intro 31541
mp 399 3158 31542
intro 31543
dne 31544
spec 536 1 3158
= 1 26549
subst 31547 393 127 3158 26557
subst 10398 393 266 26558 31548
mp 267 31546 31549
intro 31550
mp 538 3158 31551
intro 31552
gen 31553
mp 396 31545 31554
intro 31555
dne 31556
mp 270 31539 31557
intro 31558
intro 31559
gen 31560
gen 31561
gen 31562
gen 31563
mp 405 31535 31564
intro 31565
= 379 168
imp 31567 89
all 31568
imp 31569 89
imp 31570 89
imp 377 31571
imp 31572 89
imp 31573 89
all 31574
imp 31575 89
imp 389 31576
all 31577
= 7 168
imp 31579 89
all 31580
imp 31581 89
+ 1503 5
= 31583 0
imp 31584 89
all 31585
imp 31586 89
imp 31587 89
imp 31582 31588
imp 31589 89
imp 31590 89
all 31591
imp 31592 89
ind 389
+ 58 0
= 31595 0
imp 31596 89
all 31597
imp 31598 89
imp 31599 89
imp 314 31600
imp 31601 89
spec 31591 0 3158
mp 314 3158 29982
* 193 0
+ 31605 0
= 31606 0
spec 31597 0 3158
* 6 0
+ 31609 0
= 31610 1
mul0 193
law 31612
add0 31605
law 31614
subst 31611 31605 0 31613 31615
mp 31607 31608 31616
intro 31617
mp 31599 31604 31618
intro 31619
mp 31602 31603 31620
intro 31621
mp 31593 31594 31622
+ 643 5
= 31624 373
imp 31625 89
all 31626
imp 31627 89
imp 31628 89
imp 18785 31629
imp 31630 89
imp 31631 89
all 31632
imp 31633 89
mp 383 3158 3158
intro 31635
intro 31636
mp 385 3158 31637
intro 31638
dne 31639
+ 19625 5
= 31641 633
imp 31642 89
all 31643
imp 31644 89
imp 31645 89
imp 29203 31646
imp 31647 89
imp 31648 89
all 31649
imp 31650 89
= 6 373
imp 31652 89
= 3223 633
imp 31654 89
all 31655
imp 31656 89
+ 643 168
= 31658 373
imp 31659 89
all 31660
imp 31661 89
imp 31662 89
imp 31657 31663
imp 31664 89
spec 31649 6 3158
imp 4188 89
imp 31667 18344
imp 3690 31668
spec 210 6 3158
spec 31669 373 31670
mp 25792 31671 3158
mp 31653 31672 3158
mp 31657 3158 31673
+ 378 6
= 31675 168
spec 31660 1 3158
+ 640 168
= 31678 1
s 379
s 26579
= 31681 193
refl 31680
law 31683
subst 31682 379 17 3158 31684
addS 378 5
law 31686
subst 31679 31680 168 31685 31687
mp 31676 31677 31688
intro 31689
mp 31662 31674 31690
intro 31691
mp 31665 31666 31692
intro 31693
mp 31651 3158 31694
intro 31695
+ 643 0
= 31697 373
imp 31698 89
all 31699
imp 31700 89
imp 31701 89
imp 19488 31702
imp 31703 89
spec 31649 0 3158
spec 314 112 3158
mp 19488 3158 31706
* 373 193
+ 31708 0
= 31709 168
spec 31699 193 3158
+ 26981 0
= 31712 1
+ 378 373
= 26827 1
+ 64 1
+ 64 168
= 31716 31717
= 1 633
= 1 168
refl 6
law 31721
subst 31720 6 373 3158 31722
refl 373
law 31724
subst 31719 373 6 31723 31725
+ 58 6
refl 31727
law 31728
subst 31718 6 373 31726 31729
subst 31715 31675 168 31688 31730
mulS 373 1
law 31732
add0 31708
law 31734
subst 31713 31708 31714 31733 31735
subst 31713 31714 168 31731 31736
mp 31710 31711 31737
intro 31738
mp 31701 31707 31739
intro 31740
mp 31704 31705 31741
intro 31742
mp 31651 3158 31743
intro 31744
mp 31653 31696 31745
intro 31746
dne 31747
mp 31651 3158 31748
intro 31749
gen 31750
mp 382 31640 31751
intro 31752
dne 31753
intro 31754
mp 385 3158 26718
intro 31756
dne 31757
mp 377 31755 31758
mp 31634 3158 31759
intro 31760
gen 31761
mp 388 3158 31762
intro 31763
dne 31764
intro 31765
gen 31766
mp 31578 31623 31767
gen 31768
mp 391 31566 31769
intro 31770
imp 18349 358
imp 235 31772
all 31773
imp 31774 362
imp 31775 89
imp 31776 89
imp 235 31777
imp 31778 89
imp 31779 89
all 31780
imp 31781 89
imp 370 31782
all 31783
imp 4023 358
imp 235 31785
all 31786
imp 31787 200
imp 31788 89
imp 31789 89
imp 235 31790
imp 31791 89
imp 31792 89
all 31793
imp 31794 89
ind 370
= 59 168
imp 31797 89
all 31798
imp 31799 89
imp 4023 31800
imp 235 31801
all 31802
imp 102 89
imp 31803 31804
imp 31805 89
imp 31806 89
imp 314 31807
imp 31808 89
spec 31793 193 3158
spec 181 0 3158
spec 4393 1 4394
spec 4392 0 31812
mp 235 31813 3158
mp 4023 31814 3158
mp 3884 31811 31815
intro 31816
dne 31817
intro 31818
intro 31819
gen 31820
mp 31803 3158 31821
mp 102 31822 3540
intro 31823
mp 31806 31604 31824
intro 31825
mp 31809 31810 31826
intro 31827
mp 31795 31796 31828
= 8 633
imp 31830 89
all 31831
imp 31832 89
imp 31833 358
imp 235 31834
all 31835
imp 31836 12575
imp 31837 89
imp 31838 89
imp 235 31839
imp 31840 89
imp 31841 89
all 31842
imp 31843 89
* 5 168
= 231 31845
imp 31846 89
all 31847
imp 31848 89
= 59 14056
imp 31850 89
all 31851
imp 31852 89
imp 18349 31853
imp 235 31854
all 31855
= 113 31845
imp 31857 89
all 31858
imp 31859 89
imp 31860 89
imp 31856 31861
imp 31862 89
imp 31863 89
imp 31849 31864
imp 31865 89
spec 31842 31155 3158
= 231 168
imp 31868 89
all 31869
imp 31870 89
spec 325 6 9099
mp 235 31872 3158
spec 314 5 3158
mp 31871 31873 31874
mp 31849 3158 31875
imp 31720 89
= 70 112
imp 31878 89
all 31879
imp 31880 89
= 70 148
imp 31882 89
all 31883
imp 31884 89
imp 31881 31885
spec 339 1 3158
spec 338 5 31887
spec 31886 168 31888
imp 436 488
imp 235 31890
spec 31891 1 3158
mp 235 31892 3158
spec 341 17 29325
spec 209 168 27068
mp 18349 31895 3158
mp 31877 31896 3158
mp 377 31894 31897
mp 354 31893 31898
mp 358 31889 31899
mp 31853 3158 31900
intro 31901
= 64 31845
spec 31851 5 3158
= 6481 14056
subst 4054 1 168 3158 4102
= 378 16712
spec 66 168 3158
spec 31907 5 31908
subst 31905 168 1 31906 31909
mp 31903 31904 31910
intro 31911
mp 31853 3158 31912
intro 31913
mp 31877 31902 31914
intro 31915
dne 31916
intro 31917
intro 31918
gen 31919
mp 31856 3158 31920
= 8 31845
imp 31922 89
all 31923
imp 31924 89
spec 6744 31155 9781
mp 121 31926 3158
spec 349 1 3158
spec 348 6 31928
mp 31871 31929 31874
mp 31925 31927 31930
mp 31860 31921 31931
intro 31932
mp 31863 31876 31933
intro 31934
mp 31866 31867 31935
intro 31936
intro 31937
mp 121 3158 3158
intro 31939
intro 31940
mp 363 3158 31941
intro 31942
dne 31943
mp 121 31938 31944
intro 31945
mp 361 3158 3158
intro 31947
intro 31948
mp 363 3158 31949
intro 31950
dne 31951
mp 361 31946 31952
intro 31953
mp 364 3158 3158
intro 31955
intro 31956
mp 366 3158 31957
intro 31958
dne 31959
mp 364 31954 31960
intro 31961
mp 366 3158 25754
intro 31963
dne 31964
mp 235 31962 31965
intro 31966
mp 367 31967 3158
mp 31844 3158 31968
intro 31969
gen 31970
mp 369 3158 31971
intro 31972
dne 31973
intro 31974
gen 31975
mp 31784 31829 31976
gen 31977
mp 372 31771 31978
intro 31979
+ 14118 1
= 31981 69
imp 31982 89
all 31983
imp 31984 89
= 25 14118
imp 31986 89
all 31987
imp 31988 89
= 113 8480
imp 31990 89
all 31991
imp 31992 89
+ 8480 1
= 31994 5
imp 31995 89
all 31996
imp 31997 89
imp 31998 121
imp 31993 31999
spec 6745 2844 6746
spec 32000 59 32001
= 5 2844
spec 10200 2844 10201
= 1 14118
refl 2844
law 32006
subst 32005 2844 5 5549 32007
mp 32003 32004 32008
mp 31989 32002 32009
= 31994 148
imp 32011 89
all 32012
imp 32013 89
imp 235 32014
imp 17296 32015
= 147 4266
imp 32017 89
all 32018
imp 32019 89
imp 108 32020
imp 18608 32021
all 32022
= 4231 148
imp 32024 89
all 32025
imp 32026 89
imp 108 32027
imp 8245 32028
all 32029
all 32030
spec 157 5 3158
spec 32031 5 32032
spec 32023 51 32033
spec 32016 1 32034
mp 4273 32035 4405
mp 235 32036 3158
mp 31985 32010 32037
intro 32038
gen 32039
gen 32040
mp 350 31980 32041
intro 32042
+ 4199 1
= 32044 4195
imp 32045 89
all 32046
imp 32047 89
= 5918 18
imp 32049 89
all 32050
imp 32051 89
imp 32052 6742
all 32053
spec 166 5 3158
spec 32054 1 32055
spec 164 51 32056
= 169 4195
imp 32058 89
all 32059
imp 32060 89
= 32044 168
imp 32062 89
all 32063
imp 32064 89
+ 5869 1
= 32066 373
imp 32067 89
all 32068
imp 32069 89
= 32066 5
imp 32071 89
all 32072
imp 32073 89
imp 3690 32074
imp 32070 32075
+ 5905 1
= 32077 17
imp 32078 89
all 32079
imp 32080 89
= 32077 5
imp 32082 89
all 32083
imp 32084 89
imp 108 32085
imp 32081 32086
all 32087
spec 125 4195 3158
spec 32088 6 32089
spec 32076 6313 32090
= 4195 6
imp 4201 32074
spec 110 4195 3158
spec 32093 6 32094
subst 31720 6 4192 4226 31722
subst 4201 4192 6 32096 4198
mp 32092 32095 32097
mp 32065 32091 32098
= 7 4195
imp 32100 89
all 32101
imp 32102 89
= 737 168
imp 32104 89
all 32105
imp 32106 89
imp 186 3690
imp 32107 32108
spec 4156 193 4158
spec 32109 6313 32110
mp 173 32111 3158
= 193 6313
imp 30020 186
spec 110 193 3158
spec 32114 6313 32115
subst 30022 6313 231 30021 30033
subst 30020 231 6313 32117 30035
mp 32113 32116 32118
mp 32103 32112 32119
mp 32061 32099 32120
mp 32048 32057 32121
intro 32122
gen 32123
gen 32124
mp 343 32043 32125
intro 32126
= 4895 421
imp 32128 89
all 32129
imp 32130 89
* 112 64
= 32132 69
spec 32129 64 3158
= 13059 1
* 328 5
= 13075 6481
refl 32136
law 32138
subst 32137 328 17 3158 32139
= 1 13075
spec 5782 5 5789
subst 32141 32136 32132 32142 32139
subst 32135 32136 69 32140 32143
mp 32133 32134 32144
intro 32145
mp 32131 3158 32146
intro 32147
gen 32148
mp 331 3158 32149
intro 32150
dne 32151
intro 32152
gen 32153
gen 32154
gen 32155
mp 340 32127 32156
intro 32157
+ 9678 1
= 32159 69
imp 32160 89
all 32161
imp 32162 89
= 231 9678
imp 32164 89
all 32165
imp 32166 89
= 32159 5
imp 32168 89
all 32169
imp 32170 89
imp 32171 235
imp 32167 32172
spec 4393 9678 4394
spec 32173 59 32174
= 51 9678
spec 6894 9678 6895
= 1 9678
refl 9678
law 32179
subst 32178 9678 51 9679 32180
mp 32176 32177 32181
mp 32167 32175 32182
= 32159 148
imp 32184 89
all 32185
imp 32186 89
imp 235 32187
imp 565 32188
= 17303 4266
imp 32190 89
all 32191
imp 32192 89
imp 108 32193
imp 432 32194
all 32195
spec 17311 5 17312
spec 32196 51 32197
spec 32189 1 32198
mp 319 32199 3158
mp 235 32200 3158
mp 32163 32183 32201
intro 32202
intro 32203
gen 32204
gen 32205
mp 327 32158 32206
intro 32207
imp 97 314
spec 175 0 3158
spec 32209 1 32210
mp 97 32211 3877
gen 32212
mp 315 32208 32213
intro 32214
s 4157
+ 32216 1
= 32217 280
imp 32218 89
all 32219
imp 32220 89
+ 285 4157
= 51 32222
imp 32223 89
all 32224
imp 32225 89
imp 32226 89
imp 32221 32227
imp 32228 89
imp 24583 32229
imp 258 32230
all 32231
all 32232
imp 32233 24595
imp 32234 89
imp 32235 89
imp 24576 32236
imp 32237 89
imp 32238 89
all 32239
imp 32240 89
spec 307 51 3158
+ 6321 1
= 32243 24635
imp 32244 89
all 32245
imp 32246 89
+ 24640 2812
= 51 32248
imp 32249 89
all 32250
imp 32251 89
imp 32252 89
imp 32247 32253
imp 32254 89
imp 24633 32255
imp 258 32256
all 32257
all 32258
imp 32259 24653
imp 32260 89
imp 32261 89
imp 24618 32262
imp 32263 89
spec 32239 51 3158
mp 32259 3158 24724
mp 24618 32266 24709
intro 32267
mp 32261 24710 32268
intro 32269
mp 32264 32265 32270
intro 32271
mp 32241 32242 32272
intro 32273
gen 32274
mp 310 32215 32275
intro 32276
mp 235 4852 3158
mp 3165 32278 4859
intro 32279
mp 192 17851 32280
intro 32281
gen 32282
mp 237 32277 32283
intro 32284
= 221 220
* 112 193
= 220 32287
imp 32288 18388
imp 1870 32289
= 32287 221
= 112 5
imp 32291 32292
imp 6742 32293
all 32294
spec 226 5 3158
spec 32295 17 32296
spec 32290 1 32297
mp 447 32298 12579
* 112 6
= 1 32300
refl 220
law 32302
subst 32301 220 221 3158 32303
mp 32286 32299 32304
subst 3717 5 17 32305 3875
mp 37 3158 32306
intro 32307
= 32287 220
imp 32309 12038
imp 132 32310
* 127 193
= 32312 221
= 127 5
imp 32313 32314
imp 3202 32315
all 32316
spec 226 17 3158
spec 32317 5 32318
spec 32311 1 32319
mp 117 32320 3158
mp 222 32321 3158
mp 37 3158 32322
intro 32323
mp 12564 32308 32324
intro 32325
dne 32326
intro 32327
gen 32328
gen 32329
gen 32330
mp 230 32285 32331
intro 32332
= 31155 0
= 127 128
= 1 6490
refl 5581
law 32337
subst 32336 5581 112 6494 32338
subst 32335 0 1 4859 32339
subst 11555 113 17 3158 32340
intro 32341
= 31716 0
= 10362 0
imp 32344 191
spec 218 64 3158
spec 32345 1 32346
+ 10361 5
= 32348 1
= 1 31845
mulS 1 5
law 32351
refl 31155
law 32353
subst 32350 31155 31716 32352 32354
subst 32349 31155 0 3158 32355
mp 32343 32347 32356
mp 191 32342 32357
intro 32358
+ 32300 31155
+ 32300 0
= 32360 32361
+ 1 31845
= 32363 16855
= 31845 0
imp 32364 32365
+ 1 14056
= 32367 13
= 14056 5
imp 32368 32369
all 32370
spec 46 31155 3158
spec 32371 0 32372
spec 32366 32300 32373
* 127 168
+ 32375 31845
= 32376 1
* 113 6
* 5917 168
= 32379 1
* 17 6
* 112 168
= 32382 1
+ 32375 0
= 1 32384
add0 32300
law 32386
refl 32361
law 32388
subst 32385 32361 32300 32387 32389
= 1 32375
refl 32300
law 32392
subst 32391 32300 32381 3158 32393
subst 32383 32300 32361 32390 32394
= 32379 2472
refl 32378
law 32397
subst 32396 113 17 3158 32398
subst 32380 32381 32361 32395 32399
+ 2812 112
+ 64 32401
+ 1 32402
= 1 32379
* 5865 4192
* 14150 5837
= 32406 1
+ 1 64
+ 32408 32401
+ 30246 1
+ 5 10362
= 32410 32411
spec 22 64 14221
spec 32412 32401 32413
* 1 4192
* 112 4192
+ 32415 32416
* 5 5837
* 127 5837
+ 32418 32419
= 32420 1
+ 32408 32416
+ 30246 32419
= 32423 32410
= 32419 1
+ 112 2812
spec 6485 2812 6486
+ 8480 148
+ 8482 146
= 32429 1
+ 112 148
+ 127 146
= 32432 128
refl 32431
law 32434
subst 32433 148 2812 6315 32435
= 32429 6464
refl 32428
law 32438
subst 32437 8480 112 8488 32439
subst 32430 32431 32426 32436 32440
spec 8500 5 8506
subst 32425 32428 32426 32441 32442
subst 32425 32426 32401 32427 32443
refl 32422
law 32445
subst 32424 32416 32401 32444 32446
+ 1 32419
= 32420 32448
= 32418 1
+ 52 64
+ 2844 10361
+ 1 10361
= 32452 32453
refl 32451
law 32455
subst 32454 52 1 13666 32456
spec 13672 5 13674
subst 32450 32451 32408 32457 32458
refl 32417
law 32460
subst 32449 32415 32408 32459 32461
subst 32421 32422 32409 32447 32462
spec 14179 4192 14181
subst 32407 32417 32409 32463 32464
subst 32407 32409 32403 32414 32465
* 5865 6
* 14150 168
= 32468 14177
refl 32467
law 32470
subst 32469 6 4192 4226 32471
subst 32396 113 5865 14245 32398
subst 32380 32467 32405 32472 32473
subst 32380 32405 32403 32466 32474
subst 32404 32378 32403 32475 32398
+ 32401 32408
+ 6307 127
+ 32478 30246
= 32479 1
+ 64 112
+ 1 32481
+ 2812 32482
+ 10361 127
+ 5 32484
+ 6307 32485
= 32486 1
+ 2812 32481
+ 1 32488
+ 6307 32484
+ 5 32490
= 32491 8
+ 6307 10362
+ 10361 6308
= 32493 32494
spec 30421 64 30422
spec 32495 112 32496
refl 32489
law 32498
subst 32492 32488 32402 32497 32499
spec 30421 1 30422
spec 29475 32481 32501
subst 32487 32489 32403 32500 32502
+ 112 32408
+ 2812 32504
+ 127 30246
+ 6307 32506
= 32507 6308
= 32506 1
+ 112 64
+ 1 32510
+ 127 10361
+ 5 32512
= 32513 8
spec 6485 64 6486
refl 32511
law 32516
subst 32514 32510 32481 32515 32517
spec 5900 64 28054
subst 32509 32511 32482 32518 32519
refl 32505
law 32521
subst 32508 32504 32482 32520 32522
+ 32478 1
+ 6307 128
= 32524 32525
+ 869 5
+ 32527 1
= 32528 30417
all 32529
spec 23 2812 3158
spec 32530 112 32531
spec 32526 32408 32532
subst 32480 32505 32483 32523 32533
subst 32480 32483 32403 32503 32534
+ 32401 31155
+ 32478 31845
= 32537 32524
= 31845 1
= 31845 59
subst 32540 6 4192 4226 32354
subst 32539 32415 32408 32459 32541
refl 32536
law 32543
subst 32538 31155 32408 32542 32544
= 32376 32363
= 32375 1
= 32375 4895
subst 32548 6 4192 4226 32393
subst 32547 32416 32401 32444 32549
refl 32360
law 32551
subst 32546 32300 32401 32550 32552
subst 32377 32536 32477 32545 32553
subst 32377 32477 32403 32535 32554
subst 32377 32403 32378 32476 32555
subst 32377 32378 32361 32400 32556
mp 32362 32374 32557
mp 32334 32359 32558
mp 12038 3158 32559
intro 32560
gen 32561
mp 116 3158 32562
intro 32563
dne 32564
intro 32565
intro 32566
gen 32567
gen 32568
gen 32569
mp 227 32333 32570
intro 32571
+ 5 193
= 32573 0
= 193 0
imp 32574 32575
imp 217 32576
all 32577
= 16855 0
imp 32579 990
ind 217
mp 32580 32581 16873
= 9 0
nz 8
law 32584
s 18
= 32586 1
+ 17 6
= 1 32588
addS 5 1
law 32590
refl 32573
law 32592
subst 32589 32573 9 32591 32593
subst 32587 32573 0 3158 32594
mp 32583 32585 32595
intro 32596
dne 32597
intro 32598
intro 32599
gen 32600
mp 32578 32582 32601
gen 32602
mp 219 32572 32603
intro 32604
spec 24239 1 24240
mp 108 32606 3158
mp 187 32607 3158
mp 186 23626 32608
mp 204 32609 3158
mp 18911 23622 32610
intro 32611
dne 32612
intro 32613
intro 32614
gen 32615
gen 32616
mp 215 32605 32617
intro 32618
spec 1863 1 3158
= 18400 1
= 1 133
refl 135
law 32623
subst 32622 135 17 3158 32624
subst 8556 17 135 32625 8934
= 18400 128
+ 112 193
+ 127 6
= 1 32629
= 32629 1
+ 127 4192
= 32632 1
+ 51 5917
= 32634 231
refl 5896
law 32636
subst 32635 113 5865 14245 32637
+ 127 231
+ 51 128
= 32639 32640
spec 28046 51 28047
spec 32641 1 32642
subst 32633 5896 14148 32638 32643
= 32629 128
refl 32628
law 32646
subst 32645 193 231 30035 32647
subst 32631 5895 14148 32644 32648
subst 32630 32628 14148 32649 32647
+ 5839 1
+ 5893 5
= 32652 1
+ 5893 1
= 32654 32640
spec 15778 112 15779
spec 32655 1 32656
subst 32653 5896 14148 32638 32657
= 18400 13
refl 737
law 32660
subst 32659 373 5839 6504 32661
subst 32621 32651 14148 32658 32662
subst 32621 14148 32628 32650 32663
subst 32627 193 5 30709 32664
subst 32621 135 17 32626 32665
mp 1828 32620 32666
intro 32667
mp 1865 3158 32668
intro 32669
gen 32670
mp 196 17852 32671
intro 32672
dne 32673
mp 1831 3158 32674
intro 32675
= 112 113
subst 32677 0 1 4859 5587
subst 8738 25 5 3158 32678
mp 37 3158 32679
intro 32680
dne 32681
mp 1831 3158 32682
intro 32683
mp 192 32676 32684
intro 32685
dne 32686
mp 1831 3158 32687
intro 32688
gen 32689
mp 107 3158 32690
intro 32691
dne 32692
intro 32693
intro 32694
gen 32695
gen 32696
mp 211 32619 32697
intro 32698
imp 1414 18317
all 32700
imp 206 32701
all 32702
imp 97 89
imp 32704 4023
all 32705
ind 206
mp 97 3158 3877
intro 32708
dne 32709
intro 32710
gen 32711
mp 32706 32707 32712
spec 175 1 3158
spec 174 17 32714
spec 12576 1 3158
= 634 6
imp 32717 89
all 32718
imp 32719 89
imp 707 32720
spec 175 17 3158
spec 32721 1 32722
mp 121 32723 3158
subst 4153 193 5 30709 32724
mp 1831 3158 32725
intro 32726
mp 362 32716 32727
mp 354 32715 32728
subst 31833 193 5 30709 32729
mp 17753 3158 32730
intro 32731
gen 32732
mp 196 17852 32733
intro 32734
dne 32735
mp 18317 3158 32736
intro 32737
spec 97 6 3158
subst 18349 0 1 4859 32739
mp 18317 3158 32740
intro 32741
mp 192 32738 32742
intro 32743
dne 32744
intro 32745
gen 32746
intro 32747
gen 32748
mp 32703 32713 32749
mp 207 32699 32750
intro 32751
imp 32575 89
= 6 193
imp 32754 89
all 32755
imp 32756 89
imp 32753 32757
imp 198 32758
all 32759
imp 990 89
= 0 193
imp 32762 89
all 32763
imp 32764 89
imp 32761 32765
ind 198
mp 990 3158 3174
intro 32768
dne 32769
intro 32770
mp 32766 32767 32771
= 193 193
spec 32755 1 3158
refl 193
law 32775
mp 32773 32774 32776
intro 32777
intro 32778
intro 32779
gen 32780
mp 32760 32772 32781
mp 199 32752 32782
intro 32783
spec 110 1 3158
spec 109 5 32785
subst 3717 5 1 3158 3875
mp 4054 32786 32787
mp 204 23627 32788
mp 18911 23622 32789
intro 32790
intro 32791
gen 32792
gen 32793
mp 190 32784 32794
intro 32795
nz 1
law 32797
= 32573 4202
+ 1 6
= 32800 16855
= 6 0
imp 32801 32802
+ 1 168
= 32804 13
= 168 5
imp 32805 32806
all 32807
spec 46 193 3158
spec 32808 0 32809
spec 32803 5 32810
= 32588 1
= 1 4204
refl 4202
law 32814
subst 32813 4202 5 4208 32815
subst 29996 5 4202 32816 3158
+ 17 4192
= 32818 1
+ 17 231
= 32820 30005
spec 27891 51 27892
spec 32821 1 32822
subst 32819 14208 29993 30003 32823
= 32588 25
subst 32825 193 231 30035 32593
subst 32812 14207 29993 32824 32826
subst 32812 29993 7 30015 32827
subst 32812 7 4202 32817 32828
mp 32799 32811 32829
mp 32575 32798 32830
mp 89 3158 32831
intro 32832
gen 32833
mp 179 3158 32834
intro 32835
dne 32836
intro 32837
gen 32838
mp 182 32796 32839
intro 32840
spec 32105 1 3158
+ 373 5
= 32843 193
= 1 135
refl 25
law 32846
subst 32845 25 5 3158 32847
subst 3717 5 25 32848 3875
= 32843 1
+ 51 42
s 25
s 135
= 1 32853
= 32853 1
+ 42 51
+ 5 112
+ 32857 51
= 32858 1
+ 1 5837
spec 14209 17 14211
+ 1 4199
+ 5 5869
= 32863 8
refl 32862
law 32865
subst 32864 4199 5837 5868 32866
+ 32857 1
= 32868 27889
spec 22 17 14221
spec 32869 51 32870
subst 32859 32862 32860 32867 32871
subst 32859 32860 32851 32861 32872
s 42
= 1 32858
+ 42 0
s 32876
+ 32857 0
s 32878
= 32879 193
add0 42
law 32881
refl 32877
law 32883
subst 32880 32876 42 32882 32884
addS 42 0
law 32886
subst 32859 32877 32874 32885 32887
refl 32856
law 32889
subst 32875 32856 32874 32888 32890
= 32853 193
spec 5866 1 5867
refl 32852
law 32894
subst 32892 25 42 32893 32895
subst 32855 32874 32856 32891 32896
subst 32855 32856 32851 32873 32897
subst 32854 32852 32851 32898 32895
+ 5839 5
= 32900 1
+ 51 135
= 32902 231
refl 30005
law 32904
subst 32903 25 42 32893 32905
= 32651 5896
spec 15778 17 15779
spec 32907 1 32908
subst 32901 30005 32851 32906 32909
= 32843 13
refl 169
law 32912
subst 32911 168 5837 5883 32913
subst 32850 30004 32851 32910 32914
subst 32850 32851 32852 32899 32915
subst 32844 25 5 32849 32916
mp 170 32842 32917
intro 32918
mp 32107 3158 32919
intro 32920
gen 32921
mp 107 3158 32922
intro 32923
dne 32924
intro 32925
gen 32926
gen 32927
mp 176 32841 32928
intro 32929
spec 130 1 3158
+ 113 5
= 32932 18
= 5918 113
= 5917 112
imp 32934 32935
= 8247 8
= 8246 5
imp 32937 32938
all 32939
spec 40 113 3158
spec 32940 17 32941
spec 32936 5 32942
+ 5917 17
= 32944 1
+ 1 32857
+ 133 5
= 1 32947
= 32947 1
+ 5832 5
= 32950 1
+ 5 5865
spec 32 112 27907
+ 17 5917
= 32954 25
refl 27889
law 32956
subst 32955 113 5865 14245 32957
+ 5832 1
+ 17 128
= 32959 32960
spec 14368 112 14369
spec 32961 1 32962
subst 32951 27889 32952 32958 32963
subst 32951 32952 32946 32953 32964
= 32947 13
spec 6485 5 6486
refl 159
law 32968
subst 32966 135 32857 32967 32969
subst 32949 32868 32946 32965 32970
subst 32948 159 32946 32971 32969
+ 5865 5
+ 14150 17
= 32974 1
+ 1 135
+ 5 133
= 32977 8
refl 32976
law 32979
subst 32978 135 32857 32967 32980
spec 14220 5 14222
subst 32975 32976 32946 32981 32982
= 32944 42
refl 32932
law 32985
subst 32984 113 5865 14245 32986
subst 32945 32973 32946 32983 32987
subst 32945 32946 159 32972 32988
subst 32945 159 18 3158 32989
mp 32933 32943 32990
mp 114 32931 32991
intro 32992
mp 132 3158 32993
intro 32994
gen 32995
mp 162 3158 32996
intro 32997
dne 32998
intro 32999
gen 33000
gen 33001
gen 33002
mp 167 32930 33003
intro 33004
= 6393 146
imp 33006 89
all 33007
imp 33008 89
= 6405 3055
imp 33010 89
all 33011
imp 33012 89
+ 2812 4895
+ 3055 33014
= 33015 146
spec 33011 33014 3158
+ 6307 64
+ 5683 33018
= 33019 2749
= 1 27490
refl 547
law 33022
subst 33021 547 127 3158 33023
subst 8148 127 547 33024 8150
* 27490 5
+ 6307 33026
+ 5683 33027
* 27490 1
= 33028 33029
subst 14083 113 17 3158 14101
subst 8556 17 113 33031 8934
= 33028 1
+ 2812 869
+ 4414 33034
+ 64 33035
* 547 113
* 27490 5917
= 1 33038
= 33038 1
+ 5 274
* 33041 5865
+ 17 584
* 33043 14150
= 33044 1
+ 64 2812
+ 4414 869
+ 33046 33047
+ 10361 6307
+ 2406 11743
+ 33049 33050
= 33051 1
+ 2812 33047
+ 64 33053
+ 6307 33050
+ 10361 33055
= 33056 10362
+ 6307 27564
+ 2406 6308
= 33058 33059
spec 30421 4414 30422
spec 33060 869 33061
refl 33054
law 33063
subst 33057 33053 33035 33062 33064
+ 33049 1
= 33066 32494
spec 22343 2812 22344
spec 33067 33047 33068
subst 33052 33054 33036 33065 33069
* 5 5865
* 274 5865
+ 33071 33072
* 17 14150
* 584 14150
+ 33074 33075
= 33076 1
+ 33046 33072
+ 33049 33075
= 33079 33066
= 33075 1
+ 4413 3055
+ 4278 5683
= 33083 1
+ 4414 3055
+ 2406 5683
= 33086 27564
refl 33085
law 33088
subst 33087 3055 869 21230 33089
+ 1 5683
= 33083 33091
refl 33082
law 33093
subst 33092 4413 4414 21274 33094
subst 33084 33085 33047 33090 33095
* 584 8
+ 4278 13699
= 33097 33098
spec 14888 1 14889
spec 33099 112 33100
subst 33081 33082 33047 33096 33101
refl 33078
law 33103
subst 33080 33072 33047 33102 33104
+ 1 33075
= 33076 33106
= 33074 1
+ 59 2812
+ 69 6307
= 33110 6309
refl 33109
law 33112
subst 33111 59 64 21476 33113
spec 72 112 21874
subst 33108 33109 33046 33114 33115
refl 33073
law 33117
subst 33107 33071 33046 33116 33118
subst 33077 33078 33048 33105 33119
* 33043 1
+ 70 13699
= 33121 33122
spec 14410 274 14411
spec 33123 5865 33124
subst 33045 33073 33048 33120 33125
subst 33045 33048 33036 33070 33126
* 33041 113
* 33043 5917
= 33129 33121
refl 33128
law 33131
subst 33130 113 5865 14245 33132
* 1 5917
= 33038 33134
spec 11367 5 11368
refl 33037
law 33137
subst 33135 547 33041 33136 33138
subst 33040 33128 33042 33133 33139
subst 33040 33042 33036 33127 33140
subst 33039 33037 33036 33141 33138
+ 4414 2812
+ 64 33143
+ 869 33144
+ 2406 6307
+ 10361 33146
+ 11743 33147
= 33148 1
+ 869 33143
+ 64 33150
+ 11743 33146
+ 10361 33152
= 33153 10362
= 33152 1
+ 869 2812
+ 4414 33156
+ 11743 6307
+ 2406 33158
= 33159 27564
+ 11743 1
+ 1 11743
= 33161 33162
spec 15 869 3158
spec 33163 2812 33164
refl 33157
law 33166
subst 33160 33156 33034 33165 33167
+ 11743 27564
+ 2406 33161
= 33169 33170
+ 14668 8
+ 14668 1
+ 5 33173
= 33172 33174
all 33175
spec 34 869 3158
spec 33176 4414 33177
spec 33171 2812 33178
subst 33155 33157 33035 33168 33179
refl 33151
law 33181
subst 33154 33150 33035 33180 33182
+ 11743 10362
+ 10361 33161
= 33184 33185
spec 33176 64 33177
spec 33186 33143 33187
subst 33149 33151 33036 33183 33188
* 547 1
+ 2812 33190
+ 869 33191
+ 11743 33027
= 33193 33161
= 33027 1
+ 64 4414
+ 2812 33196
+ 10361 2406
+ 6307 33198
= 33199 1
+ 2812 4414
+ 64 33201
+ 6307 2406
+ 10361 33203
= 33204 10362
spec 6310 4414 6311
refl 33202
law 33207
subst 33205 33201 33143 33206 33208
spec 32495 4414 32496
subst 33200 33202 33144 33209 33210
= 33027 6308
= 33026 1
* 33041 1
* 33043 5
= 33215 1
+ 59 4413
+ 69 4278
= 33218 1
+ 64 4413
+ 10361 4278
= 33221 10362
refl 33220
law 33223
subst 33222 4413 4414 21274 33224
= 33218 21888
refl 33217
law 33227
subst 33226 59 64 21476 33228
subst 33219 33220 33196 33225 33229
spec 33123 1 33124
subst 33216 33217 33196 33230 33231
= 33026 64
refl 33190
law 33234
subst 33233 547 33041 33136 33235
subst 33213 33214 33196 33232 33236
refl 33191
law 33238
subst 33212 33190 33196 33237 33239
subst 33195 33197 33144 33211 33240
refl 33192
law 33242
subst 33194 33191 33144 33241 33243
+ 1 33027
= 33028 33245
+ 3055 33191
refl 33247
law 33248
subst 33246 3055 869 21230 33249
subst 33033 33192 33145 33244 33250
subst 33033 33145 33036 33189 33251
subst 33033 33036 33037 33142 33252
subst 33030 113 17 33032 33253
subst 33020 547 127 33025 33254
mp 33016 33017 33255
intro 33256
mp 33013 3158 33257
intro 33258
gen 33259
mp 116 3158 33260
intro 33261
dne 33262
mp 33009 3158 33263
intro 33264
gen 33265
mp 131 3158 33266
intro 33267
dne 33268
intro 33269
intro 33270
gen 33271
gen 33272
gen 33273
gen 33274
mp 158 33005 33275
intro 33276
+ 1133 1
= 33278 133
imp 33279 89
all 33280
imp 33281 89
+ 3058 1
= 33283 1133
imp 33284 89
all 33285
imp 33286 89
+ 1133 8
= 33288 133
spec 33285 8 3158
+ 3058 18
= 33291 5865
+ 27490 1
= 33291 33293
= 33291 1
+ 5 5890
+ 1 33296
+ 547 113
+ 27490 5917
= 1 33299
= 33299 1
+ 33041 5865
+ 33043 14150
= 33303 1
+ 1 5890
+ 5 33305
spec 32 5890 27907
+ 274 5865
+ 5 33308
+ 584 14150
+ 17 33310
= 33311 25
= 33310 1
+ 1 1133
+ 5 3058
= 33315 8
spec 11367 112 11368
refl 33314
law 33318
subst 33316 1133 5890 33317 33319
spec 20012 1 20013
spec 5857 112 33321
subst 33313 33314 33305 33320 33322
refl 33309
law 33324
subst 33312 33308 33305 33323 33325
+ 33043 1
+ 17 1204
= 33327 33328
spec 14368 274 14369
spec 33329 5865 33330
subst 33304 33309 33306 33326 33331
subst 33304 33306 33297 33307 33332
+ 33041 113
+ 33043 5917
= 33335 33327
refl 33334
law 33337
subst 33336 113 5865 14245 33338
+ 1 5917
= 33299 33340
refl 33298
law 33342
subst 33341 547 33041 33136 33343
subst 33301 33334 33302 33339 33344
subst 33301 33302 33297 33333 33345
subst 33300 33298 33297 33346 33343
+ 5890 13
+ 127 584
+ 33349 12567
= 33350 1
+ 1 33041
+ 112 33352
+ 5 33043
+ 127 33354
= 33355 1
+ 112 33041
+ 1 33357
+ 127 33043
+ 5 33359
= 33360 8
+ 127 25
= 33362 32960
spec 28046 5 28047
spec 33363 274 33364
refl 33358
law 33366
subst 33361 33357 33296 33365 33367
spec 5900 33041 28054
subst 33356 33358 33297 33368 33369
+ 274 13
+ 112 33371
+ 584 12567
+ 127 33373
= 33374 128
= 33373 1
+ 1 547
+ 5 27490
= 33378 8
refl 33377
law 33380
subst 33379 547 33041 33136 33381
spec 5857 5 33321
subst 33376 33377 33352 33382 33383
refl 33372
law 33385
subst 33375 33371 33352 33384 33386
+ 33349 1
+ 127 1204
= 33388 33389
+ 547 1
= 33391 28043
all 33392
spec 23 112 3158
spec 33393 274 33394
spec 33390 13 33395
subst 33351 33372 33353 33387 33396
subst 33351 33353 33297 33370 33397
+ 5890 8
+ 33349 18
= 33400 33388
refl 33399
law 33402
subst 33401 8 13 27849 33403
+ 1 18
= 33291 33405
refl 33288
law 33407
subst 33406 1133 5890 33317 33408
subst 33295 33399 33348 33404 33409
subst 33295 33348 33297 33398 33410
subst 33295 33297 33298 33347 33411
subst 33294 113 17 33032 33412
subst 33292 547 127 33025 33413
mp 33289 33290 33414
intro 33415
mp 33287 3158 33416
intro 33417
gen 33418
mp 116 3158 33419
intro 33420
dne 33421
mp 33282 3158 33422
intro 33423
gen 33424
mp 131 3158 33425
intro 33426
dne 33427
intro 33428
intro 33429
gen 33430
gen 33431
gen 33432
gen 33433
mp 145 33277 33434
intro 33435
= 5898 17
spec 8243 8 3158
+ 274 18
= 33439 1
= 33439 13
= 1 8246
subst 33442 5917 112 3158 25430
subst 11554 112 5917 33443 11710
+ 1 14150
+ 8246 5
= 1 33446
= 33446 1
+ 25590 5
= 33449 1
+ 5 6484
spec 32 127 27907
+ 17 547
= 33453 25
spec 5846 1 5847
refl 5899
law 33456
subst 33454 128 6484 33455 33457
+ 25590 1
+ 17 2262
= 33459 33460
spec 14368 127 14369
spec 33461 1 33462
subst 33450 5899 33451 33458 33463
subst 33450 33451 33445 33452 33464
= 33446 13
spec 5846 5 5847
refl 5918
law 33468
subst 33466 5917 14150 33467 33469
subst 33448 14219 33445 33465 33470
subst 33447 5918 33445 33471 33469
+ 127 13
+ 274 12567
= 33474 1
+ 5 8246
= 33476 8
refl 33340
law 33478
subst 33477 5917 14150 33467 33479
spec 5858 1 5859
spec 28045 5 33481
subst 33475 33340 33445 33480 33482
= 33439 2262
refl 5898
law 33485
subst 33484 8 13 27849 33486
subst 33440 33473 33445 33483 33487
subst 33440 33445 5918 33472 33488
subst 33441 5917 112 33444 33489
subst 33440 113 17 33032 33490
mp 33437 33438 33491
intro 33492
mp 8245 3158 33493
intro 33494
gen 33495
mp 116 3158 33496
intro 33497
dne 33498
mp 6742 3158 33499
intro 33500
gen 33501
mp 116 3158 33502
intro 33503
dne 33504
intro 33505
intro 33506
gen 33507
gen 33508
gen 33509
mp 126 33436 33510
intro 33511
spec 106 0 3158
= 4204 1
subst 33514 5 1 3158 4208
mp 16863 33513 33515
intro 33516
intro 33517
gen 33518
gen 33519
mp 111 33512 33520
intro 33521
= 6313 193
spec 100 51 3158
= 1 6
subst 33525 193 231 30035 32776
subst 30023 231 193 33526 30021
mp 33523 33524 33527
intro 33528
gen 33529
mp 103 33522 33530
intro 33531
spec 95 1 3158
spec 3 1 3158
mp 3 33533 33534
intro 33535
gen 33536
mp 98 33532 33537
intro 33538
= 16855 1
spec 90 0 3158
mp 33540 33541 16869
intro 33542
gen 33543
mp 93 33539 33544
intro 33545
* 69 193
* 17 221
= 33547 33548
imp 84 33549
all 33550
* 5 16801
= 1100 33552
ind 84
* 69 0
= 33555 1
* 5 0
= 6206 70
= 1 33557
mul0 1
law 33560
refl 16801
law 33562
subst 33559 16801 0 33561 33563
refl 33557
law 33565
subst 33558 0 16801 33564 33566
= 1 6206
mul0 5
law 33569
subst 33568 33557 0 33570 33566
subst 3165 33557 33552 33567 33571
mul0 59
law 33573
subst 33556 0 33552 33572 33574
mp 33553 33554 33575
* 421 6
= 33577 1
+ 82 69
* 421 5
+ 33580 421
= 33581 1
+ 83 69
+ 30632 421
= 33584 1
+ 59 5
* 17 33586
+ 69 17
* 112 33588
= 33589 328
= 1 32381
mulS 5 1
law 33592
refl 221
law 33594
subst 33591 221 33586 33593 33595
refl 33587
law 33597
subst 33590 33586 221 33596 33598
= 1 33589
+ 69 1
* 112 33601
+ 30632 328
= 33602 33603
spec 13652 59 13653
spec 33604 5 33605
subst 33600 33587 33583 33606 33598
subst 33585 33587 33548 33599 33607
= 33581 29807
refl 33579
law 33610
subst 33609 82 83 3158 33611
subst 33582 33583 33548 33608 33612
mulS 69 1
law 33614
subst 33578 33579 33548 33613 33615
intro 33616
gen 33617
mp 33551 33576 33618
gen 33619
gen 33620
mp 87 33546 33621
intro 33622
* 8141 5
= 33624 1
* 1 18
* 5 8141
= 33627 1
+ 6481 64
+ 2812 10361
= 33630 1
+ 70 64
+ 148 10361
= 33633 6161
spec 66 1 3158
spec 65 5 33635
refl 33632
law 33637
subst 33634 64 59 33636 33638
= 33630 32453
spec 65 17 33635
refl 33629
law 33642
subst 33640 6481 70 33641 33643
subst 33631 33632 77 33639 33644
* 5 113
+ 2812 59
= 33646 33647
spec 73 17 13673
spec 33648 5 33649
subst 33628 33629 77 33645 33650
* 8141 1
* 1 8141
= 33652 33653
spec 66 18 3158
spec 33654 1 33655
subst 33625 33626 77 33651 33656
gen 33657
gen 33658
gen 33659
mp 81 33623 33660
intro 33661
* 17 32573
+ 69 220
= 33663 33664
imp 72 33665
all 33666
* 5 16855
+ 59 33557
= 33668 33669
ind 72
* 17 4202
= 33672 1
= 69 1
+ 59 0
+ 69 0
= 33676 33601
refl 33675
law 33678
subst 33677 0 33557 33571 33679
= 1 33676
add0 59
law 33682
subst 33681 33675 59 33683 33679
subst 33674 33675 33669 33680 33684
= 33672 70
refl 33668
law 33687
subst 33686 16855 1 16869 33688
subst 33673 59 33669 33685 33689
mp 33670 33671 33690
* 112 32588
= 33692 1
* 17 9
* 112 32586
= 33695 1
+ 68 17
* 112 18
+ 33698 112
= 33699 1
+ 71 17
+ 421 148
+ 33702 112
= 33703 1
+ 70 17
+ 69 33705
+ 148 112
+ 421 33707
= 33708 11444
mulS 17 1
law 33710
subst 32301 220 33705 33711 32303
refl 33706
law 33713
subst 33709 33705 220 33712 33714
+ 33702 1
+ 421 6161
= 33716 33717
+ 5456 5
+ 33719 1
+ 5456 8
= 33720 33721
all 33722
spec 23 69 3158
spec 33723 70 33724
spec 33718 17 33725
subst 33704 33706 33664 33715 33726
= 33699 5865
refl 33697
law 33729
subst 33728 68 71 3158 33730
subst 33700 33701 33664 33727 33731
mulS 17 8
law 33733
subst 33696 33697 33664 33732 33734
= 33692 328
refl 33663
law 33737
subst 33736 32573 9 32591 33738
subst 33693 33694 33664 33735 33739
intro 33740
gen 33741
mp 33667 33691 33742
gen 33743
gen 33744
mp 75 33662 33745
intro 33746
= 221 31482
imp 65 33748
all 33749
= 16801 48
ind 65
= 33557 1
subst 33753 0 48 14530 33561
mp 33751 33752 33754
= 32381 1
= 33588 1
+ 64 5
= 1 24255
spec 62 1 3158
spec 61 5 33760
refl 31482
law 33762
subst 33759 31482 33758 33761 33763
= 33588 42
refl 33586
law 33766
subst 33765 59 64 3158 33767
subst 33757 33758 31482 33764 33768
subst 33756 33586 31482 33769 33593
intro 33770
gen 33771
mp 33750 33755 33772
gen 33773
mp 67 33747 33774
intro 33775
* 6 193
+ 221 193
= 33777 33778
imp 61 33779
all 33780
+ 16801 0
= 31605 33782
ind 61
= 31609 1
+ 33557 0
= 1 33786
add0 16801
law 33788
refl 33782
law 33790
subst 33787 33782 16801 33789 33791
subst 3165 16801 33782 33792 33564
subst 33785 0 33782 33793 31613
mp 33783 33784 33794
* 168 6
= 33796 1
+ 909 168
= 33798 1
+ 60 6
+ 69 5
+ 33801 168
= 33802 1
+ 60 5
s 33804
+ 33801 17
s 33806
= 33807 1
+ 33586 1
s 33809
+ 33588 5
s 33811
= 33812 1
+ 33586 193
+ 33588 6
= 33815 32800
refl 33814
law 33817
subst 33816 33586 221 33596 33818
= 1 33815
addS 33586 1
law 33821
subst 33820 33814 33810 33822 33818
subst 33813 33814 33778 33819 33823
= 33807 193
+ 33801 1
+ 33601 5
= 33826 33827
+ 517 1
+ 11444 5
= 33829 33830
all 33831
spec 29 59 3158
spec 33832 1 33833
spec 33828 5 33834
refl 33805
law 33836
subst 33825 33804 33809 33835 33837
subst 33808 33810 33778 33824 33838
addS 60 5
law 33840
subst 33803 33805 33778 33839 33841
= 33798 32804
subst 33843 58 60 3158 31729
subst 33799 33800 33778 33842 33844
mulS 6 1
law 33846
subst 33797 31727 33778 33845 33847
intro 33848
gen 33849
mp 33781 33795 33850
gen 33851
mp 63 33776 33852
intro 33853
* 51 193
= 33855 193
imp 56 33856
all 33857
* 51 0
= 33859 0
ind 56
mul0 51
law 33862
mp 33860 33861 33863
* 51 6
= 33865 1
+ 55 51
+ 240 51
= 33868 1
+ 55 0
s 33870
+ 240 0
s 33872
= 33873 1
s 55
= 241 193
refl 33875
law 33877
subst 33876 55 1 3158 33878
= 33873 193
add0 55
law 33881
refl 33871
law 33883
subst 33880 33870 55 33882 33884
subst 33874 33875 193 33879 33885
addS 55 0
law 33887
subst 33869 33871 193 33886 33888
mulS 51 1
law 33890
subst 33866 33867 193 33889 33891
intro 33892
gen 33893
mp 33858 33864 33894
mp 57 33854 33895
intro 33896
= 2844 1
+ 16801 1
+ 33557 5
= 33900 1
= 33900 13
refl 33899
law 33903
subst 33902 16801 0 33561 33904
subst 33901 2 1 33534 33905
mulS 1 0
law 33907
subst 33898 33899 1 33906 33908
gen 33909
mp 54 33897 33910
intro 33911
* 0 193
= 33913 0
imp 49 33914
all 33915
* 0 0
= 33917 0
ind 49
mul0 0
law 33920
mp 33918 33919 33921
* 0 6
= 33923 1
+ 48 0
+ 14496 0
= 33926 1
add0 48
law 33928
subst 33927 48 0 3158 33929
mulS 0 1
law 33931
subst 33924 33925 0 33930 33932
intro 33933
gen 33934
mp 33916 33922 33935
mp 50 33912 33936
intro 33937
= 113 25
imp 33939 12038
= 128 8
imp 33941 32314
all 33942
spec 40 17 3158
spec 33943 5 33944
spec 33940 1 33945
= 135 1
= 32857 1
subst 33948 13 8 12582 3158
subst 33947 42 8 33949 32893
mp 36 33946 33950
intro 33951
gen 33952
gen 33953
gen 33954
mp 47 33938 33955
intro 33956
+ 17 193
= 33958 32573
imp 33959 37
imp 38 33960
all 33961
= 4202 16855
imp 33963 104
ind 38
subst 33514 16855 1 16869 3158
subst 3984 4202 1 33966 32816
intro 33967
mp 33964 33965 33968
= 32852 9
inj 25 8
law 33971
+ 112 6
= 33973 1
subst 33974 32573 9 32591 3158
= 1 33973
addS 17 1
law 33977
refl 33958
law 33979
subst 33976 33958 32852 33978 33980
subst 32855 33958 9 33975 33981
mp 33970 33972 33982
mp 36 3158 33983
intro 33984
intro 33985
gen 33986
mp 33962 33969 33987
gen 33988
gen 33989
mp 41 33957 33990
intro 33991
+ 112 18
= 33993 1
+ 8141 5
= 33995 1
+ 12567 1
+ 14358 1
= 33998 28300
spec 14368 17 14369
spec 33999 1 34000
= 33995 13
refl 19
law 34003
subst 34002 18 12567 14423 34004
subst 33996 33997 31 34001 34005
= 1 33995
= 8142 28299
spec 5920 5 5921
spec 34008 1 34009
subst 34007 19 20 34010 34004
subst 33994 19 31 34006 34011
gen 34012
gen 34013
gen 34014
mp 35 33992 34015
intro 34016
+ 17 13
+ 135 17
= 1 34019
spec 5920 1 5921
spec 14367 5 34021
refl 26
law 34023
subst 34020 26 34018 34022 34024
= 33993 113
refl 20
law 34027
subst 34026 8 13 27849 34028
subst 33994 34018 26 34025 34029
subst 33996 20 26 34030 34010
gen 34031
gen 34032
gen 34033
mp 30 34017 34034
intro 34035
+ 18 193
+ 17 32573
= 34037 34038
imp 21 34039
all 34040
+ 8 0
+ 5 16855
= 34042 34043
ind 21
+ 18 0
= 34046 1
= 18 25
= 1 4202
refl 16855
law 34050
subst 34049 16855 1 16869 34051
subst 34048 1 16855 34052 8188
add0 8
law 34054
subst 34047 8 34043 34053 34055
mp 34044 34045 34056
+ 8141 6
= 34058 1
s 19
s 33995
= 34061 1
s 20
s 33993
= 34064 1
+ 17 9
+ 112 32586
= 34067 113
refl 34066
law 34069
subst 34068 9 32573 32594 34070
= 1 34067
addS 17 8
law 34073
subst 34072 34066 34063 34074 34070
subst 34065 34066 34038 34071 34075
= 34061 193
refl 34060
law 34078
subst 34077 19 20 3158 34079
subst 34062 34063 34038 34076 34080
addS 18 1
law 34082
subst 34059 34060 34038 34081 34083
intro 34084
gen 34085
mp 34041 34057 34086
gen 34087
gen 34088
mp 24 34036 34089
intro 34090
= 32573 29988
imp 14 34092
all 34093
= 16855 2
ind 14
= 1 23299
refl 2
law 34098
subst 34097 2 1 33534 34099
subst 16863 1 2 34100 16869
mp 34095 34096 34101
s 13
= 1 29991
spec 11 1 3158
spec 10 5 34105
subst 34104 29988 34103 34106 30037
= 32586 193
refl 9
law 34109
subst 34108 8 13 3158 34110
subst 32587 34103 29988 34107 34111
subst 32812 9 29988 34112 32591
intro 34113
gen 34114
mp 34094 34102 34115
gen 34116
mp 16 34091 34117
intro 34118
+ 6 193
s 32573
= 34120 34121
imp 10 34122
all 34123
+ 193 0
= 34125 30024
ind 10
+ 6 0
= 34128 1
subst 32754 1 16855 34052 32776
add0 193
law 34131
subst 34129 193 30024 34130 34132
mp 34126 34127 34133
+ 168 6
= 34135 1
s 7
s 29994
= 34138 1
s 9
s 32586
= 34141 193
refl 34140
law 34143
subst 34142 9 32573 32594 34144
= 34138 193
refl 34137
law 34147
subst 34146 7 9 3158 34148
subst 34139 34140 34121 34145 34149
addS 6 1
law 34151
subst 34136 34137 34121 34150 34152
intro 34153
gen 34154
mp 34124 34134 34155
gen 34156
mp 12 34119 34157
intro 34158
+ 0 193
= 34160 193
imp 3 34161
all 34162
+ 0 0
= 34164 0
ind 3
mp 34165 34166 18855
+ 0 6
= 34168 1
s 2
s 23299
= 34171 193
refl 34170
law 34173
subst 34172 2 1 3158 34174
addS 0 1
law 34176
subst 34169 34170 193 34175 34177
intro 34178
gen 34179
mp 34163 34167 34180
mp 4 34159 34181"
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
noncomputable def part16 := take Peanis.Theory.pa part15.rest 6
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
    (link Peanis.Theory.pa target part15.rest 6 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))) :=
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
