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
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
s 10
+ 11 2
v n3
= 12 13
imp 14 6
all 15
imp 16 6
v n1
= 18 0
imp 17 19
+ 13 2
= 21 10
imp 22 6
all 23
imp 24 6
v n6
+ 26 13
v n7
= 27 28
s 1
+ 30 2
* 1 18
s 32
= 31 33
imp 34 6
all 35
imp 36 6
* 2 33
+ 38 1
= 4 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 37 44
imp 45 6
s 4
+ 47 2
v n12
= 48 49
imp 50 6
all 51
imp 52 6
s 18
+ 54 2
* 47 13
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 18
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
* 47 18
s 71
+ 72 2
s 47
* 74 13
s 75
= 73 76
imp 77 6
all 78
imp 79 6
* 2 76
+ 81 71
= 10 82
imp 83 6
all 84
imp 85 6
imp 86 6
imp 80 87
imp 88 6
imp 70 89
imp 53 90
all 91
all 92
v n5
s 94
+ 95 2
v n10
s 97
* 98 18
s 99
= 96 100
imp 101 6
all 102
imp 103 6
* 2 100
+ 105 94
= 4 106
imp 107 6
all 108
imp 109 6
imp 110 6
imp 104 111
imp 112 6
imp 113 6
imp 93 114
imp 115 6
imp 116 6
imp 46 117
imp 118 6
imp 119 6
all 120
imp 121 6
imp 122 6
all 123
imp 124 6
v n11
= 48 126
imp 127 6
all 128
imp 129 6
imp 130 90
all 131
all 132
v n9
s 134
* 135 18
s 136
= 12 137
imp 138 6
all 139
imp 140 6
* 2 137
+ 142 10
= 4 143
imp 144 6
all 145
imp 146 6
imp 147 6
imp 141 148
imp 149 6
imp 150 6
imp 133 151
imp 152 6
imp 153 6
imp 46 154
imp 155 6
imp 156 6
all 157
imp 158 6
imp 159 6
all 160
imp 161 6
v n8
= 48 163
imp 164 6
all 165
imp 166 6
imp 167 90
all 168
all 169
s 13
+ 171 2
s 26
* 173 18
s 174
= 172 175
imp 176 6
all 177
imp 178 6
* 2 175
+ 180 13
= 4 181
imp 182 6
all 183
imp 184 6
imp 185 6
imp 179 186
imp 187 6
imp 188 6
imp 170 189
imp 190 6
imp 191 6
imp 46 192
imp 193 6
imp 194 6
all 195
imp 196 6
imp 197 6
all 198
imp 199 6
* 18 2
* 201 94
= 202 4
imp 203 6
imp 200 204
imp 205 6
imp 206 6
imp 162 207
imp 208 6
imp 209 6
imp 125 210
imp 211 6
imp 212 6
imp 29 213
imp 214 6
imp 215 6
all 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 221 6
all 222
imp 223 6
imp 224 6
all 225
imp 226 6
imp 25 227
imp 228 6
imp 20 229
imp 230 6
* 18 30
s 232
+ 233 2
= 234 76
imp 235 6
all 236
imp 237 6
+ 81 232
= 10 239
imp 240 6
all 241
imp 242 6
imp 243 6
imp 238 244
imp 245 6
imp 70 246
imp 167 247
all 248
all 249
imp 250 189
imp 251 6
imp 252 6
imp 46 253
imp 254 6
imp 255 6
all 256
imp 257 6
imp 258 6
all 259
imp 260 6
= 48 18
imp 262 6
all 263
imp 264 6
imp 261 265
imp 231 266
all 267
all 268
imp 9 269
all 270
all 271"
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
= 127 193
imp 3156 89
all 3157
hyp
spec 236 112 3159
mp 432 3160 3159
imp 755 2975
all 3162
all 3163
imp 3164 849
imp 3165 89
imp 3166 89
imp 254 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
spec 907 238 3159
spec 3178 1 3179
= 634 6
imp 3181 89
all 3182
imp 3183 89
= 1002 168
imp 3185 89
all 3186
imp 3187 89
= 1002 5
imp 3189 89
all 3190
imp 3191 89
imp 186 3192
imp 3188 3193
= 2256 17
imp 3195 89
all 3196
imp 3197 89
= 2256 5
imp 3199 89
all 3200
imp 3201 89
imp 108 3202
imp 3198 3203
all 3204
spec 125 373 3159
spec 3205 193 3206
spec 3194 17 3207
= 2262 5
imp 3209 89
all 3210
imp 3211 89
= 1002 6
imp 3213 89
all 3214
imp 3215 89
imp 3212 3216
spec 175 112 3159
spec 3217 1 3218
+ 278 1
= 3220 274
imp 3221 89
all 3222
imp 3223 89
= 112 0
imp 3224 3225
= 2262 168
imp 3227 89
all 3228
imp 3229 89
= 2267 635
= 169 1611
imp 3232 89
all 3233
imp 3234 89
imp 3235 924
all 3236
all 3237
s 1003
* 3239 5
s 3240
= 1002 3241
imp 3242 89
all 3243
imp 3244 89
* 1 3241
+ 3246 274
= 17 3247
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
imp 3245 3252
imp 3253 89
imp 3254 89
imp 3238 3255
imp 3256 89
imp 3257 89
imp 254 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
* 59 591
= 3267 17
imp 3268 89
imp 1099 3269
imp 3270 89
imp 3271 89
imp 2316 3272
imp 3273 89
imp 3274 89
imp 3266 3275
imp 3276 89
imp 3277 89
imp 3231 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3230 3292
imp 3293 89
imp 3226 3294
imp 3295 89
s 373
+ 3297 1
= 3298 584
imp 3299 89
all 3300
imp 3301 89
imp 3302 1202
= 1204 373
imp 3304 89
all 3305
imp 3306 89
= 1209 861
= 1002 2023
imp 3309 89
all 3310
imp 3311 89
+ 2028 274
= 17 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3312 3318
imp 3319 89
imp 3320 89
imp 2020 3321
imp 3322 89
imp 3323 89
imp 254 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 1293
imp 3333 89
imp 3334 89
imp 3308 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3307 3349
imp 3350 89
imp 3303 3351
imp 3352 89
imp 1472 2975
all 3354
all 3355
imp 3356 1491
imp 3357 89
imp 3358 89
imp 254 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 3212
imp 3353 3368
= 2073 591
imp 3370 89
all 3371
imp 3372 89
imp 3373 1561
+ 591 1
= 3375 633
imp 3376 89
all 3377
imp 3378 89
+ 994 112
= 3380 1038
= 634 1222
imp 3382 89
all 3383
imp 3384 89
+ 1227 127
= 17 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3385 3391
imp 3392 89
imp 3393 89
imp 1218 3394
imp 3395 89
imp 3396 89
imp 254 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 1644
imp 3406 89
imp 3407 89
imp 2107 3408
imp 3409 89
imp 3410 89
imp 3381 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3379 3425
imp 3426 89
imp 3374 3427
imp 3428 89
imp 3429 2990
all 3430
= 1744 112
imp 3432 89
all 3433
imp 3434 89
imp 3435 1561
= 113 635
imp 3437 89
all 3438
imp 3439 89
= 1871 1003
imp 1785 1923
imp 3442 89
imp 3443 89
imp 3441 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3440 3458
imp 3459 89
imp 3436 3460
imp 3461 89
imp 1034 2975
all 3463
all 3464
= 737 1040
imp 3466 89
all 3467
imp 3468 89
+ 1045 112
= 17 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3469 3475
imp 3476 89
imp 3477 89
imp 3465 3478
imp 3479 89
imp 3480 89
imp 254 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 108
imp 3462 3490
all 3491
all 3492
spec 2994 5 3159
spec 3493 127 3494
spec 3431 112 3495
spec 3369 1 3496
= 7 584
imp 3498 89
all 3499
imp 3500 89
imp 3501 1202
= 1204 5
imp 3503 89
all 3504
imp 3505 89
= 1209 127
imp 1358 1293
imp 3508 89
imp 3509 89
imp 3507 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3506 3524
imp 3525 89
imp 3502 3526
imp 3527 89
subst 3528 274 6 3159 3159
mp 3296 3497 3529
mp 3175 3530 3159
mp 707 3219 3531
mp 3184 3208 3532
imp 998 2975
all 3534
all 3535
imp 3536 1019
imp 3537 89
imp 3538 89
imp 254 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
= 239 238
imp 3548 89
all 3549
imp 3550 89
= 737 591
imp 3552 89
all 3553
imp 3554 89
imp 3356 1526
imp 3556 89
imp 3557 89
imp 254 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 1139 2975
all 3567
all 3568
= 737 1145
imp 3570 89
all 3571
imp 3572 89
+ 1150 112
= 17 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 3573 3579
imp 3580 89
imp 3581 89
imp 3569 3582
imp 3583 89
imp 3584 89
imp 254 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 186
imp 3566 3594
imp 3555 3595
imp 3551 3596
= 634 762
imp 3598 89
all 3599
imp 3600 89
imp 2978 2155
imp 3602 89
imp 3603 89
imp 254 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 1607 2975
all 3613
all 3614
= 737 1613
imp 3616 89
all 3617
imp 3618 89
+ 1618 112
= 17 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3619 3625
imp 3626 89
imp 3627 89
imp 3615 3628
imp 3629 89
imp 3630 89
imp 254 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 186
imp 3612 3640
imp 3601 3641
imp 3551 3642
all 3643
= 1002 112
imp 3645 89
all 3646
imp 3647 89
imp 3465 1054
imp 3649 89
imp 3650 89
imp 254 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3367 186
imp 3659 3660
imp 3648 3661
imp 3551 3662
all 3663
all 3664
imp 3612 3660
imp 1865 3666
imp 3551 3667
all 3668
all 3669
all 3670
spec 3154 238 3159
spec 3671 5 3672
spec 3665 274 3673
spec 3644 1 3674
spec 3597 17 3675
spec 92 238 3159
mp 3551 3676 3677
= 737 5
imp 3679 89
all 3680
imp 3681 89
= 1 584
refl 274
law 3684
subst 3683 274 6 3159 3685
spec 92 6 3159
subst 3682 6 274 3686 3687
mp 755 3678 3688
mp 3175 3689 3159
mp 3547 3690 3159
mp 495 3533 3691
mp 1865 3159 3692
intro 3693
gen 3694
mp 3177 3180 3695
intro 3696
dne 3697
mp 1831 3159 3698
intro 3699
gen 3700
mp 3158 3161 3701
intro 3702
dne 3703
intro 3704
intro 3705
gen 3706
gen 3707
intro 3708
gen 3709
gen 3710
intro 3711
* 17 274
+ 3713 1
= 3714 5
imp 3715 89
all 3716
imp 3717 89
= 169 3713
imp 3719 89
all 3720
imp 3721 89
* 112 584
= 737 3723
imp 3724 89
all 3725
imp 3726 89
+ 3723 1
= 3728 5
imp 3729 89
all 3730
imp 3731 89
imp 3732 3682
imp 3727 3733
= 634 17
imp 3735 89
all 3736
imp 3737 89
= 634 5
imp 3739 89
all 3740
imp 3741 89
imp 108 3742
imp 3738 3743
all 3744
* 5 127
spec 125 6 3159
spec 3745 3746 3747
spec 3734 1 3748
* 51 17
s 3750
+ 3751 1
= 3752 3713
imp 3753 89
all 3754
imp 3755 89
= 169 3751
imp 3757 89
all 3758
imp 3759 89
* 51 112
s 3761
= 737 3762
imp 3763 89
all 3764
imp 3765 89
+ 3762 1
= 3767 5
imp 3768 89
all 3769
imp 3770 89
imp 3771 3682
imp 3766 3772
spec 3745 241 3747
spec 3773 3746 3774
= 6 241
= 168 1
imp 3777 3682
spec 110 6 3159
spec 3778 241 3779
+ 51 5
= 1 3751
= 3751 1
+ 5 51
= 25 42
spec 15 5 3159
spec 3785 51 3786
+ 17 51
= 1 3788
= 3788 1
+ 5 0
s 3791
+ 17 0
s 3793
= 3794 193
add0 5
law 3796
refl 3792
law 3798
subst 3795 3791 5 3797 3799
addS 5 0
law 3801
subst 3790 3792 6 3800 3802
refl 3784
law 3804
subst 3789 3784 6 3803 3805
= 3751 193
spec 56 5 3159
refl 241
law 3809
subst 3807 240 5 3808 3810
subst 3783 6 3784 3806 3811
subst 3783 3784 3781 3787 3812
subst 3782 241 3781 3813 3810
subst 3777 3784 3781 3787 3806
subst 3777 3781 241 3814 3815
mp 3776 3780 3816
mp 3760 3775 3817
* 274 17
+ 3819 1
= 3820 3713
imp 3821 89
all 3822
imp 3823 89
= 3752 3819
imp 3825 89
all 3826
imp 3827 89
* 584 112
= 3767 3829
imp 3830 89
all 3831
imp 3832 89
+ 3829 1
= 3834 5
imp 3835 89
all 3836
imp 3837 89
imp 3838 3771
imp 3833 3839
* 51 127
s 3841
+ 3842 1
= 3843 17
imp 3844 89
all 3845
imp 3846 89
= 3843 5
imp 3848 89
all 3849
imp 3850 89
imp 108 3851
imp 3847 3852
all 3853
* 127 5
spec 125 241 3159
spec 3854 3855 3856
spec 3840 3746 3857
= 25 17
imp 3859 89
all 3860
imp 3861 89
= 239 584
imp 3863 89
all 3864
imp 3865 89
* 584 5
= 3767 3867
imp 3868 89
all 3869
imp 3870 89
imp 121 3871
imp 565 3872
imp 3866 3873
= 239 591
imp 3875 89
all 3876
imp 3877 89
* 591 5
= 3752 3879
imp 3880 89
all 3881
imp 3882 89
imp 108 3883
imp 319 3884
imp 3878 3885
all 3886
= 239 112
imp 3888 89
all 3889
imp 3890 89
= 3752 148
imp 3892 89
all 3893
imp 3894 89
imp 108 3895
imp 319 3896
imp 3891 3897
all 3898
all 3899
spec 3007 51 3159
spec 3900 127 3901
spec 3887 5 3902
spec 3874 5 3903
mp 3146 3904 3159
* 5 994
s 3906
+ 3907 1
= 3908 280
imp 3909 89
all 3910
imp 3911 89
+ 285 3906
= 127 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3912 3918
imp 3919 89
imp 273 3920
imp 1034 3921
all 3922
all 3923
imp 3924 3478
imp 3925 89
imp 3926 89
imp 254 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 235
* 5 1135
s 3937
+ 3938 1
= 3939 280
imp 3940 89
all 3941
imp 3942 89
+ 285 3937
= 127 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3943 3949
imp 3950 89
imp 273 3951
imp 755 3952
all 3953
all 3954
imp 3955 849
imp 3956 89
imp 3957 89
imp 254 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 235
all 3967
spec 2927 127 3159
= 231 238
imp 3970 89
all 3971
imp 3972 89
= 239 5
imp 3974 89
all 3975
imp 3976 89
imp 3977 235
imp 3973 3978
imp 108 235
imp 319 3980
all 3981
spec 125 51 3159
spec 3982 238 3983
spec 3979 127 3984
spec 102 51 3159
mp 3973 3985 3986
mp 3146 3987 3159
mp 3133 3969 3988
spec 3968 112 3989
spec 3936 5 3990
mp 3107 3991 3159
mp 319 3905 3992
spec 92 5 3159
mp 3862 3993 3994
mp 3828 3858 3995
= 3855 3746
= 3819 1
imp 3998 3838
spec 110 3855 3159
spec 3999 3746 4000
* 274 1
* 1 274
= 4002 4003
spec 66 127 3159
spec 4004 5 4005
mp 3997 4001 4006
mp 3824 3996 4007
mp 3756 3818 4008
mp 3722 3749 4009
= 169 1003
imp 4011 89
all 4012
imp 4013 89
imp 4014 3032
all 4015
all 4016
* 127 591
s 4018
+ 4019 1
s 861
* 4021 5
s 4022
= 4020 4023
imp 4024 89
all 4025
imp 4026 89
* 1 4023
+ 4028 4018
= 17 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4027 4034
imp 4035 89
imp 4036 89
imp 4017 4037
imp 4038 89
imp 4039 89
imp 254 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
= 231 584
imp 4049 89
all 4050
imp 4051 89
= 169 1143
imp 4053 89
all 4054
imp 4055 89
imp 4056 3921
all 4057
all 4058
* 274 762
s 4060
+ 4061 1
s 1038
* 4063 5
s 4064
= 4062 4065
imp 4066 89
all 4067
imp 4068 89
* 1 4065
+ 4070 4060
= 17 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 4069 4076
imp 4077 89
imp 4078 89
imp 4059 4079
imp 4080 89
imp 4081 89
imp 254 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 1069 3921
all 4091
all 4092
imp 4093 1088
imp 4094 89
imp 4095 89
imp 254 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 3732
imp 4090 4105
imp 1560 4106
imp 4052 4107
= 231 591
imp 4109 89
all 4110
imp 4111 89
imp 3235 3952
all 4113
all 4114
= 634 3241
imp 4116 89
all 4117
imp 4118 89
+ 3246 127
= 17 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4119 4125
imp 4126 89
imp 4127 89
imp 4115 4128
imp 4129 89
imp 4130 89
imp 254 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 1034 3952
all 4140
all 4141
imp 4142 3478
imp 4143 89
imp 4144 89
imp 254 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 108
imp 4139 4154
imp 2260 4155
imp 4112 4156
all 4157
= 231 762
imp 4159 89
all 4160
imp 4161 89
= 1197 112
imp 4163 89
all 4164
imp 4165 89
* 5 1256
s 4167
+ 4168 1
= 4169 280
imp 4170 89
all 4171
imp 4172 89
+ 285 4167
= 127 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4173 4179
imp 4180 89
imp 273 4181
imp 2017 4182
all 4183
all 4184
imp 4185 2037
imp 4186 89
imp 4187 89
imp 254 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 1472 4182
all 4197
all 4198
imp 4199 1491
imp 4200 89
imp 4201 89
imp 254 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 108
imp 4196 4211
imp 4166 4212
imp 4162 4213
all 4214
all 4215
= 231 795
imp 4217 89
all 4218
imp 4219 89
* 5 1219
s 4221
+ 4222 1
= 4223 280
imp 4224 89
all 4225
imp 4226 89
+ 285 4221
= 127 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 4227 4233
imp 4234 89
imp 273 4235
imp 1069 4236
all 4237
all 4238
imp 4239 2155
imp 4240 89
imp 4241 89
imp 254 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 1472 4236
all 4251
all 4252
imp 4253 1491
imp 4254 89
imp 4255 89
imp 254 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 108
imp 4250 4265
imp 132 4266
imp 4220 4267
all 4268
all 4269
all 4270
spec 3141 127 3159
spec 4271 373 4272
spec 4216 17 4273
spec 4158 3746 4274
spec 4108 1 4275
mp 3133 4276 3988
mp 1865 4277 3159
* 112 762
s 4279
+ 4280 1
= 4281 4065
imp 4282 89
all 4283
imp 4284 89
+ 4070 4279
= 17 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4285 4291
imp 4292 89
imp 4293 89
imp 4059 4294
imp 4295 89
imp 4296 89
imp 254 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 3935 4305
imp 865 3952
all 4307
all 4308
* 112 795
s 4310
+ 4311 1
= 4312 874
imp 4313 89
all 4314
imp 4315 89
+ 879 4310
= 17 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4316 4322
imp 4323 89
imp 4324 89
imp 4309 4325
imp 4326 89
imp 4327 89
imp 254 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 3966 4336
all 4337
spec 902 127 3159
spec 4338 112 4339
spec 4306 5 4340
mp 3107 4341 3159
mp 4048 4278 4342
mp 3121 4343 3159
mp 3718 4010 4344
intro 4345
intro 4346
intro 4347
intro 4348
gen 4349
gen 4350
gen 4351
gen 4352
gen 4353
mp 3155 3712 4354
intro 4355
= 328 5
imp 4357 89
all 4358
imp 4359 89
imp 192 121
imp 4360 4361
spec 3015 5 3159
spec 4362 1 4363
imp 3924 1347
imp 4365 89
imp 4366 89
imp 254 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4104 4360
imp 4375 4376
imp 2541 4377
= 1204 274
imp 4379 89
all 4380
imp 4381 89
imp 998 3952
all 4383
all 4384
imp 4385 1183
imp 4386 89
imp 4387 89
imp 254 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4153 3012
imp 4396 4397
imp 4382 4398
all 4399
= 3375 112
imp 4401 89
all 4402
imp 4403 89
imp 1139 4182
all 4405
all 4406
imp 4407 1909
imp 4408 89
imp 4409 89
imp 254 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4210 3012
imp 4418 4419
imp 4404 4420
all 4421
all 4422
imp 4264 3012
imp 4250 4424
imp 132 4425
all 4426
all 4427
all 4428
spec 3128 127 3159
spec 4429 112 4430
spec 4423 17 4431
spec 4400 5 4432
spec 4378 1 4433
mp 132 4434 3159
mp 3107 4435 3159
mp 3121 4436 3159
mp 3012 4364 4437
= 0 1
imp 4439 89
imp 235 4440
spec 189 0 3159
spec 4441 1 4442
imp 4104 235
mp 3133 3969 3159
spec 3968 17 4445
spec 4444 1 4446
mp 3121 4447 3159
mp 235 4443 4448
= 1 5
refl 1
law 4451
subst 4450 1 0 3159 4452
mp 4439 4449 4453
intro 4454
mp 192 4438 4455
intro 4456
intro 4457
intro 4458
intro 4459
gen 4460
gen 4461
gen 4462
gen 4463
gen 4464
mp 3142 4356 4465
intro 4466
imp 3966 89
all 4468
imp 755 4182
all 4470
all 4471
imp 4472 849
imp 4473 89
imp 4474 89
imp 254 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
spec 907 274 3159
spec 4486 1 4487
* 127 1
= 4489 112
imp 4490 89
all 4491
imp 4492 89
= 4002 5
imp 4494 89
all 4495
imp 4496 89
imp 4142 1347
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
s 3829
+ 4509 1
= 4510 1040
imp 4511 89
all 4512
imp 4513 89
+ 1045 3829
= 17 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4514 4520
imp 4521 89
imp 4522 89
imp 4142 4523
imp 4524 89
imp 4525 89
imp 254 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 998 4182
all 4535
all 4536
* 591 127
s 4538
+ 4539 1
= 4540 1005
imp 4541 89
all 4542
imp 4543 89
+ 1010 4538
= 17 4545
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 4544 4550
imp 4551 89
imp 4552 89
imp 4537 4553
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
= 737 1005
imp 4565 89
all 4566
imp 4567 89
+ 1010 112
= 17 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4568 4574
imp 4575 89
imp 4576 89
imp 4537 4577
imp 4578 89
imp 4579 89
imp 254 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
= 3855 1
imp 4588 4589
imp 4564 4590
imp 1139 4236
all 4592
all 4593
imp 4594 1909
imp 4595 89
imp 4596 89
imp 254 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4594 3582
imp 4606 89
imp 4607 89
imp 254 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 104
imp 4605 4617
all 4618
* 5 1248
s 4620
+ 4621 1
= 4622 280
imp 4623 89
all 4624
imp 4625 89
+ 285 4620
= 127 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4626 4632
imp 4633 89
imp 273 4634
imp 1472 4635
all 4636
all 4637
imp 4638 1526
imp 4639 89
imp 4640 89
imp 254 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4638 1491
imp 4650 89
imp 4651 89
imp 254 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 104
imp 4649 4661
all 4662
all 4663
spec 2776 584 3159
spec 4664 127 4665
spec 4619 328 4666
spec 4591 17 4667
imp 583 4182
all 4669
all 4670
= 4540 2863
imp 4672 89
all 4673
imp 4674 89
+ 2868 4538
= 17 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4675 4681
imp 4682 89
imp 4683 89
imp 4671 4684
imp 4685 89
imp 4686 89
imp 254 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
+ 1135 591
= 169 4696
imp 4697 89
all 4698
imp 4699 89
imp 4700 4182
all 4701
all 4702
* 591 112
s 4704
+ 4705 1
+ 795 274
s 4707
* 4708 5
s 4709
= 4706 4710
imp 4711 89
all 4712
imp 4713 89
* 1 4710
+ 4715 4704
= 17 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4714 4721
imp 4722 89
imp 4723 89
imp 4703 4724
imp 4725 89
imp 4726 89
imp 254 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4210 4735
imp 755 4236
all 4737
all 4738
imp 4739 849
imp 4740 89
imp 4741 89
imp 254 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
+ 1256 584
= 169 4751
imp 4752 89
all 4753
imp 4754 89
imp 4755 4236
all 4756
all 4757
* 762 112
s 4759
+ 4760 1
+ 994 127
s 4762
* 4763 5
s 4764
= 4761 4765
imp 4766 89
all 4767
imp 4768 89
* 1 4765
+ 4770 4759
= 17 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4769 4776
imp 4777 89
imp 4778 89
imp 4758 4779
imp 4780 89
imp 4781 89
imp 254 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4750 4790
all 4791
= 2256 1005
imp 4793 89
all 4794
imp 4795 89
+ 1010 584
= 17 4797
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 4796 4802
imp 4803 89
imp 4804 89
imp 4385 4805
imp 4806 89
imp 4807 89
imp 254 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4407 3582
imp 4817 89
imp 4818 89
imp 254 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 755 4635
all 4828
all 4829
imp 4830 849
imp 4831 89
imp 4832 89
imp 254 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
+ 1219 584
= 169 4842
imp 4843 89
all 4844
imp 4845 89
imp 4846 4635
all 4847
all 4848
+ 1135 127
s 4850
* 4851 5
s 4852
= 3057 4853
imp 4854 89
all 4855
imp 4856 89
* 1 4853
+ 4858 3055
= 17 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 4857 4864
imp 4865 89
imp 4866 89
imp 4849 4867
imp 4868 89
imp 4869 89
imp 254 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4841 4878
all 4879
all 4880
imp 4827 4881
* 5 1211
s 4883
+ 4884 1
= 4885 280
imp 4886 89
all 4887
imp 4888 89
+ 285 4883
= 127 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4889 4895
imp 4896 89
imp 273 4897
imp 755 4898
all 4899
all 4900
imp 4901 849
imp 4902 89
imp 4903 89
imp 254 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 3051 4898
all 4913
all 4914
imp 4915 3075
imp 4916 89
imp 4917 89
imp 254 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4912 4926
all 4927
all 4928
imp 4750 4929
all 4930
spec 3092 584 3159
spec 4931 274 4932
spec 4882 112 4933
mp 4816 4934 3159
spec 4792 5 4935
spec 4736 1 4936
mp 3966 4937 3159
subst 4695 547 127 3159 4938
mp 4534 4668 4939
mp 4508 4940 3159
= 328 328
= 4489 3855
imp 4943 89
spec 4944 1 3159
refl 328
law 4946
mp 4942 4945 4947
intro 4948
subst 4497 328 17 4941 4949
mp 4493 3159 4950
intro 4951
gen 4952
mp 4469 4488 4953
intro 4954
dne 4955
mp 332 3159 4956
intro 4957
gen 4958
mp 131 3159 4959
intro 4960
dne 4961
intro 4962
intro 4963
intro 4964
gen 4965
gen 4966
gen 4967
gen 4968
gen 4969
mp 3129 4467 4970
intro 4971
imp 865 3032
all 4973
all 4974
imp 4975 1457
imp 4976 89
imp 4977 89
imp 254 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
+ 762 861
= 169 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 3032
all 4992
all 4993
+ 584 633
s 4995
* 4996 5
s 4997
= 3057 4998
imp 4999 89
all 5000
imp 5001 89
* 1 4998
+ 5003 3055
= 17 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 5002 5009
imp 5010 89
imp 5011 89
imp 4994 5012
imp 5013 89
imp 5014 89
imp 254 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 4986 5023
all 5024
imp 3088 5025
all 5026
imp 258 2734
all 5028
all 5029
imp 5030 1430
imp 5031 89
imp 5032 89
imp 254 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
+ 591 0
= 169 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 2734
all 5047
all 5048
* 127 112
s 5050
+ 5051 1
+ 274 0
s 5053
* 5054 5
s 5055
= 5052 5056
imp 5057 89
all 5058
imp 5059 89
* 1 5056
+ 5061 5050
= 17 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5060 5067
imp 5068 89
imp 5069 89
imp 5049 5070
imp 5071 89
imp 5072 89
imp 254 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5041 5081
all 5082
ind 3088
+ 762 0
= 169 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 3032
all 5090
all 5091
+ 584 0
s 5093
* 5094 5
s 5095
= 737 5096
imp 5097 89
all 5098
imp 5099 89
* 1 5096
+ 5101 112
= 17 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 5100 5107
imp 5108 89
imp 5109 89
imp 5092 5110
imp 5111 89
imp 5112 89
imp 254 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
= 1 69
= 70 17
imp 258 3032
all 5124
all 5125
imp 5126 1430
imp 5127 89
imp 5128 89
imp 254 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 1442
spec 2437 112 3159
spec 5138 1 5139
mp 5041 5140 3159
subst 4450 1 51 5141 4452
spec 53 5 3159
subst 5123 51 1 5142 5143
refl 59
law 5145
subst 5122 59 5 5144 5146
imp 583 3032
all 5148
all 5149
= 1002 2863
imp 5151 89
all 5152
imp 5153 89
+ 2868 274
= 17 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5154 5160
imp 5161 89
imp 5162 89
imp 5150 5163
imp 5164 89
imp 5165 89
imp 254 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
+ 112 0
= 1 5175
add0 17
law 5177
refl 3793
law 5179
subst 5176 3793 17 5178 5180
subst 5174 17 3793 5181 3159
subst 5121 5 59 5147 5182
intro 5183
gen 5184
mp 5083 5084 5185
imp 1472 3921
all 5187
all 5188
imp 5189 1491
imp 5190 89
imp 5191 89
imp 254 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
= 5 4003
imp 5201 89
imp 5200 5202
imp 5203 89
imp 5204 89
all 5205
imp 2781 3921
all 5207
all 5208
imp 5209 2800
imp 5210 89
imp 5211 89
imp 254 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 1069 3952
all 5221
all 5222
imp 5223 1088
imp 5224 89
imp 5225 89
imp 254 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
* 1 584
= 5 5235
imp 5236 89
imp 5234 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5220 5242
imp 4309 1457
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
* 1 591
= 5 5255
imp 5256 89
imp 4210 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5254 5262
all 5263
spec 2759 127 3159
spec 5264 5 5265
spec 5243 1 5266
mp 4986 5267 3159
+ 795 1038
= 169 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 3921
all 5274
all 5275
* 584 127
s 5277
+ 5278 1
+ 591 635
s 5280
* 5281 5
s 5282
= 5279 5283
imp 5284 89
all 5285
imp 5286 89
* 1 5283
+ 5288 5277
= 17 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 5287 5294
imp 5295 89
imp 5296 89
imp 5276 5297
imp 5298 89
imp 5299 89
imp 254 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
+ 994 1003
= 169 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 3952
all 5314
all 5315
s 4987
* 5317 5
s 5318
= 737 5319
imp 5320 89
all 5321
imp 5322 89
* 1 5319
+ 5324 112
= 17 5325
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 5323 5330
imp 5331 89
imp 5332 89
imp 5316 5333
imp 5334 89
imp 5335 89
imp 254 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
* 328 274
* 3855 584
= 5346 1
* 112 4003
* 127 2406
= 5349 4489
= 1 17
refl 5
law 5352
subst 5351 5 4003 3159 5353
refl 5348
law 5355
subst 5350 4003 5 5354 5356
* 1 869
= 1 5349
= 5349 1
* 2749 274
* 3746 1
* 5 4489
= 5362 5363
spec 86 1 3159
spec 85 112 5365
spec 5364 274 5366
= 5346 5235
* 1 127
= 4489 5369
spec 66 112 3159
spec 5370 1 5371
refl 5345
law 5373
subst 5368 328 2749 5372 5374
= 1 5346
* 3855 1
* 127 59
= 5377 5378
* 274 5
* 5380 1
* 274 59
= 5381 5382
all 5383
spec 86 112 3159
spec 5384 1 5385
spec 5379 274 5386
subst 5376 5345 5348 5387 5374
subst 5360 5345 5361 5375 5388
subst 5360 5361 5358 5367 5389
subst 5359 5348 5358 5390 5356
subst 5347 5361 5358 5367 5375
subst 5347 5358 5348 5391 5392
subst 5347 5348 148 5357 5393
imp 583 3952
all 5395
all 5396
* 4538 795
s 5398
+ 5399 1
= 5400 2863
imp 5401 89
all 5402
imp 5403 89
+ 2868 5398
= 17 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 5404 5410
imp 5411 89
imp 5412 89
imp 5397 5413
imp 5414 89
imp 5415 89
imp 254 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
s 133
+ 127 168
s 1133
= 5427 1
+ 17 127
+ 51 5429
+ 274 373
= 1 5431
= 5431 1
+ 51 17
+ 127 5434
+ 51 112
+ 274 5436
= 5437 1
+ 51 133
+ 51 1133
= 5440 231
+ 1 274
= 2262 5442
spec 15 127 3159
spec 5443 17 5444
refl 5439
law 5446
subst 5441 133 5429 5445 5447
+ 274 231
+ 51 2262
= 5449 5450
+ 584 8
+ 5 1204
= 5452 5453
all 5454
spec 34 127 3159
spec 5455 51 5456
spec 5451 17 5457
subst 5438 5439 5430 5448 5458
= 5431 2262
= 373 1
+ 1 112
= 113 5462
spec 15 17 3159
spec 5463 51 5464
+ 112 51
= 1 5466
= 5466 1
s 5175
= 5469 193
refl 3794
law 5471
subst 5470 3793 17 5178 5472
addS 17 0
law 5474
subst 5468 3794 168 5473 5475
refl 3788
law 5477
subst 5467 3788 168 5476 5478
subst 5461 3788 5434 5465 5479
refl 5426
law 5481
subst 5460 168 5434 5480 5482
subst 5433 5435 5430 5459 5483
subst 5432 5426 5430 5484 5482
+ 5429 51
+ 112 274
+ 5487 51
= 5488 1
+ 51 127
+ 17 5490
+ 112 231
+ 51 113
= 5492 5493
+ 127 8
+ 5 128
= 5495 5496
all 5497
spec 34 17 3159
spec 5498 51 5499
spec 5494 127 5500
+ 127 51
+ 17 5502
+ 274 51
+ 112 5504
= 5505 113
spec 5443 51 5444
refl 5503
law 5508
subst 5506 5502 5490 5507 5509
+ 5487 1
+ 112 2262
= 5511 5512
+ 127 5
+ 5514 1
= 5515 5495
all 5516
spec 23 17 3159
spec 5517 127 5518
spec 5513 51 5519
subst 5489 5503 5491 5510 5520
subst 5489 5491 5430 5501 5521
s 5429
= 1 5488
+ 5429 0
s 5525
+ 5487 0
s 5527
= 5528 193
add0 5429
law 5530
refl 5526
law 5532
subst 5529 5525 5429 5531 5533
addS 5429 0
law 5535
subst 5489 5526 5523 5534 5536
refl 5486
law 5538
subst 5524 5486 5523 5537 5539
= 5427 193
refl 5425
law 5542
subst 5541 133 5429 5445 5543
subst 5428 5523 5486 5540 5544
subst 5428 5486 5430 5522 5545
subst 5428 5430 5426 5485 5546
+ 795 591
= 169 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 3921
all 5553
all 5554
+ 591 274
s 5556
* 5557 5
s 5558
= 4510 5559
imp 5560 89
all 5561
imp 5562 89
* 1 5559
+ 5564 3829
= 17 5565
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 5563 5570
imp 5571 89
imp 5572 89
imp 5555 5573
imp 5574 89
imp 5575 89
imp 254 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
+ 994 762
= 169 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 3952
all 5590
all 5591
s 3047
* 5593 5
s 5594
= 737 5595
imp 5596 89
all 5597
imp 5598 89
* 1 5595
+ 5600 112
= 17 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5599 5606
imp 5607 89
imp 5608 89
imp 5592 5609
imp 5610 89
imp 5611 89
imp 254 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
s 5585
= 169 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 3952
all 5626
all 5627
s 5593
* 5629 5
s 5630
= 4312 5631
imp 5632 89
all 5633
imp 5634 89
* 1 5631
+ 5636 4310
= 17 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5635 5642
imp 5643 89
imp 5644 89
imp 5628 5645
imp 5646 89
imp 5647 89
imp 254 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5620 5656
imp 865 4182
all 5658
all 5659
* 112 994
s 5661
+ 5662 1
= 5663 874
imp 5664 89
all 5665
imp 5666 89
+ 879 5661
= 17 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 5667 5673
imp 5674 89
imp 5675 89
imp 5660 5676
imp 5677 89
imp 5678 89
imp 254 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 4483 5687
all 5688
spec 902 274 3159
spec 5689 133 5690
spec 5657 328 5691
= 4706 5595
imp 5693 89
all 5694
imp 5695 89
+ 5600 4704
= 17 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 5696 5702
imp 5703 89
imp 5704 89
imp 5592 5705
imp 5706 89
imp 5707 89
imp 254 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5234 5716
spec 5717 1 3159
mp 5200 5718 3159
mp 5584 5692 5719
subst 5424 5425 5426 5547 5720
subst 5344 5345 148 5394 5721
intro 5722
mp 5201 3159 3159
intro 5724
intro 5725
mp 5203 3159 5726
intro 5727
dne 5728
mp 5201 5723 5729
intro 5730
mp 5200 3159 3159
intro 5732
intro 5733
mp 5203 3159 5734
intro 5735
dne 5736
mp 5200 5731 5737
intro 5738
mp 5204 5739 3159
mp 5308 3159 5740
intro 5741
gen 5742
mp 5206 5268 5743
intro 5744
dne 5745
intro 5746
gen 5747
intro 5748
gen 5749
mp 5027 5186 5750
intro 5751
gen 5752
gen 5753
gen 5754
mp 3093 4972 5755
intro 5756
+ 148 1
= 5758 17
imp 5759 89
all 5760
imp 5761 89
= 113 148
imp 5763 89
all 5764
imp 5765 89
= 128 146
imp 5767 89
all 5768
imp 5769 89
= 147 5
imp 5771 89
all 5772
imp 5773 89
imp 5774 707
imp 5770 5775
= 2262 17
imp 5777 89
all 5778
imp 5779 89
imp 108 3212
imp 5780 5781
all 5782
spec 125 17 3159
spec 5783 70 5784
spec 5776 5 5785
= 128 3855
imp 5787 89
all 5788
imp 5789 89
imp 235 5790
spec 349 17 3159
spec 5791 1 5792
imp 4440 235
imp 97 5794
spec 210 0 3159
spec 5795 1 5796
spec 97 1 3159
mp 97 5797 5798
refl 0
law 5800
subst 191 0 1 3159 5801
mp 191 3159 5802
intro 5803
mp 4440 5799 5804
mp 235 5793 5805
mp 5766 5786 5806
= 148 1
imp 5808 5774
spec 110 70 3159
spec 5809 5 5810
mp 3009 5811 3159
mp 5762 5807 5812
intro 5813
= 17 1
* 17 0
mul0 17
law 5817
= 148 328
refl 70
law 5820
subst 5819 1 0 3159 5821
subst 5808 5816 0 5818 5822
= 1 148
subst 5824 70 5 3159 5821
subst 5815 70 0 5823 5825
mp 1561 3159 5826
intro 5827
mp 192 5814 5828
mp 117 3159 5829
intro 5830
gen 5831
mp 3011 3159 5832
intro 5833
dne 5834
intro 5835
intro 5836
gen 5837
gen 5838
mp 3016 5757 5839
intro 5840
* 633 17
+ 5842 1
= 5843 148
imp 5844 89
all 5845
imp 5846 89
= 2997 5842
imp 5848 89
all 5849
imp 5850 89
* 635 112
= 3057 5852
imp 5853 89
all 5854
imp 5855 89
+ 5852 1
= 5857 5
imp 5858 89
all 5859
imp 5860 89
= 3057 5
imp 5862 89
all 5863
imp 5864 89
imp 5861 5865
imp 5856 5866
= 5279 17
imp 5868 89
all 5869
imp 5870 89
= 5279 5
imp 5872 89
all 5873
imp 5874 89
imp 108 5875
imp 5871 5876
all 5877
s 148
spec 125 5879 3159
spec 5878 2471 5880
spec 5867 70 5881
+ 146 51
+ 5883 1
= 5884 5842
imp 5885 89
all 5886
imp 5887 89
= 2997 5883
imp 5889 89
all 5890
imp 5891 89
+ 3055 51
= 3057 5893
imp 5894 89
all 5895
imp 5896 89
+ 5893 1
= 5898 5
imp 5899 89
all 5900
imp 5901 89
imp 5902 5865
imp 5897 5903
+ 148 51
spec 5878 5905 5880
spec 5904 2471 5906
= 5879 5905
= 2996 1
imp 5909 5865
spec 110 5879 3159
spec 5910 5905 5911
+ 51 2812
= 1 5883
= 5883 1
+ 2812 51
* 17 127
+ 5917 1
+ 1 5917
= 5918 5919
spec 15 2812 3159
spec 5920 51 5921
+ 1 51
= 5883 5923
spec 5370 5 5371
refl 5905
law 5926
subst 5924 148 2812 5925 5927
subst 5915 5916 5913 5922 5928
subst 5914 5905 5913 5929 5927
s 2812
+ 5917 51
= 1 5932
= 5932 1
+ 2812 0
s 5935
+ 5917 0
s 5937
= 5938 193
add0 2812
law 5940
refl 5936
law 5942
subst 5939 5935 2812 5941 5943
addS 2812 0
law 5945
subst 5934 5936 5931 5944 5946
refl 5916
law 5948
subst 5933 5916 5931 5947 5949
= 2996 193
refl 5879
law 5952
subst 5951 148 2812 5925 5953
subst 5909 5931 5916 5950 5954
subst 5909 5916 5913 5922 5955
subst 5909 5913 5905 5930 5956
mp 5908 5912 5957
mp 5892 5907 5958
+ 146 17
+ 5960 1
= 5961 5842
imp 5962 89
all 5963
imp 5964 89
= 5884 5960
imp 5966 89
all 5967
imp 5968 89
+ 3055 112
= 5898 5970
imp 5971 89
all 5972
imp 5973 89
+ 5970 1
= 5975 5
imp 5976 89
all 5977
imp 5978 89
imp 5979 5902
imp 5974 5980
+ 5277 51
+ 5982 1
= 5983 17
imp 5984 89
all 5985
imp 5986 89
= 5983 5
imp 5988 89
all 5989
imp 5990 89
imp 108 5991
imp 5987 5992
all 5993
+ 148 5
spec 125 5905 3159
spec 5994 5995 5996
spec 5981 2471 5997
= 147 146
imp 5999 89
all 6000
imp 6001 89
+ 3055 1
= 6003 3055
imp 6004 89
all 6005
imp 6006 89
+ 3055 5
= 5898 6008
imp 6009 89
all 6010
imp 6011 89
imp 235 6012
imp 6007 6013
+ 5277 1
= 6015 5277
imp 6016 89
all 6017
imp 6018 89
+ 5277 17
+ 6020 1
+ 5277 5
= 6021 6022
imp 6023 89
all 6024
imp 6025 89
imp 108 6026
imp 6019 6027
all 6028
* 591 274
+ 6030 1
= 6031 112
imp 6032 89
all 6033
imp 6034 89
+ 6030 17
+ 6036 1
= 6037 135
imp 6038 89
all 6039
imp 6040 89
imp 108 6041
imp 6035 6042
all 6043
all 6044
spec 144 148 3159
spec 6045 148 6046
spec 6029 51 6047
spec 6014 5 6048
spec 92 148 3159
mp 6002 6049 6050
mp 319 6051 3159
mp 5969 5998 6052
= 5995 2471
= 5960 1
imp 6055 5979
spec 110 5995 3159
spec 6056 2471 6057
+ 5 2812
= 1 5842
= 5842 1
* 5436 5
* 5490 17
= 6063 1
+ 240 148
+ 3750 146
= 6066 1
+ 5 148
+ 17 146
= 6069 25
refl 6068
law 6071
subst 6070 148 2812 5925 6072
+ 1 146
= 6066 6074
refl 6065
law 6076
subst 6075 240 5 3808 6077
subst 6067 6068 6059 6073 6078
* 5490 1
+ 55 4489
= 6080 6081
* 3781 1
+ 55 59
= 6083 6084
all 6085
spec 80 51 3159
spec 6086 112 6087
spec 6082 5 6088
subst 6064 6065 6059 6079 6089
* 1 17
= 5842 6091
= 633 1
+ 1 127
= 128 6094
spec 15 112 3159
spec 6095 51 6096
= 1 5502
= 5502 1
+ 127 0
s 6100
= 6101 193
add0 112
law 6103
refl 5469
law 6105
subst 6102 5175 112 6104 6106
addS 112 0
law 6108
subst 6099 5469 373 6107 6109
refl 5466
law 6111
subst 6098 5466 373 6110 6112
subst 6093 5466 5436 6097 6113
refl 2471
law 6115
subst 6092 373 5436 6114 6116
subst 6061 6062 6059 6090 6117
subst 6060 2471 6059 6118 6116
+ 2812 5
spec 5920 5 5921
= 5960 42
refl 5995
law 6123
subst 6122 148 2812 5925 6124
subst 6055 6120 6059 6121 6125
subst 6055 6059 2471 6119 6126
mp 6054 6058 6127
mp 5965 6053 6128
mp 5888 5959 6129
mp 5851 5882 6130
= 5857 3855
imp 6132 89
all 6133
imp 6134 89
imp 121 6135
imp 1560 6136
* 861 17
+ 6138 1
= 6139 5380
imp 6140 89
all 6141
imp 6142 89
imp 108 6143
imp 2260 6144
all 6145
* 1038 17
+ 6147 1
= 6148 148
imp 6149 89
all 6150
imp 6151 89
imp 108 6152
imp 4166 6153
all 6154
all 6155
spec 157 373 3159
spec 6156 17 6157
spec 6146 5 6158
spec 6137 1 6159
mp 1865 6160 3159
mp 108 6161 3159
mp 5847 6131 6162
intro 6163
intro 6164
intro 6165
gen 6166
gen 6167
gen 6168
gen 6169
mp 3008 5841 6170
intro 6171
s 872
+ 6173 1
= 6174 112
imp 6175 89
all 6176
imp 6177 89
imp 6178 1561
= 113 872
imp 6180 89
all 6181
imp 6182 89
= 1871 4063
s 1257
= 169 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 924
all 6190
all 6191
s 1687
* 6193 5
s 6194
= 1002 6195
imp 6196 89
all 6197
imp 6198 89
* 1 6195
+ 6200 274
= 17 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6199 6206
imp 6207 89
imp 6208 89
imp 6192 6209
imp 6210 89
imp 6211 89
imp 254 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 1923
imp 6221 89
imp 6222 89
imp 6184 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6183 6237
imp 6238 89
imp 6179 6239
imp 6240 89
imp 4014 2975
all 6242
all 6243
= 737 4023
imp 6245 89
all 6246
imp 6247 89
+ 4028 112
= 17 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6248 6254
imp 6255 89
imp 6256 89
imp 6244 6257
imp 6258 89
imp 6259 89
imp 254 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 108
imp 6241 6269
all 6270
all 6271
all 6272
imp 2994 6273
all 6274
imp 3891 1561
= 113 51
imp 6277 89
all 6278
imp 6279 89
= 1871 51
= 169 51
imp 6282 89
all 6283
imp 6284 89
imp 6285 924
all 6286
all 6287
* 238 5
s 6289
= 1002 6290
imp 6291 89
all 6292
imp 6293 89
* 1 6290
+ 6295 274
= 17 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6294 6301
imp 6302 89
imp 6303 89
imp 6288 6304
imp 6305 89
imp 6306 89
imp 254 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 1923
imp 6316 89
imp 6317 89
imp 6281 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6280 6332
imp 6333 89
imp 6276 6334
imp 6335 89
imp 258 2975
all 6337
all 6338
imp 6339 1430
imp 6340 89
imp 6341 89
imp 254 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 108
imp 6336 6351
all 6352
all 6353
all 6354
ind 2994
= 25 51
imp 6357 89
all 6358
imp 6359 89
imp 235 121
imp 6280 6361
= 128 17
imp 6363 89
all 6364
imp 6365 89
imp 108 707
imp 6366 6367
all 6368
spec 125 5 3159
spec 6369 51 6370
spec 6362 1 6371
imp 1472 2859
all 6373
all 6374
= 239 1477
imp 6376 89
all 6377
imp 6378 89
+ 1482 51
= 17 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 6379 6385
imp 6386 89
imp 6387 89
imp 6375 6388
imp 6389 89
imp 6390 89
imp 254 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
= 239 127
imp 6400 89
all 6401
imp 6402 89
imp 6403 2480
= 128 51
imp 6405 89
all 6406
imp 6407 89
= 1567 51
imp 6315 2490
imp 6410 89
imp 6411 89
imp 6409 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6408 6426
imp 6427 89
imp 6404 6428
imp 6429 89
imp 1069 2859
all 6431
all 6432
imp 6433 1088
imp 6434 89
imp 6435 89
imp 254 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 121
imp 6430 6445
imp 3146 1561
= 2262 51
imp 6448 89
all 6449
imp 6450 89
= 2267 51
imp 2316 1644
imp 6453 89
imp 6454 89
imp 6315 6455
imp 6456 89
imp 6457 89
imp 6452 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6451 6472
imp 6473 89
imp 6447 6474
imp 6475 89
imp 1034 2859
all 6477
all 6478
imp 6479 3478
imp 6480 89
imp 6481 89
imp 254 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 108
imp 6476 6491
all 6492
imp 6375 1491
imp 6494 89
imp 6495 89
imp 254 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 108
imp 6336 6505
all 6506
all 6507
spec 2842 51 3159
spec 6508 17 6509
spec 6493 5 6510
spec 6446 51 6511
mp 6336 6512 3159
spec 2888 17 3159
mp 6399 6513 6514
mp 6360 6372 6515
= 51 1
imp 6517 235
spec 110 51 3159
spec 6518 1 6519
imp 6350 1442
spec 2437 238 3159
spec 6521 1 6522
mp 6350 6523 3159
subst 4450 1 51 6524 4452
mp 6517 6520 6525
mp 235 6516 6526
intro 6527
intro 6528
gen 6529
gen 6530
gen 6531
mp 6355 6356 6532
* 1 238
= 5 6534
imp 6535 89
imp 3489 6536
imp 6537 89
imp 6538 89
all 6539
imp 4056 2975
all 6541
all 6542
= 737 4065
imp 6544 89
all 6545
imp 6546 89
+ 4070 112
= 17 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 6547 6553
imp 6554 89
imp 6555 89
imp 6543 6556
imp 6557 89
imp 6558 89
imp 254 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 3536 4577
imp 6568 89
imp 6569 89
imp 254 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 6536
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6567 6583
imp 865 2975
all 6585
all 6586
imp 6587 1457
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
imp 3367 6536
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6598 6603
all 6604
spec 2759 238 3159
spec 6605 112 6606
spec 6584 1 6607
mp 6268 6608 3159
imp 3225 89
spec 198 112 3159
mp 6610 6611 3159
+ 4063 1
= 6613 17
imp 6614 89
all 6615
imp 6616 89
imp 6617 191
= 25 1038
imp 6619 89
all 6620
imp 6621 89
= 1133 1611
s 1211
= 169 6624
imp 6625 89
all 6626
imp 6627 89
imp 6628 924
all 6629
all 6630
s 1220
* 6632 5
s 6633
= 1002 6634
imp 6635 89
all 6636
imp 6637 89
* 1 6634
+ 6639 274
= 17 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6638 6645
imp 6646 89
imp 6647 89
imp 6631 6648
imp 6649 89
imp 6650 89
imp 254 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 1835
imp 6660 89
imp 6661 89
imp 6623 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 6622 6676
imp 6677 89
imp 6618 6678
imp 6679 89
imp 6680 89
all 6681
+ 3239 1
= 6683 17
imp 6684 89
all 6685
imp 6686 89
imp 6687 191
= 25 1003
imp 6689 89
all 6690
imp 6691 89
= 1133 1576
v n16
s 6694
= 169 6695
imp 6696 89
all 6697
imp 6698 89
imp 6699 924
all 6700
all 6701
s 1248
s 6703
* 6704 5
s 6705
= 1002 6706
imp 6707 89
all 6708
imp 6709 89
* 1 6706
+ 6711 274
= 17 6712
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
imp 6710 6717
imp 6718 89
imp 6719 89
imp 6702 6720
imp 6721 89
imp 6722 89
imp 254 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 6731 1835
imp 6732 89
imp 6733 89
imp 6693 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6692 6748
imp 6749 89
imp 6688 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
spec 2141 635 3159
spec 6755 1 6756
= 6683 373
imp 6758 89
all 6759
imp 6760 89
imp 6761 191
= 737 1003
imp 6763 89
all 6764
imp 6765 89
= 2012 1576
imp 6731 2051
imp 6768 89
imp 6769 89
imp 6767 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6766 6784
imp 6785 89
imp 6762 6786
imp 6787 89
imp 6788 89
all 6789
+ 2021 1
= 6791 17
imp 6792 89
all 6793
imp 6794 89
imp 6795 191
= 25 1143
imp 6797 89
all 6798
imp 6799 89
= 1133 1257
v n17
s 6802
= 169 6803
imp 6804 89
all 6805
imp 6806 89
imp 6807 924
all 6808
all 6809
s 6624
* 6811 5
s 6812
= 1002 6813
imp 6814 89
all 6815
imp 6816 89
* 1 6813
+ 6818 274
= 17 6819
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 6817 6824
imp 6825 89
imp 6826 89
imp 6810 6827
imp 6828 89
imp 6829 89
imp 254 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 1835
imp 6839 89
imp 6840 89
imp 6801 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6800 6855
imp 6856 89
imp 6796 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
spec 2141 861 3159
spec 6862 6 6863
= 8 584
imp 6865 89
all 6866
imp 6867 89
= 6683 112
imp 6869 89
all 6870
imp 6871 89
imp 6872 1561
= 113 1003
imp 6874 89
all 6875
imp 6876 89
= 1871 1576
imp 6731 1923
imp 6879 89
imp 6880 89
imp 6878 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6877 6895
imp 6896 89
imp 6873 6897
imp 6898 89
s 3239
+ 6900 1
= 6901 373
imp 6902 89
all 6903
imp 6904 89
= 274 0
imp 6905 6906
= 737 3239
imp 6908 89
all 6909
imp 6910 89
= 2012 1758
s 6695
= 169 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 924
all 6918
all 6919
s 6704
* 6921 5
s 6922
= 1002 6923
imp 6924 89
all 6925
imp 6926 89
* 1 6923
+ 6928 274
= 17 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6927 6934
imp 6935 89
imp 6936 89
imp 6920 6937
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
* 59 795
= 6949 17
imp 6950 89
imp 1099 6951
imp 6952 89
imp 6953 89
imp 2048 6954
imp 6955 89
imp 6956 89
imp 6948 6957
imp 6958 89
imp 6959 89
imp 6912 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6911 6974
imp 6975 89
imp 6907 6976
imp 6977 89
s 2021
+ 6979 1
= 6980 633
imp 6981 89
all 6982
imp 6983 89
= 584 0
imp 6984 6985
= 634 2021
imp 6987 89
all 6988
imp 6989 89
= 1678 6185
s 6803
= 169 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 924
all 6997
all 6998
s 6811
* 7000 5
s 7001
= 1002 7002
imp 7003 89
all 7004
imp 7005 89
* 1 7002
+ 7007 274
= 17 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7006 7013
imp 7014 89
imp 7015 89
imp 6999 7016
imp 7017 89
imp 7018 89
imp 254 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
* 59 994
= 7028 17
imp 7029 89
imp 1099 7030
imp 7031 89
imp 7032 89
imp 1714 7033
imp 7034 89
imp 7035 89
imp 7027 7036
imp 7037 89
imp 7038 89
imp 6991 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 6990 7053
imp 7054 89
imp 6986 7055
imp 7056 89
= 6791 127
imp 7058 89
all 7059
imp 7060 89
imp 7061 2480
= 128 1143
imp 7063 89
all 7064
imp 7065 89
= 1567 1257
imp 6838 2490
imp 7068 89
imp 7069 89
imp 7067 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7066 7084
imp 7085 89
imp 7062 7086
imp 7087 89
= 6791 633
imp 7089 89
all 7090
imp 7091 89
imp 7092 191
= 634 1143
imp 7094 89
all 7095
imp 7096 89
= 1678 1257
imp 6838 1721
imp 7099 89
imp 7100 89
imp 7098 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7097 7115
imp 7116 89
imp 7093 7117
imp 7118 89
= 584 25
imp 7119 7120
imp 7088 7121
imp 7057 7122
+ 6193 1
= 7124 635
imp 7125 89
all 7126
imp 7127 89
= 591 0
imp 7128 7129
= 1002 1687
imp 7131 89
all 7132
imp 7133 89
+ 1003 112
= 7135 6632
v n18
s 7137
s 7138
= 169 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 924
all 7144
all 7145
s 6913
* 7147 5
s 7148
= 1002 7149
imp 7150 89
all 7151
imp 7152 89
* 1 7149
+ 7154 274
= 17 7155
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 7153 7160
imp 7161 89
imp 7162 89
imp 7146 7163
imp 7164 89
imp 7165 89
imp 254 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
= 634 1760
imp 7175 89
all 7176
imp 7177 89
+ 1765 127
= 17 7179
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7178 7184
imp 7185 89
imp 7186 89
imp 1757 7187
imp 7188 89
imp 7189 89
imp 254 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
* 59 1135
= 7199 17
imp 7200 89
imp 1099 7201
imp 7202 89
imp 7203 89
imp 7198 7204
imp 7205 89
imp 7206 89
imp 7174 7207
imp 7208 89
imp 7209 89
imp 7136 7210
imp 7211 89
imp 7212 89
all 7213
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
imp 7134 7224
imp 7225 89
imp 7130 7226
imp 7227 89
+ 1687 1
= 7229 274
imp 7230 89
all 7231
imp 7232 89
imp 7233 1561
= 2262 1611
imp 7235 89
all 7236
imp 7237 89
= 2267 1220
= 169 7138
imp 7240 89
all 7241
imp 7242 89
imp 7243 924
all 7244
all 7245
* 6913 5
s 7247
= 1002 7248
imp 7249 89
all 7250
imp 7251 89
* 1 7248
+ 7253 274
= 17 7254
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 7252 7259
imp 7260 89
imp 7261 89
imp 7246 7262
imp 7263 89
imp 7264 89
imp 254 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7273 6455
imp 7274 89
imp 7275 89
imp 7239 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7238 7290
imp 7291 89
imp 7234 7292
imp 7293 89
= 7229 635
imp 7295 89
all 7296
imp 7297 89
imp 7298 191
= 1002 1611
imp 7300 89
all 7301
imp 7302 89
= 7135 1220
imp 7198 1718
imp 7305 89
imp 7306 89
imp 7273 7307
imp 7308 89
imp 7309 89
imp 7304 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7303 7324
imp 7325 89
imp 7299 7326
imp 7327 89
= 591 8
imp 7328 7329
imp 7294 7330
imp 7228 7331
all 7332
s 1758
+ 7334 1
= 7335 861
imp 7336 89
all 7337
imp 7338 89
imp 7339 2480
= 2256 1758
imp 7341 89
all 7342
imp 7343 89
+ 1143 112
= 7345 6704
v n19
s 7347
s 7348
= 169 7349
imp 7350 89
all 7351
imp 7352 89
imp 7353 924
all 7354
all 7355
s 6992
* 7357 5
s 7358
= 1002 7359
imp 7360 89
all 7361
imp 7362 89
* 1 7359
+ 7364 274
= 17 7365
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 7363 7370
imp 7371 89
imp 7372 89
imp 7356 7373
imp 7374 89
imp 7375 89
imp 254 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
= 169 6703
imp 7385 89
all 7386
imp 7387 89
imp 7388 924
all 7389
all 7390
* 6185 5
s 7392
= 634 7393
imp 7394 89
all 7395
imp 7396 89
* 1 7393
+ 7398 127
= 17 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7397 7404
imp 7405 89
imp 7406 89
imp 7391 7407
imp 7408 89
imp 7409 89
imp 254 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 2487
imp 7419 89
imp 7420 89
imp 7384 7421
imp 7422 89
imp 7423 89
imp 7346 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7344 7438
imp 7439 89
imp 7340 7440
imp 7441 89
+ 1758 1
= 7443 584
imp 7444 89
all 7445
imp 7446 89
imp 7447 1561
= 1204 1576
imp 7449 89
all 7450
imp 7451 89
= 1209 6703
= 169 7348
imp 7454 89
all 7455
imp 7456 89
imp 7457 924
all 7458
all 7459
* 6992 5
s 7461
= 1002 7462
imp 7463 89
all 7464
imp 7465 89
* 1 7462
+ 7467 274
= 17 7468
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
imp 7466 7473
imp 7474 89
imp 7475 89
imp 7460 7476
imp 7477 89
imp 7478 89
imp 254 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 1284 1644
imp 7488 89
imp 7489 89
imp 7487 7490
imp 7491 89
imp 7492 89
imp 7453 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7452 7507
imp 7508 89
imp 7448 7509
imp 7510 89
= 7443 861
imp 7512 89
all 7513
imp 7514 89
imp 7515 191
= 2256 1576
imp 7517 89
all 7518
imp 7519 89
= 7345 6703
imp 7418 1718
imp 7522 89
imp 7523 89
imp 7487 7524
imp 7525 89
imp 7526 89
imp 7521 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 7520 7541
imp 7542 89
imp 7516 7543
imp 7544 89
imp 7545 2915
imp 7511 7546
imp 7442 7547
all 7548
all 7549
s 6185
+ 7551 1
= 7552 633
imp 7553 89
all 7554
imp 7555 89
imp 7556 2480
= 634 6185
imp 7558 89
all 7559
imp 7560 89
= 1678 6811
v n20
s 7563
s 7564
= 169 7565
imp 7566 89
all 7567
imp 7568 89
imp 7569 924
all 7570
all 7571
s 7139
* 7573 5
s 7574
= 1002 7575
imp 7576 89
all 7577
imp 7578 89
* 1 7575
+ 7580 274
= 17 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7579 7586
imp 7587 89
imp 7588 89
imp 7572 7589
imp 7590 89
imp 7591 89
imp 254 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 2893
imp 7601 89
imp 7602 89
imp 7562 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7561 7617
imp 7618 89
imp 7557 7619
imp 7620 89
+ 6185 1
= 7622 127
imp 7623 89
all 7624
imp 7625 89
imp 7626 1561
= 128 1257
imp 7628 89
all 7629
imp 7630 89
= 1567 6624
= 169 7564
imp 7633 89
all 7634
imp 7635 89
imp 7636 924
all 7637
all 7638
* 7139 5
s 7640
= 1002 7641
imp 7642 89
all 7643
imp 7644 89
* 1 7641
+ 7646 274
= 17 7647
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
imp 7645 7652
imp 7653 89
imp 7654 89
imp 7639 7655
imp 7656 89
imp 7657 89
imp 254 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 1647
imp 7667 89
imp 7668 89
imp 7632 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7631 7683
imp 7684 89
imp 7627 7685
imp 7686 89
= 7622 633
imp 7688 89
all 7689
imp 7690 89
imp 7691 191
= 634 1257
imp 7693 89
all 7694
imp 7695 89
= 1678 6624
imp 7666 1721
imp 7698 89
imp 7699 89
imp 7697 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7696 7714
imp 7715 89
imp 7692 7716
imp 7717 89
imp 7718 2915
imp 7687 7719
imp 7621 7720
all 7721
all 7722
all 7723
spec 2922 1038 3159
spec 7724 17 7725
spec 7550 274 7726
spec 7333 5 7727
spec 7123 1 7728
= 6980 5
imp 7730 89
all 7731
imp 7732 89
imp 7733 6985
= 8 2021
imp 7735 89
all 7736
imp 7737 89
= 992 6185
imp 1065 7033
imp 7740 89
imp 7741 89
imp 7027 7742
imp 7743 89
imp 7744 89
imp 7739 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7738 7759
imp 7760 89
imp 7734 7761
imp 7762 89
subst 7763 584 168 3159 3159
mp 6978 7729 7764
mp 6899 7765 3159
mp 6788 7766 3159
subst 3683 274 8 7767 3685
+ 112 17
+ 7769 1
= 7770 5
imp 7771 89
all 7772
imp 7773 89
* 112 238
= 1 274
refl 127
law 7777
subst 7776 127 7775 3159 7778
* 127 238
= 19 7780
imp 7781 89
all 7782
imp 7783 89
= 19 18
imp 7785 89
all 7786
imp 7787 89
= 7770 7769
imp 7789 89
all 7790
imp 7791 89
imp 7774 7774
imp 7792 7793
+ 992 1
= 7795 17
imp 7796 89
all 7797
imp 7798 89
= 7795 5
imp 7800 89
all 7801
imp 7802 89
imp 108 7803
imp 7799 7804
all 7805
spec 125 8 3159
spec 7806 8 7807
spec 7794 7775 7808
= 8 8
= 18 1
imp 7811 7774
spec 110 8 3159
spec 7812 8 7813
refl 8
law 7815
mp 7810 7814 7816
mp 7788 7809 7817
+ 127 127
+ 7819 1
= 7820 7780
imp 7821 89
all 7822
imp 7823 89
= 19 7819
imp 7825 89
all 7826
imp 7827 89
+ 274 274
= 7770 7829
imp 7830 89
all 7831
imp 7832 89
+ 7829 1
= 7834 5
imp 7835 89
all 7836
imp 7837 89
imp 7838 7774
imp 7833 7839
+ 112 112
spec 7806 7841 7807
spec 7840 7775 7842
= 25 127
imp 7844 89
all 7845
imp 7846 89
= 113 274
imp 7848 89
all 7849
imp 7850 89
= 7770 547
imp 7852 89
all 7853
imp 7854 89
imp 108 7855
imp 7851 7856
= 128 584
imp 7858 89
all 7859
imp 7860 89
+ 584 5
= 134 7862
imp 7863 89
all 7864
imp 7865 89
imp 108 7866
imp 7861 7867
all 7868
= 2262 112
imp 7870 89
all 7871
imp 7872 89
+ 274 17
+ 7874 1
= 7875 135
imp 7876 89
all 7877
imp 7878 89
imp 108 7879
imp 7873 7880
all 7881
all 7882
spec 144 5 3159
spec 7883 112 7884
spec 7869 1 7885
spec 7857 112 7886
= 2256 1613
imp 7888 89
all 7889
imp 7890 89
+ 1618 584
= 17 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7891 7897
imp 7898 89
imp 7899 89
imp 3615 7900
imp 7901 89
imp 7902 89
imp 254 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 1572 2975
all 7912
all 7913
= 737 1578
imp 7915 89
all 7916
imp 7917 89
+ 1583 112
= 17 7919
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 7918 7924
imp 7925 89
imp 7926 89
imp 7914 7927
imp 7928 89
imp 7929 89
imp 254 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 121
imp 7088 7939
imp 1252 2975
all 7941
all 7942
= 737 1259
imp 7944 89
all 7945
imp 7946 89
+ 1264 112
= 17 7948
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 7947 7953
imp 7954 89
imp 7955 89
imp 7943 7956
imp 7957 89
imp 7958 89
imp 254 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7967 108
imp 7294 7968
all 7969
= 7443 112
imp 7971 89
all 7972
imp 7973 89
imp 7974 1561
= 113 1576
imp 7976 89
all 7977
imp 7978 89
= 1871 6703
imp 7487 1923
imp 7981 89
imp 7982 89
imp 7980 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7979 7997
imp 7998 89
imp 7975 7999
imp 8000 89
imp 1215 2975
all 8002
all 8003
= 737 1222
imp 8005 89
all 8006
imp 8007 89
+ 1227 112
= 17 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 8008 8014
imp 8015 89
imp 8016 89
imp 8004 8017
imp 8018 89
imp 8019 89
imp 254 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8028 108
imp 8001 8029
all 8030
all 8031
spec 8032 17 3159
spec 7970 5 8033
spec 7940 112 8034
mp 6899 8035 3159
mp 7911 8036 3159
mp 7847 7887 8037
imp 7092 1561
imp 6838 2515
imp 8040 89
imp 8041 89
imp 7098 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 7097 8056
imp 8057 89
imp 8039 8058
imp 8059 89
imp 7938 108
imp 8060 8061
imp 7298 1561
imp 7198 1644
imp 8064 89
imp 8065 89
imp 7273 8066
imp 8067 89
imp 8068 89
imp 7304 8069
imp 8070 89
imp 8071 89
all 8072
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
imp 7303 8083
imp 8084 89
imp 8063 8085
imp 8086 89
imp 8087 7968
all 8088
spec 8032 168 3159
spec 8089 1 8090
spec 8062 112 8091
mp 6788 8092 3159
mp 7911 8093 3159
mp 436 8038 8094
mp 7828 7843 8095
= 7841 7775
= 7819 1
imp 8098 7838
spec 110 7841 3159
spec 8099 7775 8100
= 1 7780
= 7780 1
+ 51 51
* 112 8104
* 127 8104
= 8106 1
* 112 51
+ 8108 8108
* 127 51
+ 8110 8110
= 8111 1
+ 112 8108
+ 127 8110
= 8114 128
spec 53 112 3159
refl 8113
law 8117
subst 8115 8108 112 8116 8118
+ 1 8110
= 8111 8120
refl 8109
law 8122
subst 8121 8108 112 8116 8123
subst 8112 8113 7841 8119 8124
* 127 231
+ 8110 4489
= 8126 8127
* 274 8
+ 5380 4002
= 8129 8130
all 8131
spec 74 112 3159
spec 8132 51 8133
spec 8128 51 8134
subst 8107 8109 7841 8125 8135
= 7780 4489
= 1 8104
= 8104 1
+ 51 0
s 8140
= 8141 193
add0 51
law 8143
refl 8141
law 8145
subst 8142 8140 51 8144 8146
addS 51 0
law 8148
subst 8139 8141 238 8147 8149
refl 8104
law 8151
subst 8138 8104 238 8150 8152
refl 7775
law 8154
subst 8137 238 8104 8153 8155
subst 8103 8105 7841 8136 8156
subst 8102 7775 7841 8157 8155
mp 8097 8101 8158
mp 7824 8096 8159
mp 7784 7818 8160
subst 7774 7775 127 7779 8161
subst 6868 8 274 7768 8162
mp 4382 3159 8163
intro 8164
gen 8165
mp 6790 6864 8166
intro 8167
dne 8168
mp 2541 3159 8169
intro 8170
gen 8171
mp 6682 6757 8172
intro 8173
dne 8174
mp 132 3159 8175
intro 8176
gen 8177
mp 3158 6612 8178
intro 8179
dne 8180
mp 117 3159 8181
intro 8182
= 1 112
s 1743
+ 8185 1
= 8186 0
imp 8187 89
all 8188
imp 8189 89
imp 8190 1331
= 2 1743
imp 8192 89
all 8193
imp 8194 89
= 1333 3239
= 169 6632
imp 8197 89
all 8198
imp 8199 89
imp 8200 924
all 8201
all 8202
* 7334 5
s 8204
= 1002 8205
imp 8206 89
all 8207
imp 8208 89
* 1 8205
+ 8210 274
= 17 8211
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
imp 8209 8216
imp 8217 89
imp 8218 89
imp 8203 8219
imp 8220 89
imp 8221 89
imp 254 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8230 1391
imp 8231 89
imp 8232 89
imp 8196 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8195 8247
imp 8248 89
imp 8191 8249
imp 8250 89
imp 8190 2480
imp 1382 2487
imp 8253 89
imp 8254 89
imp 8230 8255
imp 8256 89
imp 8257 89
imp 8196 8258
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
imp 8269 89
all 8270
imp 8271 89
imp 8195 8272
imp 8273 89
imp 8252 8274
imp 8275 89
s 4021
+ 8277 1
= 8278 0
imp 8279 89
all 8280
imp 8281 89
imp 8282 3225
= 2 4021
imp 8284 89
all 8285
imp 8286 89
= 1333 2021
= 169 6704
imp 8289 89
all 8290
imp 8291 89
imp 8292 924
all 8293
all 8294
* 7551 5
s 8296
= 1002 8297
imp 8298 89
all 8299
imp 8300 89
* 1 8297
+ 8302 274
= 17 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8301 8308
imp 8309 89
imp 8310 89
imp 8295 8311
imp 8312 89
imp 8313 89
imp 254 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 1382 3272
imp 8323 89
imp 8324 89
imp 8322 8325
imp 8326 89
imp 8327 89
imp 8288 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8287 8342
imp 8343 89
imp 8283 8344
imp 8345 89
imp 8282 191
imp 8322 2370
imp 8348 89
imp 8349 89
imp 8288 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8287 8364
imp 8365 89
imp 8347 8366
imp 8367 89
= 112 1
imp 8368 8369
imp 8346 8370
s 4063
+ 8372 1
= 8373 0
imp 8374 89
all 8375
imp 8376 89
imp 8377 1561
= 2 4063
imp 8379 89
all 8380
imp 8381 89
= 1333 1687
= 169 6811
imp 8384 89
all 8385
imp 8386 89
imp 8387 924
all 8388
all 8389
s 6632
* 8391 5
s 8392
= 1002 8393
imp 8394 89
all 8395
imp 8396 89
* 1 8393
+ 8398 274
= 17 8399
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
imp 8397 8404
imp 8405 89
imp 8406 89
imp 8390 8407
imp 8408 89
imp 8409 89
imp 254 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 1382 1644
imp 8419 89
imp 8420 89
imp 8418 8421
imp 8422 89
imp 8423 89
imp 8383 8424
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
imp 8382 8438
imp 8439 89
imp 8378 8440
imp 8441 89
imp 8377 191
imp 8418 2370
imp 8444 89
imp 8445 89
imp 8383 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 8382 8460
imp 8461 89
imp 8443 8462
imp 8463 89
imp 8464 104
imp 8442 8465
all 8466
= 6901 112
imp 8468 89
all 8469
imp 8470 89
imp 8471 1561
= 113 3239
imp 8473 89
all 8474
imp 8475 89
= 1871 1758
imp 6948 1923
imp 8478 89
imp 8479 89
imp 8477 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8476 8494
imp 8495 89
imp 8472 8496
imp 8497 89
imp 8471 191
imp 6948 1948
imp 8500 89
imp 8501 89
imp 8477 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8476 8516
imp 8517 89
imp 8499 8518
imp 8519 89
imp 8520 104
imp 8498 8521
all 8522
all 8523
spec 1974 872 3159
spec 8524 0 8525
spec 8467 17 8526
spec 8371 51 8527
= 8278 5
imp 8529 89
all 8530
imp 8531 89
imp 8532 3225
= 8 4021
imp 8534 89
all 8535
imp 8536 89
= 992 2021
imp 1065 3272
imp 8539 89
imp 8540 89
imp 8322 8541
imp 8542 89
imp 8543 89
imp 8538 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8537 8558
imp 8559 89
imp 8533 8560
imp 8561 89
subst 8562 112 0 3159 3159
mp 8276 8528 8563
spec 1412 872 3159
mp 8251 8564 8565
refl 17
law 8567
subst 8184 17 51 8566 8568
= 634 4065
imp 8570 89
all 8571
imp 8572 89
+ 4070 127
= 17 8574
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 8573 8579
imp 8580 89
imp 8581 89
imp 6543 8582
imp 8583 89
imp 8584 89
imp 254 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 3235 2975
all 8594
all 8595
= 737 3241
imp 8597 89
all 8598
imp 8599 89
+ 3246 112
= 17 8601
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
imp 8600 8606
imp 8607 89
imp 8608 89
imp 8596 8609
imp 8610 89
imp 8611 89
imp 254 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 8620 235
imp 3175 235
all 8622
spec 2927 238 3159
spec 314 51 3159
mp 3973 8624 8625
spec 8623 633 8626
spec 8621 5 8627
mp 8593 8628 3159
subst 354 51 17 8569 8629
mp 117 3159 8630
intro 8631
mp 6610 8183 8632
intro 8633
dne 8634
intro 8635
mp 6535 3159 3159
intro 8637
intro 8638
mp 6537 3159 8639
intro 8640
dne 8641
mp 6535 8636 8642
intro 8643
mp 3489 3159 3159
intro 8645
intro 8646
mp 6537 3159 8647
intro 8648
dne 8649
mp 3489 8644 8650
intro 8651
mp 6538 8652 3159
mp 117 3159 8653
intro 8654
gen 8655
mp 6540 6609 8656
intro 8657
dne 8658
intro 8659
intro 8660
gen 8661
gen 8662
gen 8663
intro 8664
gen 8665
mp 6275 6533 8666
mp 2995 6172 8667
intro 8668
imp 2718 235
all 8670
imp 2925 8671
all 8672
imp 2435 235
all 8674
ind 2925
imp 258 845
all 8677
all 8678
imp 8679 1430
imp 8680 89
imp 8681 89
imp 254 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8690 1442
spec 2437 5 3159
spec 8691 1 8692
mp 2435 8693 3159
subst 4450 1 51 8694 4452
spec 92 51 3159
subst 235 51 1 8695 8696
intro 8697
gen 8698
mp 8675 8676 8699
imp 3096 1088
imp 8701 89
imp 8702 89
imp 254 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
= 5 5369
imp 8712 89
imp 8711 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
imp 2811 8718
imp 5206 89
imp 4986 8720
all 8721
spec 2759 17 3159
spec 8722 5 8723
spec 8719 1 8724
mp 2718 8725 3159
mp 2750 3159 3159
intro 8727
intro 8728
mp 2752 3159 8729
intro 8730
dne 8731
subst 5351 5 2749 8732 5353
spec 326 1 3159
spec 325 112 8734
imp 8711 235
spec 8736 1 3159
mp 2748 3159 3159
intro 8738
intro 8739
mp 2752 3159 8740
intro 8741
dne 8742
mp 2748 8737 8743
mp 235 8735 8744
mp 432 8745 3159
subst 235 2749 5 8733 8746
mp 319 3159 8747
intro 8748
gen 8749
mp 2755 8726 8750
intro 8751
dne 8752
intro 8753
gen 8754
intro 8755
gen 8756
mp 8673 8700 8757
intro 8758
gen 8759
mp 2928 8669 8760
intro 8761
+ 4021 1
= 8763 635
imp 8764 89
all 8765
imp 8766 89
imp 8767 3225
= 1002 861
imp 8769 89
all 8770
imp 8771 89
= 7135 1143
= 1002 7393
imp 8774 89
all 8775
imp 8776 89
+ 7398 274
= 17 8778
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 8777 8783
imp 8784 89
imp 8785 89
imp 7391 8786
imp 8787 89
imp 8788 89
imp 254 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 7198 3272
imp 8798 89
imp 8799 89
imp 8797 8800
imp 8801 89
imp 8802 89
imp 8773 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8772 8817
imp 8818 89
imp 8768 8819
imp 8820 89
imp 8767 191
imp 8797 7307
imp 8823 89
imp 8824 89
imp 8773 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 8772 8839
imp 8840 89
imp 8822 8841
imp 8842 89
imp 8843 8369
imp 8821 8844
= 6613 861
imp 8846 89
all 8847
imp 8848 89
imp 8849 1561
= 2256 1038
imp 8851 89
all 8852
imp 8853 89
= 7345 1611
imp 7418 1644
imp 8856 89
imp 8857 89
imp 6659 8858
imp 8859 89
imp 8860 89
imp 8855 8861
imp 8862 89
imp 8863 89
all 8864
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
imp 8854 8875
imp 8876 89
imp 8850 8877
imp 8878 89
imp 8849 191
imp 6659 7524
imp 8881 89
imp 8882 89
imp 8855 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8854 8897
imp 8898 89
imp 8880 8899
imp 8900 89
imp 8901 104
imp 8879 8902
all 8903
imp 6872 191
imp 6731 1948
imp 8906 89
imp 8907 89
imp 6878 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 6877 8922
imp 8923 89
imp 8905 8924
imp 8925 89
imp 8926 104
imp 6899 8927
all 8928
all 8929
spec 1974 633 3159
spec 8930 373 8931
spec 8904 17 8932
spec 8845 8 8933
mp 2914 8934 3159
imp 2260 2480
imp 2316 2487
imp 8937 89
imp 8938 89
imp 2292 8939
imp 8940 89
imp 8941 89
imp 2268 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 2266 8956
imp 8957 89
imp 8936 8958
imp 8959 89
= 2256 635
imp 8961 89
all 8962
imp 8963 89
imp 8964 191
= 1002 584
imp 8966 89
all 8967
imp 8968 89
= 7135 795
imp 2292 7307
imp 8971 89
imp 8972 89
imp 8970 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8969 8987
imp 8988 89
imp 8965 8989
imp 8990 89
= 25 0
imp 8767 8992
* 59 3058
= 8994 17
imp 8995 89
imp 1099 8996
imp 8997 89
imp 8998 89
imp 7198 8999
imp 9000 89
imp 9001 89
imp 8797 9002
imp 9003 89
imp 9004 89
imp 8773 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 8772 9019
imp 9020 89
imp 8993 9021
imp 9022 89
imp 8991 9023
imp 8960 9024
imp 1201 1561
imp 1247 7490
imp 9027 89
imp 9028 89
imp 1210 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
imp 1208 9043
imp 9044 89
imp 9026 9045
imp 9046 89
= 1197 861
imp 9048 89
all 9049
imp 9050 89
imp 9051 191
= 2256 591
imp 9053 89
all 9054
imp 9055 89
= 7345 994
imp 1247 7524
imp 9058 89
imp 9059 89
imp 9057 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 9056 9074
imp 9075 89
imp 9052 9076
imp 9077 89
imp 8849 216
imp 7418 1792
imp 9080 89
imp 9081 89
imp 6659 9082
imp 9083 89
imp 9084 89
imp 8855 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 8854 9099
imp 9100 89
imp 9079 9101
imp 9102 89
imp 9078 9103
imp 9047 9104
all 9105
+ 1003 1
= 9107 112
imp 9108 89
all 9109
imp 9110 89
imp 9111 1561
= 113 762
imp 9113 89
all 9114
imp 9115 89
= 1871 1135
= 169 6694
imp 9118 89
all 9119
imp 9120 89
imp 9121 924
all 9122
all 9123
* 6703 5
s 9125
= 1002 9126
imp 9127 89
all 9128
imp 9129 89
* 1 9126
+ 9131 274
= 17 9132
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
imp 9130 9137
imp 9138 89
imp 9139 89
imp 9124 9140
imp 9141 89
imp 9142 89
imp 254 9143
imp 9144 89
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 9151 1923
imp 9152 89
imp 9153 89
imp 9117 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 9116 9168
imp 9169 89
imp 9112 9170
imp 9171 89
= 9107 373
imp 9173 89
all 9174
imp 9175 89
imp 9176 191
= 737 762
imp 9178 89
all 9179
imp 9180 89
= 2012 1135
imp 9151 2051
imp 9183 89
imp 9184 89
imp 9182 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9181 9199
imp 9200 89
imp 9177 9201
imp 9202 89
imp 6761 216
imp 6731 2110
imp 9205 89
imp 9206 89
imp 6767 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 6766 9221
imp 9222 89
imp 9204 9223
imp 9224 89
imp 9203 9225
imp 9172 9226
all 9227
all 9228
spec 2136 127 3159
spec 9229 112 9230
spec 9106 5 9231
spec 9025 1 9232
mp 1668 9233 3159
mp 1742 9234 3159
mp 1816 8935 9235
intro 9236
intro 9237
intro 9238
gen 9239
gen 9240
gen 9241
gen 9242
gen 9243
mp 2923 8762 9244
intro 9245
= 169 635
imp 9247 89
all 9248
imp 9249 89
imp 9250 2859
all 9251
all 9252
* 3297 5
s 9254
= 239 9255
imp 9256 89
all 9257
imp 9258 89
* 1 9255
+ 9260 51
= 17 9261
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 9259 9266
imp 9267 89
imp 9268 89
imp 9253 9269
imp 9270 89
imp 9271 89
imp 254 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 2888 9280
all 9281
imp 258 2859
all 9283
all 9284
imp 9285 298
imp 9286 89
imp 9287 89
imp 254 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
ind 2888
spec 309 51 3159
mp 9296 9297 9298
imp 865 2859
all 9300
all 9301
imp 9302 1457
imp 9303 89
imp 9304 89
imp 254 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
* 51 51
spec 56 51 3159
imp 755 2859
all 9316
all 9317
imp 9318 849
imp 9319 89
imp 9320 89
imp 254 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
s 8108
+ 9330 1
= 9331 874
imp 9332 89
all 9333
imp 9334 89
+ 879 8108
= 17 9336
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
imp 9335 9341
imp 9342 89
imp 9343 89
imp 9302 9344
imp 9345 89
imp 9346 89
imp 254 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9329 9355
all 9356
spec 902 51 3159
spec 9357 1 9358
spec 9356 51 9359
mp 2888 9360 3159
subst 9313 9314 51 9315 9361
intro 9362
gen 9363
mp 9282 9299 9364
mp 2889 9246 9365
intro 9366
imp 2695 89
all 9368
= 9107 127
imp 9370 89
all 9371
imp 9372 89
imp 9373 191
= 128 762
imp 9375 89
all 9376
imp 9377 89
= 1567 1135
imp 9151 2170
imp 9380 89
imp 9381 89
imp 9379 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9378 9396
imp 9397 89
imp 9374 9398
imp 9399 89
imp 9400 2193
imp 9401 89
imp 9402 89
imp 2166 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
spec 2208 112 3159
spec 9414 17 9415
spec 5783 1 5784
spec 6368 5 9417
imp 2260 3225
imp 2292 3275
imp 9420 89
imp 9421 89
imp 2268 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 2266 9436
imp 9437 89
imp 9419 9438
imp 9439 89
= 9107 591
imp 9441 89
all 9442
imp 9443 89
imp 9444 191
= 3375 762
imp 9446 89
all 9447
imp 9448 89
= 3380 1135
imp 3405 1718
imp 9451 89
imp 9452 89
imp 9151 9453
imp 9454 89
imp 9455 89
imp 9450 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9449 9470
imp 9471 89
imp 9445 9472
imp 9473 89
imp 9474 2193
imp 9475 89
imp 9476 89
imp 1920 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 707
imp 9440 9486
+ 1143 1
= 9488 762
imp 9489 89
all 9490
imp 9491 89
imp 9492 191
+ 762 1
= 9494 795
imp 9495 89
all 9496
imp 9497 89
+ 1135 112
= 9499 1256
= 169 6802
imp 9501 89
all 9502
imp 9503 89
imp 9504 924
all 9505
all 9506
* 6624 5
s 9508
= 1002 9509
imp 9510 89
all 9511
imp 9512 89
* 1 9509
+ 9514 274
= 17 9515
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
imp 9513 9520
imp 9521 89
imp 9522 89
imp 9507 9523
imp 9524 89
imp 9525 89
imp 254 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
= 634 9126
imp 9535 89
all 9536
imp 9537 89
+ 9131 127
= 17 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9538 9544
imp 9545 89
imp 9546 89
imp 9124 9547
imp 9548 89
imp 9549 89
imp 254 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 9558 1718
imp 9559 89
imp 9560 89
imp 9534 9561
imp 9562 89
imp 9563 89
imp 9500 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9498 9578
imp 9579 89
imp 9493 9580
imp 9581 89
imp 9582 2193
imp 9583 89
imp 9584 89
imp 1638 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 108
imp 9047 9594
all 9595
+ 1611 1
= 9597 274
imp 9598 89
all 9599
imp 9600 89
imp 9601 191
= 2262 994
imp 9603 89
all 9604
imp 9605 89
= 2267 1219
= 169 7137
imp 9608 89
all 9609
imp 9610 89
imp 9611 924
all 9612
all 9613
* 6695 5
s 9615
= 1002 9616
imp 9617 89
all 9618
imp 9619 89
* 1 9616
+ 9621 274
= 17 9622
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 9620 9627
imp 9628 89
imp 9629 89
imp 9614 9630
imp 9631 89
imp 9632 89
imp 254 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 2319
imp 9642 89
imp 9643 89
imp 9607 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9606 9658
imp 9659 89
imp 9602 9660
imp 9661 89
imp 9662 2193
imp 9663 89
imp 9664 89
imp 1065 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9673 108
imp 9172 9674
all 9675
all 9676
spec 2356 127 3159
spec 9677 112 9678
spec 9596 17 9679
spec 9487 1 9680
mp 2511 9681 3159
mp 2695 9682 3159
mp 121 9418 9683
imp 9474 2821
imp 9685 89
imp 9686 89
imp 1920 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 3935 108
imp 9695 9696
imp 9582 2821
imp 9698 89
imp 9699 89
imp 1638 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 4385 4577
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
imp 9719 108
imp 9708 9720
all 9721
imp 9662 2821
imp 9723 89
imp 9724 89
imp 1065 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 4211
all 9734
all 9735
spec 2837 127 3159
spec 9736 112 9737
spec 9722 1 9738
spec 9697 5 9739
mp 2695 9740 3159
mp 3107 9741 3159
mp 204 9684 9742
mp 117 3159 9743
intro 9744
gen 9745
mp 9369 9416 9746
intro 9747
dne 9748
intro 9749
intro 9750
gen 9751
gen 9752
gen 9753
gen 9754
mp 2843 9367 9755
intro 9756
imp 4056 924
all 9758
all 9759
imp 9760 8582
imp 9761 89
imp 9762 89
imp 254 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 8991 2821
imp 9772 89
imp 9773 89
imp 9771 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 2811 108
imp 9782 9783
all 9784
all 9785
imp 2836 9786
all 9787
= 1002 0
imp 9789 89
all 9790
imp 9791 89
imp 9792 191
= 2 274
imp 9794 89
all 9795
imp 9796 89
= 1333 762
imp 1603 2370
imp 9799 89
imp 9800 89
imp 9798 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 9797 9815
imp 9816 89
imp 9793 9817
imp 9818 89
imp 9819 2821
imp 9820 89
imp 9821 89
imp 1382 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 8690 108
imp 9830 9831
all 9832
all 9833
ind 2836
imp 5815 121
spec 110 5 3159
spec 9836 1 9837
imp 5041 1442
spec 2437 17 3159
spec 9839 1 9840
mp 8690 9841 3159
subst 4450 1 51 9842 4452
= 2256 0
imp 9844 89
all 9845
imp 9846 89
imp 9847 191
= 2 584
imp 9849 89
all 9850
imp 9851 89
= 1333 795
imp 2292 2370
imp 9854 89
imp 9855 89
imp 9853 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 9852 9870
imp 9871 89
imp 9848 9872
imp 9873 89
imp 9874 2193
imp 9875 89
imp 9876 89
imp 1382 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 1442
spec 2404 17 3159
spec 9886 5 9887
mp 9830 9888 3159
subst 5815 51 1 9843 9889
mp 104 9838 9890
intro 9891
intro 9892
gen 9893
gen 9894
mp 9834 9835 9895
imp 8711 89
all 9897
imp 755 3921
all 9899
all 9900
imp 9901 849
imp 9902 89
imp 9903 89
imp 254 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
spec 907 112 3159
spec 9915 17 9916
imp 9485 89
all 9918
= 9488 127
imp 9920 89
all 9921
imp 9922 89
imp 9923 191
= 128 795
imp 9925 89
all 9926
imp 9927 89
= 1567 1256
imp 9534 2170
imp 9930 89
imp 9931 89
imp 9929 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9928 9946
imp 9947 89
imp 9924 9948
imp 9949 89
imp 9950 2193
imp 9951 89
imp 9952 89
imp 2166 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
spec 2208 127 3159
spec 9964 112 9965
imp 1208 2263
= 3375 584
imp 9968 89
all 9969
imp 9970 89
imp 9971 191
imp 9972 89
imp 9967 9973
imp 9974 89
imp 9975 89
all 9976
= 25 762
imp 9978 89
all 9979
imp 9980 89
= 8 591
imp 9981 9982
= 9494 17
imp 9984 89
all 9985
imp 9986 89
imp 9987 191
imp 9988 89
imp 9983 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
spec 2447 274 3159
spec 9994 127 9995
* 5 17
+ 9997 1
= 9998 127
imp 9999 89
all 10000
imp 10001 89
= 2262 9997
imp 10003 89
all 10004
imp 10005 89
* 17 112
= 1204 10007
imp 10008 89
all 10009
imp 10010 89
+ 10007 1
= 10012 5
imp 10013 89
all 10014
imp 10015 89
imp 10016 3506
imp 10011 10017
= 3375 17
imp 10019 89
all 10020
imp 10021 89
= 3375 5
imp 10023 89
all 10024
imp 10025 89
imp 108 10026
imp 10022 10027
all 10028
spec 125 127 3159
spec 10029 64 10030
spec 10018 112 10031
= 127 64
= 274 1
imp 10034 3506
spec 110 127 3159
spec 10035 64 10036
= 169 2615
imp 10038 89
all 10039
imp 10040 89
imp 10041 924
all 10042
all 10043
s 2556
* 10045 5
s 10046
= 634 10047
imp 10048 89
all 10049
imp 10050 89
* 1 10047
+ 10052 127
= 17 10053
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
imp 10051 10058
imp 10059 89
imp 10060 89
imp 10044 10061
imp 10062 89
imp 10063 89
imp 254 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
= 9488 2564
imp 10073 89
all 10074
imp 10075 89
imp 10076 191
+ 2564 1
= 10078 795
imp 10079 89
all 10080
imp 10081 89
+ 1135 51
+ 10083 112
= 10084 1256
+ 6694 51
= 169 10086
imp 10087 89
all 10088
imp 10089 89
imp 10090 924
all 10091
all 10092
s 2607
* 10094 5
s 10095
= 634 10096
imp 10097 89
all 10098
imp 10099 89
* 1 10096
+ 10101 127
= 17 10102
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
imp 10100 10107
imp 10108 89
imp 10109 89
imp 10093 10110
imp 10111 89
imp 10112 89
imp 254 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
imp 10121 1718
imp 10122 89
imp 10123 89
imp 9534 10124
imp 10125 89
imp 10126 89
imp 10085 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10082 10141
imp 10142 89
imp 10077 10143
imp 10144 89
= 584 59
imp 10146 89
imp 10145 10147
imp 10148 89
imp 10149 89
imp 10072 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
+ 1219 51
= 169 10159
imp 10160 89
all 10161
imp 10162 89
imp 10163 924
all 10164
all 10165
s 10083
* 10167 5
s 10168
= 634 10169
imp 10170 89
all 10171
imp 10172 89
* 1 10169
+ 10174 127
= 17 10175
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
imp 10173 10180
imp 10181 89
imp 10182 89
imp 10166 10183
imp 10184 89
imp 10185 89
imp 254 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
= 9597 2604
imp 10195 89
all 10196
imp 10197 89
imp 10198 191
+ 2604 1
= 10200 994
imp 10201 89
all 10202
imp 10203 89
+ 2615 112
= 10205 1219
+ 6802 51
= 169 10207
imp 10208 89
all 10209
imp 10210 89
imp 10211 924
all 10212
all 10213
+ 1211 51
s 10215
* 10216 5
s 10217
= 634 10218
imp 10219 89
all 10220
imp 10221 89
* 1 10218
+ 10223 127
= 17 10224
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 10222 10229
imp 10230 89
imp 10231 89
imp 10214 10232
imp 10233 89
imp 10234 89
imp 254 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 1718
imp 10244 89
imp 10245 89
imp 9641 10246
imp 10247 89
imp 10248 89
imp 10206 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 10204 10263
imp 10264 89
imp 10199 10265
imp 10266 89
= 591 59
imp 10268 89
imp 10267 10269
imp 10270 89
imp 10271 89
imp 10194 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
= 7862 591
imp 9449 10281
= 9494 591
imp 10283 89
all 10284
imp 10285 89
imp 10286 1561
imp 10287 89
imp 10282 10288
imp 10289 89
= 9597 795
imp 10291 89
all 10292
imp 10293 89
imp 10294 191
+ 795 1
= 10296 994
imp 10297 89
all 10298
imp 10299 89
+ 1256 112
= 10301 1219
= 634 9509
imp 10303 89
all 10304
imp 10305 89
+ 9514 127
= 17 10307
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
imp 10306 10312
imp 10313 89
imp 10314 89
imp 9507 10315
imp 10316 89
imp 10317 89
imp 254 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 1718
imp 10327 89
imp 10328 89
imp 9641 10329
imp 10330 89
imp 10331 89
imp 10302 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10300 10346
imp 10347 89
imp 10295 10348
imp 10349 89
imp 10350 2193
imp 10351 89
imp 10352 89
imp 2316 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
= 274 59
imp 10361 10362
imp 10290 10363
imp 10280 10364
+ 1576 1
= 10366 2556
imp 10367 89
all 10368
imp 10369 89
imp 10370 191
+ 2556 1
= 10372 1135
imp 10373 89
all 10374
imp 10375 89
+ 10159 112
= 10377 1248
= 169 7347
imp 10379 89
all 10380
imp 10381 89
imp 10382 924
all 10383
all 10384
* 6803 5
s 10386
= 1002 10387
imp 10388 89
all 10389
imp 10390 89
* 1 10387
+ 10392 274
= 17 10393
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
imp 10391 10398
imp 10399 89
imp 10400 89
imp 10385 10401
imp 10402 89
imp 10403 89
imp 254 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
+ 7137 51
= 169 10413
imp 10414 89
all 10415
imp 10416 89
imp 10417 924
all 10418
all 10419
s 10086
* 10421 5
s 10422
= 634 10423
imp 10424 89
all 10425
imp 10426 89
* 1 10423
+ 10428 127
= 17 10429
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
imp 10427 10434
imp 10435 89
imp 10436 89
imp 10420 10437
imp 10438 89
imp 10439 89
imp 254 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 1718
imp 10449 89
imp 10450 89
imp 10412 10451
imp 10452 89
imp 10453 89
imp 10378 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 10376 10468
imp 10469 89
imp 10371 10470
imp 10471 89
= 762 59
imp 10473 89
imp 10472 10474
imp 10475 89
imp 10476 89
imp 2643 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
+ 591 5
= 10486 762
imp 9498 10487
= 10296 762
imp 10489 89
all 10490
imp 10491 89
imp 10492 1561
imp 10493 89
imp 10488 10494
imp 10495 89
= 10366 994
imp 10497 89
all 10498
imp 10499 89
imp 10500 191
+ 994 1
= 10502 1135
imp 10503 89
all 10504
imp 10505 89
+ 1219 112
= 10507 1248
= 634 9616
imp 10509 89
all 10510
imp 10511 89
+ 9621 127
= 17 10513
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
imp 10512 10518
imp 10519 89
imp 10520 89
imp 9614 10521
imp 10522 89
imp 10523 89
imp 254 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
imp 10532 1718
imp 10533 89
imp 10534 89
imp 10412 10535
imp 10536 89
imp 10537 89
imp 10508 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10506 10552
imp 10553 89
imp 10501 10554
imp 10555 89
imp 10556 2193
imp 10557 89
imp 10558 89
imp 1284 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10567 10146
imp 10496 10568
imp 10485 10569
all 10570
= 169 10215
imp 10572 89
all 10573
imp 10574 89
imp 10575 924
all 10576
all 10577
s 10159
* 10579 5
s 10580
= 634 10581
imp 10582 89
all 10583
imp 10584 89
* 1 10581
+ 10586 127
= 17 10587
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 10585 10592
imp 10593 89
imp 10594 89
imp 10578 10595
imp 10596 89
imp 10597 89
imp 254 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
+ 1257 1
= 10607 10083
imp 10608 89
all 10609
imp 10610 89
imp 10611 191
+ 10083 1
= 10613 1256
imp 10614 89
all 10615
imp 10616 89
+ 2607 112
= 10618 1211
= 169 7563
imp 10620 89
all 10621
imp 10622 89
imp 10623 924
all 10624
all 10625
* 7138 5
s 10627
= 1002 10628
imp 10629 89
all 10630
imp 10631 89
* 1 10628
+ 10633 274
= 17 10634
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 10632 10639
imp 10640 89
imp 10641 89
imp 10626 10642
imp 10643 89
imp 10644 89
imp 254 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
+ 7347 51
= 169 10654
imp 10655 89
all 10656
imp 10657 89
imp 10658 924
all 10659
all 10660
s 10207
* 10662 5
s 10663
= 634 10664
imp 10665 89
all 10666
imp 10667 89
* 1 10664
+ 10669 127
= 17 10670
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
imp 10668 10675
imp 10676 89
imp 10677 89
imp 10661 10678
imp 10679 89
imp 10680 89
imp 254 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
imp 10689 1718
imp 10690 89
imp 10691 89
imp 10653 10692
imp 10693 89
imp 10694 89
imp 10619 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10617 10709
imp 10710 89
imp 10612 10711
imp 10712 89
imp 10713 2236
imp 10714 89
imp 10715 89
imp 10606 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
+ 762 5
= 10725 795
imp 10300 10726
= 10502 795
imp 10728 89
all 10729
imp 10730 89
imp 10731 1561
imp 10732 89
imp 10727 10733
imp 10734 89
= 10607 1135
imp 10736 89
all 10737
imp 10738 89
imp 10739 191
+ 1135 1
= 10741 1256
imp 10742 89
all 10743
imp 10744 89
+ 1248 112
= 10746 1211
= 634 10387
imp 10748 89
all 10749
imp 10750 89
+ 10392 127
= 17 10752
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
imp 10751 10757
imp 10758 89
imp 10759 89
imp 10385 10760
imp 10761 89
imp 10762 89
imp 254 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10771 1718
imp 10772 89
imp 10773 89
imp 10653 10774
imp 10775 89
imp 10776 89
imp 10747 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10745 10791
imp 10792 89
imp 10740 10793
imp 10794 89
imp 10795 2193
imp 10796 89
imp 10797 89
imp 3405 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
imp 10806 2192
imp 10735 10807
imp 10724 10808
all 10809
all 10810
+ 1220 1
= 10812 2593
imp 10813 89
all 10814
imp 10815 89
imp 10816 191
= 2599 1219
imp 10818 89
all 10819
imp 10820 89
= 2605 6694
v n21
= 169 10823
imp 10824 89
all 10825
imp 10826 89
imp 10827 924
all 10828
all 10829
* 7348 5
s 10831
= 1002 10832
imp 10833 89
all 10834
imp 10835 89
* 1 10832
+ 10837 274
= 17 10838
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
imp 10836 10843
imp 10844 89
imp 10845 89
imp 10830 10846
imp 10847 89
imp 10848 89
imp 254 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10857 2646
imp 10858 89
imp 10859 89
imp 10822 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 10821 10874
imp 10875 89
imp 10817 10876
imp 10877 89
imp 10878 2236
imp 10879 89
imp 10880 89
imp 2592 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
= 128 1135
imp 10890 89
all 10891
imp 10892 89
= 135 994
imp 10893 10894
= 10741 127
imp 10896 89
all 10897
imp 10898 89
imp 10899 1561
imp 10900 89
imp 10895 10901
imp 10902 89
= 10812 584
imp 10904 89
all 10905
imp 10906 89
imp 10907 191
= 1204 1219
imp 10909 89
all 10910
imp 10911 89
= 1209 6694
imp 10857 2213
imp 10914 89
imp 10915 89
imp 10913 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10912 10930
imp 10931 89
imp 10908 10932
imp 10933 89
imp 10934 2193
imp 10935 89
imp 10936 89
imp 1194 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 2192
imp 10903 10946
imp 10889 10947
all 10948
all 10949
all 10950
spec 2702 584 3159
spec 10951 274 10952
spec 10811 127 10953
spec 10571 1 10954
spec 10365 5 10955
= 9597 112
imp 10957 89
all 10958
imp 10959 89
imp 10960 191
= 113 994
imp 10962 89
all 10963
imp 10964 89
= 1871 1219
imp 9641 1948
imp 10967 89
imp 10968 89
imp 10966 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 10965 10983
imp 10984 89
imp 10961 10985
imp 10986 89
imp 10987 10269
imp 10988 89
imp 10989 89
imp 1537 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
= 861 1
+ 51 274
= 1 2593
+ 1 584
= 1204 11002
spec 15 274 3159
spec 11003 51 11004
refl 5504
law 11006
subst 11001 5504 11000 11005 11007
= 2593 1
= 5094 193
add0 274
law 11011
refl 5054
law 11013
subst 11010 5053 274 11012 11014
addS 274 0
law 11016
subst 11009 5054 635 11015 11017
subst 11001 5504 635 11018 11007
subst 10999 5504 11000 11005 11019
subst 10999 11000 5504 11008 11020
subst 10998 635 5504 11021 3159
mp 10158 10956 11022
mp 9975 11023 3159
mp 9708 11024 3159
mp 10033 10037 11025
mp 10006 10032 11026
+ 4704 1
= 11028 127
imp 11029 89
all 11030
imp 11031 89
= 9998 4704
imp 11033 89
all 11034
imp 11035 89
* 762 127
= 10012 11037
imp 11038 89
all 11039
imp 11040 89
+ 11037 1
= 11042 5
imp 11043 89
all 11044
imp 11045 89
imp 11046 10016
imp 11041 11047
* 112 127
+ 11049 1
= 11050 17
imp 11051 89
all 11052
imp 11053 89
= 11050 5
imp 11055 89
all 11056
imp 11057 89
imp 108 11058
imp 11054 11059
all 11060
* 584 17
spec 125 64 3159
spec 11061 11062 11063
spec 11048 112 11064
imp 9982 89
all 11066
imp 11067 89
* 762 5
= 10012 11069
imp 11070 89
all 11071
imp 11072 89
imp 121 11073
imp 9981 11074
= 113 795
imp 11076 89
all 11077
imp 11078 89
+ 421 1
* 795 5
= 11080 11081
imp 11082 89
all 11083
imp 11084 89
imp 108 11085
imp 11079 11086
all 11087
spec 157 1 3159
spec 156 584 11089
spec 11088 5 11090
spec 11075 17 11091
imp 9449 1205
imp 10286 191
imp 11094 89
imp 11093 11095
imp 11096 89
= 8 762
imp 11098 89
all 11099
imp 11100 89
imp 11097 11101
= 25 795
imp 11103 89
all 11104
imp 11105 89
imp 11106 11098
= 10296 17
imp 11108 89
all 11109
imp 11110 89
imp 11111 191
imp 11112 89
imp 11107 11113
imp 11114 89
= 8 795
imp 11116 89
all 11117
imp 11118 89
imp 11115 11119
all 11120
spec 2706 584 3159
spec 11121 274 11122
spec 11102 1 11123
mp 9975 11124 3159
mp 11068 11092 11125
imp 4385 1019
imp 11127 89
imp 11128 89
imp 254 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 10350 2236
imp 11138 89
imp 11139 89
imp 2316 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 4827 121
imp 11148 11149
imp 10556 2821
imp 11151 89
imp 11152 89
imp 1284 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
imp 1607 4236
all 11162
all 11163
imp 11164 3628
imp 11165 89
imp 11166 89
imp 254 11167
imp 11168 89
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
all 11173
imp 11174 89
imp 11175 108
imp 11161 11176
all 11177
spec 11178 5 3159
spec 11150 17 11179
mp 9708 11180 3159
mp 11137 11181 3159
mp 447 11126 11182
mp 11036 11065 11183
= 11062 112
= 4704 1
imp 11186 11046
spec 110 11062 3159
spec 11187 112 11188
= 1 127
= 127 1
* 17 584
= 1 4704
* 591 1
= 11194 5255
spec 66 584 3159
spec 11195 17 11196
refl 11062
law 11198
subst 11193 11062 11192 11197 11199
= 2256 3241
imp 11201 89
all 11202
imp 11203 89
+ 3246 584
= 17 11205
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
imp 11204 11210
imp 11211 89
imp 11212 89
imp 4115 11213
imp 11214 89
imp 11215 89
imp 254 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
= 2256 1145
imp 11225 89
all 11226
imp 11227 89
+ 1150 584
= 17 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11228 11234
imp 11235 89
imp 11236 89
imp 4407 11237
imp 11238 89
imp 11239 89
imp 254 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
= 737 2023
imp 11249 89
all 11250
imp 11251 89
+ 2028 112
= 17 11253
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
imp 11252 11258
imp 11259 89
imp 11260 89
imp 4185 11261
imp 11262 89
imp 11263 89
imp 254 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
* 112 591
= 1 11273
imp 11272 11274
imp 11248 11275
imp 11164 1627
imp 11277 89
imp 11278 89
imp 254 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 1683 4236
all 11288
all 11289
= 737 1689
imp 11291 89
all 11292
imp 11293 89
+ 1694 112
= 17 11295
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 11294 11300
imp 11301 89
imp 11302 89
imp 11290 11303
imp 11304 89
imp 11305 89
imp 254 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
= 1 2719
imp 11314 11315
imp 11287 11316
all 11317
imp 2781 4635
all 11319
all 11320
imp 11321 2800
imp 11322 89
imp 11323 89
imp 254 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
= 1 3017
imp 11332 11333
imp 4649 11334
all 11335
all 11336
spec 2818 584 3159
spec 11337 274 11338
spec 11318 17 11339
spec 11276 112 11340
mp 11137 11341 3159
mp 11224 11342 3159
subst 11191 11192 11062 11200 11343
refl 112
law 11345
subst 11190 112 11062 11344 11346
mp 11185 11189 11347
mp 11032 11184 11348
mp 10002 11027 11349
mp 2541 3159 11350
intro 11351
gen 11352
mp 9977 9996 11353
intro 11354
dne 11355
mp 132 3159 11356
intro 11357
gen 11358
mp 9919 9966 11359
intro 11360
dne 11361
mp 117 3159 11362
intro 11363
gen 11364
mp 9898 9917 11365
intro 11366
dne 11367
intro 11368
intro 11369
gen 11370
gen 11371
intro 11372
gen 11373
mp 9788 9896 11374
gen 11375
mp 2838 9757 11376
intro 11377
* 127 584
s 11379
+ 11380 1
= 11381 2786
imp 11382 89
all 11383
imp 11384 89
+ 2791 11379
= 17 11386
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
imp 11385 11391
imp 11392 89
imp 11393 89
imp 2784 11394
imp 11395 89
imp 11396 89
imp 254 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
= 634 4023
imp 11406 89
all 11407
imp 11408 89
+ 4028 127
= 17 11410
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
imp 11409 11415
imp 11416 89
imp 11417 89
imp 4017 11418
imp 11419 89
imp 11420 89
imp 254 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 4017 6257
imp 11430 89
imp 11431 89
imp 254 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11440 104
imp 11429 11441
imp 4059 8582
imp 11443 89
imp 11444 89
imp 254 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
imp 4059 6556
imp 11454 89
imp 11455 89
imp 254 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 11464 104
imp 11453 11465
all 11466
imp 1472 3952
all 11468
all 11469
imp 11470 1526
imp 11471 89
imp 11472 89
imp 254 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 11470 1491
imp 11482 89
imp 11483 89
imp 254 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11492 104
imp 11481 11493
all 11494
all 11495
spec 2776 112 3159
spec 11496 168 11497
spec 11467 1 11498
spec 11442 2812 11499
mp 2811 11500 3159
s 11273
+ 11502 1
= 11503 4023
imp 11504 89
all 11505
imp 11506 89
+ 4028 11273
= 17 11508
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
imp 11507 11513
imp 11514 89
imp 11515 89
imp 4017 11516
imp 11517 89
imp 11518 89
imp 254 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 8711 11527
imp 865 3921
all 11529
all 11530
= 4281 874
imp 11532 89
all 11533
imp 11534 89
+ 879 4279
= 17 11536
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
imp 11535 11541
imp 11542 89
imp 11543 89
imp 11531 11544
imp 11545 89
imp 11546 89
imp 254 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 9912 11555
all 11556
spec 902 112 3159
spec 11557 17 11558
spec 11528 5 11559
mp 2771 11560 3159
mp 11405 11501 11561
intro 11562
intro 11563
gen 11564
gen 11565
gen 11566
gen 11567
mp 2819 11378 11568
intro 11569
= 634 2786
imp 11571 89
all 11572
imp 11573 89
+ 2791 127
= 17 11575
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
imp 11574 11580
imp 11581 89
imp 11582 89
imp 2784 11583
imp 11584 89
imp 11585 89
imp 254 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 2811 104
imp 11594 11595
all 11596
all 11597
imp 2775 11598
all 11599
imp 8679 1371
imp 11601 89
imp 11602 89
imp 254 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 8690 104
imp 11611 11612
all 11613
all 11614
ind 2775
spec 9839 5 9840
mp 11611 11617 3159
subst 5815 51 1 9843 11618
intro 11619
intro 11620
gen 11621
gen 11622
mp 11615 11616 11623
= 17 5369
imp 11625 89
imp 8711 11626
imp 11627 89
imp 11628 89
all 11629
imp 3935 5202
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
imp 11440 11635
imp 11531 1457
imp 11637 89
imp 11638 89
imp 254 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 11492 5237
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11647 11652
all 11653
spec 2759 112 3159
spec 11654 17 11655
spec 11636 5 11656
mp 11594 11657 3159
= 17 4003
imp 11659 89
imp 3935 11660
imp 11661 89
imp 11662 89
all 11663
imp 9719 5237
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11464 11669
spec 5264 112 5265
spec 11670 5 11671
mp 11429 11672 3159
= 112 17
= 11192 1
mp 11659 3159 3159
intro 11676
intro 11677
mp 11661 3159 11678
intro 11679
dne 11680
subst 8184 17 4003 11681 8568
= 11192 5235
imp 3924 1054
imp 11684 89
imp 11685 89
imp 254 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 9719 5815
imp 11137 11695
imp 4827 104
imp 4418 11697
all 11698
spec 11699 5 3159
spec 11696 1 11700
= 112 275
imp 11702 89
imp 11694 11703
mp 11694 3159 3159
intro 11705
intro 11706
mp 11704 3159 11707
intro 11708
dne 11709
mp 11694 11701 11710
mp 3935 3159 3159
intro 11712
intro 11713
mp 11661 3159 11714
intro 11715
dne 11716
mp 3935 11711 11717
refl 275
law 11719
subst 11683 5 1 11718 11720
subst 11675 4003 17 11682 11721
mp 11702 3159 3159
intro 11723
intro 11724
mp 11704 3159 11725
intro 11726
dne 11727
subst 11191 275 17 11722 11728
mp 11674 3159 11729
intro 11730
gen 11731
mp 11664 11673 11732
intro 11733
dne 11734
mp 37 3159 11735
intro 11736
gen 11737
mp 11630 11658 11738
intro 11739
dne 11740
intro 11741
intro 11742
gen 11743
gen 11744
intro 11745
gen 11746
mp 11600 11624 11747
gen 11748
mp 2777 11570 11749
intro 11750
imp 11630 89
= 112 4003
imp 11753 89
imp 3935 11754
imp 11755 89
imp 11756 89
all 11757
imp 11758 89
* 635 17
s 11760
= 7 11761
imp 11762 89
all 11763
imp 11764 89
* 1 11761
+ 11766 5
= 112 11767
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
imp 11765 11772
imp 11773 89
imp 11774 89
all 11775
= 274 266
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
imp 264 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
all 11786
spec 410 5 3159
spec 11787 1 11788
spec 408 112 11789
= 127 5235
imp 11791 89
imp 9719 11792
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
spec 11795 1 3159
= 127 247
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
imp 245 11803
imp 11804 89
= 584 266
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
imp 264 11810
imp 11811 89
= 584 3024
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
imp 3023 11817
imp 11818 89
imp 11812 11819
imp 1069 11820
all 11821
all 11822
= 169 1074
imp 11824 89
all 11825
imp 11826 89
+ 1079 17
= 127 11828
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
imp 11827 11833
imp 11834 89
imp 11835 89
imp 11823 11836
imp 11837 89
imp 11838 89
imp 11805 11839
imp 11840 89
imp 11841 89
all 11842
imp 11843 89
spec 3933 17 3159
= 239 3751
imp 11846 89
all 11847
imp 11848 89
* 1 3751
+ 11850 51
= 112 11851
imp 11852 89
all 11853
imp 11854 89
imp 11855 89
imp 11849 11856
imp 11857 89
* 278 127
s 11859
= 2721 11860
imp 11861 89
all 11862
imp 11863 89
* 1 11860
+ 11865 2719
= 274 11866
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 11864 11871
imp 11872 89
imp 819 11873
imp 1472 11874
all 11875
all 11876
imp 11877 11775
imp 11878 89
imp 11879 89
imp 11858 11880
imp 11881 89
spec 11842 5 3159
mp 11858 3159 3159
= 7 456
imp 11885 89
all 11886
imp 11887 89
* 1 456
+ 11889 5
= 584 11890
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
imp 11888 11895
imp 11896 89
* 3297 274
s 11898
= 3019 11899
imp 11900 89
all 11901
imp 11902 89
* 1 11899
+ 11904 3017
= 584 11905
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
imp 11903 11910
imp 11911 89
imp 11897 11912
imp 6766 11913
* 278 584
s 11915
= 3908 11916
imp 11917 89
all 11918
imp 11919 89
* 1 11916
+ 11921 3906
= 591 11922
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 11920 11927
imp 11928 89
imp 600 11929
imp 4056 11930
all 11931
spec 11932 5 3159
spec 11914 1 11933
= 3375 1038
imp 11935 89
all 11936
imp 11937 89
= 9494 5
imp 11939 89
all 11940
imp 11941 89
imp 11942 3682
imp 9181 11943
spec 3745 584 3747
spec 11944 861 11945
mp 1472 11946 3159
spec 102 584 3159
mp 11938 11947 11948
mp 2781 11934 11949
mp 819 11950 3159
intro 11951
intro 11952
gen 11953
gen 11954
mp 11877 3159 11955
mp 11774 11956 3159
intro 11957
mp 11879 11884 11958
intro 11959
mp 11882 11883 11960
intro 11961
mp 11844 11845 11962
intro 11963
mp 3935 3159 11964
* 1743 17
s 11966
= 2408 11967
imp 11968 89
all 11969
imp 11970 89
* 1 11967
+ 11972 2406
= 112 11973
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
imp 11971 11978
imp 11979 89
= 634 11967
imp 11981 89
all 11982
imp 11983 89
+ 11972 127
= 112 11985
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
imp 11984 11990
imp 11991 89
* 4021 112
s 11993
= 1002 11994
imp 11995 89
all 11996
imp 11997 89
* 1 11994
+ 11999 274
= 127 12000
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 11998 12005
imp 12006 89
= 7 11994
imp 12008 89
all 12009
imp 12010 89
+ 11999 5
= 127 12012
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
imp 12011 12017
imp 12018 89
imp 12019 11191
imp 12007 12020
* 4063 127
s 12022
= 169 12023
imp 12024 89
all 12025
imp 12026 89
* 1 12023
+ 12028 17
= 274 12029
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
imp 12027 12034
imp 12035 89
= 7 12023
imp 12037 89
all 12038
imp 12039 89
+ 12028 5
= 274 12041
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
imp 12040 12046
imp 12047 89
imp 12048 104
imp 12036 12049
all 12050
= 169 456
imp 12052 89
all 12053
imp 12054 89
+ 11889 17
= 584 12056
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
imp 12055 12061
imp 12062 89
imp 11897 104
imp 12063 12064
all 12065
all 12066
= 591 534
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
imp 532 12072
imp 12073 89
= 591 689
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
imp 688 12079
imp 12080 89
imp 12081 104
imp 12074 12082
all 12083
all 12084
all 12085
spec 702 17 3159
spec 12086 5 12087
spec 12067 633 12088
spec 12051 112 12089
spec 12021 4003 12090
mp 11992 12091 3159
= 1002 635
imp 12093 89
all 12094
imp 12095 89
= 2256 861
imp 12097 89
all 12098
imp 12099 89
* 861 112
s 12101
= 7 12102
imp 12103 89
all 12104
imp 12105 89
* 1 12102
+ 12107 5
= 127 12108
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
imp 12106 12113
imp 12114 89
= 832 11994
imp 12116 89
all 12117
imp 12118 89
+ 11999 830
= 127 12120
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 12119 12125
imp 12126 89
imp 12115 12127
imp 12100 12128
imp 2781 11874
all 12130
spec 12131 127 3159
spec 12129 1 12132
spec 92 633 3159
mp 12096 12133 12134
mp 11774 12135 3159
mp 11980 12092 12136
mp 11753 11965 12137
intro 12138
mp 11756 11798 12139
intro 12140
mp 11797 3159 12141
intro 12142
gen 12143
mp 11776 11790 12144
intro 12145
dne 12146
intro 12147
mp 1456 3159 3159
intro 12149
intro 12150
mp 2708 3159 12151
intro 12152
dne 12153
mp 1456 12148 12154
intro 12155
mp 868 3159 3159
intro 12157
intro 12158
mp 2708 3159 12159
intro 12160
dne 12161
mp 868 12156 12162
intro 12163
mp 2709 3159 3159
intro 12165
intro 12166
mp 2711 3159 12167
intro 12168
dne 12169
mp 2709 12164 12170
intro 12171
mp 254 3159 3159
intro 12173
intro 12174
mp 2711 3159 12175
intro 12176
dne 12177
mp 254 12172 12178
intro 12179
mp 2712 12180 3159
mp 11759 3159 12181
intro 12182
gen 12183
mp 2714 3159 12184
intro 12185
dne 12186
mp 11752 3159 12187
intro 12188
gen 12189
mp 2717 3159 12190
intro 12191
dne 12192
intro 12193
gen 12194
gen 12195
gen 12196
mp 2760 11751 12197
intro 12198
imp 117 89
= 13 17
spec 352 5 3159
+ 5 17
= 12203 1
mp 2439 3159 3159
intro 12205
intro 12206
mp 2442 3159 12207
intro 12208
dne 12209
imp 707 89
imp 12211 436
spec 206 17 3159
spec 12212 5 12213
mp 12200 12214 3159
mp 447 12210 12215
spec 15 1 3159
spec 14 5 12217
subst 12204 8 17 12216 12218
mp 12201 12202 12219
intro 12220
mp 354 3159 12221
intro 12222
mp 2440 3159 3159
intro 12224
intro 12225
mp 2442 3159 12226
intro 12227
dne 12228
mp 117 12229 3159
subst 4450 1 0 12230 4452
spec 97 17 3159
subst 436 0 1 12231 12232
mp 354 3159 12233
intro 12234
mp 12200 12223 12235
intro 12236
dne 12237
intro 12238
gen 12239
gen 12240
gen 12241
mp 2707 12199 12242
intro 12243
imp 1037 3478
imp 12245 89
imp 12246 89
imp 254 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
all 12256
spec 988 112 3159
= 112 69
imp 2234 89
all 12260
= 9107 17
imp 12262 89
all 12263
imp 12264 89
imp 12265 191
= 1133 1135
imp 9151 1835
imp 12268 89
imp 12269 89
imp 12267 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 9981 12284
imp 12285 89
imp 12266 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
spec 2141 274 3159
spec 12291 127 12292
= 127 421
+ 591 51
= 9107 12295
imp 12296 89
all 12297
imp 12298 89
imp 12299 191
+ 12295 1
= 12301 762
imp 12302 89
all 12303
imp 12304 89
+ 2556 112
= 12306 1135
imp 10606 1718
imp 12308 89
imp 12309 89
imp 9151 12310
imp 12311 89
imp 12312 89
imp 12307 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
imp 12305 12327
imp 12328 89
imp 12300 12329
imp 12330 89
imp 12331 89
all 12332
= 9488 17
imp 12334 89
all 12335
imp 12336 89
imp 12337 191
= 1133 1256
imp 9534 1835
imp 12340 89
imp 12341 89
imp 12339 12342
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
imp 11106 12356
imp 12357 89
imp 12338 12358
imp 12359 89
imp 12360 89
all 12361
imp 12362 89
spec 2141 584 3159
spec 12363 5504 12364
= 274 5050
= 584 1
* 6138 1
* 1038 112
* 12369 5
= 12370 1
* 1 861
* 17 12372
* 5 1038
* 112 12374
= 12375 1
* 17 3746
* 274 127
= 1 12378
* 112 3713
= 4002 12380
imp 9444 1561
imp 9151 3408
imp 12383 89
imp 12384 89
imp 9450 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
all 12397
imp 12398 89
imp 9449 12399
imp 12400 89
imp 12382 12401
imp 12402 89
imp 10362 89
imp 10350 12404
imp 12405 89
imp 12406 89
imp 2316 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
imp 10556 10147
imp 12416 89
imp 12417 89
imp 1284 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
all 12424
imp 12425 89
imp 1610 7900
imp 12427 89
imp 12428 89
imp 254 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
= 127 328
imp 9582 12438
imp 12437 12439
imp 12426 12440
imp 10795 10269
imp 12442 89
imp 12443 89
imp 3405 12444
imp 12445 89
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 10350 10362
imp 2316 12453
imp 12452 12454
all 12455
= 10812 1256
imp 12457 89
all 12458
imp 12459 89
imp 12460 191
+ 1256 1
= 12462 1219
imp 12463 89
all 12464
imp 12465 89
+ 1211 112
= 12467 6694
= 634 10628
imp 12469 89
all 12470
imp 12471 89
+ 10633 127
= 17 12473
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
imp 12472 12478
imp 12479 89
imp 12480 89
imp 10626 12481
imp 12482 89
imp 12483 89
imp 254 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 12492 1718
imp 12493 89
imp 12494 89
imp 10857 12495
imp 12496 89
imp 12497 89
imp 12468 12498
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 12466 12512
imp 12513 89
imp 12461 12514
imp 12515 89
imp 12516 2236
imp 12517 89
imp 12518 89
imp 9558 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 10556 2192
imp 1284 12528
imp 12527 12529
all 12530
all 12531
+ 6703 1
= 12533 584
imp 12534 89
all 12535
imp 12536 89
imp 12537 191
= 1204 1248
imp 12539 89
all 12540
imp 12541 89
= 1209 6802
v n22
= 169 12544
imp 12545 89
all 12546
imp 12547 89
imp 12548 924
all 12549
all 12550
* 7564 5
s 12552
= 1002 12553
imp 12554 89
all 12555
imp 12556 89
* 1 12553
+ 12558 274
= 17 12559
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
imp 12557 12564
imp 12565 89
imp 12566 89
imp 12551 12567
imp 12568 89
imp 12569 89
imp 254 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
imp 12578 2213
imp 12579 89
imp 12580 89
imp 12543 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
all 12593
imp 12594 89
imp 12542 12595
imp 12596 89
imp 12538 12597
imp 12598 89
imp 12599 2236
imp 12600 89
imp 12601 89
imp 1194 12602
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
= 10607 127
imp 12611 89
all 12612
imp 12613 89
imp 12614 191
= 128 1256
imp 12616 89
all 12617
imp 12618 89
= 1567 1211
imp 10653 2170
imp 12621 89
imp 12622 89
imp 12620 12623
imp 12624 89
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 12619 12637
imp 12638 89
imp 12615 12639
imp 12640 89
imp 12641 2192
imp 2166 12642
imp 12610 12643
all 12644
all 12645
all 12646
spec 2254 591 3159
spec 12647 584 12648
spec 12532 112 12649
spec 12456 17 12650
spec 12441 5 12651
mp 12415 12652 3159
mp 1170 12653 3159
mp 12403 12654 3159
subst 11190 112 69 12655 11346
* 274 421
= 12657 1
* 5 5917
= 1 12380
= 12380 1
* 9997 127
* 10007 1
* 17 328
= 12663 12664
* 148 1
* 112 59
= 12666 12667
all 12668
spec 86 5 3159
spec 12669 17 12670
spec 12665 127 12671
* 69 127
* 421 274
= 12674 4003
= 328 2749
spec 66 17 3159
spec 12676 5 12677
refl 12673
law 12679
subst 12675 69 9997 12678 12680
= 1 12674
* 421 1
* 112 70
= 12683 12684
all 5379
spec 86 17 3159
spec 12686 5 12687
spec 12685 127 12688
subst 12682 12673 12377 12689 12680
subst 12661 12673 12662 12681 12690
subst 12661 12662 12659 12672 12691
refl 12377
law 12693
subst 12660 12377 12659 12692 12694
* 127 9997
* 274 10007
= 12697 1
* 5 146
* 17 3055
= 12700 70
spec 4004 17 4005
refl 12699
law 12703
subst 12701 146 5917 12702 12704
* 3746 17
* 3713 1
* 17 4002
= 12707 12708
spec 12669 127 12670
spec 12709 17 12710
* 3855 17
* 3819 112
= 12713 2749
refl 12712
law 12715
subst 12714 3855 3746 4006 12716
= 1 12713
* 3819 1
* 274 70
= 12719 12720
* 3867 1
* 584 59
= 12722 12723
all 12724
spec 86 127 3159
spec 12725 5 12726
spec 12721 17 12727
subst 12718 12712 12696 12728 12716
subst 12698 12712 12706 12717 12729
subst 12698 12706 12699 12711 12730
subst 12698 12699 12659 12705 12731
= 12657 4002
* 127 69
refl 12734
law 12735
subst 12733 69 9997 12678 12736
subst 12658 12696 12659 12732 12737
subst 12658 12659 12377 12695 12738
subst 12381 69 112 12656 12739
refl 5050
law 12741
subst 12379 5050 12377 12740 12742
= 12375 328
= 3058 591
imp 9449 12745
imp 10286 1202
imp 12747 89
imp 12746 12748
imp 12749 89
= 9107 1038
imp 12751 89
all 12752
imp 12753 89
imp 12754 191
= 1197 762
imp 12756 89
all 12757
imp 12758 89
+ 1611 112
= 12760 1135
= 634 6634
imp 12762 89
all 12763
imp 12764 89
+ 6639 127
= 17 12766
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
imp 12765 12771
imp 12772 89
imp 12773 89
imp 6631 12774
imp 12775 89
imp 12776 89
imp 254 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 1718
imp 12786 89
imp 12787 89
imp 9151 12788
imp 12789 89
imp 12790 89
imp 12761 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 12759 12805
imp 12806 89
imp 12755 12807
imp 12808 89
imp 9492 2480
imp 9558 2487
imp 12811 89
imp 12812 89
imp 9534 12813
imp 12814 89
imp 12815 89
imp 9500 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
imp 9498 12830
imp 12831 89
imp 12810 12832
imp 12833 89
= 9488 1003
imp 12835 89
all 12836
imp 12837 89
imp 12838 1561
= 9107 795
imp 12840 89
all 12841
imp 12842 89
+ 1576 112
= 12844 1256
= 634 6706
imp 12846 89
all 12847
imp 12848 89
+ 6711 127
= 17 12850
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
imp 12849 12855
imp 12856 89
imp 12857 89
imp 6702 12858
imp 12859 89
imp 12860 89
imp 254 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 12869 1644
imp 12870 89
imp 12871 89
imp 9534 12872
imp 12873 89
imp 12874 89
imp 12845 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
imp 12843 12889
imp 12890 89
imp 12839 12891
imp 12892 89
imp 9498 9446
imp 10492 191
imp 12895 89
imp 12894 12896
imp 12897 89
= 12374 70
imp 12898 12899
imp 12893 12900
imp 12834 12901
imp 10294 3225
imp 10326 3272
imp 12904 89
imp 12905 89
imp 9641 12906
imp 12907 89
imp 12908 89
imp 10302 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
all 12921
imp 12922 89
imp 10300 12923
imp 12924 89
imp 12903 12925
imp 12926 89
= 9597 1143
imp 12928 89
all 12929
imp 12930 89
imp 12931 1561
= 9488 994
imp 12933 89
all 12934
imp 12935 89
+ 1257 112
= 12937 1219
= 634 6813
imp 12939 89
all 12940
imp 12941 89
+ 6818 127
= 17 12943
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
imp 12942 12948
imp 12949 89
imp 12950 89
imp 6810 12951
imp 12952 89
imp 12953 89
imp 254 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
imp 12962 1644
imp 12963 89
imp 12964 89
imp 9641 12965
imp 12966 89
imp 12967 89
imp 12938 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 12979 89
all 12980
imp 12981 89
imp 12936 12982
imp 12983 89
imp 12932 12984
imp 12985 89
imp 10300 9495
imp 10731 191
imp 12988 89
imp 12987 12989
imp 12990 89
* 5 1003
= 12992 328
imp 12991 12993
imp 12986 12994
imp 12927 12995
all 12996
imp 10500 2480
imp 10532 2487
imp 12999 89
imp 13000 89
imp 10412 13001
imp 13002 89
imp 13003 89
imp 10508 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
imp 10506 13018
imp 13019 89
imp 12998 13020
imp 13021 89
= 10366 1611
imp 13023 89
all 13024
imp 13025 89
imp 13026 1561
= 9597 1135
imp 13028 89
all 13029
imp 13030 89
+ 1220 112
= 13032 1248
= 634 7248
imp 13034 89
all 13035
imp 13036 89
+ 7253 127
= 17 13038
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
imp 13037 13043
imp 13044 89
imp 13045 89
imp 7246 13046
imp 13047 89
imp 13048 89
imp 254 13049
imp 13050 89
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
all 13055
imp 13056 89
imp 13057 1644
imp 13058 89
imp 13059 89
imp 10412 13060
imp 13061 89
imp 13062 89
imp 13033 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
imp 13031 13077
imp 13078 89
imp 13027 13079
imp 13080 89
imp 10506 10297
= 10741 994
imp 13083 89
all 13084
imp 13085 89
imp 13086 191
imp 13087 89
imp 13082 13088
imp 13089 89
* 5 1143
= 13091 70
imp 13090 13092
imp 13081 13093
imp 13022 13094
all 13095
all 13096
imp 12614 2480
imp 10653 2490
imp 13099 89
imp 13100 89
imp 12620 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 12619 13115
imp 13116 89
imp 13098 13117
imp 13118 89
= 10607 633
imp 13120 89
all 13121
imp 13122 89
imp 13123 1561
= 634 1256
imp 13125 89
all 13126
imp 13127 89
= 1678 1211
imp 10653 2515
imp 13130 89
imp 13131 89
imp 13129 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
imp 13128 13146
imp 13147 89
imp 13124 13148
imp 13149 89
= 113 1135
imp 12619 13151
= 12462 127
imp 13153 89
all 13154
imp 13155 89
imp 13156 191
imp 13157 89
imp 13152 13158
imp 13159 89
imp 13160 2547
imp 13150 13161
imp 13119 13162
all 13163
all 13164
all 13165
spec 2554 591 3159
spec 13166 584 13167
spec 13097 5 13168
spec 12997 1 13169
spec 12902 127 13170
mp 12403 13171 3159
= 9488 5
imp 13173 89
all 13174
imp 13175 89
imp 13176 1561
= 992 1256
imp 1065 1644
imp 13179 89
imp 13180 89
imp 9534 13181
imp 13182 89
imp 13183 89
imp 13178 13184
imp 13185 89
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 11119 13198
imp 13199 89
imp 13177 13200
imp 13201 89
= 12295 1
+ 51 584
= 1 1038
= 1038 1
+ 1 591
= 3375 13207
spec 15 584 3159
spec 13208 51 13209
= 1 12295
s 5042
= 13212 193
add0 584
law 13214
refl 5094
law 13216
subst 13213 5093 584 13215 13217
addS 584 0
law 13219
subst 13203 5094 861 13218 13220
refl 2593
law 13222
subst 13211 2593 861 13221 13223
subst 13206 2593 13204 13210 13224
refl 861
law 13226
subst 13205 861 13204 13225 13227
subst 13203 13204 861 13228 13210
subst 13202 2593 861 13229 3159
mp 12809 13172 13230
mp 12750 13231 3159
refl 12373
law 13233
subst 12744 12372 3746 13232 13234
subst 12376 12377 5050 12743 13235
* 1 11192
+ 6091 13237
= 1 12375
+ 1 5235
* 17 13240
+ 5 830
* 112 13242
= 13243 1
* 17 5235
+ 70 13245
* 112 830
+ 148 13247
= 13248 1
+ 6091 13245
+ 2812 13247
+ 2812 1
= 13251 13252
= 13247 1
* 6091 584
* 2812 1
* 5 328
= 13256 13257
spec 85 17 5365
spec 13258 584 13259
* 70 584
* 148 591
= 13262 5255
spec 12676 1 12677
refl 13261
law 13265
subst 13263 70 6091 13264 13266
= 1 13262
spec 12686 1 12687
spec 12668 584 13269
subst 13268 13261 13245 13270 13266
subst 13254 13261 13255 13267 13271
subst 13254 13255 13237 13260 13272
refl 13250
law 13274
subst 13253 13245 13237 13273 13275
+ 1 13247
= 13248 13277
refl 13246
law 13279
subst 13278 70 6091 13264 13280
subst 13249 13250 13238 13276 13281
* 112 8
+ 148 328
= 13283 13284
* 127 8
+ 3855 4489
= 13286 13287
all 13288
spec 74 17 3159
spec 13289 1 13290
spec 13285 5235 13291
subst 13244 13246 13238 13282 13292
= 12374 1
* 1 13204
+ 51 591
* 5 13296
= 13297 1
+ 52 5235
+ 2844 830
+ 1 830
= 13300 13301
spec 53 1 3159
refl 13299
law 13304
subst 13302 52 1 13303 13305
* 5 231
+ 2844 59
= 13307 13308
spec 74 1 3159
spec 73 51 13310
spec 13309 584 13311
subst 13298 13299 13240 13306 13312
= 12374 59
refl 12372
law 13315
subst 13314 861 13204 13225 13316
subst 13294 13295 13240 13313 13317
subst 12744 12372 13240 13318 13234
subst 12376 13241 13238 13293 13319
subst 13239 12373 13238 13320 13234
+ 17 11192
* 13322 1
+ 112 11273
* 13324 5
= 13325 1
* 11192 1
+ 70 13327
* 11273 5
+ 148 13329
= 13330 1
+ 6091 13327
+ 2812 13329
= 13333 13252
= 13329 1
* 584 1
* 17 13336
* 112 3879
= 13338 328
spec 11195 1 11196
refl 13337
law 13341
subst 13339 13336 5235 13340 13342
* 11273 1
* 112 11194
= 13344 13345
spec 12686 584 12687
spec 13346 1 13347
subst 13335 13337 13245 13343 13348
subst 13335 13245 13237 13273 13349
refl 13332
law 13351
subst 13334 13327 13237 13350 13352
+ 1 13329
= 13330 13354
refl 13328
law 13356
subst 13355 70 6091 13264 13357
subst 13331 13332 13238 13353 13358
* 13324 1
+ 328 13344
= 13360 13361
* 5514 1
+ 4489 59
= 13363 13364
all 13365
spec 80 17 3159
spec 13366 11192 13367
spec 13362 1 13368
subst 13326 13328 13238 13359 13369
= 12370 64
= 12369 1
* 13204 17
* 13296 112
= 13374 1
+ 3750 11062
+ 3761 4704
= 13377 1
+ 17 11062
+ 112 4704
= 13380 113
refl 13379
law 13382
subst 13381 11062 11192 11197 13383
+ 1 4704
= 13377 13385
spec 56 17 3159
refl 13376
law 13388
subst 13386 3750 17 13387 13389
subst 13378 13379 13322 13384 13390
* 13296 1
+ 55 11194
= 13392 13393
spec 6086 584 6087
spec 13394 17 13395
subst 13375 13376 13322 13391 13396
= 12369 2749
refl 6138
law 13399
subst 13398 861 13204 13225 13400
subst 13372 13373 13322 13397 13401
refl 12368
law 13403
subst 13371 6138 13322 13402 13404
subst 12371 13323 13238 13370 13405
subst 12371 13238 12373 13321 13406
subst 12371 12373 5050 13236 13407
= 169 10083
imp 13409 89
all 13410
imp 13411 89
imp 13412 924
all 13413
all 13414
* 1143 274
s 13416
+ 13417 1
s 2604
* 13419 5
s 13420
= 13418 13421
imp 13422 89
all 13423
imp 13424 89
* 1 13421
+ 13426 13416
= 17 13427
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
imp 13425 13432
imp 13433 89
imp 13434 89
imp 13415 13435
imp 13436 89
imp 13437 89
imp 254 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
* 1611 584
s 13447
+ 13448 1
= 13449 10047
imp 13450 89
all 13451
imp 13452 89
+ 10052 13447
= 17 13454
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
imp 13453 13459
imp 13460 89
imp 13461 89
imp 10044 13462
imp 13463 89
imp 13464 89
imp 254 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
* 12369 1
= 584 13474
imp 10145 13475
imp 13473 13476
imp 10485 13477
= 795 59
imp 13479 89
imp 10713 13480
imp 13481 89
imp 13482 89
imp 10606 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 10267 10268
imp 10194 13492
imp 13491 13493
all 13494
= 10812 2615
imp 13496 89
all 13497
imp 13498 89
imp 13499 191
+ 2615 1
= 13501 1219
imp 13502 89
all 13503
imp 13504 89
+ 10215 112
= 13506 6694
+ 7563 51
= 169 13508
imp 13509 89
all 13510
imp 13511 89
imp 13512 924
all 13513
all 13514
s 10413
* 13516 5
s 13517
= 634 13518
imp 13519 89
all 13520
imp 13521 89
* 1 13518
+ 13523 127
= 17 13524
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
imp 13522 13529
imp 13530 89
imp 13531 89
imp 13515 13532
imp 13533 89
imp 13534 89
imp 254 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 13543 1718
imp 13544 89
imp 13545 89
imp 10857 13546
imp 13547 89
imp 13548 89
imp 13507 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 13505 13563
imp 13564 89
imp 13500 13565
imp 13566 89
imp 13567 2236
imp 13568 89
imp 13569 89
imp 10121 13570
imp 13571 89
imp 13572 89
all 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 10472 2192
imp 2643 13579
imp 13578 13580
all 13581
all 13582
spec 12647 2593 12648
spec 13583 274 13584
spec 13495 6138 13585
spec 13478 1 13586
mp 10280 13587 3159
imp 583 924
all 13589
all 13590
= 13449 2863
imp 13592 89
all 13593
imp 13594 89
+ 2868 13447
= 17 13596
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
imp 13595 13601
imp 13602 89
imp 13603 89
imp 13591 13604
imp 13605 89
imp 13606 89
imp 254 13607
imp 13608 89
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
subst 13211 2593 13204 13210 13223
subst 13206 13204 2593 13616 13225
imp 1610 3628
imp 13618 89
imp 13619 89
imp 254 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
* 1611 112
s 13629
+ 13630 1
= 13631 1689
imp 13632 89
all 13633
imp 13634 89
+ 1694 13629
= 17 13636
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
imp 13635 13641
imp 13642 89
imp 13643 89
imp 1686 13644
imp 13645 89
imp 13646 89
imp 254 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 13628 13655
spec 984 584 3159
spec 13656 17 13657
mp 1170 13658 3159
subst 13615 861 2593 13617 13659
mp 13446 13588 13660
mp 12331 13661 3159
subst 12367 12368 5050 13408 13662
mp 12366 3159 13663
intro 13664
gen 13665
mp 12333 12365 13666
intro 13667
dne 13668
mp 12294 3159 13669
intro 13670
gen 13671
mp 12261 12293 13672
intro 13673
dne 13674
mp 12259 3159 13675
intro 13676
gen 13677
mp 12257 12258 13678
intro 13679
dne 13680
intro 13681
intro 13682
intro 13683
gen 13684
gen 13685
gen 13686
gen 13687
gen 13688
mp 2703 12244 13689
intro 13690
imp 1560 89
* 17 373
+ 2546 13693
+ 70 13693
= 13694 13695
* 17 633
+ 13697 1
= 13698 5758
= 13697 148
imp 13699 13700
* 112 635
+ 13702 1
= 13703 8
= 13702 5
imp 13704 13705
all 13706
spec 40 2546 3159
spec 13707 70 13708
spec 13701 13693 13709
* 112 633
+ 13697 13711
= 13712 1
* 18 373
* 7769 633
= 13715 1
* 193 112
+ 148 13711
= 13717 13718
= 1 5514
mp 2537 3159 3159
intro 13721
intro 13722
mp 2544 3159 13723
intro 13724
dne 13725
imp 3202 89
imp 13727 6868
spec 1416 127 3159
spec 13728 112 13729
mp 13692 13730 3159
mp 1566 13726 13731
refl 113
law 13733
subst 13720 113 127 13732 13734
subst 7776 127 113 13735 7778
s 5514
* 13737 112
= 13738 1
+ 17 10007
+ 6091 13740
= 1 13718
= 13718 1
+ 6091 13693
+ 2812 13711
= 13745 13252
= 13711 1
* 17 5436
* 112 5490
= 13749 1
* 17 51
+ 13751 10007
+ 8108 11049
+ 1 11049
= 13753 13754
spec 53 17 3159
refl 13752
law 13757
subst 13755 13751 17 13756 13758
* 112 231
+ 8108 328
= 13760 13761
spec 13289 51 13290
spec 13762 112 13763
subst 13750 13752 13740 13759 13764
= 13711 328
refl 13693
law 13767
subst 13766 373 5436 6114 13768
subst 13747 13748 13740 13765 13769
refl 13744
law 13771
subst 13746 13693 13740 13770 13772
+ 1 13711
= 13718 13774
refl 13695
law 13776
subst 13775 70 6091 13264 13777
subst 13743 13744 13741 13773 13778
subst 13742 13695 13741 13779 13777
+ 51 5462
* 13781 17
+ 5 127
+ 51 13783
* 13784 112
= 13785 1
+ 6091 10007
+ 17 13787
+ 112 13252
+ 2812 113
= 13789 13790
spec 5498 6091 5499
spec 13791 10007 13792
* 5462 17
+ 3750 13794
* 13783 112
+ 3761 13796
= 13797 1
+ 17 13794
+ 112 13796
= 13800 113
= 13796 1
+ 6091 421
+ 2812 5050
= 13804 13252
spec 5370 17 5371
refl 13803
law 13807
subst 13805 421 10007 13806 13808
* 13783 1
+ 59 4489
= 13810 13811
spec 80 1 3159
spec 79 112 13813
spec 13812 17 13814
subst 13802 13803 13787 13809 13815
refl 13799
law 13817
subst 13801 13794 13787 13816 13818
+ 1 13796
= 13797 13820
refl 13795
law 13822
subst 13821 3750 17 13387 13823
subst 13798 13799 13788 13819 13824
* 13784 1
+ 55 13810
= 13826 13827
spec 6086 5462 6087
spec 13828 17 13829
subst 13786 13795 13788 13825 13830
subst 13786 13788 13741 13793 13831
= 13738 2749
s 113
= 13737 1
+ 5462 51
+ 13783 51
= 13837 1
+ 1 5436
+ 5 231
+ 51 8
= 13840 13841
spec 34 1 3159
spec 33 51 13843
spec 13842 112 13844
+ 1 5466
+ 5 5502
= 13847 8
refl 13846
law 13849
subst 13848 5466 5436 6097 13850
+ 13783 1
= 13852 5496
spec 23 1 3159
spec 22 112 13854
spec 13853 51 13855
subst 13838 13846 13839 13851 13856
subst 13838 13839 13781 13845 13857
s 5462
= 1 13837
+ 5462 0
s 13861
+ 13783 0
s 13863
= 13864 193
add0 5462
law 13866
refl 13862
law 13868
subst 13865 13861 5462 13867 13869
addS 5462 0
law 13871
subst 13838 13862 13859 13870 13872
refl 13836
law 13874
subst 13860 13836 13859 13873 13875
= 13737 193
spec 6095 1 6096
refl 13834
law 13879
subst 13877 113 5462 13878 13880
subst 13835 13859 13836 13876 13881
subst 13835 13836 13781 13858 13882
* 13834 17
refl 13884
law 13885
subst 13833 13834 13781 13883 13886
subst 13739 13782 13741 13832 13887
subst 13739 13741 13695 13780 13888
subst 13719 113 127 13736 13889
= 1 5852
= 18 0
imp 1748 13892
+ 584 274
* 59 13894
= 13895 17
imp 13896 89
imp 1099 13897
imp 13898 89
imp 13899 89
imp 1714 13900
imp 13901 89
imp 13902 89
imp 1785 13903
imp 13904 89
imp 13905 89
imp 1750 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
all 13918
imp 13919 89
imp 639 13920
imp 13921 89
imp 13893 13922
imp 13923 89
* 1 633
= 5852 13925
imp 8843 13926
imp 9440 13927
* 1 635
= 1073 13929
imp 8901 13930
imp 9047 13931
all 13932
= 1039 2472
imp 6788 13934
imp 9172 13935
all 13936
all 13937
spec 2478 127 3159
spec 13938 112 13939
spec 13933 17 13940
spec 13928 18 13941
mp 2511 13942 3159
= 113 0
imp 8767 13944
+ 591 127
* 59 13946
= 13947 17
imp 13948 89
imp 1099 13949
imp 13950 89
imp 13951 89
imp 7198 13952
imp 13953 89
imp 13954 89
imp 8797 13955
imp 13956 89
imp 13957 89
imp 8773 13958
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 8772 13972
imp 13973 89
imp 13945 13974
imp 13975 89
imp 8991 13976
imp 9440 13977
spec 9106 17 9231
spec 13978 5 13979
mp 2511 13980 3159
mp 2536 13981 3159
mp 13924 13943 13982
refl 5842
law 13984
subst 13891 5842 13714 13983 13985
subst 13716 5842 13695 13890 13986
+ 2812 13740
+ 5 13988
= 1 13715
* 12203 5436
+ 17 112
* 13992 5490
= 13993 1
+ 6059 13740
+ 17 5917
+ 13996 1
+ 17 5918
= 13997 13998
+ 112 8
= 159 14000
all 14001
spec 23 5 3159
spec 14002 2812 14003
spec 13999 13740 14004
* 5 5436
+ 14006 13748
* 17 5490
+ 14008 13749
= 14009 1
+ 6059 13748
+ 13996 13749
= 14012 13997
refl 14011
law 14014
subst 14013 13748 13740 13765 14015
+ 1 13749
= 14009 14017
= 14008 1
+ 2844 2812
+ 13751 5917
= 14021 5919
refl 14020
law 14023
subst 14022 2844 5 5143 14024
* 17 231
+ 13751 70
= 14026 14027
all 13285
spec 74 5 3159
spec 14029 51 14030
spec 14028 112 14031
subst 14019 14020 6059 14025 14032
refl 14007
law 14034
subst 14018 14006 6059 14033 14035
subst 14010 14011 13995 14016 14036
* 13992 1
+ 70 328
= 14038 14039
* 135 1
+ 328 59
= 14041 14042
all 14043
spec 80 5 3159
spec 14044 17 14045
spec 14040 5436 14046
subst 13994 14007 13995 14037 14047
subst 13994 13995 13989 14005 14048
* 12203 373
* 13992 633
= 14051 14038
refl 14050
law 14053
subst 14052 373 5436 6114 14054
= 13715 13925
spec 5463 5 5464
refl 13714
law 14058
subst 14056 18 12203 14057 14059
subst 13716 14050 13991 14055 14060
subst 13716 13991 13989 14049 14061
subst 13990 13714 13989 14062 14059
+ 6059 13693
+ 13996 13711
= 14065 13997
refl 14064
law 14067
subst 14066 13693 13740 13770 14068
= 13712 13774
= 13697 1
= 13697 70
refl 2546
law 14073
subst 14072 373 5436 6114 14074
subst 14071 14006 6059 14033 14075
refl 13694
law 14077
subst 14070 2546 6059 14076 14078
subst 13713 14064 13995 14069 14079
subst 13713 13995 13989 14005 14080
subst 13713 13989 13714 14063 14081
subst 13713 13714 13695 13987 14082
mp 13696 13710 14083
mp 2547 3159 14084
intro 14085
= 13697 64
imp 2340 191
imp 2260 14088
= 1197 17
imp 14090 89
all 14091
imp 14092 89
imp 14093 191
= 25 591
imp 14095 89
all 14096
imp 14097 89
= 1133 994
imp 1247 1835
imp 14100 89
imp 14101 89
imp 14099 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
all 14114
imp 14115 89
imp 14098 14116
imp 14117 89
imp 14094 14118
imp 14119 89
imp 14120 191
imp 14093 14121
all 14122
spec 1860 127 3159
spec 14123 112 14124
spec 14089 17 14125
mp 1560 14126 3159
mp 2511 14127 3159
subst 8184 17 0 14128 8568
* 0 5
= 13925 14130
imp 8991 191
imp 8964 14132
spec 14123 373 14124
spec 14133 5 14134
= 128 633
imp 14136 89
all 14137
imp 14138 89
imp 3212 3202
imp 2260 14140
= 1197 5
imp 14142 89
all 14143
imp 14144 89
imp 108 14145
imp 14093 14146
all 14147
spec 125 633 3159
spec 14148 112 14149
spec 14141 373 14150
mp 1560 14151 3159
spec 102 112 3159
mp 14139 14152 14153
mp 1672 14135 14154
mp 2536 14155 3159
subst 5351 5 0 14156 5353
* 0 633
= 14158 1
= 1 14130
spec 49 1 3159
refl 48
law 14162
subst 14160 48 0 14161 14163
* 0 5436
spec 49 5436 3159
= 14158 48
* 0 373
refl 14168
law 14169
subst 14167 373 5436 6114 14170
subst 14159 14165 0 14166 14171
subst 14159 0 48 14164 14172
subst 14131 0 5 14157 14173
subst 14087 0 17 14129 14174
mp 2547 3159 14175
intro 14176
mp 13692 14086 14177
intro 14178
dne 14179
intro 14180
intro 14181
intro 14182
gen 14183
gen 14184
gen 14185
gen 14186
gen 14187
mp 2555 13691 14188
intro 14189
imp 1865 89
imp 3192 89
= 8 274
imp 14193 89
all 14194
imp 14195 89
imp 14192 14196
spec 1416 112 3159
spec 14197 17 14198
mp 14191 14199 3159
= 5842 2546
imp 1001 4577
imp 14202 89
imp 14203 89
imp 254 14204
imp 14205 89
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
all 14210
imp 14211 89
imp 14212 89
all 14213
spec 988 127 3159
= 5852 13697
* 861 127
= 14217 13702
imp 1099 89
all 14219
spec 988 17 3159
* 1038 274
* 127 861
= 14222 14223
= 69 193
imp 14225 89
all 14226
= 59 0
imp 14228 89
spec 198 59 3159
= 0 59
spec 4441 59 4442
= 231 148
imp 14233 89
all 14234
imp 14235 89
imp 235 14236
imp 565 14237
spec 326 5 3159
spec 14238 1 14239
imp 13628 235
spec 1826 584 3159
spec 14241 5 14242
mp 1920 14243 3159
mp 319 14240 14244
imp 12255 235
spec 1826 112 3159
spec 14246 1 14247
mp 1099 14248 3159
mp 235 14245 14249
mp 323 14232 14250
subst 5122 59 0 3159 5146
mp 14231 14251 14252
intro 14253
mp 14229 14230 14254
* 1003 584
* 274 1038
= 14256 14257
* 14256 193
* 14257 193
= 14259 14260
* 1143 591
* 14262 193
* 584 1003
* 14264 193
= 14263 14265
= 14262 14264
imp 14266 14267
* 1611 762
* 14269 193
= 14270 221
= 14269 5
imp 14271 14272
all 14273
spec 229 14256 3159
spec 14274 14257 14275
spec 14268 1 14276
* 14262 1
* 14264 1
= 14278 14279
* 14262 421
= 14281 1
* 69 584
* 1003 14283
* 14257 69
* 421 591
* 1143 14286
= 14287 1
* 1003 112
* 1143 127
= 14290 1
* 6147 5
* 14292 274
* 14289 17
* 14294 584
= 14295 1
* 5 3713
* 274 591
* 17 14298
* 5 14299
+ 14297 14300
* 14264 421
= 1 14302
= 14302 1
+ 274 14298
* 14305 9997
* 584 762
+ 584 14307
* 14308 10007
= 14309 1
* 274 9997
* 14298 9997
+ 14311 14312
* 584 10007
* 14307 10007
+ 14314 14315
= 14316 1
+ 14297 14312
* 17 3723
+ 14319 14315
+ 14319 1
= 14320 14321
= 14315 1
* 17 591
* 5 14324
* 274 14325
* 17 4279
* 584 14327
= 14328 1
* 274 14324
* 5 14330
* 584 4279
* 17 14332
= 14333 70
= 14332 1
* 3713 591
* 3723 1
* 112 13336
= 14337 14338
spec 12686 274 12687
spec 14339 591 14340
* 3819 591
* 3829 762
* 1 762
= 14343 14344
= 13336 5235
spec 66 274 3159
spec 14346 17 14347
refl 14342
law 14349
subst 14345 3819 3713 14348 14350
= 1 14343
* 3829 1
* 584 328
= 14353 14354
* 3879 1
* 591 59
= 14356 14357
all 14358
spec 86 274 3159
spec 14359 17 14360
spec 14355 591 14361
subst 14352 14342 14330 14362 14350
subst 14335 14342 14336 14351 14363
subst 14335 14336 14299 14341 14364
refl 14331
law 14366
subst 14334 14330 14299 14365 14367
* 275 14324
= 13327 13337
spec 12669 274 12670
spec 14370 14324 14371
* 5380 14324
* 11062 4279
* 1 4279
= 14374 14375
spec 14346 5 14347
refl 14373
law 14378
subst 14376 5380 275 14377 14379
= 1 14374
* 11062 1
* 584 70
= 14382 14383
spec 14359 5 14360
spec 14384 14324 14385
subst 14381 14373 14326 14386 14379
subst 14329 14373 14369 14380 14387
subst 14329 14369 14331 14372 14388
subst 14329 14331 14300 14368 14389
* 591 9997
* 274 14391
* 762 10007
* 584 14393
= 14394 13336
= 14393 1
* 591 17
* 5 14397
* 17 4759
= 14399 70
* 762 1
= 14401 14344
spec 66 591 3159
spec 14402 17 14403
refl 14398
law 14405
subst 14400 14397 14324 14404 14406
* 830 17
* 17 762
* 14409 1
* 17 14401
= 14410 14411
spec 12669 591 12670
spec 14412 17 14413
* 3879 17
* 762 17
* 14416 112
= 14417 2749
spec 14402 5 14403
refl 14415
law 14420
subst 14418 3879 830 14419 14421
= 1 14417
* 14416 1
* 762 70
= 14424 14425
* 11081 1
* 795 59
= 14427 14428
all 14429
spec 86 591 3159
spec 14430 5 14431
spec 14426 17 14432
subst 14423 14415 14391 14433 14421
subst 14396 14415 14408 14422 14434
subst 14396 14408 14398 14414 14435
subst 14396 14398 14325 14407 14436
refl 14392
law 14438
subst 14395 14391 14325 14437 14439
* 14307 1
* 584 14401
= 14441 14442
spec 14359 591 14360
spec 14443 9997 14444
subst 14323 14392 14326 14440 14445
subst 14323 14326 14300 14390 14446
refl 14318
law 14448
subst 14322 14312 14300 14447 14449
+ 1 14315
= 14316 14451
= 14314 1
* 5 3819
* 17 3829
= 14455 70
refl 14454
law 14457
subst 14456 3819 3713 14348 14458
* 275 17
spec 14370 17 14371
* 5380 17
* 11062 112
= 14463 2749
refl 14462
law 14465
subst 14464 5380 275 14377 14466
= 1 14463
spec 14384 17 14385
subst 14468 14462 14311 14469 14466
subst 14453 14462 14460 14467 14470
subst 14453 14460 14454 14461 14471
subst 14453 14454 14297 14459 14472
refl 14313
law 14474
subst 14452 14311 14297 14473 14475
subst 14317 14318 14301 14450 14476
* 14308 1
+ 13336 14441
= 14478 14479
* 10486 1
+ 11194 59
= 14481 14482
all 14483
spec 80 274 3159
spec 14484 14298 14485
spec 14480 9997 14486
subst 14310 14313 14301 14477 14487
* 14305 69
* 14308 421
= 14490 14478
refl 14489
law 14492
subst 14491 69 9997 12678 14493
* 1 421
= 14302 14495
= 14264 1
* 274 13296
+ 51 762
* 584 14499
= 14500 1
* 274 51
+ 14502 14298
* 584 51
+ 14504 14307
+ 1 14307
= 14505 14506
spec 53 274 3159
refl 14503
law 14509
subst 14507 14502 274 14508 14510
* 584 231
+ 14504 13336
= 14512 14513
* 591 8
+ 3879 11194
= 14515 14516
all 14517
spec 74 274 3159
spec 14518 51 14519
spec 14514 591 14520
subst 14501 14503 14305 14511 14521
= 14264 13336
= 1003 1
+ 1 762
= 9494 14525
spec 15 591 3159
spec 14526 51 14527
= 1 2564
= 2564 1
s 5085
= 14531 193
add0 591
law 14533
refl 13212
law 14535
subst 14532 5042 591 14534 14536
addS 591 0
law 14538
subst 14530 13212 1038 14537 14539
refl 12295
law 14541
subst 14529 12295 1038 14540 14542
subst 14524 12295 13296 14528 14543
refl 14257
law 14545
subst 14523 1038 13296 14544 14546
subst 14497 14498 14305 14522 14547
refl 14285
law 14549
subst 14496 14257 14305 14548 14550
subst 14304 14489 14306 14494 14551
subst 14304 14306 14301 14488 14552
subst 14303 14285 14301 14553 14550
+ 9997 14325
* 14555 274
+ 10007 14327
* 14557 584
= 14558 1
* 9997 274
* 14325 274
+ 14560 14561
* 10007 584
* 14327 584
+ 14563 14564
= 14565 1
+ 14297 14561
+ 14319 14564
= 14568 14321
= 14564 1
* 14324 274
* 5 14571
* 4279 584
* 17 14573
= 14574 70
= 14573 1
* 17 6030
* 762 584
* 112 14578
= 14579 328
spec 14402 274 14403
refl 14577
law 14582
subst 14580 6030 14298 14581 14583
* 4279 1
* 112 14401
= 14585 14586
spec 12686 591 12687
spec 14587 274 14588
subst 14576 14577 14299 14584 14589
refl 14572
law 14591
subst 14575 14571 14299 14590 14592
* 14327 1
* 17 14585
= 14594 14595
spec 12669 14324 12670
spec 14596 274 14597
subst 14570 14572 14300 14593 14598
refl 14567
law 14600
subst 14569 14561 14300 14599 14601
+ 1 14564
= 14565 14603
spec 12665 274 12671
refl 14562
law 14606
subst 14604 14560 14297 14605 14607
subst 14566 14567 14301 14602 14608
* 14557 1
+ 12663 14594
= 14610 14611
+ 11049 5
* 14613 1
* 11049 1
+ 14615 59
= 14614 14616
all 14617
spec 80 9997 3159
spec 14618 14325 14619
spec 14612 274 14620
subst 14559 14562 14301 14609 14621
= 14295 5235
= 14294 1
+ 17 14324
* 14625 5
+ 112 4279
* 14627 17
= 14628 1
* 14324 5
+ 69 14630
* 4279 17
+ 421 14632
= 14633 1
+ 9997 14630
+ 10007 14632
= 14636 10012
= 14632 1
* 17 830
* 112 14409
= 14640 1
* 9997 591
spec 12665 591 12671
* 69 591
* 421 762
= 14645 14344
refl 14644
law 14647
subst 14646 69 9997 12678 14648
= 1 14645
spec 12685 591 12688
subst 14650 14644 14639 14651 14648
subst 14641 14644 14642 14649 14652
subst 14641 14642 14325 14643 14653
* 17 3879
* 112 14416
= 14656 328
refl 14655
law 14658
subst 14657 3879 830 14419 14659
spec 14587 5 14588
subst 14638 14655 14639 14660 14661
subst 14638 14639 14325 14654 14662
refl 14635
law 14664
subst 14637 14630 14325 14663 14665
+ 1 14632
= 14633 14667
refl 14631
law 14669
subst 14668 69 9997 12678 14670
subst 14634 14635 14555 14666 14671
* 14627 1
+ 328 14585
= 14673 14674
spec 13366 14324 13367
spec 14675 5 14676
subst 14629 14631 14555 14672 14677
= 14294 6091
= 14289 1
* 13296 17
* 14499 112
= 14682 1
+ 3750 14397
+ 3761 4759
= 14685 1
+ 17 14397
+ 112 4759
= 14688 113
refl 14687
law 14690
subst 14689 14397 14324 14404 14691
+ 1 4759
= 14685 14693
refl 14684
law 14695
subst 14694 3750 17 13387 14696
subst 14686 14687 14625 14692 14697
* 14499 1
+ 55 14401
= 14699 14700
spec 6086 591 6087
spec 14701 17 14702
subst 14683 14684 14625 14698 14703
= 14289 2749
refl 6147
law 14706
subst 14705 1038 13296 14544 14707
subst 14680 14681 14625 14704 14708
refl 14292
law 14710
subst 14679 6147 14625 14709 14711
subst 14624 14626 14555 14678 14712
refl 14293
law 14714
subst 14623 14292 14555 14713 14715
subst 14296 14556 14301 14622 14716
subst 14296 14301 14285 14554 14717
= 1 14295
* 1611 274
s 14720
+ 14721 1
= 14722 1689
imp 14723 89
all 14724
imp 14725 89
+ 1694 14720
= 17 14727
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
imp 14726 14732
imp 14733 89
imp 14734 89
imp 1686 14735
imp 14736 89
imp 14737 89
imp 254 14738
imp 14739 89
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
* 1576 584
s 14747
+ 14748 1
= 14749 1760
imp 14750 89
all 14751
imp 14752 89
+ 1765 14747
= 17 14754
imp 14755 89
all 14756
imp 14757 89
imp 14758 89
imp 14753 14759
imp 14760 89
imp 14761 89
imp 1757 14762
imp 14763 89
imp 14764 89
imp 254 14765
imp 14766 89
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
+ 1038 127
= 14774 1003
= 6791 1003
imp 14776 89
all 14777
imp 14778 89
imp 14779 6906
= 9107 1143
imp 14781 89
all 14782
imp 14783 89
= 12844 1257
imp 12869 6954
imp 14786 89
imp 14787 89
imp 6838 14788
imp 14789 89
imp 14790 89
imp 14785 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
imp 14784 14805
imp 14806 89
imp 14780 14807
imp 14808 89
= 7229 1143
imp 14810 89
all 14811
imp 14812 89
imp 14813 6985
= 9488 1611
imp 14815 89
all 14816
imp 14817 89
= 12937 1220
imp 12962 7033
imp 14820 89
imp 14821 89
imp 7273 14822
imp 14823 89
imp 14824 89
imp 14819 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 14818 14839
imp 14840 89
imp 14814 14841
imp 14842 89
+ 1003 274
= 14844 1143
* 1257 591
s 14846
+ 14847 1
= 14848 7393
imp 14849 89
all 14850
imp 14851 89
+ 7398 14846
= 17 14853
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
imp 14852 14858
imp 14859 89
imp 14860 89
imp 7391 14861
imp 14862 89
imp 14863 89
imp 254 14864
imp 14865 89
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
all 14870
imp 14871 89
* 14289 1
* 14873 584
= 14874 14290
imp 14212 14875
imp 14773 14876
imp 14872 14877
imp 14845 14878
imp 14843 14879
= 7443 1611
imp 14881 89
all 14882
imp 14883 89
imp 14884 7129
= 9597 1576
imp 14886 89
all 14887
imp 14888 89
= 13032 6703
imp 13057 7204
imp 14891 89
imp 14892 89
imp 7487 14893
imp 14894 89
imp 14895 89
imp 14890 14896
imp 14897 89
imp 14898 89
all 14899
imp 14900 89
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
imp 14907 89
all 14908
imp 14909 89
imp 14889 14910
imp 14911 89
imp 14885 14912
imp 14913 89
+ 1143 584
= 14915 1611
* 1220 762
s 14917
+ 14918 1
= 14919 6634
imp 14920 89
all 14921
imp 14922 89
+ 6639 14917
= 17 14924
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
imp 14923 14929
imp 14930 89
imp 14931 89
imp 6631 14932
imp 14933 89
imp 14934 89
imp 254 14935
imp 14936 89
imp 14937 89
all 14938
imp 14939 89
imp 14940 89
all 14941
imp 14942 89
imp 1142 3582
imp 14944 89
imp 14945 89
imp 254 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
= 3267 14720
imp 14954 14955
imp 7418 14956
imp 14943 14957
imp 14916 14958
imp 14914 14959
all 14960
= 7622 1576
imp 14962 89
all 14963
imp 14964 89
= 762 0
imp 14965 14966
= 10366 1257
imp 14968 89
all 14969
imp 14970 89
+ 6703 112
= 14972 6624
= 634 7462
imp 14974 89
all 14975
imp 14976 89
+ 7467 127
= 17 14978
imp 14979 89
all 14980
imp 14981 89
imp 14982 89
imp 14977 14983
imp 14984 89
imp 14985 89
imp 7460 14986
imp 14987 89
imp 14988 89
imp 254 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
* 59 1256
= 14998 17
imp 14999 89
imp 1099 15000
imp 15001 89
imp 15002 89
imp 14997 15003
imp 15004 89
imp 15005 89
imp 7666 15006
imp 15007 89
imp 15008 89
imp 14973 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 14971 15023
imp 15024 89
imp 14967 15025
imp 15026 89
+ 1611 591
= 15028 1576
imp 13628 1286
imp 12785 15030
imp 6731 15031
imp 15029 15032
imp 15027 15033
all 15034
all 15035
+ 6632 1
= 15037 1257
imp 15038 89
all 15039
imp 15040 89
= 795 0
imp 15041 15042
= 10607 1220
imp 15044 89
all 15045
imp 15046 89
+ 6624 112
= 15048 6695
s 10823
= 169 15050
imp 15051 89
all 15052
imp 15053 89
imp 15054 924
all 15055
all 15056
* 7349 5
s 15058
= 1002 15059
imp 15060 89
all 15061
imp 15062 89
* 1 15059
+ 15064 274
= 17 15065
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
imp 15063 15070
imp 15071 89
imp 15072 89
imp 15057 15073
imp 15074 89
imp 15075 89
imp 254 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
= 634 7641
imp 15085 89
all 15086
imp 15087 89
+ 7646 127
= 17 15089
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
imp 15088 15094
imp 15095 89
imp 15096 89
imp 7639 15097
imp 15098 89
imp 15099 89
imp 254 15100
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
* 59 1219
= 15109 17
imp 15110 89
imp 1099 15111
imp 15112 89
imp 15113 89
imp 15108 15114
imp 15115 89
imp 15116 89
imp 15084 15117
imp 15118 89
imp 15119 89
imp 15049 15120
imp 15121 89
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
all 15132
imp 15133 89
imp 15047 15134
imp 15135 89
imp 15043 15136
imp 15137 89
imp 1099 6950
imp 12869 15139
imp 6838 15140
imp 14785 15141
imp 15138 15142
all 15143
all 15144
all 15145
+ 6704 1
= 15147 1220
imp 15148 89
all 15149
imp 15150 89
imp 15151 1202
= 10812 6703
imp 15153 89
all 15154
imp 15155 89
+ 6695 112
= 15157 6803
s 12544
= 169 15159
imp 15160 89
all 15161
imp 15162 89
imp 15163 924
all 15164
all 15165
* 7565 5
s 15167
= 1002 15168
imp 15169 89
all 15170
imp 15171 89
* 1 15168
+ 15173 274
= 17 15174
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
imp 15172 15179
imp 15180 89
imp 15181 89
imp 15166 15182
imp 15183 89
imp 15184 89
imp 254 15185
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
= 634 15059
imp 15194 89
all 15195
imp 15196 89
+ 15064 127
= 17 15198
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
imp 15197 15203
imp 15204 89
imp 15205 89
imp 15057 15206
imp 15207 89
imp 15208 89
imp 254 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
imp 15214 89
all 15215
imp 15216 89
imp 15217 1290
imp 15218 89
imp 15219 89
imp 15193 15220
imp 15221 89
imp 15222 89
imp 15158 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
all 15229
imp 15230 89
imp 15231 89
all 15232
imp 15233 89
imp 15234 89
all 15235
imp 15236 89
imp 15156 15237
imp 15238 89
imp 15152 15239
imp 15240 89
imp 12962 1543
imp 7273 15242
imp 14819 15243
imp 15241 15244
all 15245
all 15246
all 15247
all 15248
+ 6811 1
= 15250 584
imp 15251 89
all 15252
imp 15253 89
imp 15254 1202
= 1204 6624
imp 15256 89
all 15257
imp 15258 89
= 1209 7138
v n23
s 15261
= 169 15262
imp 15263 89
all 15264
imp 15265 89
imp 15266 924
all 15267
all 15268
s 15050
* 15270 5
s 15271
= 1002 15272
imp 15273 89
all 15274
imp 15275 89
* 1 15272
+ 15277 274
= 17 15278
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
imp 15276 15283
imp 15284 89
imp 15285 89
imp 15269 15286
imp 15287 89
imp 15288 89
imp 254 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 15297 1293
imp 15298 89
imp 15299 89
imp 15260 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
imp 15259 15314
imp 15315 89
imp 15255 15316
imp 15317 89
= 1133 6703
imp 7487 1544
imp 15319 15320
imp 15318 15321
all 15322
all 15323
all 15324
all 15325
all 15326
spec 1553 1003 3159
spec 15327 1038 15328
spec 15249 274 15329
spec 15146 127 15330
spec 15036 14289 15331
spec 14961 6147 15332
spec 14880 5 15333
mp 14809 15334 3159
= 14844 1
s 13946
+ 762 274
s 15338
= 15339 193
refl 15337
law 15341
subst 15340 13946 762 3159 15342
+ 127 591
+ 51 15344
= 1 15339
= 15339 1
+ 15344 51
+ 274 762
+ 15349 51
= 15350 1
+ 127 13296
spec 5451 591 5457
+ 127 12295
+ 274 2564
= 15355 2262
refl 15354
law 15357
subst 15356 12295 13296 14528 15358
+ 15349 1
+ 274 9494
= 15360 15361
+ 7862 1
= 15363 5452
all 15364
spec 23 127 3159
spec 15365 591 15366
spec 15362 51 15367
subst 15351 15354 15352 15359 15368
subst 15351 15352 15345 15353 15369
s 15344
= 1 15350
+ 15344 0
s 15373
+ 15349 0
s 15375
= 15376 193
add0 15344
law 15378
refl 15374
law 15380
subst 15377 15373 15344 15379 15381
addS 15344 0
law 15383
subst 15351 15374 15371 15382 15384
refl 15348
law 15386
subst 15372 15348 15371 15385 15387
spec 14526 127 14527
subst 15340 13946 15344 15389 15342
subst 15347 15371 15348 15388 15390
subst 15347 15348 15345 15370 15391
subst 15346 15337 15345 15392 15342
+ 13296 127
+ 14499 274
= 15395 1
+ 51 13946
+ 51 15338
= 15398 231
refl 15397
law 15400
subst 15399 13946 15344 15389 15401
+ 14499 1
+ 51 9494
= 15403 15404
+ 3781 1
= 15406 13841
all 15407
spec 23 51 3159
spec 15408 591 15409
spec 15405 127 15410
subst 15396 15397 15345 15402 15411
= 14844 5442
refl 14774
law 15414
subst 15413 1038 13296 14544 15415
subst 15336 15394 15345 15412 15416
subst 15336 15345 15337 15393 15417
subst 15336 15337 1003 15343 15418
mp 14775 15335 15419
= 2256 1578
imp 15421 89
all 15422
imp 15423 89
+ 1583 584
= 17 15425
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
imp 15424 15430
imp 15431 89
imp 15432 89
imp 1575 15433
imp 15434 89
imp 15435 89
imp 254 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
imp 15441 89
all 15442
imp 15443 89
imp 1255 7956
imp 15445 89
imp 15446 89
imp 254 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
* 1257 112
s 15456
+ 15457 1
= 15458 7393
imp 15459 89
all 15460
imp 15461 89
+ 7398 15456
= 17 15463
imp 15464 89
all 15465
imp 15466 89
imp 15467 89
imp 15462 15468
imp 15469 89
imp 15470 89
imp 7391 15471
imp 15472 89
imp 15473 89
imp 254 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
all 15480
imp 15481 89
imp 15455 15482
spec 984 762 3159
spec 15483 112 15484
mp 15444 15485 3159
mp 14773 15420 15486
imp 1575 7927
imp 15488 89
imp 15489 89
imp 254 15490
imp 15491 89
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
* 1576 112
s 15499
+ 15500 1
= 15501 1760
imp 15502 89
all 15503
imp 15504 89
+ 1765 15499
= 17 15506
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
imp 15505 15511
imp 15512 89
imp 15513 89
imp 1757 15514
imp 15515 89
imp 15516 89
imp 254 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 15522 89
all 15523
imp 15524 89
imp 15498 15525
spec 984 591 3159
spec 15526 17 15527
mp 1896 15528 3159
mp 14746 15487 15529
mp 1065 15530 3159
subst 14719 14293 14289 15531 14715
subst 14291 14293 14285 14718 15532
* 1143 1
= 14287 15534
= 13946 762
imp 9492 6985
imp 9558 7033
imp 15538 89
imp 15539 89
imp 9534 15540
imp 15541 89
imp 15542 89
imp 9500 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
imp 15554 89
all 15555
imp 15556 89
imp 9498 15557
imp 15558 89
imp 15537 15559
imp 15560 89
imp 10294 7129
imp 10326 7204
imp 15563 89
imp 15564 89
imp 9641 15565
imp 15566 89
imp 15567 89
imp 10302 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 10300 15582
imp 15583 89
imp 15562 15584
imp 15585 89
= 15338 795
= 1197 1259
imp 15588 89
all 15589
imp 15590 89
+ 1264 591
= 17 15592
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
imp 15591 15597
imp 15598 89
imp 15599 89
imp 1255 15600
imp 15601 89
imp 15602 89
imp 254 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
* 328 591
= 15612 127
imp 14212 15613
imp 15444 15614
imp 15611 15615
imp 15587 15616
imp 15586 15617
imp 10500 14966
imp 10532 15003
imp 15620 89
imp 15621 89
imp 10412 15622
imp 15623 89
imp 15624 89
imp 10508 15625
imp 15626 89
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
imp 10506 15639
imp 15640 89
imp 15619 15641
imp 15642 89
+ 795 584
= 15644 994
= 9107 1222
imp 15646 89
all 15647
imp 15648 89
+ 1227 762
= 17 15650
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
imp 15649 15655
imp 15656 89
imp 15657 89
imp 1218 15658
imp 15659 89
imp 15660 89
imp 254 15661
imp 15662 89
imp 15663 89
all 15664
imp 15665 89
imp 15666 89
all 15667
imp 15668 89
= 1285 274
imp 14954 15670
imp 1284 15671
imp 15669 15672
imp 15645 15673
imp 15643 15674
all 15675
imp 10739 15042
imp 10771 15114
imp 15678 89
imp 15679 89
imp 10653 15680
imp 15681 89
imp 15682 89
imp 10747 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
all 15689
imp 15690 89
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
all 15695
imp 15696 89
imp 10745 15697
imp 15698 89
imp 15677 15699
imp 15700 89
+ 994 591
= 15702 1135
imp 13628 6950
imp 3405 15704
imp 9151 15705
imp 15703 15706
imp 15701 15707
all 15708
all 15709
= 994 0
imp 12460 15711
* 59 1248
= 15713 17
imp 15714 89
imp 1099 15715
imp 15716 89
imp 15717 89
imp 12492 15718
imp 15719 89
imp 15720 89
imp 10857 15721
imp 15722 89
imp 15723 89
imp 12468 15724
imp 15725 89
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
all 15736
imp 15737 89
imp 12466 15738
imp 15739 89
imp 15712 15740
imp 15741 89
imp 1099 7029
imp 9558 15743
imp 9534 15744
imp 9500 15745
imp 15742 15746
all 15747
all 15748
all 15749
= 12533 1219
imp 15751 89
all 15752
imp 15753 89
imp 15754 1202
+ 1219 1
= 15756 1248
imp 15757 89
all 15758
imp 15759 89
+ 6694 112
= 15761 6802
= 634 10832
imp 15763 89
all 15764
imp 15765 89
+ 10837 127
= 17 15767
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
imp 15766 15772
imp 15773 89
imp 15774 89
imp 10830 15775
imp 15776 89
imp 15777 89
imp 254 15778
imp 15779 89
imp 15780 89
all 15781
imp 15782 89
imp 15783 89
all 15784
imp 15785 89
imp 15786 1290
imp 15787 89
imp 15788 89
imp 12578 15789
imp 15790 89
imp 15791 89
imp 15762 15792
imp 15793 89
imp 15794 89
all 15795
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
all 15804
imp 15805 89
imp 15760 15806
imp 15807 89
imp 15755 15808
imp 15809 89
imp 10326 1543
imp 9641 15811
imp 10302 15812
imp 15810 15813
all 15814
all 15815
all 15816
all 15817
+ 6624 1
= 15819 584
imp 15820 89
all 15821
imp 15822 89
imp 15823 1202
= 1204 1211
imp 15825 89
all 15826
imp 15827 89
= 1209 7137
= 169 15261
imp 15830 89
all 15831
imp 15832 89
imp 15833 924
all 15834
all 15835
* 15050 5
s 15837
= 1002 15838
imp 15839 89
all 15840
imp 15841 89
* 1 15838
+ 15843 274
= 17 15844
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
imp 15842 15849
imp 15850 89
imp 15851 89
imp 15836 15852
imp 15853 89
imp 15854 89
imp 254 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
all 15861
imp 15862 89
imp 15863 1293
imp 15864 89
imp 15865 89
imp 15829 15866
imp 15867 89
imp 15868 89
all 15869
imp 15870 89
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
imp 15828 15880
imp 15881 89
imp 15824 15882
imp 15883 89
= 1133 1248
imp 10412 1544
imp 15885 15886
imp 15884 15887
all 15888
all 15889
all 15890
all 15891
all 15892
spec 1553 762 3159
spec 15893 591 15894
spec 15818 584 15895
spec 15750 127 15896
spec 15710 112 15897
spec 15676 17 15898
spec 15618 5 15899
mp 15561 15900 3159
mp 15536 15901 3159
mp 15444 15902 3159
mp 1896 15903 3159
mp 1065 15904 3159
refl 14284
law 15906
subst 15535 14283 112 15905 15907
subst 14288 14289 14285 15533 15908
* 5 11192
* 17 14307
* 5 15911
+ 15910 15912
= 1 14287
* 14499 15910
+ 51 795
* 17 11273
* 15916 15917
= 15918 1
* 51 15910
* 762 15910
+ 15920 15921
* 51 15917
* 795 15917
+ 15923 15924
= 15925 1
+ 15910 15921
+ 15917 15924
+ 15917 1
= 15928 15929
= 15924 1
* 762 11192
* 5 15932
* 795 11273
* 17 15934
= 15935 70
= 15934 1
* 17 14578
* 795 591
* 112 15939
= 15940 328
* 795 1
* 1 795
= 15942 15943
spec 66 762 3159
spec 15944 584 15945
refl 15938
law 15947
subst 15941 14578 14307 15946 15948
* 14409 584
* 4310 1
* 112 15942
= 15951 15952
spec 12686 762 12687
spec 15953 584 15954
* 14416 584
* 795 112
* 15957 591
= 15958 5255
spec 15944 17 15945
refl 15956
law 15961
subst 15959 14416 14409 15960 15962
= 1 15958
* 15957 1
* 795 328
= 15965 15966
* 994 5
* 15968 1
* 994 59
= 15969 15970
all 15971
spec 86 762 3159
spec 15972 17 15973
spec 15967 584 15974
subst 15964 15956 15932 15975 15962
subst 15937 15956 15950 15963 15976
subst 15937 15950 15938 15955 15977
subst 15937 15938 15911 15949 15978
refl 15933
law 15980
subst 15936 15932 15911 15979 15981
* 2719 11192
* 17 795
* 15984 1
* 17 15942
= 15985 15986
spec 12669 762 12670
spec 15987 11192 15988
* 11069 11192
* 795 17
* 15991 11273
* 1 11273
= 15992 15993
spec 15944 5 15945
refl 15990
law 15996
subst 15994 11069 2719 15995 15997
= 1 15992
* 15991 1
* 795 70
= 16000 16001
spec 15972 5 15973
spec 16002 11192 16003
subst 15999 15990 15921 16004 15997
subst 15931 15990 15983 15998 16005
subst 15931 15983 15933 15989 16006
subst 15931 15933 15912 15982 16007
refl 15927
law 16009
subst 15930 15921 15912 16008 16010
+ 1 15924
= 15925 16012
spec 56 15910 3159
refl 15922
law 16015
subst 16013 15920 15910 16014 16016
subst 15926 15927 15913 16011 16017
* 15916 1
+ 55 15942
= 16019 16020
spec 6086 762 6087
spec 16021 15910 16022
subst 15919 15922 15913 16018 16023
* 14499 14283
* 15916 14286
= 16026 16019
= 14286 1
* 9997 584
spec 12665 584 12671
= 14286 5255
refl 14283
law 16032
subst 16031 69 9997 12678 16033
subst 16028 16029 15910 16030 16034
refl 16025
law 16036
subst 16027 14283 15910 16035 16037
* 1 14286
= 14287 16039
= 1143 1
+ 1 795
= 10296 16042
spec 15 762 3159
spec 16043 51 16044
= 1 2604
= 2604 1
+ 795 0
s 16048
= 16049 193
add0 762
law 16051
refl 14531
law 16053
subst 16050 5085 762 16052 16054
addS 762 0
law 16056
subst 16047 14531 1003 16055 16057
refl 2564
law 16059
subst 16046 2564 1003 16058 16060
subst 16041 2564 14499 16045 16061
subst 16040 1003 14499 16062 15907
subst 14288 16025 15915 16038 16063
subst 14288 15915 15913 16024 16064
subst 15914 14284 15913 16065 15907
* 14308 9997
* 591 795
+ 591 16068
* 16069 10007
= 16070 1
* 584 9997
* 14307 9997
+ 16072 16073
* 591 10007
* 16068 10007
+ 16075 16076
= 16077 1
+ 15910 16073
+ 15917 16076
= 16080 15929
= 16076 1
* 5 14409
* 584 16083
* 17 4310
* 591 16085
= 16086 1
* 584 14409
* 5 16088
* 591 4310
* 17 16090
= 16091 70
= 16090 1
* 11192 762
spec 13346 762 13347
* 11062 762
* 4704 795
= 16097 15943
refl 16096
law 16099
subst 16098 11062 11192 11197 16100
= 1 16097
* 4704 1
* 591 328
= 16103 16104
* 11069 1
* 762 59
= 16106 16107
all 16108
spec 86 584 3159
spec 16109 17 16110
spec 16105 762 16111
subst 16102 16096 16088 16112 16100
subst 16093 16096 16094 16101 16113
subst 16093 16094 15911 16095 16114
refl 16089
law 16116
subst 16092 16088 15911 16115 16117
* 2406 14409
* 14324 1
* 17 11194
= 16120 16121
spec 12669 584 12670
spec 16122 14409 16123
* 3867 14409
* 14397 4310
* 1 4310
= 16126 16127
spec 11195 5 11196
refl 16125
law 16130
subst 16128 3867 2406 16129 16131
= 1 16126
* 14397 1
* 591 70
= 16134 16135
spec 16109 5 16110
spec 16136 14409 16137
subst 16133 16125 16084 16138 16131
subst 16087 16125 16119 16132 16139
subst 16087 16119 16089 16124 16140
subst 16087 16089 15912 16118 16141
* 762 9997
* 584 16143
* 795 10007
* 591 16145
= 16146 11194
= 16145 1
* 5 14416
* 17 15957
= 16150 70
refl 16149
law 16152
subst 16151 14416 14409 15960 16153
* 2719 17
spec 15987 17 15988
* 11069 17
* 15991 112
= 16158 2749
refl 16157
law 16160
subst 16159 11069 2719 15995 16161
= 1 16158
spec 16002 17 16003
subst 16163 16157 16143 16164 16161
subst 16148 16157 16155 16162 16165
subst 16148 16155 16149 16156 16166
subst 16148 16149 16083 16154 16167
refl 16144
law 16169
subst 16147 16143 16083 16168 16170
* 16068 1
* 591 15942
= 16172 16173
spec 16109 762 16110
spec 16174 9997 16175
subst 16082 16144 16084 16171 16176
subst 16082 16084 15912 16142 16177
refl 16079
law 16179
subst 16081 16073 15912 16178 16180
+ 1 16076
= 16077 16182
= 16075 1
* 5 11062
* 17 4704
= 16186 70
refl 16185
law 16188
subst 16187 11062 11192 11197 16189
* 2406 17
spec 16122 17 16123
* 3867 17
* 14397 112
= 16194 2749
refl 16193
law 16196
subst 16195 3867 2406 16129 16197
= 1 16194
spec 16136 17 16137
subst 16199 16193 16072 16200 16197
subst 16184 16193 16191 16198 16201
subst 16184 16191 16185 16192 16202
subst 16184 16185 15910 16190 16203
refl 16074
law 16205
subst 16183 16072 15910 16204 16206
subst 16078 16079 15913 16181 16207
* 16069 1
+ 11194 16172
= 16209 16210
* 10725 1
+ 14401 59
= 16212 16213
all 16214
spec 80 584 3159
spec 16215 14307 16216
spec 16211 9997 16217
subst 16071 16074 15913 16208 16218
* 14308 69
* 16069 421
= 16221 16209
refl 16220
law 16223
subst 16222 69 9997 12678 16224
= 14281 14495
= 14262 1
* 14499 584
* 15916 591
= 16229 1
* 51 584
+ 16231 14578
* 51 591
+ 16233 15939
= 16234 1
+ 584 14578
+ 591 15939
= 16237 3375
refl 16236
law 16239
subst 16238 14578 14307 15946 16240
+ 1 15939
= 16234 16242
spec 56 584 3159
refl 16232
law 16245
subst 16243 16231 584 16244 16246
subst 16235 16236 14308 16241 16247
spec 16021 584 16022
subst 16230 16232 14308 16248 16249
= 14262 5255
refl 14256
law 16252
subst 16251 1003 14499 16062 16253
subst 16227 16228 14308 16250 16254
* 14256 69
refl 16256
law 16257
subst 16226 14256 14308 16255 16258
subst 14282 16220 16067 16225 16259
subst 14282 16067 15913 16219 16260
subst 14282 15913 14284 16066 16261
subst 14282 14284 14285 15909 16262
subst 14280 69 193 3159 16263
mp 14261 14277 16264
mp 14258 3159 16265
intro 16266
gen 16267
mp 14227 14255 16268
intro 16269
dne 16270
mp 14224 3159 16271
intro 16272
gen 16273
mp 14220 14221 16274
intro 16275
dne 16276
mp 14218 3159 16277
intro 16278
gen 16279
mp 14214 14215 16280
intro 16281
dne 16282
mp 14216 3159 16283
intro 16284
gen 16285
mp 14214 14215 16286
intro 16287
dne 16288
mp 14201 3159 16289
intro 16290
gen 16291
mp 1869 14200 16292
intro 16293
dne 16294
mp 2473 3159 16295
intro 16296
= 643 2546
imp 2191 191
imp 1560 16299
imp 3198 191
= 25 584
imp 16302 89
all 16303
imp 16304 89
= 1133 795
imp 2292 1835
imp 16307 89
imp 16308 89
imp 16306 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 16305 16323
imp 16324 89
imp 16301 16325
imp 16326 89
imp 16327 191
imp 3198 16328
all 16329
spec 1860 112 3159
spec 16330 17 16331
spec 16300 5 16332
mp 1865 16333 3159
mp 1944 16334 3159
subst 5351 5 0 16335 5353
* 633 0
* 1 373
= 16337 16338
imp 1748 191
imp 1785 1721
imp 16341 89
imp 16342 89
imp 1750 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 639 16357
imp 16358 89
imp 16340 16359
imp 16360 89
imp 16361 191
imp 1748 16362
= 8763 17
imp 16364 89
all 16365
imp 16366 89
imp 16367 191
= 25 861
imp 16369 89
all 16370
imp 16371 89
= 1133 1143
imp 8797 1835
imp 16374 89
imp 16375 89
imp 16373 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
all 16388
imp 16389 89
imp 16372 16390
imp 16391 89
imp 16368 16392
imp 16393 89
imp 16394 191
imp 16367 16395
all 16396
spec 1860 373 3159
spec 16397 168 16398
spec 16363 1 16399
= 1744 6
imp 16401 89
all 16402
imp 16403 89
imp 3192 16404
spec 175 373 3159
spec 16405 17 16406
mp 1865 16407 3159
mp 2077 16400 16408
mp 2470 16409 3159
subst 4450 1 0 16410 4452
= 16337 1
* 0 168
= 1 14168
= 14168 1
* 0 5434
spec 49 5434 3159
= 14168 48
refl 16413
law 16419
subst 16418 168 5434 5480 16420
subst 16415 16416 0 16417 16421
subst 16414 16413 0 16422 16420
* 5436 0
mul0 5436
law 16425
* 1 0
= 16337 16427
* 373 0
refl 16429
law 16430
subst 16428 373 5436 6114 16431
subst 16412 16424 0 16426 16432
subst 16412 0 16413 16423 16433
subst 16339 0 1 16411 16434
subst 16298 0 5 16336 16435
mp 2473 3159 16436
intro 16437
mp 14191 16297 16438
intro 16439
dne 16440
intro 16441
intro 16442
gen 16443
gen 16444
gen 16445
gen 16446
mp 2479 14190 16447
intro 16448
imp 362 354
spec 206 5 3159
spec 16450 1 16451
mp 200 16452 3159
imp 1870 444
imp 132 191
imp 16455 89
imp 16454 16456
imp 16457 89
imp 16458 89
all 16459
imp 16460 89
spec 16459 1 3159
intro 3159
mp 2439 3159 16463
mp 117 3159 3159
intro 16465
dne 16466
intro 16467
mp 2440 16464 16468
intro 16469
mp 2443 16462 16470
intro 16471
mp 16461 3159 16472
intro 16473
gen 16474
mp 203 16453 16475
intro 16476
dne 16477
mp 2446 3159 16478
intro 16479
+ 1 0
= 16481 5
imp 204 16482
imp 108 990
imp 16484 89
imp 16483 16485
imp 16486 89
spec 2444 0 3159
= 3791 1
spec 214 1 3159
spec 213 5 16490
mp 204 16491 3159
mp 108 16492 3159
add0 1
law 16494
subst 16489 1 5 16493 16495
intro 16496
mp 16483 3159 16497
intro 5801
mp 16484 16498 16499
intro 16500
mp 16487 16488 16501
intro 16502
mp 2446 3159 16503
intro 16504
mp 200 16480 16505
intro 16506
dne 16507
gen 16508
gen 16509
mp 2448 16449 16510
intro 16511
= 5 51
= 17 51
= 634 3751
imp 16515 89
all 16516
imp 16517 89
+ 11850 127
= 112 16519
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
imp 16518 16524
imp 16525 89
= 7 3751
imp 16527 89
all 16528
imp 16529 89
+ 11850 5
= 112 16531
imp 16532 89
all 16533
imp 16534 89
imp 16535 89
imp 16530 16536
imp 16537 89
imp 16538 8369
imp 16526 16539
= 169 3762
imp 16541 89
all 16542
imp 16543 89
* 1 3762
+ 16545 17
= 127 16546
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
imp 16544 16551
imp 16552 89
= 7 3762
imp 16554 89
all 16555
imp 16556 89
+ 16545 5
= 127 16558
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
imp 16557 16563
imp 16564 89
imp 16565 104
imp 16553 16566
all 16567
= 584 534
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
imp 532 16573
imp 16574 89
= 584 689
imp 16576 89
all 16577
imp 16578 89
imp 16579 89
imp 688 16580
imp 16581 89
imp 16582 104
imp 16575 16583
all 16584
all 16585
all 16586
spec 702 5 3159
spec 16587 1 16588
spec 700 0 16589
spec 16568 17 16590
spec 16540 51 16591
mp 1429 16592 3159
mp 254 16593 3159
intro 16594
mp 1429 3159 3159
intro 16596
intro 16597
mp 2425 3159 16598
intro 16599
dne 16600
mp 1429 16595 16601
intro 16602
mp 2424 3159 3159
intro 16604
intro 16605
mp 2425 3159 16606
intro 16607
dne 16608
mp 2424 16603 16609
intro 16610
mp 2426 3159 3159
intro 16612
intro 16613
mp 2428 3159 16614
intro 16615
dne 16616
mp 2426 16611 16617
intro 16618
mp 2428 3159 12175
intro 16620
dne 16621
mp 254 16619 16622
intro 16623
mp 2429 16624 3159
mp 16514 3159 16625
intro 16626
gen 16627
mp 2431 3159 16628
intro 16629
dne 16630
mp 16513 3159 16631
intro 16632
gen 16633
mp 2434 3159 16634
intro 16635
dne 16636
intro 16637
gen 16638
gen 16639
mp 2438 16512 16640
intro 16641
imp 258 1331
= 2 17
imp 16644 89
all 16645
imp 16646 89
= 1333 274
imp 1030 1391
imp 16649 89
imp 16650 89
imp 16648 16651
imp 16652 89
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
all 16663
imp 16664 89
imp 16647 16665
imp 16666 89
imp 16643 16667
imp 16668 89
= 737 0
imp 16670 89
all 16671
imp 16672 89
imp 16673 191
= 2 112
imp 16675 89
all 16676
imp 16677 89
= 1333 584
imp 1170 2370
imp 16680 89
imp 16681 89
imp 16679 16682
imp 16683 89
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
all 16694
imp 16695 89
imp 16678 16696
imp 16697 89
imp 16674 16698
imp 16699 89
= 5 55
imp 16700 16701
imp 938 16702
imp 9830 16703
imp 9874 2236
imp 16705 89
imp 16706 89
imp 1382 16707
imp 16708 89
imp 16709 89
all 16710
imp 16711 89
imp 16712 89
all 16713
imp 16714 89
imp 2391 2192
imp 1382 16716
imp 16715 16717
all 16718
= 1197 0
imp 16720 89
all 16721
imp 16722 89
imp 16723 191
= 2 591
imp 16725 89
all 16726
imp 16727 89
= 1333 994
imp 1247 2370
imp 16730 89
imp 16731 89
imp 16729 16732
imp 16733 89
imp 16734 89
all 16735
imp 16736 89
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
all 16744
imp 16745 89
imp 16728 16746
imp 16747 89
imp 16724 16748
imp 16749 89
imp 16750 2236
imp 16751 89
imp 16752 89
imp 1382 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 9819 2192
imp 1382 16762
imp 16761 16763
all 16764
all 16765
= 9107 584
imp 16767 89
all 16768
imp 16769 89
imp 16770 191
= 1204 762
imp 16772 89
all 16773
imp 16774 89
= 1209 1135
imp 9151 2213
imp 16777 89
imp 16778 89
imp 16776 16779
imp 16780 89
imp 16781 89
all 16782
imp 16783 89
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
imp 16775 16793
imp 16794 89
imp 16771 16795
imp 16796 89
imp 16797 2236
imp 16798 89
imp 16799 89
imp 1194 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
= 2256 127
imp 16809 89
all 16810
imp 16811 89
imp 16812 191
= 1567 795
imp 2292 2170
imp 16815 89
imp 16816 89
imp 16814 16817
imp 16818 89
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
all 16823
imp 16824 89
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
all 16829
imp 16830 89
imp 7861 16831
imp 16832 89
imp 16813 16833
imp 16834 89
imp 16835 2192
imp 2166 16836
imp 16808 16837
all 16838
all 16839
all 16840
spec 2254 5 3159
spec 16841 0 16842
spec 16766 1 16843
spec 16719 51 16844
spec 16704 51 16845
mp 2402 16846 3159
mp 938 16847 3159
spec 1412 5 3159
mp 16669 16848 16849
subst 104 9314 51 9315 16850
intro 16851
gen 16852
gen 16853
mp 2405 16642 16854
intro 16855
+ 3761 1
= 16857 17
imp 16858 89
all 16859
imp 16860 89
= 113 3761
imp 16862 89
all 16863
imp 16864 89
= 128 3841
imp 16866 89
all 16867
imp 16868 89
+ 3841 1
= 16870 5
imp 16871 89
all 16872
imp 16873 89
imp 16874 707
imp 16869 16875
spec 5783 3750 5784
spec 16876 5 16877
= 17 3750
imp 8369 707
spec 110 17 3159
spec 16880 3750 16881
= 1 3761
refl 3750
law 16884
subst 16883 3750 17 13387 16885
mp 16879 16882 16886
mp 16865 16878 16887
= 13252 17
imp 16889 89
all 16890
imp 16891 89
= 16857 2812
imp 16893 89
all 16894
imp 16895 89
= 16870 5917
imp 16897 89
all 16898
imp 16899 89
= 5918 5
imp 16901 89
all 16902
imp 16903 89
imp 16904 16874
imp 16900 16905
* 51 274
+ 16907 1
= 16908 17
imp 16909 89
all 16910
imp 16911 89
= 16908 5
imp 16913 89
all 16914
imp 16915 89
imp 108 16916
imp 16912 16917
all 16918
spec 125 3750 3159
spec 16919 6091 16920
spec 16906 5 16921
= 113 112
imp 16923 89
all 16924
imp 16925 89
= 16870 69
imp 16927 89
all 16928
imp 16929 89
imp 707 16930
imp 319 16931
+ 3750 1
= 16933 148
imp 16934 89
all 16935
imp 16936 89
imp 108 16937
imp 565 16938
all 16939
all 16940
spec 157 51 3159
spec 16941 1 16942
spec 16940 17 16943
spec 16932 17 16944
mp 235 16945 14249
spec 92 17 3159
mp 16926 16946 16947
mp 16896 16922 16948
= 6091 5
= 2812 1
imp 16951 16904
spec 110 6091 3159
spec 16952 5 16953
imp 2234 2821
imp 16955 89
imp 16956 89
imp 1194 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 9474 2236
imp 16966 89
imp 16967 89
imp 1920 16968
imp 16969 89
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
all 16974
imp 16975 89
imp 2340 2192
imp 1065 16977
imp 16976 16978
imp 9582 12404
imp 16980 89
imp 16981 89
imp 1638 16982
imp 16983 89
imp 16984 89
all 16985
imp 16986 89
imp 16987 89
all 16988
imp 16989 89
imp 2234 2820
imp 1194 16991
imp 16990 16992
all 16993
imp 9474 2192
imp 1920 16995
imp 11148 16996
all 16997
all 16998
= 10366 584
imp 17000 89
all 17001
imp 17002 89
imp 17003 191
= 1204 1135
imp 17005 89
all 17006
imp 17007 89
= 1209 1248
imp 10412 2213
imp 17010 89
imp 17011 89
imp 17009 17012
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 17008 17026
imp 17027 89
imp 17004 17028
imp 17029 89
imp 17030 2236
imp 17031 89
imp 17032 89
imp 1194 17033
imp 17034 89
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
imp 9950 2192
imp 2166 17042
imp 17041 17043
all 17044
all 17045
all 17046
spec 2254 127 3159
spec 17047 112 17048
spec 16999 5 17049
spec 16994 1 17050
spec 16979 17 17051
mp 16965 17052 3159
mp 1099 17053 3159
mp 2511 17054 3159
subst 5351 5 6091 17055 5353
mp 16950 16954 17056
mp 16892 16949 17057
mp 16861 16888 17058
mp 117 3159 17059
intro 17060
gen 17061
mp 14220 14221 17062
intro 17063
dne 17064
intro 17065
intro 17066
gen 17067
gen 17068
gen 17069
gen 17070
mp 2357 16856 17071
intro 17072
= 64 5050
imp 1001 4805
imp 17075 89
imp 17076 89
imp 254 17077
imp 17078 89
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
all 17083
imp 17084 89
imp 14954 5815
imp 1170 17086
imp 13628 104
imp 1638 17088
all 17089
spec 1541 274 3159
spec 17090 5 17091
spec 17087 112 17092
mp 1194 17093 3159
mp 17085 17094 3159
subst 5351 5 112 17095 5353
= 4489 5050
imp 1201 2480
imp 1284 2487
imp 17099 89
imp 17100 89
imp 1247 17101
imp 17102 89
imp 17103 89
imp 1210 17104
imp 17105 89
imp 17106 89
all 17107
imp 17108 89
imp 17109 89
all 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 1208 17118
imp 17119 89
imp 17098 17120
imp 17121 89
imp 9474 104
imp 12403 17123
imp 9492 1561
imp 9558 1644
imp 17126 89
imp 17127 89
imp 9534 17128
imp 17129 89
imp 17130 89
imp 9500 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 9498 17145
imp 17146 89
imp 17125 17147
imp 17148 89
imp 9582 104
imp 17149 17150
all 17151
imp 10960 1561
imp 9641 1923
imp 17154 89
imp 17155 89
imp 10966 17156
imp 17157 89
imp 17158 89
all 17159
imp 17160 89
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
all 17165
imp 17166 89
imp 17167 89
all 17168
imp 17169 89
imp 10965 17170
imp 17171 89
imp 17153 17172
imp 17173 89
imp 10987 104
imp 17174 17175
all 17176
all 17177
spec 1974 584 3159
spec 17178 274 17179
spec 17152 1 17180
spec 17124 17 17181
mp 2234 17182 3159
mp 17122 17183 3159
subst 4450 1 17 17184 4452
refl 421
law 17186
subst 17097 17 1 17185 17187
subst 17074 112 5 17096 17188
subst 10034 59 421 17189 3159
intro 17190
mp 2235 3159 3159
intro 17192
intro 17193
mp 2237 3159 17194
intro 17195
dne 17196
mp 2235 17191 17197
intro 17198
mp 2234 3159 3159
intro 17200
intro 17201
mp 2237 3159 17202
intro 17203
dne 17204
mp 2234 17199 17205
intro 17206
mp 2238 3159 3159
intro 17208
intro 17209
mp 2240 3159 17210
intro 17211
dne 17212
mp 2238 17207 17213
intro 17214
mp 1194 3159 3159
intro 17216
intro 17217
mp 2240 3159 17218
intro 17219
dne 17220
mp 1194 17215 17221
intro 17222
mp 2241 17223 3159
mp 12294 3159 17224
intro 17225
gen 17226
mp 2243 3159 17227
intro 17228
dne 17229
mp 12259 3159 17230
intro 17231
gen 17232
mp 2246 3159 17233
intro 17234
dne 17235
intro 17236
intro 17237
intro 17238
gen 17239
gen 17240
gen 17241
gen 17242
gen 17243
mp 2255 17073 17244
intro 17245
spec 988 1 3159
imp 2351 89
all 17248
imp 17249 89
imp 1969 89
all 17251
= 1002 17
imp 17253 89
all 17254
imp 17255 89
imp 17256 191
= 25 274
imp 17258 89
all 17259
imp 17260 89
= 1133 762
imp 1603 1835
imp 17263 89
imp 17264 89
imp 17262 17265
imp 17266 89
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 17261 17279
imp 17280 89
imp 17257 17281
imp 17282 89
imp 17283 89
all 17284
imp 17285 89
spec 2141 17 3159
spec 17286 5 17287
imp 9369 89
= 421 59
imp 17290 89
imp 2340 17291
imp 17292 89
imp 17293 89
imp 1065 17294
imp 17295 89
imp 17296 89
all 17297
imp 17298 89
imp 17299 89
all 17300
imp 17301 89
spec 9368 59 3159
= 1002 1074
imp 17304 89
all 17305
imp 17306 89
+ 1079 274
= 17 17308
imp 17309 89
all 17310
imp 17311 89
imp 17312 89
imp 17307 17313
imp 17314 89
imp 17315 89
imp 1072 17316
imp 17317 89
imp 17318 89
imp 254 17319
imp 17320 89
imp 17321 89
all 17322
imp 17323 89
imp 17324 89
all 17325
imp 17326 89
= 69 70
imp 17328 89
imp 2191 17329
imp 17330 89
imp 17331 89
imp 17327 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
spec 17300 5 3159
= 59 59
imp 17339 89
imp 1969 17340
imp 17341 89
imp 17342 89
imp 1537 17343
imp 17344 89
spec 17335 1 3159
mp 1537 3159 3159
mp 1969 3159 3159
mp 17339 17348 5146
intro 17349
mp 17342 17347 17350
intro 17351
mp 17345 17346 17352
intro 17353
mp 17337 17338 17354
intro 17355
mp 17302 17303 17356
intro 17357
mp 17289 3159 17358
intro 17359
gen 17360
mp 17252 17288 17361
intro 17362
dne 17363
mp 17250 3159 17364
intro 17365
gen 17366
mp 987 17247 17367
intro 17368
dne 17369
gen 17370
gen 17371
mp 2209 17246 17372
intro 17373
= 3298 17
imp 17375 89
all 17376
imp 17377 89
imp 17378 191
= 25 373
imp 17380 89
all 17381
imp 17382 89
= 1133 861
imp 3332 1835
imp 17385 89
imp 17386 89
imp 17384 17387
imp 17388 89
imp 17389 89
all 17390
imp 17391 89
imp 17392 89
all 17393
imp 17394 89
imp 17395 89
all 17396
imp 17397 89
imp 17398 89
all 17399
imp 17400 89
imp 17383 17401
imp 17402 89
imp 17379 17403
imp 17404 89
imp 17405 89
all 17406
imp 17407 89
all 17408
imp 2141 17409
all 17410
imp 319 191
imp 8992 89
all 17413
imp 17414 89
= 1133 0
= 1002 241
imp 17417 89
all 17418
imp 17419 89
+ 246 274
= 17 17421
imp 17422 89
all 17423
imp 17424 89
imp 17425 89
imp 17420 17426
imp 17427 89
imp 17428 89
imp 927 17429
imp 17430 89
imp 17431 89
imp 254 17432
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 17440 1835
imp 17441 89
imp 17442 89
imp 17416 17443
imp 17444 89
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
all 17449
imp 17450 89
imp 17451 89
all 17452
imp 17453 89
imp 17454 89
all 17455
imp 17456 89
imp 17415 17457
imp 17458 89
imp 17412 17459
imp 17460 89
imp 17461 89
all 17462
imp 17463 89
all 17464
ind 2141
imp 235 990
imp 216 89
all 17468
imp 17469 89
= 992 0
imp 17440 1108
imp 17472 89
imp 17473 89
imp 17471 17474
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
imp 17470 17488
imp 17489 89
imp 17467 17490
imp 17491 89
spec 17462 0 3159
imp 235 17492
spec 1131 0 3159
spec 17494 1 17495
mp 235 17496 5805
mp 17492 17493 17497
intro 17498
mp 17464 3159 17499
intro 17500
imp 235 1331
imp 17440 1980
imp 17503 89
imp 17504 89
imp 17471 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
all 17511
imp 17512 89
imp 17513 89
all 17514
imp 17515 89
imp 17516 89
all 17517
imp 17518 89
imp 17470 17519
imp 17520 89
imp 17502 17521
imp 17522 89
spec 17462 51 3159
spec 1412 0 3159
subst 17523 0 1 4453 17525
mp 17523 17524 17526
intro 17527
mp 17464 3159 17528
intro 17529
mp 192 17501 17530
intro 17531
dne 17532
gen 17533
mp 17465 17466 17534
spec 198 1 3159
mp 192 17536 3159
imp 2932 191
imp 2107 1948
imp 17539 89
imp 17540 89
imp 2938 17541
imp 17542 89
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
all 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
imp 2937 17555
imp 17556 89
imp 17538 17557
imp 17558 89
imp 17559 89
all 17560
imp 17561 89
imp 3738 191
= 1133 591
imp 1896 1835
imp 17565 89
imp 17566 89
imp 17564 17567
imp 17568 89
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
all 17573
imp 17574 89
imp 17575 89
all 17576
imp 17577 89
imp 17578 89
all 17579
imp 17580 89
imp 7847 17581
imp 17582 89
imp 17563 17583
imp 17584 89
imp 17585 89
all 17586
spec 17286 1 3159
= 1744 127
imp 17589 89
all 17590
imp 17591 89
imp 17592 191
= 128 635
imp 17594 89
all 17595
imp 17596 89
= 1567 1003
imp 1785 2170
imp 17599 89
imp 17600 89
imp 17598 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
all 17610
imp 17611 89
imp 17612 89
all 17613
imp 17614 89
imp 17597 17615
imp 17616 89
imp 17593 17617
imp 17618 89
imp 17619 89
all 17620
imp 17621 89
= 1002 373
imp 17623 89
all 17624
imp 17625 89
imp 17626 191
= 737 274
imp 17628 89
all 17629
imp 17630 89
= 2012 762
imp 1603 2051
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
imp 16327 89
all 17656
imp 17657 89
spec 17658 6 3159
= 8763 274
imp 17660 89
all 17661
imp 17662 89
imp 17663 191
= 2262 861
imp 17665 89
all 17666
imp 17667 89
= 2267 1143
imp 8797 2319
imp 17670 89
imp 17671 89
imp 17669 17672
imp 17673 89
imp 17674 89
all 17675
imp 17676 89
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
imp 17683 89
all 17684
imp 17685 89
imp 17668 17686
imp 17687 89
imp 17664 17688
imp 17689 89
imp 17690 89
all 17691
imp 17692 89
imp 17592 216
imp 1638 1792
imp 17695 89
imp 17696 89
imp 1785 17697
imp 17698 89
imp 17699 89
imp 17598 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
all 17709
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
imp 17597 17714
imp 17715 89
imp 17694 17716
imp 17717 89
spec 17691 8 3159
= 8763 5
imp 17720 89
all 17721
imp 17722 89
imp 17723 13892
= 8 861
imp 17725 89
all 17726
imp 17727 89
= 992 1143
imp 1065 13900
imp 17730 89
imp 17731 89
imp 8797 17732
imp 17733 89
imp 17734 89
imp 17729 17735
imp 17736 89
imp 17737 89
all 17738
imp 17739 89
imp 17740 89
all 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
all 17747
imp 17748 89
imp 17728 17749
imp 17750 89
imp 17724 17751
imp 17752 89
subst 11190 112 168 3159 11346
imp 3648 1561
= 1871 762
imp 1603 1923
imp 17757 89
imp 17758 89
imp 17756 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
all 17765
imp 17766 89
imp 17767 89
all 17768
imp 17769 89
imp 17770 89
all 17771
imp 17772 89
imp 7851 17773
imp 17774 89
imp 17755 17775
imp 17776 89
imp 16812 2480
imp 2292 2490
imp 17779 89
imp 17780 89
imp 16814 17781
imp 17782 89
imp 17783 89
all 17784
imp 17785 89
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
all 17793
imp 17794 89
imp 7861 17795
imp 17796 89
imp 17778 17797
imp 17798 89
= 2256 633
imp 17800 89
all 17801
imp 17802 89
imp 17803 191
= 634 584
imp 17805 89
all 17806
imp 17807 89
= 1678 795
imp 2292 1721
imp 17810 89
imp 17811 89
imp 17809 17812
imp 17813 89
imp 17814 89
all 17815
imp 17816 89
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
all 17824
imp 17825 89
imp 17808 17826
imp 17827 89
imp 17804 17828
imp 17829 89
= 8763 633
imp 17831 89
all 17832
imp 17833 89
imp 17834 8992
= 634 861
imp 17836 89
all 17837
imp 17838 89
= 1678 1143
imp 1714 8999
imp 17841 89
imp 17842 89
imp 8797 17843
imp 17844 89
imp 17845 89
imp 17840 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
all 17852
imp 17853 89
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
all 17858
imp 17859 89
imp 17839 17860
imp 17861 89
imp 17835 17862
imp 17863 89
imp 17830 17864
imp 17799 17865
= 1197 274
imp 17867 89
all 17868
imp 17869 89
imp 17870 1561
= 2262 591
imp 17872 89
all 17873
imp 17874 89
= 2267 994
imp 1247 6455
imp 17877 89
imp 17878 89
imp 17876 17879
imp 17880 89
imp 17881 89
all 17882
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
imp 17875 17893
imp 17894 89
imp 17871 17895
imp 17896 89
= 1197 635
imp 17898 89
all 17899
imp 17900 89
imp 17901 191
= 1002 591
imp 17903 89
all 17904
imp 17905 89
= 7135 994
imp 1247 7307
imp 17908 89
imp 17909 89
imp 17907 17910
imp 17911 89
imp 17912 89
all 17913
imp 17914 89
imp 17915 89
all 17916
imp 17917 89
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
imp 17906 17924
imp 17925 89
imp 17902 17926
imp 17927 89
= 6613 635
imp 17929 89
all 17930
imp 17931 89
imp 17932 216
= 1002 1038
imp 17934 89
all 17935
imp 17936 89
= 7135 1611
imp 7198 1792
imp 17939 89
imp 17940 89
imp 6659 17941
imp 17942 89
imp 17943 89
imp 17938 17944
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
imp 17949 89
all 17950
imp 17951 89
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
imp 17937 17958
imp 17959 89
imp 17933 17960
imp 17961 89
imp 17928 17962
imp 17897 17963
all 17964
spec 9229 17 9230
spec 17965 5 17966
spec 17866 1 17967
mp 17777 17968 3159
mp 17653 17969 3159
subst 17753 168 112 17754 17970
mp 17718 17719 17971
intro 17972
mp 17693 3159 17973
intro 17974
gen 17975
mp 17655 17659 17976
intro 17977
dne 17978
mp 17622 3159 17979
intro 17980
gen 17981
mp 17587 17588 17982
intro 17983
dne 17984
mp 17562 3159 17985
intro 17986
gen 17987
mp 196 17537 17988
intro 17989
dne 17990
mp 17408 3159 17991
intro 17992
= 3220 5
imp 17994 89
all 17995
imp 17996 89
imp 17997 1331
= 8 168
imp 17999 89
all 18000
imp 18001 89
= 992 635
imp 3266 1980
imp 18004 89
imp 18005 89
imp 18003 18006
imp 18007 89
imp 18008 89
all 18009
imp 18010 89
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
all 18015
imp 18016 89
imp 18017 89
all 18018
imp 18019 89
imp 18002 18020
imp 18021 89
imp 17998 18022
imp 18023 89
spec 17406 51 3159
= 3298 5
imp 18026 89
all 18027
imp 18028 89
imp 18029 1331
= 8 373
imp 18031 89
all 18032
imp 18033 89
= 992 861
imp 3332 1980
imp 18036 89
imp 18037 89
imp 18035 18038
imp 18039 89
imp 18040 89
all 18041
imp 18042 89
imp 18043 89
all 18044
imp 18045 89
imp 18046 89
all 18047
imp 18048 89
imp 18049 89
all 18050
imp 18051 89
imp 18034 18052
imp 18053 89
imp 18030 18054
imp 18055 89
spec 1412 6 3159
subst 18056 0 1 4453 18057
mp 18024 18025 18058
intro 18059
mp 17408 3159 18060
intro 18061
mp 192 17993 18062
intro 18063
dne 18064
gen 18065
intro 18066
gen 18067
mp 17411 17535 18068
mp 2142 17374 18069
intro 18070
imp 11674 89
= 17 112
imp 18073 89
imp 8369 89
imp 18075 3742
imp 707 18076
spec 210 17 3159
spec 18077 112 18078
mp 1870 18079 14200
subst 8184 17 112 3159 8568
mp 11674 3159 18081
intro 18082
mp 18074 18080 18083
+ 633 5
= 18085 274
imp 18086 13978
+ 635 17
= 18088 584
imp 18089 9105
all 18090
+ 861 17
= 18092 591
= 6683 1038
imp 18094 89
all 18095
imp 18096 89
imp 18097 216
= 1197 1003
imp 18099 89
all 18100
imp 18101 89
= 12760 1576
imp 12785 1792
imp 18104 89
imp 18105 89
imp 6731 18106
imp 18107 89
imp 18108 89
imp 18103 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
all 18121
imp 18122 89
imp 18102 18123
imp 18124 89
imp 18098 18125
imp 18126 89
imp 12809 18127
imp 12403 18128
imp 18093 18129
all 18130
all 18131
= 1555 762
imp 9923 1561
imp 9534 1647
imp 18135 89
imp 18136 89
imp 9929 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
imp 9928 18151
imp 18152 89
imp 18134 18153
imp 18154 89
= 9488 633
imp 18156 89
all 18157
imp 18158 89
imp 18159 191
= 634 795
imp 18161 89
all 18162
imp 18163 89
= 1678 1256
imp 9534 1721
imp 18166 89
imp 18167 89
imp 18165 18168
imp 18169 89
imp 18170 89
all 18171
imp 18172 89
imp 18173 89
all 18174
imp 18175 89
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
all 18180
imp 18181 89
imp 18164 18182
imp 18183 89
imp 18160 18184
imp 18185 89
imp 7092 216
imp 6838 1795
imp 18188 89
imp 18189 89
imp 7098 18190
imp 18191 89
imp 18192 89
all 18193
imp 18194 89
imp 18195 89
all 18196
imp 18197 89
imp 18198 89
all 18199
imp 18200 89
imp 18201 89
all 18202
imp 18203 89
imp 7097 18204
imp 18205 89
imp 18187 18206
imp 18207 89
imp 18186 18208
imp 18155 18209
imp 18133 18210
all 18211
all 18212
all 18213
spec 1823 127 3159
spec 18214 112 18215
spec 18132 1 18216
spec 18091 17 18217
spec 18087 5 18218
mp 2008 18219 3159
mp 2511 18220 3159
mp 2536 18221 3159
mp 13924 3159 18222
intro 18223
gen 18224
mp 2010 18084 18225
intro 18226
dne 18227
mp 2131 3159 18228
intro 18229
= 1 18
= 13 51
= 737 112
imp 18233 89
all 18234
imp 18235 89
imp 18236 1331
= 1871 584
imp 1920 1388
imp 18239 89
imp 18240 89
imp 1170 18241
imp 18242 89
imp 18243 89
imp 18238 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
all 18256
imp 18257 89
imp 16926 18258
imp 18259 89
imp 18237 18260
imp 18261 89
imp 18236 1561
imp 1170 1923
imp 18264 89
imp 18265 89
imp 18238 18266
imp 18267 89
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
all 18275
imp 18276 89
imp 18277 89
all 18278
imp 18279 89
imp 16926 18280
imp 18281 89
imp 18263 18282
imp 18283 89
= 634 127
imp 18285 89
all 18286
imp 18287 89
imp 18288 2480
= 128 127
imp 18290 89
all 18291
imp 18292 89
= 1567 591
imp 1896 2490
imp 18295 89
imp 18296 89
imp 18294 18297
imp 18298 89
imp 18299 89
all 18300
imp 18301 89
imp 18302 89
all 18303
imp 18304 89
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
all 18309
imp 18310 89
imp 18293 18311
imp 18312 89
imp 18289 18313
imp 18314 89
imp 18288 191
imp 1896 2170
imp 18317 89
imp 18318 89
imp 18294 18319
imp 18320 89
imp 18321 89
all 18322
imp 18323 89
imp 18324 89
all 18325
imp 18326 89
imp 18327 89
all 18328
imp 18329 89
imp 18330 89
all 18331
imp 18332 89
imp 18293 18333
imp 18334 89
imp 18316 18335
imp 18336 89
imp 18337 5815
imp 18315 18338
= 1002 274
imp 18340 89
all 18341
imp 18342 89
imp 18343 1561
= 2262 274
imp 18345 89
all 18346
imp 18347 89
= 2267 762
imp 1603 6455
imp 18350 89
imp 18351 89
imp 18349 18352
imp 18353 89
imp 18354 89
all 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
all 18361
imp 18362 89
imp 18363 89
all 18364
imp 18365 89
imp 18348 18366
imp 18367 89
imp 18344 18368
imp 18369 89
imp 18343 191
imp 1603 2319
imp 18372 89
imp 18373 89
imp 18349 18374
imp 18375 89
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
imp 18382 89
all 18383
imp 18384 89
imp 18385 89
all 18386
imp 18387 89
imp 18348 18388
imp 18389 89
imp 18371 18390
imp 18391 89
imp 18392 104
imp 18370 18393
all 18394
= 2256 112
imp 18396 89
all 18397
imp 18398 89
imp 18399 1561
= 113 584
imp 18401 89
all 18402
imp 18403 89
= 1871 795
imp 2292 1923
imp 18406 89
imp 18407 89
imp 18405 18408
imp 18409 89
imp 18410 89
all 18411
imp 18412 89
imp 18413 89
all 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
imp 18419 89
all 18420
imp 18421 89
imp 18404 18422
imp 18423 89
imp 18400 18424
imp 18425 89
imp 18399 191
imp 2292 1948
imp 18428 89
imp 18429 89
imp 18405 18430
imp 18431 89
imp 18432 89
all 18433
imp 18434 89
imp 18435 89
all 18436
imp 18437 89
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 18404 18444
imp 18445 89
imp 18427 18446
imp 18447 89
imp 18448 104
imp 18426 18449
all 18450
all 18451
spec 1974 17 3159
spec 18452 17 18453
spec 18395 5 18454
spec 18339 51 18455
= 7 127
imp 18457 89
all 18458
imp 18459 89
imp 18460 2480
= 1567 127
imp 1358 2490
imp 18463 89
imp 18464 89
imp 18462 18465
imp 18466 89
imp 18467 89
all 18468
imp 18469 89
imp 18470 89
all 18471
imp 18472 89
imp 18473 89
all 18474
imp 18475 89
imp 18476 89
all 18477
imp 18478 89
imp 707 18479
imp 18480 89
imp 18461 18481
imp 18482 89
subst 18483 112 17 3159 3159
mp 18284 18456 18484
spec 2001 17 3159
mp 18262 18485 18486
subst 5351 5 51 18487 5353
= 231 51
imp 1742 191
imp 1672 18490
spec 16330 168 16331
spec 18491 1 18492
= 7 633
imp 18494 89
all 18495
imp 18496 89
subst 11190 112 17 3159 11346
spec 92 168 3159
subst 18497 17 112 18498 18499
mp 2006 18493 18500
mp 2072 18501 3159
subst 4450 1 0 18502 4452
subst 18489 0 1 18503 8144
subst 18232 51 5 18488 18504
subst 18231 8 51 18505 7816
imp 18497 1331
= 1678 127
imp 1714 1388
imp 18509 89
imp 18510 89
imp 1358 18511
imp 18512 89
imp 18513 89
imp 18508 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
all 18526
imp 18527 89
imp 3742 18528
imp 18529 89
imp 18507 18530
imp 18531 89
= 373 193
refl 168
law 18534
subst 18533 17 112 18498 18535
spec 2001 168 3159
subst 18532 168 373 18536 18537
subst 16361 51 8 18506 18538
mp 2131 3159 18539
intro 18540
mp 18072 18230 18541
intro 18542
dne 18543
mp 2131 3159 18544
intro 18545
= 13 0
= 2 0
= 113 373
imp 18549 89
all 18550
imp 18551 89
imp 707 3192
imp 1560 18553
spec 3205 17 3206
spec 18554 168 18555
mp 1865 18556 3159
spec 102 17 3159
mp 18552 18557 18558
mp 2006 18493 18559
mp 2072 18560 3159
subst 4450 1 0 18561 4452
add0 0
law 18563
subst 18548 0 1 18562 18564
subst 18547 0 5 16336 18565
subst 18231 8 0 18566 7816
= 1744 5
imp 18568 89
all 18569
imp 18570 89
imp 18571 990
= 8 635
imp 18573 89
all 18574
imp 18575 89
= 992 1003
imp 1785 1108
imp 18578 89
imp 18579 89
imp 18577 18580
imp 18581 89
imp 18582 89
all 18583
imp 18584 89
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
imp 18576 18594
imp 18595 89
imp 18572 18596
imp 18597 89
imp 18571 18598
spec 1131 373 3159
spec 18599 168 18600
mp 2077 18601 16408
subst 16361 0 8 18567 18602
mp 2131 3159 18603
intro 18604
mp 14191 18546 18605
intro 18606
dne 18607
intro 18608
intro 18609
gen 18610
gen 18611
gen 18612
gen 18613
mp 2137 18071 18614
intro 18615
= 169 17
imp 18617 89
all 18618
imp 18619 89
imp 18620 1331
= 1133 274
imp 1194 1388
imp 18623 89
imp 18624 89
imp 1030 18625
imp 18626 89
imp 18627 89
imp 18622 18628
imp 18629 89
imp 18630 89
all 18631
imp 18632 89
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
all 18640
imp 18641 89
imp 3862 18642
imp 18643 89
imp 18621 18644
imp 18645 89
* 52 51
= 18647 1
= 3791 5
= 3793 17
= 1383 5
imp 18651 18262
imp 1441 18652
imp 1537 18653
imp 1537 18654
imp 18650 18655
= 5175 112
imp 18288 1331
imp 1638 1388
imp 18659 89
imp 18660 89
imp 1896 18661
imp 18662 89
imp 18663 89
imp 18294 18664
imp 18665 89
imp 18666 89
all 18667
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
imp 18293 18678
imp 18679 89
imp 18658 18680
imp 18681 89
imp 1384 18682
imp 1441 18683
imp 2166 18684
imp 17327 18685
imp 18657 18686
all 18687
= 6100 127
imp 18343 1331
imp 2316 1388
imp 18691 89
imp 18692 89
imp 1603 18693
imp 18694 89
imp 18695 89
imp 18349 18696
imp 18697 89
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
all 18702
imp 18703 89
imp 18704 89
all 18705
imp 18706 89
imp 18707 89
all 18708
imp 18709 89
imp 18348 18710
imp 18711 89
imp 18690 18712
imp 18713 89
imp 1384 18714
imp 1441 18715
imp 1065 18716
imp 1358 18717
imp 18689 18718
all 18719
all 18720
= 2256 584
imp 18722 89
all 18723
imp 18724 89
imp 18725 1331
= 1204 584
imp 18727 89
all 18728
imp 18729 89
= 1209 795
imp 1284 1388
imp 18732 89
imp 18733 89
imp 2292 18734
imp 18735 89
imp 18736 89
imp 18731 18737
imp 18738 89
imp 18739 89
all 18740
imp 18741 89
imp 18742 89
all 18743
imp 18744 89
imp 18745 89
all 18746
imp 18747 89
imp 18748 89
all 18749
imp 18750 89
imp 18730 18751
imp 18752 89
imp 18726 18753
imp 18754 89
imp 1384 18755
imp 1099 18756
imp 1194 18757
imp 1030 18758
imp 18622 18759
all 18760
all 18761
all 18762
= 1197 591
imp 18764 89
all 18765
imp 18766 89
imp 18767 1202
= 3375 591
imp 18769 89
all 18770
imp 18771 89
= 3380 994
imp 3405 1290
imp 18774 89
imp 18775 89
imp 1247 18776
imp 18777 89
imp 18778 89
imp 18773 18779
imp 18780 89
imp 18781 89
all 18782
imp 18783 89
imp 18784 89
all 18785
imp 18786 89
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
all 18791
imp 18792 89
imp 18772 18793
imp 18794 89
imp 18768 18795
imp 18796 89
imp 1196 18797
imp 1099 18798
imp 1920 18799
imp 1170 18800
imp 18238 18801
all 18802
all 18803
all 18804
all 18805
imp 16770 1202
imp 9151 1293
imp 18808 89
imp 18809 89
imp 16776 18810
imp 18811 89
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
all 18816
imp 18817 89
imp 18818 89
all 18819
imp 18820 89
imp 18821 89
all 18822
imp 18823 89
imp 16775 18824
imp 18825 89
imp 18807 18826
imp 18827 89
imp 1196 18828
imp 1099 18829
imp 1194 18830
imp 1896 18831
imp 17564 18832
all 18833
all 18834
all 18835
all 18836
all 18837
spec 1325 5 3159
spec 18838 5 18839
spec 18806 51 18840
spec 18763 0 18841
spec 18721 1 18842
spec 18688 1 18843
spec 18656 51 18844
mp 18649 18845 3797
mp 952 18846 3159
mp 952 18847 3159
mp 938 18848 3159
* 2844 51
= 18850 1
= 18850 52
refl 18647
law 18853
subst 18852 52 1 13303 18854
subst 18851 52 1 13303 18855
mp 18648 18849 18856
mp 18646 3159 18857
intro 18858
gen 18859
mp 987 17247 18860
intro 18861
dne 18862
gen 18863
mp 2002 18616 18864
intro 18865
= 127 112
= 274 127
= 584 274
* 584 193
* 274 193
= 18870 18871
* 591 193
= 18873 18870
= 591 584
imp 18874 18875
* 762 193
= 18877 221
= 762 5
imp 18878 18879
all 18880
spec 229 584 3159
spec 18881 274 18882
spec 18876 1 18883
= 11194 13336
* 591 421
= 18886 1
* 274 69
* 69 274
* 421 584
= 18890 1
* 584 421
= 1 18892
= 18892 1
= 18892 13336
refl 18888
law 18896
subst 18895 69 9997 12678 18897
subst 18894 14311 14297 14473 18898
subst 18893 18888 14297 18899 18897
= 18890 5235
refl 18889
law 18902
subst 18901 69 9997 12678 18903
subst 18891 14560 14297 14605 18904
subst 18891 14297 18888 18900 18905
= 1 18890
imp 9492 6906
imp 9558 6954
imp 18909 89
imp 18910 89
imp 9534 18911
imp 18912 89
imp 18913 89
imp 9500 18914
imp 18915 89
imp 18916 89
all 18917
imp 18918 89
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
imp 9498 18928
imp 18929 89
imp 18908 18930
imp 18931 89
imp 10294 6985
imp 10326 7033
imp 18934 89
imp 18935 89
imp 9641 18936
imp 18937 89
imp 18938 89
imp 10302 18939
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
imp 18950 89
all 18951
imp 18952 89
imp 10300 18953
imp 18954 89
imp 18933 18955
imp 18956 89
* 328 584
= 18958 127
imp 14212 18959
imp 15444 18960
imp 15611 18961
imp 15587 18962
imp 18957 18963
imp 10500 7129
imp 10532 7204
imp 18966 89
imp 18967 89
imp 10412 18968
imp 18969 89
imp 18970 89
imp 10508 18971
imp 18972 89
imp 18973 89
all 18974
imp 18975 89
imp 18976 89
all 18977
imp 18978 89
imp 18979 89
all 18980
imp 18981 89
imp 18982 89
all 18983
imp 18984 89
imp 10506 18985
imp 18986 89
imp 18965 18987
imp 18988 89
= 3267 274
imp 14954 18990
imp 1284 18991
imp 15669 18992
imp 15645 18993
imp 18989 18994
all 18995
imp 10739 14966
imp 10771 15003
imp 18998 89
imp 18999 89
imp 10653 19000
imp 19001 89
imp 19002 89
imp 10747 19003
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
all 19012
imp 19013 89
imp 19014 89
all 19015
imp 19016 89
imp 10745 19017
imp 19018 89
imp 18997 19019
imp 19020 89
imp 3405 15030
imp 9151 19022
imp 15703 19023
imp 19021 19024
all 19025
all 19026
imp 12460 15042
imp 12492 15114
imp 19029 89
imp 19030 89
imp 10857 19031
imp 19032 89
imp 19033 89
imp 12468 19034
imp 19035 89
imp 19036 89
all 19037
imp 19038 89
imp 19039 89
all 19040
imp 19041 89
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
all 19046
imp 19047 89
imp 12466 19048
imp 19049 89
imp 19028 19050
imp 19051 89
imp 9558 15139
imp 9534 19053
imp 9500 19054
imp 19052 19055
all 19056
all 19057
all 19058
spec 15818 274 15895
spec 19059 127 19060
spec 19027 112 19061
spec 18996 17 19062
spec 18964 5 19063
mp 18932 19064 3159
mp 15536 19065 3159
mp 15444 19066 3159
mp 1896 19067 3159
mp 1065 19068 3159
subst 18907 18889 112 19069 18903
subst 11191 18889 18888 18906 19070
subst 16028 112 18888 19071 15905
= 1 14286
subst 19073 14283 15910 16035 16033
= 18886 11194
* 584 69
refl 19076
law 19077
subst 19075 69 9997 12678 19078
subst 18887 16072 15910 16204 19079
subst 18887 15910 14283 19074 19080
subst 18887 14283 18888 19072 19081
subst 18885 69 193 3159 19082
mp 18872 18884 19083
mp 18869 3159 19084
intro 19085
gen 19086
mp 14227 14255 19087
intro 19088
dne 19089
mp 18868 3159 19090
intro 19091
gen 19092
mp 14220 14221 19093
intro 19094
dne 19095
mp 18867 3159 19096
intro 19097
gen 19098
mp 14214 14215 19099
intro 19100
dne 19101
mp 11674 3159 19102
intro 19103
gen 19104
mp 14214 14215 19105
intro 19106
dne 19107
mp 37 3159 19108
intro 19109
gen 19110
mp 1869 14200 19111
intro 19112
dne 19113
mp 104 3159 19114
intro 19115
spec 16300 1 16332
mp 1865 19117 3159
mp 1969 19118 3159
subst 4450 1 0 19119 4452
subst 5815 0 1 19120 16335
mp 104 3159 19121
intro 19122
mp 14191 19116 19123
intro 19124
dne 19125
intro 19126
intro 19127
gen 19128
gen 19129
gen 19130
gen 19131
mp 1975 18866 19132
intro 19133
mp 1832 3159 3159
intro 19135
intro 19136
mp 1855 3159 19137
intro 19138
dne 19139
mp 1831 19140 3159
intro 19141
intro 19142
gen 19143
gen 19144
gen 19145
mp 1861 19134 19146
intro 19147
imp 1468 235
all 19149
imp 1826 19150
all 19151
imp 1441 235
all 19153
ind 1826
spec 1443 1 3159
mp 1441 19156 3159
subst 4450 1 51 19157 4452
spec 314 0 3159
subst 235 51 1 19158 19159
intro 19160
gen 19161
mp 19154 19155 19162
imp 2781 924
all 19164
all 19165
imp 19166 2800
imp 19167 89
imp 19168 89
imp 254 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
imp 19174 89
all 19175
imp 19176 89
= 5 378
imp 19178 89
imp 1099 19179
imp 19180 89
imp 19181 89
all 19182
imp 19183 89
imp 19177 19184
spec 1512 5 3159
spec 19185 1 19186
mp 1468 19187 3159
subst 5351 5 1503 3159 5353
= 231 373
imp 19190 89
all 19191
imp 19192 89
= 231 633
imp 19194 89
all 19195
imp 19196 89
= 231 640
imp 19198 89
all 19199
imp 19200 89
imp 235 19201
imp 19197 19202
spec 326 168 3159
spec 19203 1 19204
spec 314 17 3159
mp 19193 19205 19206
imp 1099 235
spec 19208 1 3159
mp 1502 19209 3159
mp 235 19207 19210
subst 235 1503 5 19189 19211
intro 19212
mp 1504 3159 3159
intro 19214
intro 19215
mp 1506 3159 19216
intro 19217
dne 19218
mp 1504 19213 19219
intro 19220
mp 1502 3159 3159
intro 19222
intro 19223
mp 1506 3159 19224
intro 19225
dne 19226
mp 1502 19221 19227
intro 19228
mp 1507 19229 3159
mp 319 3159 19230
intro 19231
gen 19232
mp 1509 19188 19233
intro 19234
dne 19235
intro 19236
gen 19237
intro 19238
gen 19239
mp 19152 19163 19240
mp 1827 19148 19241
intro 19242
imp 8767 13892
imp 7198 13900
imp 19245 89
imp 19246 89
imp 8797 19247
imp 19248 89
imp 19249 89
imp 8773 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 19258 89
all 19259
imp 19260 89
imp 19261 89
all 19262
imp 19263 89
imp 8772 19264
imp 19265 89
imp 19244 19266
imp 19267 89
= 7769 0
imp 8849 19269
+ 591 584
* 59 19271
= 19272 17
imp 19273 89
imp 1099 19274
imp 19275 89
imp 19276 89
imp 7418 19277
imp 19278 89
imp 19279 89
imp 6659 19280
imp 19281 89
imp 19282 89
imp 8855 19283
imp 19284 89
imp 19285 89
all 19286
imp 19287 89
imp 19288 89
all 19289
imp 19290 89
imp 19291 89
all 19292
imp 19293 89
imp 19294 89
all 19295
imp 19296 89
imp 8854 19297
imp 19298 89
imp 19270 19299
imp 19300 89
imp 18097 17471
+ 762 591
* 59 19303
= 19304 17
imp 19305 89
imp 1099 19306
imp 19307 89
imp 19308 89
imp 12785 19309
imp 19310 89
imp 19311 89
imp 6731 19312
imp 19313 89
imp 19314 89
imp 18103 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
imp 19320 89
all 19321
imp 19322 89
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
all 19327
imp 19328 89
imp 18102 19329
imp 19330 89
imp 19302 19331
imp 19332 89
* 635 1
* 1073 19334
* 19335 992
= 19336 6147
s 14289
+ 19338 1
= 19339 3241
imp 19340 89
all 19341
imp 19342 89
+ 3246 14289
= 17 19344
imp 19345 89
all 19346
imp 19347 89
imp 19348 89
imp 19343 19349
imp 19350 89
imp 19351 89
imp 3238 19352
imp 19353 89
imp 19354 89
imp 254 19355
imp 19356 89
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
all 19361
imp 19362 89
s 14290
+ 19364 1
= 19365 2023
imp 19366 89
all 19367
imp 19368 89
+ 2028 14290
= 17 19370
imp 19371 89
all 19372
imp 19373 89
imp 19374 89
imp 19369 19375
imp 19376 89
imp 19377 89
imp 2020 19378
imp 19379 89
imp 19380 89
imp 254 19381
imp 19382 89
imp 19383 89
all 19384
imp 19385 89
imp 19386 89
all 19387
imp 19388 89
+ 861 635
= 19390 1038
+ 1038 861
= 19392 1003
imp 2020 11261
imp 19394 89
imp 19395 89
imp 254 19396
imp 19397 89
imp 19398 89
all 19399
imp 19400 89
imp 19401 89
all 19402
imp 19403 89
* 6147 1
* 19405 1786
= 19406 14289
= 1786 0
imp 14779 19408
+ 795 762
* 59 19410
= 19411 17
imp 19412 89
imp 1099 19413
imp 19414 89
imp 19415 89
imp 12869 19416
imp 19417 89
imp 19418 89
imp 6838 19419
imp 19420 89
imp 19421 89
imp 14785 19422
imp 19423 89
imp 19424 89
all 19425
imp 19426 89
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
all 19434
imp 19435 89
imp 14784 19436
imp 19437 89
imp 19409 19438
imp 19439 89
imp 19407 19440
imp 19404 19441
imp 14746 19442
imp 14773 19443
imp 19393 19444
+ 1003 1038
= 19446 1143
imp 1686 11303
imp 19448 89
imp 19449 89
imp 254 19450
imp 19451 89
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
all 19456
imp 19457 89
= 13895 14290
= 13894 0
imp 14813 19460
+ 994 795
* 59 19462
= 19463 17
imp 19464 89
imp 1099 19465
imp 19466 89
imp 19467 89
imp 12962 19468
imp 19469 89
imp 19470 89
imp 7273 19471
imp 19472 89
imp 19473 89
imp 14819 19474
imp 19475 89
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
all 19480
imp 19481 89
imp 19482 89
all 19483
imp 19484 89
imp 19485 89
all 19486
imp 19487 89
imp 14818 19488
imp 19489 89
imp 19461 19490
imp 19491 89
imp 19459 19492
imp 19458 19493
imp 7198 19494
imp 14872 19495
imp 19447 19496
all 19497
+ 1143 1003
= 19499 1611
= 737 1760
imp 19501 89
all 19502
imp 19503 89
+ 1765 112
= 17 19505
imp 19506 89
all 19507
imp 19508 89
imp 19509 89
imp 19504 19510
imp 19511 89
imp 19512 89
imp 1757 19513
imp 19514 89
imp 19515 89
imp 254 19516
imp 19517 89
imp 19518 89
all 19519
imp 19520 89
imp 19521 89
all 19522
imp 19523 89
= 19271 0
imp 14884 19525
+ 1135 994
* 59 19527
= 19528 17
imp 19529 89
imp 1099 19530
imp 19531 89
imp 19532 89
imp 13057 19533
imp 19534 89
imp 19535 89
imp 7487 19536
imp 19537 89
imp 19538 89
imp 14890 19539
imp 19540 89
imp 19541 89
all 19542
imp 19543 89
imp 19544 89
all 19545
imp 19546 89
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
all 19551
imp 19552 89
imp 14889 19553
imp 19554 89
imp 19526 19555
imp 19556 89
imp 19273 19557
imp 19524 19558
imp 7418 19559
imp 6659 19560
imp 19500 19561
all 19562
all 19563
= 19303 0
imp 14965 19565
+ 1256 1135
* 59 19567
= 19568 17
imp 19569 89
imp 1099 19570
imp 19571 89
imp 19572 89
imp 14997 19573
imp 19574 89
imp 19575 89
imp 7666 19576
imp 19577 89
imp 19578 89
imp 14973 19579
imp 19580 89
imp 19581 89
all 19582
imp 19583 89
imp 19584 89
all 19585
imp 19586 89
imp 19587 89
all 19588
imp 19589 89
imp 19590 89
all 19591
imp 19592 89
imp 14971 19593
imp 19594 89
imp 19566 19595
imp 19596 89
imp 19305 19597
imp 1099 19598
imp 12785 19599
imp 6731 19600
imp 18103 19601
all 19602
all 19603
all 19604
imp 15041 1202
imp 15108 1290
imp 19607 89
imp 19608 89
imp 15084 19609
imp 19610 89
imp 19611 89
imp 15049 19612
imp 19613 89
imp 19614 89
all 19615
imp 19616 89
imp 19617 89
all 19618
imp 19619 89
imp 19620 89
all 19621
imp 19622 89
imp 19623 89
all 19624
imp 19625 89
imp 15047 19626
imp 19627 89
imp 19606 19628
imp 19629 89
imp 1196 19630
imp 1099 19631
imp 12869 19632
imp 6838 19633
imp 14785 19634
all 19635
all 19636
all 19637
all 19638
= 1133 1220
= 15147 584
imp 19641 89
all 19642
imp 19643 89
imp 19644 1202
= 1204 6703
imp 19646 89
all 19647
imp 19648 89
= 1209 6803
imp 15193 1293
imp 19651 89
imp 19652 89
imp 19650 19653
imp 19654 89
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
all 19662
imp 19663 89
imp 19664 89
all 19665
imp 19666 89
imp 19649 19667
imp 19668 89
imp 19645 19669
imp 19670 89
imp 1196 19671
imp 1099 19672
imp 1194 19673
imp 7273 19674
imp 19640 19675
all 19676
all 19677
all 19678
all 19679
all 19680
spec 1325 1038 3159
spec 19681 861 19682
spec 19639 992 19683
spec 19605 635 19684
spec 19564 6147 19685
spec 19498 1073 19686
spec 19445 19334 19687
= 19392 1
+ 861 274
s 19690
+ 1038 584
s 19692
= 19693 193
refl 19691
law 19695
subst 19694 19690 591 3159 19696
+ 274 584
+ 51 19698
+ 51 19699
= 1 19693
= 19693 1
+ 19699 51
+ 584 591
+ 51 19704
+ 19705 51
= 19706 1
+ 19698 51
+ 51 19708
+ 19704 51
+ 51 19710
= 19711 231
= 19710 1
+ 274 13204
+ 584 231
+ 51 1204
= 19715 19716
+ 591 8
+ 5 3375
= 19718 19719
all 19720
spec 34 274 3159
spec 19721 51 19722
spec 19717 584 19723
+ 274 2593
+ 584 12295
= 19726 1204
refl 19725
law 19728
subst 19727 2593 13204 13210 19729
+ 19704 1
+ 584 3375
= 19731 19732
+ 10486 1
= 19734 19718
all 19735
spec 23 274 3159
spec 19736 584 19737
spec 19733 51 19738
subst 19713 19725 19714 19730 19739
subst 19713 19714 19699 19724 19740
refl 19709
law 19742
subst 19712 19708 19699 19741 19743
+ 19705 1
+ 51 19731
= 19745 19746
spec 15408 19698 15409
spec 19747 51 19748
subst 19707 19709 19700 19744 19749
s 19699
= 1 19706
+ 19699 0
s 19753
+ 19705 0
s 19755
= 19756 193
add0 19699
law 19758
refl 19754
law 19760
subst 19757 19753 19699 19759 19761
addS 19699 0
law 19763
subst 19707 19754 19751 19762 19764
refl 19703
law 19766
subst 19752 19703 19751 19765 19767
= 19692 1
+ 13204 274
+ 13296 584
= 19771 1
+ 51 13894
+ 51 19271
= 19774 231
spec 13208 274 13209
refl 19773
law 19777
subst 19775 13894 19698 19776 19778
+ 13296 1
+ 51 3375
= 19780 19781
spec 15408 584 15409
spec 19782 274 19783
subst 19772 19773 19699 19779 19784
= 19692 11002
refl 19690
law 19787
subst 19786 861 13204 13225 19788
subst 19769 19770 19699 19785 19789
subst 19694 19690 19699 19790 19696
subst 19702 19751 19703 19768 19791
subst 19702 19703 19700 19750 19792
subst 19701 19691 19700 19793 19696
+ 13204 11000
+ 13296 13204
= 19796 1
+ 584 11000
+ 51 19798
+ 591 13204
+ 51 19800
= 19801 231
= 19800 1
+ 591 231
= 19804 19781
+ 762 8
+ 5 9494
= 19806 19807
all 19808
spec 34 584 3159
spec 19809 51 19810
spec 19805 274 19811
subst 19803 19773 19699 19779 19812
refl 19799
law 19814
subst 19802 19798 19699 19813 19815
spec 19782 11000 19783
subst 19797 19799 19700 19816 19817
+ 13204 635
+ 13296 861
= 19820 19780
refl 19819
law 19822
subst 19821 635 11000 11020 19823
+ 1 861
= 19392 19825
refl 19390
law 19827
subst 19826 861 13204 13225 19828
subst 19689 19819 19795 19824 19829
subst 19689 19795 19700 19818 19830
subst 19689 19700 19691 19794 19831
subst 19689 19691 1038 19697 19832
mp 19391 19688 19833
mp 14746 19834 15529
spec 13656 5 13657
mp 1920 19836 3159
mp 19389 19835 19837
* 1143 112
s 19839
+ 19840 1
= 19841 2023
imp 19842 89
all 19843
imp 19844 89
+ 2028 19839
= 17 19846
imp 19847 89
all 19848
imp 19849 89
imp 19850 89
imp 19845 19851
imp 19852 89
imp 19853 89
imp 2020 19854
imp 19855 89
imp 19856 89
imp 254 19857
imp 19858 89
imp 19859 89
all 19860
imp 19861 89
imp 19862 89
all 19863
imp 19864 89
imp 14954 19865
spec 984 274 3159
spec 19866 1 19867
mp 14212 19868 3159
mp 19363 19838 19869
* 6147 1073
* 19871 1786
= 19872 1
* 5 19334
* 19874 127
* 861 19875
* 1073 1
* 19877 112
* 635 19878
+ 19876 19879
* 17 1073
* 19881 274
* 1038 19882
* 14292 127
* 861 19884
+ 19883 19885
= 19886 1
+ 6138 11760
+ 12369 12101
= 19889 13717
= 1 762
= 1 19692
subst 19892 19690 591 3159 19788
refl 591
law 19894
subst 19891 591 19690 19893 19895
= 19889 1
+ 3713 11192
+ 17 19898
+ 17 19899
* 19691 17
* 19693 112
= 1 19902
= 19902 1
* 19700 17
+ 51 19705
* 19906 112
= 19907 1
* 19699 17
+ 3750 19909
* 19705 112
+ 3761 19911
= 19912 1
+ 17 19909
+ 112 19911
= 19915 113
= 19911 1
* 19698 17
+ 3750 19918
* 19704 112
+ 3761 19920
= 19921 1
+ 17 19918
+ 112 19920
= 19924 113
= 19920 1
+ 3819 11062
+ 3829 4704
= 19928 1
+ 3713 11062
+ 3723 4704
= 19931 3728
refl 19930
law 19933
subst 19932 11062 11192 11197 19934
= 19928 13385
refl 19927
law 19937
subst 19936 3819 3713 14348 19938
subst 19929 19930 19898 19935 19939
* 19704 1
+ 13336 11194
= 19941 19942
spec 14484 584 14485
spec 19943 17 19944
subst 19926 19927 19898 19940 19945
refl 19923
law 19947
subst 19925 19918 19898 19946 19948
+ 1 19920
= 19921 19950
refl 19919
law 19952
subst 19951 3750 17 13387 19953
subst 19922 19923 19899 19949 19954
* 19705 1
+ 55 19941
= 19956 19957
spec 6086 19698 6087
spec 19958 17 19959
subst 19917 19919 19899 19955 19960
refl 19914
law 19962
subst 19916 19909 19899 19961 19963
+ 1 19911
= 19912 19965
refl 19910
law 19967
subst 19966 3750 17 13387 19968
subst 19913 19914 19900 19964 19969
* 19906 1
+ 55 19956
= 19971 19972
spec 6086 19699 6087
spec 19973 17 19974
subst 19908 19910 19900 19970 19975
= 19902 2749
refl 19901
law 19978
subst 19977 19691 19700 19793 19979
subst 19904 19905 19900 19976 19980
subst 19903 19901 19900 19981 19979
+ 17 3713
+ 13322 19983
+ 112 3723
+ 13324 19985
= 19986 1
+ 11192 19983
+ 17 19988
+ 11273 19985
+ 112 19990
= 19991 113
= 19990 1
+ 11192 3713
+ 17 19994
+ 11273 3723
+ 112 19996
= 19997 113
+ 11273 1
+ 1 11273
= 19999 20000
spec 15 11192 3159
spec 20001 3713 20002
refl 19995
law 20004
subst 19998 19994 19898 20003 20005
+ 11273 113
+ 112 19999
= 20007 20008
* 127 762
+ 20010 8
+ 20010 1
+ 5 20012
= 20011 20013
all 20014
spec 34 11192 3159
spec 20015 17 20016
spec 20009 3713 20017
subst 19993 19995 19899 20006 20018
refl 19989
law 20020
subst 19992 19988 19899 20019 20021
+ 13324 1
= 20023 20008
spec 5517 11192 5518
spec 20024 19983 20025
subst 19987 19989 19900 20022 20026
+ 13322 11760
+ 13324 12101
= 20029 20023
= 12101 1
* 11000 17
* 13204 112
= 20033 1
+ 3750 3819
+ 3761 3829
= 20036 1
+ 17 3819
+ 112 3829
= 20039 113
refl 20038
law 20041
subst 20040 3819 3713 14348 20042
+ 1 3829
= 20036 20044
refl 20035
law 20046
subst 20045 3750 17 13387 20047
subst 20037 20038 19983 20043 20048
* 13204 1
+ 55 13336
= 20050 20051
spec 6086 274 6087
spec 20052 17 20053
subst 20034 20035 19983 20049 20054
= 12101 2749
refl 11760
law 20057
subst 20056 635 11000 11020 20058
subst 20031 20032 19983 20055 20059
refl 20028
law 20061
subst 20030 11760 19983 20060 20062
+ 1 12101
= 19889 20064
refl 19888
law 20066
subst 20065 6138 13322 13402 20067
subst 19897 20028 19984 20063 20068
subst 19897 19984 19900 20027 20069
subst 19897 19900 19901 19982 20070
subst 19890 19690 591 19896 20071
* 1038 1
+ 20073 19885
= 20074 19889
= 1 19882
+ 584 635
= 20077 591
imp 9444 1202
imp 9151 18776
imp 20080 89
imp 20081 89
imp 9450 20082
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
imp 20087 89
all 20088
imp 20089 89
imp 20090 89
all 20091
imp 20092 89
imp 20093 89
all 20094
imp 20095 89
imp 9449 20096
imp 20097 89
imp 20079 20098
imp 20099 89
+ 591 861
= 20101 762
* 70 274
= 20103 112
imp 19404 20104
imp 1896 20105
imp 15444 20106
imp 20102 20107
imp 18932 20108
+ 762 1038
= 20110 795
= 2482 127
imp 19458 20112
imp 2316 20113
imp 15611 20114
imp 20111 20115
imp 18957 20116
all 20117
+ 795 1003
= 20119 994
imp 19524 3268
imp 1284 20121
imp 1247 20122
imp 20120 20123
imp 18989 20124
all 20125
all 20126
imp 1099 1286
imp 3405 20128
imp 9151 20129
imp 9450 20130
imp 19021 20131
all 20132
all 20133
all 20134
imp 12460 1202
imp 12492 1290
imp 20137 89
imp 20138 89
imp 10857 20139
imp 20140 89
imp 20141 89
imp 12468 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
all 20154
imp 20155 89
imp 12466 20156
imp 20157 89
imp 20136 20158
imp 20159 89
imp 9558 1543
imp 9534 20161
imp 9500 20162
imp 20160 20163
all 20164
all 20165
all 20166
all 20167
imp 12537 1202
imp 12578 1293
imp 20170 89
imp 20171 89
imp 12543 20172
imp 20173 89
imp 20174 89
all 20175
imp 20176 89
imp 20177 89
all 20178
imp 20179 89
imp 20180 89
all 20181
imp 20182 89
imp 20183 89
all 20184
imp 20185 89
imp 12542 20186
imp 20187 89
imp 20169 20188
imp 20189 89
= 1133 1219
imp 9641 1544
imp 20191 20192
imp 20190 20193
all 20194
all 20195
all 20196
all 20197
all 20198
spec 1553 591 3159
spec 20199 584 20200
spec 20168 127 20201
spec 20135 635 20202
spec 20127 17 20203
spec 20118 5 20204
spec 20109 19334 20205
mp 20100 20206 3159
= 20101 1
subst 19892 19690 19699 19790 19788
= 20101 3375
refl 20077
law 20211
subst 20210 635 11000 11020 20212
subst 20208 19798 19699 19813 20213
subst 20208 19699 19690 20209 20214
subst 20208 19690 591 3159 20215
mp 20078 20207 20216
mp 1896 20217 3159
mp 1920 20218 3159
mp 19363 20219 19869
refl 19875
law 20221
subst 20076 19875 17 20220 20222
* 861 1
+ 12369 20224
= 20225 19889
= 1 19884
= 19690 591
imp 12754 3225
imp 12785 3272
imp 20230 89
imp 20231 89
imp 9151 20232
imp 20233 89
imp 20234 89
imp 12761 20235
imp 20236 89
imp 20237 89
all 20238
imp 20239 89
imp 20240 89
all 20241
imp 20242 89
imp 20243 89
all 20244
imp 20245 89
imp 20246 89
all 20247
imp 20248 89
imp 12759 20249
imp 20250 89
imp 20229 20251
imp 20252 89
imp 12838 1202
imp 12869 1290
imp 20255 89
imp 20256 89
imp 9534 20257
imp 20258 89
imp 20259 89
imp 12845 20260
imp 20261 89
imp 20262 89
all 20263
imp 20264 89
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
all 20269
imp 20270 89
imp 20271 89
all 20272
imp 20273 89
imp 12843 20274
imp 20275 89
imp 20254 20276
imp 20277 89
= 19692 762
* 19405 127
= 20280 112
imp 14954 20281
imp 14746 20282
imp 15444 20283
imp 20279 20284
imp 20278 20285
imp 12931 6906
imp 12962 6954
imp 20288 89
imp 20289 89
imp 9641 20290
imp 20291 89
imp 20292 89
imp 12938 20293
imp 20294 89
imp 20295 89
all 20296
imp 20297 89
imp 20298 89
all 20299
imp 20300 89
imp 20301 89
all 20302
imp 20303 89
imp 20304 89
all 20305
imp 20306 89
imp 12936 20307
imp 20308 89
imp 20287 20309
imp 20310 89
+ 1003 591
= 20312 795
= 1639 127
imp 13628 20314
imp 7198 20315
imp 15611 20316
imp 20313 20317
imp 20311 20318
all 20319
imp 13026 6985
imp 13057 7033
imp 20322 89
imp 20323 89
imp 10412 20324
imp 20325 89
imp 20326 89
imp 13033 20327
imp 20328 89
imp 20329 89
all 20330
imp 20331 89
imp 20332 89
all 20333
imp 20334 89
imp 20335 89
all 20336
imp 20337 89
imp 20338 89
all 20339
imp 20340 89
imp 13031 20341
imp 20342 89
imp 20321 20343
imp 20344 89
+ 1143 762
= 20346 994
imp 15498 2483
imp 7418 20348
imp 1247 20349
imp 20347 20350
imp 20345 20351
all 20352
all 20353
= 10607 1576
imp 20355 89
all 20356
imp 20357 89
imp 20358 7129
= 10366 1256
imp 20360 89
all 20361
imp 20362 89
= 14972 1211
imp 14997 7204
imp 20365 89
imp 20366 89
imp 10653 20367
imp 20368 89
imp 20369 89
imp 20364 20370
imp 20371 89
imp 20372 89
all 20373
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
imp 20363 20384
imp 20385 89
imp 20359 20386
imp 20387 89
imp 1099 3268
imp 12785 20389
imp 9151 20390
imp 12761 20391
imp 20388 20392
all 20393
all 20394
all 20395
= 10812 1257
imp 20397 89
all 20398
imp 20399 89
imp 20400 1202
= 10607 1219
imp 20402 89
all 20403
imp 20404 89
= 15048 6694
imp 10857 19609
imp 20407 89
imp 20408 89
imp 20406 20409
imp 20410 89
imp 20411 89
all 20412
imp 20413 89
imp 20414 89
all 20415
imp 20416 89
imp 20417 89
all 20418
imp 20419 89
imp 20420 89
all 20421
imp 20422 89
imp 20405 20423
imp 20424 89
imp 20401 20425
imp 20426 89
imp 12869 1543
imp 9534 20428
imp 12845 20429
imp 20427 20430
all 20431
all 20432
all 20433
all 20434
spec 20199 861 20200
spec 20435 112 20436
spec 20396 274 20437
spec 20354 17 20438
spec 20320 1073 20439
spec 20286 1 20440
mp 20253 20441 3159
mp 20228 20442 3159
mp 1896 20443 3159
mp 19389 20444 19837
mp 14212 20445 3159
refl 19878
law 20447
subst 20227 19878 17 20446 20448
subst 20226 17 19878 20449 20067
subst 20075 17 19875 20223 20450
subst 19887 19888 6147 20072 20451
* 1 2812
* 5 869
* 1 20454
* 274 584
* 112 20456
* 5 20457
* 1 20458
* 5 3723
* 1 20460
* 1 3746
* 127 274
* 5 20463
* 1 20464
* 127 20456
* 5 20466
* 1 20467
* 5 11379
* 1 20469
+ 20468 20470
+ 20465 20471
+ 20462 20472
+ 20461 20473
+ 20459 20474
+ 20455 20475
+ 20453 20476
= 1 19886
+ 20459 20461
+ 20455 20479
+ 20453 20480
+ 20473 20481
* 17 20456
* 5 20483
* 584 591
* 274 20485
* 17 20486
* 5 20487
+ 20488 14300
+ 20484 20489
+ 14297 20490
* 17 11379
* 5 20492
* 127 20485
* 17 20494
* 5 20495
* 17 4018
* 5 20497
+ 20496 20498
+ 20493 20499
+ 12659 20500
+ 20491 20501
= 20502 1
+ 20461 20472
+ 20459 20504
+ 20455 20505
+ 20453 20506
+ 20462 20507
+ 20498 20490
+ 20496 20509
+ 20493 20510
+ 12659 20511
+ 14297 20512
= 20513 1
+ 20462 20506
+ 20453 20515
+ 14297 20511
+ 12659 20517
+ 12659 1
= 20518 20519
= 20517 1
+ 20462 20505
+ 20455 20522
+ 14297 20510
+ 20493 20524
+ 20493 1
= 20525 20526
= 20524 1
+ 20462 20504
+ 20459 20529
+ 14297 20509
+ 20496 20531
+ 20496 1
= 20532 20533
+ 20498 1
+ 14297 20535
+ 14297 1
+ 20498 20537
= 20536 20538
+ 14319 8
+ 5 14321
= 20540 20541
all 20542
spec 34 20462 3159
spec 20543 20461 20544
spec 20539 20472 20545
refl 20530
law 20547
subst 20534 20529 20474 20546 20548
+ 14297 20533
+ 20496 20537
= 20550 20551
spec 20543 20459 20544
spec 20552 20504 20553
subst 20528 20530 20475 20549 20554
refl 20523
law 20556
subst 20527 20522 20475 20555 20557
+ 14297 20526
+ 20493 20537
= 20559 20560
spec 20543 20455 20544
spec 20561 20505 20562
subst 20521 20523 20476 20558 20563
refl 20516
law 20565
subst 20520 20515 20476 20564 20566
+ 14297 20519
+ 12659 20537
= 20568 20569
spec 20543 20453 20544
spec 20570 20506 20571
subst 20514 20516 20477 20567 20572
+ 20472 20481
+ 20462 20574
+ 20490 20501
+ 14297 20576
= 20577 20537
= 20576 1
+ 20461 20471
+ 20459 20580
+ 20455 20581
+ 20453 20582
+ 20465 20583
+ 20498 20489
+ 20496 20585
+ 20493 20586
+ 12659 20587
+ 20484 20588
= 20589 1
+ 20465 20582
+ 20453 20591
+ 20484 20587
+ 12659 20593
= 20594 20519
= 20593 1
+ 20465 20581
+ 20455 20597
+ 20484 20586
+ 20493 20599
= 20600 20526
= 20599 1
+ 20465 20580
+ 20459 20603
+ 20484 20585
+ 20496 20605
= 20606 20533
+ 20484 20535
+ 20484 1
+ 20498 20609
= 20608 20610
* 112 20485
* 17 20612
+ 20613 8
+ 20613 1
+ 5 20615
= 20614 20616
all 20617
spec 34 20465 3159
spec 20618 20461 20619
spec 20611 20471 20620
refl 20604
law 20622
subst 20607 20603 20504 20621 20623
+ 20484 20533
+ 20496 20609
= 20625 20626
spec 20618 20459 20619
spec 20627 20580 20628
subst 20602 20604 20505 20624 20629
refl 20598
law 20631
subst 20601 20597 20505 20630 20632
+ 20484 20526
+ 20493 20609
= 20634 20635
spec 20618 20455 20619
spec 20636 20581 20637
subst 20596 20598 20506 20633 20638
refl 20592
law 20640
subst 20595 20591 20506 20639 20641
+ 20484 20519
+ 12659 20609
= 20643 20644
spec 20618 20453 20619
spec 20645 20582 20646
subst 20590 20592 20507 20642 20647
+ 20471 20481
+ 20465 20649
+ 20489 20501
+ 20484 20651
= 20652 20609
= 20651 1
+ 20461 20470
+ 20459 20655
+ 20455 20656
+ 20453 20657
+ 20468 20658
+ 20498 14300
+ 20496 20660
+ 20493 20661
+ 12659 20662
+ 20488 20663
= 20664 1
+ 20468 20657
+ 20453 20666
+ 20488 20662
+ 12659 20668
= 20669 20519
= 20668 1
+ 20468 20656
+ 20455 20672
+ 20488 20661
+ 20493 20674
= 20675 20526
= 20674 1
+ 20468 20655
+ 20459 20678
+ 20488 20660
+ 20496 20680
= 20681 20533
+ 20488 20535
+ 20488 1
+ 20498 20684
= 20683 20685
* 591 762
* 584 20687
* 112 20688
* 17 20689
+ 20690 8
+ 20690 1
+ 5 20692
= 20691 20693
all 20694
spec 34 20468 3159
spec 20695 20461 20696
spec 20686 20470 20697
refl 20679
law 20699
subst 20682 20678 20580 20698 20700
+ 20488 20533
+ 20496 20684
= 20702 20703
spec 20695 20459 20696
spec 20704 20655 20705
subst 20677 20679 20581 20701 20706
refl 20673
law 20708
subst 20676 20672 20581 20707 20709
+ 20488 20526
+ 20493 20684
= 20711 20712
spec 20695 20455 20696
spec 20713 20656 20714
subst 20671 20673 20582 20710 20715
refl 20667
law 20717
subst 20670 20666 20582 20716 20718
+ 20488 20519
+ 12659 20684
= 20720 20721
spec 20695 20453 20696
spec 20722 20657 20723
subst 20665 20667 20583 20719 20724
+ 20470 20481
+ 20468 20726
+ 14300 20501
+ 20488 20728
= 20729 20684
= 20728 1
+ 20470 20480
+ 20453 20732
+ 14300 20500
+ 12659 20734
= 20735 20519
= 20734 1
+ 20470 20479
+ 20455 20738
+ 14300 20499
+ 20493 20740
= 20741 20526
= 20740 1
+ 20470 20461
+ 20459 20744
+ 14300 20498
+ 20496 20746
= 20747 20533
+ 14300 1
+ 1 14300
= 20749 20750
spec 15 20470 3159
spec 20751 20461 20752
refl 20745
law 20754
subst 20748 20744 20655 20753 20755
+ 14300 20533
+ 20496 20749
= 20757 20758
* 112 14307
* 17 20760
+ 20761 8
+ 20761 1
+ 5 20763
= 20762 20764
all 20765
spec 34 20470 3159
spec 20766 20459 20767
spec 20759 20461 20768
subst 20743 20745 20656 20756 20769
refl 20739
law 20771
subst 20742 20738 20656 20770 20772
+ 14300 20526
+ 20493 20749
= 20774 20775
spec 20766 20455 20767
spec 20776 20479 20777
subst 20737 20739 20657 20773 20778
refl 20733
law 20780
subst 20736 20732 20657 20779 20781
+ 14300 20519
+ 12659 20749
= 20783 20784
spec 20766 20453 20767
spec 20785 20480 20786
subst 20731 20733 20658 20782 20787
refl 20727
law 20789
subst 20730 20726 20658 20788 20790
+ 20489 1
+ 20488 20749
= 20792 20793
+ 20690 5
+ 20795 1
= 20796 20691
all 20797
spec 23 20468 3159
spec 20798 20470 20799
spec 20794 20481 20800
subst 20654 20727 20659 20791 20801
subst 20654 20659 20583 20725 20802
refl 20650
law 20804
subst 20653 20649 20583 20803 20805
+ 20490 1
+ 20484 20792
= 20807 20808
+ 20613 5
+ 20810 1
= 20811 20614
all 20812
spec 23 20465 3159
spec 20813 20471 20814
spec 20809 20481 20815
subst 20579 20650 20584 20806 20816
subst 20579 20584 20507 20648 20817
refl 20575
law 20819
subst 20578 20574 20507 20818 20820
+ 20491 1
+ 14297 20807
= 20822 20823
+ 14319 5
+ 20825 1
= 20826 20540
all 20827
spec 23 20462 3159
spec 20828 20472 20829
spec 20824 20481 20830
subst 20503 20575 20508 20821 20831
subst 20503 20508 20477 20573 20832
+ 20473 19879
+ 20491 19885
= 20835 20822
= 19885 1
+ 20453 20461
* 11000 20838
+ 12659 20498
* 13204 20840
= 20841 1
+ 20455 20459
+ 20838 20843
+ 20493 20496
+ 20840 20845
= 20846 1
+ 20461 20843
+ 20453 20848
+ 20498 20845
+ 12659 20850
= 20851 20519
= 20850 1
+ 20461 20459
+ 20455 20854
+ 20498 20496
+ 20493 20856
= 20857 20526
+ 1 20498
= 20535 20859
spec 15 20461 3159
spec 20860 20459 20861
refl 20855
law 20863
subst 20858 20854 20479 20862 20864
+ 20498 20526
+ 20493 20535
= 20866 20867
* 112 4060
* 17 20869
+ 20870 8
+ 20870 1
+ 5 20872
= 20871 20873
all 20874
spec 34 20461 3159
spec 20875 20455 20876
spec 20868 20459 20877
subst 20853 20855 20480 20865 20878
refl 20849
law 20880
subst 20852 20848 20480 20879 20881
+ 20840 1
+ 12659 20535
= 20883 20884
* 17 869
+ 20886 5
+ 20887 1
+ 20886 8
= 20888 20889
all 20890
spec 23 20453 3159
spec 20891 20461 20892
spec 20885 20843 20893
subst 20847 20849 20481 20882 20894
* 51 20838
* 274 20838
+ 20896 20897
* 51 20840
* 584 20840
+ 20899 20900
= 20901 1
+ 20838 20897
+ 20840 20900
= 20904 20883
= 20900 1
* 274 20453
* 274 20461
+ 20907 20908
* 584 12659
* 584 20498
+ 20910 20911
= 20912 1
+ 20455 20908
+ 20493 20911
= 20915 20526
= 20911 1
* 274 20460
* 1 20918
* 584 20497
* 5 20920
= 20921 59
= 20920 1
* 274 3723
* 5 20924
* 584 4018
* 17 20926
= 20927 70
= 20926 1
* 869 584
* 11379 1
* 127 13336
= 20931 20932
spec 5384 274 5385
spec 20933 584 20934
* 3055 584
* 5277 591
= 20937 5255
spec 14346 112 14347
refl 20936
law 20940
subst 20938 3055 869 20939 20941
= 1 20937
* 5277 1
* 584 4489
= 20944 20945
spec 14359 112 14360
spec 20946 584 20947
subst 20943 20936 20924 20948 20941
subst 20929 20936 20930 20942 20949
subst 20929 20930 20457 20935 20950
refl 20925
law 20952
subst 20928 20924 20457 20951 20953
* 275 3723
spec 14370 3723 14371
* 5380 3723
* 11062 4018
* 1 4018
= 20958 20959
refl 20957
law 20961
subst 20960 5380 275 14377 20962
= 1 20958
spec 14384 3723 14385
subst 20964 20957 20918 20965 20962
subst 20923 20957 20955 20963 20966
subst 20923 20955 20925 20956 20967
subst 20923 20925 20458 20954 20968
refl 20919
law 20970
subst 20922 20918 20458 20969 20971
* 4003 20460
* 2406 1
* 5 13336
= 20974 20975
spec 85 274 5365
spec 20976 20460 20977
* 4002 20460
* 3867 20497
* 1 20497
= 20980 20981
spec 14346 1 14347
refl 20979
law 20984
subst 20982 4002 4003 20983 20985
= 1 20980
spec 14359 1 14360
spec 12724 20460 20988
subst 20987 20979 20908 20989 20985
subst 20917 20979 20973 20986 20990
subst 20917 20973 20919 20978 20991
subst 20917 20919 20459 20972 20992
refl 20914
law 20994
subst 20916 20908 20459 20993 20995
+ 1 20911
= 20912 20997
= 20910 1
* 274 2812
* 1 21000
* 584 5917
* 5 21002
= 21003 59
= 21002 1
* 5 3055
* 17 5277
= 21007 70
refl 21006
law 21009
subst 21008 3055 869 20939 21010
* 275 112
spec 14370 112 14371
* 5380 112
* 11062 127
= 21015 5369
refl 21014
law 21017
subst 21016 5380 275 14377 21018
= 1 21015
spec 14384 112 14385
subst 21020 21014 21000 21021 21018
subst 21005 21014 21012 21019 21022
subst 21005 21012 21006 21013 21023
subst 21005 21006 20454 21011 21024
refl 21001
law 21026
subst 21004 21000 20454 21025 21027
* 4003 2812
spec 20976 2812 20977
* 4002 2812
* 3867 5917
* 1 5917
= 21032 21033
refl 21031
law 21035
subst 21034 4002 4003 20983 21036
= 1 21032
spec 12724 2812 20988
subst 21038 21031 20907 21039 21036
subst 20999 21031 21029 21037 21040
subst 20999 21029 21001 21030 21041
subst 20999 21001 20455 21028 21042
refl 20909
law 21044
subst 20998 20907 20455 21043 21045
subst 20913 20914 20843 20996 21046
* 584 20519
+ 20910 13336
= 21048 21049
spec 14518 20453 14519
spec 21050 20461 21051
subst 20906 20909 20843 21047 21052
refl 20903
law 21054
subst 20905 20897 20843 21053 21055
+ 1 20900
= 20901 21057
= 20899 1
* 51 20453
* 51 20461
+ 21060 21061
* 51 12659
* 51 20498
+ 21063 21064
= 21065 1
+ 20453 21061
+ 12659 21064
= 21068 20519
spec 56 20461 3159
refl 21067
law 21071
subst 21069 21061 20461 21070 21072
+ 1 21064
= 21065 21074
spec 56 20453 3159
refl 21062
law 21077
subst 21075 21060 20453 21076 21078
subst 21066 21067 20838 21073 21079
* 51 20519
+ 21063 55
= 21081 21082
* 51 8
+ 240 55
= 21084 21085
all 21086
spec 74 51 3159
spec 21087 20453 21088
spec 21083 20461 21089
subst 21059 21062 20838 21080 21090
refl 20898
law 21092
subst 21058 20896 20838 21091 21093
subst 20902 20903 20844 21056 21094
spec 20052 20838 20053
subst 20842 20898 20844 21095 21096
subst 20842 20844 20481 20895 21097
* 11000 19878
* 13204 19884
= 21100 20050
= 19884 1
* 1 2406
+ 64 21103
* 21104 112
* 14555 127
= 21106 1
* 64 112
* 21103 112
+ 21108 21109
* 14325 127
+ 12662 21111
= 21112 1
+ 20453 21109
+ 12659 21111
= 21115 20519
= 21111 1
* 2406 112
* 1 21118
* 14324 127
* 5 21120
= 21121 59
= 21120 1
* 5 3829
* 17 4538
= 21125 70
spec 11195 112 11196
refl 21124
law 21128
subst 21126 3829 3723 21127 21129
spec 16122 112 16123
subst 21123 21124 20460 21130 21131
refl 21119
law 21133
subst 21122 21118 20460 21132 21134
* 14325 1
* 5 16120
= 21136 21137
spec 85 2406 5365
spec 21138 112 21139
subst 21117 21119 20461 21135 21140
refl 21114
law 21142
subst 21116 21109 20461 21141 21143
+ 1 21111
= 21112 21145
* 9997 1
* 5 70
= 21147 21148
spec 85 5 5365
spec 21149 112 21150
refl 21110
law 21152
subst 21146 21108 20453 21151 21153
subst 21113 21114 20838 21144 21154
* 14555 1
+ 21147 21136
= 21156 21157
+ 10007 5
* 21159 1
+ 12663 59
= 21160 21161
all 21162
spec 80 64 3159
spec 21163 21103 21164
spec 21158 112 21165
subst 21107 21110 20838 21155 21166
= 19884 5369
= 14292 1
+ 5 2406
* 21170 1
= 14626 1
+ 59 20974
= 14631 1
+ 64 20974
= 14635 9998
= 14630 1
* 5 5235
= 14639 1
* 64 584
spec 21149 584 21150
= 14644 5255
= 70 6091
spec 66 5 3159
spec 21183 1 21184
refl 2482
law 21186
subst 21182 59 64 21185 21187
= 1 14644
spec 12669 1 12670
spec 84 584 21190
subst 21189 2482 21178 21191 21187
subst 21179 2482 21180 21188 21192
subst 21179 21180 21103 21181 21193
= 14655 70
refl 20975
law 21196
subst 21195 13336 5235 13340 21197
spec 16122 1 16123
subst 21177 20975 21178 21198 21199
subst 21177 21178 21103 21194 21200
refl 21175
law 21202
subst 21176 20974 21103 21201 21203
+ 1 14630
= 14631 21205
refl 21173
law 21207
subst 21206 59 64 21185 21208
subst 21174 21175 21104 21204 21209
* 14625 1
+ 70 16120
= 21211 21212
spec 14044 2406 14045
spec 21213 1 21214
subst 21172 21173 21104 21210 21215
= 14292 64
= 6147 1
* 13204 5
= 14681 1
+ 240 3867
= 14684 1
+ 5 3867
= 14687 25
refl 21223
law 21225
subst 21224 3867 2406 16129 21226
+ 1 14397
= 14684 21228
refl 21221
law 21230
subst 21229 240 5 3808 21231
subst 21222 21223 21170 21227 21232
spec 13394 5 13395
subst 21220 21221 21170 21233 21234
= 6147 6091
refl 1073
law 21237
subst 21236 861 13204 13225 21238
subst 21218 21219 21170 21235 21239
refl 19877
law 21241
subst 21217 1073 21170 21240 21242
subst 21169 21171 21104 21216 21243
subst 21168 19877 21104 21244 20448
subst 21102 21105 20838 21167 21245
refl 21099
law 21247
subst 21101 19878 20838 21246 21248
* 1 19884
= 19885 21250
refl 19879
law 21252
subst 21251 635 11000 11020 21253
subst 20837 21099 20839 21249 21254
subst 20837 20839 20481 21098 21255
refl 20834
law 21257
subst 20836 19879 20481 21256 21258
+ 1 19885
= 19886 21260
= 19883 1
+ 20462 20465
* 13204 21263
+ 14297 20484
* 13296 21265
= 21266 1
+ 21263 20471
+ 21265 1
+ 14297 20609
= 21269 21270
spec 20828 20465 20829
spec 21271 20471 21272
* 51 21263
* 584 21263
+ 21274 21275
* 51 21265
* 591 21265
+ 21277 21278
= 21279 1
+ 21263 21275
+ 21265 21278
= 21282 21269
= 21278 1
+ 20470 20468
spec 20751 20468 20752
* 584 20462
* 584 20465
+ 21287 21288
* 591 14297
* 591 20484
+ 21290 21291
= 21292 1
+ 20470 21288
+ 14300 21291
= 21295 20749
= 21291 1
* 584 20464
* 1 21298
* 591 20483
* 5 21300
= 21301 59
= 21300 1
* 584 20463
* 5 21304
* 591 20456
* 17 21306
= 21307 70
= 21306 1
* 584 274
* 127 21310
* 591 584
* 274 21312
= 21313 4002
spec 11195 274 11196
refl 21311
law 21316
subst 21314 21310 20456 21315 21317
* 11379 274
* 14298 1
* 274 11194
= 21320 21321
spec 12725 584 12726
spec 21322 274 21323
* 5277 274
* 6030 584
= 21326 5235
spec 11195 127 11196
refl 21325
law 21329
subst 21327 5277 11379 21328 21330
= 1 21326
* 6030 1
* 591 4002
= 21333 21334
spec 16109 127 16110
spec 21335 274 21336
subst 21332 21325 21304 21337 21330
subst 21309 21325 21319 21331 21338
subst 21309 21319 21311 21324 21339
subst 21309 21311 20466 21318 21340
refl 21305
law 21342
subst 21308 21304 20466 21341 21343
* 2406 20463
spec 16122 20463 16123
* 3867 20463
* 14397 20456
* 1 20456
= 21348 21349
refl 21347
law 21351
subst 21350 3867 2406 16129 21352
= 1 21348
spec 16136 20463 16137
subst 21354 21347 21298 21355 21352
subst 21303 21347 21345 21353 21356
subst 21303 21345 21305 21346 21357
subst 21303 21305 20467 21344 21358
refl 21299
law 21360
subst 21302 21298 20467 21359 21361
* 5235 20464
* 830 1
* 5 11194
= 21364 21365
spec 85 584 5365
spec 21366 20464 21367
* 13336 20464
* 3879 20483
* 1 20483
= 21370 21371
refl 21369
law 21373
subst 21372 13336 5235 13340 21374
= 1 21370
spec 16109 1 16110
spec 14358 20464 21377
subst 21376 21369 21288 21378 21374
subst 21297 21369 21363 21375 21379
subst 21297 21363 21299 21368 21380
subst 21297 21299 20468 21362 21381
refl 21294
law 21383
subst 21296 21288 20468 21382 21384
+ 1 21291
= 21292 21386
= 21290 1
* 584 3746
* 1 21389
* 591 3713
* 5 21391
= 21392 59
= 21391 1
* 5 5277
= 14577 70
refl 21395
law 21397
subst 21396 5277 11379 21328 21398
* 2406 127
spec 16122 127 16123
* 3867 127
* 14397 274
= 21403 4003
refl 21402
law 21405
subst 21404 3867 2406 16129 21406
= 1 21403
spec 16136 127 16137
subst 21408 21402 21389 21409 21406
subst 21394 21402 21400 21407 21410
subst 21394 21400 21395 21401 21411
subst 21394 21395 20469 21399 21412
refl 21390
law 21414
subst 21393 21389 20469 21413 21415
* 5235 3746
spec 21366 3746 21367
* 13336 3746
* 3879 3713
* 1 3713
= 21420 21421
refl 21419
law 21423
subst 21422 13336 5235 13340 21424
= 1 21420
spec 14358 3746 21377
subst 21426 21419 21287 21427 21424
subst 21388 21419 21417 21425 21428
subst 21388 21417 21390 21418 21429
subst 21388 21390 20470 21416 21430
refl 21289
law 21432
subst 21387 21287 20470 21431 21433
subst 21293 21294 21285 21385 21434
* 591 20537
+ 21290 11194
= 21436 21437
* 762 8
+ 11069 14401
= 21439 21440
all 21441
spec 74 584 3159
spec 21442 20462 21443
spec 21438 20465 21444
subst 21284 21289 21285 21435 21445
subst 21284 21285 20471 21286 21446
refl 21281
law 21448
subst 21283 21275 20471 21447 21449
+ 1 21278
= 21279 21451
= 21277 1
* 51 20462
* 51 20465
+ 21454 21455
* 51 14297
* 51 20484
+ 21457 21458
= 21459 1
+ 20462 21455
+ 14297 21458
= 21462 20537
spec 56 20465 3159
refl 21461
law 21465
subst 21463 21455 20465 21464 21466
+ 1 21458
= 21459 21468
spec 56 20462 3159
refl 21456
law 21471
subst 21469 21454 20462 21470 21472
subst 21460 21461 21263 21467 21473
* 51 20537
+ 21457 55
= 21475 21476
spec 21087 20462 21088
spec 21477 20465 21478
subst 21453 21456 21263 21474 21479
refl 21276
law 21481
subst 21452 21274 21263 21480 21482
subst 21280 21281 21268 21450 21483
spec 13394 21263 13395
subst 21267 21276 21268 21484 21485
subst 21267 21268 20473 21273 21486
* 13204 19875
* 13296 19882
= 21489 13392
= 19882 1
* 1 275
+ 64 21492
* 21493 127
+ 9997 15910
* 21495 274
= 21496 1
* 64 127
* 21492 127
+ 21498 21499
* 15910 274
+ 14560 21501
= 21502 1
+ 20462 21499
+ 14297 21501
= 21505 20537
= 21501 1
* 275 127
* 1 21508
* 11192 274
* 5 21510
= 21511 59
= 21510 1
* 5 12378
* 17 21310
= 21515 70
spec 14346 127 14347
refl 21514
law 21518
subst 21516 12378 20463 21517 21519
spec 14370 127 14371
subst 21513 21514 20464 21520 21521
refl 21509
law 21523
subst 21512 21508 20464 21522 21524
* 15910 1
* 5 13327
= 21526 21527
spec 85 275 5365
spec 21528 127 21529
subst 21507 21509 20465 21525 21530
refl 21504
law 21532
subst 21506 21499 20465 21531 21533
+ 1 21501
= 21502 21535
spec 21149 127 21150
refl 21500
law 21538
subst 21536 21498 20462 21537 21539
subst 21503 21504 21263 21534 21540
* 21495 1
+ 21147 21526
= 21542 21543
spec 21163 21492 21164
spec 21544 127 21545
subst 21497 21500 21263 21541 21546
= 19882 4003
= 19881 1
+ 1 4003
* 5 21550
* 17 21170
= 21552 1
* 5 4003
+ 59 21554
* 17 2406
+ 69 21556
= 21557 1
+ 64 21554
+ 9997 21556
= 21560 9998
= 21556 1
* 64 274
spec 21149 274 21150
= 14283 5235
refl 1639
law 21566
subst 21565 59 64 21185 21567
= 1 14283
spec 84 274 21190
subst 21569 1639 21554 21570 21567
subst 21562 1639 21563 21568 21571
subst 21562 21563 21492 21564 21572
refl 21559
law 21574
subst 21561 21554 21492 21573 21575
+ 1 21556
= 21557 21577
refl 21555
law 21579
subst 21578 59 64 21185 21580
subst 21558 21559 21493 21576 21581
spec 14029 1 14030
spec 72 4003 21583
subst 21553 21555 21493 21582 21584
= 19881 70
= 1073 1
* 11000 1
= 21219 1
+ 55 4002
= 21221 1
+ 1 4002
= 21223 8
refl 21592
law 21594
subst 21593 4002 4003 20983 21595
+ 1 3867
= 21221 21597
spec 56 1 3159
refl 21590
law 21600
subst 21598 55 1 21599 21601
subst 21591 21592 21550 21596 21602
spec 20052 1 20053
subst 21589 21590 21550 21603 21604
= 1073 64
refl 19334
law 21607
subst 21606 635 11000 11020 21608
subst 21587 21588 21550 21605 21609
refl 19874
law 21611
subst 21586 19334 21550 21610 21612
subst 21549 21551 21493 21585 21613
subst 21548 19874 21493 21614 20222
subst 21491 21494 21263 21547 21615
refl 21488
law 21617
subst 21490 19875 21263 21616 21618
* 1 19882
= 19883 21620
refl 19876
law 21622
subst 21621 861 13204 13225 21623
subst 21262 21488 21264 21619 21624
subst 21262 21264 20473 21487 21625
refl 19880
law 21627
subst 21261 19876 20473 21626 21628
subst 19887 20834 20482 21259 21629
subst 19887 20482 20477 20833 21630
subst 20478 19880 20477 21631 21628
* 5 20456
* 1 21633
+ 21634 21103
+ 21492 21635
+ 64 21636
+ 112 127
* 21637 21638
* 17 20485
* 5 21640
+ 21641 14325
+ 15910 21642
+ 9997 21643
+ 127 274
* 21644 21645
= 21646 1
+ 20453 20462
+ 21648 20506
+ 12659 14297
+ 21650 20511
= 21651 1
+ 21650 1
= 21653 20569
spec 20891 20462 20892
spec 21654 20506 21655
subst 21652 20516 20477 20567 21656
* 64 21638
* 21636 21638
+ 21658 21659
* 9997 21645
* 21643 21645
+ 21661 21662
= 21663 1
+ 21648 21659
+ 21650 21662
= 21666 21653
= 21662 1
+ 20455 20465
+ 21669 20581
+ 20493 20484
+ 21671 20586
= 21672 1
+ 21671 1
= 21674 20635
* 112 14298
* 17 21676
+ 21677 5
+ 21678 1
+ 21677 8
= 21679 21680
all 21681
spec 23 20455 3159
spec 21682 20465 21683
spec 21675 20581 21684
subst 21673 20598 20506 20633 21685
* 21492 21638
* 21635 21638
+ 21687 21688
* 15910 21645
* 21642 21645
+ 21690 21691
= 21692 1
+ 21669 21688
+ 21671 21691
= 21695 21674
= 21691 1
+ 20459 20468
+ 21698 20655
+ 20496 20488
+ 21700 20660
= 21701 1
+ 21700 1
= 21703 20703
* 274 20687
* 112 21705
* 17 21706
+ 21707 5
+ 21708 1
+ 21707 8
= 21709 21710
all 21711
spec 23 20459 3159
spec 21712 20468 21713
spec 21704 20655 21714
subst 21702 20679 20581 20701 21715
* 21634 21638
* 21103 21638
+ 21717 21718
* 21641 21645
* 14325 21645
+ 21720 21721
= 21722 1
+ 21698 21718
+ 21700 21721
= 21725 21703
= 21721 1
* 21103 127
+ 21109 21728
+ 21111 14561
= 21730 1
+ 20461 21728
+ 20498 14561
= 21733 20535
= 14561 1
* 1 21400
= 14572 59
= 14571 1
subst 21738 21395 20469 21399 21401
refl 21736
law 21740
subst 21737 21400 20469 21739 21741
spec 21138 127 21139
subst 21735 21736 20470 21742 21743
refl 21732
law 21745
subst 21734 21728 20470 21744 21746
+ 1 14561
= 21730 21748
refl 21729
law 21750
subst 21749 21109 20461 21141 21751
subst 21731 21732 20655 21747 21752
* 14325 128
+ 21111 21136
= 21754 21755
* 14327 8
* 14327 5
+ 21758 14594
= 21757 21759
all 21760
spec 74 21103 3159
spec 21761 112 21762
spec 21756 127 21763
subst 21727 21729 20655 21753 21764
refl 21724
law 21766
subst 21726 21718 20655 21765 21767
+ 1 21721
= 21722 21769
= 21720 1
* 21634 112
* 21634 127
+ 21772 21773
* 21641 127
* 21641 274
+ 21775 21776
= 21777 1
+ 20459 21773
+ 20496 21776
= 21780 20533
= 21776 1
* 21633 127
* 1 21783
* 21640 274
* 5 21785
= 21786 59
= 21785 1
* 20456 127
* 5 21789
* 20485 274
* 17 21791
= 21792 70
= 21791 1
* 274 11379
* 584 14298
= 21796 1
* 20463 584
* 20456 1
* 274 13336
= 21799 21800
spec 12725 274 12726
spec 21801 584 21802
* 12378 584
* 21310 591
= 21805 5255
refl 21804
law 21807
subst 21806 12378 20463 21517 21808
= 1 21805
* 21310 1
* 584 4002
= 21811 21812
spec 14359 127 14360
spec 21813 584 21814
subst 21810 21804 21795 21815 21808
subst 21797 21804 21798 21809 21816
subst 21797 21798 20466 21803 21817
* 274 5277
* 584 6030
= 21820 13336
refl 21819
law 21822
subst 21821 5277 11379 21328 21823
* 20485 1
* 584 11194
= 21825 21826
spec 14359 584 14360
spec 21827 127 21828
subst 21794 21819 21795 21824 21829
subst 21794 21795 20466 21818 21830
refl 21790
law 21832
subst 21793 21789 20466 21831 21833
* 21640 1
* 17 21825
= 21835 21836
spec 12669 20456 12670
spec 21837 127 21838
subst 21788 21790 20467 21834 21839
refl 21784
law 21841
subst 21787 21783 20467 21840 21842
* 21641 1
* 5 21835
= 21844 21845
spec 85 21633 5365
spec 21846 127 21847
subst 21782 21784 20468 21843 21848
refl 21779
law 21850
subst 21781 21773 20468 21849 21851
+ 1 21776
= 21777 21853
= 21775 1
* 21633 112
* 1 21856
* 21640 127
* 5 21858
= 21859 59
= 21858 1
* 20456 112
* 5 21862
* 20485 127
* 17 21864
= 21865 70
= 21864 1
* 274 3829
* 584 4538
= 21869 13336
refl 21868
law 21871
subst 21870 3829 3723 21127 21872
spec 21827 112 21828
subst 21867 21868 20924 21873 21874
subst 21867 20924 20457 20951 21875
refl 21863
law 21877
subst 21866 21862 20457 21876 21878
spec 21837 112 21838
subst 21861 21863 20458 21879 21880
refl 21857
law 21882
subst 21860 21856 20458 21881 21883
spec 21846 112 21847
subst 21855 21857 20459 21884 21885
refl 21774
law 21887
subst 21854 21772 20459 21886 21888
subst 21778 21779 21698 21852 21889
* 21641 128
+ 21775 21844
= 21891 21892
* 112 20687
* 17 21894
* 21895 8
* 21895 5
* 21895 1
+ 21897 21898
= 21896 21899
all 21900
spec 74 21634 3159
spec 21901 112 21902
spec 21893 127 21903
subst 21771 21774 21698 21890 21904
refl 21719
law 21906
subst 21770 21717 21698 21905 21907
subst 21723 21724 21699 21768 21908
* 21642 1
+ 21844 21136
= 21910 21911
+ 21895 5
* 21913 1
+ 21898 59
= 21914 21915
all 21916
spec 80 21634 3159
spec 21917 21103 21918
spec 21912 21638 21919
subst 21697 21719 21699 21909 21920
subst 21697 21699 20581 21716 21921
refl 21694
law 21923
subst 21696 21688 20581 21922 21924
+ 1 21691
= 21692 21926
= 21690 1
* 21492 112
+ 21929 21499
* 15910 127
+ 21931 21501
= 21932 1
+ 20455 21499
+ 20493 21501
= 21935 20526
refl 21934
law 21937
subst 21936 21499 20465 21531 21938
= 21932 21535
= 21931 1
* 1 21012
* 11192 127
* 5 21943
= 21944 59
= 21943 1
subst 21946 21006 20454 21011 21013
refl 21942
law 21948
subst 21945 21012 20454 21947 21949
spec 21528 112 21529
subst 21941 21942 20455 21950 21951
refl 21930
law 21953
subst 21940 21929 20455 21952 21954
subst 21933 21934 21669 21939 21955
* 15910 128
+ 21931 21526
= 21957 21958
* 15917 8
* 15917 5
* 15917 1
+ 21961 21962
= 21960 21963
all 21964
spec 74 21492 3159
spec 21965 112 21966
spec 21959 127 21967
subst 21928 21930 21669 21956 21968
refl 21689
law 21970
subst 21927 21687 21669 21969 21971
subst 21693 21694 21670 21925 21972
* 21643 1
+ 21526 21910
= 21974 21975
+ 15917 5
* 21977 1
+ 21962 59
= 21978 21979
all 21980
spec 80 21492 3159
spec 21981 21635 21982
spec 21976 21638 21983
subst 21668 21689 21670 21973 21984
subst 21668 21670 20506 21686 21985
refl 21665
law 21987
subst 21667 21659 20506 21986 21988
+ 1 21662
= 21663 21990
= 21661 1
+ 21108 21498
+ 12662 14560
= 21994 1
+ 20453 21498
+ 12659 14560
= 21997 20519
refl 21996
law 21999
subst 21998 21498 20462 21537 22000
+ 1 14560
= 21994 22002
refl 21993
law 22004
subst 22003 21108 20453 21151 22005
subst 21995 21996 21648 22001 22006
* 9997 128
+ 12662 21147
= 22008 22009
* 10007 8
* 10007 5
+ 22012 12663
= 22011 22013
all 22014
spec 74 64 3159
spec 22015 112 22016
spec 22010 127 22017
subst 21992 21993 21648 22007 22018
refl 21660
law 22020
subst 21991 21658 21648 22019 22021
subst 21664 21665 21649 21989 22022
* 21644 1
+ 21147 21974
= 22024 22025
spec 21163 21636 21164
spec 22026 21638 22027
subst 21647 21660 21649 22023 22028
subst 21647 21649 20477 21657 22029
* 21637 992
* 21644 1786
= 22032 22024
spec 5443 112 5444
refl 22031
law 22035
subst 22033 992 21638 22034 22036
* 1 1786
= 19872 22038
= 19871 1
* 21170 21550
* 14625 21170
= 22042 1
+ 21493 21635
+ 21495 1
+ 15910 1
+ 9997 22046
= 22045 22047
+ 21159 1
+ 10007 8
= 22049 22050
all 22051
spec 23 64 3159
spec 22052 21492 22053
spec 22048 21635 22054
* 2406 21550
+ 21551 22056
* 14324 21170
+ 21552 22058
= 22059 1
+ 21493 22056
+ 21495 22058
= 22062 22045
= 22058 1
+ 21103 21634
+ 14325 1
+ 1 14325
= 22066 22067
spec 15 21103 3159
spec 22068 21634 22069
* 2406 4003
+ 20974 22071
* 14324 2406
+ 14630 22073
= 22074 1
+ 21103 22071
+ 14325 22073
= 22077 22066
= 22073 1
* 5 21349
* 5 20485
* 17 22081
= 22082 1
* 64 20456
spec 21149 20456 21150
* 59 20456
* 69 20485
* 1 20485
= 22087 22088
refl 22086
law 22090
subst 22089 59 64 21185 22091
= 1 22087
spec 84 20456 21190
subst 22093 22086 22080 22094 22091
subst 22083 22086 22084 22092 22095
subst 22083 22084 21634 22085 22096
* 584 4003
* 5 22098
* 591 2406
* 17 22100
= 22101 70
= 22100 1
* 1 21310
* 5 21312
= 22105 59
refl 22104
law 22107
subst 22106 21310 20456 21315 22108
* 5235 274
spec 21366 274 21367
* 13336 274
* 3879 584
= 22113 5235
refl 22112
law 22115
subst 22114 13336 5235 13340 22116
= 1 22113
spec 14358 274 21377
subst 22118 22112 22098 22119 22116
subst 22103 22112 22110 22117 22120
subst 22103 22110 22104 22111 22121
subst 22103 22104 21349 22109 22122
refl 22099
law 22124
subst 22102 22098 21349 22123 22125
spec 16122 4003 16123
subst 22079 22099 22080 22126 22127
subst 22079 22080 21634 22097 22128
refl 22076
law 22130
subst 22078 22071 21634 22129 22131
+ 1 22073
= 22074 22133
refl 22072
law 22135
subst 22134 20974 21103 21201 22136
subst 22075 22076 22065 22132 22137
* 14324 8
+ 14630 16120
= 22139 22140
* 4279 8
* 4279 5
+ 22143 14585
= 22142 22144
all 22145
spec 74 2406 3159
spec 22146 1 22147
spec 22141 4003 22148
subst 22064 22072 22065 22138 22149
subst 22064 22065 21635 22070 22150
refl 22061
law 22152
subst 22063 22056 21635 22151 22153
+ 1 22058
= 22059 22155
refl 22057
law 22157
subst 22156 21551 21493 21585 22158
subst 22060 22061 22044 22154 22159
spec 21213 21550 21214
subst 22043 22057 22044 22160 22161
subst 22043 22044 21637 22055 22162
* 21170 19334
* 14625 1073
= 22165 21211
refl 22164
law 22167
subst 22166 19334 21550 21610 22168
* 1 1073
= 19871 22170
refl 19335
law 22172
subst 22171 1073 21170 21240 22173
subst 22040 22164 22041 22169 22174
subst 22040 22041 21637 22163 22175
refl 19336
law 22177
subst 22039 19335 21637 22176 22178
subst 19873 22031 21639 22037 22179
subst 19873 21639 20477 22030 22180
subst 19873 20477 19880 21632 22181
subst 19873 19880 6147 20452 22182
mp 19337 19870 22183
mp 19333 3159 22184
intro 22185
gen 22186
mp 14214 14215 22187
intro 22188
dne 22189
mp 19301 3159 22190
intro 22191
gen 22192
mp 14214 14215 22193
intro 22194
dne 22195
mp 19268 3159 22196
intro 22197
gen 22198
mp 14214 14215 22199
intro 22200
dne 22201
intro 22202
intro 22203
intro 22204
gen 22205
gen 22206
gen 22207
gen 22208
gen 22209
mp 1824 19243 22210
intro 22211
mp 1311 3159 3159
intro 22213
intro 22214
mp 1313 3159 22215
intro 22216
dne 22217
spec 1206 112 3159
mp 1134 22219 3159
intro 22220
mp 1208 22218 22221
= 18889 112
= 18890 127
* 5050 591
= 22225 274
* 12378 762
= 22227 584
* 21310 795
= 22229 1
= 1 591
= 9488 1222
imp 22232 89
all 22233
imp 22234 89
+ 1227 795
= 17 22236
imp 22237 89
all 22238
imp 22239 89
imp 22240 89
imp 22235 22241
imp 22242 89
imp 22243 89
imp 1218 22244
imp 22245 89
imp 22246 89
imp 254 22247
imp 22248 89
imp 22249 89
all 22250
imp 22251 89
imp 22252 89
all 22253
imp 22254 89
= 9597 9126
imp 22256 89
all 22257
imp 22258 89
+ 9131 994
= 17 22260
imp 22261 89
all 22262
imp 22263 89
imp 22264 89
imp 22259 22265
imp 22266 89
imp 22267 89
imp 9124 22268
imp 22269 89
imp 22270 89
imp 254 22271
imp 22272 89
imp 22273 89
all 22274
imp 22275 89
imp 22276 89
all 22277
imp 22278 89
= 737 9126
imp 22280 89
all 22281
imp 22282 89
+ 9131 112
= 17 22284
imp 22285 89
all 22286
imp 22287 89
imp 22288 89
imp 22283 22289
imp 22290 89
imp 22291 89
imp 9124 22292
imp 22293 89
imp 22294 89
imp 254 22295
imp 22296 89
imp 22297 89
all 22298
imp 22299 89
imp 22300 89
all 22301
imp 22302 89
= 591 1
imp 22303 22304
imp 22279 22305
= 737 9509
imp 22307 89
all 22308
imp 22309 89
+ 9514 112
= 17 22311
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
imp 22310 22316
imp 22317 89
imp 22318 89
imp 9507 22319
imp 22320 89
imp 22321 89
imp 254 22322
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
imp 22330 104
imp 10326 22331
all 22332
spec 1541 994 3159
spec 22333 584 22334
spec 22306 17 22335
mp 22255 22336 3159
mp 1247 22337 3159
refl 584
law 22339
subst 22231 584 17 22338 22340
* 4003 795
= 22342 112
= 9107 1259
imp 22344 89
all 22345
imp 22346 89
+ 1264 762
= 17 22348
imp 22349 89
all 22350
imp 22351 89
imp 22352 89
imp 22347 22353
imp 22354 89
imp 22355 89
imp 1255 22356
imp 22357 89
imp 22358 89
imp 254 22359
imp 22360 89
imp 22361 89
all 22362
imp 22363 89
imp 22364 89
all 22365
imp 22366 89
imp 1218 8017
imp 22368 89
imp 22369 89
imp 254 22370
imp 22371 89
imp 22372 89
all 22373
imp 22374 89
imp 22375 89
all 22376
imp 22377 89
imp 22378 12367
imp 22255 22379
imp 22303 104
imp 9558 22381
all 22382
spec 1541 795 3159
spec 22383 274 22384
spec 22380 5 22385
mp 22367 22386 3159
mp 1284 22387 3159
subst 3683 274 5 22388 3685
* 70 795
= 22390 112
= 1197 1613
imp 22392 89
all 22393
imp 22394 89
+ 1618 591
= 17 22396
imp 22397 89
all 22398
imp 22399 89
imp 22400 89
imp 22395 22401
imp 22402 89
imp 22403 89
imp 1610 22404
imp 22405 89
imp 22406 89
imp 254 22407
imp 22408 89
imp 22409 89
all 22410
imp 22411 89
imp 22412 89
all 22413
imp 22414 89
= 9107 1578
imp 22416 89
all 22417
imp 22418 89
+ 1583 762
= 17 22420
imp 22421 89
all 22422
imp 22423 89
imp 22424 89
imp 22419 22425
imp 22426 89
imp 22427 89
imp 1575 22428
imp 22429 89
imp 22430 89
imp 254 22431
imp 22432 89
imp 22433 89
all 22434
imp 22435 89
imp 22436 89
all 22437
imp 22438 89
imp 15498 10034
imp 22439 22440
imp 15455 104
imp 1284 22442
all 22443
spec 1541 591 3159
spec 22444 127 22445
spec 22441 1 22446
mp 22415 22447 3159
= 634 2863
imp 22449 89
all 22450
imp 22451 89
+ 2868 127
= 17 22453
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
imp 22452 22458
imp 22459 89
imp 22460 89
imp 13591 22461
imp 22462 89
imp 22463 89
imp 254 22464
imp 22465 89
imp 22466 89
all 22467
imp 22468 89
imp 22469 89
all 22470
imp 22471 89
= 1209 5548
= 6094 14525
= 127 762
imp 22474 22475
= 5442 13
= 274 5
imp 22477 22478
all 22479
spec 46 112 3159
spec 22480 591 22481
spec 22476 795 22482
= 4762 1
= 1 5585
refl 5548
law 22486
subst 22485 5548 994 3159 22487
subst 22484 994 5548 22488 3159
mp 22473 22483 22489
subst 22472 112 591 22490 3159
mp 13628 22448 22491
subst 7776 127 1 22492 7778
subst 22391 1 127 22493 3159
subst 22343 5 274 22389 22494
subst 22230 17 584 22341 22495
intro 22496
mp 1286 3159 3159
intro 22498
intro 22499
mp 1288 3159 22500
intro 22501
dne 22502
mp 1286 22497 22503
intro 22504
mp 1099 3159 3159
intro 22506
intro 22507
mp 1288 3159 22508
intro 22509
dne 22510
mp 1099 22505 22511
intro 22512
mp 1289 3159 3159
intro 22514
intro 22515
mp 1291 3159 22516
intro 22517
dne 22518
mp 1289 22513 22519
intro 22520
mp 1284 3159 3159
intro 22522
intro 22523
mp 1291 3159 22524
intro 22525
dne 22526
mp 1284 22521 22527
intro 22528
mp 1292 3159 3159
intro 22530
intro 22531
mp 1294 3159 22532
intro 22533
dne 22534
mp 1292 22529 22535
intro 22536
mp 1247 3159 3159
intro 22538
intro 22539
mp 1294 3159 22540
intro 22541
dne 22542
mp 1247 22537 22543
intro 22544
mp 1295 3159 3159
intro 22546
intro 22547
mp 1297 3159 22548
intro 22549
dne 22550
mp 1295 22545 22551
intro 22552
mp 1210 3159 3159
intro 22554
intro 22555
mp 1297 3159 22556
intro 22557
dne 22558
mp 1210 22553 22559
intro 22560
mp 1298 22561 3159
mp 22228 3159 22562
intro 22563
gen 22564
mp 1300 3159 22565
intro 22566
dne 22567
mp 22226 3159 22568
intro 22569
gen 22570
mp 1303 3159 22571
intro 22572
dne 22573
mp 22224 3159 22574
intro 22575
gen 22576
mp 1306 3159 22577
intro 22578
dne 22579
mp 22223 3159 22580
intro 22581
gen 22582
mp 1309 22222 22583
intro 22584
dne 22585
intro 22586
intro 22587
intro 22588
intro 22589
intro 22590
gen 22591
gen 22592
gen 22593
gen 22594
gen 22595
gen 22596
gen 22597
mp 1554 22212 22598
intro 22599
imp 19166 11583
imp 22601 89
imp 22602 89
imp 254 22603
imp 22604 89
imp 22605 89
all 22606
imp 22607 89
imp 22608 89
all 22609
imp 22610 89
imp 19177 104
imp 22611 22612
all 22613
all 22614
imp 1541 22615
all 22616
imp 1441 104
imp 1382 22618
all 22619
all 22620
ind 1541
spec 1443 5 3159
mp 1382 22623 3159
subst 5815 51 1 19158 22624
intro 22625
intro 22626
gen 22627
gen 22628
mp 22621 22622 22629
= 17 378
imp 22631 89
imp 1099 22632
imp 22633 89
imp 22634 89
all 22635
imp 4014 924
all 22637
all 22638
imp 22639 6257
imp 22640 89
imp 22641 89
imp 254 22642
imp 22643 89
imp 22644 89
all 22645
imp 22646 89
imp 22647 89
all 22648
imp 22649 89
= 5 643
imp 22651 89
imp 12255 22652
imp 22653 89
imp 22654 89
all 22655
imp 22656 89
imp 22650 22657
spec 1512 17 3159
spec 22658 5 22659
mp 22611 22660 3159
= 17 643
imp 22662 89
imp 12255 22663
imp 22664 89
imp 22665 89
all 22666
imp 22639 11418
imp 22668 89
imp 22669 89
imp 254 22670
imp 22671 89
imp 22672 89
all 22673
imp 22674 89
imp 22675 89
all 22676
imp 22677 89
imp 9760 6556
imp 22679 89
imp 22680 89
imp 254 22681
imp 22682 89
imp 22683 89
all 22684
imp 22685 89
imp 22686 89
all 22687
imp 22688 89
= 5 19334
imp 22690 89
imp 14212 22691
imp 22692 89
imp 22693 89
all 22694
imp 22695 89
imp 22689 22696
spec 1512 112 3159
spec 22697 5 22698
mp 22678 22699 3159
= 11760 1
mp 22662 3159 3159
intro 22702
intro 22703
mp 22664 3159 22704
intro 22705
dne 22706
subst 8184 17 643 22707 8568
= 11760 19334
imp 14212 5815
imp 1030 22710
imp 14954 104
imp 1920 22712
all 22713
spec 22714 5 3159
spec 22711 1 22715
= 112 640
imp 22717 89
imp 1065 22718
mp 1065 3159 3159
intro 22720
intro 22721
mp 22719 3159 22722
intro 22723
dne 22724
mp 1065 22716 22725
mp 12255 3159 3159
intro 22727
intro 22728
mp 22664 3159 22729
intro 22730
dne 22731
mp 12255 22726 22732
refl 640
law 22734
subst 22709 5 1 22733 22735
subst 22701 643 17 22708 22736
mp 22717 3159 3159
intro 22738
intro 22739
mp 22719 3159 22740
intro 22741
dne 22742
subst 11191 640 17 22737 22743
mp 11674 3159 22744
intro 22745
gen 22746
mp 22667 22700 22747
intro 22748
dne 22749
mp 37 3159 22750
intro 22751
gen 22752
mp 22636 22661 22753
intro 22754
dne 22755
intro 22756
intro 22757
gen 22758
gen 22759
intro 22760
gen 22761
mp 22617 22630 22762
mp 1542 22600 22763
intro 22764
imp 22636 89
= 112 643
imp 22767 89
imp 12255 22768
imp 22769 89
imp 22770 89
all 22771
imp 22772 89
= 127 19334
imp 22774 89
imp 14212 22775
imp 22776 89
imp 22777 89
all 22778
imp 22779 89
spec 22778 1 3159
= 584 916
imp 22782 89
all 22783
imp 22784 89
imp 22785 89
imp 915 22786
imp 22787 89
imp 11812 22788
imp 1069 22789
all 22790
all 22791
imp 22792 11836
imp 22793 89
imp 22794 89
imp 11805 22795
imp 22796 89
imp 22797 89
all 22798
imp 22799 89
spec 12253 17 3159
= 911 11860
imp 22802 89
all 22803
imp 22804 89
+ 11865 909
= 274 22806
imp 22807 89
all 22808
imp 22809 89
imp 22810 89
imp 22805 22811
imp 22812 89
imp 819 22813
imp 1472 22814
all 22815
all 22816
imp 22817 11775
imp 22818 89
imp 22819 89
imp 11858 22820
imp 22821 89
spec 22798 5 3159
+ 2863 1
= 22824 11899
imp 22825 89
all 22826
imp 22827 89
+ 11904 2471
= 584 22829
imp 22830 89
all 22831
imp 22832 89
imp 22833 89
imp 22828 22834
imp 22835 89
imp 11897 22836
imp 6766 22837
= 911 11916
imp 22839 89
all 22840
imp 22841 89
+ 11921 909
= 591 22843
imp 22844 89
all 22845
imp 22846 89
imp 22847 89
imp 22842 22848
imp 22849 89
imp 600 22850
imp 4056 22851
all 22852
spec 22853 5 3159
spec 22838 1 22854
mp 2781 22855 11949
mp 819 22856 3159
intro 22857
intro 22858
gen 22859
gen 22860
mp 22817 3159 22861
mp 11774 22862 3159
intro 22863
mp 22819 11884 22864
intro 22865
mp 22822 22823 22866
intro 22867
mp 22800 22801 22868
intro 22869
mp 12255 3159 22870
+ 1477 1
= 22872 11967
imp 22873 89
all 22874
imp 22875 89
+ 11972 1476
= 112 22877
imp 22878 89
all 22879
imp 22880 89
imp 22881 89
imp 22876 22882
imp 22883 89
spec 12021 643 12090
mp 11992 22885 3159
+ 1074 1
= 22887 11994
imp 22888 89
all 22889
imp 22890 89
+ 11999 1073
= 127 22892
imp 22893 89
all 22894
imp 22895 89
imp 22896 89
imp 22891 22897
imp 22898 89
imp 12115 22899
imp 12100 22900
imp 2781 22814
all 22902
spec 22903 127 3159
spec 22901 1 22904
mp 12096 22905 12134
mp 11774 22906 3159
mp 22884 22886 22907
mp 22767 22871 22908
intro 22909
mp 22770 22781 22910
intro 22911
mp 22780 3159 22912
intro 22913
gen 22914
mp 11776 11790 22915
intro 22916
dne 22917
intro 22918
mp 1458 3159 12151
intro 22920
dne 22921
mp 1456 22919 22922
intro 22923
mp 955 3159 3159
intro 22925
intro 22926
mp 1458 3159 22927
intro 22928
dne 22929
mp 955 22924 22930
intro 22931
mp 1459 3159 3159
intro 22933
intro 22934
mp 1461 3159 22935
intro 22936
dne 22937
mp 1459 22932 22938
intro 22939
mp 1461 3159 12175
intro 22941
dne 22942
mp 254 22940 22943
intro 22944
mp 1462 22945 3159
mp 22773 3159 22946
intro 22947
gen 22948
mp 1464 3159 22949
intro 22950
dne 22951
mp 22766 3159 22952
intro 22953
gen 22954
mp 1467 3159 22955
intro 22956
dne 22957
intro 22958
gen 22959
gen 22960
mp 1513 22765 22961
intro 22962
mp 1431 3159 16598
intro 22964
dne 22965
mp 1429 16595 22966
intro 22967
mp 927 3159 3159
intro 22969
intro 22970
mp 1431 3159 22971
intro 22972
dne 22973
mp 927 22968 22974
intro 22975
mp 1432 3159 3159
intro 22977
intro 22978
mp 1434 3159 22979
intro 22980
dne 22981
mp 1432 22976 22982
intro 22983
mp 1434 3159 12175
intro 22985
dne 22986
mp 254 22984 22987
intro 22988
mp 1435 22989 3159
mp 16514 3159 22990
intro 22991
gen 22992
mp 1437 3159 22993
intro 22994
dne 22995
mp 16513 3159 22996
intro 22997
gen 22998
mp 1440 3159 22999
intro 23000
dne 23001
intro 23002
gen 23003
mp 1444 22963 23004
intro 23005
imp 204 89
spec 631 1 3159
spec 630 5 23008
mp 23007 23009 3159
mp 186 3159 23010
intro 23011
dne 23012
intro 23013
gen 23014
gen 23015
mp 1417 23006 23016
intro 23017
* 55 51
= 23019 1
+ 0 5
= 23021 5
+ 0 17
= 23023 17
= 23019 5
imp 16673 1331
imp 1170 1391
imp 23027 89
imp 23028 89
imp 16679 23029
imp 23030 89
imp 23031 89
all 23032
imp 23033 89
imp 23034 89
all 23035
imp 23036 89
imp 23037 89
all 23038
imp 23039 89
imp 23040 89
all 23041
imp 23042 89
imp 16678 23043
imp 23044 89
imp 23026 23045
imp 23046 89
imp 23025 23047
imp 1502 23048
imp 938 23049
imp 1537 23050
imp 23024 23051
= 1333 112
imp 2361 1331
imp 1896 1391
imp 23055 89
imp 23056 89
imp 2367 23057
imp 23058 89
imp 23059 89
all 23060
imp 23061 89
imp 23062 89
all 23063
imp 23064 89
imp 23065 89
all 23066
imp 23067 89
imp 23068 89
all 23069
imp 23070 89
imp 2366 23071
imp 23072 89
imp 23054 23073
imp 23074 89
imp 1384 23075
imp 1099 23076
imp 1382 23077
imp 17327 23078
imp 23053 23079
all 23080
+ 0 127
= 23082 127
imp 9792 1331
imp 1603 1391
imp 23085 89
imp 23086 89
imp 9798 23087
imp 23088 89
imp 23089 89
all 23090
imp 23091 89
imp 23092 89
all 23093
imp 23094 89
imp 23095 89
all 23096
imp 23097 89
imp 23098 89
all 23099
imp 23100 89
imp 9797 23101
imp 23102 89
imp 23084 23103
imp 23104 89
imp 1384 23105
imp 12255 23106
imp 1382 23107
imp 1358 23108
imp 23083 23109
all 23110
all 23111
imp 9847 1331
imp 2292 1391
imp 23114 89
imp 23115 89
imp 9853 23116
imp 23117 89
imp 23118 89
all 23119
imp 23120 89
imp 23121 89
all 23122
imp 23123 89
imp 23124 89
all 23125
imp 23126 89
imp 23127 89
all 23128
imp 23129 89
imp 9852 23130
imp 23131 89
imp 23113 23132
imp 23133 89
imp 1384 23134
imp 1099 23135
imp 1382 23136
imp 1030 23137
imp 16648 23138
all 23139
all 23140
all 23141
imp 16723 1202
imp 1382 1290
imp 23144 89
imp 23145 89
imp 1247 23146
imp 23147 89
imp 23148 89
imp 16729 23149
imp 23150 89
imp 23151 89
all 23152
imp 23153 89
imp 23154 89
all 23155
imp 23156 89
imp 23157 89
all 23158
imp 23159 89
imp 23160 89
all 23161
imp 23162 89
imp 16728 23163
imp 23164 89
imp 23143 23165
imp 23166 89
imp 1196 23167
imp 1099 23168
imp 1382 23169
imp 1170 23170
imp 16679 23171
all 23172
all 23173
all 23174
all 23175
spec 18838 0 18839
spec 23176 51 23177
spec 23142 5 23178
spec 23112 1 23179
spec 23081 51 23180
spec 23052 1 23181
spec 3 5 3159
mp 23022 23182 23183
mp 952 23184 3159
mp 938 23185 3159
mp 952 23186 3159
* 240 51
= 23188 1
= 23188 52
refl 23019
law 23191
subst 23190 55 1 21599 23192
subst 23189 52 1 13303 23193
mp 23020 23187 23194
mp 16669 3159 23195
intro 23196
gen 23197
mp 987 17247 23198
intro 23199
dne 23200
gen 23201
mp 1413 23018 23202
intro 23203
spec 181 584 3159
= 9107 5
imp 23206 89
all 23207
imp 23208 89
imp 10026 23209
imp 9444 23210
imp 108 13176
imp 12337 23212
all 23213
spec 125 861 3159
spec 23214 274 23215
spec 23211 584 23216
mp 1201 23217 3159
mp 1208 23218 22221
mp 18767 23205 23219
intro 23220
dne 23221
intro 23222
mp 1203 3159 23223
= 3047 795
imp 14954 3269
imp 23226 89
imp 23227 89
imp 2316 23228
imp 23229 89
imp 23230 89
imp 2292 23231
imp 23232 89
imp 23233 89
imp 23225 23234
imp 23235 89
imp 23236 89
all 23237
imp 23238 89
imp 23239 89
all 23240
imp 23241 89
imp 23242 89
all 23243
imp 23244 89
spec 1308 112 3159
= 5556 762
= 1197 1578
imp 23248 89
all 23249
imp 23250 89
+ 1583 591
= 17 23252
imp 23253 89
all 23254
imp 23255 89
imp 23256 89
imp 23251 23257
imp 23258 89
imp 23259 89
imp 1575 23260
imp 23261 89
imp 23262 89
imp 254 23263
imp 23264 89
imp 23265 89
all 23266
imp 23267 89
imp 23268 89
all 23269
imp 23270 89
imp 20112 89
imp 14212 23272
imp 23273 89
imp 23274 89
imp 1638 23275
imp 23276 89
imp 23277 89
imp 23271 23278
imp 23279 89
imp 23280 89
imp 23247 23281
imp 23282 89
imp 23283 89
all 23284
imp 23285 89
imp 23286 89
all 23287
imp 23288 89
spec 23243 17 3159
imp 20104 89
imp 12255 23291
imp 23292 89
imp 23293 89
imp 1170 23294
imp 23295 89
imp 23296 89
imp 12437 23297
imp 23298 89
imp 23299 89
imp 12745 23300
imp 23301 89
imp 23302 89
all 23303
imp 23304 89
spec 23287 5 3159
spec 23303 1 3159
mp 1134 3159 3159
mp 1170 3159 3159
mp 1196 22506 3159
intro 23310
mp 1717 17216 23311
intro 23312
mp 1834 23309 23313
intro 23314
mp 1837 23308 23315
intro 23316
mp 1840 23307 23317
intro 23318
mp 23305 23306 23319
intro 23320
mp 23289 23290 23321
intro 23322
mp 23245 23246 23323
intro 23324
intro 23325
mp 1311 23224 23326
intro 23327
intro 23328
intro 23329
intro 23330
intro 23331
intro 23332
gen 23333
gen 23334
gen 23335
gen 23336
gen 23337
gen 23338
gen 23339
mp 1326 23204 23340
intro 23341
mp 991 3159 16499
spec 181 5 3159
imp 108 3682
imp 1831 23345
spec 3745 1 3747
spec 23346 5 23347
mp 186 23348 3159
mp 204 23349 3159
mp 18620 23344 23350
intro 23351
dne 23352
intro 23353
mp 1126 23343 23354
intro 23355
intro 23356
gen 23357
gen 23358
mp 1132 23342 23359
intro 23360
imp 1468 89
all 23362
imp 23363 89
imp 988 23364
all 23365
imp 1441 89
all 23367
imp 23368 89
ind 988
spec 23367 51 3159
mp 938 23371 3159
intro 23372
mp 23369 23370 23373
imp 19177 89
all 23375
imp 23376 89
spec 23375 58 3159
s 5852
+ 23379 1
= 23380 2786
imp 23381 89
all 23382
imp 23383 89
+ 2791 5852
= 17 23385
imp 23386 89
all 23387
imp 23388 89
imp 23389 89
imp 23384 23390
imp 23391 89
imp 23392 89
imp 19166 23393
imp 23394 89
imp 23395 89
imp 254 23396
imp 23397 89
imp 23398 89
all 23399
imp 23400 89
imp 23401 89
all 23402
imp 23403 89
imp 1502 23404
spec 984 5 3159
spec 23405 1 23406
mp 952 23407 3159
mp 982 23378 23408
intro 23409
mp 23377 3159 23410
intro 23411
gen 23412
mp 987 3159 23413
intro 23414
dne 23415
intro 23416
gen 23417
mp 23366 23374 23418
mp 989 23361 23419
intro 23420
* 635 127
s 23422
+ 23423 1
= 23424 2786
imp 23425 89
all 23426
imp 23427 89
+ 2791 23422
= 17 23429
imp 23430 89
all 23431
imp 23432 89
imp 23433 89
imp 23428 23434
imp 23435 89
imp 23436 89
imp 19166 23437
imp 23438 89
imp 23439 89
imp 254 23440
imp 23441 89
imp 23442 89
all 23443
imp 23444 89
imp 23445 89
all 23446
imp 23447 89
* 861 274
s 23449
+ 23450 1
= 23451 4023
imp 23452 89
all 23453
imp 23454 89
+ 4028 23449
= 17 23456
imp 23457 89
all 23458
imp 23459 89
imp 23460 89
imp 23455 23461
imp 23462 89
imp 23463 89
imp 22639 23464
imp 23465 89
imp 23466 89
imp 254 23467
imp 23468 89
imp 23469 89
all 23470
imp 23471 89
imp 23472 89
all 23473
imp 23474 89
= 7 453
imp 23476 89
all 23477
imp 23478 89
* 1 453
+ 23480 5
= 584 23481
imp 23482 89
all 23483
imp 23484 89
imp 23485 89
imp 23479 23486
imp 23487 89
imp 23488 273
imp 4014 23489
all 23490
all 23491
imp 23492 89
imp 23463 23493
imp 23494 89
imp 23495 89
all 23496
imp 23497 89
imp 23498 89
all 23499
imp 600 273
imp 4056 23501
all 23502
all 23503
imp 23504 89
imp 6555 23505
imp 23506 89
imp 23507 89
all 23508
imp 23509 89
imp 23510 89
all 23511
imp 23512 89
* 373 17
= 795 764
imp 23515 89
all 23516
imp 23517 89
imp 23518 89
imp 761 23519
imp 23520 89
imp 23521 273
imp 755 23522
all 23523
all 23524
imp 23525 89
imp 751 23526
imp 23527 89
imp 23528 89
all 23529
imp 23530 89
imp 23531 89
all 23532
imp 23533 89
all 23534
all 23535
spec 787 5 3159
spec 23536 1 23537
spec 785 373 23538
spec 23513 23514 23539
* 1038 584
s 23541
+ 23542 1
= 23543 4065
imp 23544 89
all 23545
imp 23546 89
+ 4070 23541
= 17 23548
imp 23549 89
all 23550
imp 23551 89
imp 23552 89
imp 23547 23553
imp 23554 89
imp 23555 89
imp 9760 23556
imp 23557 89
imp 23558 89
imp 254 23559
imp 23560 89
imp 23561 89
all 23562
imp 23563 89
imp 23564 89
all 23565
imp 23566 89
* 1003 591
s 23568
+ 23569 1
= 23570 3241
imp 23571 89
all 23572
imp 23573 89
+ 3246 23568
= 17 23575
imp 23576 89
all 23577
imp 23578 89
imp 23579 89
imp 23574 23580
imp 23581 89
imp 23582 89
imp 3238 23583
imp 23584 89
imp 23585 89
imp 254 23586
imp 23587 89
imp 23588 89
all 23589
imp 23590 89
imp 23591 89
all 23592
imp 23593 89
= 112 247
imp 23595 89
all 23596
imp 23597 89
imp 23598 89
imp 245 23599
imp 23600 89
= 274 916
imp 23602 89
all 23603
imp 23604 89
imp 23605 89
imp 915 23606
imp 23607 89
imp 11783 23608
imp 4056 23609
all 23610
all 23611
= 112 23548
imp 23613 89
all 23614
imp 23615 89
imp 23616 89
imp 23547 23617
imp 23618 89
imp 23619 89
imp 23612 23620
imp 23621 89
imp 23622 89
imp 23601 23623
imp 23624 89
imp 23625 89
all 23626
imp 23627 89
spec 23592 5 3159
spec 23626 1 3159
= 239 3762
imp 23631 89
all 23632
imp 23633 89
+ 16545 51
= 127 23635
imp 23636 89
all 23637
imp 23638 89
imp 23639 89
imp 23634 23640
imp 23641 89
= 231 861
imp 23643 89
all 23644
imp 23645 89
= 231 1038
imp 23647 89
all 23648
imp 23649 89
= 7 3842
imp 23651 89
all 23652
imp 23653 89
* 1 3842
+ 23655 5
= 274 23656
imp 23657 89
all 23658
imp 23659 89
imp 23660 89
imp 23654 23661
imp 23662 89
imp 23663 16538
imp 23650 23664
spec 23491 0 3159
spec 23665 51 23666
spec 314 274 3159
mp 23646 23667 23668
mp 23642 23669 3159
mp 254 3159 23670
= 5 591
imp 23672 89
* 278 274
s 23674
= 911 23675
imp 23676 89
all 23677
imp 23678 89
* 1 23675
+ 23680 909
= 584 23681
imp 23682 89
all 23683
imp 23684 89
imp 23685 89
imp 23679 23686
imp 23687 89
= 3220 1003
imp 23689 89
all 23690
imp 23691 89
= 3298 1143
imp 23693 89
all 23694
imp 23695 89
* 3297 584
s 23697
= 7 23698
imp 23699 89
all 23700
imp 23701 89
* 1 23698
+ 23703 5
= 591 23704
imp 23705 89
all 23706
imp 23707 89
imp 23708 89
imp 23702 23709
imp 23710 89
* 3297 127
s 23712
= 7 23713
imp 23714 89
all 23715
imp 23716 89
* 1 23713
+ 23718 5
= 274 23719
imp 23720 89
all 23721
imp 23722 89
imp 23723 89
imp 23717 23724
imp 23725 89
imp 23711 23726
imp 23696 23727
imp 771 23488
imp 3235 23729
all 23730
spec 23731 6 3159
spec 23728 58 23732
= 3298 6
imp 23734 89
all 23735
imp 23736 89
imp 3682 23737
spec 175 6 3159
spec 23738 591 23739
mp 1069 23740 3159
mp 23692 23733 23741
= 737 795
imp 23743 89
all 23744
imp 23745 89
* 373 584
s 23747
= 7 23748
imp 23749 89
all 23750
imp 23751 89
* 1 23748
+ 23753 5
= 591 23754
imp 23755 89
all 23756
imp 23757 89
imp 23758 89
imp 23752 23759
imp 23760 89
= 22824 23698
imp 23762 89
all 23763
imp 23764 89
+ 23703 2471
= 591 23766
imp 23767 89
all 23768
imp 23769 89
imp 23770 89
imp 23765 23771
imp 23772 89
imp 23761 23773
imp 23746 23774
* 278 591
s 23776
= 911 23777
imp 23778 89
all 23779
imp 23780 89
* 1 23777
+ 23782 909
= 762 23783
imp 23784 89
all 23785
imp 23786 89
imp 23787 89
imp 23781 23788
imp 23789 89
imp 771 23790
imp 998 23791
all 23792
spec 23793 5 3159
spec 23775 1 23794
mp 1069 23795 3159
all 23731
imp 2017 805
all 23798
all 23799
= 737 1143
imp 23801 89
all 23802
imp 23803 89
imp 696 23761
imp 23804 23805
imp 23800 23806
* 168 795
s 23808
= 7 23809
imp 23810 89
all 23811
imp 23812 89
* 1 23809
+ 23814 5
= 994 23815
imp 23816 89
all 23817
imp 23818 89
imp 23819 89
imp 23813 23820
imp 23821 89
imp 23822 771
imp 1683 23823
all 23824
all 23825
imp 23488 771
imp 3235 23827
imp 23826 23828
all 23829
* 168 994
s 23831
= 7 23832
imp 23833 89
all 23834
imp 23835 89
* 1 23832
+ 23837 5
= 1135 23838
imp 23839 89
all 23840
imp 23841 89
imp 23842 89
imp 23836 23843
imp 23844 89
imp 23845 804
imp 583 23846
all 23847
all 23848
imp 600 804
imp 812 23850
imp 23849 23851
all 23852
all 23853
* 168 1135
s 23855
= 7 23856
imp 23857 89
all 23858
imp 23859 89
* 1 23856
+ 23861 5
= 1256 23862
imp 23863 89
all 23864
imp 23865 89
imp 23866 89
imp 23860 23867
imp 23868 89
= 994 593
imp 23870 89
all 23871
imp 23872 89
imp 23873 89
imp 590 23874
imp 23875 89
imp 23869 23876
imp 583 23877
all 23878
all 23879
= 762 715
imp 23881 89
all 23882
imp 23883 89
imp 23884 89
imp 713 23885
imp 23886 89
imp 23887 23822
imp 812 23888
imp 23880 23889
all 23890
all 23891
all 23892
* 168 1256
s 23894
= 7 23895
imp 23896 89
all 23897
imp 23898 89
* 1 23895
+ 23900 5
= 1219 23901
imp 23902 89
all 23903
imp 23904 89
imp 23905 89
imp 23899 23906
imp 23907 89
imp 23908 600
imp 583 23909
all 23910
all 23911
imp 819 23845
imp 812 23913
imp 23912 23914
all 23915
all 23916
all 23917
all 23918
= 1248 797
imp 23920 89
all 23921
imp 23922 89
imp 23923 89
imp 794 23924
imp 23925 89
imp 23926 600
imp 583 23927
all 23928
all 23929
= 1256 593
imp 23931 89
all 23932
imp 23933 89
imp 23934 89
imp 590 23935
imp 23936 89
imp 819 23937
imp 812 23938
imp 23930 23939
all 23940
all 23941
all 23942
all 23943
all 23944
spec 828 274 3159
spec 23945 127 23946
spec 23919 112 23947
spec 23893 17 23948
spec 23854 1038 23949
spec 23830 5 23950
spec 23807 1 23951
mp 23797 23952 3159
mp 4014 23953 3159
mp 273 23954 3159
mp 23488 23796 23955
mp 23688 23742 23956
intro 23957
imp 5815 89
imp 23959 3682
imp 121 23960
spec 210 5 3159
spec 23961 591 23962
= 737 6
imp 23964 89
all 23965
imp 23966 89
imp 23967 121
spec 342 5 3159
spec 23968 591 23969
mp 4014 23970 3159
mp 9981 23963 23971
mp 23673 23972 3159
mp 1069 23958 23973
mp 923 3159 23974
intro 23975
* 6 17
s 23977
+ 23978 1
s 6
* 23980 127
s 23981
= 23979 23982
imp 23983 89
all 23984
imp 23985 89
* 1 23982
+ 23987 23977
= 274 23988
imp 23989 89
all 23990
imp 23991 89
imp 23992 89
imp 23986 23993
imp 23994 89
subst 5351 5 591 3159 5353
+ 1145 1
* 2021 127
s 23998
= 23997 23999
imp 24000 89
all 24001
imp 24002 89
* 1 23999
+ 24004 1144
= 274 24005
imp 24006 89
all 24007
imp 24008 89
imp 24009 89
imp 24003 24010
imp 24011 89
= 7 19338
imp 24013 89
all 24014
imp 24015 89
* 1 19338
+ 24017 5
= 127 24018
imp 24019 89
all 24020
imp 24021 89
imp 24022 89
imp 24016 24023
imp 24024 89
= 1197 19338
imp 24026 89
all 24027
imp 24028 89
+ 24017 591
= 127 24030
imp 24031 89
all 24032
imp 24033 89
imp 24034 89
imp 24029 24035
imp 24036 89
= 9107 19364
imp 24038 89
all 24039
imp 24040 89
* 1 19364
+ 24042 762
= 274 24043
imp 24044 89
all 24045
imp 24046 89
imp 24047 89
imp 24041 24048
imp 24049 89
= 7 19364
imp 24051 89
all 24052
imp 24053 89
+ 24042 5
= 274 24055
imp 24056 89
all 24057
imp 24058 89
imp 24059 89
imp 24054 24060
imp 24061 89
imp 24062 22304
imp 24050 24063
= 169 14721
imp 24065 89
all 24066
imp 24067 89
* 1 14721
+ 24069 17
= 584 24070
imp 24071 89
all 24072
imp 24073 89
imp 24074 89
imp 24068 24075
imp 24076 89
= 7 14721
imp 24078 89
all 24079
imp 24080 89
+ 24069 5
= 584 24082
imp 24083 89
all 24084
imp 24085 89
imp 24086 89
imp 24081 24087
imp 24088 89
imp 24089 104
imp 24077 24090
all 24091
= 169 23748
imp 24093 89
all 24094
imp 24095 89
+ 23753 17
= 591 24097
imp 24098 89
all 24099
imp 24100 89
imp 24101 89
imp 24096 24102
imp 24103 89
imp 23761 104
imp 24104 24105
all 24106
all 24107
= 762 534
imp 24109 89
all 24110
imp 24111 89
imp 24112 89
imp 532 24113
imp 24114 89
= 762 689
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
imp 688 24120
imp 24121 89
imp 24122 104
imp 24115 24123
all 24124
all 24125
all 24126
spec 702 112 3159
spec 24127 17 24128
spec 24108 591 24129
spec 24092 584 24130
spec 24064 1 24131
* 1003 274
s 24133
= 1197 24134
imp 24135 89
all 24136
imp 24137 89
* 1 24134
+ 24139 591
= 584 24140
imp 24141 89
all 24142
imp 24143 89
imp 24144 89
imp 24138 24145
imp 24146 89
= 9107 1003
imp 24148 89
all 24149
imp 24150 89
= 9488 1143
imp 24152 89
all 24153
imp 24154 89
* 1143 584
s 24156
= 7 24157
imp 24158 89
all 24159
imp 24160 89
* 1 24157
+ 24162 5
= 591 24163
imp 24164 89
all 24165
imp 24166 89
imp 24167 89
imp 24161 24168
imp 24169 89
imp 24170 24062
imp 24155 24171
spec 23731 591 3159
spec 24172 584 24173
spec 92 1038 3159
mp 24151 24174 24175
mp 24147 24176 3159
mp 24037 24132 24177
= 169 497
imp 24179 89
all 24180
imp 24181 89
* 1 497
+ 24183 17
= 274 24184
imp 24185 89
all 24186
imp 24187 89
imp 24188 89
imp 24182 24189
imp 24190 89
subst 24191 5 591 3159 3159
mp 24025 24178 24192
subst 24012 584 1 24193 3159
subst 23995 591 5 23996 24194
mp 923 3159 24195
intro 24196
mp 23673 23976 24197
intro 24198
dne 24199
intro 24200
intro 24201
gen 24202
gen 24203
mp 22639 3159 24204
mp 23463 24205 3159
intro 24206
mp 23466 23671 24207
intro 24208
mp 23469 23630 24209
intro 24210
mp 23628 23629 24211
intro 24212
intro 24213
mp 23492 3159 3159
intro 24215
intro 24216
mp 23494 3159 24217
intro 24218
dne 24219
mp 23492 24214 24220
intro 24221
mp 23463 3159 3159
intro 24223
intro 24224
mp 23494 3159 24225
intro 24226
dne 24227
mp 23463 24222 24228
intro 24229
mp 23495 24230 3159
mp 23594 3159 24231
intro 24232
gen 24233
mp 23497 3159 24234
intro 24235
dne 24236
mp 23567 3159 24237
intro 24238
gen 24239
mp 23500 23540 24240
intro 24241
dne 24242
intro 24243
mp 751 3159 3159
intro 24245
intro 24246
mp 942 3159 24247
intro 24248
dne 24249
mp 751 24244 24250
intro 24251
mp 941 3159 3159
intro 24253
intro 24254
mp 942 3159 24255
intro 24256
dne 24257
mp 941 24252 24258
intro 24259
mp 943 3159 3159
intro 24261
intro 24262
mp 945 3159 24263
intro 24264
dne 24265
mp 943 24260 24266
intro 24267
mp 945 3159 12175
intro 24269
dne 24270
mp 254 24268 24271
intro 24272
mp 946 24273 3159
mp 23475 3159 24274
intro 24275
gen 24276
mp 948 3159 24277
intro 24278
dne 24279
mp 23448 3159 24280
intro 24281
gen 24282
mp 951 3159 24283
intro 24284
dne 24285
intro 24286
gen 24287
gen 24288
mp 985 23421 24289
intro 24290
= 51 247
imp 24292 89
all 24293
imp 24294 89
imp 24295 89
imp 245 24296
imp 24297 89
= 51 266
imp 24299 89
all 24300
imp 24301 89
imp 24302 89
imp 264 24303
imp 24304 89
= 51 916
imp 24306 89
all 24307
imp 24308 89
imp 24309 89
imp 915 24310
imp 24311 89
imp 24305 24312
imp 258 24313
all 24314
all 24315
imp 24298 89
imp 24316 24317
imp 24318 89
imp 24319 89
imp 24298 24320
imp 24321 89
imp 24322 89
all 24323
imp 24324 89
spec 936 51 3159
s 9314
= 239 24327
imp 24328 89
all 24329
imp 24330 89
* 1 24327
+ 24332 51
= 51 24333
imp 24334 89
all 24335
imp 24336 89
imp 24337 89
imp 24331 24338
imp 24339 89
* 168 51
s 24341
= 7 24342
imp 24343 89
all 24344
imp 24345 89
* 1 24342
+ 24347 5
= 51 24348
imp 24349 89
all 24350
imp 24351 89
imp 24352 89
imp 24346 24353
imp 24354 89
* 278 51
s 24356
= 911 24357
imp 24358 89
all 24359
imp 24360 89
* 1 24357
+ 24362 909
= 51 24363
imp 24364 89
all 24365
imp 24366 89
imp 24367 89
imp 24361 24368
imp 24369 89
imp 24355 24370
imp 258 24371
all 24372
all 24373
imp 24340 89
imp 24374 24375
imp 24376 89
imp 24377 89
imp 24340 24378
imp 24379 89
spec 24323 51 3159
+ 238 0
= 24382 24327
spec 24329 0 3159
= 24382 1
= 1 24327
= 24327 1
= 24327 193
refl 24327
law 24389
subst 24388 9314 51 9315 24390
subst 24387 238 8104 8153 24391
subst 24386 24327 8104 24392 24390
+ 8104 0
add0 8104
law 24395
= 24382 16481
refl 24382
law 24398
subst 24397 238 8104 8153 24399
subst 24385 24394 8104 24396 24400
subst 24385 8104 24327 24393 24401
mp 24383 24384 24402
intro 24403
mp 24331 3159 24404
* 0 24327
+ 24406 51
= 51 24407
spec 24335 0 3159
= 1 24407
= 24407 1
+ 0 51
spec 3 51 3159
= 24407 5923
= 24406 1
* 0 8104
spec 49 8104 3159
= 24406 48
refl 24406
law 24419
subst 24418 24327 8104 24392 24420
subst 24415 24416 0 24417 24421
refl 24407
law 24423
subst 24414 24406 0 24422 24424
subst 24411 24412 51 24413 24425
subst 24410 24407 51 24426 24424
mp 24408 24409 24427
intro 24428
mp 24337 24405 24429
intro 24430
mp 24340 3159 24431
imp 97 3682
imp 16673 24433
spec 3745 0 3747
spec 24434 5 24435
mp 258 24436 3159
spec 97 5 3159
mp 16647 24437 24438
mp 18620 23344 24439
intro 24440
dne 24441
intro 24442
intro 24443
gen 24444
gen 24445
mp 24374 3159 24446
mp 24340 24447 24431
intro 24448
mp 24377 24432 24449
intro 24450
mp 24380 24381 24451
intro 24452
mp 24325 24326 24453
intro 24454
mp 938 24291 24455
intro 24456
imp 2718 89
all 24458
imp 24459 89
imp 906 24460
all 24461
imp 2435 89
all 24463
imp 24464 89
ind 906
spec 24463 51 3159
spec 309 1 3159
mp 309 24467 24468
intro 24469
mp 24465 24466 24470
imp 2811 89
all 24472
imp 24473 89
spec 24472 6091 3159
s 3723
+ 24476 1
= 24477 2786
imp 24478 89
all 24479
imp 24480 89
+ 2791 3723
= 17 24482
imp 24483 89
all 24484
imp 24485 89
imp 24486 89
imp 24481 24487
imp 24488 89
imp 24489 89
imp 2784 24490
imp 24491 89
imp 24492 89
imp 254 24493
imp 24494 89
imp 24495 89
all 24496
imp 24497 89
imp 24498 89
all 24499
imp 24500 89
imp 2748 24501
= 11503 874
imp 24503 89
all 24504
imp 24505 89
+ 879 11273
= 17 24507
imp 24508 89
all 24509
imp 24510 89
imp 24511 89
imp 24506 24512
imp 24513 89
imp 24514 89
imp 4975 24515
imp 24516 89
imp 24517 89
imp 254 24518
imp 24519 89
imp 24520 89
all 24521
imp 24522 89
imp 24523 89
all 24524
imp 24525 89
imp 3046 24526
all 24527
spec 902 17 3159
spec 24528 5 24529
spec 24502 1 24530
mp 860 24531 3159
mp 899 24475 24532
intro 24533
mp 24474 3159 24534
intro 24535
gen 24536
mp 905 3159 24537
intro 24538
dne 24539
intro 24540
gen 24541
mp 24462 24471 24542
gen 24543
mp 908 24457 24544
intro 24545
s 14298
+ 24547 1
= 24548 4023
imp 24549 89
all 24550
imp 24551 89
+ 4028 14298
= 17 24553
imp 24554 89
all 24555
imp 24556 89
imp 24557 89
imp 24552 24558
imp 24559 89
imp 24560 89
imp 4017 24561
imp 24562 89
imp 24563 89
imp 254 24564
imp 24565 89
imp 24566 89
all 24567
imp 24568 89
imp 24569 89
all 24570
imp 24571 89
imp 24560 23493
imp 24573 89
imp 24574 89
all 24575
imp 24576 89
imp 24577 89
all 24578
spec 23513 5917 23539
s 14307
+ 24581 1
= 24582 4065
imp 24583 89
all 24584
imp 24585 89
+ 4070 14307
= 17 24587
imp 24588 89
all 24589
imp 24590 89
imp 24591 89
imp 24586 24592
imp 24593 89
imp 24594 89
imp 4059 24595
imp 24596 89
imp 24597 89
imp 254 24598
imp 24599 89
imp 24600 89
all 24601
imp 24602 89
imp 24603 89
all 24604
imp 24605 89
s 16068
+ 24607 1
= 24608 3241
imp 24609 89
all 24610
imp 24611 89
+ 3246 16068
= 17 24613
imp 24614 89
all 24615
imp 24616 89
imp 24617 89
imp 24612 24618
imp 24619 89
imp 24620 89
imp 4115 24621
imp 24622 89
imp 24623 89
imp 254 24624
imp 24625 89
imp 24626 89
all 24627
imp 24628 89
imp 24629 89
all 24630
imp 24631 89
= 274 3913
imp 24633 89
all 24634
imp 24635 89
imp 24636 89
imp 3912 24637
imp 24638 89
imp 11783 24639
imp 4056 24640
all 24641
all 24642
= 112 24587
imp 24644 89
all 24645
imp 24646 89
imp 24647 89
imp 24586 24648
imp 24649 89
imp 24650 89
imp 24643 24651
imp 24652 89
imp 24653 89
imp 23601 24654
imp 24655 89
imp 24656 89
all 24657
imp 24658 89
spec 24630 5 3159
spec 24657 1 3159
= 3019 23675
imp 24662 89
all 24663
imp 24664 89
+ 23680 3017
= 584 24666
imp 24667 89
all 24668
imp 24669 89
imp 24670 89
imp 24665 24671
imp 24672 89
spec 23728 14344 23732
mp 23692 24674 23741
= 3908 23698
imp 24676 89
all 24677
imp 24678 89
+ 23703 3906
= 591 24680
imp 24681 89
all 24682
imp 24683 89
imp 24684 89
imp 24679 24685
imp 24686 89
imp 23761 24687
imp 23746 24688
= 3939 23777
imp 24690 89
all 24691
imp 24692 89
+ 23782 3937
= 762 24694
imp 24695 89
all 24696
imp 24697 89
imp 24698 89
imp 24693 24699
imp 24700 89
imp 771 24701
imp 998 24702
all 24703
spec 24704 5 3159
spec 24689 1 24705
mp 1069 24706 3159
mp 23488 24707 23955
mp 24673 24675 24708
intro 24709
mp 1069 24710 23973
mp 3031 3159 24711
intro 24712
* 17 994
s 24714
+ 24715 1
= 24716 23982
imp 24717 89
all 24718
imp 24719 89
+ 23987 24714
= 274 24721
imp 24722 89
all 24723
imp 24724 89
imp 24725 89
imp 24720 24726
imp 24727 89
= 3908 23999
imp 24729 89
all 24730
imp 24731 89
+ 24004 3906
= 274 24733
imp 24734 89
all 24735
imp 24736 89
imp 24737 89
imp 24732 24738
imp 24739 89
subst 24740 584 1 24193 3159
subst 24728 591 5 23996 24741
mp 3031 3159 24742
intro 24743
mp 23673 24713 24744
intro 24745
dne 24746
intro 24747
intro 24748
gen 24749
gen 24750
mp 4017 3159 24751
mp 24560 24752 3159
intro 24753
mp 24563 23671 24754
intro 24755
mp 24566 24661 24756
intro 24757
mp 24659 24660 24758
intro 24759
intro 24760
mp 24573 3159 24217
intro 24762
dne 24763
mp 23492 24761 24764
intro 24765
mp 24560 3159 3159
intro 24767
intro 24768
mp 24573 3159 24769
intro 24770
dne 24771
mp 24560 24766 24772
intro 24773
mp 24574 24774 3159
mp 24632 3159 24775
intro 24776
gen 24777
mp 24576 3159 24778
intro 24779
dne 24780
mp 24606 3159 24781
intro 24782
gen 24783
mp 24579 24580 24784
intro 24785
dne 24786
intro 24787
mp 850 3159 24247
intro 24789
dne 24790
mp 751 24788 24791
intro 24792
mp 848 3159 3159
intro 24794
intro 24795
mp 850 3159 24796
intro 24797
dne 24798
mp 848 24793 24799
intro 24800
mp 851 3159 3159
intro 24802
intro 24803
mp 853 3159 24804
intro 24805
dne 24806
mp 851 24801 24807
intro 24808
mp 853 3159 12175
intro 24810
dne 24811
mp 254 24809 24812
intro 24813
mp 854 24814 3159
mp 24572 3159 24815
intro 24816
gen 24817
mp 856 3159 24818
intro 24819
dne 24820
mp 11405 3159 24821
intro 24822
gen 24823
mp 859 3159 24824
intro 24825
dne 24826
intro 24827
gen 24828
gen 24829
gen 24830
mp 903 24546 24831
intro 24832
* 373 591
s 24834
= 7 24835
imp 24836 89
all 24837
imp 24838 89
* 1 24835
+ 24840 5
= 762 24841
imp 24842 89
all 24843
imp 24844 89
imp 24845 89
imp 24839 24846
imp 24847 89
imp 24848 89
all 24849
imp 804 89
all 24851
imp 24852 89
= 994 266
imp 24854 89
all 24855
imp 24856 89
imp 24857 89
imp 264 24858
imp 24859 89
imp 24860 89
all 24861
imp 24862 89
all 24863
spec 410 584 3159
spec 24864 274 24865
spec 24853 5 24866
= 169 24835
imp 24868 89
all 24869
imp 24870 89
+ 24840 17
= 762 24872
imp 24873 89
all 24874
imp 24875 89
imp 24876 89
imp 24871 24877
imp 24878 89
* 633 762
s 24880
= 7 24881
imp 24882 89
all 24883
imp 24884 89
* 1 24881
+ 24886 5
= 795 24887
imp 24888 89
all 24889
imp 24890 89
imp 24891 89
imp 24885 24892
imp 24893 89
* 633 584
s 24895
= 169 24896
imp 24897 89
all 24898
imp 24899 89
* 1 24896
+ 24901 17
= 591 24902
imp 24903 89
all 24904
imp 24905 89
imp 24906 89
imp 24900 24907
imp 24908 89
= 7 24896
imp 24910 89
all 24911
imp 24912 89
+ 24901 5
= 591 24914
imp 24915 89
all 24916
imp 24917 89
imp 24918 89
imp 24913 24919
imp 24920 89
imp 24921 104
imp 24909 24922
* 635 591
s 24924
= 169 24925
imp 24926 89
all 24927
imp 24928 89
* 1 24925
+ 24930 17
= 762 24931
imp 24932 89
all 24933
imp 24934 89
imp 24935 89
imp 24929 24936
imp 24937 89
= 7 24925
imp 24939 89
all 24940
imp 24941 89
+ 24930 5
= 762 24943
imp 24944 89
all 24945
imp 24946 89
imp 24947 89
imp 24942 24948
imp 24949 89
imp 24950 104
imp 24938 24951
all 24952
* 373 762
s 24954
= 169 24955
imp 24956 89
all 24957
imp 24958 89
* 1 24955
+ 24960 17
= 795 24961
imp 24962 89
all 24963
imp 24964 89
imp 24965 89
imp 24959 24966
imp 24967 89
= 7 24955
imp 24969 89
all 24970
imp 24971 89
+ 24960 5
= 795 24973
imp 24974 89
all 24975
imp 24976 89
imp 24977 89
imp 24972 24978
imp 24979 89
imp 24980 104
imp 24968 24981
all 24982
all 24983
= 994 534
imp 24985 89
all 24986
imp 24987 89
imp 24988 89
imp 532 24989
imp 24990 89
= 994 689
imp 24992 89
all 24993
imp 24994 89
imp 24995 89
imp 688 24996
imp 24997 89
imp 24998 104
imp 24991 24999
all 25000
all 25001
all 25002
spec 702 274 3159
spec 25003 127 25004
spec 24984 17 25005
spec 24953 1 25006
spec 24923 5 25007
imp 24894 24921
imp 1677 25009
imp 755 23823
all 25011
spec 25012 17 3159
spec 25010 1 25013
mp 2011 25014 3159
mp 24848 25015 3159
mp 11897 25008 25016
mp 12063 25017 3159
subst 24894 1 5 25018 3159
mp 24879 3159 25019
intro 25020
gen 25021
mp 24850 24867 25022
intro 25023
dne 25024
intro 25025
intro 25026
intro 25027
gen 25028
gen 25029
gen 25030
gen 25031
gen 25032
gen 25033
gen 25034
mp 829 24833 25035
intro 25036
imp 436 358
imp 235 25038
all 25039
= 7875 5
imp 25041 89
all 25042
imp 25043 89
imp 25044 89
imp 25040 25045
imp 25046 89
imp 25047 89
imp 235 25048
imp 25049 89
imp 25050 89
all 25051
+ 1871 1
= 25053 5
imp 25054 89
all 25055
imp 25056 89
imp 25057 89
imp 361 25058
imp 25059 89
imp 25060 89
imp 235 25061
imp 25062 89
imp 25063 89
all 25064
imp 25065 89
spec 371 113 3159
spec 25066 5 25067
imp 804 273
imp 1472 25069
all 25070
all 25071
imp 25072 89
imp 1525 25073
imp 25074 89
imp 25075 89
all 25076
imp 25077 89
imp 25078 89
all 25079
imp 25080 89
imp 771 722
imp 755 25082
all 25083
all 25084
imp 25085 89
all 25086
imp 14196 358
imp 235 25088
all 25089
imp 804 722
imp 1472 25091
all 25092
all 25093
imp 25094 89
all 25095
imp 25096 89
imp 3506 25097
imp 25090 25098
imp 235 25099
imp 23822 722
imp 583 25101
all 25102
all 25103
imp 25104 89
all 25105
imp 25106 89
imp 10026 25107
imp 361 25108
imp 235 25109
all 25110
= 1135 593
imp 25112 89
all 25113
imp 25114 89
imp 25115 89
imp 590 25116
imp 25117 89
imp 25118 722
imp 583 25119
all 25120
all 25121
imp 25122 89
all 25123
imp 25124 89
imp 11942 25125
imp 361 25126
imp 235 25127
all 25128
all 25129
spec 735 127 3159
spec 25130 112 25131
spec 25111 17 25132
spec 25100 1 25133
mp 235 25134 3159
mp 25040 25135 3159
= 2262 7874
imp 25137 89
all 25138
imp 25139 89
= 1204 1871
imp 25141 89
all 25142
imp 25143 89
imp 25057 3506
imp 25144 25145
spec 10029 5514 10030
spec 25146 1 25147
= 5514 5514
spec 25138 5 3159
refl 5514
law 25151
mp 25149 25150 25152
intro 25153
mp 25140 25148 25154
mp 25044 25155 3159
mp 3212 25136 25156
imp 23822 273
imp 1069 25158
all 25159
all 25160
imp 25161 89
imp 17315 25162
imp 25163 89
imp 25164 89
all 25165
imp 25166 89
imp 25167 89
all 25168
imp 25169 89
= 634 23379
imp 25171 89
all 25172
imp 25173 89
* 1 23379
+ 25175 127
= 5 25176
imp 25177 89
all 25178
imp 25179 89
imp 25180 89
imp 25174 25181
imp 25182 89
= 127 23481
imp 25184 89
all 25185
imp 25186 89
imp 25187 89
imp 23479 25188
imp 25189 89
= 112 23481
imp 25191 89
all 25192
imp 25193 89
imp 25194 89
imp 23479 25195
imp 25196 89
imp 25190 25197
imp 1472 25198
all 25199
all 25200
imp 25201 89
imp 25183 25202
imp 25203 89
imp 25204 89
all 25205
imp 14196 488
imp 235 25207
all 25208
imp 6868 569
imp 235 25210
all 25211
s 14217
= 169 25213
imp 25214 89
all 25215
imp 25216 89
* 1 25213
+ 25218 17
= 5 25219
imp 25220 89
all 25221
imp 25222 89
imp 25223 89
imp 25217 25224
imp 25225 89
= 274 593
imp 25227 89
all 25228
imp 25229 89
imp 25230 89
imp 590 25231
imp 25232 89
imp 25233 607
imp 1069 25234
all 25235
all 25236
imp 25237 89
imp 25226 25238
imp 25239 89
imp 25240 89
all 25241
imp 25242 89
imp 354 25243
imp 25212 25244
imp 565 25245
imp 354 440
imp 235 25247
all 25248
= 5 12056
imp 25250 89
all 25251
imp 25252 89
imp 25253 89
imp 12055 25254
imp 25255 89
= 584 764
imp 25257 89
all 25258
imp 25259 89
imp 25260 89
imp 761 25261
imp 25262 89
= 112 764
imp 25264 89
all 25265
imp 25266 89
imp 25267 89
imp 761 25268
imp 25269 89
imp 25263 25270
imp 583 25271
all 25272
all 25273
imp 25274 89
imp 25256 25275
imp 25276 89
imp 25277 89
all 25278
imp 25279 89
imp 436 25280
imp 25249 25281
imp 432 25282
all 25283
spec 623 1 3159
spec 622 5 25285
spec 25284 112 25286
spec 25246 17 25287
mp 319 25288 3159
mp 25209 25289 3159
= 25053 17
imp 25291 89
all 25292
imp 25293 89
= 113 1871
imp 25295 89
all 25296
imp 25297 89
= 128 13946
imp 25299 89
all 25300
imp 25301 89
+ 13946 1
= 25303 5
imp 25304 89
all 25305
imp 25306 89
imp 25307 707
imp 25302 25308
spec 5783 7874 5784
spec 25309 5 25310
+ 17 274
= 25312 7874
spec 25296 274 3159
spec 5463 274 5464
mp 25313 25314 25315
intro 25316
mp 25298 25311 25317
mp 25294 25318 3159
mp 117 25290 25319
= 2256 1040
imp 25321 89
all 25322
imp 25323 89
+ 1045 584
= 17 25325
imp 25326 89
all 25327
imp 25328 89
imp 25329 89
imp 25324 25330
imp 25331 89
imp 23845 273
imp 1034 25333
all 25334
all 25335
imp 25336 89
imp 25332 25337
imp 25338 89
imp 25339 89
all 25340
imp 25341 89
imp 25342 89
all 25343
imp 25344 89
spec 25343 1 3159
imp 804 25197
imp 1472 25347
all 25348
all 25349
imp 25350 89
imp 25183 25351
imp 25352 89
spec 25165 17 3159
mp 25183 3159 3159
= 274 23754
imp 25356 89
all 25357
imp 25358 89
imp 25359 89
imp 23752 25360
imp 25361 89
= 127 23754
imp 25363 89
all 25364
imp 25365 89
imp 25366 89
imp 23752 25367
imp 25368 89
imp 25362 25369
imp 9181 25370
= 274 764
imp 25372 89
all 25373
imp 25374 89
imp 25375 89
imp 761 25376
imp 25377 89
imp 25263 25378
imp 1034 25379
all 25380
spec 25381 5 3159
spec 25371 1 25382
mp 1472 25383 3159
* 373 795
s 25385
= 7 25386
imp 25387 89
all 25388
imp 25389 89
* 1 25386
+ 25391 5
= 994 25392
imp 25393 89
all 25394
imp 25395 89
imp 25396 89
imp 25390 25397
imp 25398 89
imp 25399 25362
imp 9181 25400
imp 23845 25263
imp 1034 25402
all 25403
spec 25404 5 3159
spec 25401 1 25405
mp 1472 25406 3159
mp 804 25407 3159
mp 25190 25384 25408
intro 25409
intro 25410
gen 25411
gen 25412
mp 25350 25355 25413
intro 25414
mp 25353 25354 25415
intro 25416
mp 25167 25346 25417
intro 25418
intro 25419
mp 25201 3159 3159
intro 25421
intro 25422
mp 25203 3159 25423
intro 25424
dne 25425
mp 25201 25420 25426
intro 25427
intro 25355
intro 25429
mp 25203 3159 25430
intro 25431
dne 25432
mp 25183 25428 25433
intro 25434
mp 25204 25435 3159
mp 25345 3159 25436
intro 25437
gen 25438
mp 25206 25320 25439
intro 25440
dne 25441
mp 25170 3159 25442
intro 25443
gen 25444
mp 25087 25157 25445
intro 25446
dne 25447
intro 25448
mp 25044 3159 3159
intro 25450
intro 25451
mp 25046 3159 25452
intro 25453
dne 25454
mp 25044 25449 25455
intro 25456
mp 25040 3159 3159
intro 25458
intro 25459
mp 25046 3159 25460
intro 25461
dne 25462
mp 25040 25457 25463
intro 25464
mp 25047 3159 3159
intro 25466
intro 25467
mp 25049 3159 25468
intro 25469
dne 25470
mp 25047 25465 25471
intro 25472
mp 235 3159 3159
intro 25474
intro 25475
mp 25049 3159 25476
intro 25477
dne 25478
mp 235 25473 25479
intro 25480
mp 25050 25481 3159
mp 25081 3159 25482
intro 25483
gen 25484
mp 25052 25068 25485
intro 25486
dne 25487
gen 25488
gen 25489
gen 25490
gen 25491
mp 788 25037 25492
intro 25493
= 169 127
imp 25495 89
all 25496
imp 25497 89
imp 771 25197
imp 25498 25499
all 25500
all 25501
imp 25502 89
all 25503
imp 25504 89
imp 354 25505
all 25506
spec 25506 5 3159
mp 3862 25508 3994
intro 25509
= 169 633
imp 25511 89
all 25512
imp 25513 89
imp 25514 25499
all 25515
all 25516
imp 25517 89
all 25518
imp 25519 89
imp 495 25520
imp 25506 25521
all 25522
imp 258 723
all 25524
all 25525
imp 25526 89
all 25527
imp 25528 89
imp 16647 25529
ind 25506
= 0 266
imp 25532 89
all 25533
imp 25534 89
imp 25535 89
imp 264 25536
imp 25537 89
imp 23488 25538
imp 258 25539
all 25540
all 25541
spec 25527 0 3159
mp 25542 25543 24446
intro 25544
intro 25545
mp 25530 25531 25546
mp 354 3159 3159
imp 804 607
imp 9250 25549
all 25550
all 25551
imp 25552 89
all 25553
imp 25554 89
imp 23761 89
all 25556
imp 771 89
all 25558
imp 25559 89
= 795 266
imp 25561 89
all 25562
imp 25563 89
imp 25564 89
imp 264 25565
imp 25566 89
imp 25567 89
all 25568
imp 25569 89
all 25570
spec 410 274 3159
spec 25571 127 25572
spec 25560 5 25573
imp 23822 25270
imp 865 25575
all 25576
all 25577
imp 25578 89
all 25579
imp 25580 89
* 633 274
s 25582
= 169 25583
imp 25584 89
all 25585
imp 25586 89
* 1 25583
+ 25588 17
= 5 25589
imp 25590 89
all 25591
imp 25592 89
imp 25593 89
imp 25587 25594
imp 25595 89
imp 25378 25270
imp 755 25597
all 25598
all 25599
imp 25600 89
imp 25596 25601
imp 25602 89
imp 25603 89
all 25604
= 59 584
imp 25606 89
all 25607
imp 25608 89
imp 14196 25609
imp 235 25610
all 25611
* 635 584
s 25613
= 169 25614
imp 25615 89
all 25616
imp 25617 89
* 1 25614
+ 25619 17
= 5 25620
imp 25621 89
all 25622
imp 25623 89
imp 25624 89
imp 25618 25625
imp 25626 89
= 584 797
imp 25628 89
all 25629
imp 25630 89
imp 25631 89
imp 794 25632
imp 25633 89
= 112 797
imp 25635 89
all 25636
imp 25637 89
imp 25638 89
imp 794 25639
imp 25640 89
imp 25634 25641
imp 1472 25642
all 25643
all 25644
imp 25645 89
imp 25627 25646
imp 25647 89
imp 25648 89
all 25649
imp 25650 89
imp 14196 25651
imp 25612 25652
imp 3133 25653
= 59 591
imp 25655 89
all 25656
imp 25657 89
imp 354 25658
imp 235 25659
all 25660
= 5 24872
imp 25662 89
all 25663
imp 25664 89
imp 25665 89
imp 24871 25666
imp 25667 89
= 591 23815
imp 25669 89
all 25670
imp 25671 89
imp 25672 89
imp 23813 25673
imp 25674 89
= 112 23815
imp 25676 89
all 25677
imp 25678 89
imp 25679 89
imp 23813 25680
imp 25681 89
imp 25675 25682
imp 583 25683
all 25684
all 25685
imp 25686 89
imp 25668 25687
imp 25688 89
imp 25689 89
all 25690
imp 25691 89
imp 6868 25692
imp 25661 25693
imp 4052 25694
all 25695
= 762 593
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
imp 590 25701
imp 25702 89
imp 25703 607
imp 583 25704
all 25705
all 25706
imp 25707 89
imp 579 25708
imp 25709 89
imp 25710 89
all 25711
imp 25712 89
imp 354 25713
imp 572 25714
imp 565 25715
all 25716
all 25717
spec 623 5 3159
spec 25718 112 25719
spec 25696 17 25720
spec 25654 1 25721
mp 432 25722 3159
imp 11068 25609
imp 235 25724
spec 25725 1 3159
mp 235 25726 3159
imp 3212 108
imp 17261 25728
spec 125 1 3159
spec 124 112 25730
spec 25729 274 25731
mp 436 25732 3159
mp 7861 25733 3159
mp 6868 25727 25734
intro 25735
intro 25736
gen 25737
mp 443 25723 25738
= 3375 127
imp 25740 89
all 25741
imp 25742 89
imp 11942 108
imp 9981 25744
spec 124 584 25730
spec 25745 112 25746
* 633 591
s 25748
= 7 25749
imp 25750 89
all 25751
imp 25752 89
* 1 25749
+ 25754 5
= 762 25755
imp 25756 89
all 25757
imp 25758 89
imp 25759 89
imp 25753 25760
imp 25761 89
imp 25762 11101
imp 804 11119
all 25764
= 8 994
imp 25766 89
all 25767
imp 25768 89
imp 24860 25769
all 25770
all 25771
spec 628 584 3159
spec 25772 274 25773
spec 25765 17 25774
spec 25763 1 25775
mp 23761 25776 3159
mp 11068 25747 25777
mp 25743 25778 3159
mp 436 25739 25779
imp 23845 25641
imp 2781 25781
all 25782
all 25783
imp 25784 89
all 25785
imp 25786 89
spec 25785 1 3159
= 5 274
imp 25789 89
= 584 24973
imp 25791 89
all 25792
imp 25793 89
imp 25794 89
imp 24972 25795
imp 25796 89
= 127 24973
imp 25798 89
all 25799
imp 25800 89
imp 25801 89
imp 24972 25802
imp 25803 89
imp 25797 25804
imp 3555 25805
= 274 23815
imp 25807 89
all 25808
imp 25809 89
imp 25810 89
imp 23813 25811
imp 25812 89
imp 25675 25813
imp 1069 25814
all 25815
spec 25816 5 3159
spec 25806 1 25817
mp 755 25818 3159
* 373 994
s 25820
= 7 25821
imp 25822 89
all 25823
imp 25824 89
* 1 25821
+ 25826 5
= 1135 25827
imp 25828 89
all 25829
imp 25830 89
imp 25831 89
imp 25825 25832
imp 25833 89
imp 25834 25797
imp 3555 25835
imp 23869 25675
imp 1069 25837
all 25838
spec 25839 5 3159
spec 25836 1 25840
mp 755 25841 3159
mp 23822 25842 3159
mp 25378 25819 25843
intro 25844
spec 23961 274 23962
spec 23968 274 23969
mp 865 25847 3159
mp 16305 25846 25848
mp 25790 25849 3159
mp 755 25845 25850
mp 25270 3159 25851
intro 25852
* 6 762
s 25854
= 169 25855
imp 25856 89
all 25857
imp 25858 89
* 1 25855
+ 25860 17
= 127 25861
imp 25862 89
all 25863
imp 25864 89
imp 25865 89
imp 25859 25866
imp 25867 89
subst 5351 5 274 3159 5353
* 861 795
s 25870
= 7 25871
imp 25872 89
all 25873
imp 25874 89
* 1 25871
+ 25876 5
= 994 25877
imp 25878 89
all 25879
imp 25880 89
imp 25881 89
imp 25875 25882
imp 25883 89
* 1038 762
s 25885
= 7 25886
imp 25887 89
all 25888
imp 25889 89
* 1 25886
+ 25891 5
= 127 25892
imp 25893 89
all 25894
imp 25895 89
imp 25896 89
imp 25890 25897
imp 25898 89
= 634 25871
imp 25900 89
all 25901
imp 25902 89
+ 25876 127
= 994 25904
imp 25905 89
all 25906
imp 25907 89
imp 25908 89
imp 25903 25909
imp 25910 89
* 1038 994
s 25912
= 1002 25913
imp 25914 89
all 25915
imp 25916 89
* 1 25913
+ 25918 274
= 1135 25919
imp 25920 89
all 25921
imp 25922 89
imp 25923 89
imp 25917 25924
imp 25925 89
= 7 25913
imp 25927 89
all 25928
imp 25929 89
+ 25918 5
= 1135 25931
imp 25932 89
all 25933
imp 25934 89
imp 25935 89
imp 25930 25936
imp 25937 89
imp 25938 11191
imp 25926 25939
* 1003 1135
s 25941
= 169 25942
imp 25943 89
all 25944
imp 25945 89
* 1 25942
+ 25947 17
= 1256 25948
imp 25949 89
all 25950
imp 25951 89
imp 25952 89
imp 25946 25953
imp 25954 89
= 7 25942
imp 25956 89
all 25957
imp 25958 89
+ 25947 5
= 1256 25960
imp 25961 89
all 25962
imp 25963 89
imp 25964 89
imp 25959 25965
imp 25966 89
imp 25967 104
imp 25955 25968
all 25969
* 373 1256
s 25971
= 169 25972
imp 25973 89
all 25974
imp 25975 89
* 1 25972
+ 25977 17
= 1219 25978
imp 25979 89
all 25980
imp 25981 89
imp 25982 89
imp 25976 25983
imp 25984 89
= 7 25972
imp 25986 89
all 25987
imp 25988 89
+ 25977 5
= 1219 25990
imp 25991 89
all 25992
imp 25993 89
imp 25994 89
imp 25989 25995
imp 25996 89
imp 25997 104
imp 25985 25998
all 25999
all 26000
= 1248 534
imp 26002 89
all 26003
imp 26004 89
imp 26005 89
imp 532 26006
imp 26007 89
= 1248 689
imp 26009 89
all 26010
imp 26011 89
imp 26012 89
imp 688 26013
imp 26014 89
imp 26015 104
imp 26008 26016
all 26017
all 26018
all 26019
spec 702 795 3159
spec 26020 762 26021
spec 26001 274 26022
spec 25970 112 26023
spec 25940 1 26024
mp 25911 26025 3159
mp 25884 26026 3159
subst 25899 112 1 26027 3159
intro 26028
* 6 994
s 26030
= 169 26031
imp 26032 89
all 26033
imp 26034 89
* 1 26031
+ 26036 17
= 1135 26037
imp 26038 89
all 26039
imp 26040 89
imp 26041 89
imp 26035 26042
imp 26043 89
subst 3683 274 5 25869 3685
subst 26044 5 274 26045 3159
mp 25884 26029 26046
subst 25868 274 5 25869 26047
mp 25270 3159 26048
intro 26049
mp 25790 25853 26050
intro 26051
dne 26052
intro 26053
intro 26054
gen 26055
gen 26056
mp 25578 25788 26057
intro 26058
intro 26059
mp 25600 3159 3159
intro 26061
intro 26062
mp 25602 3159 26063
intro 26064
dne 26065
mp 25600 26060 26066
intro 26067
mp 25596 3159 3159
intro 26069
intro 26070
mp 25602 3159 26071
intro 26072
dne 26073
mp 25596 26068 26074
intro 26075
mp 25603 26076 3159
mp 25787 3159 26077
intro 26078
gen 26079
mp 25605 25780 26080
intro 26081
dne 26082
mp 25581 3159 26083
intro 26084
gen 26085
mp 25557 25574 26086
intro 26087
dne 26088
mp 25555 3159 26089
intro 26090
gen 26091
mp 25504 25548 26092
intro 26093
dne 26094
intro 26095
= 25 168
imp 26097 89
all 26098
imp 26099 89
imp 186 108
imp 26100 26101
spec 124 193 25730
spec 26102 17 26103
spec 102 1 3159
mp 102 26104 26105
mp 495 26106 3159
mp 354 26096 26107
intro 26108
intro 26109
gen 26110
mp 25523 25547 26111
mp 25507 25510 26112
intro 26113
intro 26114
intro 26115
gen 26116
gen 26117
gen 26118
gen 26119
mp 736 25494 26120
intro 26121
+ 542 5
= 26123 274
imp 26124 89
all 26125
imp 26126 89
imp 26127 89
imp 688 26128
imp 26129 89
+ 542 17
= 26131 274
imp 26132 89
all 26133
imp 26134 89
imp 26135 89
imp 532 26136
imp 26137 89
= 737 25583
imp 26139 89
all 26140
imp 26141 89
* 25583 1
+ 26143 112
= 26144 584
imp 26145 89
all 26146
imp 26147 89
imp 26148 89
imp 26142 26149
imp 26150 89
= 7 25583
imp 26152 89
all 26153
imp 26154 89
+ 26143 5
= 26156 584
imp 26157 89
all 26158
imp 26159 89
imp 26160 89
imp 26155 26161
imp 26162 89
imp 26163 5815
imp 26151 26164
* 25614 1
+ 26166 17
= 26167 591
imp 26168 89
all 26169
imp 26170 89
imp 26171 89
imp 25618 26172
imp 26173 89
= 7 25614
imp 26175 89
all 26176
imp 26177 89
+ 26166 5
= 26179 591
imp 26180 89
all 26181
imp 26182 89
imp 26183 89
imp 26178 26184
imp 26185 89
imp 26186 104
imp 26174 26187
all 26188
= 659 762
imp 26190 89
all 26191
imp 26192 89
imp 26193 89
imp 658 26194
imp 26195 89
= 379 762
imp 26197 89
all 26198
imp 26199 89
imp 26200 89
imp 377 26201
imp 26202 89
imp 26203 104
imp 26196 26204
all 26205
all 26206
spec 678 127 3159
spec 26207 259 26208
spec 26189 5 26209
spec 26165 1 26210
+ 25588 5
= 584 26212
imp 26213 89
all 26214
imp 26215 89
imp 26216 89
imp 26155 26217
imp 26218 89
imp 26219 26163
* 586 1
+ 26221 5
= 26222 591
imp 26223 89
all 26224
imp 26225 89
imp 26226 89
imp 590 26227
imp 26228 89
imp 600 26229
all 26230
= 762 266
imp 26232 89
all 26233
imp 26234 89
imp 26235 89
imp 264 26236
imp 26237 89
= 393 762
imp 26239 89
all 26240
imp 26241 89
imp 26242 89
imp 264 26243
imp 26244 89
imp 26238 26245
all 26246
all 26247
spec 683 127 3159
spec 26248 112 26249
spec 26231 17 26250
spec 26220 5 26251
mp 541 26252 3159
mp 26138 26211 26253
spec 26220 1 26251
mp 696 26255 3159
mp 26130 26254 26256
intro 26257
intro 26258
gen 26259
gen 26260
gen 26261
gen 26262
gen 26263
mp 703 26122 26264
intro 26265
mp 264 3159 3159
intro 26267
intro 26268
mp 272 3159 26269
intro 26270
dne 26271
mp 264 3159 26272
mp 270 3159 3159
intro 26274
intro 26275
mp 272 3159 26276
intro 26277
dne 26278
spec 26133 1 3159
* 500 5
+ 26281 17
= 26282 1
subst 7776 127 266 3159 7778
= 26282 42
= 542 533
spec 66 260 3159
spec 26286 1 26287
refl 393
law 26289
subst 26285 392 265 26288 26290
subst 26283 266 127 26284 26291
mp 394 26280 26292
intro 26293
mp 26135 3159 26294
intro 26295
gen 26296
mp 269 26279 26297
intro 26298
dne 26299
mp 397 26273 26300
intro 26301
intro 26302
gen 26303
gen 26304
gen 26305
gen 26306
mp 684 26266 26307
intro 26308
imp 645 89
all 26310
+ 640 17
= 641 26312
= 6094 5462
imp 26314 18867
spec 22480 17 22481
spec 26315 640 26316
+ 11760 127
= 26318 1
+ 19334 112
+ 11760 112
= 26320 26321
imp 354 5815
imp 121 26323
spec 214 5 3159
spec 26324 1 26325
= 737 635
imp 26327 89
all 26328
imp 26329 89
+ 1476 112
= 26331 584
+ 19334 127
= 26333 584
imp 26334 204
imp 26332 26335
imp 17839 26336
+ 1073 127
= 26338 591
+ 20224 274
= 26340 591
imp 26341 204
imp 26339 26342
imp 17937 26343
all 26344
= 2256 1003
imp 26346 89
all 26347
imp 26348 89
+ 1039 274
= 26350 762
+ 20073 17
= 26352 762
imp 26353 204
imp 26351 26354
imp 26349 26355
all 26356
all 26357
+ 1004 112
= 26359 795
* 1003 1
+ 26361 17
= 26362 795
imp 26363 204
imp 26360 26364
imp 7097 26365
all 26366
all 26367
all 26368
= 641 994
= 644 994
imp 26371 204
imp 26370 26372
imp 639 26373
all 26374
all 26375
all 26376
all 26377
spec 653 274 3159
spec 26378 127 26379
spec 26369 17 26380
spec 26358 112 26381
spec 26345 1 26382
spec 26337 5 26383
mp 26330 26384 3159
mp 645 26385 3159
mp 642 26386 3159
mp 108 26326 26387
= 26318 584
= 26320 584
imp 26390 354
imp 26389 26391
imp 8772 26392
+ 1073 274
= 26394 591
+ 20224 127
= 26396 591
imp 26397 204
imp 26395 26398
imp 8854 26399
all 26400
+ 1039 584
= 26402 762
imp 26403 26354
imp 18102 26404
all 26405
all 26406
spec 26369 112 26380
spec 26407 17 26408
spec 26401 5 26409
spec 26393 1 26410
mp 639 26411 3159
mp 642 26412 3159
mp 645 26413 3159
mp 204 26388 26414
subst 5351 5 1 26415 5353
subst 4450 1 5 26416 4452
refl 26312
law 26418
subst 26322 5 1 26417 26419
= 1 26331
refl 644
law 26422
subst 26421 644 274 3159 26423
subst 12367 644 26312 26420 26424
subst 26319 274 26312 26425 3159
mp 26313 26317 26426
mp 11674 3159 26427
intro 26428
gen 26429
mp 26311 3159 26430
intro 26431
dne 26432
mp 37 3159 26433
intro 26434
gen 26435
mp 662 3159 26436
intro 26437
dne 26438
intro 26439
mp 670 3159 3159
intro 26441
intro 26442
mp 672 3159 26443
intro 26444
dne 26445
mp 670 26440 26446
intro 26447
mp 377 3159 3159
intro 26449
intro 26450
mp 672 3159 26451
intro 26452
dne 26453
mp 377 26448 26454
intro 26455
mp 673 26456 3159
intro 26457
mp 663 3159 3159
intro 26459
intro 26460
mp 665 3159 26461
intro 26462
dne 26463
mp 663 26458 26464
intro 26465
mp 658 3159 3159
intro 26467
intro 26468
mp 665 3159 26469
intro 26470
dne 26471
mp 658 26466 26472
intro 26473
mp 666 26474 3159
intro 26475
intro 26476
gen 26477
gen 26478
gen 26479
gen 26480
mp 679 26309 26481
intro 26482
s 26318
+ 26484 1
= 26485 26318
imp 26486 89
all 26487
imp 26488 89
spec 181 641 3159
+ 26331 1
= 26491 26318
imp 26492 89
all 26493
imp 26494 89
= 26485 26331
imp 26496 89
all 26497
imp 26498 89
+ 12101 274
s 26500
+ 26501 1
+ 6138 127
= 26502 26503
imp 26504 89
all 26505
imp 26506 89
+ 26503 1
= 26508 5
imp 26509 89
all 26510
imp 26511 89
= 26502 5
imp 26513 89
all 26514
imp 26515 89
imp 26512 26516
imp 26507 26517
* 1038 127
+ 26519 584
s 26520
+ 26521 1
= 26522 17
imp 26523 89
all 26524
imp 26525 89
= 26522 5
imp 26527 89
all 26528
imp 26529 89
imp 108 26530
imp 26526 26531
all 26532
s 641
spec 125 26534 3159
spec 26533 644 26535
spec 26518 641 26536
+ 11760 635
+ 26538 1
= 26539 26331
imp 26540 89
all 26541
imp 26542 89
= 26485 26538
imp 26544 89
all 26545
imp 26546 89
+ 12101 861
= 26502 26548
imp 26549 89
all 26550
imp 26551 89
+ 26548 1
= 26553 5
imp 26554 89
all 26555
imp 26556 89
imp 26557 26516
imp 26552 26558
+ 640 633
spec 26533 26560 26535
spec 26559 644 26561
+ 11760 633
+ 26563 1
= 26564 26538
imp 26565 89
all 26566
imp 26567 89
= 26485 26563
imp 26569 89
all 26570
imp 26571 89
+ 12101 635
= 26502 26573
imp 26574 89
all 26575
imp 26576 89
+ 26573 1
= 26578 5
imp 26579 89
all 26580
imp 26581 89
imp 26582 26516
imp 26577 26583
+ 640 373
spec 26533 26585 26535
spec 26584 26560 26586
= 26534 26585
= 26484 1
imp 26589 26516
spec 110 26534 3159
spec 26590 26585 26591
= 1 26563
addS 640 112
law 26594
refl 26585
law 26596
subst 26593 26585 26534 26595 26597
mp 26588 26592 26598
mp 26572 26587 26599
+ 11760 1
= 26601 11760
imp 26602 89
all 26603
imp 26604 89
+ 12101 1
= 26606 12101
imp 26607 89
all 26608
imp 26609 89
+ 12101 5
= 26578 26611
imp 26612 89
all 26613
imp 26614 89
imp 3192 26615
imp 26610 26616
+ 26519 1
= 26618 26519
imp 26619 89
all 26620
imp 26621 89
+ 26519 17
+ 26623 1
+ 26519 5
= 26624 26625
imp 26626 89
all 26627
imp 26628 89
imp 108 26629
imp 26622 26630
all 26631
+ 24133 1
= 26633 112
imp 26634 89
all 26635
imp 26636 89
+ 24133 17
+ 26638 1
= 26639 135
imp 26640 89
all 26641
imp 26642 89
imp 108 26643
imp 26637 26644
all 26645
all 26646
spec 144 640 3159
spec 26647 640 26648
spec 26632 373 26649
spec 26617 633 26650
spec 92 640 3159
mp 26605 26651 26652
mp 639 26653 3159
mp 26568 26600 26654
mp 26547 26562 26655
+ 1476 1
= 26657 26331
imp 26658 89
all 26659
imp 26660 89
= 26539 1476
imp 26662 89
all 26663
imp 26664 89
= 26553 6138
imp 26666 89
all 26667
imp 26668 89
= 6139 5
imp 26670 89
all 26671
imp 26672 89
imp 26673 26557
imp 26669 26674
+ 26519 1038
+ 26676 1
= 26677 17
imp 26678 89
all 26679
imp 26680 89
= 26677 5
imp 26682 89
all 26683
imp 26684 89
imp 108 26685
imp 26681 26686
all 26687
spec 125 26560 3159
spec 26688 643 26689
spec 26675 644 26690
* 635 168
+ 26692 1
= 26693 1476
imp 26694 89
all 26695
imp 26696 89
= 26539 26692
imp 26698 89
all 26699
imp 26700 89
* 861 373
= 26553 26702
imp 26703 89
all 26704
imp 26705 89
+ 26702 1
= 26707 5
imp 26708 89
all 26709
imp 26710 89
imp 26711 26557
imp 26706 26712
* 633 6
spec 26688 26714 26689
spec 26713 643 26715
= 26560 26714
= 26538 1
imp 26718 26557
spec 110 26560 3159
spec 26719 26714 26720
= 1 26692
mulS 633 5
law 26723
refl 26714
law 26725
subst 26722 26714 26560 26724 26726
mp 26717 26721 26727
mp 26701 26716 26728
= 26707 1073
imp 26730 89
all 26731
imp 26732 89
imp 3682 26733
imp 12100 26734
= 1197 1038
imp 26736 89
all 26737
imp 26738 89
= 6148 1039
imp 26740 89
all 26741
imp 26742 89
imp 108 26743
imp 26739 26744
all 26745
* 1003 17
+ 26747 1
= 26748 148
imp 26749 89
all 26750
imp 26751 89
imp 108 26752
imp 9111 26753
all 26754
all 26755
spec 157 633 3159
spec 26756 633 26757
spec 26746 6 26758
spec 26735 1 26759
mp 12096 26760 12134
mp 186 26761 3159
mp 26697 26729 26762
mp 26665 26691 26763
= 644 644
spec 26659 17 3159
mp 26765 26766 26423
intro 26767
mp 26661 26764 26768
mp 26543 26656 26769
mp 26499 26537 26770
= 644 641
= 26331 1
imp 26773 26512
spec 110 644 3159
spec 26774 641 26775
= 1 26318
refl 641
law 26778
subst 26777 641 274 3159 26779
subst 26773 274 641 26780 3159
mp 26772 26776 26781
mp 26495 26771 26782
mp 26489 26490 26783
intro 26784
mp 186 26785 23010
intro 26786
dne 26787
intro 26788
intro 26789
intro 26790
gen 26791
gen 26792
gen 26793
gen 26794
gen 26795
gen 26796
mp 654 26483 26797
intro 26798
imp 4450 89
spec 210 1 3159
spec 209 5 26801
mp 204 26802 16453
subst 4450 1 5 3159 4452
mp 104 9838 26804
mp 108 3159 26805
intro 26806
mp 26800 26803 26807
intro 26808
gen 26809
gen 26810
mp 632 26799 26811
intro 26812
+ 5 265
= 26814 127
spec 17259 265 3159
* 5 500
+ 17 26817
= 26818 1
spec 3785 265 3786
subst 26819 266 127 26284 26820
mp 26815 26816 26821
intro 26822
mp 17261 3159 26823
intro 26824
gen 26825
mp 269 26279 26826
intro 26827
dne 26828
intro 26829
gen 26830
gen 26831
gen 26832
gen 26833
mp 629 26813 26834
intro 26835
* 6 274
s 26837
* 26838 1
* 25583 17
s 26840
= 26839 26841
imp 26842 89
all 26843
imp 26844 89
imp 18460 26845
all 26846
imp 26847 89
all 26848
imp 204 440
imp 235 26850
all 26851
* 6 584
s 26853
* 26854 1
* 23748 17
s 26856
= 26855 26857
imp 26858 89
all 26859
imp 26860 89
imp 495 26861
all 26862
imp 26863 89
all 26864
imp 26865 89
imp 26852 26866
imp 432 26867
spec 514 17 3159
spec 26868 5 26869
mp 565 26870 3159
mp 572 26871 3159
+ 25588 112
= 5 26873
imp 26874 89
all 26875
imp 26876 89
imp 26877 89
imp 26142 26878
imp 26879 89
imp 771 25270
imp 755 26881
all 26882
all 26883
imp 26884 89
imp 26880 26885
imp 26886 89
imp 26887 89
all 26888
imp 26889 89
s 26281
* 499 274
+ 26892 17
* 26891 26893
+ 274 26894
= 26895 534
imp 26896 89
all 26897
imp 26898 89
imp 26899 89
imp 532 26900
imp 26901 89
* 25614 112
s 26903
* 25613 591
+ 26905 127
* 26904 26906
+ 591 26907
= 26908 593
imp 26909 89
all 26910
imp 26911 89
imp 26912 89
imp 590 26913
imp 26914 89
imp 600 26915
imp 583 26916
all 26917
all 26918
imp 26919 89
imp 26902 26920
imp 26921 89
s 392
* 259 127
+ 26924 5
* 26923 26925
+ 127 26926
spec 26888 26927 3159
= 25 499
imp 26929 89
all 26930
imp 26931 89
imp 121 23967
spec 175 5 3159
spec 26933 259 26934
= 128 499
imp 26936 89
all 26937
imp 26938 89
imp 3212 121
imp 7851 26940
spec 6369 112 6370
spec 26941 259 26942
mp 7847 26943 3159
= 16870 499
imp 26945 89
all 26946
imp 26947 89
= 2262 16907
imp 26949 89
all 26950
imp 26951 89
imp 16916 3212
imp 26952 26953
= 1204 17
imp 26955 89
all 26956
imp 26957 89
imp 108 3506
imp 26958 26959
all 26960
spec 125 112 3159
spec 26961 3761 26962
spec 26954 259 26963
= 112 3761
imp 11191 3212
spec 110 112 3159
spec 26966 3761 26967
= 1 3841
spec 56 112 3159
refl 3761
law 26971
subst 26969 3761 112 26970 26972
mp 26965 26968 26973
mp 16869 26964 26974
= 16908 640
imp 26976 89
all 26977
imp 26978 89
imp 3212 26979
imp 19197 26980
= 231 635
imp 26982 89
all 26983
imp 26984 89
= 16933 1476
imp 26986 89
all 26987
imp 26988 89
imp 108 26989
imp 26985 26990
all 26991
spec 16941 168 16942
spec 26992 112 26993
spec 26981 112 26994
mp 19193 26995 19206
spec 92 112 3159
mp 18293 26996 26997
mp 26948 26975 26998
mp 26939 26944 26999
mp 26932 26935 27000
mp 532 3159 27001
* 1 26925
+ 27003 127
* 27004 260
+ 27005 5
= 26927 27006
spec 26897 27004 3159
s 542
* 27009 26893
+ 274 27010
* 1 26893
+ 27012 274
* 27013 500
+ 27014 17
= 27011 27015
s 26143
* 25582 584
+ 27018 5
* 27017 27019
+ 584 27020
* 1 27019
+ 27022 584
* 27023 25583
+ 27024 5
= 27021 27025
all 27026
s 26166
* 25613 17
+ 27029 5
* 27028 27030
+ 17 27031
* 1 27030
+ 27033 17
* 27034 25614
+ 27035 5
= 27032 27036
all 27037
all 27038
spec 527 259 3159
spec 27039 127 27040
spec 27027 5 27041
spec 27016 1 27042
mp 27007 27008 27043
intro 27044
mp 26899 27002 27045
intro 27046
mp 26902 3159 27047
= 26221 26907
imp 27049 89
all 27050
imp 27051 89
* 24835 1
= 27053 5
imp 27054 89
all 27055
imp 27056 89
= 10725 24872
imp 27058 89
all 27059
imp 27060 89
imp 27061 89
imp 24871 27062
imp 27063 89
imp 27057 27064
imp 24879 27065
+ 27018 112
* 26841 27067
= 169 24881
imp 27069 89
all 27070
imp 27071 89
+ 24886 17
= 795 27073
imp 27074 89
all 27075
imp 27076 89
imp 27077 89
imp 27072 27078
imp 27079 89
* 24881 1
= 27081 5
imp 27082 89
all 27083
imp 27084 89
+ 795 5
= 27086 27073
imp 27087 89
all 27088
imp 27089 89
imp 27090 89
imp 27072 27091
imp 27092 89
imp 27085 27093
imp 27080 27094
all 27095
= 169 25386
imp 27097 89
all 27098
imp 27099 89
+ 25391 17
= 994 27101
imp 27102 89
all 27103
imp 27104 89
imp 27105 89
imp 27100 27106
imp 27107 89
* 25386 1
= 27109 5
imp 27110 89
all 27111
imp 27112 89
+ 994 5
= 27114 27101
imp 27115 89
all 27116
imp 27117 89
imp 27118 89
imp 27100 27119
imp 27120 89
imp 27113 27121
imp 27108 27122
all 27123
all 27124
= 1135 534
imp 27126 89
all 27127
imp 27128 89
imp 27129 89
imp 532 27130
imp 27131 89
+ 1135 5
= 27133 534
imp 27134 89
all 27135
imp 27136 89
imp 27137 89
imp 532 27138
imp 27139 89
imp 546 27140
imp 27132 27141
all 27142
all 27143
all 27144
spec 560 584 3159
spec 27145 274 27146
spec 27125 5 27147
spec 27096 1 27148
spec 27066 27068 27149
mp 600 27150 3159
= 26221 26904
imp 27152 89
all 27153
imp 27154 89
* 861 591
s 27156
* 27157 127
s 27158
= 27053 27159
imp 27160 89
all 27161
imp 27162 89
* 27159 5
= 27053 27164
imp 27165 89
all 27166
imp 27167 89
imp 27163 27168
= 27081 17
imp 27170 89
all 27171
imp 27172 89
= 27081 69
imp 27174 89
all 27175
imp 27176 89
imp 27173 27177
all 27178
spec 339 26838 3159
spec 27179 26841 27180
spec 27169 27067 27181
* 6 591
s 27183
* 27184 1
= 27185 27159
imp 27186 89
all 27187
imp 27188 89
imp 3501 27189
spec 27190 5 3159
mp 583 27191 3159
mp 27155 27182 27192
mp 27052 27151 27193
intro 27194
intro 27195
gen 27196
gen 27197
mp 26919 27048 27198
intro 27199
mp 26922 26928 27200
intro 27201
mp 26890 3159 27202
intro 27203
gen 27204
mp 26849 26872 27205
intro 27206
dne 27207
intro 27208
intro 27209
intro 27210
gen 27211
gen 27212
gen 27213
gen 27214
mp 624 26836 27215
intro 27216
mp 532 3159 3159
intro 27218
intro 27219
mp 540 3159 27220
intro 27221
dne 27222
mp 532 3159 27223
mp 538 3159 3159
intro 27225
intro 27226
mp 540 3159 27227
intro 27228
dne 27229
+ 584 17
= 27231 26873
imp 27232 89
all 27233
imp 27234 89
= 26143 17
imp 27236 89
all 27237
+ 25619 127
= 1567 27239
imp 27240 89
all 27241
imp 27242 89
* 8 25583
+ 27244 112
= 27231 27245
spec 27241 8 3159
* 18 25614
+ 27248 127
= 5462 27249
* 5 25583
+ 27251 112
subst 22231 584 27252 3159 22340
* 17 25614
+ 27254 127
+ 27255 1
= 27256 27249
* 25614 5
= 1 27258
refl 26143
law 27260
subst 27259 26143 17 3159 27261
subst 8184 17 26143 27262 8568
+ 27255 27258
= 27264 1
* 1 20463
+ 275 112
+ 20464 27267
+ 5 27268
+ 4003 27269
+ 27266 27270
+ 1 27271
= 1 27249
= 27249 1
+ 20464 275
+ 5 27275
+ 4003 27276
+ 27266 27277
+ 1 27278
+ 27279 112
+ 20483 11192
+ 17 27281
+ 2406 27282
+ 21633 27283
+ 5 27284
+ 27285 127
= 27286 1
+ 27278 112
+ 1 27288
+ 27284 127
+ 5 27290
= 27291 8
= 27290 1
+ 27277 112
+ 27266 27294
+ 27283 127
+ 21633 27296
+ 21633 1
= 27297 27298
= 27296 1
+ 27276 112
+ 4003 27301
+ 27282 127
+ 2406 27303
+ 2406 1
= 27304 27305
= 27303 1
+ 27275 112
+ 5 27308
+ 27281 127
+ 17 27310
= 27311 25
+ 27281 1
+ 11192 1
+ 20483 27314
= 27313 27315
+ 20612 5
+ 27317 1
+ 20612 8
= 27318 27319
all 27320
spec 23 20464 3159
spec 27321 275 27322
spec 27316 112 27323
refl 27309
law 27325
subst 27312 27308 27268 27324 27326
+ 27282 1
+ 17 27313
= 27328 27329
spec 14002 27275 14003
spec 27330 112 27331
subst 27307 27309 27269 27327 27332
refl 27302
law 27334
subst 27306 27301 27269 27333 27335
+ 27283 1
+ 2406 27328
= 27337 27338
+ 14324 5
+ 27340 1
+ 14324 8
= 27341 27342
all 27343
spec 23 4003 3159
spec 27344 27276 27345
spec 27339 112 27346
subst 27300 27302 27270 27336 27347
refl 27295
law 27349
subst 27299 27294 27270 27348 27350
+ 27284 1
+ 21633 27337
= 27352 27353
+ 21640 5
+ 27355 1
+ 21640 8
= 27356 27357
all 27358
spec 23 27266 3159
spec 27359 27277 27360
spec 27354 112 27361
subst 27293 27295 27271 27351 27362
refl 27289
law 27364
subst 27292 27288 27271 27363 27365
+ 27285 1
+ 5 27352
= 27367 27368
spec 22 27278 13854
spec 27369 112 27370
subst 27287 27289 27272 27366 27371
= 27249 6094
= 27248 1
+ 20463 274
+ 51 27375
* 13 27376
+ 20456 584
+ 51 27378
* 12203 27379
= 27380 1
+ 27266 4003
+ 1 27382
+ 27383 27276
+ 21633 2406
+ 5 27385
+ 27386 27282
= 27387 1
+ 27382 27276
+ 1 27389
+ 27385 27282
+ 5 27391
= 27392 8
+ 27385 1
+ 21633 27305
= 27394 27395
spec 27359 4003 27360
spec 27396 27276 27397
refl 27390
law 27399
subst 27393 27389 27278 27398 27400
+ 27386 1
+ 5 27394
= 27402 27403
spec 22 27382 13854
spec 27404 27276 27405
subst 27388 27390 27279 27401 27406
* 1 27376
* 5 27376
+ 27408 27409
* 5 27379
* 17 27379
+ 27411 27412
= 27413 1
+ 27383 27409
+ 27386 27412
= 27416 27402
= 27412 1
* 5 27375
+ 2844 27419
* 17 27378
+ 13751 27421
= 27422 1
+ 5 27419
+ 17 27421
= 27425 25
+ 20456 1
* 17 27427
+ 20483 70
= 27428 27429
spec 14029 20463 14030
spec 27430 274 27431
refl 27424
law 27433
subst 27426 27419 27275 27432 27434
+ 1 27421
= 27422 27436
refl 27420
law 27438
subst 27437 2844 5 5143 27439
subst 27423 27424 27276 27435 27440
spec 14028 27375 14031
subst 27418 27420 27276 27441 27442
refl 27415
law 27444
subst 27417 27409 27276 27443 27445
+ 1 27412
= 27413 27447
= 27411 1
* 1 27375
+ 52 27450
* 5 27378
+ 2844 27452
= 27453 1
+ 1 27450
+ 5 27452
= 27456 8
* 5 27427
+ 21633 59
= 27458 27459
spec 73 20463 13310
spec 27460 274 27461
refl 27455
law 27463
subst 27457 27450 27382 27462 27464
+ 1 27452
= 27453 27466
refl 27451
law 27468
subst 27467 52 1 13303 27469
subst 27454 27455 27383 27465 27470
spec 13309 27375 13311
subst 27449 27451 27383 27471 27472
refl 27410
law 27474
subst 27448 27408 27383 27473 27475
subst 27414 27415 27384 27446 27476
* 12203 1
+ 59 70
= 27478 27479
spec 79 5 13813
spec 27480 27376 27481
subst 27381 27410 27384 27477 27482
subst 27381 27384 27279 27407 27483
* 13 25583
* 12203 25614
= 27486 27478
= 25614 1
+ 27375 51
+ 27378 51
= 27490 1
+ 20463 11000
+ 20456 231
+ 51 27427
= 27493 27494
+ 20485 8
+ 20485 1
+ 5 27497
= 27496 27498
all 27499
spec 34 20463 3159
spec 27500 51 27501
spec 27495 274 27502
+ 20463 5504
+ 20456 2593
= 27505 27427
refl 27504
law 27507
subst 27506 5504 11000 11005 27508
+ 27378 1
+ 20456 1204
= 27510 27511
+ 20485 5
+ 27513 1
= 27514 27496
all 27515
spec 23 20463 3159
spec 27516 274 27517
spec 27512 51 27518
subst 27491 27504 27492 27509 27519
subst 27491 27492 27376 27503 27520
s 27375
= 1 27490
+ 27375 0
s 27524
+ 27378 0
s 27526
= 27527 193
add0 27375
law 27529
refl 27525
law 27531
subst 27528 27524 27375 27530 27532
addS 27375 0
law 27534
subst 27491 27525 27522 27533 27535
refl 27489
law 27537
subst 27523 27489 27522 27536 27538
= 25614 193
= 25613 1
* 5490 274
* 11000 584
= 27543 1
+ 274 20463
spec 11003 20463 11004
+ 16907 20463
+ 16231 20456
+ 1 20456
= 27548 27549
spec 56 274 3159
refl 27547
law 27552
subst 27550 16907 274 27551 27553
= 21588 21590
spec 6086 127 6087
spec 27555 274 27556
subst 27544 27547 27545 27554 27557
subst 27544 27545 27375 27546 27558
= 25613 5235
= 635 1
= 1 5504
= 5504 1
= 5054 193
add0 127
law 27565
refl 6101
law 27567
subst 27564 6100 127 27566 27568
addS 127 0
law 27570
subst 27563 6101 633 27569 27571
refl 5502
law 27573
subst 27562 5502 633 27572 27574
subst 27561 5502 5490 5507 27575
refl 25582
law 27577
subst 27560 633 5490 27576 27578
subst 27541 27542 27375 27559 27579
refl 25583
law 27581
subst 27540 25582 27375 27580 27582
subst 27488 27522 27489 27539 27583
subst 27488 27489 27376 27521 27584
refl 27485
law 27586
subst 27487 25583 27376 27585 27587
= 27248 25619
spec 3785 1 3786
refl 27244
law 27591
subst 27589 8 13 27590 27592
subst 27374 27485 27377 27588 27593
subst 27374 27377 27279 27484 27594
refl 27245
law 27596
subst 27373 27244 27279 27595 27597
subst 27274 27280 27272 27372 27598
subst 27273 27245 27272 27599 27597
+ 27269 27383
+ 11192 127
+ 20483 27602
+ 17 27603
+ 27604 27386
= 27605 1
+ 4003 27268
+ 27266 27607
+ 1 27608
+ 5 27609
+ 2406 27603
+ 21633 27611
+ 5 27612
+ 17 27613
= 27614 1
+ 5 27608
+ 1 27616
+ 17 27612
+ 5 27618
= 27619 8
= 27618 1
+ 5 27607
+ 27266 27622
+ 17 27611
+ 21633 27624
= 27625 27298
+ 17 27305
+ 2406 25
= 27627 27628
+ 5 113
= 14000 27630
all 27631
spec 34 5 3159
spec 27632 4003 27633
spec 27629 27268 27634
refl 27623
law 27636
subst 27626 27622 27270 27635 27637
+ 17 27298
+ 21633 25
= 27639 27640
spec 27632 27266 27633
spec 27641 27607 27642
subst 27621 27623 27271 27638 27643
refl 27617
law 27645
subst 27620 27616 27271 27644 27646
spec 27632 1 27633
spec 32 27608 27648
subst 27615 27617 27272 27647 27649
+ 27268 27383
+ 5 27651
+ 27603 27386
+ 17 27653
= 27654 25
= 27653 1
+ 4003 27267
+ 27266 27657
+ 1 27658
+ 20464 27659
+ 2406 27602
+ 21633 27661
+ 5 27662
+ 20483 27663
= 27664 1
+ 20464 27658
+ 1 27666
+ 20483 27662
+ 5 27668
= 27669 8
= 27668 1
+ 20464 27657
+ 27266 27672
+ 20483 27661
+ 21633 27674
= 27675 27298
+ 20483 27305
+ 20483 1
+ 2406 27678
= 27677 27679
+ 20612 1
+ 5 27681
= 27319 27682
all 27683
spec 34 20464 3159
spec 27684 4003 27685
spec 27680 27267 27686
refl 27673
law 27688
subst 27676 27672 27607 27687 27689
+ 20483 27298
+ 21633 27678
= 27691 27692
spec 27684 27266 27685
spec 27693 27657 27694
subst 27671 27673 27608 27690 27695
refl 27667
law 27697
subst 27670 27666 27608 27696 27698
+ 20483 8
+ 5 27678
= 27700 27701
spec 27684 1 27685
spec 27702 27658 27703
subst 27665 27667 27609 27699 27704
+ 27267 27383
+ 20464 27706
+ 27602 27386
+ 20483 27708
= 27709 27678
= 27708 1
+ 4003 112
+ 27266 27712
+ 1 27713
+ 275 27714
+ 2406 127
+ 21633 27716
+ 5 27717
+ 11192 27718
= 27719 1
+ 275 27713
+ 1 27721
+ 11192 27717
+ 5 27723
= 27724 8
= 27723 1
+ 275 27712
+ 27266 27727
+ 11192 27716
+ 21633 27729
= 27730 27298
+ 11192 27305
+ 2406 27314
= 27732 27733
+ 11273 8
+ 5 19999
= 27735 27736
all 27737
spec 34 275 3159
spec 27738 4003 27739
spec 27734 112 27740
refl 27728
law 27742
subst 27731 27727 27657 27741 27743
+ 11192 27298
+ 21633 27314
= 27745 27746
spec 27738 27266 27739
spec 27747 27712 27748
subst 27726 27728 27658 27744 27749
refl 27722
law 27751
subst 27725 27721 27658 27750 27752
+ 11192 8
+ 5 27314
= 27754 27755
spec 27738 1 27739
spec 27756 27713 27757
subst 27720 27722 27659 27753 27758
+ 112 27383
+ 275 27760
+ 127 27386
+ 11192 27762
= 27763 27314
= 27762 1
+ 112 27382
+ 1 27766
+ 127 27385
+ 5 27768
= 27769 8
= 27768 1
+ 112 4003
+ 27266 27772
+ 127 2406
+ 21633 27774
= 27775 27298
spec 6095 4003 6096
refl 27773
law 27778
subst 27776 27772 27712 27777 27779
+ 127 27298
+ 21633 128
= 27781 27782
+ 274 8
+ 5 2262
= 27784 27785
all 27786
spec 34 112 3159
spec 27787 27266 27788
spec 27783 4003 27789
subst 27771 27773 27713 27780 27790
refl 27767
law 27792
subst 27770 27766 27713 27791 27793
spec 27787 1 27788
spec 5497 27382 27795
subst 27765 27767 27714 27794 27796
refl 27761
law 27798
subst 27764 27760 27714 27797 27799
+ 27602 1
+ 11192 128
= 27801 27802
+ 11273 5
+ 27804 1
= 27805 27735
all 27806
spec 23 275 3159
spec 27807 112 27808
spec 27803 27383 27809
subst 27711 27761 27715 27800 27810
subst 27711 27715 27659 27759 27811
refl 27707
law 27813
subst 27710 27706 27659 27812 27814
+ 27603 1
+ 20483 27801
= 27816 27817
spec 27321 27267 27322
spec 27818 27383 27819
subst 27656 27707 27660 27815 27820
subst 27656 27660 27609 27705 27821
refl 27652
law 27823
subst 27655 27651 27609 27822 27824
+ 27604 1
+ 17 27816
= 27826 27827
spec 14002 27268 14003
spec 27828 27383 27829
subst 27606 27652 27610 27825 27830
subst 27606 27610 27272 27650 27831
+ 27269 26143
+ 27604 27258
= 27834 27826
= 27258 1
* 27376 1
* 27379 5
= 27838 1
* 27375 1
+ 55 27840
* 27378 5
+ 240 27842
= 27843 1
+ 1 27840
+ 5 27842
= 27846 8
= 27842 1
* 20463 1
+ 27849 4002
* 20456 5
+ 27851 3867
= 27852 1
+ 27266 4002
+ 21633 3867
= 27855 27298
refl 27854
law 27857
subst 27856 4002 4003 20983 27858
= 27852 21597
= 27851 1
* 127 4003
* 274 2406
= 27863 1
* 5369 274
* 275 1
* 5 4002
= 27866 27867
spec 85 127 5365
spec 27868 274 27869
* 4489 274
* 5380 584
= 27872 5235
spec 4004 1 4005
refl 27871
law 27875
subst 27873 4489 5369 27874 27876
= 1 27872
spec 12725 1 12726
spec 5383 274 27879
subst 27878 27871 27862 27880 27876
subst 27864 27871 27865 27877 27881
subst 27864 27865 27266 27870 27882
* 127 4002
* 274 3867
= 27885 4002
refl 27884
law 27887
subst 27886 4002 4003 20983 27888
spec 21801 1 21802
subst 27861 27884 27862 27889 27890
subst 27861 27862 27266 27883 27891
refl 27850
law 27893
subst 27860 27849 27266 27892 27894
subst 27853 27854 27382 27859 27895
* 27378 1
+ 21799 13336
= 27897 27898
* 27513 1
+ 21825 59
= 27900 27901
all 27902
spec 80 20463 3159
spec 27903 274 27904
spec 27899 1 27905
subst 27848 27850 27382 27896 27906
refl 27845
law 27908
subst 27847 27840 27382 27907 27909
+ 1 27842
= 27843 27911
refl 27841
law 27913
subst 27912 55 1 21599 27914
subst 27844 27845 27383 27910 27915
* 27379 1
+ 55 27897
= 27917 27918
spec 6086 27375 6087
spec 27919 1 27920
subst 27839 27841 27383 27916 27921
= 27258 64
subst 27923 25583 27376 27585 27261
subst 27836 27837 27383 27922 27924
refl 27833
law 27926
subst 27835 26143 27383 27925 27927
+ 1 27258
= 27264 27929
= 27255 1
= 27255 6094
= 27254 1
= 27254 70
refl 27251
law 27935
subst 27934 25583 27376 27585 27936
subst 27933 27409 27276 27443 27937
refl 27252
law 27939
subst 27932 27251 27276 27938 27940
subst 27931 27301 27269 27333 27941
+ 27252 26143
refl 27943
law 27944
subst 27930 27252 27269 27942 27945
subst 27265 27833 27601 27928 27946
subst 27265 27601 27272 27832 27947
subst 27265 27272 27245 27600 27948
subst 27257 26143 17 27263 27949
subst 27250 27252 584 27253 27950
mp 27246 27247 27951
intro 27952
mp 27243 3159 27953
intro 27954
gen 27955
mp 27238 3159 27956
intro 27957
dne 27958
mp 27235 3159 27959
intro 27960
gen 27961
mp 537 27230 27962
intro 27963
dne 27964
mp 551 27224 27965
intro 27966
intro 27967
intro 27968
gen 27969
gen 27970
gen 27971
gen 27972
gen 27973
mp 561 27217 27974
intro 27975
+ 5050 17
* 738 27977
+ 112 27978
= 27979 1
* 1 10007
* 112 112
* 17 27982
* 1 27983
+ 5 13740
+ 27984 27985
+ 27981 27986
+ 20453 27987
+ 64 27988
* 5 27977
+ 27990 112
* 27991 633
+ 27992 17
= 1 27993
= 27993 1
+ 27984 13740
+ 27981 27996
+ 20453 27997
+ 64 27998
+ 27999 5
* 5 11049
* 127 127
* 112 28002
* 5 28003
+ 112 11049
+ 28004 28005
+ 28001 28006
+ 12659 28007
+ 9997 28008
+ 28009 17
= 28010 1
+ 27998 5
+ 64 28012
+ 28008 17
+ 9997 28014
= 28015 9998
= 28014 1
+ 27997 5
+ 20453 28018
+ 28007 17
+ 12659 28020
= 28021 20519
= 28020 1
+ 27996 5
+ 27981 28024
+ 28006 17
+ 28001 28026
+ 28001 1
= 28027 28028
= 28026 1
+ 13740 5
+ 27984 28031
+ 28005 17
+ 28004 28033
+ 28004 1
= 28034 28035
= 28033 1
+ 5 10007
+ 17 28038
+ 112 25
+ 17 113
= 28040 28041
spec 5498 5 5499
spec 28042 10007 28043
+ 17 21159
+ 11049 17
+ 112 28046
= 28047 113
= 11050 13754
spec 15 10007 3159
spec 28049 5 28050
refl 28045
law 28052
subst 28048 21159 28038 28051 28053
+ 28005 1
+ 112 11050
= 28055 28056
spec 5517 10007 5518
spec 28057 5 28058
subst 28037 28045 28039 28054 28059
subst 28037 28039 27985 28044 28060
refl 28032
law 28062
subst 28036 28031 27985 28061 28063
+ 28006 1
+ 28004 28055
= 28065 28066
* 274 274
* 127 28068
* 17 28069
+ 28070 5
+ 28071 1
+ 28070 8
= 28072 28073
all 28074
spec 23 27984 3159
spec 28075 13740 28076
spec 28067 5 28077
subst 28030 28032 27986 28064 28078
refl 28025
law 28080
subst 28029 28024 27986 28079 28081
+ 28007 1
+ 28001 28065
= 28083 28084
* 17 20463
+ 28086 5
+ 28087 1
+ 28086 8
= 28088 28089
all 28090
spec 23 27981 3159
spec 28091 27996 28092
spec 28085 5 28093
subst 28023 28025 27987 28082 28094
refl 28019
law 28096
subst 28022 28018 27987 28095 28097
+ 28008 1
+ 12659 28083
= 28099 28100
spec 20891 27997 20892
spec 28101 5 28102
subst 28017 28019 27988 28098 28103
refl 28013
law 28105
subst 28016 28012 27988 28104 28106
+ 28009 1
+ 9997 28099
= 28108 28109
spec 22052 27998 22053
spec 28110 5 28111
subst 28011 28013 27989 28107 28112
= 27993 42
= 27992 1
+ 27981 17
+ 64 28116
* 28117 5436
+ 28001 112
+ 9997 28119
* 28120 5490
= 28121 1
+ 64 20453
+ 28123 27997
+ 9997 12659
+ 28125 1
+ 9997 20519
= 28126 28127
spec 22052 20453 22053
spec 28128 27997 28129
* 64 5436
* 28116 5436
+ 28131 28132
* 9997 5490
* 28119 5490
+ 28134 28135
= 28136 1
+ 28123 28132
+ 28125 28135
= 28139 28126
= 28135 1
+ 27981 27984
+ 28142 13740
+ 28001 28004
+ 28144 1
+ 28001 28035
= 28145 28146
spec 28091 27984 28092
spec 28147 13740 28148
* 27981 5436
+ 28150 13748
* 28001 5490
+ 28152 13749
= 28153 1
+ 28142 13748
+ 28144 13749
= 28156 28145
refl 28155
law 28158
subst 28157 13748 13740 13765 28159
= 28153 14017
= 28152 1
* 27981 51
* 27981 112
+ 28163 28164
* 28001 51
* 28001 127
+ 28166 28167
= 28168 1
+ 27981 28164
+ 28001 28167
= 28171 28028
= 28167 1
* 10007 112
* 1 28174
* 11049 127
* 5 28176
= 28177 59
* 112 4489
= 14615 28179
spec 12686 112 12687
spec 28180 112 28181
refl 28175
law 28183
subst 28178 28174 27983 28182 28184
* 28001 1
* 5 14615
= 28186 28187
spec 85 10007 5365
spec 28188 112 28189
subst 28173 28175 27984 28185 28190
refl 28170
law 28192
subst 28172 28164 27984 28191 28193
+ 1 28167
= 28168 28195
spec 53 27981 3159
refl 28165
law 28198
subst 28196 28163 27981 28197 28199
subst 28169 28170 28142 28194 28200
* 28001 231
+ 28166 28186
= 28202 28203
* 28086 8
* 28086 5
* 28086 1
+ 28206 28207
= 28205 28208
all 28209
spec 74 27981 3159
spec 28210 51 28211
spec 28204 112 28212
subst 28162 28165 28142 28201 28213
refl 28151
law 28215
subst 28161 28150 28142 28214 28216
subst 28154 28155 28143 28160 28217
* 28119 1
+ 28186 328
= 28219 28220
* 28087 1
+ 28207 59
= 28222 28223
all 28224
spec 80 27981 3159
spec 28225 17 28226
spec 28221 5436 28227
subst 28141 28151 28143 28218 28228
subst 28141 28143 27997 28149 28229
refl 28138
law 28231
subst 28140 28132 27997 28230 28232
+ 1 28135
= 28136 28234
= 28134 1
* 64 51
+ 28237 21108
* 9997 51
+ 28239 12662
= 28240 1
+ 64 21108
+ 9997 12662
= 28243 9998
refl 28242
law 28245
subst 28244 21108 20453 21151 28246
+ 1 12662
= 28240 28248
spec 53 64 3159
refl 28238
law 28251
subst 28249 28237 64 28250 28252
subst 28241 28242 28123 28247 28253
* 9997 231
+ 28239 21147
= 28255 28256
spec 22015 51 22016
spec 28257 112 28258
subst 28236 28238 28123 28254 28259
refl 28133
law 28261
subst 28235 28131 28123 28260 28262
subst 28137 28138 28124 28233 28263
* 28120 1
+ 21147 28219
= 28265 28266
spec 21163 28116 21164
spec 28267 5436 28268
subst 28122 28133 28124 28264 28269
subst 28122 28124 27999 28130 28270
* 28117 373
* 28120 633
= 28273 28265
refl 28272
law 28275
subst 28274 373 5436 6114 28276
= 27992 13925
= 27991 1
+ 64 27981
+ 28280 17
+ 9997 28001
+ 28282 1
+ 9997 28028
= 28283 28284
spec 22052 27981 22053
spec 28285 17 28286
= 27991 5462
= 27990 1
* 1 28038
* 5 25
+ 9997 59
= 28291 28292
spec 73 5 13310
spec 28293 10007 28294
= 27990 59
= 27977 1
= 27977 42
refl 517
law 28299
subst 28298 421 10007 13806 28300
subst 28297 21159 28038 28051 28301
refl 520
law 28303
subst 28296 517 28038 28302 28304
subst 28289 28290 28280 28295 28305
refl 521
law 28307
subst 28288 520 28280 28306 28308
subst 28279 28281 28117 28287 28309
refl 522
law 28311
subst 28278 521 28117 28310 28312
subst 28115 28272 28118 28277 28313
subst 28115 28118 27999 28271 28314
refl 523
law 28316
subst 28114 522 27999 28315 28317
subst 27995 28000 27989 28113 28318
subst 27994 523 27989 28319 28317
+ 27984 28038
+ 27981 28321
+ 20453 28322
+ 64 28323
+ 17 28324
+ 17 11049
+ 28004 28326
+ 28001 28327
+ 12659 28328
+ 9997 28329
+ 112 28330
= 28331 1
+ 17 28323
+ 64 28333
+ 112 28329
+ 9997 28335
= 28336 9998
= 28335 1
+ 17 28322
+ 20453 28339
+ 112 28328
+ 12659 28341
= 28342 20519
= 28341 1
+ 17 28321
+ 27981 28345
+ 112 28327
+ 28001 28347
= 28348 28028
= 28347 1
+ 27984 28039
+ 112 28326
+ 28004 28352
= 28353 28035
refl 28351
law 28355
subst 28354 28039 27985 28044 28356
+ 112 28035
+ 28004 113
= 28358 28359
spec 5498 27984 5499
spec 28360 28038 28361
subst 28350 28351 27986 28357 28362
refl 28346
law 28364
subst 28349 28345 27986 28363 28365
+ 112 28028
+ 28001 113
= 28367 28368
spec 5498 27981 5499
spec 28369 28321 28370
subst 28344 28346 27987 28366 28371
refl 28340
law 28373
subst 28343 28339 27987 28372 28374
+ 112 20519
+ 12659 113
= 28376 28377
spec 5498 20453 5499
spec 28378 28322 28379
subst 28338 28340 27988 28375 28380
refl 28334
law 28382
subst 28337 28333 27988 28381 28383
+ 112 9998
+ 9997 113
= 28385 28386
spec 5498 64 5499
spec 28387 28323 28388
subst 28332 28334 27989 28384 28389
= 27979 113
= 27978 1
+ 1 2749
+ 51 28393
* 28394 28038
+ 5 3746
+ 51 28396
* 28397 28326
= 28398 1
+ 20453 28142
+ 64 28400
+ 28038 28401
+ 12659 28144
+ 9997 28403
+ 28326 28404
= 28405 1
+ 27984 10007
+ 27981 28407
+ 20453 28408
+ 64 28409
+ 5 28410
+ 28004 11049
+ 28001 28412
+ 12659 28413
+ 9997 28414
+ 17 28415
= 28416 1
+ 5 28409
+ 64 28418
+ 17 28414
+ 9997 28420
= 28421 9998
= 28420 1
+ 5 28408
+ 20453 28424
+ 17 28413
+ 12659 28426
= 28427 20519
= 28426 1
+ 5 28407
+ 27981 28430
+ 17 28412
+ 28001 28432
= 28433 28028
+ 17 28035
+ 28004 25
= 28435 28436
spec 27632 27984 27633
spec 28437 10007 28438
refl 28431
law 28440
subst 28434 28430 28321 28439 28441
+ 17 28028
+ 28001 25
= 28443 28444
spec 27632 27981 27633
spec 28445 28407 28446
subst 28429 28431 28322 28442 28447
refl 28425
law 28449
subst 28428 28424 28322 28448 28450
+ 17 20519
+ 12659 25
= 28452 28453
spec 27632 20453 27633
spec 28454 28408 28455
subst 28423 28425 28323 28451 28456
refl 28419
law 28458
subst 28422 28418 28323 28457 28459
+ 17 9998
+ 9997 25
= 28461 28462
spec 27632 64 27633
spec 28463 28409 28464
subst 28417 28419 28324 28460 28465
+ 10007 28401
+ 5 28467
+ 11049 28404
+ 17 28469
= 28470 25
= 28469 1
+ 10007 28400
+ 64 28473
+ 11049 28403
+ 9997 28475
= 28476 9998
= 28475 1
+ 10007 28142
+ 20453 28479
+ 11049 28144
+ 12659 28481
= 28482 20519
= 28481 1
+ 10007 27984
+ 27981 28485
+ 11049 28004
+ 28001 28487
= 28488 28028
spec 28049 27984 28050
refl 28486
law 28491
subst 28489 28485 28407 28490 28492
+ 11049 28028
+ 28001 11050
= 28494 28495
+ 20463 8
+ 20463 1
+ 5 28498
= 28497 28499
all 28500
spec 34 10007 3159
spec 28501 27981 28502
spec 28496 27984 28503
subst 28484 28486 28408 28493 28504
refl 28480
law 28506
subst 28483 28479 28408 28505 28507
+ 11049 20519
+ 12659 11050
= 28509 28510
spec 28501 20453 28502
spec 28511 28142 28512
subst 28478 28480 28409 28508 28513
refl 28474
law 28515
subst 28477 28473 28409 28514 28516
+ 11049 9998
+ 9997 11050
= 28518 28519
spec 28501 64 28502
spec 28520 28400 28521
subst 28472 28474 28410 28517 28522
refl 28468
law 28524
subst 28471 28467 28410 28523 28525
+ 28326 1
+ 17 11050
= 28527 28528
spec 14002 10007 14003
spec 28529 28401 28530
subst 28406 28468 28411 28526 28531
subst 28406 28411 28324 28466 28532
* 51 28038
* 28393 28038
+ 28534 28535
* 51 28326
* 28396 28326
+ 28537 28538
= 28539 1
+ 28038 28535
+ 28326 28538
= 28542 28527
= 28538 1
+ 20453 27984
+ 28280 28545
+ 12659 28004
+ 28282 28547
= 28548 1
+ 27981 28545
+ 64 28550
+ 28001 28547
+ 9997 28552
= 28553 9998
+ 28001 20519
+ 12659 28028
= 28555 28556
+ 28086 1
+ 5 28558
= 28089 28559
all 28560
spec 34 27981 3159
spec 28561 20453 28562
spec 28557 27984 28563
refl 28551
law 28565
subst 28554 28550 28400 28564 28566
spec 28285 28545 28286
subst 28549 28551 28401 28567 28568
* 2749 28038
+ 28290 28570
* 5 28326
* 3746 28326
+ 28572 28573
= 28574 1
+ 28280 28570
+ 28282 28573
= 28577 28283
= 28573 1
* 2749 5
* 2749 10007
+ 28580 28581
* 3746 11049
+ 12706 28583
= 28584 1
+ 20453 28581
+ 12659 28583
= 28587 20519
= 28583 1
* 112 10007
* 1 28590
* 127 11049
* 5 28592
= 28593 59
= 28592 1
* 421 112
* 5050 127
= 28597 5369
refl 28596
law 28599
subst 28598 421 10007 13806 28600
= 1 28597
* 5050 1
* 127 328
= 28603 28604
spec 5384 17 5385
spec 28605 112 28606
subst 28602 28596 28590 28607 28600
subst 28595 28596 28174 28601 28608
subst 28595 28174 27983 28182 28609
refl 28591
law 28611
subst 28594 28590 27983 28610 28612
spec 5364 10007 5366
subst 28589 28591 27984 28613 28614
refl 28586
law 28616
subst 28588 28581 27984 28615 28617
+ 1 28583
= 28584 28619
= 12706 1
* 1 148
= 12699 59
refl 28622
law 28624
subst 28623 148 2812 5925 28625
spec 5364 5 5366
subst 28621 28622 20453 28626 28627
refl 28582
law 28629
subst 28620 28580 20453 28628 28630
subst 28585 28586 28545 28618 28631
* 3746 25
+ 12706 5362
= 28633 28634
* 3713 8
* 3713 5
+ 28637 12707
= 28636 28638
all 28639
spec 74 2749 3159
spec 28640 5 28641
spec 28635 10007 28642
subst 28579 28582 28545 28632 28643
refl 28576
law 28645
subst 28578 28570 28545 28644 28646
+ 1 28573
= 28574 28648
refl 28571
law 28650
subst 28649 28290 28280 28295 28651
subst 28575 28576 28546 28647 28652
* 28396 1
+ 59 5362
= 28654 28655
spec 79 2749 13813
spec 28656 28038 28657
subst 28544 28571 28546 28653 28658
subst 28544 28546 28401 28569 28659
refl 28541
law 28661
subst 28543 28535 28401 28660 28662
+ 1 28538
= 28539 28664
= 28537 1
* 51 10007
+ 240 28667
* 51 11049
+ 3750 28669
= 28670 1
+ 5 28667
+ 17 28669
= 28673 25
spec 56 10007 3159
refl 28672
law 28676
subst 28674 28667 10007 28675 28677
+ 1 28669
= 28670 28679
refl 28668
law 28681
subst 28680 240 5 3808 28682
subst 28671 28672 28038 28678 28683
* 51 25
+ 3750 55
= 28685 28686
spec 21087 5 21088
spec 28687 10007 28688
subst 28666 28668 28038 28684 28689
refl 28536
law 28691
subst 28665 28534 28038 28690 28692
subst 28540 28541 28402 28663 28693
* 28397 1
+ 55 28654
= 28695 28696
spec 6086 28393 6087
spec 28697 28038 28698
subst 28399 28536 28402 28694 28699
subst 28399 28402 28324 28533 28700
* 28394 517
* 28397 27977
= 28703 28695
refl 28702
law 28705
subst 28704 517 28038 28302 28706
* 1 27977
= 27978 28708
= 738 1
+ 28393 51
+ 28396 51
= 28712 1
+ 51 2749
+ 1 28714
spec 13842 2749 13844
+ 2749 51
+ 1 28717
+ 3746 51
+ 5 28719
= 28720 8
+ 3746 1
+ 1 3746
= 28722 28723
spec 15 2749 3159
spec 28724 51 28725
refl 28718
law 28727
subst 28721 28717 28714 28726 28728
+ 28396 1
+ 5 28722
= 28730 28731
spec 22 2749 13854
spec 28732 51 28733
subst 28713 28718 28715 28729 28734
subst 28713 28715 28394 28716 28735
s 28393
= 1 28712
+ 28393 0
s 28739
+ 28396 0
s 28741
= 28742 193
add0 28393
law 28744
refl 28740
law 28746
subst 28743 28739 28393 28745 28747
addS 28393 0
law 28749
subst 28713 28740 28737 28748 28750
refl 28711
law 28752
subst 28738 28711 28737 28751 28753
= 738 193
= 640 1
* 5436 1
* 5490 5
= 28758 1
+ 55 328
+ 240 3855
= 28761 1
+ 1 328
+ 5 3855
= 28764 8
refl 28763
law 28766
subst 28765 328 2749 5372 28767
+ 1 3855
= 28761 28769
refl 28760
law 28771
subst 28770 55 1 21599 28772
subst 28762 28763 28393 28768 28773
spec 6082 1 6088
subst 28759 28760 28393 28774 28775
= 640 64
refl 378
law 28778
subst 28777 373 5436 6114 28779
subst 28756 28757 28393 28776 28780
refl 516
law 28782
subst 28755 378 28393 28781 28783
subst 28710 28737 28711 28754 28784
subst 28710 28711 28394 28736 28785
refl 518
law 28787
subst 28709 516 28394 28786 28788
subst 28392 28702 28395 28707 28789
subst 28392 28395 28324 28701 28790
refl 519
law 28792
subst 28391 518 28324 28791 28793
subst 27980 28325 27989 28390 28794
subst 27980 27989 523 28320 28795
gen 28796
gen 28797
gen 28798
gen 28799
mp 528 27976 28800
intro 28801
imp 495 26845
all 28803
imp 28804 89
all 28805
imp 28806 89
imp 204 28807
all 28808
spec 28808 1 3159
spec 92 1 3159
mp 92 28810 28811
intro 28812
imp 377 26845
all 28814
imp 28815 89
all 28816
imp 28817 89
imp 451 28818
imp 28808 28819
all 28820
imp 1330 506
all 28822
imp 28823 89
all 28824
imp 28825 89
imp 97 28826
ind 28808
* 6 112
s 28829
* 28830 1
* 260 0
s 28832
= 28831 28833
imp 28834 89
all 28835
imp 28836 89
imp 1330 28837
all 28838
spec 28824 0 3159
spec 181 1 3159
imp 97 186
imp 258 28842
all 23346
spec 125 193 3159
spec 28844 0 28845
spec 28843 1 28846
mp 1330 28847 3159
mp 97 28848 5798
mp 180 28841 28849
intro 28850
dne 28851
intro 28852
gen 28853
mp 28839 28840 28854
intro 28855
intro 28856
mp 28827 28828 28857
spec 26102 5 26103
mp 102 28859 26105
mp 451 28860 3159
mp 204 3159 28861
* 25614 17
s 28863
= 26855 28864
imp 28865 89
all 28866
imp 28867 89
imp 18497 28868
all 28869
imp 28870 89
all 28871
imp 28872 89
* 456 5
= 28874 27017
imp 28875 89
all 28876
imp 28877 89
imp 28878 89
all 28879
* 586 5
= 28881 27028
imp 28882 89
all 28883
imp 28884 89
imp 28885 89
all 28886
imp 28887 89
imp 18460 28888
imp 18293 28889
imp 25612 28890
imp 3133 28891
imp 6868 25658
imp 235 28893
all 28894
* 757 5
s 27053
= 28896 28897
imp 28898 89
all 28899
imp 28900 89
imp 28901 89
all 28902
imp 28903 89
imp 451 28904
imp 17261 28905
imp 28895 28906
imp 4052 28907
all 28908
= 59 762
imp 28910 89
all 28911
imp 28912 89
imp 436 28913
imp 235 28914
all 28915
* 790 5
* 24955 1
s 28918
= 28917 28919
imp 28920 89
all 28921
imp 28922 89
imp 28923 89
all 28924
imp 28925 89
imp 451 28926
imp 447 28927
imp 28916 28928
imp 4112 28929
all 28930
all 28931
spec 472 112 3159
spec 28932 17 28933
spec 28909 17 28934
spec 28892 5 28935
mp 432 28936 3159
mp 443 28937 3159
mp 16926 28938 16947
mp 812 28939 3159
= 7 635
imp 28941 89
all 28942
imp 28943 89
* 27157 17
s 28945
= 27185 28946
imp 28947 89
all 28948
imp 28949 89
imp 28944 28950
all 28951
imp 28952 89
all 28953
imp 28954 89
= 7 861
imp 28956 89
all 28957
imp 28958 89
* 25855 1
* 25886 17
s 28961
= 28960 28962
imp 28963 89
all 28964
imp 28965 89
imp 28959 28966
all 28967
imp 28968 89
all 28969
imp 28970 89
* 127 28946
+ 28972 17
* 27157 28973
s 28974
= 27185 28975
imp 28976 89
all 28977
imp 28978 89
imp 28944 28979
all 28980
* 17 27017
+ 28982 1
spec 28969 28983 3159
* 790 1
= 28985 5
imp 28986 89
all 28987
imp 28988 89
s 27258
* 26904 28990
* 112 28990
+ 28992 5
* 25614 28993
s 28994
= 1 28975
* 27157 1
s 28997
* 127 28998
+ 28999 1
* 27157 29000
s 29001
* 27159 28998
= 29002 29003
* 25886 1
s 29005
* 5 29006
+ 29007 1
* 25886 29008
s 29009
* 25886 5
s 29011
* 29012 29006
= 29010 29013
all 29014
spec 483 25614 3159
spec 29015 112 29016
spec 29004 5 29017
refl 28995
law 29019
subst 28996 28995 28991 29018 29020
imp 11190 89
* 27159 28946
= 27185 29023
imp 29024 89
all 29025
imp 29026 89
* 25886 274
s 29028
= 28985 29029
imp 29030 89
all 29031
imp 29032 89
* 29029 5
= 28985 29034
imp 29035 89
all 29036
imp 29037 89
imp 29033 29038
= 27109 17
imp 29040 89
all 29041
imp 29042 89
= 27109 69
imp 29044 89
all 29045
imp 29046 89
imp 29043 29047
all 29048
* 193 584
s 29050
spec 339 29051 3159
spec 29049 26904 29052
spec 29039 28990 29053
= 7 274
imp 29055 89
all 29056
imp 29057 89
= 28960 29029
imp 29059 89
all 29060
imp 29061 89
imp 3501 29062
spec 29063 1 3159
spec 209 127 26801
spec 342 1 3159
spec 341 127 29066
mp 28944 29067 3159
mp 14196 29065 29068
mp 29022 29069 3159
mp 29058 29064 29070
mp 27189 29054 29071
mp 29027 3159 29072
intro 29073
* 25886 112
s 29075
* 29029 29076
= 28960 29077
imp 29078 89
all 29079
imp 29080 89
subst 4450 1 127 3159 4452
* 861 762
s 29083
* 29084 1
= 29085 5
imp 29086 89
all 29087
imp 29088 89
* 28990 26904
= 1 29023
* 27159 1
* 1 27159
= 29092 29093
spec 66 26904 3159
spec 29094 28990 29095
refl 28991
law 29097
subst 29091 28991 29090 29096 29098
* 24925 1
= 29100 28946
imp 29101 89
all 29102
imp 29103 89
= 29085 29076
imp 29105 89
all 29106
imp 29107 89
* 29076 5
= 29085 29109
imp 29110 89
all 29111
imp 29112 89
imp 29108 29113
* 1038 795
s 29115
* 29116 1
= 29117 17
imp 29118 89
all 29119
imp 29120 89
= 29117 69
imp 29122 89
all 29123
imp 29124 89
imp 29121 29125
all 29126
spec 339 24896 3159
spec 29127 28990 29128
spec 29114 26904 29129
* 24896 17
= 29131 28990
spec 29102 17 3159
mp 29132 29133 3159
intro 29134
mp 29104 29130 29135
subst 29089 29090 28991 29099 29136
subst 29081 127 1 29082 29137
mp 29027 3159 29138
intro 29139
mp 29022 29074 29140
intro 29141
dne 29142
subst 28989 28991 28995 29021 29143
intro 29144
gen 29145
mp 28981 28984 29146
intro 29147
mp 28971 3159 29148
intro 29149
gen 29150
mp 28877 3159 29151
intro 29152
dne 29153
mp 28955 3159 29154
intro 29155
gen 29156
mp 28880 28940 29157
intro 29158
dne 29159
mp 28873 3159 29160
intro 29161
gen 29162
mp 28806 28862 29163
intro 29164
dne 29165
intro 29166
intro 29167
gen 29168
mp 28821 28858 29169
mp 28809 28813 29170
intro 29171
intro 29172
gen 29173
gen 29174
mp 515 28802 29175
intro 29176
* 17 5879
+ 29178 5
* 112 29179
s 29180
= 29181 1
* 17 17
* 5 29183
* 1 29184
+ 6091 9997
+ 29185 29186
+ 51 29187
s 421
* 29189 5879
= 1 29190
= 29190 1
+ 51 9997
+ 51 6091
* 29193 29194
+ 51 10007
* 29196 5913
= 29197 1
+ 29185 9997
+ 29194 29199
* 5 27983
+ 29201 10007
+ 5913 29202
= 29203 1
+ 6091 29199
+ 51 29205
+ 2812 29202
+ 51 29207
= 29208 231
+ 29201 1
+ 2812 29210
+ 29201 13252
= 29211 29212
+ 5917 8
+ 5 5918
= 29214 29215
all 29216
spec 34 6091 3159
spec 29217 29185 29218
spec 29213 9997 29219
refl 29206
law 29221
subst 29209 29205 29187 29220 29222
+ 5913 1
+ 51 13252
= 29224 29225
spec 15408 6091 15409
spec 29226 29199 29227
subst 29204 29206 29188 29223 29228
* 51 29194
* 9997 29194
+ 29230 29231
* 51 5913
* 10007 5913
+ 29233 29234
= 29235 1
+ 29194 29231
+ 5913 29234
= 29238 29224
= 29234 1
+ 9997 29185
+ 1 10007
= 10012 29242
spec 15 9997 3159
spec 29243 29185 29244
* 9997 6091
+ 28239 29246
* 10007 51
* 10007 2812
+ 29248 29249
= 29250 1
+ 9997 29246
+ 10007 29249
= 29253 10012
= 29249 1
* 1 29183
* 5 29256
* 5 27982
* 17 29258
= 29259 1
* 64 29183
spec 21149 29183 21150
* 59 29183
* 69 27982
* 1 27982
= 29264 29265
refl 29263
law 29267
subst 29266 59 64 21185 29268
= 1 29264
spec 84 29183 21190
subst 29270 29263 29257 29271 29268
subst 29260 29263 29261 29269 29272
subst 29260 29261 29185 29262 29273
* 17 6091
* 5 29275
* 112 2812
* 17 29277
= 29278 70
= 29277 1
* 6091 17
spec 13258 17 13259
* 70 17
* 148 112
= 29284 2749
refl 29283
law 29286
subst 29285 70 6091 13264 29287
= 1 29284
spec 12668 17 13269
subst 29289 29283 29275 29290 29287
subst 29280 29283 29281 29288 29291
subst 29280 29281 29256 29282 29292
refl 29276
law 29294
subst 29279 29275 29256 29293 29295
spec 12665 6091 12671
subst 29255 29276 29257 29296 29297
subst 29255 29257 29185 29274 29298
refl 29252
law 29300
subst 29254 29246 29185 29299 29301
+ 1 29249
= 29250 29303
spec 53 9997 3159
refl 29247
law 29306
subst 29304 28239 9997 29305 29307
subst 29251 29252 29241 29302 29308
* 10007 231
+ 29248 12663
= 29310 29311
* 11049 8
* 11049 5
+ 29314 14615
= 29313 29315
all 29316
spec 74 9997 3159
spec 29317 51 29318
spec 29312 6091 29319
subst 29240 29247 29241 29309 29320
subst 29240 29241 29199 29245 29321
refl 29237
law 29323
subst 29239 29231 29199 29322 29324
+ 1 29234
= 29235 29326
= 29233 1
* 51 6091
+ 9314 29329
* 51 2812
+ 9314 29331
= 29332 1
+ 51 29329
+ 51 29331
= 29335 231
spec 56 6091 3159
refl 29334
law 29338
subst 29336 29329 6091 29337 29339
+ 1 29331
= 29332 29341
refl 29330
law 29343
subst 29342 9314 51 9315 29344
subst 29333 29334 29194 29340 29345
* 51 231
+ 9314 55
= 29347 29348
spec 21087 51 21088
spec 29349 6091 29350
subst 29328 29330 29194 29346 29351
refl 29232
law 29353
subst 29327 29230 29194 29352 29354
subst 29236 29237 29200 29325 29355
* 29196 1
+ 55 12663
= 29357 29358
spec 6086 9997 6087
spec 29359 29194 29360
subst 29198 29232 29200 29356 29361
subst 29198 29200 29188 29229 29362
* 29193 474
* 29196 5879
= 29365 29357
= 5879 1
+ 6091 51
+ 1 2812
= 13252 29369
spec 15 6091 3159
spec 29370 51 29371
s 6091
= 1 5916
= 5916 1
+ 6091 0
s 29376
= 5936 193
add0 6091
law 29379
refl 29377
law 29381
subst 29378 29376 6091 29380 29382
addS 6091 0
law 29384
subst 29375 29377 29373 29383 29385
refl 29368
law 29387
subst 29374 29368 29373 29386 29388
= 5879 193
refl 474
law 29391
subst 29390 70 6091 13264 29392
subst 29367 29373 29368 29389 29393
subst 29367 29368 29194 29372 29394
refl 29364
law 29396
subst 29366 474 29194 29395 29397
* 1 5879
= 29190 29399
= 29189 1
+ 9997 51
spec 29243 51 29244
s 9997
+ 10007 51
= 1 29405
= 29405 1
+ 9997 0
s 29408
+ 10007 0
s 29410
= 29411 193
add0 9997
law 29413
refl 29409
law 29415
subst 29412 29408 9997 29414 29416
addS 9997 0
law 29418
subst 29407 29409 29404 29417 29419
refl 29402
law 29421
subst 29406 29402 29404 29420 29422
= 29189 193
refl 479
law 29425
subst 29424 69 9997 12678 29426
subst 29401 29404 29402 29423 29427
subst 29401 29402 29193 29403 29428
refl 480
law 29430
subst 29400 479 29193 29429 29431
subst 29192 29364 29195 29398 29432
subst 29192 29195 29188 29363 29433
subst 29191 480 29188 29434 29431
+ 29187 51
+ 2812 10007
+ 29201 29437
+ 29438 51
= 29439 1
+ 51 29186
+ 29185 29441
+ 29201 231
+ 51 29210
= 29443 29444
* 17 28003
+ 29446 8
+ 29446 1
+ 5 29448
= 29447 29449
all 29450
spec 34 29185 3159
spec 29451 51 29452
spec 29445 29186 29453
+ 29186 51
+ 29185 29455
+ 29437 51
+ 29201 29457
= 29458 29210
= 29457 1
+ 6091 29193
+ 2812 231
= 29462 29225
spec 29217 51 29218
spec 29463 9997 29464
+ 6091 29402
+ 2812 29405
= 29467 13252
refl 29466
law 29469
subst 29468 29402 29193 29403 29470
+ 29437 1
+ 2812 10012
= 29472 29473
+ 5917 5
+ 29475 1
= 29476 29214
all 29477
spec 23 6091 3159
spec 29478 9997 29479
spec 29474 51 29480
subst 29460 29466 29461 29471 29481
subst 29460 29461 29441 29465 29482
refl 29456
law 29484
subst 29459 29455 29441 29483 29485
+ 29438 1
+ 29201 29472
= 29487 29488
+ 29446 5
+ 29490 1
= 29491 29447
all 29492
spec 23 29185 3159
spec 29493 29186 29494
spec 29489 51 29495
subst 29440 29456 29442 29486 29496
subst 29440 29442 29188 29454 29497
s 29187
= 1 29439
+ 29187 0
s 29501
+ 29438 0
s 29503
= 29504 193
add0 29187
law 29506
refl 29502
law 29508
subst 29505 29501 29187 29507 29509
addS 29187 0
law 29511
subst 29440 29502 29499 29510 29512
refl 29436
law 29514
subst 29500 29436 29499 29513 29515
= 29181 193
= 29180 1
* 1 9997
+ 29519 5
+ 1 29520
* 17 29521
* 5 10007
+ 29523 17
+ 5 29524
* 112 29525
= 29526 1
* 17 29520
+ 70 29528
* 112 29524
+ 148 29530
= 29531 1
+ 6091 29528
+ 2812 29530
= 29534 13252
= 29530 1
* 17 29519
+ 29537 69
* 112 29523
+ 29539 421
= 29540 1
+ 29185 69
+ 29201 421
= 29543 29210
refl 29542
law 29545
subst 29544 69 9997 12678 29546
+ 1 421
= 29540 29548
= 29539 1
* 17 9997
* 1 29551
* 5 28590
= 29553 59
= 28590 1
* 9997 17
spec 12665 17 12671
* 69 17
= 28596 2749
refl 29558
law 29560
subst 29559 69 9997 12678 29561
= 1 28596
spec 12685 17 12688
subst 29563 29558 29551 29564 29561
subst 29555 29558 29556 29562 29565
subst 29555 29556 29184 29557 29566
refl 29552
law 29568
subst 29554 29551 29184 29567 29569
* 6091 9997
spec 13258 9997 13259
* 70 9997
* 148 10007
= 29574 27981
refl 29573
law 29576
subst 29575 70 6091 13264 29577
= 1 29574
spec 12668 9997 13269
subst 29579 29573 29537 29580 29577
subst 29550 29573 29571 29578 29581
subst 29550 29571 29552 29572 29582
subst 29550 29552 29185 29570 29583
refl 29538
law 29585
subst 29549 29537 29185 29584 29586
subst 29541 29542 29199 29547 29587
+ 29523 1
* 112 29589
+ 29539 328
= 29590 29591
spec 13289 29519 13290
spec 29592 5 29593
subst 29536 29538 29199 29588 29594
refl 29533
law 29596
subst 29535 29528 29199 29595 29597
+ 1 29530
= 29531 29599
refl 29529
law 29601
subst 29600 70 6091 13264 29602
subst 29532 29533 29205 29598 29603
spec 13285 29520 13291
subst 29527 29529 29205 29604 29605
subst 29527 29205 29187 29220 29606
= 29180 328
= 29179 1
+ 29520 1
+ 29524 5
= 29611 1
+ 29519 13
+ 29523 8
+ 5 29589
= 29614 29615
* 17 11049
+ 29617 8
+ 29617 1
+ 5 29619
= 29618 29620
all 29621
spec 34 29519 3159
spec 29622 1 29623
spec 29616 5 29624
+ 29519 8
+ 29523 18
= 29627 29589
refl 29626
law 29629
subst 29628 8 13 27590 29630
+ 29524 1
+ 29523 25
= 29632 29633
+ 29617 5
+ 29635 1
= 29636 29618
all 29637
spec 23 29519 3159
spec 29638 5 29639
spec 29634 1 29640
subst 29612 29626 29613 29631 29641
subst 29612 29613 29521 29625 29642
= 29179 13
= 29178 1
* 5 29194
* 17 5913
= 29647 1
+ 5 29519
spec 3785 29519 3786
* 5 6091
+ 2844 29651
* 17 2812
+ 13751 29653
= 29654 1
+ 5 29651
+ 17 29653
= 29657 25
= 29653 1
* 64 17
spec 21149 17 21150
* 59 17
* 69 112
= 29663 2749
refl 29662
law 29665
subst 29664 59 64 21185 29666
= 1 29663
spec 84 17 21190
subst 29668 29662 29651 29669 29666
subst 29659 29662 29660 29667 29670
subst 29659 29660 29519 29661 29671
refl 29656
law 29673
subst 29658 29651 29519 29672 29674
+ 1 29653
= 29654 29676
refl 29652
law 29678
subst 29677 2844 5 5143 29679
subst 29655 29656 29649 29675 29680
spec 14028 6091 14031
subst 29648 29652 29649 29681 29682
subst 29648 29649 29520 29650 29683
= 29178 70
refl 475
law 29686
subst 29685 474 29194 29395 29687
subst 29645 29646 29520 29684 29688
refl 476
law 29690
subst 29644 475 29520 29689 29691
subst 29609 29610 29521 29643 29692
refl 477
law 29694
subst 29608 476 29521 29693 29695
subst 29518 29522 29187 29607 29696
refl 478
law 29698
subst 29517 477 29187 29697 29699
subst 29182 29499 29436 29516 29700
subst 29182 29436 29188 29498 29701
subst 29182 29188 480 29435 29702
gen 29703
gen 29704
gen 29705
mp 484 29177 29706
intro 29707
* 23748 5
* 24896 1
s 29710
= 29709 29711
imp 29712 89
all 29713
imp 29714 89
imp 29715 89
all 29716
imp 29717 89
= 58 274
imp 29719 89
all 29720
spec 25611 193 3159
spec 314 1 3159
mp 314 29722 29723
imp 707 186
imp 25498 29725
spec 28844 17 28845
spec 29726 112 29727
+ 193 5
= 29729 17
spec 493 5 3159
+ 6 17
= 29732 1
+ 51 13
+ 168 5
= 1 29735
= 29735 1
+ 5434 5
= 29738 1
+ 51 18
= 29740 231
refl 13841
law 29742
subst 29741 8 13 27590 29743
+ 5434 1
+ 51 25
= 29745 29746
spec 15408 5 15409
spec 29747 1 29748
subst 29739 13841 29734 29744 29749
= 29735 13
refl 7
law 29752
subst 29751 6 3781 3815 29753
subst 29737 15406 29734 29750 29754
subst 29736 7 29734 29755 29753
+ 231 5
spec 15408 1 15409
spec 15407 5 29758
= 29732 42
= 6 1
spec 14 51 12217
= 1 3784
= 3784 1
s 16481
= 3792 193
refl 29765
law 29767
subst 29766 16481 1 16495 29768
addS 1 0
law 29770
subst 29764 29765 193 29769 29771
refl 5923
law 29773
subst 29763 5923 193 29772 29774
subst 29761 5923 231 29762 29775
refl 29729
law 29777
subst 29760 193 231 29776 29778
subst 29733 29757 29734 29759 29779
subst 29733 29734 7 29756 29780
subst 29733 7 17 3159 29781
mp 29730 29731 29782
intro 29783
mp 495 29728 29784
mp 1870 29785 3159
mp 18460 29724 29786
* 25749 5
s 29100
= 29788 29789
imp 29790 89
all 29791
imp 29792 89
imp 29793 89
all 29794
imp 29795 89
* 23748 1
* 23747 23747
* 23747 29798
s 29799
= 29797 29800
imp 29801 89
all 29802
= 231 23747
imp 29804 89
all 29805
imp 29806 89
spec 419 452 3159
spec 19203 274 19204
mp 19193 29809 19206
mp 4052 29810 3159
mp 29807 29808 29811
* 635 762
s 29813
* 29814 5
s 29085
= 29815 29816
imp 29817 89
all 29818
imp 29819 89
imp 29820 89
all 29821
imp 29822 89
* 633 25748
* 5842 29824
+ 29825 5
* 25749 29826
= 29827 29789
imp 29828 89
all 29829
imp 29830 89
* 373 23747
* 2471 29832
+ 29833 1
spec 29821 29834 3159
* 23748 29834
* 24896 29833
s 29837
= 29836 29838
spec 29829 29833 3159
= 29827 1
* 23748 29833
+ 29842 29797
* 25749 29825
+ 29844 29788
= 29845 1
+ 29842 29800
* 25748 25748
* 25748 29848
s 29849
+ 29844 29850
= 29851 1
* 585 29833
s 29853
+ 29842 29854
* 24834 29825
s 29856
+ 29844 29857
= 29858 1
+ 23748 585
* 29860 29833
s 29861
+ 25749 24834
* 29863 29825
s 29864
* 1 29825
s 29866
= 29865 29867
= 1 24925
= 24925 1
+ 373 168
* 29871 584
s 29872
+ 633 373
* 29874 591
s 29875
= 29876 1
+ 23747 585
s 29878
= 1 29863
+ 25749 1
+ 25748 1
s 29882
= 29881 29883
spec 11 23747 3159
spec 29884 585 29885
refl 29860
law 29887
subst 29880 29860 29879 29886 29888
= 29876 193
* 29874 1
+ 643 378
= 29891 29892
+ 635 5
* 29894 1
+ 19334 59
= 29895 29896
all 29897
spec 80 373 3159
spec 29898 168 29899
spec 29893 584 29900
refl 29873
law 29902
subst 29890 29872 29878 29901 29903
subst 29877 29879 29860 29889 29904
s 5255
= 24925 29906
s 1555
= 1 29874
addS 373 17
law 29910
refl 29871
law 29912
subst 29909 29871 29908 29911 29913
= 635 193
+ 633 112
= 1 29916
refl 1555
law 29918
subst 29917 1555 127 3159 29919
refl 633
law 29921
subst 29915 127 1555 29920 29922
subst 27561 29908 29871 29914 29923
refl 24896
law 29925
subst 29907 633 29871 29924 29926
subst 29870 29873 29860 29905 29927
subst 29869 24896 29860 29928 29926
refl 29862
law 29930
subst 29868 29860 24896 29929 29931
+ 29842 29853
s 29933
+ 29844 29856
s 29935
= 29936 193
= 1 29864
* 29863 1
* 25749 1
* 24834 1
+ 29940 29941
= 29939 29942
+ 29814 5
* 29944 1
* 29814 1
+ 29946 59
= 29945 29947
all 29948
spec 80 23748 3159
spec 29949 585 29950
spec 29943 29833 29951
refl 29861
law 29953
subst 29938 29861 29933 29952 29954
refl 29934
law 29956
subst 29937 29933 29861 29955 29957
addS 29842 29853
law 29959
subst 29859 29934 29862 29958 29960
subst 29859 29862 29838 29932 29961
+ 29844 193
= 29851 29963
= 1 29856
= 29856 1
* 168 2471
* 584 29832
* 29967 29968
* 591 29824
* 1 29970
= 29971 29849
* 373 5842
= 1 29973
= 29973 1
* 373 909
* 633 23514
= 29977 643
refl 29976
law 29979
subst 29978 909 584 3159 29980
+ 29523 2812
+ 9997 29982
+ 5 29983
= 1 29977
= 29977 1
+ 5 9997
* 5436 29987
* 5490 13740
= 29989 1
+ 29987 29982
+ 13740 1
+ 17 10012
= 29992 29993
spec 14002 9997 14003
spec 29994 29982 29995
* 51 29987
* 112 29987
+ 29997 29998
* 51 13740
* 127 13740
+ 30000 30001
= 30002 1
+ 29987 29998
+ 13740 30001
= 30005 29992
= 30001 1
+ 2812 29523
spec 5920 29523 5921
* 112 9997
+ 148 30010
* 127 10007
+ 146 30012
= 30013 1
+ 2812 30010
+ 5917 30012
= 30016 5918
= 30012 1
* 5 421
* 17 5050
= 30020 70
refl 30019
law 30022
subst 30021 421 10007 13806 30023
* 2812 17
* 5917 1
* 17 4489
= 30026 30027
spec 12669 112 12670
spec 30028 17 30029
* 148 17
* 146 112
= 30032 2749
refl 30031
law 30034
subst 30033 148 2812 5925 30035
= 1 30032
* 146 1
* 127 70
= 30038 30039
spec 5384 5 5385
spec 30040 17 30041
subst 30037 30031 30010 30042 30035
subst 30018 30031 30025 30036 30043
subst 30018 30025 30019 30030 30044
subst 30018 30019 29523 30024 30045
refl 30015
law 30047
subst 30017 30010 29523 30046 30048
+ 1 30012
= 30013 30050
refl 30011
law 30052
subst 30051 148 2812 5925 30053
subst 30014 30015 30008 30049 30054
* 127 25
+ 146 4489
= 30056 30057
spec 8132 5 8133
spec 30058 9997 30059
subst 30007 30011 30008 30055 30060
subst 30007 30008 29982 30009 30061
refl 30004
law 30063
subst 30006 29998 29982 30062 30064
+ 1 30001
= 30002 30066
= 30000 1
* 51 9997
+ 240 30069
+ 3750 28667
= 30071 1
+ 5 30069
+ 17 28667
= 30074 25
spec 56 9997 3159
refl 30073
law 30077
subst 30075 30069 9997 30076 30078
+ 1 28667
= 30071 30080
refl 30070
law 30082
subst 30081 240 5 3808 30083
subst 30072 30073 29987 30079 30084
spec 28687 9997 28688
subst 30068 30070 29987 30085 30086
refl 29999
law 30088
subst 30067 29997 29987 30087 30089
subst 30003 30004 29991 30065 30090
spec 6082 29987 6088
subst 29990 29999 29991 30091 30092
subst 29990 29991 29984 29996 30093
* 5436 909
* 5490 23514
= 30096 6080
= 23514 1
* 5434 5
* 5436 17
= 30100 1
+ 240 69
+ 3750 421
= 30103 1
+ 5 69
+ 17 421
= 30106 25
refl 30105
law 30108
subst 30107 69 9997 12678 30109
= 30103 29548
refl 30102
law 30112
subst 30111 240 5 3808 30113
subst 30104 30105 29987 30110 30114
= 28757 28760
spec 6086 17 6087
spec 30116 5 30117
subst 30101 30102 29987 30115 30118
= 23514 6091
refl 909
law 30121
subst 30120 168 5434 5480 30122
subst 30098 30099 29987 30119 30123
refl 30095
law 30125
subst 30097 909 29987 30124 30126
* 1 23514
= 29977 30128
subst 30129 373 5436 6114 29980
subst 29986 30095 29988 30127 30130
subst 29986 29988 29984 30094 30131
subst 29985 29976 29984 30132 29980
* 5434 6059
* 5436 13996
= 30135 1
+ 9997 29523
+ 6059 30137
+ 10007 29617
+ 13996 30139
= 30140 1
+ 2812 30137
+ 5 30142
+ 5917 30139
+ 17 30144
= 30145 25
= 30144 1
+ 9997 30008
+ 5917 29617
+ 10007 30149
= 30150 10012
refl 30148
law 30152
subst 30151 30008 29982 30009 30153
+ 5917 10012
+ 10007 5918
= 30155 30156
+ 869 8
+ 869 1
+ 5 30159
= 30158 30160
all 30161
spec 34 2812 3159
spec 30162 9997 30163
spec 30157 29523 30164
subst 30147 30148 29983 30154 30165
refl 30143
law 30167
subst 30146 30142 29983 30166 30168
spec 13999 30137 14004
subst 30141 30143 29984 30169 30170
* 51 6059
* 17 6059
+ 30172 30173
* 51 13996
* 112 13996
+ 30175 30176
= 30177 1
+ 6059 30173
+ 13996 30176
= 30180 13997
= 30176 1
+ 69 29653
* 112 5917
+ 421 30184
= 30185 1
+ 9997 29653
+ 10007 30184
= 30188 10012
= 30184 1
* 9997 112
spec 12665 112 12671
* 421 127
= 30193 5369
refl 29663
law 30195
subst 30194 69 9997 12678 30196
= 1 30193
spec 12685 112 12688
subst 30198 29663 29653 30199 30196
subst 30190 29663 30191 30197 30200
subst 30190 30191 29523 30192 30201
refl 30187
law 30203
subst 30189 29653 29523 30202 30204
+ 1 30184
= 30185 30206
refl 30183
law 30208
subst 30207 69 9997 12678 30209
subst 30186 30187 30137 30205 30210
* 112 25
+ 421 328
= 30212 30213
spec 13289 5 13290
spec 30214 2812 30215
subst 30182 30183 30137 30211 30216
refl 30179
law 30218
subst 30181 30173 30137 30217 30219
+ 1 30176
= 30177 30221
= 30175 1
+ 240 29331
* 51 5917
+ 3750 30225
= 30226 1
+ 5 29331
+ 17 30225
= 30229 25
spec 56 2812 3159
refl 30228
law 30232
subst 30230 29331 2812 30231 30233
+ 1 30225
= 30226 30235
refl 30224
law 30237
subst 30236 240 5 3808 30238
subst 30227 30228 6059 30234 30239
spec 28687 2812 28688
subst 30223 30224 6059 30240 30241
refl 30174
law 30243
subst 30222 30172 6059 30242 30244
subst 30178 30179 30138 30220 30245
spec 30116 6059 30117
subst 30136 30174 30138 30246 30247
subst 30136 30138 29984 30171 30248
* 5434 2471
* 5436 5842
= 30251 28757
refl 30250
law 30253
subst 30252 2471 6059 6118 30254
* 1 5842
= 29973 30256
refl 29967
law 30258
subst 30257 168 5434 5480 30259
subst 29975 30250 30134 30255 30260
subst 29975 30134 29984 30249 30261
subst 29975 29984 29976 30133 30262
subst 29975 29976 23747 29981 30263
subst 29974 29967 23747 30264 30259
* 25748 1
= 30266 29849
= 1 29970
= 29970 1
* 584 373
* 30270 23747
* 591 633
* 30272 25748
* 1 25748
= 30273 30274
spec 11195 373 11196
refl 30271
law 30277
subst 30275 30270 23747 30276 30278
= 1 30273
* 30272 1
* 591 643
= 30281 30282
spec 16109 373 16110
spec 30283 23747 30284
subst 30280 30271 29968 30285 30278
subst 30269 30271 29798 30279 30286
refl 29968
law 30288
subst 30268 29968 29798 30287 30289
refl 29799
law 30291
subst 30267 29798 29968 30290 30292
subst 29972 23747 29967 30265 30293
* 5842 1
* 24834 30295
* 29973 11194
= 30296 30297
* 24880 59
* 640 14401
= 30299 30300
all 30301
* 11760 59
* 1476 70
= 30303 30304
all 30305
all 30306
spec 427 168 3159
spec 30307 584 30308
spec 30302 2471 30309
spec 30298 29832 30310
subst 29966 29969 29799 30294 30311
refl 29853
law 30313
subst 29965 29853 29799 30312 30314
refl 29847
law 30316
subst 29964 29799 29853 30315 30317
subst 29852 29855 29838 29962 30318
+ 29844 1
= 29845 30320
refl 29843
law 30322
subst 30321 29797 29800 3159 30323
subst 29846 29847 29838 30319 30324
+ 29825 1
* 25749 30326
+ 29844 29940
= 30327 30328
* 29814 8
+ 29815 29946
= 30330 30331
all 30332
spec 74 23748 3159
spec 30333 29833 30334
spec 30329 1 30335
subst 29841 29843 29838 30325 30336
mp 29839 29840 30337
intro 30338
mp 29831 29835 30339
intro 30340
mp 29823 3159 30341
intro 30342
gen 30343
mp 29803 29812 30344
intro 30345
dne 30346
mp 29796 3159 30347
intro 30348
gen 30349
mp 29721 29787 30350
intro 30351
dne 30352
mp 29718 3159 30353
intro 30354
gen 30355
mp 450 3159 30356
intro 30357
dne 30358
intro 30359
intro 30360
intro 30361
intro 30362
gen 30363
gen 30364
gen 30365
gen 30366
mp 473 29708 30367
intro 30368
* 5050 69
= 30370 1
* 112 83
* 112 69
* 127 30373
= 30374 1
* 112 21148
* 146 148
= 1 30377
spec 30040 70 30041
refl 423
law 30380
subst 30378 423 30376 30379 30381
= 30374 4489
= 30373 1
* 17 148
= 1 30385
= 30385 1
= 30385 70
refl 21148
law 30389
subst 30388 70 6091 13264 30390
subst 30387 29651 29519 29672 30391
subst 30386 21148 29519 30392 30390
* 17 64
= 30010 1
* 1 69
= 30019 59
refl 30396
law 30398
subst 30397 69 9997 12678 30399
* 6091 5
spec 13258 5 13259
* 70 5
= 30031 6091
refl 30403
law 30405
subst 30404 70 6091 13264 30406
= 1 30031
spec 12668 5 13269
subst 30408 30403 30394 30409 30406
subst 30395 30403 30401 30407 30410
subst 30395 30401 30396 30402 30411
subst 30395 30396 29519 30400 30412
= 30373 328
refl 83
law 30415
subst 30414 59 64 21185 30416
subst 30384 30394 29519 30413 30417
subst 30384 29519 21148 30393 30418
refl 30372
law 30420
subst 30383 83 21148 30419 30421
subst 30375 30376 423 30382 30422
spec 28605 59 28606
subst 30371 30372 423 30423 30424
gen 30425
gen 30426
gen 30427
gen 30428
mp 428 30369 30429
intro 30430
spec 236 1 3159
mp 235 30432 3159
* 17 29183
s 30434
= 1503 30435
imp 30436 89
all 30437
imp 30438 89
s 59
* 6 30440
= 30441 414
spec 30437 30440 3159
s 64
* 193 30444
* 1 1
* 1 30446
s 30447
= 30445 30448
subst 5351 5 193 3159 5353
* 6 5
s 30451
* 23980 30452
= 30453 1
+ 30446 30447
+ 30446 30455
+ 30446 30456
+ 1 30457
+ 1 30458
+ 1 30459
+ 51 30460
+ 51 30461
* 193 193
* 193 30463
s 30464
* 6 6
* 6 30466
s 30467
= 1 30468
= 30468 1
+ 30461 51
+ 412 413
+ 412 30472
+ 412 30473
+ 5 30474
+ 5 30475
+ 5 30476
+ 51 30477
+ 30478 51
= 30479 1
+ 30460 51
+ 51 30481
+ 30477 51
+ 51 30483
= 30484 231
= 30483 1
+ 51 30459
+ 1 30487
spec 13842 30459 13844
+ 30459 51
+ 1 30490
+ 30476 51
+ 5 30492
= 30493 8
= 30492 1
+ 51 30458
+ 1 30496
spec 13842 30458 13844
+ 30458 51
+ 1 30499
+ 30475 51
+ 5 30501
= 30502 8
= 30501 1
+ 51 30457
+ 1 30505
spec 13842 30457 13844
+ 30457 51
+ 1 30508
+ 30474 51
+ 5 30510
= 30511 8
= 30510 1
+ 51 30456
+ 30446 30514
+ 412 231
+ 412 1
+ 51 30517
= 30516 30518
+ 29183 8
+ 29183 1
+ 5 30521
= 30520 30522
all 30523
spec 34 30446 3159
spec 30524 51 30525
spec 30519 30456 30526
+ 30456 51
+ 30446 30528
+ 30473 51
+ 412 30530
= 30531 30517
= 30530 1
+ 51 30455
+ 30446 30534
spec 30519 30455 30526
+ 30455 51
+ 30446 30537
+ 30472 51
+ 412 30539
= 30540 30517
= 30539 1
+ 51 30447
+ 30446 30543
spec 30519 30447 30526
+ 30447 51
+ 30446 30546
+ 413 51
+ 412 30548
= 30549 30517
+ 413 1
+ 1 413
= 30551 30552
spec 15 30447 3159
spec 30553 51 30554
refl 30547
law 30556
subst 30550 30546 30543 30555 30557
+ 30472 1
+ 412 30551
= 30559 30560
+ 29183 5
+ 30562 1
= 30563 30520
all 30564
spec 23 30446 3159
spec 30565 30447 30566
spec 30561 51 30567
subst 30542 30547 30544 30558 30568
subst 30542 30544 30534 30545 30569
refl 30538
law 30571
subst 30541 30537 30534 30570 30572
+ 30473 1
+ 412 30559
= 30574 30575
spec 30565 30455 30566
spec 30576 51 30577
subst 30533 30538 30535 30573 30578
subst 30533 30535 30514 30536 30579
refl 30529
law 30581
subst 30532 30528 30514 30580 30582
+ 30474 1
+ 412 30574
= 30584 30585
spec 30565 30456 30566
spec 30586 51 30587
subst 30513 30529 30515 30583 30588
subst 30513 30515 30505 30527 30589
refl 30509
law 30591
subst 30512 30508 30505 30590 30592
+ 30475 1
+ 5 30584
= 30594 30595
spec 22 30457 13854
spec 30596 51 30597
subst 30504 30509 30506 30593 30598
subst 30504 30506 30496 30507 30599
refl 30500
law 30601
subst 30503 30499 30496 30600 30602
+ 30476 1
+ 5 30594
= 30604 30605
spec 22 30458 13854
spec 30606 51 30607
subst 30495 30500 30497 30603 30608
subst 30495 30497 30487 30498 30609
refl 30491
law 30611
subst 30494 30490 30487 30610 30612
+ 30477 1
+ 5 30604
= 30614 30615
spec 22 30459 13854
spec 30616 51 30617
subst 30486 30491 30488 30613 30618
subst 30486 30488 30461 30489 30619
refl 30482
law 30621
subst 30485 30481 30461 30620 30622
+ 30478 1
+ 51 30614
= 30624 30625
spec 15408 30460 15409
spec 30626 51 30627
subst 30480 30482 30462 30623 30628
s 30461
= 1 30479
+ 30461 0
s 30632
+ 30478 0
s 30634
= 30635 193
add0 30461
law 30637
refl 30633
law 30639
subst 30636 30632 30461 30638 30640
addS 30461 0
law 30642
subst 30480 30633 30630 30641 30643
refl 30471
law 30645
subst 30631 30471 30630 30644 30646
= 30468 193
= 30467 1
+ 1 30446
+ 1 30650
+ 51 30651
* 231 30652
+ 5 412
+ 5 30654
+ 51 30655
* 3781 30656
= 30657 1
+ 1 30456
+ 30652 30659
+ 5 30473
+ 30656 30661
= 30662 1
+ 30651 30659
+ 51 30664
+ 30655 30661
+ 51 30666
= 30667 231
= 30666 1
+ 30650 30659
+ 1 30670
+ 30654 30661
+ 5 30672
= 30673 8
= 30672 1
+ 30446 30659
+ 1 30676
+ 412 30661
+ 5 30678
= 30679 8
+ 412 8
+ 5 30517
= 30681 30682
spec 30524 1 30525
spec 30683 30456 30684
refl 30677
law 30686
subst 30680 30676 30458 30685 30687
+ 30654 1
= 30689 30682
spec 22 30446 13854
spec 30690 30659 30691
subst 30675 30677 30459 30688 30692
refl 30671
law 30694
subst 30674 30670 30459 30693 30695
+ 30655 1
+ 5 30689
= 30697 30698
spec 22 30650 13854
spec 30699 30659 30700
subst 30669 30671 30460 30696 30701
refl 30665
law 30703
subst 30668 30664 30460 30702 30704
+ 30656 1
+ 51 30697
= 30706 30707
spec 15408 30651 15409
spec 30708 30659 30709
subst 30663 30665 30461 30705 30710
* 51 30652
* 1 30652
+ 30712 30713
* 51 30656
* 5 30656
+ 30715 30716
= 30717 1
+ 30652 30713
+ 30656 30716
= 30720 30706
= 30716 1
* 1 30651
+ 52 30723
* 5 30655
+ 2844 30725
= 30726 1
+ 1 30723
+ 5 30725
= 30729 8
= 30725 1
* 1 30650
+ 30446 30732
* 5 30654
+ 412 30734
= 30735 30517
* 5 8
+ 412 59
= 30737 30738
spec 73 1 13310
spec 30739 30446 30740
refl 30733
law 30742
subst 30736 30732 30455 30741 30743
spec 30739 30650 30740
subst 30731 30733 30456 30744 30745
refl 30728
law 30747
subst 30730 30723 30456 30746 30748
+ 1 30725
= 30726 30750
refl 30724
law 30752
subst 30751 52 1 13303 30753
subst 30727 30728 30659 30749 30754
spec 13309 30651 13311
subst 30722 30724 30659 30755 30756
refl 30719
law 30758
subst 30721 30713 30659 30757 30759
+ 1 30716
= 30717 30761
= 30715 1
* 51 30651
+ 9314 30764
* 51 30655
+ 9314 30766
= 30767 1
+ 51 30764
+ 51 30766
= 30770 231
= 30766 1
* 51 30650
+ 55 30773
* 51 30654
+ 240 30775
= 30776 1
+ 1 30773
+ 5 30775
= 30779 8
= 30775 1
* 51 30446
+ 55 30782
* 51 412
+ 240 30784
= 30785 1
+ 1 30782
+ 5 30784
= 30788 8
spec 56 30446 3159
refl 30787
law 30791
subst 30789 30782 30446 30790 30792
+ 1 30784
= 30785 30794
refl 30783
law 30796
subst 30795 55 1 21599 30797
subst 30786 30787 30650 30793 30798
spec 21087 1 21088
spec 21086 30446 30800
subst 30781 30783 30650 30799 30801
refl 30778
law 30803
subst 30780 30773 30650 30802 30804
+ 1 30775
= 30776 30806
refl 30774
law 30808
subst 30807 55 1 21599 30809
subst 30777 30778 30651 30805 30810
spec 21086 30650 30800
subst 30772 30774 30651 30811 30812
refl 30769
law 30814
subst 30771 30764 30651 30813 30815
+ 1 30766
= 30767 30817
refl 30765
law 30819
subst 30818 9314 51 9315 30820
subst 30768 30769 30652 30816 30821
spec 29349 30651 29350
subst 30763 30765 30652 30822 30823
refl 30714
law 30825
subst 30762 30712 30652 30824 30826
subst 30718 30719 30660 30760 30827
spec 6086 1 6087
spec 6085 30652 30829
subst 30658 30714 30660 30828 30830
subst 30658 30660 30461 30711 30831
* 231 30463
* 3781 30466
= 30834 6083
= 30466 1
* 231 231
* 3781 3781
= 30838 1
+ 231 30650
spec 15407 30650 29758
* 1 231
+ 29347 30842
* 51 3781
* 5 3781
+ 30844 30845
= 30846 1
+ 231 30842
+ 3781 30845
= 30849 15406
= 30845 1
+ 52 30446
+ 2844 412
+ 1 412
= 30853 30854
refl 30852
law 30856
subst 30855 52 1 13303 30857
spec 13309 1 13311
subst 30851 30852 30650 30858 30859
refl 30848
law 30861
subst 30850 30842 30650 30860 30862
+ 1 30845
= 30846 30864
= 30844 1
+ 9314 240
= 30867 1
+ 51 55
+ 51 240
= 30870 231
refl 30869
law 30872
subst 30871 55 1 21599 30873
+ 1 240
= 30867 30875
refl 29348
law 30877
subst 30876 9314 51 9315 30878
subst 30868 30869 231 30874 30879
spec 29349 1 29350
subst 30866 29348 231 30880 30881
refl 30843
law 30883
subst 30865 29347 231 30882 30884
subst 30847 30848 30840 30863 30885
spec 6085 231 30829
subst 30839 30843 30840 30886 30887
subst 30839 30840 30652 30841 30888
* 231 193
* 3781 6
= 30891 6083
refl 30890
law 30893
subst 30892 193 231 29776 30894
* 1 6
= 30466 30896
refl 30463
law 30898
subst 30897 193 231 29776 30899
subst 30836 30890 30837 30895 30900
subst 30836 30837 30652 30889 30901
refl 30833
law 30903
subst 30835 30463 30652 30902 30904
* 1 30466
= 30467 30906
refl 30464
law 30908
subst 30907 193 231 29776 30909
subst 30649 30833 30653 30905 30910
subst 30649 30653 30461 30832 30911
refl 30465
law 30913
subst 30648 30464 30461 30912 30914
subst 30470 30630 30471 30647 30915
subst 30470 30471 30462 30629 30916
subst 30469 30465 30462 30917 30914
+ 51 231
+ 51 30650
* 30919 30920
+ 51 3781
+ 51 30654
* 30922 30923
= 30924 1
+ 1 30659
+ 51 30926
+ 30920 30927
+ 5 30661
+ 51 30929
+ 30923 30930
= 30931 1
+ 30650 30927
+ 51 30933
+ 30654 30930
+ 51 30935
= 30936 231
= 30935 1
+ 30446 30927
+ 1 30939
+ 412 30930
+ 5 30941
= 30942 8
= 30941 1
+ 30446 30926
+ 51 30945
+ 412 30929
+ 51 30947
= 30948 231
= 30947 1
spec 30683 30659 30684
subst 30950 30677 30459 30688 30951
refl 30946
law 30953
subst 30949 30945 30459 30952 30954
spec 30519 30926 30526
subst 30944 30946 30487 30955 30956
refl 30940
law 30958
subst 30943 30939 30487 30957 30959
spec 30690 30927 30691
subst 30938 30940 30488 30960 30961
subst 30938 30488 30461 30489 30962
refl 30934
law 30964
subst 30937 30933 30461 30963 30965
+ 30923 1
+ 51 30689
= 30967 30968
spec 15408 30650 15409
spec 30969 30927 30970
subst 30932 30934 30462 30966 30971
* 51 30920
* 231 30920
+ 30973 30974
* 51 30923
* 3781 30923
+ 30976 30977
= 30978 1
+ 30920 30974
+ 30923 30977
= 30981 30967
= 30977 1
+ 1 30455
+ 30920 30984
+ 5 30472
+ 30923 30986
= 30987 1
+ 30650 30984
+ 51 30989
+ 30654 30986
+ 51 30991
= 30992 231
= 30991 1
+ 30446 30984
+ 1 30995
+ 412 30986
+ 5 30997
= 30998 8
spec 30683 30455 30684
refl 30996
law 31001
subst 30999 30995 30659 31000 31002
spec 30690 30984 30691
subst 30994 30996 30926 31003 31004
refl 30990
law 31006
subst 30993 30989 30926 31005 31007
spec 30969 30984 30970
subst 30988 30990 30927 31008 31009
* 1 30920
+ 30973 31011
* 5 30923
+ 30976 31013
= 31014 1
+ 30920 31011
+ 30923 31013
= 31017 30967
= 31013 1
+ 52 30732
+ 2844 30734
= 31021 1
+ 1 30732
+ 5 30734
= 31024 8
refl 31023
law 31026
subst 31025 30732 30455 30741 31027
+ 1 30734
= 31021 31029
refl 31020
law 31031
subst 31030 52 1 13303 31032
subst 31022 31023 30984 31028 31033
spec 13309 30650 13311
subst 31019 31020 30984 31034 31035
refl 31016
law 31037
subst 31018 31011 30984 31036 31038
+ 1 31013
= 31014 31040
= 30976 1
+ 9314 30773
+ 9314 30775
= 31044 1
+ 51 30773
+ 51 30775
= 31047 231
refl 31046
law 31049
subst 31048 30773 30650 30802 31050
= 31044 30806
refl 31043
law 31053
subst 31052 9314 51 9315 31054
subst 31045 31046 30920 31051 31055
spec 29349 30650 29350
subst 31042 31043 30920 31056 31057
refl 31012
law 31059
subst 31041 30973 30920 31058 31060
subst 31015 31016 30985 31039 31061
spec 6085 30920 30829
subst 30983 31012 30985 31062 31063
subst 30983 30985 30927 31010 31064
refl 30980
law 31066
subst 30982 30974 30927 31065 31067
+ 1 30977
= 30978 31069
refl 30975
law 31071
subst 31070 30973 30920 31058 31072
subst 30979 30980 30928 31068 31073
* 30922 1
+ 55 6083
= 31075 31076
spec 6086 231 6087
spec 31077 30920 31078
subst 30925 30975 30928 31074 31079
subst 30925 30928 30462 30972 31080
* 193 1
s 31082
* 30919 31083
* 30922 30452
= 31085 31075
= 30452 1
+ 30650 51
+ 30654 51
= 31089 1
+ 51 30446
+ 1 31091
spec 13842 30446 13844
+ 30446 51
+ 1 31094
+ 412 51
+ 5 31096
= 31097 8
= 30517 30854
spec 15 30446 3159
spec 31099 51 31100
refl 31095
law 31102
subst 31098 31094 31091 31101 31103
spec 30690 51 30691
subst 31090 31095 31092 31104 31105
subst 31090 31092 30920 31093 31106
s 30650
= 1 31089
+ 30650 0
s 31110
+ 30654 0
s 31112
= 31113 193
add0 30650
law 31115
refl 31111
law 31117
subst 31114 31110 30650 31116 31118
addS 30650 0
law 31120
subst 31090 31111 31108 31119 31121
refl 31088
law 31123
subst 31109 31088 31108 31122 31124
= 30452 193
= 30451 1
* 231 1
* 3781 5
= 31129 1
+ 55 30446
+ 240 412
= 31132 30854
refl 31131
law 31134
subst 31133 55 1 21599 31135
spec 6085 1 30829
subst 31130 31131 30650 31136 31137
= 30451 64
refl 31082
law 31140
subst 31139 193 231 29776 31141
subst 31127 31128 30650 31138 31142
refl 31083
law 31144
subst 31126 31082 30650 31143 31145
subst 31087 31108 31088 31125 31146
subst 31087 31088 30920 31107 31147
refl 31084
law 31149
subst 31086 31083 30920 31148 31150
* 1 30452
= 30453 31152
s 193
= 23980 1
+ 231 51
+ 3781 51
= 31157 1
+ 51 5923
+ 51 3784
= 31160 231
refl 31159
law 31162
subst 31161 5923 231 29762 31163
spec 15407 51 29758
subst 31158 31159 30919 31164 31165
s 231
= 1 31157
+ 231 0
s 31169
+ 3781 0
s 31171
= 31172 193
add0 231
law 31174
refl 31170
law 31176
subst 31173 31169 231 31175 31177
addS 231 0
law 31179
subst 31158 31170 31167 31178 31180
refl 31156
law 31182
subst 31168 31156 31167 31181 31183
= 23980 193
refl 31154
law 31186
subst 31185 193 231 29776 31187
subst 31155 31167 31156 31184 31188
subst 31155 31156 30919 31166 31189
* 31154 31083
refl 31191
law 31192
subst 31153 31154 30919 31190 31193
subst 30454 31084 30921 31151 31194
subst 30454 30921 30462 31081 31195
subst 30454 30462 30465 30918 31196
subst 30449 193 5 30450 31197
mp 30442 30443 31198
intro 31199
mp 30439 3159 31200
intro 31201
gen 31202
mp 196 30433 31203
intro 31204
dne 31205
intro 31206
gen 31207
mp 420 30431 31208
intro 31209
imp 400 89
all 31211
= 26123 17
imp 31213 89
all 31214
imp 31215 89
imp 31216 89
imp 688 31217
imp 31218 89
imp 31219 89
all 31220
imp 31221 89
* 193 5
spec 390 31223 3159
spec 31222 17 31224
imp 696 89
all 31226
imp 31227 89
spec 31226 1 3159
imp 26130 696
* 453 1
+ 31231 5
= 31232 584
imp 31233 89
all 31234
imp 31235 89
imp 31236 89
imp 23479 31237
imp 31238 89
imp 31239 23488
all 31240
= 393 591
imp 31242 89
all 31243
imp 31244 89
imp 31245 89
imp 264 31246
imp 31247 89
= 591 266
imp 31249 89
all 31250
imp 31251 89
imp 31252 89
imp 264 31253
imp 31254 89
imp 31248 31255
all 31256
all 31257
spec 404 112 3159
spec 31258 17 31259
spec 31241 5 31260
spec 31230 1 31261
mp 400 31262 3159
mp 273 31229 31263
intro 31264
mp 31228 3159 31265
intro 31266
gen 31267
mp 31212 31225 31268
intro 31269
dne 31270
gen 31271
gen 31272
gen 31273
mp 411 31210 31274
intro 31275
mp 399 3159 26269
intro 31277
dne 31278
mp 264 3159 31279
mp 397 3159 3159
intro 31281
intro 31282
mp 399 3159 31283
intro 31284
dne 31285
spec 536 1 3159
= 1 26282
subst 31288 393 127 3159 26290
subst 10034 393 266 26291 31289
mp 267 31287 31290
intro 31291
mp 538 3159 31292
intro 31293
gen 31294
mp 396 31286 31295
intro 31296
dne 31297
mp 270 31280 31298
intro 31299
intro 31300
gen 31301
gen 31302
gen 31303
gen 31304
mp 405 31276 31305
intro 31306
= 379 168
imp 31308 89
all 31309
imp 31310 89
imp 31311 89
imp 377 31312
imp 31313 89
imp 31314 89
all 31315
imp 31316 89
imp 389 31317
all 31318
= 7 168
imp 31320 89
all 31321
imp 31322 89
+ 1503 5
= 31324 0
imp 31325 89
all 31326
imp 31327 89
imp 31328 89
imp 31323 31329
imp 31330 89
imp 31331 89
all 31332
imp 31333 89
ind 389
+ 58 0
= 31336 0
imp 31337 89
all 31338
imp 31339 89
imp 31340 89
imp 314 31341
imp 31342 89
spec 31332 0 3159
mp 314 3159 29723
* 193 0
+ 31346 0
= 31347 0
spec 31338 0 3159
* 6 0
+ 31350 0
= 31351 1
mul0 193
law 31353
add0 31346
law 31355
subst 31352 31346 0 31354 31356
mp 31348 31349 31357
intro 31358
mp 31340 31345 31359
intro 31360
mp 31343 31344 31361
intro 31362
mp 31334 31335 31363
+ 643 5
= 31365 373
imp 31366 89
all 31367
imp 31368 89
imp 31369 89
imp 18497 31370
imp 31371 89
imp 31372 89
all 31373
imp 31374 89
mp 383 3159 3159
intro 31376
intro 31377
mp 385 3159 31378
intro 31379
dne 31380
+ 19334 5
= 31382 633
imp 31383 89
all 31384
imp 31385 89
imp 31386 89
imp 28944 31387
imp 31388 89
imp 31389 89
all 31390
imp 31391 89
= 6 373
imp 31393 89
= 3220 633
imp 31395 89
all 31396
imp 31397 89
+ 643 168
= 31399 373
imp 31400 89
all 31401
imp 31402 89
imp 31403 89
imp 31398 31404
imp 31405 89
spec 31390 6 3159
imp 3777 89
imp 31408 18029
imp 3682 31409
spec 210 6 3159
spec 31410 373 31411
mp 25514 31412 3159
mp 31394 31413 3159
mp 31398 3159 31414
+ 378 6
= 31416 168
spec 31401 1 3159
+ 640 168
= 31419 1
s 379
s 26312
= 31422 193
refl 31421
law 31424
subst 31423 379 17 3159 31425
addS 378 5
law 31427
subst 31420 31421 168 31426 31428
mp 31417 31418 31429
intro 31430
mp 31403 31415 31431
intro 31432
mp 31406 31407 31433
intro 31434
mp 31392 3159 31435
intro 31436
+ 643 0
= 31438 373
imp 31439 89
all 31440
imp 31441 89
imp 31442 89
imp 19197 31443
imp 31444 89
spec 31390 0 3159
spec 314 112 3159
mp 19197 3159 31447
* 373 193
+ 31449 0
= 31450 168
spec 31440 193 3159
+ 26714 0
= 31453 1
+ 378 373
= 26560 1
+ 64 1
+ 64 168
= 31457 31458
= 1 633
= 1 168
refl 6
law 31462
subst 31461 6 373 3159 31463
refl 373
law 31465
subst 31460 373 6 31464 31466
+ 58 6
refl 31468
law 31469
subst 31459 6 373 31467 31470
subst 31456 31416 168 31429 31471
mulS 373 1
law 31473
add0 31449
law 31475
subst 31454 31449 31455 31474 31476
subst 31454 31455 168 31472 31477
mp 31451 31452 31478
intro 31479
mp 31442 31448 31480
intro 31481
mp 31445 31446 31482
intro 31483
mp 31392 3159 31484
intro 31485
mp 31394 31437 31486
intro 31487
dne 31488
mp 31392 3159 31489
intro 31490
gen 31491
mp 382 31381 31492
intro 31493
dne 31494
intro 31495
mp 385 3159 26451
intro 31497
dne 31498
mp 377 31496 31499
mp 31375 3159 31500
intro 31501
gen 31502
mp 388 3159 31503
intro 31504
dne 31505
intro 31506
gen 31507
mp 31319 31364 31508
gen 31509
mp 391 31307 31510
intro 31511
imp 18034 358
imp 235 31513
all 31514
imp 31515 362
imp 31516 89
imp 31517 89
imp 235 31518
imp 31519 89
imp 31520 89
all 31521
imp 31522 89
imp 370 31523
all 31524
imp 17470 358
imp 235 31526
all 31527
imp 31528 200
imp 31529 89
imp 31530 89
imp 235 31531
imp 31532 89
imp 31533 89
all 31534
imp 31535 89
ind 370
= 59 168
imp 31538 89
all 31539
imp 31540 89
imp 17470 31541
imp 235 31542
all 31543
imp 102 89
imp 31544 31545
imp 31546 89
imp 31547 89
imp 314 31548
imp 31549 89
spec 31534 193 3159
= 231 0
imp 31552 89
all 31553
imp 31554 89
spec 181 0 3159
spec 3982 1 3983
spec 3981 0 31557
mp 235 31558 3159
mp 17470 31559 3159
mp 31555 31556 31560
intro 31561
dne 31562
intro 31563
intro 31564
gen 31565
mp 31544 3159 31566
mp 102 31567 26105
intro 31568
mp 31547 31345 31569
intro 31570
mp 31550 31551 31571
intro 31572
mp 31536 31537 31573
= 8 633
imp 31575 89
all 31576
imp 31577 89
imp 31578 358
imp 235 31579
all 31580
imp 31581 12211
imp 31582 89
imp 31583 89
imp 235 31584
imp 31585 89
imp 31586 89
all 31587
imp 31588 89
* 5 168
= 231 31590
imp 31591 89
all 31592
imp 31593 89
= 59 13693
imp 31595 89
all 31596
imp 31597 89
imp 18034 31598
imp 235 31599
all 31600
= 113 31590
imp 31602 89
all 31603
imp 31604 89
imp 31605 89
imp 31601 31606
imp 31607 89
imp 31608 89
imp 31594 31609
imp 31610 89
spec 31587 30896 3159
= 231 168
imp 31613 89
all 31614
imp 31615 89
spec 325 6 8734
mp 235 31617 3159
spec 314 5 3159
mp 31616 31618 31619
mp 31594 3159 31620
imp 31461 89
= 70 112
imp 31623 89
all 31624
imp 31625 89
= 70 148
imp 31627 89
all 31628
imp 31629 89
imp 31626 31630
spec 339 1 3159
spec 338 5 31632
spec 31631 168 31633
imp 436 488
imp 235 31635
spec 31636 1 3159
mp 235 31637 3159
spec 341 17 29066
spec 209 168 26801
mp 18034 31640 3159
mp 31622 31641 3159
mp 377 31639 31642
mp 354 31638 31643
mp 358 31634 31644
mp 31598 3159 31645
intro 31646
= 64 31590
spec 31596 5 3159
= 6091 13693
subst 4450 1 168 3159 4452
= 378 16338
spec 66 168 3159
spec 31652 5 31653
subst 31650 168 1 31651 31654
mp 31648 31649 31655
intro 31656
mp 31598 3159 31657
intro 31658
mp 31622 31647 31659
intro 31660
dne 31661
intro 31662
intro 31663
gen 31664
mp 31601 3159 31665
= 8 31590
imp 31667 89
all 31668
imp 31669 89
spec 6368 30896 9417
mp 121 31671 3159
spec 349 1 3159
spec 348 6 31673
mp 31616 31674 31619
mp 31670 31672 31675
mp 31605 31666 31676
intro 31677
mp 31608 31621 31678
intro 31679
mp 31611 31612 31680
intro 31681
intro 31682
mp 121 3159 3159
intro 31684
intro 31685
mp 363 3159 31686
intro 31687
dne 31688
mp 121 31683 31689
intro 31690
mp 361 3159 3159
intro 31692
intro 31693
mp 363 3159 31694
intro 31695
dne 31696
mp 361 31691 31697
intro 31698
mp 364 3159 3159
intro 31700
intro 31701
mp 366 3159 31702
intro 31703
dne 31704
mp 364 31699 31705
intro 31706
mp 366 3159 25476
intro 31708
dne 31709
mp 235 31707 31710
intro 31711
mp 367 31712 3159
mp 31589 3159 31713
intro 31714
gen 31715
mp 369 3159 31716
intro 31717
dne 31718
intro 31719
gen 31720
mp 31525 31574 31721
gen 31722
mp 372 31512 31723
intro 31724
+ 13751 1
= 31726 69
imp 31727 89
all 31728
imp 31729 89
= 25 13751
imp 31731 89
all 31732
imp 31733 89
= 113 8108
imp 31735 89
all 31736
imp 31737 89
+ 8108 1
= 31739 5
imp 31740 89
all 31741
imp 31742 89
imp 31743 121
imp 31738 31744
spec 6369 2844 6370
spec 31745 59 31746
= 5 2844
spec 9836 2844 9837
= 1 13751
refl 2844
law 31751
subst 31750 2844 5 5143 31752
mp 31748 31749 31753
mp 31734 31747 31754
= 31739 148
imp 31756 89
all 31757
imp 31758 89
imp 235 31759
imp 16926 31760
= 147 3855
imp 31762 89
all 31763
imp 31764 89
imp 108 31765
imp 18293 31766
all 31767
= 3820 148
imp 31769 89
all 31770
imp 31771 89
imp 108 31772
imp 7873 31773
all 31774
all 31775
spec 157 5 3159
spec 31776 5 31777
spec 31768 51 31778
spec 31761 1 31779
mp 3862 31780 3994
mp 235 31781 3159
mp 31730 31755 31782
intro 31783
gen 31784
gen 31785
mp 350 31725 31786
intro 31787
+ 3788 1
= 31789 3784
imp 31790 89
all 31791
imp 31792 89
= 5515 18
imp 31794 89
all 31795
imp 31796 89
imp 31797 6366
all 31798
spec 166 5 3159
spec 31799 1 31800
spec 164 51 31801
= 169 3784
imp 31803 89
all 31804
imp 31805 89
= 31789 168
imp 31807 89
all 31808
imp 31809 89
+ 5466 1
= 31811 373
imp 31812 89
all 31813
imp 31814 89
= 31811 5
imp 31816 89
all 31817
imp 31818 89
imp 3682 31819
imp 31815 31820
+ 5502 1
= 31822 17
imp 31823 89
all 31824
imp 31825 89
= 31822 5
imp 31827 89
all 31828
imp 31829 89
imp 108 31830
imp 31826 31831
all 31832
spec 125 3784 3159
spec 31833 6 31834
spec 31821 5923 31835
= 3784 6
imp 3790 31819
spec 110 3784 3159
spec 31838 6 31839
subst 31461 6 3781 3815 31463
subst 3790 3781 6 31841 3787
mp 31837 31840 31842
mp 31810 31836 31843
= 7 3784
imp 31845 89
all 31846
imp 31847 89
= 737 168
imp 31849 89
all 31850
imp 31851 89
imp 186 3682
imp 31852 31853
spec 3745 193 3747
spec 31854 5923 31855
mp 173 31856 3159
= 193 5923
imp 29761 186
spec 110 193 3159
spec 31859 5923 31860
subst 29763 5923 231 29762 29774
subst 29761 231 5923 31862 29776
mp 31858 31861 31863
mp 31848 31857 31864
mp 31806 31844 31865
mp 31793 31802 31866
intro 31867
gen 31868
gen 31869
mp 343 31788 31870
intro 31871
= 4489 421
imp 31873 89
all 31874
imp 31875 89
* 112 64
= 31877 69
spec 31874 64 3159
= 12696 1
* 328 5
= 12712 6091
refl 31881
law 31883
subst 31882 328 17 3159 31884
= 1 12712
spec 5379 5 5386
subst 31886 31881 31877 31887 31884
subst 31880 31881 69 31885 31888
mp 31878 31879 31889
intro 31890
mp 31876 3159 31891
intro 31892
gen 31893
mp 331 3159 31894
intro 31895
dne 31896
intro 31897
gen 31898
gen 31899
gen 31900
mp 340 31872 31901
intro 31902
+ 9314 1
= 31904 69
imp 31905 89
all 31906
imp 31907 89
= 231 9314
imp 31909 89
all 31910
imp 31911 89
= 31904 5
imp 31913 89
all 31914
imp 31915 89
imp 31916 235
imp 31912 31917
spec 3982 9314 3983
spec 31918 59 31919
= 51 9314
spec 6518 9314 6519
= 1 9314
refl 9314
law 31924
subst 31923 9314 51 9315 31925
mp 31921 31922 31926
mp 31912 31920 31927
= 31904 148
imp 31929 89
all 31930
imp 31931 89
imp 235 31932
imp 565 31933
= 16933 3855
imp 31935 89
all 31936
imp 31937 89
imp 108 31938
imp 432 31939
all 31940
spec 16941 5 16942
spec 31941 51 31942
spec 31934 1 31943
mp 319 31944 3159
mp 235 31945 3159
mp 31908 31928 31946
intro 31947
intro 31948
gen 31949
gen 31950
mp 327 31903 31951
intro 31952
imp 97 314
spec 175 0 3159
spec 31954 1 31955
mp 97 31956 5798
gen 31957
mp 315 31953 31958
intro 31959
s 3746
+ 31961 1
= 31962 280
imp 31963 89
all 31964
imp 31965 89
+ 285 3746
= 51 31967
imp 31968 89
all 31969
imp 31970 89
imp 31971 89
imp 31966 31972
imp 31973 89
imp 24305 31974
imp 258 31975
all 31976
all 31977
imp 31978 24317
imp 31979 89
imp 31980 89
imp 24298 31981
imp 31982 89
imp 31983 89
all 31984
imp 31985 89
spec 307 51 3159
+ 5931 1
= 31988 24357
imp 31989 89
all 31990
imp 31991 89
+ 24362 2812
= 51 31993
imp 31994 89
all 31995
imp 31996 89
imp 31997 89
imp 31992 31998
imp 31999 89
imp 24355 32000
imp 258 32001
all 32002
all 32003
imp 32004 24375
imp 32005 89
imp 32006 89
imp 24340 32007
imp 32008 89
spec 31984 51 3159
mp 32004 3159 24446
mp 24340 32011 24431
intro 32012
mp 32006 24432 32013
intro 32014
mp 32009 32010 32015
intro 32016
mp 31986 31987 32017
intro 32018
gen 32019
mp 310 31960 32020
intro 32021
mp 235 4443 3159
mp 4439 32023 4453
intro 32024
mp 192 17536 32025
intro 32026
gen 32027
mp 237 32022 32028
intro 32029
= 221 220
* 112 193
= 220 32032
imp 32033 18073
imp 1870 32034
= 32032 221
= 112 5
imp 32036 32037
imp 6366 32038
all 32039
spec 226 5 3159
spec 32040 17 32041
spec 32035 1 32042
mp 447 32043 12215
* 112 6
= 1 32045
refl 220
law 32047
subst 32046 220 221 3159 32048
mp 32031 32044 32049
subst 5351 5 17 32050 5353
mp 37 3159 32051
intro 32052
= 32032 220
imp 32054 11674
imp 132 32055
* 127 193
= 32057 221
= 127 5
imp 32058 32059
imp 5780 32060
all 32061
spec 226 17 3159
spec 32062 5 32063
spec 32056 1 32064
mp 117 32065 3159
mp 222 32066 3159
mp 37 3159 32067
intro 32068
mp 12200 32053 32069
intro 32070
dne 32071
intro 32072
gen 32073
gen 32074
gen 32075
mp 230 32030 32076
intro 32077
= 30896 0
= 127 128
= 1 6100
refl 5175
law 32082
subst 32081 5175 112 6104 32083
subst 32080 0 1 4453 32084
subst 11191 113 17 3159 32085
intro 32086
= 31457 0
= 9998 0
imp 32089 191
spec 218 64 3159
spec 32090 1 32091
+ 9997 5
= 32093 1
= 1 31590
mulS 1 5
law 32096
refl 30896
law 32098
subst 32095 30896 31457 32097 32099
subst 32094 30896 0 3159 32100
mp 32088 32092 32101
mp 191 32087 32102
intro 32103
+ 32045 30896
+ 32045 0
= 32105 32106
+ 1 31590
= 32108 16481
= 31590 0
imp 32109 32110
+ 1 13693
= 32112 13
= 13693 5
imp 32113 32114
all 32115
spec 46 30896 3159
spec 32116 0 32117
spec 32111 32045 32118
* 127 168
+ 32120 31590
= 32121 1
* 113 6
* 5514 168
= 32124 1
* 17 6
* 112 168
= 32127 1
+ 32120 0
= 1 32129
add0 32045
law 32131
refl 32106
law 32133
subst 32130 32106 32045 32132 32134
= 1 32120
refl 32045
law 32137
subst 32136 32045 32126 3159 32138
subst 32128 32045 32106 32135 32139
= 32124 2472
refl 32123
law 32142
subst 32141 113 17 3159 32143
subst 32125 32126 32106 32140 32144
+ 2812 112
+ 64 32146
+ 1 32147
= 1 32124
* 5462 3781
* 13783 5434
= 32151 1
+ 1 64
+ 32153 32146
+ 29987 1
+ 5 9998
= 32155 32156
spec 22 64 13854
spec 32157 32146 32158
* 1 3781
* 112 3781
+ 32160 32161
* 5 5434
* 127 5434
+ 32163 32164
= 32165 1
+ 32153 32161
+ 29987 32164
= 32168 32155
= 32164 1
+ 112 2812
spec 6095 2812 6096
+ 8108 148
+ 8110 146
= 32174 1
+ 112 148
+ 127 146
= 32177 128
refl 32176
law 32179
subst 32178 148 2812 5925 32180
= 32174 6074
refl 32173
law 32183
subst 32182 8108 112 8116 32184
subst 32175 32176 32171 32181 32185
spec 8128 5 8134
subst 32170 32173 32171 32186 32187
subst 32170 32171 32146 32172 32188
refl 32167
law 32190
subst 32169 32161 32146 32189 32191
+ 1 32164
= 32165 32193
= 32163 1
+ 52 64
+ 2844 9997
+ 1 9997
= 32197 32198
refl 32196
law 32200
subst 32199 52 1 13303 32201
spec 13309 5 13311
subst 32195 32196 32153 32202 32203
refl 32162
law 32205
subst 32194 32160 32153 32204 32206
subst 32166 32167 32154 32192 32207
spec 13812 3781 13814
subst 32152 32162 32154 32208 32209
subst 32152 32154 32148 32159 32210
* 5462 6
* 13783 168
= 32213 13810
refl 32212
law 32215
subst 32214 6 3781 3815 32216
subst 32141 113 5462 13878 32143
subst 32125 32212 32150 32217 32218
subst 32125 32150 32148 32211 32219
subst 32149 32123 32148 32220 32143
+ 32146 32153
+ 5917 127
+ 32223 29987
= 32224 1
+ 64 112
+ 1 32226
+ 2812 32227
+ 9997 127
+ 5 32229
+ 5917 32230
= 32231 1
+ 2812 32226
+ 1 32233
+ 5917 32229
+ 5 32235
= 32236 8
+ 5917 9998
+ 9997 5918
= 32238 32239
spec 30162 64 30163
spec 32240 112 32241
refl 32234
law 32243
subst 32237 32233 32147 32242 32244
spec 30162 1 30163
spec 29216 32226 32246
subst 32232 32234 32148 32245 32247
+ 112 32153
+ 2812 32249
+ 127 29987
+ 5917 32251
= 32252 5918
= 32251 1
+ 112 64
+ 1 32255
+ 127 9997
+ 5 32257
= 32258 8
spec 6095 64 6096
refl 32256
law 32261
subst 32259 32255 32226 32260 32262
spec 5497 64 27795
subst 32254 32256 32227 32263 32264
refl 32250
law 32266
subst 32253 32249 32227 32265 32267
+ 32223 1
+ 5917 128
= 32269 32270
+ 869 5
+ 32272 1
= 32273 30158
all 32274
spec 23 2812 3159
spec 32275 112 32276
spec 32271 32153 32277
subst 32225 32250 32228 32268 32278
subst 32225 32228 32148 32248 32279
+ 32146 30896
+ 32223 31590
= 32282 32269
= 31590 1
= 31590 59
subst 32285 6 3781 3815 32099
subst 32284 32160 32153 32204 32286
refl 32281
law 32288
subst 32283 30896 32153 32287 32289
= 32121 32108
= 32120 1
= 32120 4489
subst 32293 6 3781 3815 32138
subst 32292 32161 32146 32189 32294
refl 32105
law 32296
subst 32291 32045 32146 32295 32297
subst 32122 32281 32222 32290 32298
subst 32122 32222 32148 32280 32299
subst 32122 32148 32123 32221 32300
subst 32122 32123 32106 32145 32301
mp 32107 32119 32302
mp 32079 32104 32303
mp 11674 3159 32304
intro 32305
gen 32306
mp 116 3159 32307
intro 32308
dne 32309
intro 32310
intro 32311
gen 32312
gen 32313
gen 32314
mp 227 32078 32315
intro 32316
+ 5 193
= 32318 0
= 193 0
imp 32319 32320
imp 217 32321
all 32322
= 16481 0
imp 32324 990
ind 217
mp 32325 32326 16499
= 9 0
nz 8
law 32329
s 18
= 32331 1
+ 17 6
= 1 32333
addS 5 1
law 32335
refl 32318
law 32337
subst 32334 32318 9 32336 32338
subst 32332 32318 0 3159 32339
mp 32328 32330 32340
intro 32341
dne 32342
intro 32343
intro 32344
gen 32345
mp 32323 32327 32346
gen 32347
mp 219 32317 32348
intro 32349
spec 23961 1 23962
mp 108 32351 3159
mp 187 32352 3159
mp 186 23348 32353
mp 204 32354 3159
mp 18620 23344 32355
intro 32356
dne 32357
intro 32358
intro 32359
gen 32360
gen 32361
mp 215 32350 32362
intro 32363
spec 1863 1 3159
= 18085 1
= 1 133
refl 135
law 32368
subst 32367 135 17 3159 32369
subst 8184 17 135 32370 8568
= 18085 128
+ 112 193
+ 127 6
= 1 32374
= 32374 1
+ 127 3781
= 32377 1
+ 51 5514
= 32379 231
refl 5493
law 32381
subst 32380 113 5462 13878 32382
+ 127 231
+ 51 128
= 32384 32385
spec 27787 51 27788
spec 32386 1 32387
subst 32378 5493 13781 32383 32388
= 32374 128
refl 32373
law 32391
subst 32390 193 231 29776 32392
subst 32376 5492 13781 32389 32393
subst 32375 32373 13781 32394 32392
+ 5436 1
+ 5490 5
= 32397 1
+ 5490 1
= 32399 32385
spec 15408 112 15409
spec 32400 1 32401
subst 32398 5493 13781 32383 32402
= 18085 13
refl 737
law 32405
subst 32404 373 5436 6114 32406
subst 32366 32396 13781 32403 32407
subst 32366 13781 32373 32395 32408
subst 32372 193 5 30450 32409
subst 32366 135 17 32371 32410
mp 1828 32365 32411
intro 32412
mp 1865 3159 32413
intro 32414
gen 32415
mp 196 17537 32416
intro 32417
dne 32418
mp 1831 3159 32419
intro 32420
= 112 113
subst 32422 0 1 4453 5181
subst 8369 25 5 3159 32423
mp 37 3159 32424
intro 32425
dne 32426
mp 1831 3159 32427
intro 32428
mp 192 32421 32429
intro 32430
dne 32431
mp 1831 3159 32432
intro 32433
gen 32434
mp 107 3159 32435
intro 32436
dne 32437
intro 32438
intro 32439
gen 32440
gen 32441
mp 211 32364 32442
intro 32443
imp 1414 18002
all 32445
imp 206 32446
all 32447
imp 97 89
imp 32449 17470
all 32450
ind 206
mp 97 3159 5798
intro 32453
dne 32454
intro 32455
gen 32456
mp 32451 32452 32457
spec 175 1 3159
spec 174 17 32459
spec 12212 1 3159
imp 707 3184
spec 175 17 3159
spec 32462 1 32463
mp 121 32464 3159
subst 3742 193 5 30450 32465
mp 1831 3159 32466
intro 32467
mp 362 32461 32468
mp 354 32460 32469
subst 31578 193 5 30450 32470
mp 17383 3159 32471
intro 32472
gen 32473
mp 196 17537 32474
intro 32475
dne 32476
mp 18002 3159 32477
intro 32478
spec 97 6 3159
subst 18034 0 1 4453 32480
mp 18002 3159 32481
intro 32482
mp 192 32479 32483
intro 32484
dne 32485
intro 32486
gen 32487
intro 32488
gen 32489
mp 32448 32458 32490
mp 207 32444 32491
intro 32492
imp 32320 89
= 6 193
imp 32495 89
all 32496
imp 32497 89
imp 32494 32498
imp 198 32499
all 32500
imp 990 89
= 0 193
imp 32503 89
all 32504
imp 32505 89
imp 32502 32506
ind 198
mp 990 3159 5801
intro 32509
dne 32510
intro 32511
mp 32507 32508 32512
= 193 193
spec 32496 1 3159
refl 193
law 32516
mp 32514 32515 32517
intro 32518
intro 32519
intro 32520
gen 32521
mp 32501 32513 32522
mp 199 32493 32523
intro 32524
spec 110 1 3159
spec 109 5 32526
subst 5351 5 1 3159 5353
mp 4450 32527 32528
mp 204 23349 32529
mp 18620 23344 32530
intro 32531
intro 32532
gen 32533
gen 32534
mp 190 32525 32535
intro 32536
nz 1
law 32538
= 32318 3791
+ 1 6
= 32541 16481
= 6 0
imp 32542 32543
+ 1 168
= 32545 13
= 168 5
imp 32546 32547
all 32548
spec 46 193 3159
spec 32549 0 32550
spec 32544 5 32551
= 32333 1
= 1 3793
refl 3791
law 32555
subst 32554 3791 5 3797 32556
subst 29737 5 3791 32557 3159
+ 17 3781
= 32559 1
+ 17 231
= 32561 29746
spec 27632 51 27633
spec 32562 1 32563
subst 32560 13841 29734 29744 32564
= 32333 25
subst 32566 193 231 29776 32338
subst 32553 13840 29734 32565 32567
subst 32553 29734 7 29756 32568
subst 32553 7 3791 32558 32569
mp 32540 32552 32570
mp 32320 32539 32571
mp 89 3159 32572
intro 32573
gen 32574
mp 179 3159 32575
intro 32576
dne 32577
intro 32578
gen 32579
mp 182 32537 32580
intro 32581
spec 31850 1 3159
+ 373 5
= 32584 193
= 1 135
refl 25
law 32587
subst 32586 25 5 3159 32588
subst 5351 5 25 32589 5353
= 32584 1
+ 51 42
s 25
s 135
= 1 32594
= 32594 1
+ 42 51
+ 5 112
+ 32598 51
= 32599 1
+ 1 5434
spec 13842 17 13844
+ 1 3788
+ 5 5466
= 32604 8
refl 32603
law 32606
subst 32605 3788 5434 5465 32607
+ 32598 1
= 32609 27630
spec 22 17 13854
spec 32610 51 32611
subst 32600 32603 32601 32608 32612
subst 32600 32601 32592 32602 32613
s 42
= 1 32599
+ 42 0
s 32617
+ 32598 0
s 32619
= 32620 193
add0 42
law 32622
refl 32618
law 32624
subst 32621 32617 42 32623 32625
addS 42 0
law 32627
subst 32600 32618 32615 32626 32628
refl 32597
law 32630
subst 32616 32597 32615 32629 32631
= 32594 193
spec 5463 1 5464
refl 32593
law 32635
subst 32633 25 42 32634 32636
subst 32596 32615 32597 32632 32637
subst 32596 32597 32592 32614 32638
subst 32595 32593 32592 32639 32636
+ 5436 5
= 32641 1
+ 51 135
= 32643 231
refl 29746
law 32645
subst 32644 25 42 32634 32646
= 32396 5493
spec 15408 17 15409
spec 32648 1 32649
subst 32642 29746 32592 32647 32650
= 32584 13
refl 169
law 32653
subst 32652 168 5434 5480 32654
subst 32591 29745 32592 32651 32655
subst 32591 32592 32593 32640 32656
subst 32585 25 5 32590 32657
mp 170 32583 32658
intro 32659
mp 31852 3159 32660
intro 32661
gen 32662
mp 107 3159 32663
intro 32664
dne 32665
intro 32666
gen 32667
gen 32668
mp 176 32582 32669
intro 32670
spec 130 1 3159
+ 113 5
= 32673 18
= 5515 113
= 5514 112
imp 32675 32676
= 7875 8
= 7874 5
imp 32678 32679
all 32680
spec 40 113 3159
spec 32681 17 32682
spec 32677 5 32683
+ 5514 17
= 32685 1
+ 1 32598
+ 133 5
= 1 32688
= 32688 1
+ 5429 5
= 32691 1
+ 5 5462
spec 32 112 27648
+ 17 5514
= 32695 25
refl 27630
law 32697
subst 32696 113 5462 13878 32698
+ 5429 1
+ 17 128
= 32700 32701
spec 14002 112 14003
spec 32702 1 32703
subst 32692 27630 32693 32699 32704
subst 32692 32693 32687 32694 32705
= 32688 13
spec 6095 5 6096
refl 159
law 32709
subst 32707 135 32598 32708 32710
subst 32690 32609 32687 32706 32711
subst 32689 159 32687 32712 32710
+ 5462 5
+ 13783 17
= 32715 1
+ 1 135
+ 5 133
= 32718 8
refl 32717
law 32720
subst 32719 135 32598 32708 32721
spec 13853 5 13855
subst 32716 32717 32687 32722 32723
= 32685 42
refl 32673
law 32726
subst 32725 113 5462 13878 32727
subst 32686 32714 32687 32724 32728
subst 32686 32687 159 32713 32729
subst 32686 159 18 3159 32730
mp 32674 32684 32731
mp 114 32672 32732
intro 32733
mp 132 3159 32734
intro 32735
gen 32736
mp 162 3159 32737
intro 32738
dne 32739
intro 32740
gen 32741
gen 32742
gen 32743
mp 167 32671 32744
intro 32745
= 6003 146
imp 32747 89
all 32748
imp 32749 89
= 6015 3055
imp 32751 89
all 32752
imp 32753 89
+ 2812 4489
+ 3055 32755
= 32756 146
spec 32752 32755 3159
+ 5917 64
+ 5277 32759
= 32760 2749
= 1 27231
refl 547
law 32763
subst 32762 547 127 3159 32764
subst 7776 127 547 32765 7778
* 27231 5
+ 5917 32767
+ 5277 32768
* 27231 1
= 32769 32770
subst 13720 113 17 3159 13734
subst 8184 17 113 32772 8568
= 32769 1
+ 2812 869
+ 4003 32775
+ 64 32776
* 547 113
* 27231 5514
= 1 32779
= 32779 1
+ 5 274
* 32782 5462
+ 17 584
* 32784 13783
= 32785 1
+ 64 2812
+ 4003 869
+ 32787 32788
+ 9997 5917
+ 2406 11379
+ 32790 32791
= 32792 1
+ 2812 32788
+ 64 32794
+ 5917 32791
+ 9997 32796
= 32797 9998
+ 5917 27305
+ 2406 5918
= 32799 32800
spec 30162 4003 30163
spec 32801 869 32802
refl 32795
law 32804
subst 32798 32794 32776 32803 32805
+ 32790 1
= 32807 32239
spec 22052 2812 22053
spec 32808 32788 32809
subst 32793 32795 32777 32806 32810
* 5 5462
* 274 5462
+ 32812 32813
* 17 13783
* 584 13783
+ 32815 32816
= 32817 1
+ 32787 32813
+ 32790 32816
= 32820 32807
= 32816 1
+ 4002 3055
+ 3867 5277
= 32824 1
+ 4003 3055
+ 2406 5277
= 32827 27305
refl 32826
law 32829
subst 32828 3055 869 20939 32830
+ 1 5277
= 32824 32832
refl 32823
law 32834
subst 32833 4002 4003 20983 32835
subst 32825 32826 32788 32831 32836
* 584 8
+ 3867 13336
= 32838 32839
spec 14518 1 14519
spec 32840 112 32841
subst 32822 32823 32788 32837 32842
refl 32819
law 32844
subst 32821 32813 32788 32843 32845
+ 1 32816
= 32817 32847
= 32815 1
+ 59 2812
+ 69 5917
= 32851 5919
refl 32850
law 32853
subst 32852 59 64 21185 32854
spec 72 112 21583
subst 32849 32850 32787 32855 32856
refl 32814
law 32858
subst 32848 32812 32787 32857 32859
subst 32818 32819 32789 32846 32860
* 32784 1
+ 70 13336
= 32862 32863
spec 14044 274 14045
spec 32864 5462 32865
subst 32786 32814 32789 32861 32866
subst 32786 32789 32777 32811 32867
* 32782 113
* 32784 5514
= 32870 32862
refl 32869
law 32872
subst 32871 113 5462 13878 32873
* 1 5514
= 32779 32875
spec 11003 5 11004
refl 32778
law 32878
subst 32876 547 32782 32877 32879
subst 32781 32869 32783 32874 32880
subst 32781 32783 32777 32868 32881
subst 32780 32778 32777 32882 32879
+ 4003 2812
+ 64 32884
+ 869 32885
+ 2406 5917
+ 9997 32887
+ 11379 32888
= 32889 1
+ 869 32884
+ 64 32891
+ 11379 32887
+ 9997 32893
= 32894 9998
= 32893 1
+ 869 2812
+ 4003 32897
+ 11379 5917
+ 2406 32899
= 32900 27305
+ 11379 1
+ 1 11379
= 32902 32903
spec 15 869 3159
spec 32904 2812 32905
refl 32898
law 32907
subst 32901 32897 32775 32906 32908
+ 11379 27305
+ 2406 32902
= 32910 32911
+ 14298 8
+ 14298 1
+ 5 32914
= 32913 32915
all 32916
spec 34 869 3159
spec 32917 4003 32918
spec 32912 2812 32919
subst 32896 32898 32776 32909 32920
refl 32892
law 32922
subst 32895 32891 32776 32921 32923
+ 11379 9998
+ 9997 32902
= 32925 32926
spec 32917 64 32918
spec 32927 32884 32928
subst 32890 32892 32777 32924 32929
* 547 1
+ 2812 32931
+ 869 32932
+ 11379 32768
= 32934 32902
= 32768 1
+ 64 4003
+ 2812 32937
+ 9997 2406
+ 5917 32939
= 32940 1
+ 2812 4003
+ 64 32942
+ 5917 2406
+ 9997 32944
= 32945 9998
spec 5920 4003 5921
refl 32943
law 32948
subst 32946 32942 32884 32947 32949
spec 32240 4003 32241
subst 32941 32943 32885 32950 32951
= 32768 5918
= 32767 1
* 32782 1
* 32784 5
= 32956 1
+ 59 4002
+ 69 3867
= 32959 1
+ 64 4002
+ 9997 3867
= 32962 9998
refl 32961
law 32964
subst 32963 4002 4003 20983 32965
= 32959 21597
refl 32958
law 32968
subst 32967 59 64 21185 32969
subst 32960 32961 32937 32966 32970
spec 32864 1 32865
subst 32957 32958 32937 32971 32972
= 32767 64
refl 32931
law 32975
subst 32974 547 32782 32877 32976
subst 32954 32955 32937 32973 32977
refl 32932
law 32979
subst 32953 32931 32937 32978 32980
subst 32936 32938 32885 32952 32981
refl 32933
law 32983
subst 32935 32932 32885 32982 32984
+ 1 32768
= 32769 32986
+ 3055 32932
refl 32988
law 32989
subst 32987 3055 869 20939 32990
subst 32774 32933 32886 32985 32991
subst 32774 32886 32777 32930 32992
subst 32774 32777 32778 32883 32993
subst 32771 113 17 32773 32994
subst 32761 547 127 32766 32995
mp 32757 32758 32996
intro 32997
mp 32754 3159 32998
intro 32999
gen 33000
mp 116 3159 33001
intro 33002
dne 33003
mp 32750 3159 33004
intro 33005
gen 33006
mp 131 3159 33007
intro 33008
dne 33009
intro 33010
intro 33011
gen 33012
gen 33013
gen 33014
gen 33015
mp 158 32746 33016
intro 33017
+ 1133 1
= 33019 133
imp 33020 89
all 33021
imp 33022 89
+ 3058 1
= 33024 1133
imp 33025 89
all 33026
imp 33027 89
+ 1133 8
= 33029 133
spec 33026 8 3159
+ 3058 18
= 33032 5462
+ 27231 1
= 33032 33034
= 33032 1
+ 5 5487
+ 1 33037
+ 547 113
+ 27231 5514
= 1 33040
= 33040 1
+ 32782 5462
+ 32784 13783
= 33044 1
+ 1 5487
+ 5 33046
spec 32 5487 27648
+ 274 5462
+ 5 33049
+ 584 13783
+ 17 33051
= 33052 25
= 33051 1
+ 1 1133
+ 5 3058
= 33056 8
spec 11003 112 11004
refl 33055
law 33059
subst 33057 1133 5487 33058 33060
spec 19721 1 19722
spec 5454 112 33062
subst 33054 33055 33046 33061 33063
refl 33050
law 33065
subst 33053 33049 33046 33064 33066
+ 32784 1
+ 17 1204
= 33068 33069
spec 14002 274 14003
spec 33070 5462 33071
subst 33045 33050 33047 33067 33072
subst 33045 33047 33038 33048 33073
+ 32782 113
+ 32784 5514
= 33076 33068
refl 33075
law 33078
subst 33077 113 5462 13878 33079
+ 1 5514
= 33040 33081
refl 33039
law 33083
subst 33082 547 32782 32877 33084
subst 33042 33075 33043 33080 33085
subst 33042 33043 33038 33074 33086
subst 33041 33039 33038 33087 33084
+ 5487 13
+ 127 584
+ 33090 12203
= 33091 1
+ 1 32782
+ 112 33093
+ 5 32784
+ 127 33095
= 33096 1
+ 112 32782
+ 1 33098
+ 127 32784
+ 5 33100
= 33101 8
+ 127 25
= 33103 32701
spec 27787 5 27788
spec 33104 274 33105
refl 33099
law 33107
subst 33102 33098 33037 33106 33108
spec 5497 32782 27795
subst 33097 33099 33038 33109 33110
+ 274 13
+ 112 33112
+ 584 12203
+ 127 33114
= 33115 128
= 33114 1
+ 1 547
+ 5 27231
= 33119 8
refl 33118
law 33121
subst 33120 547 32782 32877 33122
spec 5454 5 33062
subst 33117 33118 33093 33123 33124
refl 33113
law 33126
subst 33116 33112 33093 33125 33127
+ 33090 1
+ 127 1204
= 33129 33130
+ 547 1
= 33132 27784
all 33133
spec 23 112 3159
spec 33134 274 33135
spec 33131 13 33136
subst 33092 33113 33094 33128 33137
subst 33092 33094 33038 33111 33138
+ 5487 8
+ 33090 18
= 33141 33129
refl 33140
law 33143
subst 33142 8 13 27590 33144
+ 1 18
= 33032 33146
refl 33029
law 33148
subst 33147 1133 5487 33058 33149
subst 33036 33140 33089 33145 33150
subst 33036 33089 33038 33139 33151
subst 33036 33038 33039 33088 33152
subst 33035 113 17 32773 33153
subst 33033 547 127 32766 33154
mp 33030 33031 33155
intro 33156
mp 33028 3159 33157
intro 33158
gen 33159
mp 116 3159 33160
intro 33161
dne 33162
mp 33023 3159 33163
intro 33164
gen 33165
mp 131 3159 33166
intro 33167
dne 33168
intro 33169
intro 33170
gen 33171
gen 33172
gen 33173
gen 33174
mp 145 33018 33175
intro 33176
= 5495 17
spec 7871 8 3159
+ 274 18
= 33180 1
= 33180 13
= 1 7874
subst 33183 5514 112 3159 25152
subst 11190 112 5514 33184 11346
+ 1 13783
+ 7874 5
= 1 33187
= 33187 1
+ 25312 5
= 33190 1
+ 5 6094
spec 32 127 27648
+ 17 547
= 33194 25
spec 5443 1 5444
refl 5496
law 33197
subst 33195 128 6094 33196 33198
+ 25312 1
+ 17 2262
= 33200 33201
spec 14002 127 14003
spec 33202 1 33203
subst 33191 5496 33192 33199 33204
subst 33191 33192 33186 33193 33205
= 33187 13
spec 5443 5 5444
refl 5515
law 33209
subst 33207 5514 13783 33208 33210
subst 33189 13852 33186 33206 33211
subst 33188 5515 33186 33212 33210
+ 127 13
+ 274 12203
= 33215 1
+ 5 7874
= 33217 8
refl 33081
law 33219
subst 33218 5514 13783 33208 33220
spec 5455 1 5456
spec 27786 5 33222
subst 33216 33081 33186 33221 33223
= 33180 2262
refl 5495
law 33226
subst 33225 8 13 27590 33227
subst 33181 33214 33186 33224 33228
subst 33181 33186 5515 33213 33229
subst 33182 5514 112 33185 33230
subst 33181 113 17 32773 33231
mp 33178 33179 33232
intro 33233
mp 7873 3159 33234
intro 33235
gen 33236
mp 116 3159 33237
intro 33238
dne 33239
mp 6366 3159 33240
intro 33241
gen 33242
mp 116 3159 33243
intro 33244
dne 33245
intro 33246
intro 33247
gen 33248
gen 33249
gen 33250
mp 126 33177 33251
intro 33252
spec 106 0 3159
= 3793 1
subst 33255 5 1 3159 3797
mp 16489 33254 33256
intro 33257
intro 33258
gen 33259
gen 33260
mp 111 33253 33261
intro 33262
= 5923 193
spec 100 51 3159
= 1 6
subst 33266 193 231 29776 32517
subst 29764 231 193 33267 29762
mp 33264 33265 33268
intro 33269
gen 33270
mp 103 33263 33271
intro 33272
spec 95 1 3159
spec 3 1 3159
mp 3 33274 33275
intro 33276
gen 33277
mp 98 33273 33278
intro 33279
= 16481 1
spec 90 0 3159
mp 33281 33282 16495
intro 33283
gen 33284
mp 93 33280 33285
intro 33286
* 69 193
* 17 221
= 33288 33289
imp 84 33290
all 33291
* 5 16427
= 1100 33293
ind 84
* 69 0
= 33296 1
* 5 0
= 5816 70
= 1 33298
mul0 1
law 33301
refl 16427
law 33303
subst 33300 16427 0 33302 33304
refl 33298
law 33306
subst 33299 0 16427 33305 33307
= 1 5816
mul0 5
law 33310
subst 33309 33298 0 33311 33307
subst 4439 33298 33293 33308 33312
mul0 59
law 33314
subst 33297 0 33293 33313 33315
mp 33294 33295 33316
* 421 6
= 33318 1
+ 82 69
* 421 5
+ 33321 421
= 33322 1
+ 83 69
+ 30373 421
= 33325 1
+ 59 5
* 17 33327
+ 69 17
* 112 33329
= 33330 328
= 1 32126
mulS 5 1
law 33333
refl 221
law 33335
subst 33332 221 33327 33334 33336
refl 33328
law 33338
subst 33331 33327 221 33337 33339
= 1 33330
+ 69 1
* 112 33342
+ 30373 328
= 33343 33344
spec 13289 59 13290
spec 33345 5 33346
subst 33341 33328 33324 33347 33339
subst 33326 33328 33289 33340 33348
= 33322 29548
refl 33320
law 33351
subst 33350 82 83 3159 33352
subst 33323 33324 33289 33349 33353
mulS 69 1
law 33355
subst 33319 33320 33289 33354 33356
intro 33357
gen 33358
mp 33292 33317 33359
gen 33360
gen 33361
mp 87 33287 33362
intro 33363
* 7769 5
= 33365 1
* 1 18
* 5 7769
= 33368 1
+ 6091 64
+ 2812 9997
= 33371 1
+ 70 64
+ 148 9997
= 33374 5758
spec 66 1 3159
spec 65 5 33376
refl 33373
law 33378
subst 33375 64 59 33377 33379
= 33371 32198
spec 65 17 33376
refl 33370
law 33383
subst 33381 6091 70 33382 33384
subst 33372 33373 77 33380 33385
* 5 113
+ 2812 59
= 33387 33388
spec 73 17 13310
spec 33389 5 33390
subst 33369 33370 77 33386 33391
* 7769 1
* 1 7769
= 33393 33394
spec 66 18 3159
spec 33395 1 33396
subst 33366 33367 77 33392 33397
gen 33398
gen 33399
gen 33400
mp 81 33364 33401
intro 33402
* 17 32318
+ 69 220
= 33404 33405
imp 72 33406
all 33407
* 5 16481
+ 59 33298
= 33409 33410
ind 72
* 17 3791
= 33413 1
= 69 1
+ 59 0
+ 69 0
= 33417 33342
refl 33416
law 33419
subst 33418 0 33298 33312 33420
= 1 33417
add0 59
law 33423
subst 33422 33416 59 33424 33420
subst 33415 33416 33410 33421 33425
= 33413 70
refl 33409
law 33428
subst 33427 16481 1 16495 33429
subst 33414 59 33410 33426 33430
mp 33411 33412 33431
* 112 32333
= 33433 1
* 17 9
* 112 32331
= 33436 1
+ 68 17
* 112 18
+ 33439 112
= 33440 1
+ 71 17
+ 421 148
+ 33443 112
= 33444 1
+ 70 17
+ 69 33446
+ 148 112
+ 421 33448
= 33449 11080
mulS 17 1
law 33451
subst 32046 220 33446 33452 32048
refl 33447
law 33454
subst 33450 33446 220 33453 33455
+ 33443 1
+ 421 5758
= 33457 33458
+ 5050 5
+ 33460 1
+ 5050 8
= 33461 33462
all 33463
spec 23 69 3159
spec 33464 70 33465
spec 33459 17 33466
subst 33445 33447 33405 33456 33467
= 33440 5462
refl 33438
law 33470
subst 33469 68 71 3159 33471
subst 33441 33442 33405 33468 33472
mulS 17 8
law 33474
subst 33437 33438 33405 33473 33475
= 33433 328
refl 33404
law 33478
subst 33477 32318 9 32336 33479
subst 33434 33435 33405 33476 33480
intro 33481
gen 33482
mp 33408 33432 33483
gen 33484
gen 33485
mp 75 33403 33486
intro 33487
= 221 31223
imp 65 33489
all 33490
= 16427 48
ind 65
= 33298 1
subst 33494 0 48 14164 33302
mp 33492 33493 33495
= 32126 1
= 33329 1
+ 64 5
= 1 23977
spec 62 1 3159
spec 61 5 33501
refl 31223
law 33503
subst 33500 31223 33499 33502 33504
= 33329 42
refl 33327
law 33507
subst 33506 59 64 3159 33508
subst 33498 33499 31223 33505 33509
subst 33497 33327 31223 33510 33334
intro 33511
gen 33512
mp 33491 33496 33513
gen 33514
mp 67 33488 33515
intro 33516
* 6 193
+ 221 193
= 33518 33519
imp 61 33520
all 33521
+ 16427 0
= 31346 33523
ind 61
= 31350 1
+ 33298 0
= 1 33527
add0 16427
law 33529
refl 33523
law 33531
subst 33528 33523 16427 33530 33532
subst 4439 16427 33523 33533 33305
subst 33526 0 33523 33534 31354
mp 33524 33525 33535
* 168 6
= 33537 1
+ 909 168
= 33539 1
+ 60 6
+ 69 5
+ 33542 168
= 33543 1
+ 60 5
s 33545
+ 33542 17
s 33547
= 33548 1
+ 33327 1
s 33550
+ 33329 5
s 33552
= 33553 1
+ 33327 193
+ 33329 6
= 33556 32541
refl 33555
law 33558
subst 33557 33327 221 33337 33559
= 1 33556
addS 33327 1
law 33562
subst 33561 33555 33551 33563 33559
subst 33554 33555 33519 33560 33564
= 33548 193
+ 33542 1
+ 33342 5
= 33567 33568
+ 517 1
+ 11080 5
= 33570 33571
all 33572
spec 29 59 3159
spec 33573 1 33574
spec 33569 5 33575
refl 33546
law 33577
subst 33566 33545 33550 33576 33578
subst 33549 33551 33519 33565 33579
addS 60 5
law 33581
subst 33544 33546 33519 33580 33582
= 33539 32545
subst 33584 58 60 3159 31470
subst 33540 33541 33519 33583 33585
mulS 6 1
law 33587
subst 33538 31468 33519 33586 33588
intro 33589
gen 33590
mp 33522 33536 33591
gen 33592
mp 63 33517 33593
intro 33594
* 51 193
= 33596 193
imp 56 33597
all 33598
* 51 0
= 33600 0
ind 56
mul0 51
law 33603
mp 33601 33602 33604
* 51 6
= 33606 1
+ 55 51
+ 240 51
= 33609 1
+ 55 0
s 33611
+ 240 0
s 33613
= 33614 1
s 55
= 241 193
refl 33616
law 33618
subst 33617 55 1 3159 33619
= 33614 193
add0 55
law 33622
refl 33612
law 33624
subst 33621 33611 55 33623 33625
subst 33615 33616 193 33620 33626
addS 55 0
law 33628
subst 33610 33612 193 33627 33629
mulS 51 1
law 33631
subst 33607 33608 193 33630 33632
intro 33633
gen 33634
mp 33599 33605 33635
mp 57 33595 33636
intro 33637
= 2844 1
+ 16427 1
+ 33298 5
= 33641 1
= 33641 13
refl 33640
law 33644
subst 33643 16427 0 33302 33645
subst 33642 2 1 33275 33646
mulS 1 0
law 33648
subst 33639 33640 1 33647 33649
gen 33650
mp 54 33638 33651
intro 33652
* 0 193
= 33654 0
imp 49 33655
all 33656
* 0 0
= 33658 0
ind 49
mul0 0
law 33661
mp 33659 33660 33662
* 0 6
= 33664 1
+ 48 0
+ 14130 0
= 33667 1
add0 48
law 33669
subst 33668 48 0 3159 33670
mulS 0 1
law 33672
subst 33665 33666 0 33671 33673
intro 33674
gen 33675
mp 33657 33663 33676
mp 50 33653 33677
intro 33678
= 113 25
imp 33680 11674
= 128 8
imp 33682 32059
all 33683
spec 40 17 3159
spec 33684 5 33685
spec 33681 1 33686
= 135 1
= 32598 1
subst 33689 13 8 12218 3159
subst 33688 42 8 33690 32634
mp 36 33687 33691
intro 33692
gen 33693
gen 33694
gen 33695
mp 47 33679 33696
intro 33697
+ 17 193
= 33699 32318
imp 33700 37
imp 38 33701
all 33702
= 3791 16481
imp 33704 104
ind 38
subst 33255 16481 1 16495 3159
subst 5815 3791 1 33707 32557
intro 33708
mp 33705 33706 33709
= 32593 9
inj 25 8
law 33712
+ 112 6
= 33714 1
subst 33715 32318 9 32336 3159
= 1 33714
addS 17 1
law 33718
refl 33699
law 33720
subst 33717 33699 32593 33719 33721
subst 32596 33699 9 33716 33722
mp 33711 33713 33723
mp 36 3159 33724
intro 33725
intro 33726
gen 33727
mp 33703 33710 33728
gen 33729
gen 33730
mp 41 33698 33731
intro 33732
+ 112 18
= 33734 1
+ 7769 5
= 33736 1
+ 12203 1
+ 13992 1
= 33739 28041
spec 14002 17 14003
spec 33740 1 33741
= 33736 13
refl 19
law 33744
subst 33743 18 12203 14057 33745
subst 33737 33738 31 33742 33746
= 1 33736
= 7770 28040
spec 5517 5 5518
spec 33749 1 33750
subst 33748 19 20 33751 33745
subst 33735 19 31 33747 33752
gen 33753
gen 33754
gen 33755
mp 35 33733 33756
intro 33757
+ 17 13
+ 135 17
= 1 33760
spec 5517 1 5518
spec 14001 5 33762
refl 26
law 33764
subst 33761 26 33759 33763 33765
= 33734 113
refl 20
law 33768
subst 33767 8 13 27590 33769
subst 33735 33759 26 33766 33770
subst 33737 20 26 33771 33751
gen 33772
gen 33773
gen 33774
mp 30 33758 33775
intro 33776
+ 18 193
+ 17 32318
= 33778 33779
imp 21 33780
all 33781
+ 8 0
+ 5 16481
= 33783 33784
ind 21
+ 18 0
= 33787 1
= 18 25
= 1 3791
refl 16481
law 33791
subst 33790 16481 1 16495 33792
subst 33789 1 16481 33793 7816
add0 8
law 33795
subst 33788 8 33784 33794 33796
mp 33785 33786 33797
+ 7769 6
= 33799 1
s 19
s 33736
= 33802 1
s 20
s 33734
= 33805 1
+ 17 9
+ 112 32331
= 33808 113
refl 33807
law 33810
subst 33809 9 32318 32339 33811
= 1 33808
addS 17 8
law 33814
subst 33813 33807 33804 33815 33811
subst 33806 33807 33779 33812 33816
= 33802 193
refl 33801
law 33819
subst 33818 19 20 3159 33820
subst 33803 33804 33779 33817 33821
addS 18 1
law 33823
subst 33800 33801 33779 33822 33824
intro 33825
gen 33826
mp 33782 33798 33827
gen 33828
gen 33829
mp 24 33777 33830
intro 33831
= 32318 29729
imp 14 33833
all 33834
= 16481 2
ind 14
= 1 23021
refl 2
law 33839
subst 33838 2 1 33275 33840
subst 16489 1 2 33841 16495
mp 33836 33837 33842
s 13
= 1 29732
spec 11 1 3159
spec 10 5 33846
subst 33845 29729 33844 33847 29778
= 32331 193
refl 9
law 33850
subst 33849 8 13 3159 33851
subst 32332 33844 29729 33848 33852
subst 32553 9 29729 33853 32336
intro 33854
gen 33855
mp 33835 33843 33856
gen 33857
mp 16 33832 33858
intro 33859
+ 6 193
s 32318
= 33861 33862
imp 10 33863
all 33864
+ 193 0
= 33866 29765
ind 10
+ 6 0
= 33869 1
subst 32495 1 16481 33793 32517
add0 193
law 33872
subst 33870 193 29765 33871 33873
mp 33867 33868 33874
+ 168 6
= 33876 1
s 7
s 29735
= 33879 1
s 9
s 32331
= 33882 193
refl 33881
law 33884
subst 33883 9 32318 32339 33885
= 33879 193
refl 33878
law 33888
subst 33887 7 9 3159 33889
subst 33880 33881 33862 33886 33890
addS 6 1
law 33892
subst 33877 33878 33862 33891 33893
intro 33894
gen 33895
mp 33865 33875 33896
gen 33897
mp 12 33860 33898
intro 33899
+ 0 193
= 33901 193
imp 3 33902
all 33903
+ 0 0
= 33905 0
ind 3
mp 33906 33907 18564
+ 0 6
= 33909 1
s 2
s 23021
= 33912 193
refl 33911
law 33914
subst 33913 2 1 3159 33915
addS 0 1
law 33917
subst 33910 33911 193 33916 33918
intro 33919
gen 33920
mp 33904 33908 33921
mp 4 33900 33922"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))) :=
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
