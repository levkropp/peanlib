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
* 84 2
= 85 6
imp 86 10
all 87
imp 88 10
imp 89 10
+ 84 2
= 91 6
imp 92 10
all 93
imp 94 10
s 84
= 32 96
imp 97 10
all 98
imp 99 10
* 6 2
= 101 14
imp 102 10
all 103
imp 104 10
imp 105 10
imp 100 106
imp 95 107
all 108
imp 90 109
all 110
= 91 84
imp 112 10
all 113
imp 114 10
= 32 84
imp 116 10
all 117
imp 118 10
imp 119 106
imp 95 120
all 121
imp 122 10
imp 89 123
imp 124 10
imp 125 10
imp 115 126
imp 127 10
imp 89 128
all 129
* 84 14
+ 131 83
= 32 132
imp 133 10
all 134
imp 135 10
= 101 0
imp 137 10
all 138
imp 139 10
imp 140 10
imp 136 141
imp 95 142
all 143
* 84 6
+ 145 83
* 146 2
= 147 14
imp 148 10
all 149
imp 150 10
imp 151 10
= 85 14
imp 153 10
all 154
imp 155 10
imp 156 10
s 132
s 158
= 32 159
imp 160 10
all 161
imp 162 10
imp 163 141
imp 95 164
all 165
imp 157 166
imp 152 167
imp 144 168
all 169
all 170
= 91 14
imp 172 10
all 173
imp 174 10
* 6 6
= 25 176
imp 177 10
all 178
imp 179 10
= 32 14
imp 181 10
all 182
imp 183 10
imp 184 141
imp 95 185
all 186
* 14 2
= 188 14
imp 189 10
all 190
imp 191 10
= 32 0
imp 193 10
all 194
imp 195 10
imp 196 141
imp 95 197
all 198
imp 199 10
imp 192 200
imp 201 10
imp 202 10
imp 175 203
imp 204 10
imp 187 205
imp 180 206
imp 95 207
imp 175 208
all 209
all 210
imp 187 10
imp 105 212
imp 213 10
imp 214 10
imp 95 215
imp 216 10
= 2 83
imp 218 10
= 2 6
imp 219 220
imp 105 221
all 222
imp 223 10
imp 95 224
imp 225 10
imp 217 226
all 227
all 228
imp 229 10
imp 211 230
imp 231 10
imp 232 10
imp 171 233
imp 234 10
imp 235 10
imp 130 236
imp 237 10
imp 238 10
imp 111 239
imp 240 10
v n5
= 91 242
imp 243 10
all 244
imp 245 10
= 101 26
imp 247 10
all 248
imp 249 10
= 2 242
imp 219 251
imp 250 252
all 253
imp 254 10
imp 246 255
imp 256 10
= 0 82
imp 258 10
* 83 6
s 260
= 91 261
imp 262 10
all 263
imp 264 10
* 2 261
+ 266 83
= 14 267
imp 268 10
all 269
imp 270 10
imp 271 10
imp 265 272
imp 273 10
= 25 40
imp 275 10
all 276
imp 277 10
v n9
* 6 279
s 280
+ 281 2
s 24
* 283 0
s 284
= 282 285
imp 286 10
all 287
imp 288 10
* 2 285
+ 290 280
= 4 291
imp 292 10
all 293
imp 294 10
imp 295 10
imp 289 296
imp 297 10
imp 64 298
imp 278 299
all 300
all 301
s 242
+ 303 2
s 26
* 305 6
s 306
= 304 307
imp 308 10
all 309
imp 310 10
* 2 307
+ 312 242
= 14 313
imp 314 10
all 315
imp 316 10
imp 317 10
imp 311 318
imp 319 10
imp 320 10
imp 302 321
imp 322 10
imp 323 10
imp 274 324
imp 325 10
imp 326 10
all 327
imp 328 10
imp 329 10
all 330
imp 331 10
+ 83 2
= 333 14
imp 334 10
all 335
imp 336 10
= 25 242
imp 338 10
all 339
imp 340 10
= 304 14
imp 342 10
all 343
imp 344 10
= 2 82
imp 345 346
+ 14 2
= 348 242
imp 349 10
all 350
imp 351 10
+ 242 0
= 353 40
v n13
= 25 355
imp 356 10
all 357
imp 358 10
* 24 6
s 360
+ 361 2
= 362 285
imp 363 10
all 364
imp 365 10
+ 290 360
= 4 367
imp 368 10
all 369
imp 370 10
imp 371 10
imp 366 372
imp 373 10
imp 64 374
imp 359 375
all 376
all 377
v n11
s 379
* 380 6
s 381
= 304 382
imp 383 10
all 384
imp 385 10
* 2 382
+ 387 242
= 14 388
imp 389 10
all 390
imp 391 10
imp 392 10
imp 386 393
imp 394 10
imp 395 10
imp 378 396
imp 397 10
imp 398 10
imp 274 399
imp 400 10
imp 401 10
all 402
imp 403 10
imp 404 10
all 405
imp 406 10
v n10
= 25 408
imp 409 10
all 410
imp 411 10
imp 412 375
all 413
all 414
+ 5 2
s 40
* 417 6
s 418
= 416 419
imp 420 10
all 421
imp 422 10
* 2 419
+ 424 4
= 14 425
imp 426 10
all 427
imp 428 10
imp 429 10
imp 423 430
imp 431 10
imp 432 10
imp 415 433
imp 434 10
imp 435 10
imp 274 436
imp 437 10
imp 438 10
all 439
imp 440 10
imp 441 10
all 442
imp 443 10
imp 278 375
all 445
all 446
= 3 307
imp 448 10
all 449
imp 450 10
+ 312 0
= 14 452
imp 453 10
all 454
imp 455 10
imp 456 10
imp 451 457
imp 458 10
imp 459 10
imp 447 460
imp 461 10
imp 462 10
imp 274 463
imp 464 10
imp 465 10
all 466
imp 467 10
imp 468 10
all 469
imp 470 10
* 101 4
= 472 14
imp 473 10
imp 471 474
imp 475 10
imp 476 10
imp 444 477
imp 478 10
imp 479 10
imp 407 480
imp 481 10
imp 482 10
imp 354 483
imp 484 10
imp 485 10
all 486
imp 487 10
imp 488 10
all 489
imp 490 10
imp 491 10
all 492
imp 493 10
imp 494 10
all 495
imp 496 10
imp 352 497
imp 498 10
imp 347 499
imp 500 10
* 4 2
= 502 6
imp 503 10
all 504
imp 505 10
imp 501 506
imp 341 507
imp 337 508
all 509
all 510
+ 305 2
= 512 14
imp 513 10
all 514
imp 515 10
imp 516 346
= 348 26
imp 518 10
all 519
imp 520 10
= 353 279
v n14
= 25 523
imp 524 10
all 525
imp 526 10
imp 527 375
all 528
all 529
v n12
s 531
* 532 6
s 533
= 304 534
imp 535 10
all 536
imp 537 10
* 2 534
+ 539 242
= 14 540
imp 541 10
all 542
imp 543 10
imp 544 10
imp 538 545
imp 546 10
imp 547 10
imp 530 548
imp 549 10
imp 550 10
imp 274 551
imp 552 10
imp 553 10
all 554
imp 555 10
imp 556 10
all 557
imp 558 10
imp 559 480
imp 560 10
imp 561 10
imp 522 562
imp 563 10
imp 564 10
all 565
imp 566 10
imp 567 10
all 568
imp 569 10
imp 570 10
all 571
imp 572 10
imp 573 10
all 574
imp 575 10
imp 521 576
imp 577 10
imp 517 578
imp 579 10
* 0 2
= 581 6
imp 582 10
all 583
imp 584 10
imp 580 585
imp 30 586
imp 337 587
all 588
all 589
imp 590 140
all 591
imp 592 10
imp 511 593
imp 594 10
= 14 83
imp 596 218
imp 596 10
= 101 4
imp 599 10
all 600
imp 601 10
imp 602 10
imp 184 603
imp 95 604
all 605
imp 606 10
imp 140 607
imp 608 10
imp 609 10
imp 95 610
imp 611 10
imp 598 612
imp 613 10
imp 597 614
imp 615 10
* 176 2
= 617 14
imp 618 10
all 619
imp 620 10
imp 621 10
= 6 2
imp 623 10
imp 622 624
imp 625 10
imp 626 10
imp 105 627
imp 628 10
imp 616 629
imp 595 630
imp 332 631
imp 259 632
imp 257 633
all 634
all 635
all 636
all 637
all 638
imp 639 10
imp 241 640
imp 641 10
imp 642 10
imp 81 643
imp 644 10"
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
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
s 51
* 747 1
= 748 5
imp 749 89
all 750
imp 751 89
imp 752 89
+ 747 1
= 754 5
imp 755 89
all 756
imp 757 89
s 747
= 7 759
imp 760 89
all 761
imp 762 89
imp 298 89
imp 763 764
imp 758 765
all 766
imp 753 767
all 768
= 754 747
imp 770 89
all 771
imp 772 89
= 7 747
imp 774 89
all 775
imp 776 89
imp 777 764
imp 758 778
all 779
imp 780 89
imp 752 781
imp 782 89
imp 783 89
imp 773 784
imp 785 89
imp 752 786
all 787
= 70 5
imp 789 89
all 790
imp 791 89
= 268 5
imp 793 89
all 794
imp 795 89
imp 792 796
imp 272 797
all 798
all 799
all 800
imp 201 89
imp 802 219
all 803
all 804
* 747 17
+ 806 51
= 7 807
imp 808 89
all 809
imp 810 89
imp 446 89
imp 811 812
imp 758 813
all 814
* 747 5
+ 816 51
* 817 1
= 818 17
imp 819 89
all 820
imp 821 89
imp 822 89
= 748 17
imp 824 89
all 825
imp 826 89
imp 827 89
s 807
s 829
= 7 830
imp 831 89
all 832
imp 833 89
imp 834 812
imp 758 835
all 836
imp 828 837
imp 823 838
imp 815 839
all 840
all 841
= 5 51
imp 843 89
= 1 51
imp 845 89
= 1 5
imp 846 847
imp 298 848
all 849
imp 850 89
imp 758 851
imp 852 89
imp 853 89
imp 202 854
imp 844 855
imp 792 856
all 857
all 858
= 754 17
imp 860 89
all 861
imp 862 89
imp 201 854
imp 863 864
imp 792 865
all 866
all 867
* 0 0
+ 869 1
= 870 0
imp 871 89
all 872
imp 873 89
* 51 51
= 246 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 874 880
imp 881 89
s 369
+ 883 1
* 6 6
= 884 885
imp 886 89
all 887
imp 888 89
all 889
+ 369 1
= 891 369
imp 892 89
all 893
imp 894 89
imp 889 89
imp 895 896
imp 897 89
all 898
= 891 17
imp 900 89
all 901
imp 902 89
= 184 885
imp 904 89
all 905
imp 906 89
imp 907 89
imp 903 908
imp 909 89
= 891 313
imp 911 89
all 912
imp 913 89
s 313
+ 915 1
= 916 885
imp 917 89
all 918
imp 919 89
imp 920 89
imp 914 921
imp 922 89
imp 923 89
all 924
imp 925 89
imp 910 926
all 927
all 928
imp 910 89
all 930
imp 931 89
all 932
= 592 127
imp 934 89
all 935
imp 936 89
s 161
+ 938 1
= 939 163
imp 940 89
all 941
imp 942 89
imp 123 943
imp 255 944
imp 937 945
all 946
all 947
all 948
all 949
= 7 369
imp 951 89
all 952
imp 953 89
imp 758 954
all 955
imp 910 409
imp 863 957
all 958
all 959
all 957
imp 758 961
all 962
imp 847 89
imp 964 89
imp 846 965
imp 966 89
imp 967 89
imp 298 968
imp 969 89
imp 970 89
all 971
imp 972 89
imp 854 973
imp 758 974
all 975
= 48 5
imp 977 89
all 978
imp 979 89
imp 980 206
all 981
= 5 0
imp 983 89
imp 207 984
imp 792 985
all 986
all 987
imp 207 123
imp 792 989
all 990
all 991
imp 409 89
imp 758 993
imp 994 89
imp 995 89
imp 298 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 854 1001
imp 758 1002
all 1003
* 17 17
+ 1005 1
= 1006 127
imp 1007 89
all 1008
imp 1009 89
= 891 127
imp 1011 89
all 1012
imp 1013 89
= 695 885
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 1014 1019
imp 1020 89
imp 1021 123
imp 1010 1022
all 1023
all 1024
all 1025
all 1022
imp 1027 764
imp 758 1028
all 1029
imp 1030 89
imp 758 1031
imp 1032 89
imp 853 1033
imp 1033 853
imp 1035 89
imp 1034 1036
imp 1037 89
all 1038
imp 219 812
imp 758 1040
all 1041
= 1 17
imp 846 1043
imp 446 1044
all 1045
imp 1046 89
imp 863 1047
imp 1048 89
imp 1042 1049
imp 907 1050
imp 863 1051
all 1052
all 1053
= 184 369
imp 1055 89
all 1056
imp 1057 89
imp 409 812
imp 758 1059
all 1060
imp 1061 1049
imp 1058 1062
imp 758 1063
imp 863 1064
all 1065
all 1066
= 70 17
imp 1068 89
all 1069
imp 1070 89
imp 453 812
imp 758 1072
all 1073
imp 1074 89
imp 1071 1075
imp 1076 89
imp 1077 89
imp 863 1078
imp 1079 89
imp 1061 1080
imp 1058 1081
imp 758 1082
imp 863 1083
all 1084
all 1085
imp 409 764
imp 758 1087
all 1088
imp 1089 89
imp 758 1090
imp 1091 89
imp 853 1092
imp 1092 853
imp 1094 89
imp 1093 1095
imp 1096 89
all 1097
imp 1061 89
imp 298 1099
imp 1100 89
imp 1101 89
imp 758 1102
imp 1103 89
imp 1104 853
all 1105
all 1106
imp 1107 89
imp 1086 1108
imp 1109 89
imp 1110 89
imp 842 1111
imp 1112 89
imp 1113 89
imp 788 1114
imp 1115 89
imp 1116 89
imp 769 1117
imp 1118 89
* 51 5
s 1120
= 754 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 51
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
= 184 0
imp 1135 89
all 1136
imp 1137 89
* 5 542
s 1139
+ 1140 1
s 183
* 1142 127
s 1143
= 1141 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 1139
= 142 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 355 1157
imp 1138 1158
all 1159
all 1160
= 695 1121
imp 1162 89
all 1163
imp 1164 89
+ 1126 127
= 17 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1165 1171
imp 1172 89
imp 1173 89
imp 1161 1174
imp 1175 89
imp 1176 89
imp 1134 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 845
all 1186
all 1187
s 542
= 184 1189
imp 1190 89
all 1191
imp 1192 89
* 5 549
s 1194
+ 1195 1
= 1196 1144
imp 1197 89
all 1198
imp 1199 89
+ 1149 1194
= 142 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1200 1206
imp 1207 89
imp 355 1208
imp 1193 1209
all 1210
all 1211
s 591
* 1213 5
s 1214
= 695 1215
imp 1216 89
all 1217
imp 1218 89
* 1 1215
+ 1220 127
= 17 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
imp 1219 1226
imp 1227 89
imp 1228 89
imp 1212 1229
imp 1230 89
imp 1231 89
imp 1134 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
= 184 549
imp 1241 89
all 1242
imp 1243 89
* 5 720
s 1245
+ 1246 1
= 1247 1144
imp 1248 89
all 1249
imp 1250 89
+ 1149 1245
= 142 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1251 1257
imp 1258 89
imp 355 1259
imp 1244 1260
all 1261
all 1262
* 593 5
s 1264
= 695 1265
imp 1266 89
all 1267
imp 1268 89
* 1 1265
+ 1270 127
= 17 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1269 1276
imp 1277 89
imp 1278 89
imp 1263 1279
imp 1280 89
imp 1281 89
imp 1134 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
* 1 127
= 5 1291
imp 1292 89
imp 1290 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1240 1298
all 1299
all 1300
all 1301
imp 713 1209
all 1303
all 1304
imp 709 89
imp 1305 1306
imp 1307 89
imp 1308 89
imp 1134 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 259
all 1318
all 1319
imp 259 1320
all 1321
* 5 394
s 1323
+ 1324 1
= 1325 1144
imp 1326 89
all 1327
imp 1328 89
+ 1149 1323
= 142 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 355 1337
imp 1138 1338
all 1339
all 1340
imp 1134 89
imp 1341 1342
imp 1343 89
imp 1344 89
imp 1134 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
all 1353
* 183 720
s 1355
= 7 1356
imp 1357 89
all 1358
imp 1359 89
v n9
* 1 1356
+ 1362 5
= 1361 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1360 1368
imp 1369 89
imp 1370 558
imp 541 1371
all 1372
all 1373
= 184 127
imp 1375 89
all 1376
imp 1377 89
= 394 673
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
imp 671 1383
imp 1384 89
imp 1385 558
imp 1378 1386
imp 1374 1387
all 1388
all 1389
all 1390
all 1391
all 1392
all 1393
all 1394
* 127 394
s 1396
+ 1397 1
= 1398 1215
imp 1399 89
all 1400
imp 1401 89
+ 1220 1396
= 17 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
imp 1402 1408
imp 1409 89
imp 1410 89
imp 1212 1411
imp 1412 89
imp 1413 89
imp 1134 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1317 1422
all 1423
all 1424
all 1425
imp 1317 89
all 1427
imp 1428 89
all 1429
all 1430
= 592 1265
imp 1432 89
all 1433
imp 1434 89
+ 1270 142
= 17 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1435 1441
imp 1442 89
imp 1443 89
imp 1263 1444
imp 1445 89
imp 1446 89
imp 1134 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1290 119
imp 1455 1456
all 1457
all 1458
all 1459
all 1460
* 5 1361
s 1462
+ 1463 1
= 1464 1144
imp 1465 89
all 1466
imp 1467 89
+ 1149 1462
= 142 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 1468 1474
imp 1475 89
imp 355 1476
imp 713 1477
all 1478
all 1479
imp 1480 1306
imp 1481 89
imp 1482 89
imp 1134 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
+ 720 542
= 184 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 1477
all 1497
all 1498
* 394 127
s 1500
+ 1501 1
+ 542 142
s 1503
* 1504 5
s 1505
= 1502 1506
imp 1507 89
all 1508
imp 1509 89
* 1 1506
+ 1511 1500
= 17 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1510 1517
imp 1518 89
imp 1519 89
imp 1499 1520
imp 1521 89
imp 1522 89
imp 1134 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1491 1531
all 1532
all 1533
imp 1317 1534
all 1535
all 1536
all 1537
= 184 720
imp 1539 89
all 1540
imp 1541 89
imp 1542 1477
all 1543
all 1544
* 1189 5
s 1546
= 592 1547
imp 1548 89
all 1549
imp 1550 89
* 1 1547
+ 1552 142
= 17 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1551 1558
imp 1559 89
imp 1560 89
imp 1545 1561
imp 1562 89
imp 1563 89
imp 1134 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1244 1477
all 1573
all 1574
imp 1575 1279
imp 1576 89
imp 1577 89
imp 1134 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 792
imp 1572 1587
imp 147 1588
all 1589
all 1590
all 1591
all 1592
all 1593
= 246 394
imp 1595 89
all 1596
imp 1597 89
imp 1586 123
imp 1572 1599
imp 147 1600
imp 1598 1601
all 1602
all 1603
all 1604
all 1605
all 1606
= 754 394
imp 1608 89
all 1609
imp 1610 89
imp 1586 201
imp 1572 1612
imp 937 1613
imp 1611 1614
all 1615
all 1616
all 1617
all 1618
all 1619
imp 298 119
imp 792 1621
all 1622
all 1623
= 59 51
imp 1625 89
all 1626
imp 1627 89
imp 1628 845
all 1629
imp 1628 89
imp 853 1631
all 1632
* 183 5
s 1634
+ 1635 1
= 1636 1144
imp 1637 89
all 1638
imp 1639 89
+ 1149 1634
= 142 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1640 1646
imp 1647 89
imp 355 1648
imp 1138 1649
all 1650
all 1651
imp 1652 1342
imp 1653 89
imp 1654 89
imp 1134 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 713 1649
all 1664
all 1665
imp 1666 1306
imp 1667 89
imp 1668 89
imp 1134 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1193 1649
all 1678
all 1679
* 591 127
s 1681
+ 1682 1
= 1683 1215
imp 1684 89
all 1685
imp 1686 89
+ 1220 1681
= 17 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1687 1693
imp 1694 89
imp 1695 89
imp 1680 1696
imp 1697 89
imp 1698 89
imp 1134 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1677 1707
all 1708
all 1709
imp 1677 89
all 1711
imp 1712 89
all 1713
imp 1652 1174
imp 1715 89
imp 1716 89
imp 1134 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 845
all 1726
imp 1680 1229
imp 1728 89
imp 1729 89
imp 1134 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1244 1649
all 1739
all 1740
imp 1741 1279
imp 1742 89
imp 1743 89
imp 1134 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
* 183 1
= 5 1753
imp 1754 89
imp 1752 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1738 1760
all 1761
all 1762
imp 1677 259
all 1764
all 1765
imp 1741 1444
imp 1767 89
imp 1768 89
imp 1134 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1752 119
imp 1777 1778
all 1779
all 1780
all 1781
s 549
+ 1783 1
= 1784 542
imp 1785 89
all 1786
imp 1787 89
= 142 0
imp 1788 1789
+ 542 1
= 1791 549
imp 1792 89
all 1793
imp 1794 89
+ 1361 127
v n10
= 1796 1797
v n15
= 184 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 1649
all 1804
all 1805
+ 593 1
v n13
s 1808
* 1809 5
s 1810
= 1807 1811
imp 1812 89
all 1813
imp 1814 89
* 1 1811
+ 1816 394
= 17 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1815 1822
imp 1823 89
imp 1824 89
imp 1806 1825
imp 1826 89
imp 1827 89
imp 1134 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
v n14
= 184 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 1649
all 1842
all 1843
v n12
s 1845
* 1846 5
s 1847
= 592 1848
imp 1849 89
all 1850
imp 1851 89
* 1 1848
+ 1853 142
= 17 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1852 1859
imp 1860 89
imp 1861 89
imp 1844 1862
imp 1863 89
imp 1864 89
imp 1134 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1542 1649
all 1874
all 1875
= 695 1547
imp 1877 89
all 1878
imp 1879 89
+ 1552 127
= 17 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1880 1886
imp 1887 89
imp 1888 89
imp 1876 1889
imp 1890 89
imp 1891 89
imp 1134 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
* 59 720
= 1901 17
imp 1902 89
imp 1900 1903
imp 1904 89
imp 1905 89
imp 1873 1906
imp 1907 89
imp 1908 89
imp 1836 1909
imp 1910 89
imp 1911 89
imp 1798 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1795 1926
imp 1927 89
imp 1790 1928
imp 1929 89
+ 394 127
= 1931 542
v n11
= 184 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 1649
all 1938
all 1939
s 1361
* 1941 5
s 1942
= 1807 1943
imp 1944 89
all 1945
imp 1946 89
* 1 1943
+ 1948 394
= 17 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1947 1954
imp 1955 89
imp 1956 89
imp 1940 1957
imp 1958 89
imp 1959 89
imp 1134 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
= 184 1797
imp 1969 89
all 1970
imp 1971 89
imp 1972 1649
all 1973
all 1974
s 720
* 1976 5
s 1977
= 592 1978
imp 1979 89
all 1980
imp 1981 89
* 1 1978
+ 1983 142
= 17 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1982 1989
imp 1990 89
imp 1991 89
imp 1975 1992
imp 1993 89
imp 1994 89
imp 1134 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
* 59 142
= 2004 17
imp 1900 2005
imp 2003 2006
imp 1968 2007
imp 1932 2008
imp 1930 2009
all 2010
all 2011
all 2012
all 2013
all 2014
all 2015
all 2016
= 695 17
imp 2018 89
all 2019
imp 2020 89
imp 2021 206
imp 2005 89
imp 1900 2023
imp 2024 89
imp 2025 89
imp 2003 2026
imp 2027 89
imp 2028 89
imp 1968 2029
imp 2030 89
imp 2031 89
imp 1932 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 405 2046
imp 2047 89
imp 2022 2048
imp 2049 89
imp 2050 206
imp 2021 2051
all 2052
all 2053
all 2054
imp 937 983
= 128 142
imp 2057 89
all 2058
imp 2059 89
+ 542 127
= 2061 549
= 184 1845
imp 2063 89
all 2064
imp 2065 89
imp 2066 1649
all 2067
all 2068
s 1797
* 2070 5
s 2071
= 1807 2072
imp 2073 89
all 2074
imp 2075 89
* 1 2072
+ 2077 394
= 17 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2076 2083
imp 2084 89
imp 2085 89
imp 2069 2086
imp 2087 89
imp 2088 89
imp 1134 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
= 592 1943
imp 2098 89
all 2099
imp 2100 89
+ 1948 142
= 17 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2101 2107
imp 2108 89
imp 2109 89
imp 1940 2110
imp 2111 89
imp 2112 89
imp 1134 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
* 59 394
= 2122 17
imp 2123 89
imp 1900 2124
imp 2125 89
imp 2126 89
imp 2121 2127
imp 2128 89
imp 2129 89
imp 2097 2130
imp 2131 89
imp 2132 89
imp 2062 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2060 2147
imp 2148 89
imp 2056 2149
imp 2150 89
imp 937 206
imp 2121 2026
imp 2153 89
imp 2154 89
imp 2097 2155
imp 2156 89
imp 2157 89
imp 2062 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2060 2172
imp 2173 89
imp 2152 2174
imp 2175 89
imp 2176 119
imp 2151 2177
all 2178
all 2179
all 2180
all 2181
imp 2005 1930
imp 1900 2183
imp 2003 2184
imp 1968 2185
imp 1932 2186
all 2187
all 2188
all 2189
all 2190
all 2191
all 2192
all 2193
= 7 0
imp 2195 89
all 2196
imp 2197 89
= 51 0
imp 2198 2199
+ 0 127
= 2201 142
= 184 1361
imp 2203 89
all 2204
imp 2205 89
imp 2206 1649
all 2207
all 2208
* 1783 5
s 2210
= 1807 2211
imp 2212 89
all 2213
imp 2214 89
* 1 2211
+ 2216 394
= 17 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2215 2222
imp 2223 89
imp 2224 89
imp 2209 2225
imp 2226 89
imp 2227 89
imp 1134 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
= 592 1121
imp 2237 89
all 2238
imp 2239 89
+ 1126 142
= 17 2241
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 2240 2246
imp 2247 89
imp 2248 89
imp 1652 2249
imp 2250 89
imp 2251 89
imp 1134 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
* 59 51
= 2261 17
imp 2262 89
imp 1900 2263
imp 2264 89
imp 2265 89
imp 2260 2266
imp 2267 89
imp 2268 89
imp 2236 2269
imp 2270 89
imp 2271 89
imp 2202 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 112 2286
imp 2287 89
imp 2200 2288
imp 2289 89
all 2290
imp 195 2199
+ 142 127
= 2293 142
= 592 2211
imp 2295 89
all 2296
imp 2297 89
+ 2216 142
= 17 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2298 2304
imp 2305 89
imp 2306 89
imp 2209 2307
imp 2308 89
imp 2309 89
imp 1134 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 2266
imp 2319 89
imp 2320 89
imp 2236 2321
imp 2322 89
imp 2323 89
imp 2294 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 107 2338
imp 2339 89
imp 2292 2340
imp 2341 89
all 2342
= 143 51
imp 2344 89
all 2345
imp 2346 89
imp 2347 983
= 17 0
imp 2349 983
= 64 127
imp 2351 89
imp 1586 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
= 754 142
imp 2358 89
all 2359
imp 2360 89
imp 2349 89
* 142 1
= 2363 5
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
imp 2362 2368
imp 2361 2369
imp 2370 89
imp 2357 2371
imp 2372 89
imp 2373 89
imp 2350 2374
imp 2375 89
imp 2376 89
imp 2348 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
all 2385
all 2386
= 128 51
imp 2388 89
all 2389
imp 2390 89
imp 2391 983
= 127 0
imp 2393 983
= 64 142
imp 2395 89
imp 1290 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
= 754 127
imp 2402 89
all 2403
imp 2404 89
imp 2393 89
imp 796 89
imp 2406 2407
imp 2405 2408
imp 2409 89
imp 2401 2410
imp 2411 89
imp 2412 89
imp 2394 2413
imp 2414 89
imp 2415 89
imp 2392 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 1049 2421
imp 1049 89
imp 2423 206
imp 2424 89
imp 2422 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
all 2430
all 2431
* 378 1
= 2433 163
imp 2434 89
all 2435
imp 2436 89
imp 2437 792
imp 2362 2438
all 2439
all 2440
all 2441
* 5 1797
s 2443
+ 2444 1
= 2445 1144
imp 2446 89
all 2447
imp 2448 89
+ 1149 2443
= 142 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2449 2455
imp 2456 89
imp 355 2457
imp 1244 2458
all 2459
all 2460
imp 2461 1279
imp 2462 89
imp 2463 89
imp 1134 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 2351
all 2473
* 394 1
= 2475 5
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 2206 2458
all 2481
all 2482
= 695 2211
imp 2484 89
all 2485
imp 2486 89
+ 2216 127
= 17 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2487 2493
imp 2494 89
imp 2495 89
imp 2483 2496
imp 2497 89
imp 2498 89
imp 1134 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 527
all 2508
= 143 17
imp 2510 89
all 2511
imp 2512 89
imp 2509 2513
imp 2513 2509
imp 2515 89
imp 2514 2516
imp 2517 89
imp 2480 2518
imp 2474 2519
imp 2362 2520
imp 1611 2521
all 2522
all 2523
all 2524
all 2525
all 2526
+ 394 1
= 2528 51
imp 2529 89
all 2530
imp 2531 89
imp 2532 2349
imp 2393 2349
imp 1542 2458
all 2535
all 2536
imp 2537 1889
imp 2538 89
imp 2539 89
imp 1134 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
* 1 17
= 2549 142
imp 2550 89
imp 2548 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
= 2475 17
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2406 2561
imp 1611 2562
imp 2563 89
imp 2556 2564
imp 2565 89
imp 2566 89
imp 2534 2567
imp 2568 89
imp 2569 89
imp 2533 2570
imp 2571 89
imp 1586 2351
imp 2572 2573
all 2574
all 2575
all 2576
all 2577
all 2578
all 2573
imp 2379 2580
all 2581
all 2582
all 2583
all 2584
imp 2379 2370
all 2586
all 2587
all 2588
all 2589
imp 1586 527
all 2591
imp 2379 2592
all 2593
all 2594
all 2595
all 2596
= 0 0
imp 2598 983
= 64 0
imp 2600 89
imp 1290 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2598 89
imp 2607 2407
imp 2405 2608
imp 2609 89
imp 2606 2610
imp 2611 89
imp 2612 89
imp 2599 2613
imp 2614 89
imp 2615 89
imp 2392 2616
imp 2617 89
imp 2618 983
all 2619
all 2620
all 2621
imp 2379 2348
all 2623
all 2624
all 2625
all 2626
= 1791 51
imp 2628 89
all 2629
imp 2630 89
imp 2631 2393
imp 1789 2393
* 5 1933
s 2634
+ 2635 1
= 2636 1144
imp 2637 89
all 2638
imp 2639 89
+ 1149 2634
= 142 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2640 2646
imp 2647 89
imp 355 2648
imp 2206 2649
all 2650
all 2651
imp 2652 2496
imp 2653 89
imp 2654 89
imp 1134 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
= 1291 394
imp 2664 89
imp 2663 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
= 754 542
imp 2671 89
all 2672
imp 2673 89
imp 1789 89
* 542 1
= 2676 127
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2675 2681
imp 2674 2682
imp 2683 89
imp 2670 2684
imp 2685 89
imp 2686 89
imp 2633 2687
imp 2688 89
imp 2689 89
imp 2632 2690
imp 2691 89
imp 2631 983
imp 1789 983
imp 1244 2649
all 2695
all 2696
imp 2697 1279
imp 2698 89
imp 2699 89
imp 1134 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
= 64 394
imp 2709 89
imp 2708 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
= 2676 5
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2675 2720
imp 2674 2721
imp 2722 89
imp 2715 2723
imp 2724 89
imp 2725 89
imp 2694 2726
imp 2727 89
imp 2728 89
imp 2693 2729
imp 2730 89
= 127 5
imp 2731 2732
imp 2692 2733
all 2734
all 2735
all 2736
all 2737
all 2738
all 2739
imp 792 89
imp 2382 206
all 2742
imp 2741 2743
all 2744
all 2745
imp 2427 206
all 2747
imp 764 2748
all 2749
all 2750
imp 2427 259
all 2752
imp 2753 298
all 2754
all 2755
imp 2427 207
all 2757
imp 2758 298
all 2759
all 2760
= 1 127
imp 846 2762
imp 527 2763
all 2764
imp 2765 89
imp 2405 2766
imp 2767 89
imp 2347 2349
imp 1789 2349
imp 1545 1889
imp 2771 89
imp 2772 89
imp 1134 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 2710
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2675 2368
imp 2361 2787
imp 2788 89
imp 2786 2789
imp 2790 89
imp 2791 89
imp 2770 2792
imp 2793 89
imp 2794 89
imp 2769 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2768 2800
imp 2768 89
imp 2802 983
imp 2803 89
imp 2801 2804
imp 2805 89
imp 1317 527
imp 2806 2807
all 2808
all 2809
all 2810
all 2811
imp 201 2598
= 2293 394
= 1807 1978
imp 2815 89
all 2816
imp 2817 89
+ 1983 394
= 17 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2818 2824
imp 2825 89
imp 2826 89
imp 1975 2827
imp 2828 89
imp 2829 89
imp 1134 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
* 59 0
= 2839 17
imp 2840 89
imp 1900 2841
imp 2842 89
imp 2843 89
imp 2318 2844
imp 2845 89
imp 2846 89
imp 2838 2847
imp 2848 89
imp 2849 89
imp 2814 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 219 2864
imp 2865 89
imp 2813 2866
imp 2867 89
imp 201 2868
all 2869
all 2870
+ 313 17
= 2872 142
= 1807 142
imp 2874 89
all 2875
imp 2876 89
imp 2877 983
= 143 394
imp 2879 89
all 2880
imp 2881 89
+ 549 127
= 2883 720
= 184 1808
imp 2885 89
all 2886
imp 2887 89
imp 2888 1649
all 2889
all 2890
s 1933
* 2892 5
s 2893
= 1807 2894
imp 2895 89
all 2896
imp 2897 89
* 1 2894
+ 2899 394
= 17 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2898 2905
imp 2906 89
imp 2907 89
imp 2891 2908
imp 2909 89
imp 2910 89
imp 1134 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
= 592 2072
imp 2920 89
all 2921
imp 2922 89
+ 2077 142
= 17 2924
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2923 2929
imp 2930 89
imp 2931 89
imp 2069 2932
imp 2933 89
imp 2934 89
imp 1134 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 2127
imp 2944 89
imp 2945 89
imp 2919 2946
imp 2947 89
imp 2948 89
imp 2884 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2882 2963
imp 2964 89
imp 2878 2965
imp 2966 89
= 1807 591
imp 2968 89
all 2969
imp 2970 89
imp 2971 206
= 592 394
imp 2973 89
all 2974
imp 2975 89
+ 1783 127
= 2977 720
= 184 1846
imp 2979 89
all 2980
imp 2981 89
imp 2982 1649
all 2983
all 2984
s 2070
* 2986 5
s 2987
= 592 2988
imp 2989 89
all 2990
imp 2991 89
* 1 2988
+ 2993 142
= 17 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2992 2999
imp 3000 89
imp 3001 89
imp 2985 3002
imp 3003 89
imp 3004 89
imp 1134 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 2026
imp 3014 89
imp 3015 89
imp 2919 3016
imp 3017 89
imp 3018 89
imp 2978 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 2976 3033
imp 3034 89
imp 2972 3035
imp 3036 89
s 593
+ 3038 1
= 3039 591
imp 3040 89
all 3041
imp 3042 89
imp 3043 231
= 2977 1976
= 184 1809
imp 3046 89
all 3047
imp 3048 89
imp 3049 1649
all 3050
all 3051
s 2892
* 3053 5
s 3054
= 1807 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 394
= 17 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
imp 3068 89
imp 3052 3069
imp 3070 89
imp 3071 89
imp 1134 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
+ 394 142
* 59 3081
= 3082 17
imp 3083 89
imp 1900 3084
imp 3085 89
imp 3086 89
imp 3013 3087
imp 3088 89
imp 3089 89
imp 3080 3090
imp 3091 89
imp 3092 89
imp 3045 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 597 3107
imp 3108 89
imp 3044 3109
imp 3110 89
imp 3037 3111
imp 2967 3112
imp 2873 3113
all 3114
all 3115
all 3116
all 3117
all 3118
= 592 313
imp 3120 89
all 3121
imp 3122 89
imp 3123 206
= 695 142
imp 3125 89
all 3126
imp 3127 89
+ 1189 127
= 3129 549
= 184 2892
imp 3131 89
all 3132
imp 3133 89
imp 3134 1649
all 3135
all 3136
s 1941
* 3138 5
s 3139
= 592 3140
imp 3141 89
all 3142
imp 3143 89
* 1 3140
+ 3145 142
= 17 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3144 3151
imp 3152 89
imp 3153 89
imp 3137 3154
imp 3155 89
imp 3156 89
imp 1134 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 2026
imp 3166 89
imp 3167 89
imp 2097 3168
imp 3169 89
imp 3170 89
imp 3130 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3128 3185
imp 3186 89
imp 3124 3187
imp 3188 89
+ 1213 1
= 3190 313
imp 3191 89
all 3192
imp 3193 89
imp 3194 231
= 695 591
imp 3196 89
all 3197
imp 3198 89
= 3129 1783
= 1807 2988
imp 3201 89
all 3202
imp 3203 89
+ 2993 394
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3204 3210
imp 3211 89
imp 3212 89
imp 2985 3213
imp 3214 89
imp 3215 89
imp 1134 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3165 3087
imp 3225 89
imp 3226 89
imp 3224 3227
imp 3228 89
imp 3229 89
imp 3200 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3199 3244
imp 3245 89
imp 3195 3246
imp 3247 89
imp 3189 3248
imp 2151 3249
all 3250
all 3251
all 3252
all 3253
imp 2050 89
all 3255
imp 3256 89
all 3257
all 3258
imp 2731 89
all 3260
imp 3261 89
imp 3262 1043
all 3263
imp 2379 3264
all 3265
all 3266
all 3267
all 3268
imp 231 89
all 3270
imp 3271 89
imp 3272 206
all 3273
imp 298 298
imp 102 3275
all 3276
imp 3277 89
imp 92 3278
imp 3279 89
imp 3280 89
imp 102 3281
imp 3282 89
all 3283
+ 69 1
= 3285 127
imp 3286 89
imp 453 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 259 3295
all 3296
all 3297
imp 2349 2762
+ 268 5
= 3300 142
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 453 3305
imp 3306 89
imp 523 3307
imp 3308 89
imp 3299 3309
imp 3310 89
imp 3289 3311
all 3312
all 3313
all 3314
all 3315
imp 983 1043
+ 70 5
= 3318 127
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 409 3323
imp 3324 89
imp 255 3325
imp 3326 89
imp 3317 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
all 3332
all 3333
imp 446 298
imp 527 3335
all 3336
imp 3337 89
imp 298 3338
imp 3339 89
imp 3340 89
imp 446 3341
imp 3342 89
imp 527 298
imp 446 3344
all 3345
imp 3346 89
imp 446 3347
imp 3348 89
imp 3349 89
imp 298 3350
imp 3351 89
imp 3343 3352
all 3353
all 3354
all 3355
= 268 18
imp 3357 89
all 3358
imp 3359 89
imp 3360 796
imp 272 3361
all 3362
all 3363
all 3364
imp 3360 272
imp 796 3366
all 3367
all 3368
all 3369
+ 17 163
+ 0 268
= 3371 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 792
all 3380
all 3381
* 394 5
+ 142 3383
+ 127 2475
= 3384 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
+ 127 3383
+ 17 2475
= 3393 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
= 3384 3394
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3401 3408
imp 3392 3409
all 3410
all 3411
all 3412
all 3413
* 142 5
+ 127 3415
+ 17 2363
= 3416 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
+ 17 3415
+ 127 2363
= 3425 3426
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3424 3433
all 3434
all 3435
all 3436
= 2363 127
imp 3438 89
all 3439
imp 3440 89
imp 3424 3401
imp 3441 3442
all 3443
all 3444
all 3445
all 3446
imp 792 3379
all 3448
all 3449
imp 398 298
imp 527 3451
all 3452
imp 3453 89
imp 527 3454
imp 3455 89
imp 3456 89
imp 446 3457
imp 3458 89
imp 446 3451
all 3460
imp 3461 89
imp 527 3462
imp 3463 89
imp 3464 89
imp 298 3465
imp 3466 89
imp 3459 3467
imp 3392 3468
all 3469
all 3470
all 3471
all 3472
= 7 142
imp 3474 89
all 3475
imp 3476 89
+ 378 1
= 3478 142
imp 3479 89
imp 3477 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 523 3485
imp 3486 89
imp 2350 3487
imp 3488 89
imp 3289 3489
all 3490
all 3491
all 3492
all 3493
imp 983 206
imp 255 3292
imp 3496 89
imp 3495 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
all 3502
all 3503
= 695 394
imp 3505 89
all 3506
imp 3507 89
* 142 127
+ 3509 17
= 3510 394
imp 3511 89
imp 3508 3512
imp 3513 89
= 7 394
imp 3515 89
all 3516
imp 3517 89
+ 3415 1
= 3519 394
imp 3520 89
imp 3518 3521
imp 3522 89
= 17 1
imp 3524 89
imp 2732 3525
imp 3526 89
imp 3523 3527
imp 3514 3528
all 3529
all 3530
all 3531
all 3532
all 3533
all 3534
imp 3311 3289
imp 3489 3536
imp 523 3537
all 3538
all 3539
all 3540
all 3541
imp 3311 3286
imp 3489 3543
all 3544
all 3545
all 3546
all 3547
+ 142 268
= 3371 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3329 3556
all 3557
all 3558
all 3559
= 5 17
imp 2393 3561
= 184 142
imp 3563 89
all 3564
imp 3565 89
+ 2363 17
= 3567 127
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3566 3572
imp 3573 89
imp 389 3574
imp 3575 89
imp 3562 3576
imp 3577 89
imp 398 3344
all 3579
imp 3580 89
imp 446 3581
imp 3582 89
imp 3583 89
imp 527 3584
imp 3585 89
imp 3467 3586
imp 3578 3587
all 3588
all 3589
all 3590
all 3591
imp 3343 89
all 3593
imp 3594 89
imp 405 3595
all 3596
all 3597
all 3598
all 3595
all 3600
imp 792 2437
all 3602
all 3603
all 3604
= 268 394
imp 3606 89
all 3607
imp 3608 89
= 268 142
imp 3610 89
all 3611
imp 3612 89
= 59 542
imp 3614 89
all 3615
imp 3616 89
imp 398 527
imp 3617 3618
all 3619
imp 3620 89
imp 3613 3621
imp 3622 89
imp 3623 89
imp 3609 3624
imp 3625 89
* 17 394
= 59 3627
imp 3628 89
all 3629
imp 3630 89
* 17 142
= 59 3632
imp 3633 89
all 3634
imp 3635 89
* 17 127
= 59 3637
imp 3638 89
all 3639
imp 3640 89
imp 3636 3641
imp 3631 3642
imp 3626 3643
all 3644
all 3645
all 3646
all 3647
all 3648
imp 119 792
all 3650
all 3651
imp 298 845
imp 446 3653
all 3654
= 55 17
imp 3656 89
all 3657
imp 3658 89
imp 298 1628
imp 446 3660
all 3661
imp 3662 89
imp 97 3663
imp 3664 89
imp 3665 89
imp 3659 3666
imp 3667 89
imp 3655 3668
all 3669
all 3670
imp 446 845
imp 298 3672
all 3673
= 59 378
imp 3675 89
all 3676
imp 3677 89
imp 3678 446
imp 446 3678
imp 3680 89
imp 3679 3681
imp 3682 89
imp 3674 3683
all 3684
all 3685
all 3686
imp 527 845
imp 298 3688
all 3689
imp 3678 298
imp 298 3678
imp 3692 89
imp 3691 3693
imp 3694 89
imp 3690 3695
all 3696
all 3697
all 3698
imp 272 89
imp 276 89
imp 2407 3701
imp 3700 3702
imp 2768 3703
all 3704
all 3705
all 3706
= 754 549
imp 3708 89
all 3709
imp 3710 89
= 59 720
imp 3712 89
all 3713
imp 3714 89
= 1 549
imp 846 3716
imp 3715 3717
all 3718
imp 3719 89
imp 3711 3720
imp 3721 89
= 394 0
imp 3723 89
+ 549 1
= 3725 51
imp 3726 89
all 3727
imp 3728 89
imp 3729 2393
imp 3723 2393
* 5 1845
s 3732
+ 3733 1
= 3734 1144
imp 3735 89
all 3736
imp 3737 89
+ 1149 3732
= 142 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3738 3744
imp 3745 89
imp 355 3746
imp 2206 3747
all 3748
all 3749
imp 3750 2496
imp 3751 89
imp 3752 89
imp 1134 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
= 2549 542
imp 3762 89
imp 3761 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
* 549 1
= 3769 17
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3724 3774
imp 3711 3775
imp 3776 89
imp 3768 3777
imp 3778 89
imp 3779 89
imp 3731 3780
imp 3781 89
imp 3782 89
imp 3730 3783
imp 3784 89
imp 3729 2349
imp 1542 3747
all 3787
all 3788
imp 3789 1889
imp 3790 89
imp 3791 89
imp 1134 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 2710
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
= 3769 5
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 2675 3810
imp 3711 3811
imp 3812 89
imp 3805 3813
imp 3814 89
imp 3815 89
imp 2770 3816
imp 3817 89
imp 3818 89
imp 3786 3819
imp 3820 89
+ 127 17
= 3822 0
imp 3729 3823
* 394 142
= 3825 0
imp 3826 3823
+ 1361 720
= 184 3828
imp 3829 89
all 3830
imp 3831 89
imp 3832 3747
all 3833
all 3834
+ 549 542
s 3836
* 3837 5
s 3838
= 695 3839
imp 3840 89
all 3841
imp 3842 89
* 1 3839
+ 3844 127
= 17 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 3843 3850
imp 3851 89
imp 3852 89
imp 3835 3853
imp 3854 89
imp 3855 89
imp 1134 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
* 1 69
* 542 394
= 3865 3866
imp 3867 89
imp 3864 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3826 89
= 3769 69
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3874 3879
imp 3711 3880
imp 3881 89
imp 3873 3882
imp 3883 89
imp 3884 89
imp 3827 3885
imp 3886 89
imp 3887 89
imp 3824 3888
imp 3889 89
imp 3821 3890
imp 3785 3891
imp 2675 3892
imp 3724 3893
imp 3722 3894
all 3895
all 3896
all 3897
all 3898
all 3899
all 3900
all 3901
imp 3826 2393
= 64 3866
imp 3904 89
imp 3761 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3874 3810
imp 3711 3911
imp 3912 89
imp 3910 3913
imp 3914 89
imp 3915 89
imp 3903 3916
imp 3917 89
imp 3918 89
imp 3730 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3723 2349
= 64 542
imp 3926 89
imp 3800 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3724 3810
imp 3711 3933
imp 3934 89
imp 3932 3935
imp 3936 89
imp 3937 89
imp 3925 3938
imp 3939 89
imp 3940 89
imp 3786 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3729 983
imp 1244 3747
all 3948
all 3949
imp 3950 1279
imp 3951 89
imp 3952 89
imp 1134 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 2710
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 3813
imp 3967 89
imp 3968 89
imp 2694 3969
imp 3970 89
imp 3971 89
imp 3947 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
= 17 8
imp 3977 3978
imp 3946 3979
imp 3924 3980
all 3981
all 3982
all 3983
imp 207 3984
imp 984 3985
imp 2768 3986
all 3987
all 3988
all 3989
= 59 549
imp 3991 89
all 3992
imp 3993 89
= 1 542
imp 846 3995
imp 3994 3996
all 3997
imp 3998 89
imp 2674 3999
imp 4000 89
imp 4001 3924
imp 4001 89
imp 4003 2349
imp 4004 89
imp 4002 4005
imp 4006 89
imp 4001 3946
imp 4003 983
imp 4009 89
imp 4008 4010
imp 4011 89
imp 4001 3977
imp 4003 206
imp 4014 89
imp 4013 4015
imp 4016 89
imp 4017 3978
imp 4012 4018
imp 4007 4019
all 4020
all 4021
all 4022
imp 207 4023
imp 984 4024
all 4025
all 4026
all 4027
imp 2050 259
imp 405 4029
all 4030
all 4031
all 4032
imp 3194 206
imp 3224 3168
imp 4035 89
imp 4036 89
imp 3200 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 3199 4051
imp 4052 89
imp 4034 4053
imp 4054 89
* 313 5
* 1 183
= 4056 4057
imp 4055 4058
imp 2151 4059
all 4060
all 4061
all 4062
all 4063
imp 206 983
= 52 5
imp 4066 89
imp 1290 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
= 268 51
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 207 4077
imp 2405 4078
imp 4079 89
imp 4072 4080
imp 4081 89
imp 4082 89
imp 4065 4083
imp 4084 89
imp 4085 89
imp 2392 4086
imp 4087 89
imp 1317 4088
imp 2405 4089
all 4090
all 4091
all 4092
imp 2532 983
imp 2472 2352
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 2362 2480
imp 1611 4100
imp 4101 89
imp 4099 4102
imp 4103 89
imp 4104 89
imp 2350 4105
imp 4106 89
imp 4107 89
imp 4094 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 1043
imp 1455 4114
all 4115
all 4116
imp 863 4117
all 4118
all 4119
imp 2427 2421
imp 1049 4121
all 4122
all 4123
all 4124
= 1 142
imp 846 4126
imp 398 4127
all 4128
imp 4129 89
imp 2361 4130
imp 4131 89
imp 4132 4113
imp 4132 89
imp 4134 206
imp 4135 89
imp 4133 4136
imp 4137 89
imp 4138 1043
imp 1455 4139
all 4140
all 4141
imp 1049 4142
all 4143
all 4144
+ 542 394
s 4146
+ 4147 1
= 4148 394
imp 4149 89
all 4150
imp 4151 89
imp 4152 2393
= 2528 4146
imp 4154 89
all 4155
imp 4156 89
+ 720 127
= 4158 3828
+ 1837 1808
= 184 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 1649
all 4165
all 4166
+ 1845 1933
s 4168
* 4169 5
s 4170
= 1807 4171
imp 4172 89
all 4173
imp 4174 89
* 1 4171
+ 4176 394
= 17 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4175 4182
imp 4183 89
imp 4184 89
imp 4167 4185
imp 4186 89
imp 4187 89
imp 1134 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
= 592 2894
imp 4197 89
all 4198
imp 4199 89
+ 2899 142
= 17 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4200 4206
imp 4207 89
imp 4208 89
imp 2891 4209
imp 4210 89
imp 4211 89
imp 1134 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
* 59 549
= 4221 17
imp 4222 89
imp 1900 4223
imp 4224 89
imp 4225 89
imp 4220 4226
imp 4227 89
imp 4228 89
imp 4196 4229
imp 4230 89
imp 4231 89
imp 4159 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4157 4246
imp 4247 89
imp 4153 4248
imp 4249 89
+ 1797 1361
= 184 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 1649
all 4256
all 4257
+ 720 549
s 4259
* 4260 5
s 4261
= 695 4262
imp 4263 89
all 4264
imp 4265 89
* 1 4262
+ 4267 127
= 17 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4266 4273
imp 4274 89
imp 4275 89
imp 4258 4276
imp 4277 89
imp 4278 89
imp 1134 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
* 378 5
= 4288 1
imp 4287 4289
imp 2318 4290
imp 2838 4291
imp 4250 4292
all 4293
all 4294
all 4295
all 4296
all 4297
all 4298
= 25 51
imp 4300 89
all 4301
imp 4302 89
imp 4303 2743
all 4304
all 4305
imp 2199 983
= 64 51
imp 4308 89
imp 1290 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 2199 89
imp 4315 2407
imp 2405 4316
imp 4317 89
imp 4314 4318
imp 4319 89
imp 4320 89
imp 4307 4321
imp 4322 89
imp 4323 89
imp 2392 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 206
all 4330
all 4331
imp 1049 4329
imp 4333 2425
imp 4334 89
imp 4335 206
all 4336
all 4337
imp 983 2349
= 64 17
imp 4340 89
imp 2781 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 984 2368
imp 2361 4347
imp 4348 89
imp 4346 4349
imp 4350 89
imp 4351 89
imp 4339 4352
imp 4353 89
imp 4354 89
imp 2769 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 2768 4360
imp 4361 2804
imp 4362 89
imp 4363 89
imp 1725 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 206
all 4370
all 4371
imp 1900 4364
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
all 4380
all 4381
imp 2548 2396
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 2406 2480
imp 1611 4388
imp 4389 89
imp 4387 4390
imp 4391 89
imp 4392 89
imp 2534 4393
imp 4394 89
imp 4395 89
imp 2533 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 2472 2396
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 4390
imp 4407 89
imp 4408 89
imp 2394 4409
imp 4410 89
imp 4411 89
imp 4094 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 119
imp 4401 4418
all 4419
all 4420
all 4421
all 4422
imp 1586 2710
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 2789
imp 4429 89
imp 4430 89
imp 2694 4431
imp 4432 89
imp 4433 89
imp 2348 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 2768 4439
imp 2802 206
imp 4441 89
imp 4440 4442
imp 4443 89
imp 4444 119
imp 2806 4445
all 4446
all 4447
all 4448
all 4449
imp 2209 2496
imp 4451 89
imp 4452 89
imp 1134 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 2532 2393
imp 983 2393
imp 2507 4341
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 984 2480
imp 1611 4469
imp 4470 89
imp 4468 4471
imp 4472 89
imp 4473 89
imp 4463 4474
imp 4475 89
imp 4476 89
imp 4462 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4132 4482
imp 4134 2349
imp 4484 89
imp 4483 4485
imp 4486 89
imp 4487 89
imp 4461 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 2548 4341
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 4471
imp 4499 89
imp 4500 89
imp 4339 4501
imp 4502 89
imp 4503 89
imp 2533 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4132 4509
imp 4134 983
imp 4511 89
imp 4510 4512
imp 4513 89
imp 4514 89
imp 4461 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 119
imp 4493 4521
all 4522
all 4523
all 4524
all 4525
= 695 1978
imp 4527 89
all 4528
imp 4529 89
+ 1983 127
= 17 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4530 4536
imp 4537 89
imp 4538 89
imp 1975 4539
imp 4540 89
imp 4541 89
imp 1134 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
= 1 394
imp 846 4551
imp 3617 4552
all 4553
imp 4554 89
imp 1611 4555
imp 4556 89
imp 2631 1789
imp 983 1789
imp 1972 2649
all 4560
all 4561
imp 4562 4539
imp 4563 89
imp 4564 89
imp 1134 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 4341
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 984 2720
imp 2674 4579
imp 4580 89
imp 4578 4581
imp 4582 89
imp 4583 89
imp 4559 4584
imp 4585 89
imp 4586 89
imp 4558 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4557 4592
imp 4557 89
imp 4594 2393
imp 4595 89
imp 4593 4596
imp 4597 89
imp 4598 89
imp 4550 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
= 184 2070
imp 4605 89
all 4606
imp 4607 89
imp 4608 1649
all 4609
all 4610
s 1976
* 4612 5
s 4613
= 695 4614
imp 4615 89
all 4616
imp 4617 89
* 1 4614
+ 4619 127
= 17 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4618 4625
imp 4626 89
imp 4627 89
imp 4611 4628
imp 4629 89
imp 4630 89
imp 1134 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 2663 4341
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 4581
imp 4645 89
imp 4646 89
imp 4463 4647
imp 4648 89
imp 4649 89
imp 2632 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4557 4655
imp 4594 2349
imp 4657 89
imp 4656 4658
imp 4659 89
imp 4660 89
imp 4639 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
= 593 0
imp 4667 983
= 64 1189
imp 4669 89
imp 2472 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4667 89
imp 4676 2480
imp 1611 4677
imp 4678 89
imp 4675 4679
imp 4680 89
imp 4681 89
imp 4668 4682
imp 4683 89
imp 4684 89
imp 4094 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4132 4690
imp 4691 4136
imp 4692 89
= 5 25
imp 4693 4694
imp 4666 4695
imp 4604 4696
all 4697
all 4698
all 4699
all 4700
all 4701
= 3510 0
imp 4703 983
+ 3825 127
= 64 4705
imp 4706 89
imp 2472 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4703 89
imp 4713 2480
imp 1611 4714
imp 4715 89
imp 4712 4716
imp 4717 89
imp 4718 89
imp 4704 4719
imp 4720 89
imp 4721 89
imp 4094 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4132 4727
imp 4728 4136
imp 4729 89
imp 4730 206
all 4731
imp 453 4732
imp 259 4733
all 4734
all 4735
all 4736
* 1797 1361
+ 4738 720
= 184 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 1649
all 4744
all 4745
* 720 549
+ 4747 542
s 4748
* 4749 5
s 4750
= 695 4751
imp 4752 89
all 4753
imp 4754 89
* 1 4751
+ 4756 127
= 17 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4755 4762
imp 4763 89
imp 4764 89
imp 4746 4765
imp 4766 89
imp 4767 89
imp 1134 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 3761 4341
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 984 3810
imp 3711 4782
imp 4783 89
imp 4781 4784
imp 4785 89
imp 4786 89
imp 4463 4787
imp 4788 89
imp 4789 89
imp 3730 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4001 4795
imp 4796 4005
imp 4797 89
imp 4798 89
imp 4776 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
= 184 4738
imp 4805 89
all 4806
imp 4807 89
imp 4808 1649
all 4809
all 4810
s 4747
* 4812 5
s 4813
= 695 4814
imp 4815 89
all 4816
imp 4817 89
* 1 4814
+ 4819 127
= 17 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4818 4825
imp 4826 89
imp 4827 89
imp 4811 4828
imp 4829 89
imp 4830 89
imp 1134 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 3800 4341
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 4784
imp 4845 89
imp 4846 89
imp 4339 4847
imp 4848 89
imp 4849 89
imp 3786 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4001 4855
imp 4856 4010
imp 4857 89
imp 4858 89
imp 4839 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 119
imp 4804 4865
all 4866
all 4867
imp 453 4868
all 4869
all 4870
all 4871
imp 713 2458
all 4873
all 4874
imp 4875 1306
imp 4876 89
imp 4877 89
imp 1134 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
= 150 0
imp 2631 4887
* 1 142
= 4889 0
imp 4890 4887
+ 1361 549
= 184 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 2649
all 4897
all 4898
+ 549 394
s 4900
* 4901 5
s 4902
= 695 4903
imp 4904 89
all 4905
imp 4906 89
* 1 4903
+ 4908 127
= 17 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4907 4914
imp 4915 89
imp 4916 89
imp 4899 4917
imp 4918 89
imp 4919 89
imp 1134 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
= 1291 1323
imp 4929 89
imp 4928 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4890 89
imp 4936 2681
imp 2674 4937
imp 4938 89
imp 4935 4939
imp 4940 89
imp 4941 89
imp 4891 4942
imp 4943 89
imp 4944 89
imp 4888 4945
imp 4946 89
imp 4886 4947
imp 2692 4948
imp 2675 4949
imp 2674 4950
all 4951
all 4952
all 4953
all 4954
all 4955
all 4956
= 1807 1547
imp 4958 89
all 4959
imp 4960 89
+ 1552 394
= 17 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4961 4967
imp 4968 89
imp 4969 89
imp 2537 4970
imp 4971 89
imp 4972 89
imp 1134 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
= 1396 0
imp 4982 2349
* 142 542
= 64 4984
imp 4985 89
imp 3800 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4982 89
imp 4992 3810
imp 3711 4993
imp 4994 89
imp 4991 4995
imp 4996 89
imp 4997 89
imp 4983 4998
imp 4999 89
imp 5000 89
imp 3786 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 3723 983
imp 3961 3927
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 3935
imp 5013 89
imp 5014 89
imp 5007 5015
imp 5016 89
imp 5017 89
imp 3947 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
+ 1 127
= 5 5024
imp 5023 5025
imp 5006 5026
imp 4981 5027
all 5028
all 5029
all 5030
imp 984 5031
imp 2405 5032
all 5033
all 5034
all 5035
= 184 51
imp 5037 89
all 5038
imp 5039 89
imp 5040 1338
all 5041
all 5042
s 816
= 695 5044
imp 5045 89
all 5046
imp 5047 89
* 1 5044
+ 5049 127
= 17 5050
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 5048 5055
imp 5056 89
imp 5057 89
imp 5043 5058
imp 5059 89
imp 5060 89
imp 1134 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
all 5069
= 3509 0
imp 5071 2349
= 64 3825
imp 5073 89
imp 2548 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5071 89
imp 5080 2480
imp 1611 5081
imp 5082 89
imp 5079 5083
imp 5084 89
imp 5085 89
imp 5072 5086
imp 5087 89
imp 5088 89
imp 2533 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
+ 1 51
= 5 5095
imp 4417 5096
imp 5094 5097
all 5098
all 5099
imp 207 5100
imp 863 5101
all 5102
all 5103
* 1797 1941
= 184 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 1649
all 5110
all 5111
* 720 1783
s 5113
* 5114 5
s 5115
= 695 5116
imp 5117 89
all 5118
imp 5119 89
* 1 5116
+ 5121 127
= 17 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5120 5127
imp 5128 89
imp 5129 89
imp 5112 5130
imp 5131 89
imp 5132 89
imp 1134 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 3729 1789
imp 1972 3747
all 5143
all 5144
imp 5145 4539
imp 5146 89
imp 5147 89
imp 1134 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 4341
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 4784
imp 5162 89
imp 5163 89
imp 4559 5164
imp 5165 89
imp 5166 89
imp 5142 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 4001 5172
imp 4003 2393
imp 5174 89
imp 5173 5175
imp 5176 89
imp 5177 89
imp 5141 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 4839 4799
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
= 591 0
imp 5189 983
= 64 593
imp 5191 89
imp 2708 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5189 89
imp 5198 2720
imp 2674 5199
imp 5200 89
imp 5197 5201
imp 5202 89
imp 5203 89
imp 5190 5204
imp 5205 89
imp 5206 89
imp 2693 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 4557 5212
imp 4594 206
imp 5214 89
imp 5213 5215
imp 5216 89
+ 8 51
= 17 5218
imp 5217 5219
imp 5188 5220
imp 5183 5221
all 5222
all 5223
all 5224
imp 1049 5225
all 5226
all 5227
* 1361 720
= 184 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 1649
all 5234
all 5235
* 549 542
s 5237
* 5238 5
s 5239
= 695 5240
imp 5241 89
all 5242
imp 5243 89
* 1 5240
+ 5245 127
= 17 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 5244 5251
imp 5252 89
imp 5253 89
imp 5236 5254
imp 5255 89
imp 5256 89
imp 1134 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 4661
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 2631 2349
imp 1542 2649
all 5272
all 5273
imp 5274 1889
imp 5275 89
imp 5276 89
imp 1134 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 4341
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 4581
imp 5291 89
imp 5292 89
imp 4339 5293
imp 5294 89
imp 5295 89
imp 5271 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 4557 5301
imp 4594 983
imp 5303 89
imp 5302 5304
imp 5305 89
imp 5306 89
imp 1900 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
= 5 42
imp 5312 5313
imp 5270 5314
all 5315
all 5316
all 5317
imp 853 5318
all 5319
imp 2349 206
+ 163 1
= 5322 17
imp 5323 89
imp 3477 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 523 5329
imp 5330 89
imp 5321 5331
imp 5332 89
imp 4461 4799
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 1900 4859
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 5313
imp 5338 5344
all 5345
all 5346
imp 5333 5347
imp 2768 5348
all 5349
all 5350
all 5351
all 3287
imp 5353 89
imp 3499 5354
all 5355
all 5356
all 5357
s 148
+ 5359 1
= 5360 150
imp 5361 89
all 5362
imp 5363 89
imp 123 5364
imp 937 5365
all 5366
all 5367
all 5368
all 5369
* 17 6
= 695 5371
imp 5372 89
all 5373
imp 5374 89
imp 3499 5375
imp 255 5376
all 5377
all 5378
all 5379
= 5322 142
imp 5381 89
all 5382
imp 5383 89
imp 219 5384
imp 5384 219
imp 5386 89
imp 5385 5387
imp 5388 89
imp 3489 5389
imp 523 5390
all 5391
all 5392
all 5393
all 5394
= 162 127
imp 5396 89
all 5397
imp 5398 89
* 142 183
= 695 5400
imp 5401 89
all 5402
imp 5403 89
imp 2393 206
= 3519 127
imp 5406 89
imp 3518 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 389 5412
imp 5413 89
imp 5405 5414
imp 5415 89
imp 5416 847
imp 5404 5417
imp 5399 5418
imp 389 5419
all 5420
all 5421
all 5422
all 5423
* 127 6
= 183 5425
imp 5426 5417
imp 389 5427
all 5428
all 5429
all 5430
all 5431
= 184 1783
imp 5433 89
all 5434
imp 5435 89
imp 5436 1260
all 5437
all 5438
* 3038 5
s 5440
= 695 5441
imp 5442 89
all 5443
imp 5444 89
* 1 5441
+ 5446 127
= 17 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5445 5452
imp 5453 89
imp 5454 89
imp 5439 5455
imp 5456 89
imp 5457 89
imp 1134 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
* 5 127
= 1 5467
imp 5466 5468
imp 1455 5469
all 5470
all 5471
all 5472
all 5473
s 163
+ 5475 1
= 5476 69
imp 5477 89
all 5478
imp 5479 89
imp 5480 2021
all 5481
all 5482
all 5483
= 246 549
imp 5485 89
all 5486
imp 5487 89
= 542 0
imp 5489 2349
= 7 720
imp 5491 89
all 5492
imp 5493 89
* 549 127
+ 5495 1
= 5496 394
imp 5497 89
imp 5494 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5488 5503
imp 5504 89
imp 5490 5505
imp 5506 89
imp 5489 983
* 549 17
+ 5509 1
= 5510 142
imp 5511 89
imp 5494 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5488 5517
imp 5518 89
imp 5508 5519
imp 5520 89
imp 5489 206
* 549 5
+ 5523 1
= 5524 542
imp 5525 89
imp 5494 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5488 5531
imp 5532 89
imp 5522 5533
imp 5534 89
* 542 208
= 593 5536
= 1 18
imp 5537 5538
imp 5535 5539
imp 5521 5540
imp 5507 5541
imp 2814 5542
imp 5488 5543
all 5544
all 5545
all 5546
all 5547
all 5548
all 5549
all 5550
* 5 1808
s 5552
+ 5553 1
= 5554 1144
imp 5555 89
all 5556
imp 5557 89
+ 1149 5552
= 142 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5558 5564
imp 5565 89
imp 355 5566
imp 2066 5567
all 5568
all 5569
+ 1941 1
= 5571 2072
imp 5572 89
all 5573
imp 5574 89
+ 2077 1361
= 17 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5575 5581
imp 5582 89
imp 5583 89
imp 5570 5584
imp 5585 89
imp 5586 89
imp 1134 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
= 593 542
= 695 1943
imp 5597 89
all 5598
imp 5599 89
+ 1948 127
= 17 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5600 5606
imp 5607 89
imp 5608 89
imp 1940 5609
imp 5610 89
imp 5611 89
imp 1134 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
= 754 1797
imp 5621 89
all 5622
imp 5623 89
= 59 1933
imp 5625 89
all 5626
imp 5627 89
= 1 1797
imp 846 5629
imp 5628 5630
all 5631
imp 5632 89
imp 5624 5633
imp 5634 89
+ 1933 1
= 5636 51
imp 5637 89
all 5638
imp 5639 89
imp 5640 1789
v n16
* 5 5642
s 5643
+ 5644 1
= 5645 1144
imp 5646 89
all 5647
imp 5648 89
+ 1149 5643
= 142 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 5649 5655
imp 5656 89
imp 355 5657
imp 1972 5658
all 5659
all 5660
imp 5661 4539
imp 5662 89
imp 5663 89
imp 1134 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 4341
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
= 754 1933
imp 5678 89
all 5679
imp 5680 89
* 1933 1
= 5682 5
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 984 5687
imp 5681 5688
imp 5689 89
imp 5677 5690
imp 5691 89
imp 5692 89
imp 4559 5693
imp 5694 89
imp 5695 89
imp 5641 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5635 5701
imp 5635 89
imp 5703 2393
imp 5704 89
imp 5702 5705
imp 5706 89
imp 5707 89
imp 5620 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5640 2393
imp 2206 5658
all 5715
all 5716
imp 5717 2496
imp 5718 89
imp 5719 89
imp 1134 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
imp 5728 4341
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 5690
imp 5734 89
imp 5735 89
imp 4463 5736
imp 5737 89
imp 5738 89
imp 5714 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5635 5744
imp 5703 2349
imp 5746 89
imp 5745 5747
imp 5748 89
imp 5749 89
imp 4550 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5640 2349
imp 1542 5658
all 5757
all 5758
imp 5759 1889
imp 5760 89
imp 5761 89
imp 1134 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 4341
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 5690
imp 5776 89
imp 5777 89
imp 4339 5778
imp 5779 89
imp 5780 89
imp 5756 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5635 5786
imp 5703 983
imp 5788 89
imp 5787 5789
imp 5790 89
imp 5791 89
imp 4461 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5797 3978
imp 5755 5798
imp 5713 5799
imp 2814 5800
imp 5596 5801
imp 5595 5802
all 5803
all 5804
all 5805
all 5806
all 5807
all 5808
all 5809
all 5810
imp 853 5811
all 5812
imp 1545 4970
imp 5814 89
imp 5815 89
imp 1134 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
= 6 17
+ 720 1
= 5826 51
imp 5827 89
all 5828
imp 5829 89
imp 5830 983
imp 1244 5567
all 5832
all 5833
imp 5834 1279
imp 5835 89
imp 5836 89
imp 1134 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 2352
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
= 754 720
imp 5851 89
all 5852
imp 5853 89
* 720 1
= 5855 5
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 2362 5860
imp 5854 5861
imp 5862 89
imp 5850 5863
imp 5864 89
imp 5865 89
imp 2350 5866
imp 5867 89
imp 5868 89
imp 5831 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 3722 5874
imp 3722 89
imp 5876 206
imp 5877 89
imp 5875 5878
imp 5879 89
imp 5880 206
imp 2151 5881
all 5882
all 5883
imp 219 5884
imp 5825 5885
imp 5824 5886
imp 4557 5887
all 5888
all 5889
all 5890
all 5891
all 5892
imp 1290 123
all 5894
+ 1189 1
= 5896 1978
imp 5897 89
all 5898
imp 5899 89
+ 1983 542
= 17 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5900 5906
imp 5907 89
imp 5908 89
imp 4562 5909
imp 5910 89
imp 5911 89
imp 1134 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 2976 2349
= 2528 142
imp 5922 89
all 5923
imp 5924 89
= 4158 549
* 59 542
= 5927 17
imp 5928 89
imp 1900 5929
imp 5930 89
imp 5931 89
imp 4220 5932
imp 5933 89
imp 5934 89
imp 2097 5935
imp 5936 89
imp 5937 89
imp 5926 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5925 5952
imp 5953 89
imp 5921 5954
imp 5955 89
imp 5830 2349
imp 1542 5567
all 5958
all 5959
imp 5960 1889
imp 5961 89
imp 5962 89
imp 1134 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 2396
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 2406 5860
imp 5854 5977
imp 5978 89
imp 5976 5979
imp 5980 89
imp 5981 89
imp 2534 5982
imp 5983 89
imp 5984 89
imp 5957 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 3722 5990
imp 5876 983
imp 5992 89
imp 5991 5993
imp 5994 89
imp 5845 3927
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 3724 5860
imp 5854 6001
imp 6002 89
imp 6000 6003
imp 6004 89
imp 6005 89
imp 5007 6006
imp 6007 89
imp 6008 89
imp 5831 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 3722 6014
imp 6015 5878
imp 6016 89
= 8 394
imp 6017 6018
imp 5995 6019
imp 5956 6020
imp 5920 6021
all 6022
all 6023
all 6024
all 6025
imp 207 6026
imp 5895 6027
imp 2768 6028
all 6029
all 6030
all 6031
imp 3561 89
imp 6033 89
imp 984 6034
imp 6035 89
imp 2479 6036
imp 6036 2479
imp 6038 89
imp 6037 6039
imp 6040 89
imp 2050 6041
imp 5824 6042
imp 4557 6043
all 6044
all 6045
all 6046
all 6047
all 6048
imp 2050 2479
imp 1378 6050
imp 255 6051
all 6052
all 6053
imp 1317 6054
imp 2768 6055
all 6056
all 6057
all 6058
imp 1290 298
all 6060
imp 4113 136
all 6062
imp 6061 6063
imp 6063 6061
imp 6065 89
imp 6064 6066
imp 6067 89
imp 207 6068
imp 2405 6069
all 6070
all 6071
all 6072
imp 4138 136
all 6074
imp 6061 6075
imp 6075 6061
imp 6077 89
imp 6076 6078
imp 6079 89
imp 207 6080
imp 2768 6081
all 6082
all 6083
all 6084
* 394 394
* 6086 1
= 6087 5
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 6092 89
imp 2050 6093
imp 6094 89
imp 6095 89
imp 1378 6096
imp 6097 89
imp 6098 89
imp 255 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 984 6107
imp 1317 6108
imp 2768 6109
all 6110
all 6111
all 6112
= 59 747
imp 6114 89
all 6115
imp 6116 89
= 1 747
imp 846 6118
imp 6117 6119
all 6120
imp 6121 89
imp 773 6122
imp 6123 89
imp 853 764
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 846 6129
all 6130
imp 792 119
imp 3650 89
imp 6132 6133
imp 6134 89
imp 853 6135
imp 1049 6136
all 6137
all 6138
imp 3700 796
imp 276 6140
imp 6140 276
imp 6142 89
imp 6141 6143
imp 6144 89
imp 2768 6145
all 6146
all 6147
all 6148
imp 2367 3441
imp 1317 6150
all 6151
all 6152
imp 1049 6153
all 6154
all 6155
= 127 1
imp 4886 6157
all 6158
imp 6159 89
imp 393 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 792 6165
imp 1290 6166
all 6167
all 6168
all 6169
imp 853 6170
all 6171
imp 1290 792
all 6173
imp 1491 3524
all 6175
imp 6176 89
imp 294 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6174 6182
imp 6182 6174
imp 6184 89
imp 6183 6185
imp 6186 89
imp 2768 6187
all 6188
all 6189
all 6190
= 7 51
imp 6192 89
all 6193
imp 6194 89
imp 6195 206
+ 51 127
= 6197 142
imp 5040 1649
all 6199
all 6200
= 592 5044
imp 6202 89
all 6203
imp 6204 89
+ 5049 142
= 17 6206
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 6205 6211
imp 6212 89
imp 6213 89
imp 6201 6214
imp 6215 89
imp 6216 89
imp 1134 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 2026
imp 6226 89
imp 6227 89
imp 2236 6228
imp 6229 89
imp 6230 89
imp 6198 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 259 6245
imp 6246 89
imp 6196 6247
imp 6248 89
all 6249
imp 5040 206
= 6197 394
imp 2838 6228
imp 6253 89
imp 6254 89
imp 6252 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 255 6269
imp 6270 89
imp 6251 6271
imp 6272 89
imp 6273 847
all 6274
all 6275
= 592 17
imp 6277 89
all 6278
imp 6279 89
imp 6280 206
= 25 142
imp 6282 89
all 6283
imp 6284 89
= 1931 549
imp 2097 2029
imp 6287 89
imp 6288 89
imp 6286 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6285 6303
imp 6304 89
imp 6281 6305
imp 6306 89
imp 6307 796
imp 3566 6308
imp 255 6309
all 6310
all 6311
= 1807 17
imp 6313 89
all 6314
imp 6315 89
imp 6316 206
= 25 394
imp 6318 89
all 6319
imp 6320 89
= 1931 720
imp 2919 2029
imp 6323 89
imp 6324 89
imp 6322 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6321 6339
imp 6340 89
imp 6317 6341
imp 6342 89
imp 6343 796
imp 541 6344
imp 255 6345
all 6346
all 6347
imp 6348 298
all 6349
imp 6350 89
imp 6312 6351
imp 6352 89
imp 6353 298
imp 863 6354
all 6355
all 6356
* 142 142
* 6358 1
= 6359 5
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 2762 89
imp 6364 6365
imp 6366 89
imp 6367 89
imp 2367 6368
imp 6369 89
imp 6353 6370
imp 1455 6371
imp 2362 6372
imp 4132 6373
all 6374
all 6375
all 6376
all 6377
imp 1104 89
all 6379
imp 6380 89
imp 6381 89
all 1061
imp 6382 6383
all 6384
imp 527 89
imp 409 6386
imp 758 6387
all 6388
imp 6389 89
imp 446 6390
imp 6391 89
imp 6392 89
imp 758 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 298 6398
imp 758 6399
all 6400
all 6401
imp 843 845
imp 844 1104
imp 6404 89
imp 6403 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
all 6410
= 17 51
imp 6412 845
imp 6412 89
imp 6414 6395
imp 6415 89
imp 6413 6416
imp 6417 89
imp 6418 219
all 6419
imp 298 6420
imp 758 6421
all 6422
all 6423
imp 6407 853
all 6425
imp 846 6426
all 6427
imp 6407 298
all 6429
all 6430
* 5 51
s 6432
+ 6433 1
= 6434 1144
imp 6435 89
all 6436
imp 6437 89
+ 1149 6432
= 142 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6438 6444
imp 6445 89
imp 355 6446
imp 541 6447
all 6448
all 6449
s 4056
= 754 6451
imp 6452 89
all 6453
imp 6454 89
* 1 6451
+ 6456 51
= 17 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6455 6462
imp 6463 89
imp 6464 89
imp 6450 6465
imp 6466 89
imp 6467 89
imp 1134 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
all 6476
imp 6412 843
= 70 127
imp 6479 89
all 6480
imp 6481 89
imp 453 6386
imp 758 6483
all 6484
imp 6485 89
imp 6482 6486
imp 6487 89
imp 6488 89
imp 863 6489
imp 6490 89
imp 6414 6491
imp 6492 89
imp 6478 6493
imp 6494 89
= 142 51
imp 6496 845
imp 6496 89
imp 3617 89
imp 409 6499
imp 758 6500
all 6501
imp 6502 89
imp 398 6503
imp 6504 89
imp 6505 89
imp 758 6506
imp 6507 89
imp 6498 6508
imp 6509 89
imp 6497 6510
imp 6511 89
imp 6512 119
imp 6495 6513
imp 5824 6514
all 6515
all 6516
all 6517
imp 207 6518
all 6519
all 6520
imp 6407 847
all 6522
imp 853 6523
all 6524
imp 6407 2762
imp 1455 6526
all 6527
all 6528
imp 207 6529
imp 1049 6530
all 6531
all 6532
imp 6343 2367
imp 541 6534
imp 255 6535
all 6536
all 6537
= 5896 17
imp 6539 89
all 6540
imp 6541 89
imp 6542 206
= 25 542
imp 6544 89
all 6545
imp 6546 89
= 1931 1361
= 1807 1848
imp 6549 89
all 6550
imp 6551 89
+ 1853 394
= 17 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6552 6558
imp 6559 89
imp 6560 89
imp 1844 6561
imp 6562 89
imp 6563 89
imp 1134 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 2029
imp 6573 89
imp 6574 89
imp 6548 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6547 6589
imp 6590 89
imp 6543 6591
imp 6592 89
imp 6593 796
imp 713 6594
imp 255 6595
all 6596
all 6597
imp 6598 446
all 6599
imp 6600 89
imp 6538 6601
imp 6602 89
* 369 1
= 6604 17
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6609 202
imp 6610 89
imp 6611 89
imp 298 6612
imp 6613 89
imp 6418 6614
imp 6603 6615
imp 5824 6616
imp 2406 6617
imp 4557 6618
all 6619
all 6620
all 6621
all 6622
all 6623
imp 6624 89
imp 1119 6625
imp 6626 89
hyp
mp 746 6628 6628
mp 1119 6628 6628
mp 6624 6630 6628
intro 6631
mp 6627 6629 6632
intro 6633
intro 6634
= 6087 17
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
= 5 142
imp 6641 89
imp 6640 6642
imp 6643 89
imp 6644 89
imp 2560 6645
imp 6646 89
= 5896 2211
imp 6648 89
all 6649
imp 6650 89
+ 2216 542
= 17 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 6651 6657
imp 6658 89
imp 6659 89
imp 2483 6660
imp 6661 89
imp 6662 89
imp 1134 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
= 127 51
imp 6672 845
imp 6672 89
imp 398 89
imp 409 6675
imp 758 6676
all 6677
imp 6678 89
imp 527 6679
imp 6680 89
imp 6681 89
imp 758 6682
imp 6683 89
imp 6674 6684
imp 6685 89
imp 6673 6686
imp 6687 89
imp 6688 4551
imp 6671 6689
imp 4562 1992
imp 6691 89
imp 6692 89
imp 1134 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6407 3995
imp 6701 6702
all 6703
imp 3950 1444
imp 6705 89
imp 6706 89
imp 1134 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6407 3716
imp 6715 6716
all 6717
all 6718
imp 207 6719
imp 4001 6720
spec 6532 142 6628
spec 6721 127 6722
mp 4557 6723 6628
mp 2406 6724 6628
spec 6704 17 6725
spec 6690 1 6726
mp 5824 6727 6628
mp 6418 6728 6628
refl 1
law 6730
subst 847 1 142 6729 6731
subst 446 142 1 6732 6628
mp 298 6628 6733
= 6604 127
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
subst 6739 142 1 6732 6628
mp 6609 6628 6740
subst 3524 142 1 6732 6628
mp 119 6741 6742
intro 6743
mp 6611 6734 6744
intro 6745
intro 6746
mp 6641 6628 6628
intro 6748
intro 6749
mp 6643 6628 6750
intro 6751
dne 6752
mp 6641 6747 6753
intro 6754
mp 6640 6628 6628
intro 6756
intro 6757
mp 6643 6628 6758
intro 6759
dne 6760
mp 6640 6755 6761
intro 6762
mp 6644 6628 6628
intro 6764
intro 6765
mp 6646 6628 6766
intro 6767
dne 6768
mp 6644 6763 6769
intro 6770
mp 2560 6628 6628
intro 6772
intro 6773
mp 6646 6628 6774
intro 6775
dne 6776
mp 2560 6771 6777
intro 6778
= 1784 17
imp 6780 89
all 6781
imp 6782 89
imp 6783 206
= 25 549
imp 6785 89
all 6786
imp 6787 89
= 1931 1797
imp 1836 2029
imp 6790 89
imp 6791 89
imp 6789 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6788 6806
imp 6807 89
imp 6784 6808
imp 6809 89
imp 6810 796
imp 1244 6811
imp 255 6812
all 6813
all 6814
imp 6815 298
all 6816
imp 6817 89
imp 6598 6818
imp 6819 89
* 542 542
* 6821 1
= 6822 5
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 4551 89
imp 6827 6828
imp 6829 89
imp 6830 89
imp 2719 6831
imp 6832 89
imp 6820 6833
imp 6671 6834
imp 2675 6835
imp 4001 6836
* 549 549
* 6838 1
= 6839 5
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 3995 89
imp 6844 6845
imp 6846 89
imp 6847 89
imp 3809 6848
imp 6849 89
imp 6353 6850
imp 6701 6851
imp 3724 6852
imp 3722 6853
all 6854
= 59 1361
imp 6856 89
all 6857
imp 6858 89
= 1 720
imp 846 6860
imp 6859 6861
all 6862
imp 6863 89
imp 5854 6864
imp 6865 89
* 720 720
* 6867 1
= 6868 5
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 3716 89
imp 6873 6874
imp 6875 89
imp 6876 89
imp 5859 6877
imp 6878 89
imp 6353 6879
imp 6715 6880
imp 2362 6881
imp 6866 6882
all 6883
all 6884
spec 6377 142 6628
spec 6885 127 6886
spec 6855 17 6887
spec 6837 5 6888
mp 4557 6889 6628
mp 2406 6890 6628
mp 5824 6891 6628
mp 6603 6892 6628
mp 6647 6779 6893
intro 6894
intro 6895
intro 6896
intro 6897
intro 6898
gen 6899
gen 6900
gen 6901
gen 6902
gen 6903
mp 6624 6635 6904
intro 6905
imp 6512 89
all 6907
spec 6410 127 6628
= 394 51
imp 6910 845
imp 6910 89
imp 3994 89
imp 409 6913
imp 758 6914
all 6915
imp 6916 89
imp 3617 6917
imp 6918 89
imp 6919 89
imp 758 6920
imp 6921 89
imp 6912 6922
imp 6923 89
imp 6911 6924
imp 6925 89
imp 6926 4551
spec 6524 142 6628
mp 4557 6928 6628
spec 6927 1 6929
mp 6512 6930 6628
imp 6672 6412
imp 3477 6675
imp 758 6933
all 6934
imp 6935 89
imp 3613 6936
imp 6937 89
imp 6938 89
imp 2405 6939
imp 6940 89
imp 6674 6941
imp 6942 89
imp 6932 6943
imp 6944 89
imp 6926 3524
imp 6945 6946
imp 6671 6947
= 1784 1978
imp 6949 89
all 6950
imp 6951 89
+ 1983 549
= 17 6953
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 6952 6958
imp 6959 89
imp 6960 89
imp 4562 6961
imp 6962 89
imp 6963 89
imp 1134 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6496 843
= 70 394
imp 6974 89
all 6975
imp 6976 89
imp 453 6499
imp 758 6978
all 6979
imp 6980 89
imp 6977 6981
imp 6982 89
imp 6983 89
imp 863 6984
imp 6985 89
imp 6498 6986
imp 6987 89
imp 6973 6988
imp 6989 89
= 542 51
imp 6991 845
imp 6991 89
imp 3715 89
imp 409 6994
imp 758 6995
all 6996
imp 6997 89
imp 3994 6998
imp 6999 89
imp 7000 89
imp 758 7001
imp 7002 89
imp 6993 7003
imp 7004 89
imp 6992 7005
imp 7006 89
imp 7007 119
imp 6990 7008
imp 6972 7009
all 7010
imp 1937 3747
all 7012
all 7013
imp 7014 1957
imp 7015 89
imp 7016 89
imp 1134 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
= 549 51
imp 7026 845
imp 7026 89
imp 6859 89
imp 409 7029
imp 758 7030
all 7031
imp 7032 89
imp 3715 7033
imp 7034 89
imp 7035 89
imp 758 7036
imp 7037 89
imp 7028 7038
imp 7039 89
imp 7027 7040
imp 7041 89
imp 7042 119
imp 6495 7043
imp 7025 7044
all 7045
all 7046
imp 5960 4970
imp 7048 89
imp 7049 89
imp 1134 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
= 720 51
imp 7059 845
imp 7059 89
= 59 1797
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 409 7066
imp 758 7067
all 7068
imp 7069 89
imp 6859 7070
imp 7071 89
imp 7072 89
imp 758 7073
imp 7074 89
imp 7061 7075
imp 7076 89
imp 7060 7077
imp 7078 89
imp 7079 119
imp 6495 7080
imp 7058 7081
all 7082
all 7083
all 7084
imp 207 7085
spec 6520 142 6628
spec 7086 127 7087
mp 2406 7088 6628
spec 7047 17 7089
spec 7011 5 7090
spec 6948 1 7091
mp 5824 7092 6628
mp 6495 7093 6628
mp 6512 7094 6628
subst 3524 1 142 6931 7095
mp 6641 6628 7096
intro 7097
gen 7098
mp 6908 6909 7099
intro 7100
dne 7101
intro 7102
intro 7103
gen 7104
gen 7105
intro 7106
intro 7107
gen 7108
gen 7109
mp 6533 6906 7110
intro 7111
spec 229 1 6628
spec 228 5 7113
imp 6418 294
imp 6688 219
all 7116
imp 446 7117
imp 758 7118
spec 6423 5 6628
spec 7119 5 7120
mp 863 6628 6628
intro 7122
intro 7123
mp 1048 6628 7124
intro 7125
dne 7126
mp 863 7121 7127
spec 92 5 6628
mp 1071 7128 7129
spec 7115 1 7130
mp 6407 7131 6628
mp 219 7114 7132
spec 804 1 6628
spec 803 5 7134
spec 867 1 6628
spec 866 5 7136
imp 6418 446
spec 6430 5 6628
spec 7138 1 7139
mp 6407 7140 6628
mp 298 7137 7141
mp 6404 6628 6628
intro 7143
intro 7144
mp 6406 6628 7145
intro 7146
dne 7147
= 754 51
imp 7149 89
all 7150
imp 7151 89
spec 196 51 6628
subst 758 5 51 6628 7127
mp 7152 7153 7154
intro 7155
mp 844 7148 7156
mp 758 6628 6628
intro 7158
intro 7159
mp 1103 7157 7160
intro 7161
dne 7162
mp 758 7142 7163
mp 409 7164 6628
mp 1049 7165 6628
intro 7166
mp 993 7135 7167
mp 123 7133 7168
intro 7169
gen 7170
intro 7171
gen 7172
mp 6525 7112 7173
intro 7174
imp 294 3524
imp 136 7176
spec 229 5 6628
spec 7177 1 7178
imp 6512 219
all 7180
imp 527 7181
imp 758 7182
spec 6423 17 6628
spec 7183 1 7184
imp 6926 853
spec 6427 142 6628
mp 6498 7187 6628
spec 7186 1 7188
mp 6512 7189 6628
mp 852 7190 7160
intro 7191
dne 7192
mp 758 7185 7193
= 2475 127
imp 7195 89
all 7196
imp 7197 89
= 70 542
imp 7199 89
all 7200
imp 7201 89
imp 2719 792
imp 7202 7203
spec 800 1 6628
spec 799 142 7205
spec 7204 17 7206
imp 6926 3617
spec 6430 142 6628
spec 7208 1 7209
mp 6512 7210 6628
mp 398 7207 7211
imp 5040 1477
all 7213
all 7214
= 1784 5044
imp 7216 89
all 7217
imp 7218 89
+ 5049 549
= 17 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7219 7225
imp 7226 89
imp 7227 89
imp 7215 7228
imp 7229 89
imp 7230 89
imp 1134 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 5040 2458
all 7240
all 7241
+ 1976 1
= 7243 5044
imp 7244 89
all 7245
imp 7246 89
+ 5049 720
= 17 7248
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 7247 7253
imp 7254 89
imp 7255 89
imp 7242 7256
imp 7257 89
imp 7258 89
imp 1134 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 2507 2719
imp 7267 7268
imp 1598 7269
= 246 542
imp 7271 89
all 7272
imp 7273 89
imp 5040 2649
all 7275
all 7276
imp 7277 6214
imp 7278 89
imp 7279 89
imp 1134 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 4573 792
imp 7288 7289
imp 7274 7290
all 7291
imp 5040 3747
all 7293
all 7294
imp 7295 6214
imp 7296 89
imp 7297 89
imp 1134 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 3961 792
imp 7306 7307
imp 523 7308
all 7309
all 7310
imp 5960 1561
imp 7312 89
imp 7313 89
imp 1134 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 5845 792
imp 7322 7323
imp 147 7324
all 7325
all 7326
all 7327
spec 1593 142 6628
spec 7328 51 7329
spec 7311 127 7330
spec 7292 142 7331
spec 7270 17 7332
= 0 127
imp 7334 89
= 2 142
imp 7336 89
all 7337
imp 7338 89
= 0 1
imp 7340 89
imp 7341 259
imp 112 7342
spec 225 0 6628
spec 7343 127 7344
spec 112 127 6628
mp 7339 7345 7346
refl 0
law 7348
subst 206 0 127 6628 7349
mp 2393 6628 7350
intro 7351
mp 7335 7347 7352
mp 389 7333 7353
spec 5069 142 6628
mp 7239 7354 7355
mp 5824 7356 6628
mp 7198 7212 7357
mp 446 7194 7358
spec 7116 5 7359
mp 6495 7360 6628
mp 123 7179 7361
imp 6926 294
imp 7007 219
all 7364
imp 3617 7365
imp 758 7366
spec 6423 142 6628
spec 7367 5 7368
imp 6688 853
spec 6427 17 6628
= 2475 51
imp 7372 89
all 7373
imp 7374 89
spec 1629 142 6628
subst 2719 17 51 6628 7357
mp 7375 7376 7377
mp 6496 6628 7378
intro 7379
mp 6414 7371 7380
spec 7370 5 7381
mp 6495 7382 6628
mp 1048 7383 7124
intro 7384
dne 7385
mp 863 7369 7386
= 268 542
imp 7388 89
all 7389
imp 7390 89
imp 796 7391
imp 2507 7392
imp 713 2649
all 7394
all 7395
imp 7396 1306
imp 7397 89
imp 7398 89
imp 1134 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
= 2363 549
imp 7408 89
all 7409
imp 7410 89
imp 2367 7411
imp 7407 7412
all 7413
imp 2479 7198
imp 1317 7415
all 7416
all 7417
imp 2768 7418
spec 6155 5 6628
spec 7419 142 7420
mp 1049 7421 7383
spec 7414 127 7422
spec 7393 17 7423
mp 5824 7424 6628
imp 6688 527
spec 6430 17 6628
spec 7426 5 7427
mp 6495 7428 6628
mp 6482 7425 7429
mp 6977 7387 7430
spec 7363 1 7431
mp 6512 7432 6628
mp 219 7362 7433
mp 119 6628 7434
intro 7435
mp 6478 6628 6628
intro 7437
intro 7438
mp 6494 6628 7439
intro 7440
dne 7441
imp 1542 6447
all 7443
all 7444
= 754 1547
imp 7446 89
all 7447
imp 7448 89
+ 1552 51
= 17 7450
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 7449 7455
imp 7456 89
imp 7457 89
imp 7445 7458
imp 7459 89
imp 7460 89
imp 1134 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7445 4970
imp 7470 89
imp 7471 89
imp 1134 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 2206 6447
all 7481
all 7482
imp 7483 6660
imp 7484 89
imp 7485 89
imp 1134 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7483 2496
imp 7495 89
imp 7496 89
imp 1134 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 7505 6157
imp 7494 7506
imp 1972 6447
all 7508
all 7509
imp 7510 1992
imp 7511 89
imp 7512 89
imp 1134 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 7510 4539
imp 7522 89
imp 7523 89
imp 1134 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 119
imp 7521 7533
all 7534
imp 1244 6447
all 7536
all 7537
imp 7538 1444
imp 7539 89
imp 7540 89
imp 1134 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7538 1279
imp 7550 89
imp 7551 89
imp 1134 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 119
imp 7549 7561
all 7562
all 7563
spec 1460 51 6628
spec 7564 127 7565
spec 7535 17 7566
spec 7507 51 7567
imp 2206 1338
all 7569
all 7570
imp 7571 6660
imp 7572 89
imp 7573 89
imp 1134 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
subst 7582 142 51 6628 6628
mp 7480 7568 7583
spec 6476 127 6628
mp 7469 7584 7585
mp 6412 7442 7586
refl 5
law 7588
subst 1043 5 51 7587 7589
mp 6497 6628 6628
intro 7591
intro 7592
mp 6511 6628 7593
intro 7594
dne 7595
mp 6496 7596 6628
subst 119 51 5 7590 7597
subst 847 1 5 7598 6731
mp 119 6628 7599
intro 7600
mp 6498 7436 7601
intro 7602
dne 7603
intro 7604
intro 7605
intro 7606
gen 7607
gen 7608
gen 7609
intro 7610
gen 7611
gen 7612
mp 6521 7175 7613
intro 7614
= 184 593
imp 7616 89
all 7617
imp 7618 89
imp 7619 6447
all 7620
all 7621
* 915 5
s 7623
= 754 7624
imp 7625 89
all 7626
imp 7627 89
* 1 7624
+ 7629 51
= 17 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 7628 7635
imp 7636 89
imp 7637 89
imp 7622 7638
imp 7639 89
imp 7640 89
imp 1134 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 6476 7649
all 7650
imp 1138 6447
all 7652
all 7653
imp 7654 1342
imp 7655 89
imp 7656 89
imp 1134 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
ind 6476
spec 1353 51 6628
mp 7665 7666 7667
imp 1193 6447
all 7669
all 7670
imp 7671 1229
imp 7672 89
imp 7673 89
imp 1134 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
spec 56 51 6628
imp 713 6447
all 7684
all 7685
imp 7686 1306
imp 7687 89
imp 7688 89
imp 1134 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
* 127 51
s 7698
+ 7699 1
= 7700 1215
imp 7701 89
all 7702
imp 7703 89
+ 1220 7698
= 17 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 7704 7710
imp 7711 89
imp 7712 89
imp 7671 7713
imp 7714 89
imp 7715 89
imp 1134 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7697 7724
all 7725
spec 1425 51 6628
spec 7726 1 7727
spec 7725 51 7728
mp 6476 7729 6628
subst 7682 875 51 7683 7730
intro 7731
gen 7732
mp 7651 7668 7733
mp 6477 7615 7734
intro 7735
mp 844 7148 6628
mp 1101 6628 6628
intro 7738
intro 7739
mp 1103 7737 7740
intro 7741
dne 7742
mp 298 6628 6628
intro 7744
intro 7745
mp 1100 7743 7746
intro 7747
dne 7748
mp 298 6628 7749
intro 7750
mp 6403 6628 6628
intro 7752
intro 7753
mp 6406 6628 7754
intro 7755
dne 7756
mp 843 7757 6628
subst 847 1 51 7758 6731
spec 97 5 6628
subst 446 51 1 7759 7760
mp 298 6628 7761
intro 7762
mp 844 7751 7763
intro 7764
dne 7765
intro 7766
gen 7767
gen 7768
mp 6431 7736 7769
intro 7770
imp 6395 853
spec 1106 5 6628
spec 7772 1 7773
mp 1104 7774 7737
intro 7775
gen 7776
intro 7777
gen 7778
mp 6428 7771 7779
intro 7780
spec 1097 1 6628
mp 1094 6628 6628
intro 7783
intro 7784
mp 1096 7782 7785
intro 7786
dne 7787
mp 6488 6628 6628
intro 7789
intro 7790
mp 6490 6628 7791
intro 7792
dne 7793
mp 6485 6628 6628
intro 7795
intro 7796
mp 6487 7794 7797
intro 7798
dne 7799
spec 6484 1 7800
mp 758 7801 6628
mp 409 7802 6628
imp 796 792
imp 6482 7804
spec 799 5 7205
spec 7805 17 7806
mp 298 7807 6628
mp 6482 7808 6628
mp 446 7803 7809
intro 7810
intro 7811
intro 7812
gen 7813
mp 1089 7158 7814
intro 7815
mp 1092 7788 7816
intro 7817
mp 1061 6628 6628
intro 7819
intro 7820
mp 1100 6628 7821
intro 7822
dne 7823
mp 1061 7818 7824
intro 7825
mp 1100 6628 7746
intro 7827
dne 7828
mp 298 7826 7829
intro 7830
mp 1103 6628 7740
intro 7832
dne 7833
mp 1101 7831 7834
intro 7835
mp 1103 6628 7160
intro 7837
dne 7838
mp 758 7836 7839
intro 7840
mp 1104 7841 6628
intro 7842
gen 7843
gen 7844
mp 1107 7781 7845
intro 7846
= 695 5
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 7852 294
spec 804 5 6628
spec 7853 1 7854
mp 6392 6628 6628
intro 7856
intro 7857
mp 6394 6628 7858
intro 7859
dne 7860
mp 6389 6628 6628
intro 7862
intro 7863
mp 6391 7861 7864
intro 7865
dne 7866
spec 6388 5 7867
mp 863 7868 6628
mp 201 7869 6628
mp 6482 7870 6628
intro 7871
mp 6415 6628 6628
intro 7873
intro 7874
mp 6417 6628 7875
intro 7876
dne 7877
mp 6414 7878 6628
mp 6395 7872 7879
intro 7880
mp 802 7855 7881
mp 219 6628 7882
intro 7883
mp 6413 6628 6628
intro 7885
intro 7886
mp 6417 6628 7887
intro 7888
dne 7889
mp 6412 7890 6628
subst 847 1 51 7891 6731
= 246 747
imp 7893 89
all 7894
imp 7895 89
imp 758 259
imp 7896 7897
imp 123 259
imp 255 7899
all 7900
spec 140 51 6628
spec 7901 747 7902
spec 7898 5 7903
spec 117 51 6628
mp 7896 7904 7905
mp 863 7906 6628
subst 294 51 1 7892 7907
mp 219 6628 7908
intro 7909
mp 6414 7884 7910
intro 7911
dne 7912
intro 7913
gen 7914
intro 7915
intro 7916
gen 7917
gen 7918
mp 6424 7847 7919
intro 7920
spec 6401 1 6628
spec 6400 1 7922
= 51 1
imp 7924 89
imp 7925 758
imp 259 7926
spec 225 51 6628
spec 7927 1 7928
spec 7343 1 7344
spec 112 1 6628
mp 112 7930 7931
subst 206 0 1 6628 7349
mp 206 6628 7933
intro 7934
mp 7341 7932 7935
mp 259 7929 7936
refl 51
law 7938
subst 845 51 1 6628 7939
mp 845 6628 7940
intro 7941
mp 7925 7937 7942
mp 758 7923 7943
spec 92 1 6628
mp 92 7944 7945
imp 6418 89
all 7947
imp 7948 89
spec 7947 1 6628
mp 843 6628 6628
intro 7951
dne 7952
intro 7953
mp 6403 6628 7954
intro 6628
mp 6404 7955 7956
intro 7957
mp 6407 7950 7958
intro 7959
mp 7949 6628 7960
intro 7961
gen 7962
mp 6380 7946 7963
intro 7964
dne 7965
mp 6410 6628 7966
intro 7967
spec 6400 747 7922
spec 107 747 6628
mp 773 7969 7970
subst 847 1 0 6628 6731
* 747 0
= 7973 0
= 748 0
imp 7975 89
spec 7976 0 6628
= 7973 1
+ 51 51
* 7979 0
mul0 7979
law 7981
* 1 0
= 7973 7983
= 1 7979
= 7979 1
+ 51 0
s 7987
= 7988 208
add0 51
law 7990
refl 7988
law 7992
subst 7989 7987 51 7991 7993
addS 51 0
law 7995
subst 7986 7988 747 7994 7996
refl 7979
law 7998
subst 7985 7979 747 7997 7999
refl 7973
law 8001
subst 7984 747 7979 8000 8002
subst 7978 7980 0 7982 8003
mp 7974 7977 8004
intro 8005
subst 752 0 1 7972 8006
mp 752 7971 8007
mp 6380 8008 7963
intro 8009
dne 8010
mp 6410 6628 8011
intro 8012
mp 207 7968 8013
intro 8014
dne 8015
mp 6410 6628 8016
intro 8017
= 51 51
imp 845 8019
imp 6195 764
imp 758 8021
all 8022
imp 8023 89
imp 97 8024
imp 8025 89
imp 8026 89
imp 7152 8027
imp 8028 89
imp 846 8029
imp 8030 89
imp 8020 8031
imp 8032 89
spec 6408 51 6628
intro 7939
mp 8020 6628 8035
mp 845 6628 6628
intro 8037
dne 8038
intro 8039
mp 8030 8036 8040
intro 8041
mp 8033 8034 8042
intro 8043
mp 6410 6628 8044
intro 8045
mp 846 8018 8046
intro 8047
dne 8048
gen 8049
mp 6411 7921 8050
intro 8051
= 7 6
imp 8053 89
all 8054
imp 8055 89
= 7 183
imp 8057 89
all 8058
imp 8059 89
imp 8060 812
imp 758 8061
imp 6398 89
spec 6384 5 6628
mp 8063 8064 6628
spec 6389 208 8065
spec 8062 1 8066
mp 758 8067 6628
spec 107 208 6628
mp 8056 8068 8069
mp 298 8070 6628
intro 8071
dne 8072
intro 8073
intro 8074
gen 8075
gen 8076
mp 6402 8052 8077
intro 8078
all 8062
imp 1061 8080
all 8081
imp 2198 764
imp 758 8083
all 8084
ind 1061
spec 196 1 6628
imp 112 201
imp 1138 8088
imp 123 7851
imp 2021 8090
all 8091
spec 140 208 6628
spec 8092 0 8093
spec 8089 1 8094
mp 2198 8095 6628
mp 112 8096 7931
mp 195 8087 8097
intro 8098
intro 8099
intro 8100
gen 8101
mp 8085 8086 8102
imp 6684 89
all 8104
imp 8105 89
spec 8104 5 6628
spec 282 1 6628
spec 281 5 8108
mp 8060 8109 6628
mp 219 7114 8110
mp 993 7135 6628
mp 123 8111 8112
subst 758 1 5 8113 6628
mp 863 6628 8114
subst 527 1 5 8113 6628
mp 6482 6628 8116
mp 6485 8117 6628
intro 8118
mp 6488 8115 8119
intro 8120
mp 6491 8107 8121
intro 8122
mp 8106 6628 8123
mp 89 6628 8124
intro 8125
spec 6484 1 6628
mp 758 8127 6628
mp 409 8128 6628
mp 446 8129 6628
mp 89 6628 8130
intro 8131
mp 993 8126 8132
intro 8133
dne 8134
intro 8135
intro 8136
intro 8137
gen 8138
intro 8139
gen 8140
mp 8082 8103 8141
intro 8142
gen 8143
mp 6385 8079 8144
intro 8145
imp 6307 2719
imp 3566 8147
imp 255 8148
all 8149
all 8150
mp 6350 6628 6628
intro 8152
intro 8153
mp 6352 6628 8154
intro 8155
dne 8156
spec 6349 127 8157
imp 2050 3809
imp 1378 8159
imp 255 8160
all 8161
all 8162
imp 2781 8163
imp 4557 8164
imp 2050 5859
imp 1378 8166
imp 255 8167
all 8168
all 8169
imp 4886 8170
imp 4001 8171
all 8172
spec 6058 127 6628
spec 8173 17 8174
spec 8165 5 8175
mp 4132 8176 6628
mp 1455 8177 6628
mp 8151 8158 8178
mp 2367 6628 8179
imp 6827 89
imp 6307 8181
imp 8182 89
imp 8183 89
imp 3566 8184
imp 8185 89
imp 8186 89
imp 255 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 6844 89
imp 2050 8195
imp 8196 89
imp 8197 89
imp 1378 8198
imp 8199 89
imp 8200 89
imp 255 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 2406 8209
imp 2781 8210
imp 4557 8211
imp 6873 89
imp 2050 8213
imp 8214 89
imp 8215 89
imp 1378 8216
imp 8217 89
imp 8218 89
imp 255 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 984 8227
imp 4886 8228
imp 4001 8229
all 8230
spec 6112 127 6628
spec 8231 17 8232
spec 8212 5 8233
mp 4132 8234 6628
mp 1455 8235 6628
mp 2362 8236 6628
= 6822 127
imp 8238 89
all 8239
imp 8240 89
= 6839 142
imp 8242 89
all 8243
imp 8244 89
imp 2367 6843
imp 8245 8246
= 6868 17
imp 8248 89
all 8249
imp 8250 89
imp 792 6872
imp 8251 8252
all 8253
spec 800 6086 6628
spec 8254 17 8255
spec 8247 1 8256
mp 8241 8257 6628
= 1807 127
imp 8259 89
all 8260
imp 8261 89
imp 8262 206
= 128 394
imp 8264 89
all 8265
imp 8266 89
= 2061 720
imp 2919 2155
imp 8269 89
imp 8270 89
imp 8268 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8267 8285
imp 8286 89
imp 8263 8287
imp 8288 89
imp 8289 2367
imp 3508 8290
imp 523 8291
imp 6593 2479
imp 713 8293
imp 255 8294
all 8295
all 8296
imp 6815 527
all 8298
imp 8299 89
imp 8297 8300
mp 8297 6628 6628
intro 8302
intro 8303
mp 8301 6628 8304
intro 8305
dne 8306
spec 8296 5 8307
spec 8292 1 8308
mp 255 8309 6628
mp 3566 8310 6628
mp 6307 8311 6628
mp 796 8258 8312
mp 6826 6628 8313
intro 8314
mp 6827 6628 6628
intro 8316
intro 8317
mp 8182 6628 8318
intro 8319
dne 8320
mp 6827 8315 8321
intro 8322
mp 6307 6628 6628
intro 8324
intro 8325
mp 8182 6628 8326
intro 8327
dne 8328
mp 6307 8323 8329
intro 8330
mp 8183 6628 6628
intro 8332
intro 8333
mp 8185 6628 8334
intro 8335
dne 8336
mp 8183 8331 8337
intro 8338
mp 3566 6628 6628
intro 8340
intro 8341
mp 8185 6628 8342
intro 8343
dne 8344
mp 3566 8339 8345
intro 8346
mp 8186 6628 6628
intro 8348
intro 8349
mp 8188 6628 8350
intro 8351
dne 8352
mp 8186 8347 8353
intro 8354
mp 255 6628 6628
intro 8356
intro 8357
mp 8188 6628 8358
intro 8359
dne 8360
mp 255 8355 8361
intro 8362
mp 8189 8363 6628
mp 89 6628 8364
intro 8365
gen 8366
mp 8191 6628 8367
intro 8368
dne 8369
mp 89 6628 8370
intro 8371
gen 8372
mp 8194 8237 8373
intro 8374
dne 8375
intro 8376
mp 6364 6628 8377
imp 4886 3524
all 8379
imp 8380 89
imp 393 8381
imp 8382 89
imp 8383 89
all 8384
imp 2781 792
all 8386
imp 8385 89
imp 8387 8388
imp 8388 8387
imp 8390 89
imp 8389 8391
imp 2507 792
all 8393
imp 6018 89
all 8395
imp 8396 89
imp 7407 3524
all 8398
imp 8399 89
imp 8397 8400
imp 8401 89
imp 8402 89
all 8403
imp 8404 89
imp 8394 8405
imp 8405 8394
imp 8407 89
imp 8406 8408
imp 8409 89
imp 4557 8410
imp 2708 792
all 8412
imp 713 3747
all 8414
all 8415
imp 8416 1306
imp 8417 89
imp 8418 89
imp 1134 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 8427 3524
all 8428
imp 8429 89
imp 294 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8413 8435
imp 8435 8413
imp 8437 89
imp 8436 8438
imp 8439 89
imp 4001 8440
all 8441
spec 6190 127 6628
spec 8442 17 8443
spec 8411 1 8444
mp 4132 8445 6628
mp 8389 6628 6628
intro 8447
intro 8448
mp 8392 8446 8449
intro 8450
dne 8451
imp 2507 6157
imp 6671 8453
imp 4573 119
imp 6701 8455
all 8456
imp 3961 119
imp 6715 8458
all 8459
all 8460
spec 1460 142 6628
spec 8461 127 8462
spec 8457 17 8463
spec 8454 1 8464
mp 5824 8465 6628
mp 2781 8466 6628
imp 6820 527
imp 2361 8468
spec 6356 17 6628
spec 8469 5 8470
mp 2405 8471 6628
mp 6603 8472 6628
subst 796 17 1 8467 8473
intro 8474
gen 8475
mp 8387 8452 8476
imp 4886 89
all 8478
imp 7407 89
all 8480
imp 8481 89
spec 1430 142 6628
spec 8482 1 8483
imp 6593 8213
imp 8485 89
imp 8486 89
imp 713 8487
imp 8488 89
imp 8489 89
imp 255 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
* 1361 1361
* 8498 1
= 8499 5
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
imp 8504 89
imp 2050 8505
imp 8506 89
imp 8507 89
imp 1378 8508
imp 8509 89
imp 8510 89
imp 255 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 3724 8519
imp 4573 8520
imp 3722 8521
* 1797 1797
* 8523 1
= 8524 5
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8529 89
imp 2050 8530
imp 8531 89
imp 8532 89
imp 1378 8533
imp 8534 89
imp 8535 89
imp 255 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 984 8544
imp 8427 8545
imp 6866 8546
all 8547
spec 6112 394 6628
spec 8548 142 8549
spec 8522 127 8550
mp 4001 8551 6628
mp 6671 8552 6628
mp 2675 8553 6628
= 6868 394
imp 8555 89
all 8556
imp 8557 89
= 8499 542
imp 8559 89
all 8560
imp 8561 89
imp 2719 8503
imp 8562 8563
= 8524 17
imp 8565 89
all 8566
imp 8567 89
imp 792 8528
imp 8568 8569
all 8570
spec 800 6838 6628
spec 8571 142 8572
spec 8564 1 8573
mp 8558 8574 6628
= 695 549
imp 8576 89
all 8577
imp 8578 89
= 1784 127
imp 8580 89
all 8581
imp 8582 89
imp 8583 206
= 128 549
imp 8585 89
all 8586
imp 8587 89
= 2061 1797
imp 1836 2155
imp 8590 89
imp 8591 89
imp 8589 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8588 8606
imp 8607 89
imp 8584 8608
imp 8609 89
imp 8610 2719
imp 8579 8611
imp 523 8612
= 7243 17
imp 8614 89
all 8615
imp 8616 89
imp 8617 206
= 25 720
imp 8619 89
all 8620
imp 8621 89
= 1931 1933
= 184 5642
imp 8624 89
all 8625
imp 8626 89
imp 8627 1649
all 8628
all 8629
s 1837
* 8631 5
s 8632
= 1807 8633
imp 8634 89
all 8635
imp 8636 89
* 1 8633
+ 8638 394
= 17 8639
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 8637 8644
imp 8645 89
imp 8646 89
imp 8630 8647
imp 8648 89
imp 8649 89
imp 1134 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 2029
imp 8659 89
imp 8660 89
imp 8623 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8622 8675
imp 8676 89
imp 8618 8677
imp 8678 89
imp 8679 3809
imp 1542 8680
imp 255 8681
all 8682
all 8683
= 5571 17
imp 8685 89
all 8686
imp 8687 89
imp 8688 206
= 25 1361
imp 8690 89
all 8691
imp 8692 89
= 1931 1845
v n17
= 184 8695
imp 8696 89
all 8697
imp 8698 89
imp 8699 1649
all 8700
all 8701
s 1799
* 8703 5
s 8704
= 1807 8705
imp 8706 89
all 8707
imp 8708 89
* 1 8705
+ 8710 394
= 17 8711
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 8709 8716
imp 8717 89
imp 8718 89
imp 8702 8719
imp 8720 89
imp 8721 89
imp 1134 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 2029
imp 8731 89
imp 8732 89
imp 8694 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 8693 8747
imp 8748 89
imp 8689 8749
imp 8750 89
imp 8751 796
imp 2206 8752
imp 255 8753
all 8754
all 8755
imp 8756 3617
all 8757
imp 8758 89
imp 8684 8759
mp 8684 6628 6628
intro 8761
intro 8762
mp 8760 6628 8763
intro 8764
dne 8765
spec 8683 5 8766
spec 8613 1 8767
mp 255 8768 6628
mp 713 8769 6628
mp 6593 8770 6628
mp 2479 8575 8771
mp 6872 6628 8772
intro 8773
mp 6873 6628 6628
intro 8775
intro 8776
mp 8485 6628 8777
intro 8778
dne 8779
mp 6873 8774 8780
intro 8781
mp 6593 6628 6628
intro 8783
intro 8784
mp 8485 6628 8785
intro 8786
dne 8787
mp 6593 8782 8788
intro 8789
mp 8486 6628 6628
intro 8791
intro 8792
mp 8488 6628 8793
intro 8794
dne 8795
mp 8486 8790 8796
intro 8797
mp 713 6628 6628
intro 8799
intro 8800
mp 8488 6628 8801
intro 8802
dne 8803
mp 713 8798 8804
intro 8805
mp 8489 6628 6628
intro 8807
intro 8808
mp 8491 6628 8809
intro 8810
dne 8811
mp 8489 8806 8812
intro 8813
mp 8491 6628 8358
intro 8815
dne 8816
mp 255 8814 8817
intro 8818
mp 8492 8819 6628
mp 89 6628 8820
intro 8821
gen 8822
mp 8494 6628 8823
intro 8824
dne 8825
mp 89 6628 8826
intro 8827
gen 8828
mp 8497 8554 8829
intro 8830
dne 8831
intro 8832
imp 2708 6157
spec 8834 1 6628
mp 4886 8835 6628
refl 17
law 8837
subst 2762 17 1 8836 8838
= 184 747
imp 8840 89
all 8841
imp 8842 89
imp 8843 2458
all 8844
all 8845
s 6867
+ 8847 1
* 759 5
s 8849
= 8848 8850
imp 8851 89
all 8852
imp 8853 89
* 1 8850
+ 8855 6867
= 17 8856
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
imp 8854 8861
imp 8862 89
imp 8863 89
imp 8846 8864
imp 8865 89
imp 8866 89
imp 1134 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8843 2649
all 8876
all 8877
s 8498
+ 8879 1
= 8880 8850
imp 8881 89
all 8882
imp 8883 89
+ 8855 8498
= 17 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 8884 8890
imp 8891 89
imp 8892 89
imp 8878 8893
imp 8894 89
imp 8895 89
imp 1134 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 2708 6843
imp 8904 8905
imp 2405 8906
imp 8843 3747
all 8908
all 8909
= 592 8850
imp 8911 89
all 8912
imp 8913 89
+ 8855 142
= 17 8915
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 8914 8920
imp 8921 89
imp 8922 89
imp 8910 8923
imp 8924 89
imp 8925 89
imp 1134 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 3800 792
imp 8934 8935
imp 2361 8936
all 8937
imp 8843 5567
all 8939
all 8940
imp 8941 8923
imp 8942 89
imp 8943 89
imp 1134 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 7323
imp 2405 8953
all 8954
all 8955
* 5 1837
s 8957
+ 8958 1
= 8959 1144
imp 8960 89
all 8961
imp 8962 89
+ 1149 8957
= 142 8964
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 8963 8969
imp 8970 89
imp 355 8971
imp 1542 8972
all 8973
all 8974
imp 8975 1561
imp 8976 89
imp 8977 89
imp 1134 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 1244 8972
all 8987
all 8988
imp 8989 1279
imp 8990 89
imp 8991 89
imp 1134 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
imp 9000 792
imp 8986 9001
imp 147 9002
all 9003
all 9004
all 9005
spec 1593 394 6628
spec 9006 747 9007
spec 8956 5 9008
spec 8938 6086 9009
spec 8907 1 9010
= 51 5
imp 9012 89
spec 7927 5 7928
= 0 5
imp 9015 89
= 2 17
imp 9017 89
all 9018
imp 9019 89
spec 7343 5 7344
spec 112 5 6628
mp 9020 9021 9022
subst 206 0 5 6628 7349
mp 983 6628 9024
intro 9025
mp 9016 9023 9026
mp 255 9014 9027
subst 845 51 5 6628 7939
mp 843 6628 9029
intro 9030
mp 9013 9028 9031
mp 863 9011 9032
imp 7277 5058
imp 9034 89
imp 9035 89
imp 1134 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
* 127 1361
s 9045
+ 9046 1
= 9047 8850
imp 9048 89
all 9049
imp 9050 89
+ 8855 9045
= 17 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 9051 9057
imp 9058 89
imp 9059 89
imp 8878 9060
imp 9061 89
imp 9062 89
imp 1134 9063
imp 9064 89
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 9044 9071
imp 1193 3747
all 9073
all 9074
* 127 1797
s 9076
+ 9077 1
= 9078 1215
imp 9079 89
all 9080
imp 9081 89
+ 1220 9076
= 17 9083
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
imp 9082 9088
imp 9089 89
imp 9090 89
imp 9075 9091
imp 9092 89
imp 9093 89
imp 1134 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 8427 9102
all 9103
spec 1425 394 6628
spec 9104 51 9105
spec 9072 394 9106
spec 5069 394 6628
mp 7267 9107 9108
mp 8875 9033 9109
mp 4886 9110 6628
subst 6843 1 17 8839 9111
mp 8241 8833 9112
mp 89 6628 9113
intro 9114
gen 9115
mp 8479 8484 9116
intro 9117
dne 9118
intro 9119
dne 9120
mp 6641 6628 9121
intro 9122
imp 541 1477
all 9124
all 9125
= 1784 6451
imp 9127 89
all 9128
imp 9129 89
+ 6456 549
= 17 9131
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 9130 9136
imp 9137 89
imp 9138 89
imp 9126 9139
imp 9140 89
imp 9141 89
imp 1134 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
spec 8379 142 6628
imp 541 2458
all 9152
all 9153
= 7243 6451
imp 9155 89
all 9156
imp 9157 89
+ 6456 720
= 17 9159
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 9158 9164
imp 9165 89
imp 9166 89
imp 9154 9167
imp 9168 89
imp 9169 89
imp 1134 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
subst 847 1 51 6628 6731
subst 9178 51 1 9179 7355
mp 9150 9151 9180
mp 6641 6628 9181
intro 9182
mp 846 9123 9183
intro 9184
dne 9185
mp 6641 6628 9186
intro 9187
= 51 142
imp 758 7925
spec 204 51 6628
spec 9190 142 9191
mp 1611 6628 6628
intro 9193
intro 9194
mp 4556 6628 9195
intro 9196
dne 9197
mp 1611 9192 9198
refl 142
law 9200
subst 4551 142 51 6628 9201
mp 9189 9199 9202
intro 9203
imp 6343 3809
imp 541 9205
imp 255 9206
all 9207
all 9208
mp 6600 6628 6628
intro 9210
intro 9211
mp 6602 6628 9212
intro 9213
dne 9214
spec 6599 142 9215
imp 2507 8170
imp 4001 9217
* 1361 1
= 9219 5
imp 9220 89
all 9221
imp 9222 89
imp 2050 9223
imp 1378 9224
imp 255 9225
all 9226
all 9227
imp 7407 9228
imp 3722 9229
all 9230
spec 6058 142 6628
spec 9231 127 9232
spec 9218 17 9233
mp 4557 9234 6628
mp 5824 9235 6628
mp 9209 9216 9236
subst 2719 5 51 6628 9237
mp 7375 7376 9238
mp 6496 9204 9239
intro 9240
imp 9126 6465
imp 9242 89
imp 9243 89
imp 1134 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
spec 8379 51 6628
imp 9154 6465
imp 9254 89
imp 9255 89
imp 1134 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
spec 1353 142 6628
subst 9264 0 1 7972 9265
mp 9252 9253 9266
mp 843 9241 9267
intro 9268
dne 9269
mp 6641 6628 9270
intro 9271
mp 207 9188 9272
intro 9273
dne 9274
intro 9275
mp 8380 6628 6628
intro 9277
intro 9278
mp 8382 6628 9279
intro 9280
dne 9281
mp 8380 9276 9282
intro 9283
mp 393 6628 6628
intro 9285
intro 9286
mp 8382 6628 9287
intro 9288
dne 9289
mp 393 9284 9290
intro 9291
mp 8383 9292 6628
mp 6641 6628 9293
intro 9294
gen 9295
mp 8385 8477 9296
intro 9297
dne 9298
mp 2762 8378 9299
intro 9300
mp 6367 8180 9301
intro 9302
intro 9303
imp 1138 1260
all 9305
all 9306
imp 9307 1342
imp 9308 89
imp 9309 89
imp 1134 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 1138 1477
all 9319
all 9320
imp 9321 1342
imp 9322 89
imp 9323 89
imp 1134 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 2781 758
imp 9332 9333
imp 389 9334
imp 1611 9335
imp 1138 2458
all 9337
all 9338
imp 9339 2249
imp 9340 89
imp 9341 89
imp 1134 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 2507 201
imp 9350 9351
imp 1598 9352
imp 2674 9353
all 9354
imp 1138 2649
all 9356
all 9357
imp 9358 2249
imp 9359 89
imp 9360 89
imp 1134 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 2708 201
imp 9369 9370
imp 523 9371
imp 3711 9372
all 9373
all 9374
imp 3789 1561
imp 9376 89
imp 9377 89
imp 1134 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
imp 3961 201
imp 9386 9387
imp 937 9388
imp 5854 9389
all 9390
all 9391
all 9392
spec 1619 127 6628
spec 9393 0 9394
spec 9375 17 9395
spec 9355 51 9396
spec 9336 5 9397
mp 2361 6628 6628
intro 9399
intro 9400
mp 4131 6628 9401
intro 9402
dne 9403
mp 2361 9398 9404
= 0 17
imp 9406 89
= 2 127
imp 9408 89
all 9409
imp 9410 89
spec 7343 17 7344
spec 112 17 6628
mp 9411 9412 9413
subst 206 0 17 6628 7349
mp 2349 6628 9415
intro 9416
mp 9407 9414 9417
mp 523 9405 9418
spec 1353 127 6628
mp 9318 9419 9420
mp 1455 9421 6628
mp 863 9304 9422
intro 9423
intro 9424
intro 9425
intro 9426
gen 9427
gen 9428
gen 9429
gen 9430
mp 6378 8146 9431
intro 9432
= 695 51
imp 9434 89
all 9435
imp 9436 89
imp 9437 206
= 6197 542
imp 1968 6228
imp 9440 89
imp 9441 89
imp 9439 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
all 9454
imp 9455 89
imp 523 9456
imp 9457 89
imp 9438 9458
imp 9459 89
imp 9460 89
all 9461
imp 6307 89
all 9463
imp 9464 89
spec 3258 5 6628
spec 9465 51 9466
= 592 51
imp 9468 89
all 9469
imp 9470 89
imp 9471 206
= 6197 549
imp 2097 6228
imp 9474 89
imp 9475 89
imp 9473 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 389 9490
imp 9491 89
imp 9472 9492
imp 9493 89
imp 9494 2762
spec 6275 17 6628
spec 9495 1 9496
mp 9460 9497 6628
= 246 51
imp 9499 89
all 9500
imp 9501 89
imp 9494 796
imp 2361 9503
imp 9502 9504
mp 6538 6628 6628
intro 9506
intro 9507
mp 6602 6628 9508
intro 9509
dne 9510
spec 6537 51 9511
spec 9505 1 9512
spec 250 0 6628
mp 9502 9513 9514
mp 2405 9515 6628
mp 9460 9516 6628
subst 796 1 17 9498 9517
mp 6482 6628 9518
intro 9519
gen 9520
mp 9462 9467 9521
intro 9522
dne 9523
intro 9524
intro 9525
gen 9526
gen 9527
mp 6357 9433 9528
intro 9529
imp 5040 983
imp 6225 2127
imp 9532 89
imp 9533 89
imp 2838 9534
imp 9535 89
imp 9536 89
imp 6252 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 255 9551
imp 9552 89
imp 9531 9553
imp 9554 89
imp 9437 983
imp 1968 9534
imp 9557 89
imp 9558 89
imp 9439 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 523 9573
imp 9574 89
imp 9556 9575
imp 9576 89
imp 9460 119
imp 9577 9578
imp 9471 983
imp 2097 9534
imp 9581 89
imp 9582 89
imp 9473 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 389 9597
imp 9598 89
imp 9580 9599
imp 9600 89
imp 9494 119
imp 9601 9602
all 9603
imp 8262 983
imp 2919 2130
imp 9606 89
imp 9607 89
imp 8268 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 8267 9622
imp 9623 89
imp 9605 9624
imp 9625 89
imp 8289 119
imp 9626 9627
all 9628
all 9629
spec 2181 5 6628
spec 9630 51 9631
spec 9604 1 9632
spec 9579 5 9633
mp 6273 9634 6628
spec 6249 5 6628
mp 9555 9635 9636
intro 9637
gen 9638
gen 9639
mp 6276 9530 9640
intro 9641
s 6
+ 9643 1
= 9644 51
imp 9645 89
all 9646
imp 9647 89
= 208 0
imp 9648 9649
= 6197 591
= 184 1941
imp 9652 89
all 9653
imp 9654 89
imp 9655 1649
all 9656
all 9657
s 1783
* 9659 5
s 9660
= 1807 9661
imp 9662 89
all 9663
imp 9664 89
* 1 9661
+ 9666 394
= 17 9667
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
imp 9665 9672
imp 9673 89
imp 9674 89
imp 9658 9675
imp 9676 89
imp 9677 89
imp 1134 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
* 59 591
= 9687 17
imp 9688 89
imp 1900 9689
imp 9690 89
imp 9691 89
imp 6225 9692
imp 9693 89
imp 9694 89
imp 9686 9695
imp 9696 89
imp 9697 89
imp 9651 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 250 9712
imp 9713 89
imp 9650 9714
imp 9715 89
imp 6249 9716
all 9717
imp 9502 2598
= 246 0
imp 9720 89
all 9721
imp 9722 89
= 6197 0
= 1807 1121
imp 9725 89
all 9726
imp 9727 89
+ 1126 394
= 17 9729
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 9728 9734
imp 9735 89
imp 9736 89
imp 1652 9737
imp 9738 89
imp 9739 89
imp 1134 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 6225 2844
imp 9749 89
imp 9750 89
imp 9748 9751
imp 9752 89
imp 9753 89
imp 9724 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9723 9768
imp 9769 89
imp 9719 9770
imp 9771 89
ind 6249
imp 259 2598
= 2293 0
imp 9748 2847
imp 9776 89
imp 9777 89
imp 9775 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 3272 9792
imp 9793 89
imp 9774 9794
imp 9795 89
imp 259 9796
spec 2870 0 6628
spec 9797 51 9798
spec 107 51 6628
mp 9502 9799 9800
mp 9772 9773 9801
+ 1142 1
= 9803 51
imp 9804 89
all 9805
imp 9806 89
imp 9807 206
= 246 183
imp 9809 89
all 9810
imp 9811 89
= 6197 593
= 1807 4614
imp 9814 89
all 9815
imp 9816 89
+ 4619 394
= 17 9818
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9817 9823
imp 9824 89
imp 9825 89
imp 4611 9826
imp 9827 89
imp 9828 89
imp 1134 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9837 6228
imp 9838 89
imp 9839 89
imp 9813 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 9812 9854
imp 9855 89
imp 9808 9856
imp 9857 89
= 1 6
= 6 1
spec 15 1 6628
spec 14 51 9861
+ 5 51
= 1 9863
= 9863 1
+ 1 0
s 9866
+ 5 0
s 9868
= 9869 208
add0 1
law 9871
refl 9867
law 9873
subst 9870 9866 1 9872 9874
addS 1 0
law 9876
subst 9865 9867 208 9875 9877
refl 5095
law 9879
subst 9864 5095 208 9878 9880
subst 9860 5095 246 9862 9881
refl 208
law 9883
subst 9859 208 246 9882 9884
imp 1138 2199
= 2201 394
imp 2838 2269
imp 9888 89
imp 9889 89
imp 9887 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9020 9904
imp 9905 89
imp 9886 9906
imp 9907 89
imp 9807 9720
+ 51 142
* 59 9910
= 9911 17
imp 9912 89
imp 1900 9913
imp 9914 89
imp 9915 89
imp 6225 9916
imp 9917 89
imp 9918 89
imp 9837 9919
imp 9920 89
imp 9921 89
imp 9813 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 9812 9936
imp 9937 89
imp 9909 9938
imp 9939 89
imp 6273 9940
imp 9908 9941
= 695 0
imp 9943 89
all 9944
imp 9945 89
imp 9946 983
= 2201 542
imp 2260 2127
imp 9949 89
imp 9950 89
imp 1968 9951
imp 9952 89
imp 9953 89
imp 9948 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9411 9968
imp 9969 89
imp 9947 9970
imp 9971 89
= 916 51
imp 9973 89
all 9974
imp 9975 89
imp 9976 231
= 246 313
imp 9978 89
all 9979
imp 9980 89
= 6197 1189
= 1807 3140
imp 9983 89
all 9984
imp 9985 89
+ 3145 394
= 17 9987
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
imp 9986 9992
imp 9993 89
imp 9994 89
imp 3137 9995
imp 9996 89
imp 9997 89
imp 1134 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
imp 6225 3087
imp 10007 89
imp 10008 89
imp 10006 10009
imp 10010 89
imp 10011 89
imp 9982 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 9981 10026
imp 10027 89
imp 9977 10028
imp 10029 89
imp 9460 10030
imp 9972 10031
all 10032
spec 3253 1 6628
spec 3252 0 10034
spec 10033 51 10035
spec 9942 1 10036
spec 2290 1 6628
mp 2290 10037 10038
mp 6249 10039 6628
subst 9858 246 208 9885 10040
intro 10041
gen 10042
mp 9718 9802 10043
mp 6250 9642 10044
intro 10045
imp 1290 89
all 10047
imp 1491 89
all 10049
imp 10050 89
spec 1430 17 6628
spec 10051 5 10052
= 142 1
imp 7407 10054
all 10055
imp 10056 89
imp 8397 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 796 10062
imp 2781 10063
= 8 542
imp 10065 89
all 10066
imp 10067 89
imp 8427 6157
all 10069
imp 10070 89
imp 10068 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
imp 792 10076
imp 2507 10077
all 10078
imp 713 5567
all 10080
all 10081
imp 10082 1306
imp 10083 89
imp 10084 89
imp 1134 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10093 6157
all 10094
imp 10095 89
imp 393 10096
imp 10097 89
imp 10098 89
all 10099
imp 10100 89
imp 792 10101
imp 2708 10102
all 10103
all 10104
spec 6171 127 6628
mp 4132 10106 6628
spec 10105 17 10107
spec 10079 5 10108
spec 10064 1 10109
mp 1290 10110 6628
imp 2781 796
spec 10112 1 6628
mp 1290 10113 6628
mp 792 10111 10114
mp 6165 6628 10115
intro 10116
gen 10117
mp 10048 10053 10118
intro 10119
dne 10120
intro 10121
mp 6183 6628 10122
imp 2708 10054
spec 10124 1 6628
mp 4886 10125 6628
refl 127
law 10127
subst 4126 127 1 10126 10128
imp 2483 2225
imp 10130 89
imp 10131 89
imp 1134 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
= 128 542
imp 10141 89
all 10142
imp 10143 89
imp 2697 1444
imp 10145 89
imp 10146 89
imp 1134 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 7289
imp 10144 10156
= 143 549
imp 10158 89
all 10159
imp 10160 89
imp 7014 5609
imp 10162 89
imp 10163 89
imp 1134 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10172 792
imp 9386 10173
imp 10161 10174
all 10175
= 2528 127
imp 10177 89
all 10178
imp 10179 89
imp 2206 5567
all 10181
all 10182
imp 10183 2307
imp 10184 89
imp 10185 89
imp 1134 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10194 7323
imp 10180 10195
all 10196
all 10197
spec 9006 5 9007
spec 10198 142 10199
spec 10176 1 10200
spec 10157 17 10201
mp 6321 10202 6628
mp 4886 10203 6628
mp 10140 10204 6628
subst 527 1 127 10129 10205
mp 3441 6628 10206
intro 10207
gen 10208
mp 8479 8484 10209
intro 10210
dne 10211
intro 10212
mp 6159 6628 6628
intro 10214
intro 10215
mp 6161 6628 10216
intro 10217
dne 10218
mp 6159 10213 10219
intro 10220
mp 6161 6628 9287
intro 10222
dne 10223
mp 393 10221 10224
intro 10225
mp 6162 10226 6628
mp 272 6628 10227
intro 10228
gen 10229
mp 6164 6628 10230
intro 10231
dne 10232
intro 10233
gen 10234
intro 10235
mp 6184 10123 10236
intro 10237
intro 10238
gen 10239
gen 10240
gen 10241
mp 6191 10046 10242
intro 10243
= 8 591
imp 10245 89
all 10246
imp 10247 89
imp 10248 6160
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 792 10253
imp 5466 10254
all 10255
all 10256
imp 6169 10257
all 10258
imp 1138 1209
all 10260
all 10261
imp 10262 1174
imp 10263 89
imp 10264 89
imp 1134 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 1491 6157
all 10274
imp 10275 89
imp 3272 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 792 10281
imp 10273 10282
all 10283
all 10284
ind 6169
= 2 0
imp 10287 89
all 10288
imp 10289 89
imp 9307 1174
imp 10291 89
imp 10292 89
imp 1134 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 3524
all 10302
imp 10303 89
imp 10290 10304
imp 10305 89
spec 10279 0 6628
spec 112 0 6628
mp 10290 6628 10308
imp 9321 1174
imp 10310 89
imp 10311 89
imp 1134 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 10320 845
spec 1187 127 6628
spec 10321 1 10322
mp 10301 10323 6628
subst 847 1 51 10324 6731
subst 6157 51 1 10325 6628
intro 10326
gen 10327
mp 10303 10309 10328
intro 10329
mp 10306 10307 10330
intro 10331
intro 10332
= 70 51
imp 10334 89
all 10335
imp 10336 89
spec 1629 5 6628
imp 10301 845
spec 1187 17 6628
spec 10339 1 10340
mp 10273 10341 6628
subst 796 1 51 10342 6628
mp 10337 10338 10343
mp 843 10333 10344
intro 10345
intro 10346
gen 10347
gen 10348
mp 10285 10286 10349
imp 853 812
imp 10351 89
imp 10352 89
all 10353
spec 6130 5 6628
mp 844 10355 6628
= 8 593
imp 10357 89
all 10358
imp 10359 89
imp 10360 10057
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 398 4126
imp 4126 398
imp 10367 89
imp 10366 10368
spec 6138 1 6628
spec 6137 142 10370
mp 853 10371 6628
mp 4557 10372 6628
mp 10366 6628 6628
intro 10374
intro 10375
mp 10369 10373 10376
intro 10377
dne 10378
= 184 1976
imp 10380 89
all 10381
imp 10382 89
imp 10383 1477
all 10384
all 10385
s 1189
* 10387 5
s 10388
= 592 10389
imp 10390 89
all 10391
imp 10392 89
* 1 10389
+ 10394 142
= 17 10395
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 10393 10400
imp 10401 89
imp 10402 89
imp 10386 10403
imp 10404 89
imp 10405 89
imp 1134 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 9655 2458
all 10415
all 10416
= 695 9661
imp 10418 89
all 10419
imp 10420 89
+ 9666 127
= 17 10422
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 10421 10427
imp 10428 89
imp 10429 89
imp 10417 10430
imp 10431 89
imp 10432 89
imp 1134 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 792 7202
imp 10441 10442
= 268 549
imp 10444 89
all 10445
imp 10446 89
imp 796 10447
imp 7407 10448
all 10449
spec 6155 1 6628
spec 6154 142 10451
mp 853 10452 6628
spec 10450 313 10453
spec 10443 5 10454
mp 10414 10455 6628
= 70 142
imp 10457 89
all 10458
imp 10459 89
imp 2367 792
imp 10460 10461
spec 799 17 7205
spec 10462 5 10463
mp 446 10464 6628
mp 272 10465 6628
mp 298 10456 10466
mp 398 10379 10467
subst 527 1 142 10468 6628
= 8 1189
imp 10470 89
all 10471
imp 10472 89
= 394 1
imp 8427 10474
all 10475
imp 10476 89
imp 10473 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 4573 89
all 10483
imp 8427 89
all 10485
imp 10486 89
spec 1430 394 6628
spec 10487 142 10488
= 8 1783
imp 10490 89
all 10491
imp 10492 89
= 542 1
imp 10093 10494
all 10495
imp 10496 89
imp 10493 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
= 8 549
imp 10503 89
all 10504
imp 10505 89
imp 10506 10096
imp 10507 89
imp 10508 89
all 10509
= 8 720
imp 10511 89
all 10512
imp 10513 89
imp 713 8972
all 10515
all 10516
imp 10517 1306
imp 10518 89
imp 10519 89
imp 1134 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 10528 10054
all 10529
imp 10530 89
imp 10514 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 796 10536
imp 10172 10537
= 695 2072
imp 10539 89
all 10540
imp 10541 89
+ 2077 127
= 17 10543
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
imp 10542 10548
imp 10549 89
imp 10550 89
imp 5570 10551
imp 10552 89
imp 10553 89
imp 1134 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
= 8 1361
imp 10563 89
all 10564
imp 10565 89
* 5 1799
s 10567
+ 10568 1
= 10569 1144
imp 10570 89
all 10571
imp 10572 89
+ 1149 10567
= 142 10574
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
imp 10573 10579
imp 10580 89
imp 355 10581
imp 713 10582
all 10583
all 10584
imp 10585 1306
imp 10586 89
imp 10587 89
imp 1134 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10596 6157
all 10597
imp 10598 89
imp 10566 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 792 10604
imp 10562 10605
all 10606
spec 10607 5 6628
spec 10538 1 10608
mp 4573 10609 6628
= 2475 142
imp 10611 89
all 10612
spec 270 1 6628
= 720 208
imp 10615 89
all 10616
= 549 0
imp 10618 89
spec 213 549 6628
= 0 549
= 246 720
imp 10622 89
all 10623
imp 10624 89
imp 259 7341
spec 204 0 6628
spec 10626 549 10627
spec 7898 549 7903
mp 7896 10629 7905
mp 5854 6628 6628
intro 10631
intro 10632
mp 6865 6628 10633
intro 10634
dne 10635
mp 5854 10630 10636
mp 10625 10628 10637
refl 549
law 10639
subst 6860 549 0 6628 10640
mp 10621 10638 10641
intro 10642
mp 10619 10620 10643
= 163 17
* 163 208
= 10646 235
* 161 208
* 127 208
= 10648 10649
= 161 127
imp 10650 10651
* 1500 208
= 10653 236
= 1500 5
imp 10654 10655
all 10656
spec 244 163 6628
spec 10657 17 10658
spec 10652 1 10659
* 161 1
= 10661 268
* 161 1361
= 10663 1
* 720 127
* 10665 5
* 17 720
* 1361 142
* 10668 17
= 10669 1
* 542 5
= 5509 1
imp 2982 5567
all 10673
all 10674
= 7243 2988
imp 10676 89
all 10677
imp 10678 89
+ 2993 720
= 17 10680
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 10679 10685
imp 10686 89
imp 10687 89
imp 10675 10688
imp 10689 89
imp 10690 89
imp 1134 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 5570 2086
imp 10700 89
imp 10701 89
imp 1134 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
imp 2888 8972
all 10711
all 10712
= 5896 2894
imp 10714 89
all 10715
imp 10716 89
+ 2899 542
= 17 10718
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
imp 10717 10723
imp 10724 89
imp 10725 89
imp 10713 10726
imp 10727 89
imp 10728 89
imp 1134 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 3049 8972
all 10738
all 10739
= 695 3055
imp 10741 89
all 10742
imp 10743 89
+ 3060 127
= 17 10745
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
imp 10744 10750
imp 10751 89
imp 10752 89
imp 10740 10753
imp 10754 89
imp 10755 89
imp 1134 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
= 1 9045
imp 10764 10765
imp 10737 10766
imp 1841 10582
all 10768
all 10769
imp 10770 1862
imp 10771 89
imp 10772 89
imp 1134 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
= 184 8631
imp 10782 89
all 10783
imp 10784 89
imp 10785 10582
all 10786
all 10787
s 1846
* 10789 5
s 10790
= 695 10791
imp 10792 89
all 10793
imp 10794 89
* 1 10791
+ 10796 127
= 17 10797
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 10795 10802
imp 10803 89
imp 10804 89
imp 10788 10805
imp 10806 89
imp 10807 89
imp 1134 10808
imp 10809 89
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
= 1 2443
imp 10816 10817
imp 10781 10818
all 10819
imp 1244 5658
all 10821
all 10822
imp 10823 1444
imp 10824 89
imp 10825 89
imp 1134 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 5436 5658
all 10835
all 10836
imp 10837 5455
imp 10838 89
imp 10839 89
imp 1134 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
= 1 2634
imp 10848 10849
imp 10834 10850
all 10851
all 10852
spec 5473 720 6628
spec 10853 549 10854
spec 10820 17 10855
spec 10767 394 10856
mp 10710 10857 6628
mp 10699 10858 6628
subst 10672 394 10667 10859 6628
= 10669 2549
refl 10666
law 10862
subst 10861 10665 542 6628 10863
subst 10670 10671 10667 10860 10864
* 127 720
* 5 10866
= 1 10669
* 10866 5
* 142 1361
* 10870 17
= 10871 1
* 127 1245
* 17 1361
* 142 10874
= 10875 1
* 5467 720
* 3632 1
* 17 2363
= 10878 10879
* 163 1
* 127 59
= 10881 10882
all 10883
spec 86 5 6628
spec 10884 127 10885
spec 10880 720 10886
* 163 720
* 1 1361
= 10663 10889
= 2363 4889
spec 66 127 6628
spec 10891 5 10892
refl 10888
law 10894
subst 10890 163 5467 10893 10895
= 1 10663
* 142 70
= 10661 10898
* 3383 1
* 394 59
= 10900 10901
all 10902
spec 86 127 6628
spec 10903 5 10904
spec 10899 720 10905
subst 10897 10888 10873 10906 10895
subst 10876 10888 10877 10896 10907
subst 10876 10877 10867 10887 10908
* 720 5
* 127 10910
* 1361 17
* 142 10912
= 10913 2363
= 9219 10889
spec 66 720 6628
spec 10915 5 10916
refl 10911
law 10918
subst 10914 10910 1245 10917 10919
* 10870 1
* 142 9219
= 10921 10922
spec 10903 720 10904
spec 10923 5 10924
subst 10872 10911 10873 10920 10925
subst 10872 10873 10867 10909 10926
spec 10915 127 10916
subst 10861 10665 10866 10928 10863
subst 10670 10869 10867 10927 10929
subst 10868 10666 10867 10930 10863
subst 10664 10877 10867 10887 10896
subst 10664 10867 10666 10931 10932
subst 10664 10666 10667 10865 10933
subst 10662 720 208 6628 10934
mp 10647 10660 10935
mp 10645 6628 10936
intro 10937
gen 10938
mp 10617 10644 10939
intro 10940
dne 10941
mp 789 10614 10942
intro 10943
mp 272 6628 10944
intro 10945
gen 10946
mp 10613 6628 10947
intro 10948
dne 10949
mp 792 10610 10950
= 8 1976
imp 10952 89
all 10953
imp 10954 89
= 549 1
imp 10528 10956
all 10957
imp 10958 89
imp 10955 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
= 7 1783
imp 10965 89
all 10966
imp 10967 89
imp 1193 5567
all 10969
all 10970
imp 10971 1229
imp 10972 89
imp 10973 89
imp 1134 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10982 10494
all 10983
imp 10984 89
imp 10968 10985
imp 10986 89
spec 10962 208 6628
spec 190 1 6628
spec 189 542 10989
mp 10506 10990 6628
mp 10968 6628 10991
imp 9000 89
all 10993
imp 10596 89
all 10995
imp 10996 89
spec 1430 720 6628
spec 10997 5 10998
= 549 5
= 720 1
* 1797 394
= 11002 1
* 1797 5
= 11004 1
imp 5436 8972
all 11006
all 11007
= 592 5441
imp 11009 89
all 11010
imp 11011 89
+ 5446 142
= 17 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
imp 11012 11018
imp 11019 89
imp 11020 89
imp 11008 11021
imp 11022 89
imp 11023 89
imp 1134 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 1542 10582
all 11033
all 11034
imp 11035 1561
imp 11036 89
imp 11037 89
imp 1134 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
imp 10383 10582
all 11047
all 11048
= 695 10389
imp 11050 89
all 11051
imp 11052 89
+ 10394 127
= 17 11054
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 11053 11059
imp 11060 89
imp 11061 89
imp 11049 11062
imp 11063 89
imp 11064 89
imp 1134 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
imp 11073 10817
imp 11046 11074
imp 5717 2307
imp 11076 89
imp 11077 89
imp 1134 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 9655 5658
all 11087
all 11088
imp 11089 10430
imp 11090 89
imp 11091 89
imp 1134 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 11100 10849
imp 11086 11101
all 11102
* 5 8695
s 11104
+ 11105 1
= 11106 1144
imp 11107 89
all 11108
imp 11109 89
+ 1149 11104
= 142 11111
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
imp 11110 11116
imp 11117 89
imp 355 11118
imp 1244 11119
all 11120
all 11121
imp 11122 1444
imp 11123 89
imp 11124 89
imp 1134 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 5436 11119
all 11134
all 11135
imp 11136 5455
imp 11137 89
imp 11138 89
imp 1134 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
= 1 3732
imp 11147 11148
imp 11133 11149
all 11150
all 11151
spec 5473 1361 6628
spec 11152 17 11153
spec 11103 1 11154
spec 11075 5 11155
mp 9000 11156 6628
mp 11032 11157 6628
subst 1043 5 10889 11158 7589
* 1797 1
* 1 1797
= 11160 11161
spec 66 1361 6628
spec 11162 1 11163
subst 11005 10889 5 11159 11164
= 11002 11160
imp 11035 1889
imp 11167 89
imp 11168 89
imp 1134 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
all 11175
imp 11176 89
imp 11177 10474
spec 11178 1 6628
mp 9000 11179 6628
refl 10668
law 11181
subst 11166 142 1 11180 11182
subst 11003 9219 5 11165 11183
= 1 11002
subst 11185 10668 549 6628 11182
subst 11001 10668 5 11184 11186
mp 11000 6628 11187
intro 11188
gen 11189
mp 10994 10999 11190
intro 11191
dne 11192
intro 11193
gen 11194
mp 10984 10992 11195
intro 11196
mp 10987 10988 11197
intro 11198
intro 11199
mp 10095 6628 6628
intro 11201
intro 11202
mp 10507 6628 11203
intro 11204
dne 11205
mp 10095 11200 11206
intro 11207
mp 10506 6628 6628
intro 11209
intro 11210
mp 10507 6628 11211
intro 11212
dne 11213
mp 10506 11208 11214
intro 11215
mp 10508 11216 6628
mp 10964 6628 11217
intro 11218
gen 11219
mp 10510 10951 11220
intro 11221
dne 11222
mp 10502 6628 11223
intro 11224
gen 11225
mp 10484 10489 11226
intro 11227
dne 11228
mp 10482 6628 11229
intro 11230
gen 11231
mp 7197 10469 11232
intro 11233
dne 11234
intro 11235
mp 446 6628 6628
intro 11237
intro 11238
mp 10351 6628 11239
intro 11240
dne 11241
mp 446 11236 11242
intro 11243
mp 853 6628 6628
intro 11245
intro 11246
mp 10351 6628 11247
intro 11248
dne 11249
mp 853 11244 11250
intro 11251
mp 10352 11252 6628
mp 10365 6628 11253
intro 11254
gen 11255
mp 10354 10356 11256
intro 11257
dne 11258
mp 10253 6628 11259
intro 11260
= 2 313
imp 11262 89
all 11263
imp 11264 89
imp 10320 3524
all 11266
imp 11267 89
imp 11265 11268
imp 11269 89
spec 10251 0 6628
spec 112 183 6628
mp 11265 6628 11272
imp 9339 1174
imp 11274 89
imp 11275 89
imp 1134 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 11284 845
spec 1187 142 6628
spec 11285 1 11286
mp 10320 11287 6628
subst 847 1 51 11288 6731
subst 6157 51 1 11289 6628
intro 11290
gen 11291
mp 11267 11273 11292
intro 11293
mp 11270 11271 11294
intro 11295
mp 10253 6628 11296
intro 11297
mp 844 11261 11298
intro 11299
dne 11300
intro 11301
intro 11302
gen 11303
gen 11304
intro 11305
gen 11306
mp 10259 10350 11307
intro 11308
gen 11309
mp 6172 10244 11310
intro 11311
imp 1240 6150
all 11313
imp 6152 11314
all 11315
imp 796 272
imp 1185 11317
all 11318
ind 6152
mp 2405 6628 6628
intro 11321
intro 11322
mp 2767 6628 11323
intro 11324
dne 11325
subst 758 17 51 6628 11326
mp 7152 7153 11327
intro 11328
spec 1629 17 6628
imp 10273 845
spec 1187 5 6628
spec 11331 1 11332
mp 1185 11333 6628
subst 2367 1 51 11334 6628
mp 4076 11330 11335
mp 6412 11329 11336
intro 11337
dne 11338
intro 11339
intro 11340
gen 11341
mp 11319 11320 11342
imp 10613 89
imp 11344 89
* 5 142
= 2475 11346
imp 11347 89
all 11348
imp 11349 89
imp 2480 11344
imp 11350 11351
imp 11351 11350
imp 11353 89
imp 11352 11354
= 2676 69
imp 11356 89
all 11357
imp 11358 89
= 2676 17
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
imp 11364 2719
imp 11359 11365
imp 11365 11359
imp 11367 89
imp 11366 11368
imp 11369 89
imp 4001 11370
imp 3774 3809
imp 3878 11372
imp 11372 3878
imp 11374 89
imp 11373 11375
imp 11376 89
imp 3722 11377
all 11378
spec 6148 142 6628
spec 11379 1 11380
spec 11371 127 11381
mp 4557 11382 6628
mp 11352 6628 6628
intro 11384
intro 11385
mp 11355 11383 11386
intro 11387
dne 11388
imp 5439 11021
imp 11390 89
imp 11391 89
imp 1134 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 10386 11062
imp 11401 89
imp 11402 89
imp 1134 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
= 1 11346
imp 11411 11412
imp 1572 11413
imp 2483 2307
imp 11415 89
imp 11416 89
imp 1134 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
= 1 1323
imp 10441 11426
imp 11425 11427
all 11428
imp 5436 2649
all 11430
all 11431
imp 11432 5455
imp 11433 89
imp 11434 89
imp 1134 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
= 1 1139
imp 11443 11444
imp 10155 11445
all 11446
all 11447
spec 5473 127 6628
spec 11448 17 11449
spec 11429 1 11450
spec 11414 5 11451
mp 1290 11452 6628
mp 11400 11453 6628
subst 2719 5 1291 11454 6628
mp 11350 11389 11455
= 2676 394
imp 11457 89
all 11458
imp 11459 89
imp 2719 11460
imp 2781 11461
spec 11462 1 6628
mp 1290 11463 6628
mp 2479 11464 6628
mp 11344 6628 11465
intro 11466
mp 2480 11456 11467
mp 11344 6628 11468
intro 11469
mp 11344 6628 6628
intro 11471
mp 11345 11470 11472
intro 11473
dne 11474
mp 11344 6628 11475
intro 11476
gen 11477
mp 10048 10053 11478
intro 11479
dne 11480
intro 11481
intro 11482
gen 11483
intro 11484
gen 11485
mp 11316 11343 11486
intro 11487
gen 11488
gen 11489
mp 6156 11312 11490
intro 11491
imp 276 796
imp 796 276
imp 11494 89
imp 11493 11495
imp 527 3672
all 11497
imp 398 845
imp 298 11499
all 11500
= 59 161
imp 11502 89
all 11503
imp 11504 89
imp 11505 298
imp 298 11505
imp 11507 89
imp 11506 11508
imp 11509 89
imp 11501 11510
all 11511
spec 3698 5 6628
spec 11512 1 11513
spec 3696 17 11514
mp 4129 6628 6628
intro 11516
intro 11517
mp 4131 6628 11518
intro 11519
dne 11520
spec 4128 1 11521
mp 527 11522 6628
mp 846 11523 6628
subst 527 1 127 11524 6628
mp 3441 6628 11525
intro 11526
dne 11527
intro 11528
intro 11529
gen 11530
mp 11498 11515 11531
mp 11493 6628 6628
intro 11533
intro 11534
mp 11496 11532 11535
intro 11536
dne 11537
mp 276 11538 6628
intro 11539
intro 11540
mp 6141 6628 11541
= 1 69
= 70 2549
spec 66 5 6628
spec 11544 1 11545
refl 59
law 11547
subst 11543 59 64 11546 11548
= 2363 17
imp 11550 89
all 11551
imp 11552 89
= 2363 69
imp 11554 89
all 11555
imp 11556 89
imp 11553 11557
= 2475 69
imp 11559 89
all 11560
imp 11561 89
imp 2560 11562
all 11563
spec 279 17 6628
spec 11564 1 11565
spec 11558 5 11566
mp 3700 6628 6628
mp 796 11567 11568
subst 2367 64 59 11549 11569
mp 276 6628 11570
intro 11571
= 2363 163
imp 11573 89
all 11574
imp 11575 89
imp 3441 11576
spec 11564 5 11565
spec 11577 1 11578
mp 272 11579 6628
mp 276 6628 11580
intro 11581
mp 3700 11572 11582
intro 11583
dne 11584
intro 11585
mp 6142 11542 11586
intro 11587
intro 11588
gen 11589
gen 11590
gen 11591
mp 6149 11492 11592
intro 11593
mp 850 6628 6628
intro 11595
intro 11596
mp 852 6628 11597
intro 11598
dne 11599
spec 849 5 11600
mp 792 11601 6628
spec 9190 5 9191
mp 863 11603 7127
subst 1043 5 51 6628 7589
mp 9012 11604 11605
intro 11606
mp 844 11602 11607
intro 11608
mp 6132 6628 11609
subst 796 5 1 6628 7129
intro 11611
mp 3650 11610 11612
intro 11613
intro 11614
intro 11615
gen 11616
gen 11617
mp 6139 11594 11618
intro 11619
imp 409 6130
all 11621
all 11622
imp 8060 6130
spec 11622 208 6628
spec 11624 1 11625
mp 8056 11626 8069
gen 11627
intro 11628
all 11624
imp 11622 11630
all 11631
imp 2198 6130
all 11633
ind 11622
dne 8099
intro 11636
gen 11637
mp 11634 11635 11638
spec 1003 1 6628
mp 758 11640 7943
mp 854 11641 6628
imp 10354 89
imp 453 6130
spec 11644 1 6628
mp 409 11645 6628
spec 9190 1 9191
mp 758 11647 6628
mp 7924 11648 9179
intro 11649
mp 846 11646 11650
imp 853 6386
imp 11652 89
imp 11653 89
all 11654
imp 11655 89
spec 11654 1 6628
mp 446 11245 7809
intro 11658
mp 10352 11657 11659
intro 11660
intro 11661
mp 6125 6628 7746
intro 11663
dne 11664
mp 298 11662 11665
intro 11666
mp 6125 6628 11247
intro 11668
dne 11669
mp 853 11667 11670
intro 11671
mp 6126 11672 6628
mp 11656 6628 11673
intro 11674
gen 11675
mp 6128 11651 11676
intro 11677
dne 11678
intro 11679
mp 409 6628 6628
intro 11681
intro 11682
mp 994 6628 11683
intro 11684
dne 11685
mp 409 11680 11686
intro 11687
mp 994 6628 7160
intro 11689
dne 11690
mp 758 11688 11691
intro 11692
mp 995 6628 6628
intro 11694
intro 11695
mp 997 6628 11696
intro 11697
dne 11698
mp 995 11693 11699
intro 11700
mp 997 6628 7746
intro 11702
dne 11703
mp 298 11701 11704
intro 11705
mp 998 11706 6628
mp 11643 6628 11707
intro 11708
gen 11709
mp 1000 11642 11710
intro 11711
dne 11712
mp 6129 6628 11713
intro 11714
imp 92 89
imp 853 11716
imp 11717 89
spec 6127 1 6628
mp 92 11245 7945
intro 11720
mp 11718 11719 11721
intro 11722
mp 6129 6628 11723
intro 11724
mp 854 11715 11725
intro 11726
dne 11727
mp 6129 6628 11728
intro 11729
imp 6124 753
imp 11731 89
spec 6127 747 6628
mp 6124 6628 6628
spec 102 747 6628
subst 752 0 1 7972 11735
mp 752 11734 11736
intro 11737
mp 11732 11733 11738
intro 11739
mp 6129 6628 11740
intro 11741
mp 207 11730 11742
intro 11743
dne 11744
intro 11745
intro 11746
imp 3477 6130
spec 11748 1 6628
imp 136 201
imp 1378 11750
spec 8092 5 8093
spec 11751 17 11752
mp 409 11753 6628
= 695 6
imp 11755 89
all 11756
imp 11757 89
imp 11758 136
spec 282 5 6628
spec 11759 17 11760
mp 616 11761 6628
mp 405 11754 11762
mp 453 11749 11763
intro 11764
gen 11765
mp 11622 11747 11766
intro 11767
gen 11768
intro 11769
gen 11770
mp 11632 11639 11771
mp 11623 11629 11772
mp 6131 11620 11773
intro 11774
= 8 51
imp 11776 89
all 11777
imp 11778 89
imp 6117 89
imp 11779 11780
imp 758 11781
all 11782
+ 759 1
* 747 747
= 11784 11785
imp 11786 89
all 11787
imp 11788 89
= 11784 885
imp 11790 89
all 11791
imp 11792 89
imp 219 11780
imp 758 11794
all 11795
imp 11796 6124
imp 11793 11797
imp 773 11798
spec 1053 747 6628
spec 11799 51 11800
+ 747 0
= 11802 747
spec 771 0 6628
= 11802 1
refl 747
law 11806
subst 6118 747 7979 8000 11807
+ 7979 0
add0 7979
law 11810
= 11802 9866
refl 11802
law 11813
subst 11812 747 7979 8000 11814
subst 11805 11809 7979 11811 11815
subst 11805 7979 747 11808 11816
mp 11803 11804 11817
intro 11818
mp 773 11801 11819
+ 759 51
= 11821 11785
spec 11787 51 6628
= 11821 1
+ 51 7979
+ 51 11825
= 1 11785
= 11785 1
* 7979 7979
= 11829 1
+ 7979 7979
+ 7979 1
+ 51 246
= 11832 11833
+ 51 5
+ 11835 1
+ 51 8
= 11836 11837
all 11838
spec 23 51 6628
spec 11839 51 11840
spec 11834 7979 11841
* 51 7979
+ 11843 11843
= 11844 1
+ 7979 11843
= 11846 11832
= 11843 1
+ 875 875
= 11849 1
+ 51 875
= 11851 246
refl 11851
law 11853
subst 11852 875 51 7683 11854
+ 1 875
= 11849 11856
refl 11849
law 11858
subst 11857 875 51 7683 11859
subst 11850 11851 7979 11855 11860
* 51 246
+ 875 55
= 11862 11863
* 51 8
+ 1120 55
= 11865 11866
all 11867
spec 74 51 6628
spec 11868 51 11869
spec 11864 51 11870
subst 11848 11849 7979 11861 11871
refl 11846
law 11873
subst 11847 11843 7979 11872 11874
+ 1 11843
= 11844 11876
refl 11844
law 11878
subst 11877 11843 7979 11872 11879
subst 11845 11846 11831 11875 11880
* 7979 1
+ 55 55
= 11882 11883
* 11835 1
+ 55 59
= 11885 11886
all 11887
spec 80 51 6628
spec 11888 51 11889
spec 11884 7979 11890
subst 11830 11844 11831 11881 11891
subst 11830 11831 11826 11842 11892
* 7979 747
= 11894 11882
refl 11894
law 11896
subst 11895 747 7979 8000 11897
* 1 747
= 11785 11899
refl 11785
law 11901
subst 11900 747 7979 8000 11902
subst 11828 11894 11829 11898 11903
subst 11828 11829 11826 11893 11904
subst 11827 11785 11826 11905 11902
+ 11825 51
= 11907 1
+ 7979 51
+ 51 11909
= 11910 246
spec 11834 51 11841
refl 11910
law 11913
subst 11911 11909 11825 11912 11914
+ 11825 1
+ 51 11832
= 11916 11917
spec 11839 7979 11840
spec 11918 51 11919
subst 11908 11910 11826 11915 11920
= 11821 5095
= 759 1
s 7979
= 1 11909
= 11909 1
s 11809
= 11927 208
refl 11927
law 11929
subst 11928 11809 7979 11811 11930
addS 7979 0
law 11932
subst 11926 11927 11924 11931 11933
refl 11909
law 11935
subst 11925 11909 11924 11934 11936
= 759 208
refl 759
law 11939
subst 11938 747 7979 8000 11940
subst 11923 11924 11909 11937 11941
subst 11923 11909 11825 11912 11942
refl 11821
law 11944
subst 11922 759 11825 11943 11945
subst 11824 11907 11826 11921 11946
subst 11824 11826 11785 11906 11947
mp 11822 11823 11948
intro 11949
mp 11789 11820 11950
imp 123 758
imp 863 11952
all 11953
spec 140 747 6628
spec 11954 1 11955
spec 11953 51 11956
mp 758 11957 6628
mp 11779 11958 6628
mp 7152 7153 11959
intro 11960
intro 11961
intro 11962
gen 11963
mp 11783 11951 11964
mp 6124 11775 11965
intro 11966
= 17 208
imp 11968 89
all 11969
spec 367 5 6628
mp 255 11971 9027
imp 8194 89
imp 8479 89
spec 1430 127 6628
spec 11974 1 11975
imp 6343 8195
imp 11977 89
imp 11978 89
imp 541 11979
imp 11980 89
imp 11981 89
imp 255 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
imp 6343 89
all 11991
imp 11992 89
spec 3258 17 6628
spec 11993 1 11994
imp 8497 89
imp 5880 89
all 11997
spec 2431 1 6628
spec 2430 394 11999
imp 6810 8505
imp 12001 89
imp 12002 89
imp 1244 12003
imp 12004 89
imp 12005 89
imp 255 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
+ 1361 1
= 12015 51
imp 12016 89
all 12017
imp 12018 89
imp 12019 983
imp 9000 2710
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
= 754 1361
imp 12026 89
all 12027
imp 12028 89
imp 9223 89
imp 2675 12030
imp 12029 12031
imp 12032 89
imp 12025 12033
imp 12034 89
imp 12035 89
imp 2694 12036
imp 12037 89
imp 12038 89
imp 12020 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 6866 12044
imp 6866 89
imp 12046 206
imp 12047 89
imp 12045 12048
imp 12049 89
imp 12050 89
all 12051
imp 1290 3927
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 3724 2407
imp 2405 12058
imp 12059 89
imp 12057 12060
imp 12061 89
imp 12062 89
imp 5007 12063
imp 12064 89
imp 12065 89
imp 2392 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
imp 1049 12071
imp 12072 2425
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
spec 2431 17 6628
spec 12077 542 12078
imp 8679 8530
imp 12080 89
imp 12081 89
imp 1542 12082
imp 12083 89
imp 12084 89
imp 255 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
= 1807 549
imp 12094 89
all 12095
imp 12096 89
= 1784 394
imp 12098 89
all 12099
imp 12100 89
imp 12101 206
= 2528 549
imp 12103 89
all 12104
imp 12105 89
= 4158 1797
imp 4220 2026
imp 12108 89
imp 12109 89
imp 1836 12110
imp 12111 89
imp 12112 89
imp 12107 12113
imp 12114 89
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12106 12127
imp 12128 89
imp 12102 12129
imp 12130 89
imp 12131 8505
imp 12132 89
imp 12133 89
imp 12097 12134
imp 12135 89
imp 12136 89
imp 1598 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
spec 12091 127 6628
= 592 542
imp 12144 89
all 12145
imp 12146 89
= 5896 142
imp 12148 89
all 12149
imp 12150 89
imp 12151 2349
= 143 542
imp 12153 89
all 12154
imp 12155 89
= 2883 1361
imp 2943 5932
imp 12158 89
imp 12159 89
imp 6572 12160
imp 12161 89
imp 12162 89
imp 12157 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
all 12175
imp 12176 89
imp 12156 12177
imp 12178 89
imp 12152 12179
imp 12180 89
= 6868 127
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 12186 89
imp 12181 12187
imp 12188 89
imp 12189 89
imp 12147 12190
imp 12191 89
imp 12192 89
imp 389 12193
imp 12194 89
spec 12140 17 6628
imp 3750 6660
imp 12197 89
imp 12198 89
imp 1134 12199
imp 12200 89
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 1972 5567
all 12208
all 12209
imp 12210 4539
imp 12211 89
imp 12212 89
imp 1134 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 12221 259
imp 10528 259
all 12223
spec 1321 549 6628
mp 10625 12225 10637
spec 12224 142 12226
spec 12222 127 12227
mp 12207 12228 6628
mp 389 6628 12229
= 7243 1943
imp 12231 89
all 12232
imp 12233 89
+ 1948 720
= 17 12235
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
imp 12234 12240
imp 12241 89
imp 12242 89
imp 7014 12243
imp 12244 89
imp 12245 89
imp 1134 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
= 5896 720
imp 12255 89
all 12256
imp 12257 89
imp 12210 6961
imp 12259 89
imp 12260 89
imp 1134 12261
imp 12262 89
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
all 12267
imp 12268 89
= 1807 5
imp 12270 89
all 12271
imp 12272 89
imp 10562 12273
imp 12269 12274
imp 12258 12275
imp 12029 12276
= 1784 1361
imp 12278 89
all 12279
imp 12280 89
imp 1937 8972
all 12282
all 12283
imp 12284 2110
imp 12285 89
imp 12286 89
imp 1134 12287
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
= 695 2894
imp 12296 89
all 12297
imp 12298 89
+ 2899 127
= 17 12300
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 12299 12305
imp 12306 89
imp 12307 89
imp 10713 12308
imp 12309 89
imp 12310 89
imp 1134 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
imp 12319 201
imp 12295 12320
imp 12281 12321
imp 5624 12322
all 12323
= 7243 127
imp 12325 89
all 12326
imp 12327 89
imp 2066 10582
all 12329
all 12330
imp 12331 2932
imp 12332 89
imp 12333 89
imp 1134 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
imp 1244 10582
all 12343
all 12344
imp 12345 1279
imp 12346 89
imp 12347 89
imp 1134 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12356 201
imp 12342 12357
imp 12328 12358
imp 5681 12359
all 12360
all 12361
= 754 1845
imp 12363 89
all 12364
imp 12365 89
imp 5759 1561
imp 12367 89
imp 12368 89
imp 1134 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
imp 12374 89
all 12375
imp 12376 89
imp 10823 1279
imp 12378 89
imp 12379 89
imp 1134 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
imp 12388 201
imp 12377 12389
imp 937 12390
imp 12366 12391
all 12392
all 12393
all 12394
spec 1619 549 6628
spec 12395 142 12396
spec 12362 542 12397
spec 12324 127 12398
spec 12277 394 12399
mp 5854 12400 10636
= 5896 5
imp 12402 89
all 12403
imp 12404 89
refl 542
law 12406
subst 3716 542 591 6628 12407
spec 107 591 6628
subst 12405 591 542 12408 12409
mp 12097 12401 12410
mp 12207 12411 6628
mp 12254 12412 6628
mp 12147 6628 12413
mp 12181 6628 6628
imp 758 758
imp 773 12416
spec 11954 747 11955
spec 12417 51 12418
mp 773 12419 7970
+ 142 5
+ 142 51
= 12421 12422
= 42 5095
imp 12424 6412
= 5024 13
imp 12426 2732
all 12427
spec 46 5 6628
spec 12428 51 12429
spec 12425 142 12430
+ 394 17
= 12432 1
+ 5 142
+ 17 394
= 12435 1
= 593 1
+ 394 51
= 1 12438
+ 1 394
= 2528 12440
spec 15 142 6628
spec 12441 51 12442
refl 12422
law 12444
subst 12439 12422 9910 12443 12445
= 12438 1
+ 142 0
s 12448
+ 394 0
s 12450
= 12451 208
add0 142
law 12453
refl 12449
law 12455
subst 12452 12448 142 12454 12456
addS 142 0
law 12458
subst 12447 12449 591 12457 12459
subst 12439 12422 591 12460 12445
subst 12437 12422 9910 12443 12461
subst 12437 9910 12422 12446 12462
subst 10956 591 12422 12463 6628
imp 12019 2349
imp 8975 1889
imp 12466 89
imp 12467 89
imp 1134 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
all 12474
imp 12475 89
imp 12476 2396
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
imp 2406 12030
imp 12029 12482
imp 12483 89
imp 12481 12484
imp 12485 89
imp 12486 89
imp 2534 12487
imp 12488 89
imp 12489 89
imp 12465 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 6866 12495
imp 12046 983
imp 12497 89
imp 12496 12498
imp 12499 89
imp 12101 2393
imp 1836 4229
imp 12502 89
imp 12503 89
imp 12107 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12106 12518
imp 12519 89
imp 12501 12520
imp 12521 89
= 1 1361
imp 846 12523
imp 7065 12524
all 12525
imp 12526 89
imp 12029 12527
imp 12528 89
+ 1797 1
= 12530 51
imp 12531 89
all 12532
imp 12533 89
imp 12534 2393
imp 2206 10582
all 12536
all 12537
imp 12538 2496
imp 12539 89
imp 12540 89
imp 1134 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 12549 2710
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
= 11160 5
imp 12555 89
all 12556
imp 12557 89
imp 12558 89
imp 2675 12559
imp 5624 12560
imp 12561 89
imp 12554 12562
imp 12563 89
imp 12564 89
imp 2633 12565
imp 12566 89
imp 12567 89
imp 12535 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
imp 12529 12573
imp 12529 89
imp 12575 2349
imp 12576 89
imp 12574 12577
imp 12578 89
imp 12534 983
imp 12356 3927
imp 12581 89
imp 12582 89
all 12583
imp 12584 89
imp 3724 12559
imp 5624 12586
imp 12587 89
imp 12585 12588
imp 12589 89
imp 12590 89
imp 5007 12591
imp 12592 89
imp 12593 89
imp 12580 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 12529 12599
imp 12575 206
imp 12601 89
imp 12600 12602
imp 12603 89
imp 12604 6785
imp 12579 12605
imp 12522 12606
imp 5595 12607
+ 2070 1
= 12609 2894
imp 12610 89
all 12611
imp 12612 89
+ 2899 1797
= 17 12614
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
imp 12613 12619
imp 12620 89
imp 12621 89
imp 10713 12622
imp 12623 89
imp 12624 89
imp 1134 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
= 7243 542
imp 12634 89
all 12635
imp 12636 89
imp 12637 1789
= 1791 720
imp 12639 89
all 12640
imp 12641 89
= 1796 1933
imp 8658 1909
imp 12644 89
imp 12645 89
imp 12643 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
imp 12642 12660
imp 12661 89
imp 12638 12662
imp 12663 89
imp 5770 3927
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
imp 3724 5687
imp 5681 12670
imp 12671 89
imp 12669 12672
imp 12673 89
imp 12674 89
imp 3925 12675
imp 12676 89
imp 12677 89
imp 5756 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 5635 12683
imp 12684 5789
imp 12685 89
imp 5640 983
= 64 549
imp 12688 89
imp 12388 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 5489 89
imp 12695 5687
imp 5681 12696
imp 12697 89
imp 12694 12698
imp 12699 89
imp 12700 89
imp 5508 12701
imp 12702 89
imp 12703 89
imp 12687 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 5635 12709
imp 5703 206
imp 12711 89
imp 12710 12712
imp 12713 89
imp 12714 10511
imp 12686 12715
imp 12664 12716
imp 12633 12717
all 12718
+ 2892 1
= 12720 1848
imp 12721 89
all 12722
imp 12723 89
+ 1853 1933
= 17 12725
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
imp 12724 12730
imp 12731 89
imp 12732 89
imp 10770 12733
imp 12734 89
imp 12735 89
imp 1134 12736
imp 12737 89
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
all 12742
imp 12743 89
= 5571 549
imp 12745 89
all 12746
imp 12747 89
imp 12748 2349
= 3725 1361
imp 12750 89
all 12751
imp 12752 89
+ 1797 127
= 12754 1845
= 592 1811
imp 12756 89
all 12757
imp 12758 89
+ 1816 142
= 17 12760
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
imp 12759 12765
imp 12766 89
imp 12767 89
imp 1806 12768
imp 12769 89
imp 12770 89
imp 1134 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 12779 5932
imp 12780 89
imp 12781 89
imp 8730 12782
imp 12783 89
imp 12784 89
imp 12755 12785
imp 12786 89
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
all 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12753 12799
imp 12800 89
imp 12749 12801
imp 12802 89
= 59 1845
imp 12804 89
all 12805
imp 12806 89
= 1 1933
imp 846 12808
imp 12807 12809
all 12810
imp 12811 89
imp 5681 12812
imp 12813 89
+ 1845 1
= 12815 51
imp 12816 89
all 12817
imp 12818 89
imp 12819 2349
imp 1542 11119
all 12821
all 12822
imp 12823 1889
imp 12824 89
imp 12825 89
imp 1134 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
imp 12834 2396
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
* 1845 1
= 12840 5
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
imp 2406 12845
imp 12366 12846
imp 12847 89
imp 12839 12848
imp 12849 89
imp 12850 89
imp 2534 12851
imp 12852 89
imp 12853 89
imp 12820 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 12814 12859
imp 12814 89
imp 12861 983
imp 12862 89
imp 12860 12863
imp 12864 89
imp 12819 983
imp 10618 983
imp 11122 1279
imp 12868 89
imp 12869 89
imp 1134 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
= 64 720
imp 12879 89
imp 12878 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
imp 10619 12845
imp 12366 12886
imp 12887 89
imp 12885 12888
imp 12889 89
imp 12890 89
imp 12867 12891
imp 12892 89
imp 12893 89
imp 12866 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 12814 12899
imp 12861 206
imp 12901 89
imp 12900 12902
imp 12903 89
imp 12904 10563
imp 12865 12905
imp 12803 12906
imp 12744 12907
all 12908
all 12909
imp 1803 5658
all 12911
all 12912
= 5896 1811
imp 12914 89
all 12915
imp 12916 89
+ 1816 542
= 17 12918
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
imp 12917 12923
imp 12924 89
imp 12925 89
imp 12913 12926
imp 12927 89
imp 12928 89
imp 1134 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
= 592 720
imp 12938 89
all 12939
imp 12940 89
imp 12941 2349
= 5826 142
imp 12943 89
all 12944
imp 12945 89
+ 1933 127
= 12947 549
= 592 8633
imp 12949 89
all 12950
imp 12951 89
+ 8638 142
= 17 12953
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 12952 12958
imp 12959 89
imp 12960 89
imp 8630 12961
imp 12962 89
imp 12963 89
imp 1134 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 12972 5932
imp 12973 89
imp 12974 89
imp 2097 12975
imp 12976 89
imp 12977 89
imp 12948 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12946 12992
imp 12993 89
imp 12942 12994
imp 12995 89
= 59 1808
imp 12997 89
all 12998
imp 12999 89
= 1 1845
imp 846 13001
imp 13000 13002
all 13003
imp 13004 89
imp 12366 13005
imp 13006 89
+ 1808 1
= 13008 51
imp 13009 89
all 13010
imp 13011 89
imp 13012 2349
v n18
* 5 13014
s 13015
+ 13016 1
= 13017 1144
imp 13018 89
all 13019
imp 13020 89
+ 1149 13015
= 142 13022
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
imp 13021 13027
imp 13028 89
imp 355 13029
imp 1542 13030
all 13031
all 13032
imp 13033 1889
imp 13034 89
imp 13035 89
imp 1134 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
imp 13044 2396
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
= 754 1808
imp 13050 89
all 13051
imp 13052 89
* 1808 1
= 13054 5
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 2406 13059
imp 13053 13060
imp 13061 89
imp 13049 13062
imp 13063 89
imp 13064 89
imp 2534 13065
imp 13066 89
imp 13067 89
imp 13013 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 13007 13073
imp 13007 89
imp 13075 983
imp 13076 89
imp 13074 13077
imp 13078 89
imp 13012 983
= 720 0
imp 13081 983
imp 1244 13030
all 13083
all 13084
imp 13085 1279
imp 13086 89
imp 13087 89
imp 1134 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
= 64 1361
imp 13097 89
imp 13096 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
imp 13081 89
imp 13104 13059
imp 13053 13105
imp 13106 89
imp 13103 13107
imp 13108 89
imp 13109 89
imp 13082 13110
imp 13111 89
imp 13112 89
imp 13080 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 13007 13118
imp 13075 206
imp 13120 89
imp 13119 13121
imp 13122 89
= 8 1797
imp 13123 13124
imp 13079 13125
imp 12996 13126
imp 12937 13127
all 13128
all 13129
all 13130
= 2528 5
imp 13132 89
all 13133
imp 13134 89
imp 10562 13135
all 13136
imp 12319 123
all 13138
imp 8627 11119
all 13140
all 13141
= 5896 8633
imp 13143 89
all 13144
imp 13145 89
+ 8638 542
= 17 13147
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
imp 13146 13152
imp 13153 89
imp 13154 89
imp 13142 13155
imp 13156 89
imp 13157 89
imp 1134 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
= 59 1837
imp 13167 89
all 13168
imp 13169 89
= 1 1808
imp 846 13171
imp 13170 13172
all 13173
imp 13174 89
imp 13053 13175
imp 13176 89
+ 1837 1
= 13178 51
imp 13179 89
all 13180
imp 13181 89
imp 13182 2349
v n19
* 5 13184
s 13185
+ 13186 1
= 13187 1144
imp 13188 89
all 13189
imp 13190 89
+ 1149 13185
= 142 13192
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
imp 13191 13197
imp 13198 89
imp 355 13199
imp 1542 13200
all 13201
all 13202
imp 13203 1889
imp 13204 89
imp 13205 89
imp 1134 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
imp 13214 2396
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
= 754 1837
imp 13220 89
all 13221
imp 13222 89
* 1837 1
= 13224 5
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
imp 2406 13229
imp 13223 13230
imp 13231 89
imp 13219 13232
imp 13233 89
imp 13234 89
imp 2534 13235
imp 13236 89
imp 13237 89
imp 13183 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 13177 13243
imp 13177 89
imp 13245 983
imp 13246 89
imp 13244 13247
imp 13248 89
imp 13182 983
imp 1244 13200
all 13251
all 13252
imp 13253 1279
imp 13254 89
imp 13255 89
imp 1134 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
imp 13264 3927
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
imp 3724 13229
imp 13223 13270
imp 13271 89
imp 13269 13272
imp 13273 89
imp 13274 89
imp 5007 13275
imp 13276 89
imp 13277 89
imp 13250 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
imp 13177 13283
imp 13245 206
imp 13285 89
imp 13284 13286
imp 13287 89
= 8 1933
imp 13288 13289
imp 13249 13290
imp 5956 13291
imp 13166 13292
all 13293
all 13294
all 13295
all 13296
imp 207 13297
imp 13139 13298
imp 12529 13299
imp 12356 123
all 13301
imp 1972 13030
all 13303
all 13304
imp 13305 5909
imp 13306 89
imp 13307 89
imp 1134 13308
imp 13309 89
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
all 13314
imp 13315 89
= 59 1799
imp 13317 89
all 13318
imp 13319 89
= 1 1837
imp 846 13321
imp 13320 13322
all 13323
imp 13324 89
imp 13223 13325
imp 13326 89
+ 1799 1
= 13328 51
imp 13329 89
all 13330
imp 13331 89
imp 13332 2349
v n20
* 5 13334
s 13335
+ 13336 1
= 13337 1144
imp 13338 89
all 13339
imp 13340 89
+ 1149 13335
= 142 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13341 13347
imp 13348 89
imp 355 13349
imp 1542 13350
all 13351
all 13352
imp 13353 1889
imp 13354 89
imp 13355 89
imp 1134 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
imp 13364 2396
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
= 754 1799
imp 13370 89
all 13371
imp 13372 89
* 1799 1
= 13374 5
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
imp 2406 13379
imp 13373 13380
imp 13381 89
imp 13369 13382
imp 13383 89
imp 13384 89
imp 2534 13385
imp 13386 89
imp 13387 89
imp 13333 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 13327 13393
imp 13327 89
imp 13395 983
imp 13396 89
imp 13394 13397
imp 13398 89
imp 13332 983
imp 1244 13350
all 13401
all 13402
imp 13403 1279
imp 13404 89
imp 13405 89
imp 1134 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13414 3927
imp 13415 89
imp 13416 89
all 13417
imp 13418 89
imp 3724 13379
imp 13373 13420
imp 13421 89
imp 13419 13422
imp 13423 89
imp 13424 89
imp 5007 13425
imp 13426 89
imp 13427 89
imp 13400 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 13327 13433
imp 13395 206
imp 13435 89
imp 13434 13436
imp 13437 89
imp 13438 6018
imp 13399 13439
imp 5956 13440
imp 13316 13441
all 13442
all 13443
all 13444
all 13445
imp 207 13446
imp 13302 13447
imp 5635 13448
all 13449
spec 6031 549 6628
spec 13450 542 13451
spec 13300 127 13452
mp 6866 13453 6628
= 1791 5
imp 13455 89
all 13456
imp 13457 89
imp 12319 10956
imp 12633 13459
= 695 1848
imp 13461 89
all 13462
imp 13463 89
+ 1853 127
= 17 13465
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 13464 13470
imp 13471 89
imp 13472 89
imp 10770 13473
imp 13474 89
imp 13475 89
imp 1134 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
all 13482
imp 13483 89
imp 13484 119
imp 10781 13485
all 13486
imp 12388 119
imp 10834 13488
all 13489
all 13490
spec 1460 720 6628
spec 13491 549 13492
spec 13487 542 13493
spec 13460 1 13494
mp 5595 13495 6628
mp 10562 13496 6628
= 2528 593
imp 13498 89
all 13499
imp 13500 89
= 1791 1189
imp 13502 89
all 13503
imp 13504 89
imp 12405 13458
imp 13505 13506
= 3725 17
imp 13508 89
all 13509
imp 13510 89
= 3725 5
imp 13512 89
all 13513
imp 13514 89
imp 123 13515
imp 13511 13516
all 13517
spec 140 142 6628
spec 13518 591 13519
spec 13507 542 13520
spec 117 142 6628
mp 13501 13521 13522
imp 12284 12243
imp 13524 89
imp 13525 89
imp 1134 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 12319 12405
imp 13534 13535
imp 12281 13536
imp 5624 13537
= 7243 1797
imp 13539 89
all 13540
imp 13541 89
imp 13484 201
imp 12342 13543
imp 13542 13544
imp 5681 13545
all 13546
= 5571 127
imp 13548 89
all 13549
imp 13550 89
imp 2888 5658
all 13552
all 13553
imp 13554 4209
imp 13555 89
imp 13556 89
imp 1134 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
imp 13565 12389
imp 13551 13566
imp 12366 13567
all 13568
all 13569
imp 12823 1561
imp 13571 89
imp 13572 89
imp 1134 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
imp 12878 201
imp 13581 13582
imp 937 13583
imp 13053 13584
all 13585
all 13586
all 13587
spec 1619 720 6628
spec 13588 394 13589
spec 13570 549 13590
spec 13547 142 13591
spec 13538 542 13592
mp 12029 6628 6628
intro 13594
intro 13595
mp 12528 6628 13596
intro 13597
dne 13598
mp 12029 13593 13599
= 1784 5
imp 13601 89
all 13602
imp 13603 89
subst 6860 549 593 6628 10640
spec 107 593 6628
subst 13604 593 549 13605 13606
mp 12258 13600 13607
mp 12269 13608 6628
mp 5595 13609 6628
mp 12097 13523 13610
subst 13458 542 1 13497 13611
intro 13612
gen 13613
mp 13137 13454 13614
spec 10626 127 10627
mp 389 13616 12229
subst 4126 127 0 6628 10128
mp 7334 13617 13618
intro 13619
mp 2406 13615 13620
spec 13131 394 13621
spec 12910 17 13622
spec 12719 5 13623
spec 12608 1 13624
mp 12254 13625 6628
mp 12181 13626 6628
mp 12500 13627 6628
mp 12050 13628 6628
= 12435 25
imp 12604 4551
imp 12269 13631
imp 12388 2352
imp 13633 89
imp 13634 89
all 13635
imp 13636 89
imp 2362 5687
imp 5681 13638
imp 13639 89
imp 13637 13640
imp 13641 89
imp 13642 89
imp 2350 13643
imp 13644 89
imp 13645 89
imp 12687 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
imp 5635 13651
imp 13652 12712
imp 13653 89
imp 13654 3995
imp 12295 13655
all 13656
imp 12345 1444
imp 13658 89
imp 13659 89
imp 1134 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
imp 12878 2352
imp 13669 89
imp 13670 89
all 13671
imp 13672 89
imp 2362 12845
imp 12366 13674
imp 13675 89
imp 13673 13676
imp 13677 89
imp 13678 89
imp 2350 13679
imp 13680 89
imp 13681 89
imp 12866 13682
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
imp 12814 13687
imp 13688 12902
imp 13689 89
imp 13690 1043
imp 13668 13691
all 13692
all 13693
imp 12529 13694
spec 4144 549 6628
spec 13695 142 13696
mp 6866 13697 6628
spec 13657 127 13698
spec 13632 1 13699
mp 12207 13700 6628
mp 12050 13701 6628
subst 847 1 142 13702 6731
refl 12434
law 13704
subst 13630 142 1 13703 13705
subst 12436 8 542 13629 13706
subst 12436 542 12422 12464 13707
spec 12441 5 12442
subst 12433 12434 12422 13708 13709
mp 12423 12431 13710
imp 12356 2710
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13716 12562
imp 13717 89
imp 13718 89
imp 2694 13719
imp 13720 89
imp 13721 89
imp 12580 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 12529 13727
imp 13728 12602
imp 13729 89
imp 13730 758
= 695 8850
imp 13732 89
all 13733
imp 13734 89
+ 8855 127
= 17 13736
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
imp 13735 13741
imp 13742 89
imp 13743 89
imp 8941 13744
imp 13745 89
imp 13746 89
imp 1134 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 13755 527
all 13756
all 13731
imp 13757 13758
imp 13758 13757
imp 13760 89
imp 13759 13761
imp 8843 8972
all 13763
all 13764
imp 13765 13744
imp 13766 89
imp 13767 89
imp 1134 13768
imp 13769 89
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
imp 13776 298
all 13777
imp 13654 758
all 13779
imp 13778 13780
imp 13780 13778
imp 13782 89
imp 13781 13783
imp 13784 89
imp 207 13785
imp 12529 13786
imp 12356 298
all 13788
imp 13690 136
all 13790
imp 13789 13791
imp 13791 13789
imp 13793 89
imp 13792 13794
imp 13795 89
imp 207 13796
imp 5635 13797
all 13798
spec 6084 549 6628
spec 13799 747 13800
spec 13787 17 13801
mp 6866 13802 6628
spec 10626 17 10627
imp 12131 259
imp 12106 13805
imp 8679 259
imp 8622 13807
all 13808
spec 4032 394 6628
spec 13809 127 13810
spec 13806 17 13811
= 143 591
imp 13813 89
all 13814
imp 13815 89
imp 12273 13135
imp 13501 13817
= 1791 17
imp 13819 89
all 13820
imp 13821 89
imp 123 13458
imp 13822 13823
all 13824
spec 140 127 6628
spec 13825 313 13826
spec 13818 394 13827
spec 117 127 6628
mp 13816 13828 13829
mp 12147 13830 12413
mp 12156 13812 13831
mp 12181 13832 6628
mp 523 13804 13833
subst 2762 17 0 6628 8838
mp 9406 13834 13835
intro 13836
mp 2362 13803 13837
mp 13759 6628 6628
intro 13839
intro 13840
mp 13762 13838 13841
intro 13842
dne 13843
* 1933 1933
s 13845
+ 13846 1
= 13847 8850
imp 13848 89
all 13849
imp 13850 89
+ 8855 13845
= 17 13852
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
imp 13851 13857
imp 13858 89
imp 13859 89
imp 8941 13860
imp 13861 89
imp 13862 89
imp 1134 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
imp 13868 89
all 13869
imp 13870 89
imp 13765 8923
imp 13872 89
imp 13873 89
imp 1134 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 13776 119
imp 13882 13883
imp 8843 10582
all 13885
all 13886
imp 13887 8923
imp 13888 89
imp 13889 89
imp 1134 13890
imp 13891 89
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
all 13896
imp 13897 89
imp 13887 13744
imp 13899 89
imp 13900 89
imp 1134 13901
imp 13902 89
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
all 13907
imp 13908 89
imp 13909 119
imp 13898 13910
all 13911
spec 13491 747 13492
spec 13912 1 13913
spec 13884 6867 13914
mp 13755 13915 6628
imp 5040 5567
all 13917
all 13918
= 12720 5044
imp 13920 89
all 13921
imp 13922 89
+ 5049 1933
= 17 13924
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13923 13929
imp 13930 89
imp 13931 89
imp 13919 13932
imp 13933 89
imp 13934 89
imp 1134 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
imp 5040 8972
all 13944
all 13945
imp 13946 5058
imp 13947 89
imp 13948 89
imp 1134 13949
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
all 13955
imp 13956 89
* 127 1845
s 13958
+ 13959 1
= 13960 8850
imp 13961 89
all 13962
imp 13963 89
+ 8855 13958
= 17 13965
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
imp 13964 13970
imp 13971 89
imp 13972 89
imp 13765 13973
imp 13974 89
imp 13975 89
imp 1134 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
all 13982
imp 13983 89
imp 13957 13984
imp 1193 10582
all 13986
all 13987
* 127 1808
s 13989
+ 13990 1
= 13991 1215
imp 13992 89
all 13993
imp 13994 89
+ 1220 13989
= 17 13996
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
imp 13995 14001
imp 14002 89
imp 14003 89
imp 13988 14004
imp 14005 89
imp 14006 89
imp 1134 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
all 14013
imp 14014 89
imp 10596 14015
all 14016
spec 1425 720 6628
spec 14017 51 14018
spec 13985 720 14019
spec 5069 720 6628
mp 13943 14020 14021
mp 13871 13916 14022
subst 847 1 6867 14023 6731
subst 398 6867 1 14024 6628
intro 14025
gen 14026
mp 13757 13844 14027
spec 13731 5 14028
mp 12500 14029 6628
subst 758 5 51 13711 14030
mp 7152 12420 14031
mp 7152 7153 14032
intro 14033
mp 12186 12415 14034
intro 14035
mp 12189 12414 14036
intro 14037
mp 12192 12230 14038
intro 14039
mp 12195 12196 14040
intro 14041
mp 12142 12143 14042
intro 14043
mp 12093 6628 14044
intro 14045
gen 14046
mp 12052 12079 14047
intro 14048
dne 14049
mp 12014 6628 14050
intro 14051
gen 14052
mp 11998 12000 14053
intro 14054
dne 14055
mp 11996 6628 14056
intro 14057
gen 14058
mp 9464 11995 14059
intro 14060
dne 14061
mp 11990 6628 14062
intro 14063
gen 14064
mp 10050 11976 14065
intro 14066
dne 14067
mp 11973 6628 14068
intro 14069
gen 14070
mp 11970 11972 14071
intro 14072
dne 14073
intro 14074
intro 14075
intro 14076
gen 14077
gen 14078
gen 14079
mp 6113 11967 14080
intro 14081
imp 2708 2396
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 2406 2720
imp 2674 14088
imp 14089 89
imp 14087 14090
imp 14091 89
imp 14092 89
imp 2394 14093
imp 14094 89
imp 14095 89
imp 2693 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 14101 665
spec 14102 1 6628
mp 4133 6628 6628
intro 14104
intro 14105
mp 4137 6628 14106
intro 14107
dne 14108
mp 4132 14109 6628
mp 4113 14103 14110
intro 14111
gen 14112
intro 14113
imp 2781 298
all 14115
imp 2708 2352
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
imp 2362 2720
imp 2674 14122
imp 14123 89
imp 14121 14124
imp 14125 89
imp 14126 89
imp 2350 14127
imp 14128 89
imp 14129 89
imp 2693 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
imp 14135 665
all 14136
imp 14116 14137
imp 14137 14116
imp 14139 89
imp 14138 14140
imp 14141 89
imp 207 14142
imp 2361 14143
imp 2472 298
all 14145
imp 3961 2352
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 2362 3810
imp 3711 14152
imp 14153 89
imp 14151 14154
imp 14155 89
imp 14156 89
imp 2350 14157
imp 14158 89
imp 14159 89
imp 3947 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
imp 14165 136
all 14166
imp 14146 14167
imp 14167 14146
imp 14169 89
imp 14168 14170
imp 14171 89
imp 207 14172
imp 1611 14173
all 14174
spec 6072 17 6628
spec 14175 5 14176
spec 14144 1 14177
mp 2405 14178 11326
mp 207 14179 6628
mp 6064 6628 6628
intro 14181
intro 14182
mp 6067 14180 14183
intro 14184
dne 14185
mp 6061 14186 6628
mp 6063 14114 14187
intro 14188
mp 6076 6628 14189
mp 6065 6628 6628
intro 14191
intro 14192
mp 6067 14180 14193
intro 14194
dne 14195
imp 4557 14101
imp 14197 5215
imp 14198 89
imp 14199 89
all 14200
imp 1290 2710
imp 14202 89
imp 14203 89
all 14204
imp 14205 89
imp 2675 2407
imp 2405 14207
imp 14208 89
imp 14206 14209
imp 14210 89
imp 14211 89
imp 2694 14212
imp 14213 89
imp 14214 89
imp 2392 14215
imp 14216 89
imp 14217 89
all 14218
imp 14219 89
imp 1049 14220
imp 14221 2425
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
spec 2431 5 6628
spec 14226 127 14227
imp 5285 2396
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
imp 14233 14090
imp 14234 89
imp 14235 89
imp 2534 14236
imp 14237 89
imp 14238 89
imp 5271 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
imp 3821 89
all 14245
imp 14246 89
imp 3977 119
imp 14247 14248
imp 5971 3927
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 14254 6003
imp 14255 89
imp 14256 89
imp 3925 14257
imp 14258 89
imp 14259 89
imp 5957 14260
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
imp 6014 119
imp 14265 14266
all 14267
imp 9000 2396
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 14273 12484
imp 14274 89
imp 14275 89
imp 2394 14276
imp 14277 89
imp 14278 89
imp 12020 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 14284 119
imp 12495 14285
all 14286
all 14287
spec 4422 142 6628
spec 14288 17 14289
spec 14268 1 14290
spec 14249 5 14291
mp 14197 6628 6628
intro 14293
intro 14294
mp 14198 6628 14295
intro 14296
dne 14297
mp 4557 14298 6628
mp 14101 14292 14299
mp 14244 14300 6628
imp 4017 13135
spec 14302 1 6628
mp 14199 14303 6628
subst 13135 1 5 14301 14304
mp 2513 6628 14305
intro 14306
gen 14307
mp 14201 14228 14308
intro 14309
dne 14310
intro 14311
gen 14312
mp 6063 14196 14313
intro 14314
mp 6077 14190 14315
intro 14316
intro 14317
intro 14318
gen 14319
gen 14320
gen 14321
mp 6085 14082 14322
intro 14323
imp 5285 2395
all 14325
imp 4573 398
all 14327
imp 14328 10180
imp 10180 14328
imp 14330 89
imp 14329 14331
imp 14332 89
imp 2720 14333
imp 14326 14334
imp 2406 14335
imp 2674 14336
imp 3961 2709
all 14338
imp 10172 3617
all 14340
imp 14341 13822
imp 13822 14341
imp 14343 89
imp 14342 14344
imp 14345 89
imp 3810 14346
imp 14339 14347
imp 2675 14348
imp 3711 14349
all 14350
imp 5845 2351
all 14352
imp 10562 527
all 14354
imp 14355 13511
imp 13511 14355
imp 14357 89
imp 14356 14358
imp 14359 89
imp 5860 14360
imp 14353 14361
imp 2362 14362
imp 5854 14363
all 14364
all 14365
imp 9000 2351
all 14367
imp 2206 8972
all 14369
all 14370
imp 14371 2496
imp 14372 89
imp 14373 89
imp 1134 14374
imp 14375 89
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
all 14380
imp 14381 89
imp 14382 527
all 14383
imp 14384 2513
imp 2513 14384
imp 14386 89
imp 14385 14387
imp 14388 89
imp 12030 14389
imp 14368 14390
imp 2362 14391
imp 12029 14392
all 14393
all 14394
all 14395
spec 2526 142 6628
spec 14396 127 14397
spec 14366 17 14398
spec 14351 5 14399
spec 14337 1 14400
mp 1611 14401 6628
mp 2362 14402 6628
imp 14241 14326
imp 3974 14339
all 14405
imp 5871 14353
all 14407
all 14408
spec 2584 142 6628
spec 14409 17 14410
spec 14406 5 14411
spec 14404 1 14412
mp 4110 14413 6628
mp 2474 14403 14414
imp 14241 14089
imp 3974 3812
all 14417
imp 5871 5862
all 14419
all 14420
spec 2589 142 6628
spec 14421 17 14422
spec 14418 5 14423
spec 14416 1 14424
mp 4110 14425 6628
mp 1611 14426 6628
mp 2362 14427 6628
mp 2480 14415 14428
mp 2514 6628 6628
intro 14430
intro 14431
mp 2517 14429 14432
intro 14433
dne 14434
mp 2509 14435 6628
mp 2513 6628 14436
intro 14437
gen 14438
mp 4112 6628 14439
intro 14440
dne 14441
intro 14442
gen 14443
intro 14444
mp 6064 6628 14445
imp 4113 89
all 14447
imp 14135 89
all 14449
imp 14450 89
spec 2386 17 6628
spec 14451 1 14452
imp 2781 446
all 14454
mp 2515 6628 6628
intro 14456
intro 14457
mp 2517 14429 14458
intro 14459
dne 14460
imp 3977 13135
spec 14462 5 6628
spec 14242 1 6628
mp 4110 14464 6628
intro 14465
mp 14244 14463 14466
mp 2513 14461 14467
mp 2509 6628 14468
intro 14469
gen 14470
mp 4112 6628 14471
intro 14472
dne 14473
mp 14455 6628 14474
intro 14475
gen 14476
mp 14448 14453 14477
intro 14478
dne 14479
intro 14480
mp 6065 14446 14481
intro 14482
intro 14483
intro 14484
gen 14485
gen 14486
gen 14487
mp 6073 14324 14488
intro 14489
= 17 127
imp 14491 89
imp 14492 89
imp 2362 14493
imp 14494 89
imp 2719 14495
imp 14495 2719
imp 14497 89
imp 14496 14498
imp 14499 89
imp 2176 14500
imp 6671 14501
imp 4001 14502
imp 6642 89
imp 984 14504
imp 14505 89
imp 3809 14506
imp 14506 3809
imp 14508 89
imp 14507 14509
imp 14510 89
imp 6343 14511
imp 6972 14512
imp 3722 14513
all 14514
imp 5859 6036
imp 6036 5859
imp 14517 89
imp 14516 14518
imp 14519 89
imp 2050 14520
imp 7025 14521
imp 6866 14522
all 14523
all 14524
imp 9223 6036
imp 6036 9223
imp 14527 89
imp 14526 14528
imp 14529 89
imp 2050 14530
imp 7058 14531
imp 12529 14532
all 14533
all 14534
all 14535
spec 6048 142 6628
spec 14536 127 14537
spec 14525 17 14538
spec 14515 5 14539
spec 14503 1 14540
mp 4557 14541 6628
mp 5824 14542 6628
mp 2050 14543 6628
mp 6038 6628 6628
intro 14545
intro 14546
mp 6040 14544 14547
intro 14548
dne 14549
spec 10626 5 10627
mp 255 14551 6628
subst 1043 5 0 6628 7589
mp 9015 14552 14553
intro 14554
mp 984 6628 14555
imp 7851 3525
spec 204 5 6628
spec 14557 17 14558
mp 1378 14559 6628
mp 6033 14556 14560
intro 14561
mp 6036 14550 14562
intro 14563
intro 14564
intro 14565
gen 14566
gen 14567
intro 14568
intro 14569
gen 14570
gen 14571
gen 14572
mp 6059 14490 14573
intro 14574
spec 1632 142 6628
mp 4557 14576 6628
imp 9946 2199
imp 1968 2269
imp 14579 89
imp 14580 89
imp 9948 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
imp 9411 14595
imp 14596 89
imp 14578 14597
imp 14598 89
imp 9946 206
imp 2260 2026
imp 14601 89
imp 14602 89
imp 1968 14603
imp 14604 89
imp 14605 89
imp 9948 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
imp 9411 14620
imp 14621 89
imp 14600 14622
imp 14623 89
= 592 0
imp 14625 89
all 14626
imp 14627 89
imp 14628 983
= 2201 549
imp 2097 9951
imp 14631 89
imp 14632 89
imp 14630 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 7339 14647
imp 14648 89
imp 14629 14649
imp 14650 89
imp 14628 206
imp 2097 14603
imp 14653 89
imp 14654 89
imp 14630 14655
imp 14656 89
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
imp 14666 89
all 14667
imp 14668 89
imp 7339 14669
imp 14670 89
imp 14652 14671
imp 14672 89
imp 14673 119
imp 14651 14674
= 1807 0
imp 14676 89
all 14677
imp 14678 89
imp 14679 983
= 2 394
imp 14681 89
all 14682
imp 14683 89
= 2201 720
imp 2919 9951
imp 14686 89
imp 14687 89
imp 14685 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 14684 14702
imp 14703 89
imp 14680 14704
imp 14705 89
imp 14679 206
imp 2919 14603
imp 14708 89
imp 14709 89
imp 14685 14710
imp 14711 89
imp 14712 89
all 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 14684 14724
imp 14725 89
imp 14707 14726
imp 14727 89
imp 14728 119
imp 14706 14729
all 14730
= 5896 127
imp 14732 89
all 14733
imp 14734 89
imp 14735 983
= 2061 1361
imp 6572 2130
imp 14738 89
imp 14739 89
imp 14737 14740
imp 14741 89
imp 14742 89
all 14743
imp 14744 89
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
all 14752
imp 14753 89
imp 10144 14754
imp 14755 89
imp 14736 14756
imp 14757 89
imp 14735 206
imp 6572 2155
imp 14760 89
imp 14761 89
imp 14737 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 10144 14776
imp 14777 89
imp 14759 14778
imp 14779 89
imp 14780 119
imp 14758 14781
all 14782
all 14783
spec 2181 17 6628
spec 14784 0 14785
spec 14731 1 14786
spec 14675 51 14787
= 592 5
imp 14789 89
all 14790
imp 14791 89
imp 14792 983
= 2293 549
imp 2318 2127
imp 14795 89
imp 14796 89
imp 2097 14797
imp 14798 89
imp 14799 89
imp 14794 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
imp 393 14814
imp 14815 89
imp 14793 14816
imp 14817 89
subst 14818 5 0 6628 6628
mp 14624 14788 14819
spec 2290 17 6628
mp 14599 14820 14821
subst 2719 1 51 14822 6628
mp 7375 14577 14823
intro 14824
mp 984 6628 14825
= 695 127
imp 14827 89
all 14828
imp 14829 89
imp 14830 2199
= 128 127
imp 14832 89
all 14833
imp 14834 89
= 2061 542
imp 2121 2266
imp 14837 89
imp 14838 89
imp 1968 14839
imp 14840 89
imp 14841 89
imp 14836 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
imp 14847 89
all 14848
imp 14849 89
imp 14850 89
all 14851
imp 14852 89
imp 14853 89
all 14854
imp 14855 89
imp 14835 14856
imp 14857 89
imp 14831 14858
imp 14859 89
imp 14830 206
imp 1968 2155
imp 14862 89
imp 14863 89
imp 14836 14864
imp 14865 89
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14835 14878
imp 14879 89
imp 14861 14880
imp 14881 89
= 592 142
imp 14883 89
all 14884
imp 14885 89
imp 14886 983
= 143 142
imp 14888 89
all 14889
imp 14890 89
= 2883 549
imp 2097 2946
imp 14893 89
imp 14894 89
imp 14892 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
all 14907
imp 14908 89
imp 14891 14909
imp 14910 89
imp 14887 14911
imp 14912 89
imp 14886 206
imp 2943 2026
imp 14915 89
imp 14916 89
imp 2097 14917
imp 14918 89
imp 14919 89
imp 14892 14920
imp 14921 89
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 14891 14934
imp 14935 89
imp 14914 14936
imp 14937 89
imp 14938 119
imp 14913 14939
= 1807 394
imp 14941 89
all 14942
imp 14943 89
imp 14944 983
= 2528 394
imp 14946 89
all 14947
imp 14948 89
= 4158 720
imp 4220 2127
imp 14951 89
imp 14952 89
imp 2919 14953
imp 14954 89
imp 14955 89
imp 14950 14956
imp 14957 89
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
all 14965
imp 14966 89
imp 14967 89
all 14968
imp 14969 89
imp 14949 14970
imp 14971 89
imp 14945 14972
imp 14973 89
imp 14944 206
imp 2919 12110
imp 14976 89
imp 14977 89
imp 14950 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 14949 14992
imp 14993 89
imp 14975 14994
imp 14995 89
imp 14996 119
imp 14974 14997
all 14998
spec 14784 17 14785
spec 14999 1 15000
spec 14940 51 15001
subst 14818 5 17 6628 6628
mp 14882 15002 15003
spec 2342 17 6628
mp 14860 15004 15005
subst 2719 1 51 15006 6628
mp 7375 14577 15007
intro 15008
mp 6033 14826 15009
intro 15010
intro 15011
mp 6037 6628 15012
imp 405 89
imp 2176 206
imp 937 15015
imp 6343 206
imp 6316 15017
all 15018
spec 2054 17 6628
spec 15019 5 15020
spec 15016 1 15021
imp 302 453
spec 589 5 6628
spec 15023 17 15024
mp 15014 15025 6628
mp 2021 15022 15026
mp 2050 15027 6628
subst 847 1 0 15028 6731
spec 102 142 6628
subst 2719 0 1 15029 15030
mp 2479 6628 15031
intro 15032
imp 4001 14165
imp 15034 4015
imp 15035 89
imp 15036 207
all 15037
spec 2760 1 6628
spec 2759 142 15039
imp 5845 2710
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 2675 5860
imp 5854 15046
imp 15047 89
imp 15045 15048
imp 15049 89
imp 15050 89
imp 2694 15051
imp 15052 89
imp 15053 89
imp 5831 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 3722 15059
imp 15060 5878
imp 15061 89
imp 15062 89
all 15063
spec 12077 394 12078
spec 196 127 6628
= 1807 542
imp 15067 89
all 15068
imp 15069 89
imp 13458 12273
imp 15070 15071
imp 123 12405
imp 6542 15073
all 15074
spec 140 313 6628
spec 15075 142 15076
spec 15072 127 15077
= 127 142
imp 15079 89
imp 10054 89
imp 15081 12273
imp 13135 15082
spec 225 127 6628
spec 15083 142 15084
mp 2882 15085 6628
imp 15080 89
imp 2406 15087
mp 15080 6628 6628
intro 15089
intro 15090
mp 15088 6628 15091
intro 15092
dne 15093
mp 15080 15086 15094
mp 2976 15078 15095
imp 207 13458
imp 2719 15097
spec 991 142 6628
spec 15098 127 15099
imp 541 2649
all 15101
all 15102
imp 15103 9139
imp 15104 89
imp 15105 89
imp 1134 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 12476 3927
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 3724 12030
imp 12029 15120
imp 15121 89
imp 15119 15122
imp 15123 89
imp 15124 89
imp 3925 15125
imp 15126 89
imp 15127 89
imp 12465 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 6866 15133
imp 15134 12498
imp 15135 89
imp 8427 398
imp 15136 15137
imp 12534 2349
imp 11177 12689
imp 15140 89
imp 15141 89
all 15142
imp 15143 89
imp 12695 12559
imp 5624 15145
imp 15146 89
imp 15144 15147
imp 15148 89
imp 15149 89
imp 5490 15150
imp 15151 89
imp 15152 89
imp 15139 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
imp 12529 15158
imp 12575 983
imp 15160 89
imp 15159 15161
imp 15162 89
imp 10093 3617
imp 15163 15164
all 15165
imp 10618 2349
imp 2781 12880
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
imp 10619 2368
imp 2361 15173
imp 15174 89
imp 15172 15175
imp 15176 89
imp 15177 89
imp 15167 15178
imp 15179 89
imp 15180 89
imp 2769 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 2768 15186
imp 15187 2804
imp 15188 89
imp 1317 3994
imp 15189 15190
all 15191
all 15192
spec 2811 127 6628
spec 15193 542 15194
spec 15166 1 15195
spec 15138 142 15196
mp 15062 15197 6628
imp 541 3747
all 15199
all 15200
imp 15201 9167
imp 15202 89
imp 15203 89
imp 1134 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
= 18 1
spec 3 1 6628
= 18 13
refl 8
law 15216
subst 15215 5 0 6628 15217
subst 15213 2 1 15214 15218
imp 2877 2349
imp 2919 12160
imp 15221 89
imp 15222 89
imp 2884 15223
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
imp 2882 15237
imp 15238 89
imp 15220 15239
imp 15240 89
= 5896 394
imp 15242 89
all 15243
imp 15244 89
imp 15245 2393
= 2528 542
imp 15247 89
all 15248
imp 15249 89
= 4158 1361
imp 6572 4229
imp 15252 89
imp 15253 89
imp 15251 15254
imp 15255 89
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
imp 15250 15268
imp 15269 89
imp 15246 15270
imp 15271 89
imp 12019 2393
imp 14382 2710
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 15278 12033
imp 15279 89
imp 15280 89
imp 2633 15281
imp 15282 89
imp 15283 89
imp 15273 15284
imp 15285 89
imp 15286 89
all 15287
imp 15288 89
imp 6866 15289
imp 12046 2349
imp 15291 89
imp 15290 15292
imp 15293 89
imp 9000 3927
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 15299 15122
imp 15300 89
imp 15301 89
imp 5007 15302
imp 15303 89
imp 15304 89
imp 12020 15305
imp 15306 89
imp 15307 89
all 15308
imp 15309 89
imp 6866 15310
imp 15311 12048
imp 15312 89
imp 15313 6544
imp 15294 15314
imp 15272 15315
imp 12254 15316
imp 11177 3927
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
imp 15322 12588
imp 15323 89
imp 15324 89
imp 3925 15325
imp 15326 89
imp 15327 89
imp 15139 15328
imp 15329 89
imp 15330 89
all 15331
imp 15332 89
imp 12529 15333
imp 15334 15161
imp 15335 89
imp 12356 12689
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
imp 15341 15147
imp 15342 89
imp 15343 89
imp 5508 15344
imp 15345 89
imp 15346 89
imp 12580 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
imp 12529 15352
imp 15353 12602
imp 15354 89
imp 15355 10503
imp 15336 15356
imp 1930 15357
imp 5595 15358
all 15359
= 7243 549
imp 15361 89
all 15362
imp 15363 89
imp 15364 2349
= 3725 720
imp 15366 89
all 15367
imp 15368 89
= 12754 1933
imp 8658 12782
imp 15371 89
imp 15372 89
imp 15370 15373
imp 15374 89
imp 15375 89
all 15376
imp 15377 89
imp 15378 89
all 15379
imp 15380 89
imp 15381 89
all 15382
imp 15383 89
imp 15384 89
all 15385
imp 15386 89
imp 15369 15387
imp 15388 89
imp 15365 15389
imp 15390 89
imp 5770 2396
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
imp 2406 5687
imp 5681 15397
imp 15398 89
imp 15396 15399
imp 15400 89
imp 15401 89
imp 2534 15402
imp 15403 89
imp 15404 89
imp 5756 15405
imp 15406 89
imp 15407 89
all 15408
imp 15409 89
imp 5635 15410
imp 15411 5789
imp 15412 89
imp 12388 12880
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 10619 5687
imp 5681 15419
imp 15420 89
imp 15418 15421
imp 15422 89
imp 15423 89
imp 12867 15424
imp 15425 89
imp 15426 89
imp 12687 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
imp 5635 15432
imp 15433 12712
imp 15434 89
imp 15435 10511
imp 15413 15436
imp 15391 15437
imp 12633 15438
all 15439
all 15440
= 5896 1848
imp 15442 89
all 15443
imp 15444 89
+ 1853 542
= 17 15446
imp 15447 89
all 15448
imp 15449 89
imp 15450 89
imp 15445 15451
imp 15452 89
imp 15453 89
imp 10770 15454
imp 15455 89
imp 15456 89
imp 1134 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 12878 13098
imp 15466 89
imp 15467 89
all 15468
imp 15469 89
imp 13104 12845
imp 12366 15471
imp 15472 89
imp 15470 15473
imp 15474 89
imp 15475 89
imp 13082 15476
imp 15477 89
imp 15478 89
imp 12866 15479
imp 15480 89
imp 15481 89
all 15482
imp 15483 89
imp 12814 15484
imp 15485 12902
imp 15486 89
imp 15487 10563
imp 12865 15488
imp 12996 15489
imp 15465 15490
all 15491
all 15492
all 15493
imp 10172 13135
all 15495
imp 10562 123
all 15497
imp 13096 3927
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
imp 3724 13059
imp 13053 15504
imp 15505 89
imp 15503 15506
imp 15507 89
imp 15508 89
imp 5007 15509
imp 15510 89
imp 15511 89
imp 13080 15512
imp 15513 89
imp 15514 89
all 15515
imp 15516 89
imp 13007 15517
imp 15518 13121
imp 15519 89
imp 15520 13124
imp 13079 15521
imp 5956 15522
imp 12937 15523
all 15524
all 15525
all 15526
all 15527
imp 207 15528
imp 15498 15529
imp 6866 15530
imp 9000 123
all 15532
imp 1972 11119
all 15534
all 15535
imp 15536 5909
imp 15537 89
imp 15538 89
imp 1134 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 13288 6018
imp 13249 15548
imp 5956 15549
imp 15547 15550
all 15551
all 15552
all 15553
all 15554
imp 207 15555
imp 15533 15556
imp 12529 15557
all 15558
spec 6031 542 6628
spec 15559 394 15560
spec 15531 127 15561
mp 3722 15562 6628
imp 10562 10494
imp 5595 15564
imp 10713 4209
imp 15566 89
imp 15567 89
imp 1134 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 12319 119
imp 15576 15577
all 15578
imp 12356 119
imp 13668 15580
all 15581
all 15582
spec 1460 549 6628
spec 15583 542 15584
spec 15579 394 15585
spec 15565 1 15586
mp 12254 15587 6628
mp 10172 15588 6628
subst 13458 394 1 15589 6628
intro 15590
gen 15591
mp 15496 15563 15592
mp 2406 6628 6628
intro 15594
intro 15595
mp 15088 6628 15596
intro 15597
dne 15598
mp 2406 15593 15599
spec 15494 142 15600
spec 15441 17 15601
spec 15360 5 15602
spec 15317 1 15603
mp 6972 15604 6628
mp 15241 15605 6628
mp 5995 15606 6628
mp 15062 15607 6628
subst 5538 8 394 15608 15217
subst 10494 8 1 15219 15609
subst 15212 394 1 15610 6628
mp 15114 15198 15611
mp 11344 15100 15612
mp 2406 15613 15599
mp 5925 15096 15614
mp 14886 15066 15615
intro 15616
mp 984 6628 15617
intro 15618
gen 15619
mp 15064 15065 15620
intro 15621
dne 15622
intro 15623
gen 15624
mp 15038 15040 15625
mp 2479 6628 15626
intro 15627
mp 15014 15033 15628
intro 15629
dne 15630
intro 15631
mp 6038 15013 15632
intro 15633
intro 15634
intro 15635
intro 15636
gen 15637
gen 15638
gen 15639
gen 15640
gen 15641
mp 6049 14575 15642
intro 15643
= 142 208
imp 15645 89
all 15646
spec 367 127 6628
imp 10172 259
imp 10093 259
all 15650
spec 1321 542 6628
spec 7898 542 7903
mp 7896 15653 7905
mp 3711 6628 6628
intro 15655
intro 15656
mp 3721 6628 15657
intro 15658
dne 15659
mp 3711 15654 15660
mp 5488 15652 15661
spec 15651 394 15662
spec 15649 127 15663
mp 5920 15664 6628
mp 389 15648 15665
= 18 542
= 542 208
imp 15668 89
all 15669
spec 213 394 6628
mp 3724 15671 6628
= 3822 549
spec 9465 1 9466
= 2293 720
imp 13690 89
all 15676
spec 2430 1361 11999
= 3081 1361
= 1361 0
imp 15680 983
= 64 1797
imp 15682 89
imp 13096 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
imp 15680 89
imp 15689 13059
imp 13053 15690
imp 15691 89
imp 15688 15692
imp 15693 89
imp 15694 89
imp 15681 15695
imp 15696 89
imp 15697 89
imp 13080 15698
imp 15699 89
imp 15700 89
all 15701
imp 15702 89
imp 13007 15703
imp 15704 13121
imp 15705 89
imp 15706 89
all 15707
= 1797 0
imp 15709 983
= 64 1933
imp 15711 89
imp 1290 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 15709 89
imp 15718 2407
imp 2405 15719
imp 15720 89
imp 15717 15721
imp 15722 89
imp 15723 89
imp 15710 15724
imp 15725 89
imp 15726 89
imp 2392 15727
imp 15728 89
imp 15729 89
all 15730
imp 15731 89
imp 1049 15732
imp 15733 2425
imp 15734 89
imp 15735 89
all 15736
imp 15737 89
spec 2431 549 6628
spec 15738 1797 15739
= 4146 1797
* 1797 142
= 15742 0
imp 15743 983
* 1933 394
= 64 15745
imp 15746 89
imp 13264 15747
imp 15748 89
imp 15749 89
all 15750
imp 15751 89
imp 15743 89
imp 15753 13229
imp 13223 15754
imp 15755 89
imp 15752 15756
imp 15757 89
imp 15758 89
imp 15744 15759
imp 15760 89
imp 15761 89
imp 13250 15762
imp 15763 89
imp 15764 89
all 15765
imp 15766 89
imp 13177 15767
imp 15768 13286
imp 15769 89
imp 15770 89
all 15771
= 15745 0
imp 15773 983
* 1845 542
= 64 15775
imp 15776 89
imp 1290 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
imp 15773 89
imp 15783 2407
imp 2405 15784
imp 15785 89
imp 15782 15786
imp 15787 89
imp 15788 89
imp 15774 15789
imp 15790 89
imp 15791 89
imp 2392 15792
imp 15793 89
imp 15794 89
all 15795
imp 15796 89
imp 1049 15797
imp 15798 2425
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
* 720 17
spec 2431 15804 6628
spec 15803 1933 15805
= 3836 1933
= 4259 1
+ 5 17
= 5024 1845
imp 15709 2349
imp 13214 15712
imp 15812 89
imp 15813 89
all 15814
imp 15815 89
imp 15718 13229
imp 13223 15817
imp 15818 89
imp 15816 15819
imp 15820 89
imp 15821 89
imp 15811 15822
imp 15823 89
imp 15824 89
imp 13183 15825
imp 15826 89
imp 15827 89
all 15828
imp 15829 89
imp 13177 15830
imp 15831 13247
imp 15832 89
+ 1846 1
= 15834 8633
imp 15835 89
all 15836
imp 15837 89
+ 8638 1845
= 17 15839
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
imp 15838 15844
imp 15845 89
imp 15846 89
imp 13142 15847
imp 15848 89
imp 15849 89
imp 1134 15850
imp 15851 89
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
imp 8699 13030
all 15859
all 15860
+ 1809 1
= 15862 8705
imp 15863 89
all 15864
imp 15865 89
+ 8710 1808
= 17 15867
imp 15868 89
all 15869
imp 15870 89
imp 15871 89
imp 15866 15872
imp 15873 89
imp 15874 89
imp 15861 15875
imp 15876 89
imp 15877 89
imp 1134 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
= 1933 0
imp 15887 983
= 64 1845
imp 15889 89
imp 13414 15890
imp 15891 89
imp 15892 89
all 15893
imp 15894 89
imp 15887 89
imp 15896 13379
imp 13373 15897
imp 15898 89
imp 15895 15899
imp 15900 89
imp 15901 89
imp 15888 15902
imp 15903 89
imp 15904 89
imp 13400 15905
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
imp 13327 15910
imp 15911 13436
imp 15912 89
imp 15913 13001
imp 15886 15914
= 184 13014
imp 15916 89
all 15917
imp 15918 89
imp 15919 13200
all 15920
all 15921
s 5642
* 15923 5
s 15924
= 592 15925
imp 15926 89
all 15927
imp 15928 89
* 1 15925
+ 15930 142
= 17 15931
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
imp 15929 15936
imp 15937 89
imp 15938 89
imp 15922 15939
imp 15940 89
imp 15941 89
imp 1134 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
= 59 5642
imp 15951 89
all 15952
imp 15953 89
= 1 1799
imp 846 15955
imp 15954 15956
all 15957
imp 15958 89
imp 13373 15959
imp 15960 89
+ 5642 1
= 15962 51
imp 15963 89
all 15964
imp 15965 89
imp 15966 983
v n21
* 5 15968
s 15969
+ 15970 1
= 15971 1144
imp 15972 89
all 15973
imp 15974 89
+ 1149 15969
= 142 15976
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
imp 15975 15981
imp 15982 89
imp 355 15983
imp 1244 15984
all 15985
all 15986
imp 15987 1279
imp 15988 89
imp 15989 89
imp 1134 15990
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
all 15996
imp 15997 89
imp 15998 2352
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
= 754 5642
imp 16004 89
all 16005
imp 16006 89
* 5642 1
= 16008 5
imp 16009 89
all 16010
imp 16011 89
imp 16012 89
imp 2362 16013
imp 16007 16014
imp 16015 89
imp 16003 16016
imp 16017 89
imp 16018 89
imp 2350 16019
imp 16020 89
imp 16021 89
imp 15967 16022
imp 16023 89
imp 16024 89
all 16025
imp 16026 89
imp 15961 16027
imp 15961 89
imp 16029 206
imp 16030 89
imp 16028 16031
imp 16032 89
imp 16033 13171
imp 15950 16034
all 16035
imp 13403 1444
imp 16037 89
imp 16038 89
imp 1134 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
= 59 8695
imp 16048 89
all 16049
imp 16050 89
= 1 5642
imp 846 16052
imp 16051 16053
all 16054
imp 16055 89
imp 16007 16056
imp 16057 89
+ 8695 1
= 16059 51
imp 16060 89
all 16061
imp 16062 89
imp 16063 983
v n22
* 5 16065
s 16066
+ 16067 1
= 16068 1144
imp 16069 89
all 16070
imp 16071 89
+ 1149 16066
= 142 16073
imp 16074 89
all 16075
imp 16076 89
imp 16077 89
imp 16072 16078
imp 16079 89
imp 355 16080
imp 1244 16081
all 16082
all 16083
imp 16084 1279
imp 16085 89
imp 16086 89
imp 1134 16087
imp 16088 89
imp 16089 89
all 16090
imp 16091 89
imp 16092 89
all 16093
imp 16094 89
imp 16095 2352
imp 16096 89
imp 16097 89
all 16098
imp 16099 89
= 754 8695
imp 16101 89
all 16102
imp 16103 89
* 8695 1
= 16105 5
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
imp 2362 16110
imp 16104 16111
imp 16112 89
imp 16100 16113
imp 16114 89
imp 16115 89
imp 2350 16116
imp 16117 89
imp 16118 89
imp 16064 16119
imp 16120 89
imp 16121 89
all 16122
imp 16123 89
imp 16058 16124
imp 16058 89
imp 16126 206
imp 16127 89
imp 16125 16128
imp 16129 89
imp 16130 1043
imp 16047 16131
all 16132
all 16133
imp 13327 16134
spec 4144 1845 6628
spec 16135 1933 16136
mp 13177 16137 6628
spec 16036 1361 16138
spec 15915 5 16139
mp 15858 16140 6628
mp 15833 16141 6628
subst 1043 5 1933 16142 7589
= 12815 1845
imp 13182 2393
imp 2206 13200
all 16146
all 16147
imp 16148 2496
imp 16149 89
imp 16150 89
imp 1134 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
all 16157
imp 16158 89
imp 16159 2710
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
imp 2675 13229
imp 13223 16165
imp 16166 89
imp 16164 16167
imp 16168 89
imp 16169 89
imp 2633 16170
imp 16171 89
imp 16172 89
imp 16145 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
imp 13177 16178
imp 13245 2349
imp 16180 89
imp 16179 16181
imp 16182 89
imp 13438 206
imp 1930 16184
imp 15364 983
imp 12779 2127
imp 16187 89
imp 16188 89
imp 8658 16189
imp 16190 89
imp 16191 89
imp 15370 16192
imp 16193 89
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
imp 15369 16206
imp 16207 89
imp 16186 16208
imp 16209 89
imp 16033 206
imp 16210 16211
all 16212
= 593 1361
= 1189 1797
imp 13551 983
= 128 1361
imp 16217 89
all 16218
imp 16219 89
= 2061 1845
imp 8730 2130
imp 16222 89
imp 16223 89
imp 16221 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
imp 16220 16238
imp 16239 89
imp 16216 16240
imp 16241 89
imp 16130 206
imp 16242 16243
all 16244
all 16245
imp 10506 16246
imp 16215 16247
imp 15886 16248
imp 13327 16249
+ 8631 1
= 16251 15925
imp 16252 89
all 16253
imp 16254 89
+ 15930 1837
= 17 16256
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
imp 16255 16261
imp 16262 89
imp 16263 89
imp 15922 16264
imp 16265 89
imp 16266 89
imp 1134 16267
imp 16268 89
imp 16269 89
all 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
= 6 1933
= 59 13014
imp 16277 89
all 16278
imp 16279 89
= 1 8695
imp 846 16281
imp 16280 16282
all 16283
imp 16284 89
imp 16104 16285
imp 16286 89
+ 13014 1
= 16288 51
imp 16289 89
all 16290
imp 16291 89
imp 16292 983
v n23
* 5 16294
s 16295
+ 16296 1
= 16297 1144
imp 16298 89
all 16299
imp 16300 89
+ 1149 16295
= 142 16302
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
imp 16301 16307
imp 16308 89
imp 355 16309
imp 1244 16310
all 16311
all 16312
imp 16313 1279
imp 16314 89
imp 16315 89
imp 1134 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 16324 2352
imp 16325 89
imp 16326 89
all 16327
imp 16328 89
= 754 13014
imp 16330 89
all 16331
imp 16332 89
* 13014 1
= 16334 5
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
imp 2362 16339
imp 16333 16340
imp 16341 89
imp 16329 16342
imp 16343 89
imp 16344 89
imp 2350 16345
imp 16346 89
imp 16347 89
imp 16293 16348
imp 16349 89
imp 16350 89
all 16351
imp 16352 89
imp 16287 16353
imp 16287 89
imp 16355 206
imp 16356 89
imp 16354 16357
imp 16358 89
imp 16359 206
imp 2151 16360
all 16361
all 16362
imp 219 16363
imp 16276 16364
imp 16275 16365
imp 15961 16366
all 16367
= 184 13184
imp 16369 89
all 16370
imp 16371 89
imp 16372 13350
all 16373
all 16374
s 8695
* 16376 5
s 16377
= 1807 16378
imp 16379 89
all 16380
imp 16381 89
* 1 16378
+ 16383 394
= 17 16384
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
imp 16382 16389
imp 16390 89
imp 16391 89
imp 16375 16392
imp 16393 89
imp 16394 89
imp 1134 16395
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
= 59 13184
imp 16404 89
all 16405
imp 16406 89
= 1 13014
imp 846 16408
imp 16407 16409
all 16410
imp 16411 89
imp 16333 16412
imp 16413 89
+ 13184 1
= 16415 51
imp 16416 89
all 16417
imp 16418 89
imp 16419 983
v n24
* 5 16421
s 16422
+ 16423 1
= 16424 1144
imp 16425 89
all 16426
imp 16427 89
+ 1149 16422
= 142 16429
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
imp 16428 16434
imp 16435 89
imp 355 16436
imp 1244 16437
all 16438
all 16439
imp 16440 1279
imp 16441 89
imp 16442 89
imp 1134 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
imp 16451 2352
imp 16452 89
imp 16453 89
all 16454
imp 16455 89
= 754 13184
imp 16457 89
all 16458
imp 16459 89
* 13184 1
= 16461 5
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
imp 2362 16466
imp 16460 16467
imp 16468 89
imp 16456 16469
imp 16470 89
imp 16471 89
imp 2350 16472
imp 16473 89
imp 16474 89
imp 16420 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 16414 16480
imp 16414 89
imp 16482 206
imp 16483 89
imp 16481 16484
imp 16485 89
imp 16486 206
imp 2151 16487
all 16488
all 16489
imp 219 16490
imp 5825 16491
imp 16403 16492
imp 16058 16493
all 16494
all 16495
imp 1542 15984
all 16497
all 16498
imp 16499 4970
imp 16500 89
imp 16501 89
imp 1134 16502
imp 16503 89
imp 16504 89
all 16505
imp 16506 89
imp 16507 89
all 16508
imp 16509 89
= 59 13334
imp 16511 89
all 16512
imp 16513 89
= 1 13184
imp 846 16515
imp 16514 16516
all 16517
imp 16518 89
imp 16460 16519
imp 16520 89
+ 13334 1
= 16522 51
imp 16523 89
all 16524
imp 16525 89
imp 16526 983
v n25
* 5 16528
s 16529
+ 16530 1
= 16531 1144
imp 16532 89
all 16533
imp 16534 89
+ 1149 16529
= 142 16536
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 16535 16541
imp 16542 89
imp 355 16543
imp 1244 16544
all 16545
all 16546
imp 16547 1279
imp 16548 89
imp 16549 89
imp 1134 16550
imp 16551 89
imp 16552 89
all 16553
imp 16554 89
imp 16555 89
all 16556
imp 16557 89
imp 16558 2352
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
= 754 13334
imp 16564 89
all 16565
imp 16566 89
* 13334 1
= 16568 5
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
imp 2362 16573
imp 16567 16574
imp 16575 89
imp 16563 16576
imp 16577 89
imp 16578 89
imp 2350 16579
imp 16580 89
imp 16581 89
imp 16527 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 16521 16587
imp 16521 89
imp 16589 206
imp 16590 89
imp 16588 16591
imp 16592 89
imp 16593 206
imp 2151 16594
all 16595
all 16596
imp 219 16597
imp 5825 16598
imp 16510 16599
imp 16287 16600
all 16601
all 16602
all 16603
spec 5892 1845 6628
spec 16604 1933 16605
spec 16496 1361 16606
spec 16368 394 16607
spec 16250 142 16608
mp 13177 16609 6628
mp 15858 16610 6628
refl 1361
law 16612
subst 5629 1361 593 6628 16613
mp 16214 16611 16614
= 1807 1189
imp 16616 89
all 16617
imp 16618 89
= 5896 6
imp 16620 89
all 16621
imp 16622 89
imp 16623 13458
spec 282 142 6628
spec 16624 394 16625
imp 13289 89
all 16627
imp 16628 89
= 695 8705
imp 16630 89
all 16631
imp 16632 89
+ 8710 127
= 17 16634
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
imp 16633 16639
imp 16640 89
imp 16641 89
imp 15861 16642
imp 16643 89
imp 16644 89
imp 1134 16645
imp 16646 89
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
= 12815 5
imp 16654 89
all 16655
imp 16656 89
imp 16653 16657
spec 16658 1361 6628
mp 15858 16659 6628
subst 16629 1797 591 6628 16660
subst 12405 1361 593 6628 16661
mp 16619 16626 16662
mp 15250 16615 16663
spec 16213 127 16664
spec 16185 17 16665
mp 15272 16666 6628
mp 16183 16667 6628
subst 2762 17 0 16668 8838
add0 1933
law 16670
subst 16144 0 17 16669 16671
subst 15810 1933 5 16143 16672
imp 15773 2349
imp 13364 15777
imp 16675 89
imp 16676 89
all 16677
imp 16678 89
imp 15783 13379
imp 13373 16680
imp 16681 89
imp 16679 16682
imp 16683 89
imp 16684 89
imp 16674 16685
imp 16686 89
imp 16687 89
imp 13333 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
imp 13327 16693
imp 16694 13397
imp 16695 89
imp 13332 2393
imp 15887 2393
imp 2206 13350
all 16699
all 16700
imp 16701 2496
imp 16702 89
imp 16703 89
imp 1134 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
all 16710
imp 16711 89
imp 16712 15890
imp 16713 89
imp 16714 89
all 16715
imp 16716 89
imp 16717 15899
imp 16718 89
imp 16719 89
imp 16698 16720
imp 16721 89
imp 16722 89
imp 16697 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 13327 16728
imp 13395 2349
imp 16730 89
imp 16729 16731
imp 16732 89
imp 13438 4694
imp 16733 16734
imp 16696 16735
imp 15966 2393
= 15775 0
imp 16738 2393
imp 2206 15984
all 16740
all 16741
imp 16742 2496
imp 16743 89
imp 16744 89
imp 1134 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
* 1808 549
= 64 16754
imp 16755 89
imp 16753 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 16738 89
imp 16762 16013
imp 16007 16763
imp 16764 89
imp 16761 16765
imp 16766 89
imp 16767 89
imp 16739 16768
imp 16769 89
imp 16770 89
imp 16737 16771
imp 16772 89
imp 16773 89
all 16774
imp 16775 89
imp 15961 16776
imp 16029 2349
imp 16778 89
imp 16777 16779
imp 16780 89
imp 15966 2349
= 1845 0
imp 16783 2349
imp 16499 1889
imp 16785 89
imp 16786 89
imp 1134 16787
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
all 16793
imp 16794 89
= 64 1808
imp 16796 89
imp 16795 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
imp 16783 89
imp 16803 16013
imp 16007 16804
imp 16805 89
imp 16802 16806
imp 16807 89
imp 16808 89
imp 16784 16809
imp 16810 89
imp 16811 89
imp 16782 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
imp 15961 16817
imp 16029 983
imp 16819 89
imp 16818 16820
imp 16821 89
imp 15998 12689
imp 16823 89
imp 16824 89
all 16825
imp 16826 89
imp 12695 16013
imp 16007 16828
imp 16829 89
imp 16827 16830
imp 16831 89
imp 16832 89
imp 5508 16833
imp 16834 89
imp 16835 89
imp 15967 16836
imp 16837 89
imp 16838 89
all 16839
imp 16840 89
imp 15961 16841
imp 16842 16031
imp 16843 89
imp 16844 3978
imp 16822 16845
imp 16781 16846
all 16847
imp 16063 2393
= 16754 0
imp 16850 2393
imp 2206 16081
all 16852
all 16853
imp 16854 2496
imp 16855 89
imp 16856 89
imp 1134 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
all 16863
imp 16864 89
* 1837 720
= 64 16866
imp 16867 89
imp 16865 16868
imp 16869 89
imp 16870 89
all 16871
imp 16872 89
imp 16850 89
imp 16874 16110
imp 16104 16875
imp 16876 89
imp 16873 16877
imp 16878 89
imp 16879 89
imp 16851 16880
imp 16881 89
imp 16882 89
imp 16849 16883
imp 16884 89
imp 16885 89
all 16886
imp 16887 89
imp 16058 16888
imp 16126 2349
imp 16890 89
imp 16889 16891
imp 16892 89
imp 16063 2349
= 1808 0
imp 16895 2349
imp 1542 16081
all 16897
all 16898
imp 16899 1889
imp 16900 89
imp 16901 89
imp 1134 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
= 64 1837
imp 16911 89
imp 16910 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 16895 89
imp 16918 16110
imp 16104 16919
imp 16920 89
imp 16917 16921
imp 16922 89
imp 16923 89
imp 16896 16924
imp 16925 89
imp 16926 89
imp 16894 16927
imp 16928 89
imp 16929 89
all 16930
imp 16931 89
imp 16058 16932
imp 16126 983
imp 16934 89
imp 16933 16935
imp 16936 89
imp 16095 12880
imp 16938 89
imp 16939 89
all 16940
imp 16941 89
imp 10619 16110
imp 16104 16943
imp 16944 89
imp 16942 16945
imp 16946 89
imp 16947 89
imp 12867 16948
imp 16949 89
imp 16950 89
imp 16064 16951
imp 16952 89
imp 16953 89
all 16954
imp 16955 89
imp 16058 16956
imp 16957 16128
imp 16958 89
imp 16959 3978
imp 16937 16960
imp 16893 16961
all 16962
all 16963
imp 16292 2393
* 1837 142
= 16966 0
imp 16967 2393
imp 2206 16310
all 16969
all 16970
imp 16971 2496
imp 16972 89
imp 16973 89
imp 1134 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
* 1799 394
= 64 16983
imp 16984 89
imp 16982 16985
imp 16986 89
imp 16987 89
all 16988
imp 16989 89
imp 16967 89
imp 16991 16339
imp 16333 16992
imp 16993 89
imp 16990 16994
imp 16995 89
imp 16996 89
imp 16968 16997
imp 16998 89
imp 16999 89
imp 16965 17000
imp 17001 89
imp 17002 89
all 17003
imp 17004 89
imp 16287 17005
imp 16355 2349
imp 17007 89
imp 17006 17008
imp 17009 89
imp 16292 2349
= 1837 0
imp 17012 2349
imp 1542 16310
all 17014
all 17015
imp 17016 1889
imp 17017 89
imp 17018 89
imp 1134 17019
imp 17020 89
imp 17021 89
all 17022
imp 17023 89
imp 17024 89
all 17025
imp 17026 89
= 64 1799
imp 17028 89
imp 17027 17029
imp 17030 89
imp 17031 89
all 17032
imp 17033 89
imp 17012 89
imp 17035 16339
imp 16333 17036
imp 17037 89
imp 17034 17038
imp 17039 89
imp 17040 89
imp 17013 17041
imp 17042 89
imp 17043 89
imp 17011 17044
imp 17045 89
imp 17046 89
all 17047
imp 17048 89
imp 16287 17049
imp 16355 983
imp 17051 89
imp 17050 17052
imp 17053 89
imp 16324 2710
imp 17055 89
imp 17056 89
all 17057
imp 17058 89
imp 2675 16339
imp 16333 17060
imp 17061 89
imp 17059 17062
imp 17063 89
imp 17064 89
imp 2694 17065
imp 17066 89
imp 17067 89
imp 16293 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
imp 16287 17073
imp 17074 16357
imp 17075 89
imp 17076 3978
imp 17054 17077
imp 17010 17078
all 17079
all 17080
all 17081
imp 207 17082
imp 15718 17083
imp 16419 2393
imp 2206 16437
all 17086
all 17087
imp 17088 2496
imp 17089 89
imp 17090 89
imp 1134 17091
imp 17092 89
imp 17093 89
all 17094
imp 17095 89
imp 17096 89
all 17097
imp 17098 89
imp 17099 3905
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 3874 16466
imp 16460 17105
imp 17106 89
imp 17104 17107
imp 17108 89
imp 17109 89
imp 3903 17110
imp 17111 89
imp 17112 89
imp 17085 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 16414 17118
imp 16482 2349
imp 17120 89
imp 17119 17121
imp 17122 89
imp 16419 2349
imp 1542 16437
all 17125
all 17126
imp 17127 1889
imp 17128 89
imp 17129 89
imp 1134 17130
imp 17131 89
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
all 17136
imp 17137 89
imp 17138 3927
imp 17139 89
imp 17140 89
all 17141
imp 17142 89
imp 3724 16466
imp 16460 17144
imp 17145 89
imp 17143 17146
imp 17147 89
imp 17148 89
imp 3925 17149
imp 17150 89
imp 17151 89
imp 17124 17152
imp 17153 89
imp 17154 89
all 17155
imp 17156 89
imp 16414 17157
imp 16482 983
imp 17159 89
imp 17158 17160
imp 17161 89
imp 16451 2710
imp 17163 89
imp 17164 89
all 17165
imp 17166 89
imp 2675 16466
imp 16460 17168
imp 17169 89
imp 17167 17170
imp 17171 89
imp 17172 89
imp 2694 17173
imp 17174 89
imp 17175 89
imp 16420 17176
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
imp 16414 17181
imp 17182 16484
imp 17183 89
imp 17184 3978
imp 17162 17185
imp 17123 17186
all 17187
all 17188
all 17189
imp 207 17190
imp 984 17191
all 17192
spec 4027 1845 6628
spec 17193 1361 17194
spec 17084 127 17195
= 0 1361
= 246 1797
imp 17198 89
all 17199
imp 17200 89
spec 10626 1361 10627
imp 16653 259
imp 713 13200
all 17204
all 17205
imp 17206 1306
imp 17207 89
imp 17208 89
imp 1134 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
imp 17217 259
all 17218
= 246 1808
imp 17220 89
all 17221
imp 17222 89
spec 1321 1845 6628
spec 7898 1845 7903
mp 7896 17225 7905
mp 13053 6628 6628
intro 17227
intro 17228
mp 13176 6628 17229
intro 17230
dne 17231
mp 13053 17226 17232
mp 17223 17224 17233
spec 17219 1933 17234
spec 17203 1361 17235
mp 15858 17236 6628
mp 17201 17202 17237
subst 5629 1361 0 6628 16613
mp 17197 17238 17239
intro 17240
mp 15689 17196 17241
imp 1788 206
imp 1873 2026
imp 17244 89
imp 17245 89
imp 1836 17246
imp 17247 89
imp 17248 89
imp 1798 17249
imp 17250 89
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
imp 17260 89
all 17261
imp 17262 89
imp 1795 17263
imp 17264 89
imp 17243 17265
imp 17266 89
imp 17267 259
imp 1795 17268
spec 13809 142 13810
spec 17269 127 17270
mp 15250 17271 16663
mp 15272 17272 6628
mp 389 13616 17273
mp 7334 17274 13618
intro 17275
mp 2406 17242 17276
spec 16964 1 17277
spec 16848 5 17278
spec 16736 17 17279
mp 15770 17280 6628
mp 15833 17281 6628
mp 16183 17282 6628
subst 119 15809 1933 16673 17283
imp 13182 10618
imp 15887 10618
imp 2888 13200
all 17287
all 17288
imp 17289 12308
imp 17290 89
imp 17291 89
imp 1134 17292
imp 17293 89
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
all 17298
imp 17299 89
imp 17300 15890
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 15896 13229
imp 13223 17306
imp 17307 89
imp 17305 17308
imp 17309 89
imp 17310 89
imp 17286 17311
imp 17312 89
imp 17313 89
imp 17285 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 13177 17319
imp 13245 5489
imp 17321 89
imp 17320 17322
imp 17323 89
imp 13182 13081
imp 15680 13081
imp 1841 13200
all 17327
all 17328
imp 17329 13473
imp 17330 89
imp 17331 89
imp 1134 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17337 89
all 17338
imp 17339 89
imp 17340 15683
imp 17341 89
imp 17342 89
all 17343
imp 17344 89
imp 15689 13229
imp 13223 17346
imp 17347 89
imp 17345 17348
imp 17349 89
imp 17350 89
imp 17326 17351
imp 17352 89
imp 17353 89
imp 17325 17354
imp 17355 89
imp 17356 89
all 17357
imp 17358 89
imp 13177 17359
imp 13245 10618
imp 17361 89
imp 17360 17362
imp 17363 89
* 1361 1933
= 17365 0
imp 17366 983
* 1797 1845
= 64 17368
imp 17369 89
imp 13264 17370
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
imp 17366 89
imp 17376 13229
imp 13223 17377
imp 17378 89
imp 17375 17379
imp 17380 89
imp 17381 89
imp 17367 17382
imp 17383 89
imp 17384 89
imp 13250 17385
imp 17386 89
imp 17387 89
all 17388
imp 17389 89
imp 13177 17390
imp 17391 13286
imp 17392 89
= 17368 0
imp 17394 2349
* 1933 1808
= 64 17396
imp 17397 89
imp 13364 17398
imp 17399 89
imp 17400 89
all 17401
imp 17402 89
imp 17394 89
imp 17404 13379
imp 13373 17405
imp 17406 89
imp 17403 17407
imp 17408 89
imp 17409 89
imp 17395 17410
imp 17411 89
imp 17412 89
imp 13333 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 13327 17418
imp 17419 13397
imp 17420 89
imp 13332 15680
imp 15709 15680
imp 1803 13350
all 17424
all 17425
= 695 1811
imp 17427 89
all 17428
imp 17429 89
+ 1816 127
= 17 17431
imp 17432 89
all 17433
imp 17434 89
imp 17435 89
imp 17430 17436
imp 17437 89
imp 17438 89
imp 17426 17439
imp 17440 89
imp 17441 89
imp 1134 17442
imp 17443 89
imp 17444 89
all 17445
imp 17446 89
imp 17447 89
all 17448
imp 17449 89
imp 17450 15712
imp 17451 89
imp 17452 89
all 17453
imp 17454 89
imp 15718 13379
imp 13373 17456
imp 17457 89
imp 17455 17458
imp 17459 89
imp 17460 89
imp 17423 17461
imp 17462 89
imp 17463 89
imp 17422 17464
imp 17465 89
imp 17466 89
all 17467
imp 17468 89
imp 13327 17469
imp 13395 13081
imp 17471 89
imp 17470 17472
imp 17473 89
imp 16783 983
imp 13414 16797
imp 17476 89
imp 17477 89
all 17478
imp 17479 89
imp 16803 13379
imp 13373 17481
imp 17482 89
imp 17480 17483
imp 17484 89
imp 17485 89
imp 17475 17486
imp 17487 89
imp 17488 89
imp 13400 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
imp 13327 17494
imp 17495 13436
imp 17496 89
= 5 5826
imp 17497 17498
imp 17474 17499
imp 17421 17500
= 17396 0
imp 17502 2393
* 1845 1837
= 64 17504
imp 17505 89
imp 16753 17506
imp 17507 89
imp 17508 89
all 17509
imp 17510 89
imp 17502 89
imp 17512 16013
imp 16007 17513
imp 17514 89
imp 17511 17515
imp 17516 89
imp 17517 89
imp 17503 17518
imp 17519 89
imp 17520 89
imp 16737 17521
imp 17522 89
imp 17523 89
all 17524
imp 17525 89
imp 15961 17526
imp 17527 16779
imp 17528 89
imp 15887 2349
imp 16795 15890
imp 17531 89
imp 17532 89
all 17533
imp 17534 89
imp 15896 16013
imp 16007 17536
imp 17537 89
imp 17535 17538
imp 17539 89
imp 17540 89
imp 17530 17541
imp 17542 89
imp 17543 89
imp 16782 17544
imp 17545 89
imp 17546 89
all 17547
imp 17548 89
imp 15961 17549
imp 17550 16820
imp 17551 89
imp 16895 983
imp 15998 16912
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
imp 16918 16013
imp 16007 17559
imp 17560 89
imp 17558 17561
imp 17562 89
imp 17563 89
imp 17553 17564
imp 17565 89
imp 17566 89
imp 15967 17567
imp 17568 89
imp 17569 89
all 17570
imp 17571 89
imp 15961 17572
imp 17573 16031
imp 17574 89
imp 17575 3978
imp 17552 17576
imp 17529 17577
all 17578
= 17504 0
imp 17580 2393
* 1808 1799
= 64 17582
imp 17583 89
imp 16865 17584
imp 17585 89
imp 17586 89
all 17587
imp 17588 89
imp 17580 89
imp 17590 16110
imp 16104 17591
imp 17592 89
imp 17589 17593
imp 17594 89
imp 17595 89
imp 17581 17596
imp 17597 89
imp 17598 89
imp 16849 17599
imp 17600 89
imp 17601 89
all 17602
imp 17603 89
imp 16058 17604
imp 17605 16891
imp 17606 89
imp 16910 16797
imp 17608 89
imp 17609 89
all 17610
imp 17611 89
imp 16803 16110
imp 16104 17613
imp 17614 89
imp 17612 17615
imp 17616 89
imp 17617 89
imp 16784 17618
imp 17619 89
imp 17620 89
imp 16894 17621
imp 17622 89
imp 17623 89
all 17624
imp 17625 89
imp 16058 17626
imp 17627 16935
imp 17628 89
imp 17012 983
imp 16095 17029
imp 17631 89
imp 17632 89
all 17633
imp 17634 89
imp 17035 16110
imp 16104 17636
imp 17637 89
imp 17635 17638
imp 17639 89
imp 17640 89
imp 17630 17641
imp 17642 89
imp 17643 89
imp 16064 17644
imp 17645 89
imp 17646 89
all 17647
imp 17648 89
imp 16058 17649
imp 17650 16128
imp 17651 89
imp 17652 3978
imp 17629 17653
imp 17607 17654
all 17655
all 17656
* 1808 142
= 17658 0
imp 17659 2393
* 1837 394
= 64 17661
imp 17662 89
imp 16982 17663
imp 17664 89
imp 17665 89
all 17666
imp 17667 89
imp 17659 89
imp 17669 16339
imp 16333 17670
imp 17671 89
imp 17668 17672
imp 17673 89
imp 17674 89
imp 17660 17675
imp 17676 89
imp 17677 89
imp 16965 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
imp 16287 17683
imp 17684 17008
imp 17685 89
imp 17027 16912
imp 17687 89
imp 17688 89
all 17689
imp 17690 89
imp 16918 16339
imp 16333 17692
imp 17693 89
imp 17691 17694
imp 17695 89
imp 17696 89
imp 16896 17697
imp 17698 89
imp 17699 89
imp 17011 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 16287 17705
imp 17706 17052
imp 17707 89
imp 17708 17077
imp 17686 17709
all 17710
all 17711
all 17712
imp 207 17713
imp 15689 17714
spec 17193 720 17194
spec 17715 1797 17716
= 0 720
= 246 1361
imp 17719 89
all 17720
imp 17721 89
spec 10626 720 10627
= 12609 1933
imp 17724 89
all 17725
imp 17726 89
imp 17727 13081
= 5636 1797
imp 17729 89
all 17730
imp 17731 89
+ 1837 127
= 17733 1808
imp 15919 1649
all 17735
all 17736
= 1807 15925
imp 17738 89
all 17739
imp 17740 89
+ 15930 394
= 17 17742
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
imp 17741 17747
imp 17748 89
imp 17749 89
imp 17737 17750
imp 17751 89
imp 17752 89
imp 1134 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
all 17759
imp 17760 89
imp 16372 1649
all 17762
all 17763
= 592 16378
imp 17765 89
all 17766
imp 17767 89
+ 16383 142
= 17 17769
imp 17770 89
all 17771
imp 17772 89
imp 17773 89
imp 17768 17774
imp 17775 89
imp 17776 89
imp 17764 17777
imp 17778 89
imp 17779 89
imp 1134 17780
imp 17781 89
imp 17782 89
all 17783
imp 17784 89
imp 17785 89
all 17786
imp 17787 89
* 59 1845
= 17789 17
imp 17790 89
imp 1900 17791
imp 17792 89
imp 17793 89
imp 17788 17794
imp 17795 89
imp 17796 89
imp 17761 17797
imp 17798 89
imp 17799 89
imp 17734 17800
imp 17801 89
imp 17802 89
all 17803
imp 17804 89
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
all 17812
imp 17813 89
imp 17732 17814
imp 17815 89
imp 17728 17816
imp 17817 89
= 12815 1933
imp 17819 89
all 17820
imp 17821 89
= 12720 1845
imp 17823 89
all 17824
imp 17825 89
imp 17826 206
+ 1799 127
= 17828 1837
imp 17764 16392
imp 17830 89
imp 17831 89
imp 1134 17832
imp 17833 89
imp 17834 89
all 17835
imp 17836 89
imp 17837 89
all 17838
imp 17839 89
= 184 13334
imp 17841 89
all 17842
imp 17843 89
imp 17844 1649
all 17845
all 17846
s 13014
* 17848 5
s 17849
= 592 17850
imp 17851 89
all 17852
imp 17853 89
* 1 17850
+ 17855 142
= 17 17856
imp 17857 89
all 17858
imp 17859 89
imp 17860 89
imp 17854 17861
imp 17862 89
imp 17863 89
imp 17847 17864
imp 17865 89
imp 17866 89
imp 1134 17867
imp 17868 89
imp 17869 89
all 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 17875 2026
imp 17876 89
imp 17877 89
imp 17840 17878
imp 17879 89
imp 17880 89
imp 17829 17881
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
all 17893
imp 17894 89
imp 17822 17895
imp 17896 89
imp 17827 17897
imp 17898 89
imp 17899 259
imp 17822 17900
= 25 1845
imp 17902 89
all 17903
imp 17904 89
= 15834 17
imp 17906 89
all 17907
imp 17908 89
imp 17909 206
= 1931 1799
= 1807 17850
imp 17912 89
all 17913
imp 17914 89
+ 17855 394
= 17 17916
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
imp 17915 17921
imp 17922 89
imp 17923 89
imp 17847 17924
imp 17925 89
imp 17926 89
imp 1134 17927
imp 17928 89
imp 17929 89
all 17930
imp 17931 89
imp 17932 89
all 17933
imp 17934 89
imp 17935 2029
imp 17936 89
imp 17937 89
imp 17911 17938
imp 17939 89
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
all 17944
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
imp 17949 89
all 17950
imp 17951 89
imp 17905 17952
imp 17953 89
imp 17910 17954
imp 17955 89
imp 17956 259
imp 17905 17957
all 17958
spec 4032 1361 6628
spec 17959 1797 17960
spec 17901 720 17961
mp 17732 17962 16660
mp 17818 17963 6628
mp 17722 17723 17964
refl 720
law 17966
subst 12523 720 0 6628 17967
mp 17718 17965 17968
intro 17969
mp 13104 17717 17970
mp 15718 17971 6628
spec 17657 1 17972
spec 17579 549 17973
spec 17501 542 17974
imp 13364 4341
imp 17976 89
imp 17977 89
all 17978
imp 17979 89
imp 984 13379
imp 13373 17981
imp 17982 89
imp 17980 17983
imp 17984 89
imp 17985 89
imp 4339 17986
imp 17987 89
imp 17988 89
imp 13333 17989
imp 17990 89
imp 17991 89
all 17992
imp 17993 89
imp 13327 17994
imp 17995 13397
imp 17996 89
* 1361 127
* 720 1797
= 15742 1
* 593 127
* 1189 142
= 18002 1
* 720 591
* 1361 593
= 18005 9219
refl 1797
law 18007
subst 12808 1797 591 6628 18008
refl 18004
law 18010
subst 18006 591 1797 18009 18011
+ 10387 1
= 18013 593
imp 18014 89
all 18015
imp 18016 89
imp 18017 13081
+ 1976 127
= 18019 1941
imp 10785 1649
all 18021
all 18022
= 1807 10791
imp 18024 89
all 18025
imp 18026 89
+ 10796 394
= 17 18028
imp 18029 89
all 18030
imp 18031 89
imp 18032 89
imp 18027 18033
imp 18034 89
imp 18035 89
imp 18023 18036
imp 18037 89
imp 18038 89
imp 1134 18039
imp 18040 89
imp 18041 89
all 18042
imp 18043 89
imp 18044 89
all 18045
imp 18046 89
= 592 3055
imp 18048 89
all 18049
imp 18050 89
+ 3060 142
= 17 18052
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
imp 18051 18057
imp 18058 89
imp 18059 89
imp 3052 18060
imp 18061 89
imp 18062 89
imp 1134 18063
imp 18064 89
imp 18065 89
all 18066
imp 18067 89
imp 18068 89
all 18069
imp 18070 89
imp 18071 17794
imp 18072 89
imp 18073 89
imp 18047 18074
imp 18075 89
imp 18076 89
imp 18020 18077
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
imp 18088 89
all 18089
imp 18090 89
imp 16619 18091
imp 18092 89
imp 18018 18093
imp 18094 89
+ 9659 1
= 18096 1189
imp 18097 89
all 18098
imp 18099 89
imp 18100 206
= 5896 1783
imp 18102 89
all 18103
imp 18104 89
+ 1941 127
= 18106 2070
= 184 8703
imp 18108 89
all 18109
imp 18110 89
imp 18111 1649
all 18112
all 18113
s 1809
* 18115 5
s 18116
= 1807 18117
imp 18118 89
all 18119
imp 18120 89
* 1 18117
+ 18122 394
= 17 18123
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
imp 18121 18128
imp 18129 89
imp 18130 89
imp 18114 18131
imp 18132 89
imp 18133 89
imp 1134 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
= 592 10791
imp 18143 89
all 18144
imp 18145 89
+ 10796 142
= 17 18147
imp 18148 89
all 18149
imp 18150 89
imp 18151 89
imp 18146 18152
imp 18153 89
imp 18154 89
imp 18023 18155
imp 18156 89
imp 18157 89
imp 1134 18158
imp 18159 89
imp 18160 89
all 18161
imp 18162 89
imp 18163 89
all 18164
imp 18165 89
imp 18166 2026
imp 18167 89
imp 18168 89
imp 18142 18169
imp 18170 89
imp 18171 89
imp 18107 18172
imp 18173 89
imp 18174 89
all 18175
imp 18176 89
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
imp 18183 89
all 18184
imp 18185 89
imp 18105 18186
imp 18187 89
imp 18101 18188
imp 18189 89
* 1 593
= 18002 18191
imp 18190 18192
imp 1930 18193
+ 4612 1
= 18195 1783
imp 18196 89
all 18197
imp 18198 89
imp 18199 206
= 1784 1976
imp 18201 89
all 18202
imp 18203 89
+ 2070 127
= 18205 2892
= 184 15923
imp 18207 89
all 18208
imp 18209 89
imp 18210 1649
all 18211
all 18212
s 8631
* 18214 5
s 18215
= 1807 18216
imp 18217 89
all 18218
imp 18219 89
* 1 18216
+ 18221 394
= 17 18222
imp 18223 89
all 18224
imp 18225 89
imp 18226 89
imp 18220 18227
imp 18228 89
imp 18229 89
imp 18213 18230
imp 18231 89
imp 18232 89
imp 1134 18233
imp 18234 89
imp 18235 89
all 18236
imp 18237 89
imp 18238 89
all 18239
imp 18240 89
= 592 18117
imp 18242 89
all 18243
imp 18244 89
+ 18122 142
= 17 18246
imp 18247 89
all 18248
imp 18249 89
imp 18250 89
imp 18245 18251
imp 18252 89
imp 18253 89
imp 18114 18254
imp 18255 89
imp 18256 89
imp 1134 18257
imp 18258 89
imp 18259 89
all 18260
imp 18261 89
imp 18262 89
all 18263
imp 18264 89
imp 18265 2026
imp 18266 89
imp 18267 89
imp 18241 18268
imp 18269 89
imp 18270 89
imp 18206 18271
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
all 18277
imp 18278 89
imp 18279 89
all 18280
imp 18281 89
imp 18282 89
all 18283
imp 18284 89
imp 18204 18285
imp 18286 89
imp 18200 18287
imp 18288 89
* 1 1189
= 2210 18290
imp 18289 18291
imp 16210 18292
all 18293
+ 3138 1
= 18295 313
imp 18296 89
all 18297
imp 18298 89
imp 18299 206
= 695 1941
imp 18301 89
all 18302
imp 18303 89
= 3129 1846
= 184 16376
imp 18306 89
all 18307
imp 18308 89
imp 18309 1649
all 18310
all 18311
s 8703
* 18313 5
s 18314
= 1807 18315
imp 18316 89
all 18317
imp 18318 89
* 1 18315
+ 18320 394
= 17 18321
imp 18322 89
all 18323
imp 18324 89
imp 18325 89
imp 18319 18326
imp 18327 89
imp 18328 89
imp 18312 18329
imp 18330 89
imp 18331 89
imp 1134 18332
imp 18333 89
imp 18334 89
all 18335
imp 18336 89
imp 18337 89
all 18338
imp 18339 89
imp 18340 3168
imp 18341 89
imp 18342 89
imp 18305 18343
imp 18344 89
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
imp 18354 89
all 18355
imp 18356 89
imp 18304 18357
imp 18358 89
imp 18300 18359
imp 18360 89
= 1977 4057
imp 18361 18362
imp 16242 18363
all 18364
all 18365
spec 4063 394 6628
spec 18366 142 18367
spec 18294 127 18368
spec 18194 720 18369
mp 15272 18370 6628
= 7 1189
imp 18372 89
all 18373
imp 18374 89
imp 18375 15680
= 18106 142
* 59 1808
= 18378 17
imp 18379 89
imp 1900 18380
imp 18381 89
imp 18382 89
imp 18166 18383
imp 18384 89
imp 18385 89
imp 2236 18386
imp 18387 89
imp 18388 89
imp 18377 18389
imp 18390 89
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
all 18395
imp 18396 89
imp 18397 89
all 18398
imp 18399 89
imp 18400 89
all 18401
imp 18402 89
imp 12405 18403
imp 18404 89
imp 18376 18405
imp 18406 89
= 12720 5
imp 18408 89
all 18409
imp 18410 89
imp 18411 15680
= 2293 1837
imp 2318 18383
imp 18414 89
imp 18415 89
imp 17840 18416
imp 18417 89
imp 18418 89
imp 18413 18419
imp 18420 89
imp 18421 89
all 18422
imp 18423 89
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 16629 18433
imp 18434 89
imp 18412 18435
imp 18436 89
subst 18437 1797 591 6628 6628
subst 18407 1361 593 6628 18438
mp 18095 18371 18439
subst 18003 18004 17999 18012 18440
= 15742 4889
refl 17998
law 18443
subst 18442 1361 593 6628 18444
subst 18000 18001 17999 18441 18445
subst 17997 17998 17999 18446 6628
mp 17393 17975 18447
mp 17364 18448 6628
mp 17324 18449 6628
subst 847 1 3836 18450 6731
subst 15808 1 1933 17284 18451
mp 15807 6628 18452
intro 18453
gen 18454
mp 15772 15806 18455
intro 18456
dne 18457
mp 15741 6628 18458
intro 18459
gen 18460
mp 15708 15740 18461
intro 18462
dne 18463
mp 15679 6628 18464
intro 18465
gen 18466
mp 15677 15678 18467
intro 18468
dne 18469
mp 15675 6628 18470
intro 18471
gen 18472
mp 3256 15674 18473
intro 18474
dne 18475
mp 15673 6628 18476
intro 18477
gen 18478
mp 15670 15672 18479
intro 18480
dne 18481
mp 15667 6628 18482
intro 18483
gen 18484
mp 15647 15666 18485
intro 18486
dne 18487
intro 18488
intro 18489
intro 18490
intro 18491
gen 18492
gen 18493
gen 18494
gen 18495
intro 18496
intro 18497
intro 18498
gen 18499
gen 18500
gen 18501
mp 6032 15644 18502
intro 18503
imp 4550 89
all 18505
spec 1713 142 6628
imp 1900 89
all 18508
spec 1713 17 6628
imp 13096 2710
imp 18511 89
imp 18512 89
all 18513
imp 18514 89
imp 2675 13059
imp 13053 18516
imp 18517 89
imp 18515 18518
imp 18519 89
imp 18520 89
imp 2694 18521
imp 18522 89
imp 18523 89
imp 13080 18524
imp 18525 89
imp 18526 89
all 18527
imp 18528 89
imp 13007 18529
imp 18530 13121
imp 18531 89
imp 18532 89
all 18533
spec 12077 1797 12078
imp 13264 2710
imp 18536 89
imp 18537 89
all 18538
imp 18539 89
imp 18540 16167
imp 18541 89
imp 18542 89
imp 2694 18543
imp 18544 89
imp 18545 89
imp 13250 18546
imp 18547 89
imp 18548 89
all 18549
imp 18550 89
imp 13177 18551
imp 18552 13286
imp 18553 89
imp 18554 89
all 18555
spec 12077 1933 12078
imp 13414 2710
imp 18558 89
imp 18559 89
all 18560
imp 18561 89
imp 2675 13379
imp 13373 18563
imp 18564 89
imp 18562 18565
imp 18566 89
imp 18567 89
imp 2694 18568
imp 18569 89
imp 18570 89
imp 13400 18571
imp 18572 89
imp 18573 89
all 18574
imp 18575 89
imp 13327 18576
imp 18577 13436
imp 18578 89
imp 18579 89
all 18580
spec 12077 1845 12078
= 11002 0
imp 18583 983
* 1933 542
= 64 18585
imp 18586 89
imp 15998 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 18583 89
imp 18593 16013
imp 16007 18594
imp 18595 89
imp 18592 18596
imp 18597 89
imp 18598 89
imp 18584 18599
imp 18600 89
imp 18601 89
imp 15967 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
imp 15961 18607
imp 18608 16031
imp 18609 89
imp 18610 89
all 18611
= 18585 0
imp 18613 983
* 1845 549
= 64 18615
imp 18616 89
imp 1290 18617
imp 18618 89
imp 18619 89
all 18620
imp 18621 89
imp 18613 89
imp 18623 2407
imp 2405 18624
imp 18625 89
imp 18622 18626
imp 18627 89
imp 18628 89
imp 18614 18629
imp 18630 89
imp 18631 89
imp 2392 18632
imp 18633 89
imp 18634 89
all 18635
imp 18636 89
imp 1049 18637
imp 18638 2425
imp 18639 89
imp 18640 89
all 18641
imp 18642 89
spec 2431 10665 6628
spec 18643 1808 18644
= 12015 0
imp 18646 89
all 18647
imp 18648 89
spec 3273 720 6628
+ 1361 3822
+ 18651 1
+ 0 3822
= 18652 18653
imp 18654 89
all 18655
imp 18656 89
+ 1797 5
+ 18658 1
+ 0 5
= 18659 18660
imp 18661 89
all 18662
imp 18663 89
= 12530 0
imp 18665 89
all 18666
imp 18667 89
imp 18664 18668
+ 1933 5
+ 18670 1
= 18671 18
imp 18672 89
all 18673
imp 18674 89
= 5636 17
imp 18676 89
all 18677
imp 18678 89
imp 18675 18679
all 18680
spec 181 720 6628
spec 18681 0 18682
spec 18669 18 18683
= 143 18653
imp 18685 89
all 18686
imp 18687 89
= 18652 142
imp 18689 89
all 18690
imp 18691 89
+ 1797 2293
+ 18693 1
= 18694 394
imp 18695 89
all 18696
imp 18697 89
= 18694 5
imp 18699 89
all 18700
imp 18701 89
imp 13135 18702
imp 18698 18703
+ 0 18
+ 1933 3081
+ 18706 1
= 18707 17
imp 18708 89
all 18709
imp 18710 89
= 18707 5
imp 18712 89
all 18713
imp 18714 89
imp 123 18715
imp 18711 18716
all 18717
+ 720 18
spec 140 18719 6628
spec 18718 127 18720
spec 18704 18705 18721
= 18719 127
= 18651 1
imp 18724 18702
spec 125 18719 6628
spec 18725 127 18726
+ 5 127
= 18728 1
+ 720 5
+ 18730 17
+ 1361 17
+ 18732 127
= 18733 1
+ 17 720
+ 5 18735
= 1 18651
+ 720 15809
+ 17 127
+ 1361 18739
= 18740 1
+ 720 17
+ 5 18742
+ 17 1796
= 18744 25
+ 1 1361
= 12015 18746
spec 15 720 6628
spec 18747 17 18748
refl 18743
law 18750
subst 18745 18742 18735 18749 18751
+ 1361 25
+ 17 12015
= 18753 18754
+ 1797 8
+ 5 12530
= 18756 18757
all 18758
spec 34 720 6628
spec 18759 5 18760
spec 18755 17 18761
subst 18741 18743 18736 18752 18762
= 18651 12015
= 128 5024
spec 15 17 6628
spec 18765 5 18766
refl 18719
law 18768
subst 18764 18 15809 18767 18769
subst 18724 18738 18736 18763 18770
subst 18737 18719 18736 18771 18769
+ 5 720
+ 18773 17
+ 17 1361
+ 18775 127
= 18776 1
+ 18775 1
= 18778 18754
+ 127 8
= 174 18780
all 18781
spec 23 5 6628
spec 18782 720 18783
spec 18779 17 18784
subst 18777 18743 18736 18752 18785
= 18733 5024
spec 18747 5 18748
refl 18731
law 18789
subst 18787 18730 18773 18788 18790
subst 18734 18774 18736 18786 18791
subst 18734 18736 18719 18772 18792
= 18728 5024
imp 16795 3927
imp 18795 89
imp 18796 89
all 18797
imp 18798 89
imp 3724 16013
imp 16007 18800
imp 18801 89
imp 18799 18802
imp 18803 89
imp 18804 89
imp 3925 18805
imp 18806 89
imp 18807 89
imp 16782 18808
imp 18809 89
imp 18810 89
all 18811
imp 18812 89
imp 15961 18813
imp 18814 16820
imp 18815 89
imp 15966 15680
imp 1803 15984
all 18818
all 18819
imp 18820 17439
imp 18821 89
imp 18822 89
imp 1134 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
all 18829
imp 18830 89
imp 18831 15712
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
imp 15718 16013
imp 16007 18837
imp 18838 89
imp 18836 18839
imp 18840 89
imp 18841 89
imp 17423 18842
imp 18843 89
imp 18844 89
imp 18817 18845
imp 18846 89
imp 18847 89
all 18848
imp 18849 89
imp 15961 18850
imp 16029 13081
imp 18852 89
imp 18851 18853
imp 18854 89
imp 18613 2349
imp 16910 18617
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
imp 18623 16110
imp 16104 18862
imp 18863 89
imp 18861 18864
imp 18865 89
imp 18866 89
imp 18856 18867
imp 18868 89
imp 18869 89
imp 16894 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
imp 16058 18875
imp 18876 16935
imp 18877 89
imp 16063 15709
imp 15887 15709
imp 8627 16081
all 18881
all 18882
= 695 8633
imp 18884 89
all 18885
imp 18886 89
+ 8638 127
= 17 18888
imp 18889 89
all 18890
imp 18891 89
imp 18892 89
imp 18887 18893
imp 18894 89
imp 18895 89
imp 18883 18896
imp 18897 89
imp 18898 89
imp 1134 18899
imp 18900 89
imp 18901 89
all 18902
imp 18903 89
imp 18904 89
all 18905
imp 18906 89
imp 18907 15890
imp 18908 89
imp 18909 89
all 18910
imp 18911 89
imp 15896 16110
imp 16104 18913
imp 18914 89
imp 18912 18915
imp 18916 89
imp 18917 89
imp 18880 18918
imp 18919 89
imp 18920 89
imp 18879 18921
imp 18922 89
imp 18923 89
all 18924
imp 18925 89
imp 16058 18926
imp 16126 15680
imp 18928 89
imp 18927 18929
imp 18930 89
imp 16095 12689
imp 18932 89
imp 18933 89
all 18934
imp 18935 89
imp 12695 16110
imp 16104 18937
imp 18938 89
imp 18936 18939
imp 18940 89
imp 18941 89
imp 5508 18942
imp 18943 89
imp 18944 89
imp 16064 18945
imp 18946 89
imp 18947 89
all 18948
imp 18949 89
imp 16058 18950
imp 18951 16128
imp 18952 89
= 5 12015
imp 18953 18954
imp 18931 18955
imp 18878 18956
= 18615 0
imp 18958 2393
* 1808 720
= 64 18960
imp 18961 89
imp 16982 18962
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
imp 18958 89
imp 18968 16339
imp 16333 18969
imp 18970 89
imp 18967 18971
imp 18972 89
imp 18973 89
imp 18959 18974
imp 18975 89
imp 18976 89
imp 16965 18977
imp 18978 89
imp 18979 89
all 18980
imp 18981 89
imp 16287 18982
imp 18983 17008
imp 18984 89
imp 17027 16797
imp 18986 89
imp 18987 89
all 18988
imp 18989 89
imp 16803 16339
imp 16333 18991
imp 18992 89
imp 18990 18993
imp 18994 89
imp 18995 89
imp 16784 18996
imp 18997 89
imp 18998 89
imp 17011 18999
imp 19000 89
imp 19001 89
all 19002
imp 19003 89
imp 16287 19004
imp 19005 17052
imp 19006 89
imp 16324 12880
imp 19008 89
imp 19009 89
all 19010
imp 19011 89
imp 10619 16339
imp 16333 19013
imp 19014 89
imp 19012 19015
imp 19016 89
imp 19017 89
imp 12867 19018
imp 19019 89
imp 19020 89
imp 16293 19021
imp 19022 89
imp 19023 89
all 19024
imp 19025 89
imp 16287 19026
imp 19027 16357
imp 19028 89
imp 19029 3978
imp 19007 19030
imp 18985 19031
all 19032
= 18960 0
imp 19034 2393
* 1837 1361
= 64 19036
imp 19037 89
imp 17099 19038
imp 19039 89
imp 19040 89
all 19041
imp 19042 89
imp 19034 89
imp 19044 16466
imp 16460 19045
imp 19046 89
imp 19043 19047
imp 19048 89
imp 19049 89
imp 19035 19050
imp 19051 89
imp 19052 89
imp 17085 19053
imp 19054 89
imp 19055 89
all 19056
imp 19057 89
imp 16414 19058
imp 19059 17121
imp 19060 89
imp 17138 16912
imp 19062 89
imp 19063 89
all 19064
imp 19065 89
imp 16918 16466
imp 16460 19067
imp 19068 89
imp 19066 19069
imp 19070 89
imp 19071 89
imp 16896 19072
imp 19073 89
imp 19074 89
imp 17124 19075
imp 19076 89
imp 19077 89
all 19078
imp 19079 89
imp 16414 19080
imp 19081 17160
imp 19082 89
imp 16451 13098
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
imp 13104 16466
imp 16460 19089
imp 19090 89
imp 19088 19091
imp 19092 89
imp 19093 89
imp 13082 19094
imp 19095 89
imp 19096 89
imp 16420 19097
imp 19098 89
imp 19099 89
all 19100
imp 19101 89
imp 16414 19102
imp 19103 16484
imp 19104 89
imp 19105 3978
imp 19083 19106
imp 19061 19107
all 19108
all 19109
imp 16526 2393
imp 2206 16544
all 19112
all 19113
imp 19114 2496
imp 19115 89
imp 19116 89
imp 1134 19117
imp 19118 89
imp 19119 89
all 19120
imp 19121 89
imp 19122 89
all 19123
imp 19124 89
imp 19125 16985
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
imp 16991 16573
imp 16567 19131
imp 19132 89
imp 19130 19133
imp 19134 89
imp 19135 89
imp 16968 19136
imp 19137 89
imp 19138 89
imp 19111 19139
imp 19140 89
imp 19141 89
all 19142
imp 19143 89
imp 16521 19144
imp 16589 2349
imp 19146 89
imp 19145 19147
imp 19148 89
imp 16526 2349
imp 1542 16544
all 19151
all 19152
imp 19153 1889
imp 19154 89
imp 19155 89
imp 1134 19156
imp 19157 89
imp 19158 89
all 19159
imp 19160 89
imp 19161 89
all 19162
imp 19163 89
imp 19164 17029
imp 19165 89
imp 19166 89
all 19167
imp 19168 89
imp 17035 16573
imp 16567 19170
imp 19171 89
imp 19169 19172
imp 19173 89
imp 19174 89
imp 17013 19175
imp 19176 89
imp 19177 89
imp 19150 19178
imp 19179 89
imp 19180 89
all 19181
imp 19182 89
imp 16521 19183
imp 16589 983
imp 19185 89
imp 19184 19186
imp 19187 89
imp 16558 2710
imp 19189 89
imp 19190 89
all 19191
imp 19192 89
imp 2675 16573
imp 16567 19194
imp 19195 89
imp 19193 19196
imp 19197 89
imp 19198 89
imp 2694 19199
imp 19200 89
imp 19201 89
imp 16527 19202
imp 19203 89
imp 19204 89
all 19205
imp 19206 89
imp 16521 19207
imp 19208 16591
imp 19209 89
imp 19210 3978
imp 19188 19211
imp 19149 19212
all 19213
all 19214
all 19215
imp 207 19216
imp 15718 19217
= 59 15968
imp 19219 89
all 19220
imp 19221 89
= 1 13334
imp 846 19223
imp 19222 19224
all 19225
imp 19226 89
imp 16567 19227
imp 19228 89
+ 15968 1
= 19230 51
imp 19231 89
all 19232
imp 19233 89
imp 19234 2393
v n26
* 5 19236
s 19237
+ 19238 1
= 19239 1144
imp 19240 89
all 19241
imp 19242 89
+ 1149 19237
= 142 19244
imp 19245 89
all 19246
imp 19247 89
imp 19248 89
imp 19243 19249
imp 19250 89
imp 355 19251
imp 2206 19252
all 19253
all 19254
imp 19255 2496
imp 19256 89
imp 19257 89
imp 1134 19258
imp 19259 89
imp 19260 89
all 19261
imp 19262 89
imp 19263 89
all 19264
imp 19265 89
imp 19266 3905
imp 19267 89
imp 19268 89
all 19269
imp 19270 89
= 754 15968
imp 19272 89
all 19273
imp 19274 89
* 15968 1
= 19276 5
imp 19277 89
all 19278
imp 19279 89
imp 19280 89
imp 3874 19281
imp 19275 19282
imp 19283 89
imp 19271 19284
imp 19285 89
imp 19286 89
imp 3903 19287
imp 19288 89
imp 19289 89
imp 19235 19290
imp 19291 89
imp 19292 89
all 19293
imp 19294 89
imp 19229 19295
imp 19229 89
imp 19297 2349
imp 19298 89
imp 19296 19299
imp 19300 89
imp 19234 2349
imp 1542 19252
all 19303
all 19304
imp 19305 1889
imp 19306 89
imp 19307 89
imp 1134 19308
imp 19309 89
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
all 19314
imp 19315 89
imp 19316 3927
imp 19317 89
imp 19318 89
all 19319
imp 19320 89
imp 3724 19281
imp 19275 19322
imp 19323 89
imp 19321 19324
imp 19325 89
imp 19326 89
imp 3925 19327
imp 19328 89
imp 19329 89
imp 19302 19330
imp 19331 89
imp 19332 89
all 19333
imp 19334 89
imp 19229 19335
imp 19297 983
imp 19337 89
imp 19336 19338
imp 19339 89
imp 19234 983
imp 1244 19252
all 19342
all 19343
imp 19344 1279
imp 19345 89
imp 19346 89
imp 1134 19347
imp 19348 89
imp 19349 89
all 19350
imp 19351 89
imp 19352 89
all 19353
imp 19354 89
imp 19355 2710
imp 19356 89
imp 19357 89
all 19358
imp 19359 89
imp 2675 19281
imp 19275 19361
imp 19362 89
imp 19360 19363
imp 19364 89
imp 19365 89
imp 2694 19366
imp 19367 89
imp 19368 89
imp 19341 19369
imp 19370 89
imp 19371 89
all 19372
imp 19373 89
imp 19229 19374
imp 19297 206
imp 19376 89
imp 19375 19377
imp 19378 89
imp 19379 3978
imp 19340 19380
imp 19301 19381
all 19382
all 19383
all 19384
imp 207 19385
imp 984 19386
all 19387
spec 4027 1837 6628
spec 19388 1361 19389
spec 19218 142 19390
= 15834 1933
imp 19392 89
all 19393
imp 19394 89
imp 19395 15680
= 5636 1845
imp 19397 89
all 19398
imp 19399 89
= 17733 1799
imp 17788 18383
imp 19402 89
imp 19403 89
imp 17935 19404
imp 19405 89
imp 19406 89
imp 19401 19407
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
imp 19418 89
all 19419
imp 19420 89
imp 19400 19421
imp 19422 89
imp 19396 19423
imp 19424 89
= 12815 1808
imp 19426 89
all 19427
imp 19428 89
= 15862 1845
imp 19430 89
all 19431
imp 19432 89
imp 19433 206
= 17828 5642
= 184 15968
imp 19436 89
all 19437
imp 19438 89
imp 19439 1649
all 19440
all 19441
s 13184
* 19443 5
s 19444
= 1807 19445
imp 19446 89
all 19447
imp 19448 89
* 1 19445
+ 19450 394
= 17 19451
imp 19452 89
all 19453
imp 19454 89
imp 19455 89
imp 19449 19456
imp 19457 89
imp 19458 89
imp 19442 19459
imp 19460 89
imp 19461 89
imp 1134 19462
imp 19463 89
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
imp 19470 17878
imp 19471 89
imp 19472 89
imp 19435 19473
imp 19474 89
imp 19475 89
all 19476
imp 19477 89
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 19429 19487
imp 19488 89
imp 19434 19489
imp 19490 89
imp 19491 259
imp 19429 19492
= 25 1837
imp 19494 89
all 19495
imp 19496 89
= 16251 17
imp 19498 89
all 19499
imp 19500 89
imp 19501 206
= 1931 8695
= 184 16065
imp 19504 89
all 19505
imp 19506 89
imp 19507 1649
all 19508
all 19509
s 13334
* 19511 5
s 19512
= 1807 19513
imp 19514 89
all 19515
imp 19516 89
* 1 19513
+ 19518 394
= 17 19519
imp 19520 89
all 19521
imp 19522 89
imp 19523 89
imp 19517 19524
imp 19525 89
imp 19526 89
imp 19510 19527
imp 19528 89
imp 19529 89
imp 1134 19530
imp 19531 89
imp 19532 89
all 19533
imp 19534 89
imp 19535 89
all 19536
imp 19537 89
imp 19538 2029
imp 19539 89
imp 19540 89
imp 19503 19541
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
imp 19497 19555
imp 19556 89
imp 19502 19557
imp 19558 89
imp 19559 259
imp 19497 19560
all 19561
spec 4032 1933 6628
spec 19562 1797 19563
spec 19493 1361 19564
mp 19400 19565 6628
mp 19425 19566 6628
mp 17201 17202 19567
mp 17197 19568 17239
intro 19569
mp 15689 19391 19570
= 0 142
spec 10626 142 10627
= 1784 2072
imp 19574 89
all 19575
imp 19576 89
+ 2077 549
= 17 19578
imp 19579 89
all 19580
imp 19581 89
imp 19582 89
imp 19577 19583
imp 19584 89
imp 19585 89
imp 2069 19586
imp 19587 89
imp 19588 89
imp 1134 19589
imp 19590 89
imp 19591 89
all 19592
imp 19593 89
imp 19594 89
all 19595
imp 19596 89
imp 2891 12308
imp 19598 89
imp 19599 89
imp 1134 19600
imp 19601 89
imp 19602 89
all 19603
imp 19604 89
imp 19605 89
all 19606
imp 19607 89
imp 19608 259
spec 1765 549 6628
spec 19609 142 19610
mp 19597 19611 6628
mp 1598 19573 19612
subst 4551 142 0 6628 9201
mp 19572 19613 19614
intro 19615
mp 2675 19571 19616
spec 19110 1 19617
spec 19033 720 19618
spec 18957 5 19619
mp 18610 19620 6628
mp 18855 19621 6628
mp 18816 19622 6628
refl 42
law 19624
subst 18794 1 18730 19623 19625
subst 18729 18731 18719 18793 19626
imp 5489 2393
imp 16753 12689
imp 19629 89
imp 19630 89
all 19631
imp 19632 89
imp 19633 16830
imp 19634 89
imp 19635 89
imp 19628 19636
imp 19637 89
imp 19638 89
imp 16737 19639
imp 19640 89
imp 19641 89
all 19642
imp 19643 89
imp 15961 19644
imp 19645 16779
imp 19646 89
imp 15966 1789
* 11002 542
= 19649 0
imp 19650 1789
imp 1972 15984
all 19652
all 19653
imp 19654 4539
imp 19655 89
imp 19656 89
imp 1134 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 19662 89
all 19663
imp 19664 89
* 18585 549
= 64 19666
imp 19667 89
imp 19665 19668
imp 19669 89
imp 19670 89
all 19671
imp 19672 89
imp 19650 89
imp 19674 16013
imp 16007 19675
imp 19676 89
imp 19673 19677
imp 19678 89
imp 19679 89
imp 19651 19680
imp 19681 89
imp 19682 89
imp 19648 19683
imp 19684 89
imp 19685 89
all 19686
imp 19687 89
imp 15961 19688
imp 16029 2393
imp 19690 89
imp 19689 19691
imp 19692 89
imp 16063 3723
= 19666 0
imp 19695 3723
imp 1937 16081
all 19697
all 19698
imp 19699 5609
imp 19700 89
imp 19701 89
imp 1134 19702
imp 19703 89
imp 19704 89
all 19705
imp 19706 89
imp 19707 89
all 19708
imp 19709 89
* 18615 720
= 64 19711
imp 19712 89
imp 19710 19713
imp 19714 89
imp 19715 89
all 19716
imp 19717 89
imp 19695 89
imp 19719 16110
imp 16104 19720
imp 19721 89
imp 19718 19722
imp 19723 89
imp 19724 89
imp 19696 19725
imp 19726 89
imp 19727 89
imp 19694 19728
imp 19729 89
imp 19730 89
all 19731
imp 19732 89
imp 16058 19733
imp 16126 1789
imp 19735 89
imp 19734 19736
imp 19737 89
= 142 8
imp 16959 19739
imp 18878 19740
imp 19738 19741
imp 16292 5489
= 19711 0
imp 19744 5489
imp 2066 16310
all 19746
all 19747
imp 19748 10551
imp 19749 89
imp 19750 89
imp 1134 19751
imp 19752 89
imp 19753 89
all 19754
imp 19755 89
imp 19756 89
all 19757
imp 19758 89
* 18960 1361
= 64 19760
imp 19761 89
imp 19759 19762
imp 19763 89
imp 19764 89
all 19765
imp 19766 89
imp 19744 89
imp 19768 16339
imp 16333 19769
imp 19770 89
imp 19767 19771
imp 19772 89
imp 19773 89
imp 19745 19774
imp 19775 89
imp 19776 89
imp 19743 19777
imp 19778 89
imp 19779 89
all 19780
imp 19781 89
imp 16287 19782
imp 16355 3723
imp 19784 89
imp 19783 19785
imp 19786 89
imp 18958 2349
imp 17027 18962
imp 19789 89
imp 19790 89
all 19791
imp 19792 89
imp 19793 18971
imp 19794 89
imp 19795 89
imp 19788 19796
imp 19797 89
imp 19798 89
imp 17011 19799
imp 19800 89
imp 19801 89
all 19802
imp 19803 89
imp 16287 19804
imp 19805 17052
imp 19806 89
imp 16324 13098
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 13104 16339
imp 16333 19813
imp 19814 89
imp 19812 19815
imp 19816 89
imp 19817 89
imp 13082 19818
imp 19819 89
imp 19820 89
imp 16293 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
imp 16287 19826
imp 19827 16357
imp 19828 89
= 394 8
imp 19829 19830
imp 19807 19831
imp 19787 19832
all 19833
= 19760 0
imp 19835 2393
* 19036 1797
= 64 19837
imp 19838 89
imp 17099 19839
imp 19840 89
imp 19841 89
all 19842
imp 19843 89
imp 19835 89
imp 19845 16466
imp 16460 19846
imp 19847 89
imp 19844 19848
imp 19849 89
imp 19850 89
imp 19836 19851
imp 19852 89
imp 19853 89
imp 17085 19854
imp 19855 89
imp 19856 89
all 19857
imp 19858 89
imp 16414 19859
imp 19860 17121
imp 19861 89
imp 19034 2349
imp 17138 19038
imp 19864 89
imp 19865 89
all 19866
imp 19867 89
imp 19868 19047
imp 19869 89
imp 19870 89
imp 19863 19871
imp 19872 89
imp 19873 89
imp 17124 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
imp 16414 19879
imp 19880 17160
imp 19881 89
imp 16451 15683
imp 19883 89
imp 19884 89
all 19885
imp 19886 89
imp 15689 16466
imp 16460 19888
imp 19889 89
imp 19887 19890
imp 19891 89
imp 19892 89
imp 15681 19893
imp 19894 89
imp 19895 89
imp 16420 19896
imp 19897 89
imp 19898 89
all 19899
imp 19900 89
imp 16414 19901
imp 19902 16484
imp 19903 89
imp 19904 3978
imp 19882 19905
imp 19862 19906
all 19907
all 19908
= 10668 0
imp 19910 89
* 19036 142
= 19912 0
imp 19913 2393
* 1799 1797
* 19915 394
= 64 19916
imp 19917 89
imp 19125 19918
imp 19919 89
imp 19920 89
all 19921
imp 19922 89
imp 19913 89
imp 19924 16573
imp 16567 19925
imp 19926 89
imp 19923 19927
imp 19928 89
imp 19929 89
imp 19914 19930
imp 19931 89
imp 19932 89
imp 19111 19933
imp 19934 89
imp 19935 89
all 19936
imp 19937 89
imp 16521 19938
imp 19939 19147
imp 19940 89
= 19036 0
imp 19942 2349
= 64 19915
imp 19944 89
imp 19164 19945
imp 19946 89
imp 19947 89
all 19948
imp 19949 89
imp 19942 89
imp 19951 16573
imp 16567 19952
imp 19953 89
imp 19950 19954
imp 19955 89
imp 19956 89
imp 19943 19957
imp 19958 89
imp 19959 89
imp 19150 19960
imp 19961 89
imp 19962 89
all 19963
imp 19964 89
imp 16521 19965
imp 19966 19186
imp 19967 89
imp 19968 19211
imp 19941 19969
all 19970
all 19971
all 19972
imp 207 19973
imp 18593 19974
spec 19388 10668 19389
spec 19975 394 19976
= 0 10668
= 246 11002
imp 19979 89
all 19980
imp 19981 89
spec 10626 10668 10627
= 246 1933
imp 19984 89
all 19985
imp 19986 89
* 1933 5
= 246 19988
imp 19989 89
all 19990
imp 19991 89
imp 259 19992
imp 19987 19993
spec 266 1361 6628
spec 19994 142 19995
mp 17201 19996 19567
mp 1598 19997 19612
mp 19982 19983 19998
subst 11185 10668 0 6628 11182
mp 19978 19999 20000
intro 20001
mp 19911 19977 20002
= 0 394
spec 10626 394 10627
= 7243 1811
imp 20006 89
all 20007
imp 20008 89
+ 1816 720
= 17 20010
imp 20011 89
all 20012
imp 20013 89
imp 20014 89
imp 20009 20015
imp 20016 89
imp 20017 89
imp 1806 20018
imp 20019 89
imp 20020 89
imp 1134 20021
imp 20022 89
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
all 20027
imp 20028 89
imp 8630 18896
imp 20030 89
imp 20031 89
imp 1134 20032
imp 20033 89
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
all 20038
imp 20039 89
imp 20040 259
spec 1765 1797 6628
spec 20041 394 20042
mp 20029 20043 6628
mp 7274 20005 20044
refl 394
law 20046
subst 3995 394 0 6628 20047
mp 20004 20045 20048
intro 20049
mp 3724 20003 20050
spec 19909 127 20051
spec 19834 1 20052
spec 19742 17 20053
imp 983 3723
imp 19710 4341
imp 20056 89
imp 20057 89
all 20058
imp 20059 89
imp 984 16110
imp 16104 20061
imp 20062 89
imp 20060 20063
imp 20064 89
imp 20065 89
imp 20055 20066
imp 20067 89
imp 20068 89
imp 19694 20069
imp 20070 89
imp 20071 89
all 20072
imp 20073 89
imp 16058 20074
imp 20075 19736
imp 20076 89
* 10668 394
= 1 19649
+ 1845 1799
= 184 20080
imp 20081 89
all 20082
imp 20083 89
imp 20084 1649
all 20085
all 20086
+ 1797 1808
s 20088
* 20089 5
s 20090
= 5571 20091
imp 20092 89
all 20093
imp 20094 89
* 1 20091
+ 20096 1361
= 17 20097
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
imp 20095 20102
imp 20103 89
imp 20104 89
imp 20087 20105
imp 20106 89
imp 20107 89
imp 1134 20108
imp 20109 89
imp 20110 89
all 20111
imp 20112 89
imp 20113 89
all 20114
imp 20115 89
+ 720 1933
s 20117
+ 20118 1
= 20119 1933
imp 20120 89
all 20121
imp 20122 89
imp 20123 15680
= 5636 20117
imp 20125 89
all 20126
imp 20127 89
+ 1933 1837
= 17733 20129
+ 5642 13184
= 184 20131
imp 20132 89
all 20133
imp 20134 89
imp 20135 1649
all 20136
all 20137
+ 1837 8695
s 20139
* 20140 5
s 20141
= 1807 20142
imp 20143 89
all 20144
imp 20145 89
* 1 20142
+ 20147 394
= 17 20148
imp 20149 89
all 20150
imp 20151 89
imp 20152 89
imp 20146 20153
imp 20154 89
imp 20155 89
imp 20138 20156
imp 20157 89
imp 20158 89
imp 1134 20159
imp 20160 89
imp 20161 89
all 20162
imp 20163 89
imp 20164 89
all 20165
imp 20166 89
imp 20167 19404
imp 20168 89
imp 20169 89
imp 20130 20170
imp 20171 89
imp 20172 89
all 20173
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
all 20179
imp 20180 89
imp 20181 89
all 20182
imp 20183 89
imp 20128 20184
imp 20185 89
imp 20124 20186
imp 20187 89
+ 1361 1845
s 20189
+ 20190 1
= 20191 1845
imp 20192 89
all 20193
imp 20194 89
imp 20195 15709
= 12815 20189
imp 20197 89
all 20198
imp 20199 89
= 17828 20080
+ 8695 13334
= 184 20202
imp 20203 89
all 20204
imp 20205 89
imp 20206 1649
all 20207
all 20208
+ 1799 13014
s 20210
* 20211 5
s 20212
= 1807 20213
imp 20214 89
all 20215
imp 20216 89
* 1 20213
+ 20218 394
= 17 20219
imp 20220 89
all 20221
imp 20222 89
imp 20223 89
imp 20217 20224
imp 20225 89
imp 20226 89
imp 20209 20227
imp 20228 89
imp 20229 89
imp 1134 20230
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
imp 20235 89
all 20236
imp 20237 89
* 59 1837
= 20239 17
imp 20240 89
imp 1900 20241
imp 20242 89
imp 20243 89
imp 17875 20244
imp 20245 89
imp 20246 89
imp 20238 20247
imp 20248 89
imp 20249 89
imp 20201 20250
imp 20251 89
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
all 20256
imp 20257 89
imp 20258 89
all 20259
imp 20260 89
imp 20261 89
all 20262
imp 20263 89
imp 20200 20264
imp 20265 89
imp 20196 20266
imp 20267 89
= 7243 2894
imp 20269 89
all 20270
imp 20271 89
+ 2899 720
= 17 20273
imp 20274 89
all 20275
imp 20276 89
imp 20277 89
imp 20272 20278
imp 20279 89
imp 20280 89
imp 2891 20281
imp 20282 89
imp 20283 89
imp 1134 20284
imp 20285 89
imp 20286 89
all 20287
imp 20288 89
imp 20289 89
all 20290
imp 20291 89
= 5571 8633
imp 20293 89
all 20294
imp 20295 89
+ 8638 1361
= 17 20297
imp 20298 89
all 20299
imp 20300 89
imp 20301 89
imp 20296 20302
imp 20303 89
imp 20304 89
imp 8630 20305
imp 20306 89
imp 20307 89
imp 1134 20308
imp 20309 89
imp 20310 89
all 20311
imp 20312 89
imp 20313 89
all 20314
imp 20315 89
+ 1808 5642
= 184 20317
imp 20318 89
all 20319
imp 20320 89
imp 20321 1649
all 20322
all 20323
s 20129
* 20325 5
s 20326
= 695 20327
imp 20328 89
all 20329
imp 20330 89
* 1 20327
+ 20332 127
= 17 20333
imp 20334 89
all 20335
imp 20336 89
imp 20337 89
imp 20331 20338
imp 20339 89
imp 20340 89
imp 20324 20341
imp 20342 89
imp 20343 89
imp 1134 20344
imp 20345 89
imp 20346 89
all 20347
imp 20348 89
imp 20349 89
all 20350
imp 20351 89
= 19649 1
imp 20352 20353
imp 20316 20354
imp 20292 20355
imp 20268 20356
+ 20089 1
= 20358 1808
imp 20359 89
all 20360
imp 20361 89
imp 20362 15887
= 13008 20088
imp 20364 89
all 20365
imp 20366 89
+ 5642 127
= 20368 20317
+ 13014 15968
= 184 20370
imp 20371 89
all 20372
imp 20373 89
imp 20374 1649
all 20375
all 20376
s 20131
* 20378 5
s 20379
= 1807 20380
imp 20381 89
all 20382
imp 20383 89
* 1 20380
+ 20385 394
= 17 20386
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
imp 20384 20391
imp 20392 89
imp 20393 89
imp 20377 20394
imp 20395 89
imp 20396 89
imp 1134 20397
imp 20398 89
imp 20399 89
all 20400
imp 20401 89
imp 20402 89
all 20403
imp 20404 89
= 592 19445
imp 20406 89
all 20407
imp 20408 89
+ 19450 142
= 17 20410
imp 20411 89
all 20412
imp 20413 89
imp 20414 89
imp 20409 20415
imp 20416 89
imp 20417 89
imp 19442 20418
imp 20419 89
imp 20420 89
imp 1134 20421
imp 20422 89
imp 20423 89
all 20424
imp 20425 89
imp 20426 89
all 20427
imp 20428 89
* 59 1799
= 20430 17
imp 20431 89
imp 1900 20432
imp 20433 89
imp 20434 89
imp 20429 20435
imp 20436 89
imp 20437 89
imp 20405 20438
imp 20439 89
imp 20440 89
imp 20369 20441
imp 20442 89
imp 20443 89
all 20444
imp 20445 89
imp 20446 89
all 20447
imp 20448 89
imp 20449 89
all 20450
imp 20451 89
imp 20452 89
all 20453
imp 20454 89
imp 20367 20455
imp 20456 89
imp 20363 20457
imp 20458 89
= 5571 1848
imp 20460 89
all 20461
imp 20462 89
+ 1853 1361
= 17 20464
imp 20465 89
all 20466
imp 20467 89
imp 20468 89
imp 20463 20469
imp 20470 89
imp 20471 89
imp 1844 20472
imp 20473 89
imp 20474 89
imp 1134 20475
imp 20476 89
imp 20477 89
all 20478
imp 20479 89
imp 20480 89
all 20481
imp 20482 89
= 592 8705
imp 20484 89
all 20485
imp 20486 89
+ 8710 142
= 17 20488
imp 20489 89
all 20490
imp 20491 89
imp 20492 89
imp 20487 20493
imp 20494 89
imp 20495 89
imp 8702 20496
imp 20497 89
imp 20498 89
imp 1134 20499
imp 20500 89
imp 20501 89
all 20502
imp 20503 89
imp 20504 89
all 20505
imp 20506 89
= 184 20139
imp 20508 89
all 20509
imp 20510 89
imp 20511 1649
all 20512
all 20513
s 20080
* 20515 5
s 20516
= 695 20517
imp 20518 89
all 20519
imp 20520 89
* 1 20517
+ 20522 127
= 17 20523
imp 20524 89
all 20525
imp 20526 89
imp 20527 89
imp 20521 20528
imp 20529 89
imp 20530 89
imp 20514 20531
imp 20532 89
imp 20533 89
imp 1134 20534
imp 20535 89
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
all 20540
imp 20541 89
* 18585 5
= 20543 1
imp 20542 20544
imp 20507 20545
imp 20483 20546
imp 20459 20547
all 20548
+ 20325 1
= 20550 1837
imp 20551 89
all 20552
imp 20553 89
imp 20554 16783
= 13178 20129
imp 20556 89
all 20557
imp 20558 89
+ 8695 127
= 20560 20139
+ 13184 16065
= 184 20562
imp 20563 89
all 20564
imp 20565 89
imp 20566 1649
all 20567
all 20568
s 20202
* 20570 5
s 20571
= 1807 20572
imp 20573 89
all 20574
imp 20575 89
* 1 20572
+ 20577 394
= 17 20578
imp 20579 89
all 20580
imp 20581 89
imp 20582 89
imp 20576 20583
imp 20584 89
imp 20585 89
imp 20569 20586
imp 20587 89
imp 20588 89
imp 1134 20589
imp 20590 89
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
all 20595
imp 20596 89
= 592 19513
imp 20598 89
all 20599
imp 20600 89
+ 19518 142
= 17 20602
imp 20603 89
all 20604
imp 20605 89
imp 20606 89
imp 20601 20607
imp 20608 89
imp 20609 89
imp 19510 20610
imp 20611 89
imp 20612 89
imp 1134 20613
imp 20614 89
imp 20615 89
all 20616
imp 20617 89
imp 20618 89
all 20619
imp 20620 89
* 59 5642
= 20622 17
imp 20623 89
imp 1900 20624
imp 20625 89
imp 20626 89
imp 20621 20627
imp 20628 89
imp 20629 89
imp 20597 20630
imp 20631 89
imp 20632 89
imp 20561 20633
imp 20634 89
imp 20635 89
all 20636
imp 20637 89
imp 20638 89
all 20639
imp 20640 89
imp 20641 89
all 20642
imp 20643 89
imp 20644 89
all 20645
imp 20646 89
imp 20559 20647
imp 20648 89
imp 20555 20649
imp 20650 89
imp 17737 15939
imp 20652 89
imp 20653 89
imp 1134 20654
imp 20655 89
imp 20656 89
all 20657
imp 20658 89
imp 20659 89
all 20660
imp 20661 89
= 184 20210
imp 20663 89
all 20664
imp 20665 89
imp 20666 1649
all 20667
all 20668
s 20317
* 20670 5
s 20671
= 695 20672
imp 20673 89
all 20674
imp 20675 89
* 1 20672
+ 20677 127
= 17 20678
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
imp 20676 20683
imp 20684 89
imp 20685 89
imp 20669 20686
imp 20687 89
imp 20688 89
imp 1134 20689
imp 20690 89
imp 20691 89
all 20692
imp 20693 89
imp 20694 89
all 20695
imp 20696 89
* 1845 17
* 20698 5
= 20699 1
imp 20697 20700
imp 20662 20701
imp 1836 20702
imp 20651 20703
all 20704
all 20705
+ 20515 1
= 20707 1799
imp 20708 89
all 20709
imp 20710 89
imp 20711 2393
= 13328 20080
imp 20713 89
all 20714
imp 20715 89
+ 13014 127
= 20717 20210
+ 13334 16294
= 184 20719
imp 20720 89
all 20721
imp 20722 89
imp 20723 1649
all 20724
all 20725
s 20370
* 20727 5
s 20728
= 1807 20729
imp 20730 89
all 20731
imp 20732 89
* 1 20729
+ 20734 394
= 17 20735
imp 20736 89
all 20737
imp 20738 89
imp 20739 89
imp 20733 20740
imp 20741 89
imp 20742 89
imp 20726 20743
imp 20744 89
imp 20745 89
imp 1134 20746
imp 20747 89
imp 20748 89
all 20749
imp 20750 89
imp 20751 89
all 20752
imp 20753 89
= 184 16294
imp 20755 89
all 20756
imp 20757 89
imp 20758 1649
all 20759
all 20760
s 15968
* 20762 5
s 20763
= 592 20764
imp 20765 89
all 20766
imp 20767 89
* 1 20764
+ 20769 142
= 17 20770
imp 20771 89
all 20772
imp 20773 89
imp 20774 89
imp 20768 20775
imp 20776 89
imp 20777 89
imp 20761 20778
imp 20779 89
imp 20780 89
imp 1134 20781
imp 20782 89
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
imp 20789 4226
imp 20790 89
imp 20791 89
imp 20754 20792
imp 20793 89
imp 20794 89
imp 20718 20795
imp 20796 89
imp 20797 89
all 20798
imp 20799 89
imp 20800 89
all 20801
imp 20802 89
imp 20803 89
all 20804
imp 20805 89
imp 20806 89
all 20807
imp 20808 89
imp 20716 20809
imp 20810 89
imp 20712 20811
imp 20812 89
= 695 20142
imp 20814 89
all 20815
imp 20816 89
+ 20147 127
= 17 20818
imp 20819 89
all 20820
imp 20821 89
imp 20822 89
imp 20817 20823
imp 20824 89
imp 20825 89
imp 20138 20826
imp 20827 89
imp 20828 89
imp 1134 20829
imp 20830 89
imp 20831 89
all 20832
imp 20833 89
imp 20834 89
all 20835
imp 20836 89
imp 20837 4289
imp 17788 20838
imp 8658 20839
imp 20813 20840
all 20841
all 20842
all 20843
+ 1808 394
s 20845
+ 20846 1
= 20847 394
imp 20848 89
all 20849
imp 20850 89
imp 20851 2393
= 2528 20845
imp 20853 89
all 20854
imp 20855 89
+ 5642 720
= 4158 20857
+ 15968 1808
= 184 20859
imp 20860 89
all 20861
imp 20862 89
imp 20863 1649
all 20864
all 20865
+ 13184 1933
s 20867
* 20868 5
s 20869
= 1807 20870
imp 20871 89
all 20872
imp 20873 89
* 1 20870
+ 20875 394
= 17 20876
imp 20877 89
all 20878
imp 20879 89
imp 20880 89
imp 20874 20881
imp 20882 89
imp 20883 89
imp 20866 20884
imp 20885 89
imp 20886 89
imp 1134 20887
imp 20888 89
imp 20889 89
all 20890
imp 20891 89
imp 20892 89
all 20893
imp 20894 89
imp 20895 4229
imp 20896 89
imp 20897 89
imp 20858 20898
imp 20899 89
imp 20900 89
all 20901
imp 20902 89
imp 20903 89
all 20904
imp 20905 89
imp 20906 89
all 20907
imp 20908 89
imp 20909 89
all 20910
imp 20911 89
imp 20856 20912
imp 20913 89
imp 20852 20914
imp 20915 89
+ 8695 1361
= 184 20917
imp 20918 89
all 20919
imp 20920 89
imp 20921 1649
all 20922
all 20923
+ 1799 549
s 20925
* 20926 5
s 20927
= 695 20928
imp 20929 89
all 20930
imp 20931 89
* 1 20928
+ 20933 127
= 17 20934
imp 20935 89
all 20936
imp 20937 89
imp 20938 89
imp 20932 20939
imp 20940 89
imp 20941 89
imp 20924 20942
imp 20943 89
imp 20944 89
imp 1134 20945
imp 20946 89
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
all 20951
imp 20952 89
imp 20953 4289
imp 2318 20954
imp 8730 20955
imp 20916 20956
all 20957
all 20958
all 20959
all 20960
spec 4298 549 6628
spec 20961 1797 20962
spec 20844 1361 20963
spec 20706 142 20964
spec 20549 394 20965
spec 20357 542 20966
= 7 1845
imp 20968 89
all 20969
imp 20970 89
imp 20971 15709
= 17828 142
imp 2236 20247
imp 20974 89
imp 20975 89
imp 20973 20976
imp 20977 89
imp 20978 89
all 20979
imp 20980 89
imp 20981 89
all 20982
imp 20983 89
imp 20984 89
all 20985
imp 20986 89
imp 20987 89
all 20988
imp 20989 89
imp 16657 20990
imp 20991 89
imp 20972 20992
imp 20993 89
+ 549 1797
= 1845 1
+ 1797 549
+ 1 1933
= 5636 20998
spec 15 1797 6628
spec 20999 549 21000
+ 1933 720
= 1 21002
refl 20997
law 21004
subst 21003 20997 1933 6628 21005
subst 20996 20997 20995 21001 21006
subst 20994 1933 20995 21007 6628
mp 20188 20967 21008
mp 19597 21009 6628
mp 20029 21010 6628
imp 541 1649
all 21012
all 21013
= 12609 6451
imp 21015 89
all 21016
imp 21017 89
+ 6456 1797
= 17 21019
imp 21020 89
all 21021
imp 21022 89
imp 21023 89
imp 21018 21024
imp 21025 89
imp 21026 89
imp 21014 21027
imp 21028 89
imp 21029 89
imp 1134 21030
imp 21031 89
imp 21032 89
all 21033
imp 21034 89
imp 21035 89
all 21036
imp 21037 89
subst 21038 1933 20995 21007 6628
mp 20116 21011 21039
refl 20078
law 21041
subst 20079 20078 542 21040 21042
subst 20077 542 20078 21043 6628
mp 19693 20054 21044
mp 18610 21045 6628
mp 19647 21046 6628
subst 10054 42 18719 19627 21047
subst 4126 127 18719 21048 10128
mp 18723 18727 21049
mp 18692 18722 21050
+ 3822 1
= 21052 18653
imp 21053 89
all 21054
imp 21055 89
= 143 3822
imp 21057 89
all 21058
imp 21059 89
= 2528 2293
imp 21061 89
all 21062
imp 21063 89
+ 2293 1
= 21065 5
imp 21066 89
all 21067
imp 21068 89
imp 21069 13135
imp 21064 21070
spec 13825 18 13826
spec 21071 18705 21072
= 127 18
imp 10054 13135
spec 125 127 6628
spec 21075 18 21076
imp 16865 4341
imp 21078 89
imp 21079 89
all 21080
imp 21081 89
imp 21082 20063
imp 21083 89
imp 21084 89
imp 4463 21085
imp 21086 89
imp 21087 89
imp 16849 21088
imp 21089 89
imp 21090 89
all 21091
imp 21092 89
imp 16058 21093
imp 21094 16891
imp 21095 89
imp 21096 89
imp 19608 21097
imp 21098 89
imp 21099 89
all 21100
imp 21101 89
imp 16063 1789
imp 1972 16081
all 21104
all 21105
imp 21106 4539
imp 21107 89
imp 21108 89
imp 1134 21109
imp 21110 89
imp 21111 89
all 21112
imp 21113 89
imp 21114 89
all 21115
imp 21116 89
imp 21117 4341
imp 21118 89
imp 21119 89
all 21120
imp 21121 89
imp 21122 20063
imp 21123 89
imp 21124 89
imp 4559 21125
imp 21126 89
imp 21127 89
imp 21103 21128
imp 21129 89
imp 21130 89
all 21131
imp 21132 89
imp 16058 21133
imp 16126 2393
imp 21135 89
imp 21134 21136
imp 21137 89
imp 21138 89
imp 20040 21139
imp 21140 89
imp 21141 89
all 21142
imp 21143 89
imp 8702 16642
imp 21145 89
imp 21146 89
imp 1134 21147
imp 21148 89
imp 21149 89
all 21150
imp 21151 89
imp 21152 89
all 21153
imp 21154 89
imp 20077 89
imp 21155 21156
imp 21157 89
imp 21158 89
all 21159
imp 21160 89
= 20997 1933
= 2892 1845
+ 8703 1
= 21164 15925
imp 21165 89
all 21166
imp 21167 89
+ 15930 1799
= 17 21169
imp 21170 89
all 21171
imp 21172 89
imp 21173 89
imp 21168 21174
imp 21175 89
imp 21176 89
imp 15922 21177
imp 21178 89
imp 21179 89
imp 1134 21180
imp 21181 89
imp 21182 89
all 21183
imp 21184 89
imp 21185 89
all 21186
imp 21187 89
+ 15923 1
= 21189 16378
imp 21190 89
all 21191
imp 21192 89
+ 16383 5642
= 17 21194
imp 21195 89
all 21196
imp 21197 89
imp 21198 89
imp 21193 21199
imp 21200 89
imp 21201 89
imp 16375 21202
imp 21203 89
imp 21204 89
imp 1134 21205
imp 21206 89
imp 21207 89
all 21208
imp 21209 89
imp 21210 89
all 21211
imp 21212 89
= 1846 1808
= 21002 1845
= 695 15925
imp 21216 89
all 21217
imp 21218 89
+ 15930 127
= 17 21220
imp 21221 89
all 21222
imp 21223 89
imp 21224 89
imp 21219 21225
imp 21226 89
imp 21227 89
imp 17737 21228
imp 21229 89
imp 21230 89
imp 1134 21231
imp 21232 89
imp 21233 89
all 21234
imp 21235 89
imp 21236 89
all 21237
imp 21238 89
imp 983 5489
imp 19759 4341
imp 21241 89
imp 21242 89
all 21243
imp 21244 89
imp 984 16339
imp 16333 21246
imp 21247 89
imp 21245 21248
imp 21249 89
imp 21250 89
imp 21240 21251
imp 21252 89
imp 21253 89
imp 19743 21254
imp 21255 89
imp 21256 89
all 21257
imp 21258 89
imp 16287 21259
imp 21260 19785
imp 21261 89
imp 21262 89
imp 21239 21263
imp 21264 89
imp 21265 89
all 21266
imp 21267 89
imp 16292 3723
imp 1937 16310
all 21270
all 21271
imp 21272 5609
imp 21273 89
imp 21274 89
imp 1134 21275
imp 21276 89
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
all 21281
imp 21282 89
imp 21283 4341
imp 21284 89
imp 21285 89
all 21286
imp 21287 89
imp 21288 21248
imp 21289 89
imp 21290 89
imp 20055 21291
imp 21292 89
imp 21293 89
imp 21269 21294
imp 21295 89
imp 21296 89
all 21297
imp 21298 89
imp 16287 21299
imp 16355 1789
imp 21301 89
imp 21300 21302
imp 21303 89
imp 21304 89
imp 21155 21305
imp 21306 89
imp 21307 89
all 21308
imp 21309 89
imp 1844 13473
imp 21311 89
imp 21312 89
imp 1134 21313
imp 21314 89
imp 21315 89
all 21316
imp 21317 89
imp 21318 89
all 21319
imp 21320 89
imp 17027 4341
imp 21322 89
imp 21323 89
all 21324
imp 21325 89
imp 21326 21248
imp 21327 89
imp 21328 89
imp 4339 21329
imp 21330 89
imp 21331 89
imp 17011 21332
imp 21333 89
imp 21334 89
all 21335
imp 21336 89
imp 16287 21337
imp 21338 17052
imp 21339 89
imp 21340 89
imp 21321 21341
imp 21342 89
imp 21343 89
all 21344
imp 21345 89
= 142 128
imp 21346 21347
imp 21310 21348
imp 21268 21349
imp 21215 21350
imp 21214 21351
imp 21213 21352
imp 17844 15984
all 21354
all 21355
+ 16376 1
= 21357 17850
imp 21358 89
all 21359
imp 21360 89
+ 17855 8695
= 17 21362
imp 21363 89
all 21364
imp 21365 89
imp 21366 89
imp 21361 21367
imp 21368 89
imp 21369 89
imp 21356 21370
imp 21371 89
imp 21372 89
imp 1134 21373
imp 21374 89
imp 21375 89
all 21376
imp 21377 89
imp 21378 89
all 21379
imp 21380 89
= 1809 1837
+ 1845 1361
= 21383 1808
= 695 16378
imp 21385 89
all 21386
imp 21387 89
+ 16383 127
= 17 21389
imp 21390 89
all 21391
imp 21392 89
imp 21393 89
imp 21388 21394
imp 21395 89
imp 21396 89
imp 17764 21397
imp 21398 89
imp 21399 89
imp 1134 21400
imp 21401 89
imp 21402 89
all 21403
imp 21404 89
imp 21405 89
all 21406
imp 21407 89
imp 16419 10618
imp 983 10618
imp 2888 16437
all 21411
all 21412
imp 21413 12308
imp 21414 89
imp 21415 89
imp 1134 21416
imp 21417 89
imp 21418 89
all 21419
imp 21420 89
imp 21421 89
all 21422
imp 21423 89
imp 21424 4341
imp 21425 89
imp 21426 89
all 21427
imp 21428 89
imp 984 16466
imp 16460 21430
imp 21431 89
imp 21429 21432
imp 21433 89
imp 21434 89
imp 21410 21435
imp 21436 89
imp 21437 89
imp 21409 21438
imp 21439 89
imp 21440 89
all 21441
imp 21442 89
imp 16414 21443
imp 16482 5489
imp 21445 89
imp 21444 21446
imp 21447 89
imp 21448 89
imp 21408 21449
imp 21450 89
imp 21451 89
all 21452
imp 21453 89
imp 17099 4341
imp 21455 89
imp 21456 89
all 21457
imp 21458 89
imp 21459 21432
imp 21460 89
imp 21461 89
imp 4463 21462
imp 21463 89
imp 21464 89
imp 17085 21465
imp 21466 89
imp 21467 89
all 21468
imp 21469 89
imp 16414 21470
imp 21471 17121
imp 21472 89
imp 21473 89
imp 21239 21474
imp 21475 89
imp 21476 89
all 21477
imp 21478 89
imp 1806 17439
imp 21480 89
imp 21481 89
imp 1134 21482
imp 21483 89
imp 21484 89
all 21485
imp 21486 89
imp 21487 89
all 21488
imp 21489 89
imp 17138 4341
imp 21491 89
imp 21492 89
all 21493
imp 21494 89
imp 21495 21432
imp 21496 89
imp 21497 89
imp 4339 21498
imp 21499 89
imp 21500 89
imp 17124 21501
imp 21502 89
imp 21503 89
all 21504
imp 21505 89
imp 16414 21506
imp 21507 17160
imp 21508 89
imp 21509 89
imp 21490 21510
imp 21511 89
imp 21512 89
all 21513
imp 21514 89
imp 21515 19830
imp 21479 21516
imp 21454 21517
imp 21384 21518
imp 21382 21519
imp 21381 21520
all 21521
imp 19439 16081
all 21523
all 21524
+ 17848 1
= 21526 19445
imp 21527 89
all 21528
imp 21529 89
+ 19450 13014
= 17 21531
imp 21532 89
all 21533
imp 21534 89
imp 21535 89
imp 21530 21536
imp 21537 89
imp 21538 89
imp 21525 21539
imp 21540 89
imp 21541 89
imp 1134 21542
imp 21543 89
imp 21544 89
all 21545
imp 21546 89
imp 21547 89
all 21548
imp 21549 89
= 8631 1799
+ 1808 1797
= 21552 1837
= 695 17850
imp 21554 89
all 21555
imp 21556 89
+ 17855 127
= 17 21558
imp 21559 89
all 21560
imp 21561 89
imp 21562 89
imp 21557 21563
imp 21564 89
imp 21565 89
imp 17847 21566
imp 21567 89
imp 21568 89
imp 1134 21569
imp 21570 89
imp 21571 89
all 21572
imp 21573 89
imp 21574 89
all 21575
imp 21576 89
imp 16526 1789
imp 1972 16544
all 21579
all 21580
imp 21581 4539
imp 21582 89
imp 21583 89
imp 1134 21584
imp 21585 89
imp 21586 89
all 21587
imp 21588 89
imp 21589 89
all 21590
imp 21591 89
imp 21592 4341
imp 21593 89
imp 21594 89
all 21595
imp 21596 89
imp 984 16573
imp 16567 21598
imp 21599 89
imp 21597 21600
imp 21601 89
imp 21602 89
imp 4559 21603
imp 21604 89
imp 21605 89
imp 21578 21606
imp 21607 89
imp 21608 89
all 21609
imp 21610 89
imp 16521 21611
imp 16589 2393
imp 21613 89
imp 21612 21614
imp 21615 89
imp 21616 89
imp 21577 21617
imp 21618 89
imp 21619 89
all 21620
imp 21621 89
imp 19125 4341
imp 21623 89
imp 21624 89
all 21625
imp 21626 89
imp 21627 21600
imp 21628 89
imp 21629 89
imp 4463 21630
imp 21631 89
imp 21632 89
imp 19111 21633
imp 21634 89
imp 21635 89
all 21636
imp 21637 89
imp 16521 21638
imp 21639 19147
imp 21640 89
imp 21641 89
imp 21408 21642
imp 21643 89
imp 21644 89
all 21645
imp 21646 89
imp 19164 4341
imp 21648 89
imp 21649 89
all 21650
imp 21651 89
imp 21652 21600
imp 21653 89
imp 21654 89
imp 4339 21655
imp 21656 89
imp 21657 89
imp 19150 21658
imp 21659 89
imp 21660 89
all 21661
imp 21662 89
imp 16521 21663
imp 21664 19186
imp 21665 89
imp 21666 89
imp 20040 21667
imp 21668 89
imp 21669 89
all 21670
imp 21671 89
imp 21672 3978
imp 21647 21673
imp 21622 21674
imp 21553 21675
imp 21551 21676
imp 21550 21677
all 21678
all 21679
imp 19507 16310
all 21681
all 21682
+ 19443 1
= 21684 19513
imp 21685 89
all 21686
imp 21687 89
+ 19518 13184
= 17 21689
imp 21690 89
all 21691
imp 21692 89
imp 21693 89
imp 21688 21694
imp 21695 89
imp 21696 89
imp 21683 21697
imp 21698 89
imp 21699 89
imp 1134 21700
imp 21701 89
imp 21702 89
all 21703
imp 21704 89
imp 21705 89
all 21706
imp 21707 89
= 8703 5642
= 695 19445
imp 21710 89
all 21711
imp 21712 89
+ 19450 127
= 17 21714
imp 21715 89
all 21716
imp 21717 89
imp 21718 89
imp 21713 21719
imp 21720 89
imp 21721 89
imp 19442 21722
imp 21723 89
imp 21724 89
imp 1134 21725
imp 21726 89
imp 21727 89
all 21728
imp 21729 89
imp 21730 89
all 21731
imp 21732 89
imp 19234 1789
imp 1972 19252
all 21735
all 21736
imp 21737 4539
imp 21738 89
imp 21739 89
imp 1134 21740
imp 21741 89
imp 21742 89
all 21743
imp 21744 89
imp 21745 89
all 21746
imp 21747 89
imp 21748 4341
imp 21749 89
imp 21750 89
all 21751
imp 21752 89
imp 984 19281
imp 19275 21754
imp 21755 89
imp 21753 21756
imp 21757 89
imp 21758 89
imp 4559 21759
imp 21760 89
imp 21761 89
imp 21734 21762
imp 21763 89
imp 21764 89
all 21765
imp 21766 89
imp 19229 21767
imp 19297 2393
imp 21769 89
imp 21768 21770
imp 21771 89
imp 21772 89
imp 21733 21773
imp 21774 89
imp 21775 89
all 21776
imp 21777 89
imp 19266 4341
imp 21779 89
imp 21780 89
all 21781
imp 21782 89
imp 21783 21756
imp 21784 89
imp 21785 89
imp 4463 21786
imp 21787 89
imp 21788 89
imp 19235 21789
imp 21790 89
imp 21791 89
all 21792
imp 21793 89
imp 19229 21794
imp 21795 19299
imp 21796 89
imp 21797 89
imp 21577 21798
imp 21799 89
imp 21800 89
all 21801
imp 21802 89
imp 19316 4341
imp 21804 89
imp 21805 89
all 21806
imp 21807 89
imp 21808 21756
imp 21809 89
imp 21810 89
imp 4339 21811
imp 21812 89
imp 21813 89
imp 19302 21814
imp 21815 89
imp 21816 89
all 21817
imp 21818 89
imp 19229 21819
imp 21820 19338
imp 21821 89
imp 21822 89
imp 4461 21823
imp 21824 89
imp 21825 89
all 21826
imp 21827 89
imp 21828 3978
imp 21803 21829
imp 21778 21830
imp 19401 21831
imp 21709 21832
imp 21708 21833
all 21834
all 21835
all 21836
imp 20758 16437
all 21838
all 21839
+ 19511 1
= 21841 20764
imp 21842 89
all 21843
imp 21844 89
+ 20769 13334
= 17 21846
imp 21847 89
all 21848
imp 21849 89
imp 21850 89
imp 21845 21851
imp 21852 89
imp 21853 89
imp 21840 21854
imp 21855 89
imp 21856 89
imp 1134 21857
imp 21858 89
imp 21859 89
all 21860
imp 21861 89
imp 21862 89
all 21863
imp 21864 89
= 15923 8695
= 2293 5642
= 695 19513
imp 21868 89
all 21869
imp 21870 89
+ 19518 127
= 17 21872
imp 21873 89
all 21874
imp 21875 89
imp 21876 89
imp 21871 21877
imp 21878 89
imp 21879 89
imp 19510 21880
imp 21881 89
imp 21882 89
imp 1134 21883
imp 21884 89
imp 21885 89
all 21886
imp 21887 89
imp 21888 89
all 21889
imp 21890 89
= 59 16065
imp 21892 89
all 21893
imp 21894 89
= 1 15968
imp 846 21896
imp 21895 21897
all 21898
imp 21899 89
imp 19275 21900
imp 21901 89
+ 16065 1
= 21903 51
imp 21904 89
all 21905
imp 21906 89
imp 21907 1789
v n27
* 5 21909
s 21910
+ 21911 1
= 21912 1144
imp 21913 89
all 21914
imp 21915 89
+ 1149 21910
= 142 21917
imp 21918 89
all 21919
imp 21920 89
imp 21921 89
imp 21916 21922
imp 21923 89
imp 355 21924
imp 1972 21925
all 21926
all 21927
imp 21928 4539
imp 21929 89
imp 21930 89
imp 1134 21931
imp 21932 89
imp 21933 89
all 21934
imp 21935 89
imp 21936 89
all 21937
imp 21938 89
imp 21939 4341
imp 21940 89
imp 21941 89
all 21942
imp 21943 89
= 754 16065
imp 21945 89
all 21946
imp 21947 89
* 16065 1
= 21949 5
imp 21950 89
all 21951
imp 21952 89
imp 21953 89
imp 984 21954
imp 21948 21955
imp 21956 89
imp 21944 21957
imp 21958 89
imp 21959 89
imp 4559 21960
imp 21961 89
imp 21962 89
imp 21908 21963
imp 21964 89
imp 21965 89
all 21966
imp 21967 89
imp 21902 21968
imp 21902 89
imp 21970 2393
imp 21971 89
imp 21969 21972
imp 21973 89
imp 21974 89
imp 21891 21975
imp 21976 89
imp 21977 89
all 21978
imp 21979 89
imp 21907 2393
imp 2206 21925
all 21982
all 21983
imp 21984 2496
imp 21985 89
imp 21986 89
imp 1134 21987
imp 21988 89
imp 21989 89
all 21990
imp 21991 89
imp 21992 89
all 21993
imp 21994 89
imp 21995 4341
imp 21996 89
imp 21997 89
all 21998
imp 21999 89
imp 22000 21957
imp 22001 89
imp 22002 89
imp 4463 22003
imp 22004 89
imp 22005 89
imp 21981 22006
imp 22007 89
imp 22008 89
all 22009
imp 22010 89
imp 21902 22011
imp 21970 2349
imp 22013 89
imp 22012 22014
imp 22015 89
imp 22016 89
imp 4550 22017
imp 22018 89
imp 22019 89
all 22020
imp 22021 89
imp 21907 2349
imp 1542 21925
all 22024
all 22025
imp 22026 1889
imp 22027 89
imp 22028 89
imp 1134 22029
imp 22030 89
imp 22031 89
all 22032
imp 22033 89
imp 22034 89
all 22035
imp 22036 89
imp 22037 4341
imp 22038 89
imp 22039 89
all 22040
imp 22041 89
imp 22042 21957
imp 22043 89
imp 22044 89
imp 4339 22045
imp 22046 89
imp 22047 89
imp 22023 22048
imp 22049 89
imp 22050 89
all 22051
imp 22052 89
imp 21902 22053
imp 21970 983
imp 22055 89
imp 22054 22056
imp 22057 89
imp 22058 89
imp 4461 22059
imp 22060 89
imp 22061 89
all 22062
imp 22063 89
imp 22064 3978
imp 22022 22065
imp 21980 22066
imp 21867 22067
imp 21866 22068
imp 21865 22069
all 22070
all 22071
all 22072
all 22073
= 184 16421
imp 22075 89
all 22076
imp 22077 89
imp 22078 16544
all 22079
all 22080
+ 20762 1
s 16065
* 22083 5
s 22084
= 22082 22085
imp 22086 89
all 22087
imp 22088 89
* 1 22085
+ 22090 15968
= 17 22091
imp 22092 89
all 22093
imp 22094 89
imp 22095 89
imp 22089 22096
imp 22097 89
imp 22098 89
imp 22081 22099
imp 22100 89
imp 22101 89
imp 1134 22102
imp 22103 89
imp 22104 89
all 22105
imp 22106 89
imp 22107 89
all 22108
imp 22109 89
= 593 13014
= 59 16294
imp 22112 89
all 22113
imp 22114 89
= 1 16065
imp 846 22116
imp 22115 22117
all 22118
imp 22119 89
imp 21948 22120
imp 22121 89
+ 16294 1
= 22123 51
imp 22124 89
all 22125
imp 22126 89
imp 22127 1789
v n28
* 5 22129
s 22130
+ 22131 1
= 22132 1144
imp 22133 89
all 22134
imp 22135 89
+ 1149 22130
= 142 22137
imp 22138 89
all 22139
imp 22140 89
imp 22141 89
imp 22136 22142
imp 22143 89
imp 355 22144
imp 1972 22145
all 22146
all 22147
imp 22148 4539
imp 22149 89
imp 22150 89
imp 1134 22151
imp 22152 89
imp 22153 89
all 22154
imp 22155 89
imp 22156 89
all 22157
imp 22158 89
imp 22159 4341
imp 22160 89
imp 22161 89
all 22162
imp 22163 89
= 754 16294
imp 22165 89
all 22166
imp 22167 89
* 16294 1
= 22169 5
imp 22170 89
all 22171
imp 22172 89
imp 22173 89
imp 984 22174
imp 22168 22175
imp 22176 89
imp 22164 22177
imp 22178 89
imp 22179 89
imp 4559 22180
imp 22181 89
imp 22182 89
imp 22128 22183
imp 22184 89
imp 22185 89
all 22186
imp 22187 89
imp 22122 22188
imp 22122 89
imp 22190 2393
imp 22191 89
imp 22189 22192
imp 22193 89
imp 22194 89
imp 5620 22195
imp 22196 89
imp 22197 89
all 22198
imp 22199 89
imp 22127 2393
imp 2206 22145
all 22202
all 22203
imp 22204 2496
imp 22205 89
imp 22206 89
imp 1134 22207
imp 22208 89
imp 22209 89
all 22210
imp 22211 89
imp 22212 89
all 22213
imp 22214 89
imp 22215 4341
imp 22216 89
imp 22217 89
all 22218
imp 22219 89
imp 22220 22177
imp 22221 89
imp 22222 89
imp 4463 22223
imp 22224 89
imp 22225 89
imp 22201 22226
imp 22227 89
imp 22228 89
all 22229
imp 22230 89
imp 22122 22231
imp 22190 2349
imp 22233 89
imp 22232 22234
imp 22235 89
imp 22236 89
imp 4550 22237
imp 22238 89
imp 22239 89
all 22240
imp 22241 89
imp 22127 2349
imp 1542 22145
all 22244
all 22245
imp 22246 1889
imp 22247 89
imp 22248 89
imp 1134 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
imp 22254 89
all 22255
imp 22256 89
imp 22257 4341
imp 22258 89
imp 22259 89
all 22260
imp 22261 89
imp 22262 22177
imp 22263 89
imp 22264 89
imp 4339 22265
imp 22266 89
imp 22267 89
imp 22243 22268
imp 22269 89
imp 22270 89
all 22271
imp 22272 89
imp 22122 22273
imp 22190 983
imp 22275 89
imp 22274 22276
imp 22277 89
imp 22278 89
imp 4461 22279
imp 22280 89
imp 22281 89
all 22282
imp 22283 89
imp 22284 3978
imp 22242 22285
imp 22200 22286
imp 2814 22287
imp 22111 22288
imp 22110 22289
all 22290
all 22291
all 22292
all 22293
all 22294
= 184 16528
imp 22296 89
all 22297
imp 22298 89
imp 22299 19252
all 22300
all 22301
s 16294
* 22303 5
s 22304
= 5571 22305
imp 22306 89
all 22307
imp 22308 89
* 1 22305
+ 22310 1361
= 17 22311
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
imp 22309 22316
imp 22317 89
imp 22318 89
imp 22302 22319
imp 22320 89
imp 22321 89
imp 1134 22322
imp 22323 89
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
= 59 16421
imp 22331 89
all 22332
imp 22333 89
= 1 16294
imp 846 22335
imp 22334 22336
all 22337
imp 22338 89
imp 22168 22339
imp 22340 89
+ 16421 1
= 22342 51
imp 22343 89
all 22344
imp 22345 89
imp 22346 1789
v n29
* 5 22348
s 22349
+ 22350 1
= 22351 1144
imp 22352 89
all 22353
imp 22354 89
+ 1149 22349
= 142 22356
imp 22357 89
all 22358
imp 22359 89
imp 22360 89
imp 22355 22361
imp 22362 89
imp 355 22363
imp 1972 22364
all 22365
all 22366
imp 22367 4539
imp 22368 89
imp 22369 89
imp 1134 22370
imp 22371 89
imp 22372 89
all 22373
imp 22374 89
imp 22375 89
all 22376
imp 22377 89
imp 22378 4341
imp 22379 89
imp 22380 89
all 22381
imp 22382 89
= 754 16421
imp 22384 89
all 22385
imp 22386 89
* 16421 1
= 22388 5
imp 22389 89
all 22390
imp 22391 89
imp 22392 89
imp 984 22393
imp 22387 22394
imp 22395 89
imp 22383 22396
imp 22397 89
imp 22398 89
imp 4559 22399
imp 22400 89
imp 22401 89
imp 22347 22402
imp 22403 89
imp 22404 89
all 22405
imp 22406 89
imp 22341 22407
imp 22341 89
imp 22409 2393
imp 22410 89
imp 22408 22411
imp 22412 89
imp 22413 89
imp 5620 22414
imp 22415 89
imp 22416 89
all 22417
imp 22418 89
imp 22346 2393
imp 2206 22364
all 22421
all 22422
imp 22423 2496
imp 22424 89
imp 22425 89
imp 1134 22426
imp 22427 89
imp 22428 89
all 22429
imp 22430 89
imp 22431 89
all 22432
imp 22433 89
imp 22434 4341
imp 22435 89
imp 22436 89
all 22437
imp 22438 89
imp 22439 22396
imp 22440 89
imp 22441 89
imp 4463 22442
imp 22443 89
imp 22444 89
imp 22420 22445
imp 22446 89
imp 22447 89
all 22448
imp 22449 89
imp 22341 22450
imp 22409 2349
imp 22452 89
imp 22451 22453
imp 22454 89
imp 22455 89
imp 4550 22456
imp 22457 89
imp 22458 89
all 22459
imp 22460 89
imp 22346 2349
imp 1542 22364
all 22463
all 22464
imp 22465 1889
imp 22466 89
imp 22467 89
imp 1134 22468
imp 22469 89
imp 22470 89
all 22471
imp 22472 89
imp 22473 89
all 22474
imp 22475 89
imp 22476 4341
imp 22477 89
imp 22478 89
all 22479
imp 22480 89
imp 22481 22396
imp 22482 89
imp 22483 89
imp 4339 22484
imp 22485 89
imp 22486 89
imp 22462 22487
imp 22488 89
imp 22489 89
all 22490
imp 22491 89
imp 22341 22492
imp 22409 983
imp 22494 89
imp 22493 22495
imp 22496 89
imp 22497 89
imp 4461 22498
imp 22499 89
imp 22500 89
all 22501
imp 22502 89
imp 22503 3978
imp 22461 22504
imp 22419 22505
imp 2814 22506
imp 5596 22507
imp 22330 22508
all 22509
all 22510
all 22511
all 22512
all 22513
all 22514
imp 2066 21925
all 22516
all 22517
imp 22518 5584
imp 22519 89
imp 22520 89
imp 1134 22521
imp 22522 89
imp 22523 89
all 22524
imp 22525 89
imp 22526 89
all 22527
imp 22528 89
= 59 16528
imp 22530 89
all 22531
imp 22532 89
= 1 16421
imp 846 22534
imp 22533 22535
all 22536
imp 22537 89
imp 22387 22538
imp 22539 89
+ 16528 1
= 22541 51
imp 22542 89
all 22543
imp 22544 89
imp 22545 1789
v n30
* 5 22547
s 22548
+ 22549 1
= 22550 1144
imp 22551 89
all 22552
imp 22553 89
+ 1149 22548
= 142 22555
imp 22556 89
all 22557
imp 22558 89
imp 22559 89
imp 22554 22560
imp 22561 89
imp 355 22562
imp 1972 22563
all 22564
all 22565
imp 22566 4539
imp 22567 89
imp 22568 89
imp 1134 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
imp 22574 89
all 22575
imp 22576 89
imp 22577 4341
imp 22578 89
imp 22579 89
all 22580
imp 22581 89
= 754 16528
imp 22583 89
all 22584
imp 22585 89
* 16528 1
= 22587 5
imp 22588 89
all 22589
imp 22590 89
imp 22591 89
imp 984 22592
imp 22586 22593
imp 22594 89
imp 22582 22595
imp 22596 89
imp 22597 89
imp 4559 22598
imp 22599 89
imp 22600 89
imp 22546 22601
imp 22602 89
imp 22603 89
all 22604
imp 22605 89
imp 22540 22606
imp 22540 89
imp 22608 2393
imp 22609 89
imp 22607 22610
imp 22611 89
imp 22612 89
imp 5620 22613
imp 22614 89
imp 22615 89
all 22616
imp 22617 89
imp 22545 2393
imp 2206 22563
all 22620
all 22621
imp 22622 2496
imp 22623 89
imp 22624 89
imp 1134 22625
imp 22626 89
imp 22627 89
all 22628
imp 22629 89
imp 22630 89
all 22631
imp 22632 89
imp 22633 4341
imp 22634 89
imp 22635 89
all 22636
imp 22637 89
imp 22638 22595
imp 22639 89
imp 22640 89
imp 4463 22641
imp 22642 89
imp 22643 89
imp 22619 22644
imp 22645 89
imp 22646 89
all 22647
imp 22648 89
imp 22540 22649
imp 22608 2349
imp 22651 89
imp 22650 22652
imp 22653 89
imp 22654 89
imp 4550 22655
imp 22656 89
imp 22657 89
all 22658
imp 22659 89
imp 22545 2349
imp 1542 22563
all 22662
all 22663
imp 22664 1889
imp 22665 89
imp 22666 89
imp 1134 22667
imp 22668 89
imp 22669 89
all 22670
imp 22671 89
imp 22672 89
all 22673
imp 22674 89
imp 22675 4341
imp 22676 89
imp 22677 89
all 22678
imp 22679 89
imp 22680 22595
imp 22681 89
imp 22682 89
imp 4339 22683
imp 22684 89
imp 22685 89
imp 22661 22686
imp 22687 89
imp 22688 89
all 22689
imp 22690 89
imp 22540 22691
imp 22608 983
imp 22693 89
imp 22692 22694
imp 22695 89
imp 22696 89
imp 4461 22697
imp 22698 89
imp 22699 89
all 22700
imp 22701 89
imp 22702 3978
imp 22660 22703
imp 22618 22704
imp 2814 22705
imp 5596 22706
imp 22529 22707
all 22708
all 22709
all 22710
all 22711
all 22712
all 22713
all 22714
spec 5812 1837 6628
mp 15961 22716 6628
spec 22715 1808 22717
spec 22515 1845 22718
spec 22295 1933 22719
spec 22074 1797 22720
spec 21837 549 22721
spec 21680 127 22722
spec 21522 17 22723
spec 21353 5 22724
mp 21188 22725 6628
mp 21163 22726 6628
mp 21162 22727 6628
imp 10618 1789
imp 19665 12880
imp 22730 89
imp 22731 89
all 22732
imp 22733 89
imp 10619 16013
imp 16007 22735
imp 22736 89
imp 22734 22737
imp 22738 89
imp 22739 89
imp 22729 22740
imp 22741 89
imp 22742 89
imp 19648 22743
imp 22744 89
imp 22745 89
all 22746
imp 22747 89
imp 15961 22748
imp 22749 19691
imp 22750 89
imp 22751 89
imp 20316 22752
imp 22753 89
spec 21159 542 6628
mp 20316 6628 6628
mp 22751 22756 6628
intro 22757
mp 22754 22755 22758
intro 22759
mp 21161 22728 22760
imp 19647 89
imp 20029 22762
imp 22763 89
spec 21142 394 6628
mp 20029 6628 6628
mp 19647 22766 6628
intro 22767
mp 22764 22765 22768
intro 22769
mp 21144 22761 22770
imp 18816 89
imp 19597 22772
imp 22773 89
spec 21100 142 6628
mp 19597 6628 6628
mp 18816 22776 6628
intro 22777
mp 22774 22775 22778
intro 22779
mp 21102 22771 22780
mp 21074 21077 22781
mp 21060 21073 22782
= 18 18705
= 3822 1
imp 22785 21069
spec 125 18 6628
spec 22786 18705 22787
= 1 18653
= 18653 1
+ 0 15809
spec 3 15809 6628
= 18653 2
refl 18705
law 22794
subst 22793 18 15809 18767 22795
subst 22790 22791 15809 22792 22796
subst 22789 18705 15809 22797 22795
subst 22785 15809 18705 22798 18767
mp 22784 22788 22799
mp 21056 22783 22800
mp 18688 21051 22801
mp 18657 18684 22802
mp 18649 18650 22803
mp 13081 6628 22804
intro 22805
gen 22806
mp 18612 18645 22807
intro 22808
dne 22809
mp 10618 6628 22810
intro 22811
gen 22812
mp 18581 18582 22813
intro 22814
dne 22815
mp 5489 6628 22816
intro 22817
gen 22818
mp 18556 18557 22819
intro 22820
dne 22821
mp 3723 6628 22822
intro 22823
gen 22824
mp 18534 18535 22825
intro 22826
dne 22827
mp 1789 6628 22828
intro 22829
gen 22830
mp 18509 18510 22831
intro 22832
dne 22833
mp 2393 6628 22834
intro 22835
gen 22836
mp 18506 18507 22837
intro 22838
dne 22839
mp 2349 6628 22840
intro 22841
gen 22842
mp 18506 18507 22843
intro 22844
dne 22845
mp 983 6628 22846
intro 22847
gen 22848
mp 2059 6628 22849
intro 22850
dne 22851
intro 22852
intro 22853
gen 22854
gen 22855
intro 22856
intro 22857
intro 22858
intro 22859
gen 22860
gen 22861
gen 22862
gen 22863
gen 22864
mp 5893 18504 22865
intro 22866
= 5571 2988
imp 22868 89
all 22869
imp 22870 89
+ 2993 1361
= 17 22872
imp 22873 89
all 22874
imp 22875 89
imp 22876 89
imp 22871 22877
imp 22878 89
imp 22879 89
imp 10675 22880
imp 22881 89
imp 22882 89
imp 1134 22883
imp 22884 89
imp 22885 89
all 22886
imp 22887 89
imp 22888 89
all 22889
imp 22890 89
imp 22891 5802
all 22892
all 22893
all 22894
all 22895
all 22896
all 22897
all 22898
imp 5810 22899
all 22900
imp 1138 3747
all 22902
all 22903
= 5571 1121
imp 22905 89
all 22906
imp 22907 89
+ 1126 1361
= 17 22909
imp 22910 89
all 22911
imp 22912 89
imp 22913 89
imp 22908 22914
imp 22915 89
imp 22916 89
imp 22904 22917
imp 22918 89
imp 22919 89
imp 1134 22920
imp 22921 89
imp 22922 89
all 22923
imp 22924 89
imp 22925 89
all 22926
imp 22927 89
imp 12534 1789
imp 1972 10582
all 22930
all 22931
imp 22932 4539
imp 22933 89
imp 22934 89
imp 1134 22935
imp 22936 89
imp 22937 89
all 22938
imp 22939 89
imp 22940 89
all 22941
imp 22942 89
imp 22943 4341
imp 22944 89
imp 22945 89
all 22946
imp 22947 89
imp 984 12559
imp 5624 22949
imp 22950 89
imp 22948 22951
imp 22952 89
imp 22953 89
imp 4559 22954
imp 22955 89
imp 22956 89
imp 22929 22957
imp 22958 89
imp 22959 89
all 22960
imp 22961 89
imp 12529 22962
imp 12575 2393
imp 22964 89
imp 22963 22965
imp 22966 89
imp 22967 89
imp 5620 22968
imp 22969 89
imp 22970 89
all 22971
imp 22972 89
imp 12549 4341
imp 22974 89
imp 22975 89
all 22976
imp 22977 89
imp 22978 22951
imp 22979 89
imp 22980 89
imp 4463 22981
imp 22982 89
imp 22983 89
imp 12535 22984
imp 22985 89
imp 22986 89
all 22987
imp 22988 89
imp 12529 22989
imp 22990 12577
imp 22991 89
imp 22992 89
imp 4550 22993
imp 22994 89
imp 22995 89
all 22996
imp 22997 89
imp 11177 4341
imp 22999 89
imp 23000 89
all 23001
imp 23002 89
imp 23003 22951
imp 23004 89
imp 23005 89
imp 4339 23006
imp 23007 89
imp 23008 89
imp 15139 23009
imp 23010 89
imp 23011 89
all 23012
imp 23013 89
imp 12529 23014
imp 23015 15161
imp 23016 89
imp 23017 89
imp 4461 23018
imp 23019 89
imp 23020 89
all 23021
imp 23022 89
imp 23023 3978
imp 22998 23024
imp 22973 23025
imp 2814 23026
imp 5596 23027
imp 22928 23028
all 23029
all 23030
all 23031
all 23032
all 23033
all 23034
all 23035
ind 5810
= 0 13
imp 1725 22993
imp 23039 89
imp 23040 89
all 23041
imp 23042 89
imp 1725 5792
imp 23044 89
imp 23045 89
all 23046
imp 23047 89
imp 23048 206
spec 4371 549 6628
spec 23049 5 23050
imp 1677 5708
imp 23052 89
imp 23053 89
all 23054
imp 23055 89
= 2528 0
imp 23057 89
all 23058
imp 23059 89
spec 3273 142 6628
+ 3081 1
= 23062 0
imp 23063 89
all 23064
imp 23065 89
= 2528 3081
imp 23067 89
all 23068
imp 23069 89
= 1791 4146
imp 23071 89
all 23072
imp 23073 89
+ 4146 1
= 23075 5
imp 23076 89
all 23077
imp 23078 89
imp 23079 13458
imp 23074 23080
spec 13518 2293 13519
spec 23081 0 23082
+ 12450 1
= 23084 3081
imp 23085 89
all 23086
imp 23087 89
= 2528 12450
imp 23089 89
all 23090
imp 23091 89
+ 542 0
= 1791 23093
imp 23094 89
all 23095
imp 23096 89
+ 23093 1
= 23098 5
imp 23099 89
all 23100
imp 23101 89
imp 23102 13458
imp 23097 23103
spec 13518 12448 13519
spec 23104 2293 23105
= 142 12448
imp 10474 13458
spec 125 142 6628
spec 23108 12448 23109
= 1 12450
refl 12448
law 23112
subst 23111 12448 142 12454 23113
mp 23107 23110 23114
mp 23092 23106 23115
= 23062 3081
imp 23117 89
all 23118
imp 23119 89
= 23098 4146
imp 23121 89
all 23122
imp 23123 89
imp 23079 23102
imp 23124 23125
+ 549 0
+ 23127 1
= 23128 17
imp 23129 89
all 23130
imp 23131 89
= 23128 5
imp 23133 89
all 23134
imp 23135 89
imp 123 23136
imp 23132 23137
all 23138
spec 140 12448 6628
spec 23139 2293 23140
spec 23126 2293 23141
= 1791 542
imp 23143 89
all 23144
imp 23145 89
+ 542 5
= 23098 23147
imp 23148 89
all 23149
imp 23150 89
imp 112 23151
imp 23146 23152
= 3725 549
imp 23154 89
all 23155
imp 23156 89
+ 549 17
+ 23158 1
+ 549 5
= 23159 23160
imp 23161 89
all 23162
imp 23163 89
imp 123 23164
imp 23157 23165
all 23166
= 5826 127
imp 23168 89
all 23169
imp 23170 89
+ 18742 1
= 23172 150
imp 23173 89
all 23174
imp 23175 89
imp 123 23176
imp 23171 23177
all 23178
all 23179
spec 159 142 6628
spec 23180 142 23181
spec 23167 0 23182
spec 23153 127 23183
spec 107 142 6628
mp 14949 23184 23185
mp 7339 23186 7346
mp 23088 23142 23187
= 2293 2293
= 3081 1
imp 23190 23079
spec 125 2293 6628
spec 23191 2293 23192
refl 2293
law 23194
mp 23189 23193 23195
mp 23120 23188 23196
mp 23088 23116 23197
mp 23070 23083 23198
spec 23191 0 23192
= 1791 0
imp 23201 89
all 23202
imp 23203 89
spec 3273 394 6628
= 5896 51
imp 23206 89
all 23207
imp 23208 89
= 1784 6
imp 23210 89
all 23211
imp 23212 89
imp 23213 13515
spec 282 394 6628
spec 23214 0 23215
= 593 51
= 1189 1
imp 23218 13604
spec 125 593 6628
spec 23219 51 23220
imp 1138 5567
all 23222
all 23223
imp 23224 1174
imp 23225 89
imp 23226 89
imp 1134 23227
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
imp 23232 89
all 23233
imp 23234 89
imp 23235 845
spec 1187 549 6628
spec 23236 542 23237
mp 22928 23238 6628
subst 23218 542 51 23239 6628
mp 23217 23221 23240
mp 23209 23216 23241
mp 23204 23205 23242
subst 23190 394 0 23243 6628
subst 23190 2293 0 23244 23195
mp 9775 23200 23245
mp 23066 23199 23246
mp 23060 23061 23247
subst 23056 142 0 23248 6628
mp 23043 23051 23249
subst 1043 5 0 23250 7589
= 0 2
imp 1725 23018
imp 23253 89
imp 23254 89
all 23255
imp 23256 89
spec 23049 1 23050
imp 1677 5750
imp 23259 89
imp 23260 89
all 23261
imp 23262 89
= 143 0
imp 23264 89
all 23265
imp 23266 89
spec 3273 127 6628
+ 142 394
+ 23269 1
= 23270 0
imp 23271 89
all 23272
imp 23273 89
= 143 23269
imp 23275 89
all 23276
imp 23277 89
+ 394 542
= 2528 23279
imp 23280 89
all 23281
imp 23282 89
+ 23279 1
= 23284 5
imp 23285 89
all 23286
imp 23287 89
imp 23288 13135
imp 23283 23289
+ 127 142
spec 13825 23291 13826
spec 23290 0 23292
+ 12448 1
= 23294 23269
imp 23295 89
all 23296
imp 23297 89
= 143 12448
imp 23299 89
all 23300
imp 23301 89
= 23084 5
imp 23303 89
all 23304
imp 23305 89
imp 23306 13135
imp 23092 23307
+ 127 0
spec 13825 23309 13826
spec 23308 23291 23310
= 127 23309
spec 21075 23309 21076
= 1 12448
add0 127
law 23315
refl 23309
law 23317
subst 23314 23309 127 23316 23318
mp 23312 23313 23319
mp 23302 23311 23320
= 23270 23269
imp 23322 89
all 23323
imp 23324 89
= 23084 23279
imp 23326 89
all 23327
imp 23328 89
imp 23288 23306
imp 23329 23330
= 23098 17
imp 23332 89
all 23333
imp 23334 89
imp 123 23102
imp 23335 23336
all 23337
spec 140 23309 6628
spec 23338 23291 23339
spec 23331 23291 23340
= 23084 505
imp 23342 89
all 23343
imp 23344 89
imp 112 23345
imp 14949 23346
+ 542 17
+ 23348 1
= 23349 23147
imp 23350 89
all 23351
imp 23352 89
imp 123 23353
imp 23146 23354
all 23355
= 3725 127
imp 23357 89
all 23358
imp 23359 89
= 23159 150
imp 23361 89
all 23362
imp 23363 89
imp 123 23364
imp 23360 23365
all 23366
all 23367
spec 159 127 6628
spec 23368 127 23369
spec 23356 0 23370
spec 23347 142 23371
spec 107 127 6628
mp 14891 23372 23373
spec 112 142 6628
mp 14684 23374 23375
mp 23298 23341 23376
= 23291 23291
= 23269 1
imp 23379 23288
spec 125 23291 6628
spec 23380 23291 23381
refl 23291
law 23383
mp 23378 23382 23384
mp 23325 23377 23385
mp 23298 23321 23386
mp 23278 23293 23387
= 23291 0
spec 23380 0 23381
= 1 3081
spec 12441 127 12442
subst 23391 2293 23291 23392 23195
subst 23379 2293 0 23244 23393
mp 23389 23390 23394
mp 23274 23388 23395
mp 23267 23268 23396
subst 23263 127 0 23397 6628
mp 23257 23258 23398
subst 847 1 0 23399 6731
+ 0 0
= 1 23401
add0 0
law 23403
refl 23401
law 23405
subst 23402 23401 0 23404 23406
subst 23252 0 1 23400 23407
subst 23038 0 5 23251 23408
imp 1725 22968
imp 23410 89
imp 23411 89
all 23412
imp 23413 89
spec 23049 17 23050
imp 5640 3723
imp 1937 5658
all 23417
all 23418
imp 23419 5609
imp 23420 89
imp 23421 89
imp 1134 23422
imp 23423 89
imp 23424 89
all 23425
imp 23426 89
imp 23427 89
all 23428
imp 23429 89
imp 23430 4341
imp 23431 89
imp 23432 89
all 23433
imp 23434 89
imp 23435 5690
imp 23436 89
imp 23437 89
imp 20055 23438
imp 23439 89
imp 23440 89
imp 23416 23441
imp 23442 89
imp 23443 89
all 23444
imp 23445 89
imp 5635 23446
imp 5703 1789
imp 23448 89
imp 23447 23449
imp 23450 89
imp 23451 89
imp 1677 23452
imp 23453 89
imp 23454 89
all 23455
imp 23456 89
subst 23457 394 0 23243 6628
mp 23414 23415 23458
subst 6157 0 8 23409 23459
intro 23460
intro 23461
intro 23462
intro 23463
intro 23464
intro 23465
gen 23466
gen 23467
gen 23468
gen 23469
gen 23470
gen 23471
gen 23472
mp 23036 23037 23473
imp 12319 89
all 23475
spec 10997 549 10998
spec 367 1 6628
imp 13484 259
imp 713 5658
all 23480
all 23481
imp 23482 1306
imp 23483 89
imp 23484 89
imp 1134 23485
imp 23486 89
imp 23487 89
all 23488
imp 23489 89
imp 23490 89
all 23491
imp 23492 89
imp 23493 259
all 23494
spec 1321 1361 6628
spec 7898 1361 7903
mp 7896 23497 7905
mp 5624 6628 6628
intro 23499
intro 23500
mp 5634 6628 23501
intro 23502
dne 23503
mp 5624 23498 23504
mp 17201 23496 23505
spec 23495 720 23506
spec 23479 1 23507
mp 12319 23508 6628
mp 259 23478 23509
= 142 3822
imp 15887 206
= 246 1845
imp 23513 89
all 23514
imp 23515 89
= 7 1808
imp 23517 89
all 23518
imp 23519 89
* 1845 5
+ 23521 1
= 23522 1361
imp 23523 89
imp 23520 23524
imp 23525 89
imp 23526 89
all 23527
imp 23528 89
imp 23516 23529
imp 23530 89
imp 23512 23531
imp 23532 89
imp 23533 89
all 23534
= 3285 1797
imp 23536 89
imp 453 23537
imp 23538 89
imp 23539 89
all 23540
imp 23541 89
imp 255 23542
imp 23543 89
imp 3495 23544
imp 23545 89
imp 23546 89
all 23547
imp 23548 89
spec 3503 549 6628
spec 23549 1797 23550
= 394 2293
imp 16783 206
= 7 1837
imp 23554 89
all 23555
imp 23556 89
* 1808 5
+ 23558 1
= 23559 1361
imp 23560 89
imp 23557 23561
imp 23562 89
imp 23563 89
all 23564
imp 23565 89
imp 17223 23566
imp 23567 89
imp 23553 23568
imp 23569 89
imp 23570 89
all 23571
spec 23549 1933 23550
= 542 3081
imp 16895 206
= 246 1837
imp 23576 89
all 23577
imp 23578 89
= 7 1799
imp 23580 89
all 23581
imp 23582 89
* 1837 5
+ 23584 1
= 23585 1361
imp 23586 89
imp 23583 23587
imp 23588 89
imp 23589 89
all 23590
imp 23591 89
imp 23579 23592
imp 23593 89
imp 23575 23594
imp 23595 89
imp 23596 89
all 23597
spec 23549 1845 23550
= 549 4146
imp 16910 4341
imp 23601 89
imp 23602 89
all 23603
imp 23604 89
imp 23605 20063
imp 23606 89
imp 23607 89
imp 4339 23608
imp 23609 89
imp 23610 89
imp 16894 23611
imp 23612 89
imp 23613 89
all 23614
imp 23615 89
imp 16058 23616
imp 23617 16935
imp 23618 89
imp 23619 89
imp 4461 23620
imp 23621 89
imp 23622 89
all 23623
imp 23624 89
imp 23625 89
all 23626
imp 4550 4364
imp 23628 89
imp 23629 89
all 23630
imp 23631 89
imp 23632 89
all 23633
imp 23634 89
spec 4381 17 6628
spec 23635 1808 23636
= 720 3836
imp 4461 21341
imp 23639 89
imp 23640 89
all 23641
imp 23642 89
imp 23643 89
all 23644
spec 23635 1837 23636
= 1361 4259
imp 4461 21510
imp 23648 89
imp 23649 89
all 23650
imp 23651 89
imp 23652 89
all 23653
spec 23635 1799 23636
= 1797 3828
= 1933 1
+ 127 542
= 23658 1
+ 8 2293
+ 18 3081
= 23661 1
+ 12434 5024
+ 12435 12434
= 23664 18746
imp 4550 21474
imp 23666 89
imp 23667 89
all 23668
imp 23669 89
imp 16419 15887
imp 983 15887
imp 8699 16437
all 23673
all 23674
imp 23675 16642
imp 23676 89
imp 23677 89
imp 1134 23678
imp 23679 89
imp 23680 89
all 23681
imp 23682 89
imp 23683 89
all 23684
imp 23685 89
imp 23686 4341
imp 23687 89
imp 23688 89
all 23689
imp 23690 89
imp 23691 21432
imp 23692 89
imp 23693 89
imp 23672 23694
imp 23695 89
imp 23696 89
imp 23671 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
imp 16414 23702
imp 16482 15709
imp 23704 89
imp 23703 23705
imp 23706 89
imp 23707 89
imp 21239 23708
imp 23709 89
imp 23710 89
all 23711
imp 23712 89
imp 16526 16783
imp 983 16783
imp 15919 16544
all 23716
all 23717
imp 23718 21228
imp 23719 89
imp 23720 89
imp 1134 23721
imp 23722 89
imp 23723 89
all 23724
imp 23725 89
imp 23726 89
all 23727
imp 23728 89
imp 23729 4341
imp 23730 89
imp 23731 89
all 23732
imp 23733 89
imp 23734 21600
imp 23735 89
imp 23736 89
imp 23715 23737
imp 23738 89
imp 23739 89
imp 23714 23740
imp 23741 89
imp 23742 89
all 23743
imp 23744 89
imp 16521 23745
imp 16589 15887
imp 23747 89
imp 23746 23748
imp 23749 89
imp 23750 89
imp 21408 23751
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
imp 5620 21667
imp 23757 89
imp 23758 89
all 23759
imp 23760 89
= 1797 12440
imp 23761 23762
imp 23756 23763
imp 2069 10551
imp 23765 89
imp 23766 89
imp 1134 23767
imp 23768 89
imp 23769 89
all 23770
imp 23771 89
imp 23772 89
all 23773
imp 23774 89
imp 23775 21823
imp 23776 89
imp 23777 89
all 23778
imp 23779 89
+ 1 542
= 5 23781
imp 23780 23782
imp 21803 23783
all 23784
= 5642 0
imp 23786 1789
= 246 8695
imp 23788 89
all 23789
imp 23790 89
= 7 13014
imp 23792 89
all 23793
imp 23794 89
* 8695 394
+ 23796 1
= 23797 1808
imp 23798 89
imp 23795 23799
imp 23800 89
imp 23801 89
all 23802
imp 23803 89
imp 23791 23804
imp 23805 89
imp 23787 23806
imp 23807 89
= 8695 0
imp 23809 206
= 246 13014
imp 23811 89
all 23812
imp 23813 89
= 7 13184
imp 23815 89
all 23816
imp 23817 89
* 13014 5
+ 23819 1
= 23820 1837
imp 23821 89
imp 23818 23822
imp 23823 89
imp 23824 89
all 23825
imp 23826 89
imp 23814 23827
imp 23828 89
imp 23810 23829
imp 23830 89
imp 21733 22017
imp 23832 89
imp 23833 89
all 23834
imp 23835 89
imp 1900 22059
imp 23837 89
imp 23838 89
all 23839
imp 23840 89
imp 23841 5313
imp 23836 23842
all 23843
all 23844
imp 23831 23845
imp 16414 23846
= 13014 0
imp 23848 206
= 246 13184
imp 23850 89
all 23851
imp 23852 89
= 7 13334
imp 23854 89
all 23855
imp 23856 89
* 13184 5
+ 23858 1
= 23859 17
imp 23860 89
imp 23857 23861
imp 23862 89
imp 23863 89
all 23864
imp 23865 89
imp 23853 23866
imp 23867 89
imp 23849 23868
imp 23869 89
imp 4461 22237
imp 23871 89
imp 23872 89
all 23873
imp 23874 89
imp 1900 22279
imp 23876 89
imp 23877 89
all 23878
imp 23879 89
imp 23880 5313
imp 23875 23881
all 23882
all 23883
imp 23870 23884
imp 16521 23885
all 23886
spec 5351 5642 6628
spec 23887 1845 23888
spec 23847 142 23889
mp 16287 23890 6628
mp 23808 23891 6628
spec 23785 1361 23892
spec 23764 5 23893
mp 23713 23894 6628
mp 23670 23895 6628
subst 5629 1361 12434 23896 16613
+ 12435 1
= 23664 23898
imp 16419 15709
imp 983 15709
imp 8627 16437
all 23902
all 23903
imp 23904 18896
imp 23905 89
imp 23906 89
imp 1134 23907
imp 23908 89
imp 23909 89
all 23910
imp 23911 89
imp 23912 89
all 23913
imp 23914 89
imp 23915 4341
imp 23916 89
imp 23917 89
all 23918
imp 23919 89
imp 23920 21432
imp 23921 89
imp 23922 89
imp 23901 23923
imp 23924 89
imp 23925 89
imp 23900 23926
imp 23927 89
imp 23928 89
all 23929
imp 23930 89
imp 16414 23931
imp 16482 15680
imp 23933 89
imp 23932 23934
imp 23935 89
imp 23936 89
imp 21155 23937
imp 23938 89
imp 23939 89
all 23940
imp 23941 89
imp 16526 15887
imp 8699 16544
all 23944
all 23945
imp 23946 16642
imp 23947 89
imp 23948 89
imp 1134 23949
imp 23950 89
imp 23951 89
all 23952
imp 23953 89
imp 23954 89
all 23955
imp 23956 89
imp 23957 4341
imp 23958 89
imp 23959 89
all 23960
imp 23961 89
imp 23962 21600
imp 23963 89
imp 23964 89
imp 23672 23965
imp 23966 89
imp 23967 89
imp 23943 23968
imp 23969 89
imp 23970 89
all 23971
imp 23972 89
imp 16521 23973
imp 16589 15709
imp 23975 89
imp 23974 23976
imp 23977 89
imp 23978 89
imp 21239 23979
imp 23980 89
imp 23981 89
all 23982
imp 23983 89
imp 4550 21667
imp 23985 89
imp 23986 89
all 23987
imp 23988 89
+ 1 142
= 1361 23990
imp 23989 23991
imp 23984 23992
imp 21408 21798
imp 23994 89
imp 23995 89
all 23996
imp 23997 89
imp 5620 21823
imp 23999 89
imp 24000 89
all 24001
imp 24002 89
= 5 12440
imp 24003 24004
imp 23998 24005
all 24006
imp 23786 2393
* 8695 142
+ 24009 1
= 24010 1845
imp 24011 89
imp 23795 24012
imp 24013 89
imp 24014 89
all 24015
imp 24016 89
imp 23791 24017
imp 24018 89
imp 24008 24019
imp 24020 89
= 23820 1808
imp 24022 89
imp 23818 24023
imp 24024 89
imp 24025 89
all 24026
imp 24027 89
imp 23814 24028
imp 24029 89
imp 23810 24030
imp 24031 89
imp 21577 22017
imp 24033 89
imp 24034 89
all 24035
imp 24036 89
imp 24037 23842
all 24038
all 24039
imp 24032 24040
imp 16414 24041
spec 23887 1933 23888
spec 24042 127 24043
mp 16287 24044 6628
mp 24021 24045 6628
spec 24007 720 24046
spec 23993 1 24047
mp 23942 24048 6628
mp 23652 24049 6628
subst 12523 720 5024 24050 17967
refl 23663
law 24052
subst 23899 5024 720 24051 24053
subst 23665 12434 1361 23897 24054
+ 5 23291
+ 1 24056
= 1 23664
= 23664 1
+ 1 23291
+ 5 24060
+ 5 128
= 18780 24062
all 24063
spec 34 5 6628
spec 24064 1 24065
spec 32 23291 24066
+ 142 5024
+ 5 24068
+ 394 12434
+ 17 24070
= 24071 25
= 24070 1
+ 1 2293
+ 5 3081
= 24075 8
refl 24074
law 24077
subst 24076 2293 23291 23392 24078
+ 394 8
+ 5 2528
= 24080 24081
+ 542 8
+ 5 1791
= 24083 24084
all 24085
spec 34 142 6628
spec 24086 1 24087
spec 24082 127 24088
subst 24073 24074 24060 24079 24089
refl 24069
law 24091
subst 24072 24068 24060 24090 24092
+ 17 2528
= 23898 24094
spec 18782 142 18783
spec 24095 5024 24096
subst 24059 24069 24061 24093 24097
subst 24059 24061 24057 24067 24098
subst 24058 23663 24057 24099 24053
+ 13 23291
+ 15809 1
= 24102 31
spec 23 1 6628
spec 22 5 24104
spec 24103 23291 24105
+ 13 2293
+ 15809 3081
= 24108 24102
refl 24107
law 24110
subst 24109 2293 23291 23392 24111
+ 1 3081
= 23661 24113
= 25 42
spec 15 5 6628
spec 24115 1 24116
refl 23660
law 24118
subst 24114 8 13 24117 24119
subst 23662 24107 24101 24112 24120
subst 23662 24101 24057 24106 24121
subst 23662 24057 23663 24100 24122
subst 23662 23663 3828 24055 24123
= 23781 23661
imp 16419 1789
imp 1972 16437
all 24127
all 24128
imp 24129 4539
imp 24130 89
imp 24131 89
imp 1134 24132
imp 24133 89
imp 24134 89
all 24135
imp 24136 89
imp 24137 89
all 24138
imp 24139 89
imp 24140 4341
imp 24141 89
imp 24142 89
all 24143
imp 24144 89
imp 24145 21432
imp 24146 89
imp 24147 89
imp 4559 24148
imp 24149 89
imp 24150 89
imp 24126 24151
imp 24152 89
imp 24153 89
all 24154
imp 24155 89
imp 16414 24156
imp 16482 2393
imp 24158 89
imp 24157 24159
imp 24160 89
imp 24161 89
imp 5620 24162
imp 24163 89
imp 24164 89
all 24165
imp 24166 89
= 593 549
= 12609 17850
imp 24169 89
all 24170
imp 24171 89
+ 17855 1797
= 17 24173
imp 24174 89
all 24175
imp 24176 89
imp 24177 89
imp 24172 24178
imp 24179 89
imp 24180 89
imp 21356 24181
imp 24182 89
imp 24183 89
imp 1134 24184
imp 24185 89
imp 24186 89
all 24187
imp 24188 89
imp 24189 89
all 24190
imp 24191 89
= 12720 19445
imp 24193 89
all 24194
imp 24195 89
+ 19450 1933
= 17 24197
imp 24198 89
all 24199
imp 24200 89
imp 24201 89
imp 24196 24202
imp 24203 89
imp 24204 89
imp 21525 24205
imp 24206 89
imp 24207 89
imp 1134 24208
imp 24209 89
imp 24210 89
all 24211
imp 24212 89
imp 24213 89
all 24214
imp 24215 89
= 1189 720
= 3081 542
imp 16526 3723
imp 1937 16544
all 24220
all 24221
imp 24222 5609
imp 24223 89
imp 24224 89
imp 1134 24225
imp 24226 89
imp 24227 89
all 24228
imp 24229 89
imp 24230 89
all 24231
imp 24232 89
imp 24233 4341
imp 24234 89
imp 24235 89
all 24236
imp 24237 89
imp 24238 21600
imp 24239 89
imp 24240 89
imp 20055 24241
imp 24242 89
imp 24243 89
imp 24219 24244
imp 24245 89
imp 24246 89
all 24247
imp 24248 89
imp 16521 24249
imp 16589 1789
imp 24251 89
imp 24250 24252
imp 24253 89
imp 24254 89
imp 23775 24255
imp 24256 89
imp 24257 89
all 24258
imp 24259 89
imp 5620 21617
imp 24261 89
imp 24262 89
all 24263
imp 24264 89
= 127 25
imp 23989 24266
imp 24265 24267
imp 24260 24268
imp 24218 24269
imp 24217 24270
imp 24216 24271
= 15834 19513
imp 24273 89
all 24274
imp 24275 89
+ 19518 1845
= 17 24277
imp 24278 89
all 24279
imp 24280 89
imp 24281 89
imp 24276 24282
imp 24283 89
imp 24284 89
imp 21683 24285
imp 24286 89
imp 24287 89
imp 1134 24288
imp 24289 89
imp 24290 89
all 24291
imp 24292 89
imp 24293 89
all 24294
imp 24295 89
= 1783 1361
= 4146 549
imp 19234 5489
imp 2066 19252
all 24300
all 24301
imp 24302 10551
imp 24303 89
imp 24304 89
imp 1134 24305
imp 24306 89
imp 24307 89
all 24308
imp 24309 89
imp 24310 89
all 24311
imp 24312 89
imp 24313 4341
imp 24314 89
imp 24315 89
all 24316
imp 24317 89
imp 24318 21756
imp 24319 89
imp 24320 89
imp 21240 24321
imp 24322 89
imp 24323 89
imp 24299 24324
imp 24325 89
imp 24326 89
all 24327
imp 24328 89
imp 19229 24329
imp 19297 3723
imp 24331 89
imp 24330 24332
imp 24333 89
imp 24334 89
imp 19608 24335
imp 24336 89
imp 24337 89
all 24338
imp 24339 89
imp 23775 21798
imp 24341 89
imp 24342 89
all 24343
imp 24344 89
imp 24003 19739
imp 24345 24346
imp 24340 24347
imp 24298 24348
imp 24297 24349
imp 24296 24350
all 24351
= 15862 20764
imp 24353 89
all 24354
imp 24355 89
+ 20769 1808
= 17 24357
imp 24358 89
all 24359
imp 24360 89
imp 24361 89
imp 24356 24362
imp 24363 89
imp 24364 89
imp 21840 24365
imp 24366 89
imp 24367 89
imp 1134 24368
imp 24369 89
imp 24370 89
all 24371
imp 24372 89
imp 24373 89
all 24374
imp 24375 89
= 1976 1797
= 3836 720
imp 21321 21975
imp 24379 89
imp 24380 89
all 24381
imp 24382 89
imp 19608 22017
imp 24384 89
imp 24385 89
all 24386
imp 24387 89
imp 23775 22059
imp 24389 89
imp 24390 89
all 24391
imp 24392 89
imp 24393 3978
imp 24388 24394
imp 24383 24395
imp 24378 24396
imp 24377 24397
imp 24376 24398
all 24399
all 24400
= 16251 22085
imp 24402 89
all 24403
imp 24404 89
+ 22090 1837
= 17 24406
imp 24407 89
all 24408
imp 24409 89
imp 24410 89
imp 24405 24411
imp 24412 89
imp 24413 89
imp 22081 24414
imp 24415 89
imp 24416 89
imp 1134 24417
imp 24418 89
imp 24419 89
all 24420
imp 24421 89
imp 24422 89
all 24423
imp 24424 89
= 1941 1933
imp 21490 22195
imp 24427 89
imp 24428 89
all 24429
imp 24430 89
imp 21321 22237
imp 24432 89
imp 24433 89
all 24434
imp 24435 89
imp 24436 22285
imp 24431 24437
imp 15251 24438
imp 24426 24439
imp 24425 24440
all 24441
all 24442
all 24443
= 21164 22305
imp 24445 89
all 24446
imp 24447 89
+ 22310 1799
= 17 24449
imp 24450 89
all 24451
imp 24452 89
imp 24453 89
imp 24448 24454
imp 24455 89
imp 24456 89
imp 22302 24457
imp 24458 89
imp 24459 89
imp 1134 24460
imp 24461 89
imp 24462 89
all 24463
imp 24464 89
imp 24465 89
all 24466
imp 24467 89
= 2070 1845
= 2293 1797
imp 20040 22414
imp 24471 89
imp 24472 89
all 24473
imp 24474 89
imp 24475 22505
imp 24470 24476
imp 24469 24477
imp 24468 24478
all 24479
all 24480
all 24481
all 24482
= 184 19236
imp 24484 89
all 24485
imp 24486 89
imp 24487 21925
all 24488
all 24489
s 16421
* 24491 5
s 24492
= 21189 24493
imp 24494 89
all 24495
imp 24496 89
* 1 24493
+ 24498 5642
= 17 24499
imp 24500 89
all 24501
imp 24502 89
imp 24503 89
imp 24497 24504
imp 24505 89
imp 24506 89
imp 24490 24507
imp 24508 89
imp 24509 89
imp 1134 24510
imp 24511 89
imp 24512 89
all 24513
imp 24514 89
imp 24515 89
all 24516
imp 24517 89
= 593 1808
imp 24519 22706
imp 24518 24520
all 24521
all 24522
all 24523
all 24524
all 24525
= 184 21909
imp 24527 89
all 24528
imp 24529 89
imp 24530 22145
all 24531
all 24532
s 16528
* 24534 5
s 24535
= 5571 24536
imp 24537 89
all 24538
imp 24539 89
* 1 24536
+ 24541 1361
= 17 24542
imp 24543 89
all 24544
imp 24545 89
imp 24546 89
imp 24540 24547
imp 24548 89
imp 24549 89
imp 24533 24550
imp 24551 89
imp 24552 89
imp 1134 24553
imp 24554 89
imp 24555 89
all 24556
imp 24557 89
imp 24558 89
all 24559
imp 24560 89
= 59 19236
imp 24562 89
all 24563
imp 24564 89
= 1 16528
imp 846 24566
imp 24565 24567
all 24568
imp 24569 89
imp 22586 24570
imp 24571 89
+ 19236 1
= 24573 51
imp 24574 89
all 24575
imp 24576 89
imp 24577 1789
v n31
* 5 24579
s 24580
+ 24581 1
= 24582 1144
imp 24583 89
all 24584
imp 24585 89
+ 1149 24580
= 142 24587
imp 24588 89
all 24589
imp 24590 89
imp 24591 89
imp 24586 24592
imp 24593 89
imp 355 24594
imp 1972 24595
all 24596
all 24597
imp 24598 4539
imp 24599 89
imp 24600 89
imp 1134 24601
imp 24602 89
imp 24603 89
all 24604
imp 24605 89
imp 24606 89
all 24607
imp 24608 89
imp 24609 4341
imp 24610 89
imp 24611 89
all 24612
imp 24613 89
= 754 19236
imp 24615 89
all 24616
imp 24617 89
* 19236 1
= 24619 5
imp 24620 89
all 24621
imp 24622 89
imp 24623 89
imp 984 24624
imp 24618 24625
imp 24626 89
imp 24614 24627
imp 24628 89
imp 24629 89
imp 4559 24630
imp 24631 89
imp 24632 89
imp 24578 24633
imp 24634 89
imp 24635 89
all 24636
imp 24637 89
imp 24572 24638
imp 24572 89
imp 24640 2393
imp 24641 89
imp 24639 24642
imp 24643 89
imp 24644 89
imp 5620 24645
imp 24646 89
imp 24647 89
all 24648
imp 24649 89
imp 24577 2393
imp 2206 24595
all 24652
all 24653
imp 24654 2496
imp 24655 89
imp 24656 89
imp 1134 24657
imp 24658 89
imp 24659 89
all 24660
imp 24661 89
imp 24662 89
all 24663
imp 24664 89
imp 24665 4341
imp 24666 89
imp 24667 89
all 24668
imp 24669 89
imp 24670 24627
imp 24671 89
imp 24672 89
imp 4463 24673
imp 24674 89
imp 24675 89
imp 24651 24676
imp 24677 89
imp 24678 89
all 24679
imp 24680 89
imp 24572 24681
imp 24640 2349
imp 24683 89
imp 24682 24684
imp 24685 89
imp 24686 89
imp 4550 24687
imp 24688 89
imp 24689 89
all 24690
imp 24691 89
imp 24577 2349
imp 1542 24595
all 24694
all 24695
imp 24696 1889
imp 24697 89
imp 24698 89
imp 1134 24699
imp 24700 89
imp 24701 89
all 24702
imp 24703 89
imp 24704 89
all 24705
imp 24706 89
imp 24707 4341
imp 24708 89
imp 24709 89
all 24710
imp 24711 89
imp 24712 24627
imp 24713 89
imp 24714 89
imp 4339 24715
imp 24716 89
imp 24717 89
imp 24693 24718
imp 24719 89
imp 24720 89
all 24721
imp 24722 89
imp 24572 24723
imp 24640 983
imp 24725 89
imp 24724 24726
imp 24727 89
imp 24728 89
imp 4461 24729
imp 24730 89
imp 24731 89
all 24732
imp 24733 89
imp 24734 3978
imp 24692 24735
imp 24650 24736
imp 2814 24737
imp 5596 24738
imp 24561 24739
all 24740
all 24741
all 24742
all 24743
all 24744
all 24745
spec 24746 549 6628
spec 24526 394 24747
spec 24483 142 24748
spec 24444 127 24749
spec 24401 17 24750
spec 24352 5 24751
spec 24272 1 24752
mp 24192 24753 6628
subst 6860 549 1189 6628 10640
= 1189 208
imp 23786 3723
* 8695 542
+ 24758 1
= 24759 1837
imp 24760 89
imp 23795 24761
imp 24762 89
imp 24763 89
all 24764
imp 24765 89
imp 23791 24766
imp 24767 89
imp 24757 24768
imp 24769 89
* 5642 1189
= 1809 24771
* 8695 1783
= 8631 24773
= 23820 1799
imp 24775 89
imp 23818 24776
imp 24777 89
imp 24778 89
all 24779
imp 24780 89
imp 23814 24781
imp 24782 89
imp 23810 24783
imp 24784 89
imp 24785 3716
imp 24774 24786
imp 23814 24787
* 13014 6
= 8703 24789
= 23859 5642
imp 24791 89
imp 23857 24792
imp 24793 89
imp 24794 89
all 24795
imp 24796 89
imp 23853 24797
imp 24798 89
imp 23849 24799
imp 24800 89
imp 24801 847
imp 24790 24802
imp 23853 24803
all 24804
= 246 13334
imp 24806 89
all 24807
imp 24808 89
* 13184 6
= 183 24810
= 13184 0
imp 24812 206
= 7 15968
imp 24814 89
all 24815
imp 24816 89
* 13334 5
+ 24818 1
= 24819 127
imp 24820 89
imp 24817 24821
imp 24822 89
imp 24823 89
all 24824
imp 24825 89
imp 24809 24826
imp 24827 89
imp 24813 24828
imp 24829 89
imp 24830 847
imp 24811 24831
imp 24809 24832
all 24833
all 24834
spec 5431 5642 6628
spec 24835 1808 24836
spec 24805 542 24837
spec 24788 394 24838
spec 7898 5642 7903
= 2 51
imp 24841 89
all 24842
imp 24843 89
imp 112 250
spec 190 0 6628
spec 24845 51 24846
spec 112 51 6628
mp 24844 24847 24848
mp 7896 24840 24849
mp 16104 6628 6628
intro 24851
intro 24852
mp 16286 6628 24853
intro 24854
dne 24855
mp 16104 24850 24856
mp 23791 24839 24857
= 8631 1
* 5642 549
* 8695 720
= 24861 16105
refl 24860
law 24863
subst 24862 549 1189 6628 24864
= 1799 1
* 549 5642
= 1 24861
* 1 8695
= 16105 24869
spec 66 5642 6628
spec 24870 549 24871
subst 24868 24860 24867 24872 24864
= 184 19511
imp 24874 89
all 24875
imp 24876 89
imp 24877 15984
all 24878
all 24879
s 17848
* 24881 5
s 24882
= 21357 24883
imp 24884 89
all 24885
imp 24886 89
* 1 24883
+ 24888 8695
= 17 24889
imp 24890 89
all 24891
imp 24892 89
imp 24893 89
imp 24887 24894
imp 24895 89
imp 24896 89
imp 24880 24897
imp 24898 89
imp 24899 89
imp 1134 24900
imp 24901 89
imp 24902 89
all 24903
imp 24904 89
imp 24905 89
all 24906
imp 24907 89
= 184 20762
imp 24909 89
all 24910
imp 24911 89
imp 24912 16081
all 24913
all 24914
s 19443
* 24916 5
s 24917
= 695 24918
imp 24919 89
all 24920
imp 24921 89
* 1 24918
+ 24923 127
= 17 24924
imp 24925 89
all 24926
imp 24927 89
imp 24928 89
imp 24922 24929
imp 24930 89
imp 24931 89
imp 24915 24932
imp 24933 89
imp 24934 89
imp 1134 24935
imp 24936 89
imp 24937 89
all 24938
imp 24939 89
imp 24940 89
all 24941
imp 24942 89
* 720 8695
= 1 24944
imp 24943 24945
imp 24216 24946
imp 21683 20610
imp 24948 89
imp 24949 89
imp 1134 24950
imp 24951 89
imp 24952 89
all 24953
imp 24954 89
imp 24955 89
all 24956
imp 24957 89
= 184 22083
imp 24959 89
all 24960
imp 24961 89
imp 24962 16310
all 24963
all 24964
s 19511
* 24966 5
s 24967
= 695 24968
imp 24969 89
all 24970
imp 24971 89
* 1 24968
+ 24973 127
= 17 24974
imp 24975 89
all 24976
imp 24977 89
imp 24978 89
imp 24972 24979
imp 24980 89
imp 24981 89
imp 24965 24982
imp 24983 89
imp 24984 89
imp 1134 24985
imp 24986 89
imp 24987 89
all 24988
imp 24989 89
imp 24990 89
all 24991
imp 24992 89
= 1 13015
imp 24993 24994
imp 24958 24995
all 24996
imp 16440 1444
imp 24998 89
imp 24999 89
imp 1134 25000
imp 25001 89
imp 25002 89
all 25003
imp 25004 89
imp 25005 89
all 25006
imp 25007 89
imp 5436 16437
all 25009
all 25010
imp 25011 5455
imp 25012 89
imp 25013 89
imp 1134 25014
imp 25015 89
imp 25016 89
all 25017
imp 25018 89
imp 25019 89
all 25020
imp 25021 89
= 1 13185
imp 25022 25023
imp 25008 25024
all 25025
all 25026
spec 5473 5642 6628
spec 25027 1799 25028
spec 24997 549 25029
spec 24947 1837 25030
mp 24192 25031 6628
mp 24908 25032 6628
subst 24866 24867 24860 24873 25033
subst 24859 1837 24860 25034 6628
subst 24859 24860 24771 24865 25035
mp 24772 24858 25036
mp 24770 25037 6628
refl 593
law 25039
subst 24756 394 542 25038 25040
subst 23218 1189 549 24755 25041
mp 24168 24754 25042
* 5642 593
= 1809 25044
= 4168 1808
+ 1808 1845
= 25047 1837
imp 23809 3723
* 13014 542
+ 25050 1
= 25051 1837
imp 25052 89
imp 23818 25053
imp 25054 89
imp 25055 89
all 25056
imp 25057 89
imp 23814 25058
imp 25059 89
imp 25049 25060
imp 25061 89
imp 23809 1789
* 13014 394
+ 25064 1
= 25065 1808
imp 25066 89
imp 23818 25067
imp 25068 89
imp 25069 89
all 25070
imp 25071 89
imp 23814 25072
imp 25073 89
imp 25063 25074
imp 25075 89
* 8695 208
= 8631 25077
imp 25078 23391
imp 24785 25079
imp 25076 25080
imp 25062 25081
imp 25048 25082
imp 23814 25083
= 4160 1799
imp 23848 5489
* 13184 549
+ 25087 1
= 25088 1799
imp 25089 89
imp 23857 25090
imp 25091 89
imp 25092 89
all 25093
imp 25094 89
imp 23853 25095
imp 25096 89
imp 25086 25097
imp 25098 89
imp 23848 983
* 13184 17
+ 25101 1
= 25102 1837
imp 25103 89
imp 23857 25104
imp 25105 89
imp 25106 89
all 25107
imp 25108 89
imp 23853 25109
imp 25110 89
imp 25100 25111
imp 25112 89
* 13014 208
= 8703 25114
= 1 23147
imp 25115 25116
imp 24801 25117
imp 25113 25118
imp 25099 25119
imp 25085 25120
imp 23853 25121
all 25122
+ 1799 1837
= 25124 5642
imp 24812 2349
* 13334 127
+ 25127 1
= 25128 5642
imp 25129 89
imp 24817 25130
imp 25131 89
imp 25132 89
all 25133
imp 25134 89
imp 24809 25135
imp 25136 89
imp 25126 25137
imp 25138 89
imp 24812 983
* 13334 17
+ 25141 1
= 25142 1799
imp 25143 89
imp 24817 25144
imp 25145 89
imp 25146 89
all 25147
imp 25148 89
imp 24809 25149
imp 25150 89
imp 25140 25151
imp 25152 89
= 24819 8695
imp 25154 89
imp 24817 25155
imp 25156 89
imp 25157 89
all 25158
imp 25159 89
imp 24809 25160
imp 25161 89
imp 24813 25162
imp 25163 89
* 13184 208
= 15923 25165
imp 25166 5538
imp 25164 25167
imp 25153 25168
imp 25139 25169
imp 25125 25170
imp 24809 25171
all 25172
all 25173
= 246 15968
imp 25175 89
all 25176
imp 25177 89
= 20368 8695
= 13334 0
imp 25180 2349
= 7 16065
imp 25182 89
all 25183
imp 25184 89
* 15968 127
+ 25186 1
= 25187 8695
imp 25188 89
imp 25185 25189
imp 25190 89
imp 25191 89
all 25192
imp 25193 89
imp 25178 25194
imp 25195 89
imp 25181 25196
imp 25197 89
imp 25180 983
* 15968 17
+ 25200 1
= 25201 142
imp 25202 89
imp 25185 25203
imp 25204 89
imp 25205 89
all 25206
imp 25207 89
imp 25178 25208
imp 25209 89
imp 25199 25210
imp 25211 89
imp 25180 206
* 15968 5
+ 25214 1
= 25215 13014
imp 25216 89
imp 25185 25217
imp 25218 89
imp 25219 89
all 25220
imp 25221 89
imp 25178 25222
imp 25223 89
imp 25213 25224
imp 25225 89
* 13334 208
= 16376 25227
imp 25228 5538
imp 25226 25229
imp 25212 25230
imp 25198 25231
imp 25179 25232
imp 25178 25233
all 25234
all 25235
all 25236
= 246 16065
imp 25238 89
all 25239
imp 25240 89
= 2293 13014
= 15968 0
imp 25243 2349
= 7 16294
imp 25245 89
all 25246
imp 25247 89
* 16065 127
+ 25249 1
= 25250 394
imp 25251 89
imp 25248 25252
imp 25253 89
imp 25254 89
all 25255
imp 25256 89
imp 25241 25257
imp 25258 89
imp 25244 25259
imp 25260 89
imp 25243 983
* 16065 17
+ 25263 1
= 25264 142
imp 25265 89
imp 25248 25266
imp 25267 89
imp 25268 89
all 25269
imp 25270 89
imp 25241 25271
imp 25272 89
imp 25262 25273
imp 25274 89
imp 25243 206
* 16065 5
+ 25277 1
= 25278 13184
imp 25279 89
imp 25248 25280
imp 25281 89
imp 25282 89
all 25283
imp 25284 89
imp 25241 25285
imp 25286 89
imp 25276 25287
imp 25288 89
* 15968 208
= 17848 25290
imp 25291 5538
imp 25289 25292
imp 25275 25293
imp 25261 25294
imp 25242 25295
imp 25241 25296
all 25297
all 25298
all 25299
all 25300
= 246 16294
imp 25302 89
all 25303
imp 25304 89
= 16065 0
imp 25306 2349
= 7 16421
imp 25308 89
all 25309
imp 25310 89
* 16294 127
+ 25312 1
= 25313 394
imp 25314 89
imp 25311 25315
imp 25316 89
imp 25317 89
all 25318
imp 25319 89
imp 25305 25320
imp 25321 89
imp 25307 25322
imp 25323 89
imp 25306 983
* 16294 17
+ 25326 1
= 25327 142
imp 25328 89
imp 25311 25329
imp 25330 89
imp 25331 89
all 25332
imp 25333 89
imp 25305 25334
imp 25335 89
imp 25325 25336
imp 25337 89
imp 25306 206
* 16294 5
+ 25340 1
= 25341 542
imp 25342 89
imp 25311 25343
imp 25344 89
imp 25345 89
all 25346
imp 25347 89
imp 25305 25348
imp 25349 89
imp 25339 25350
imp 25351 89
* 16065 208
= 593 25353
imp 25354 5538
imp 25352 25355
imp 25338 25356
imp 25324 25357
imp 2814 25358
imp 25305 25359
all 25360
all 25361
all 25362
all 25363
all 25364
spec 5550 5642 6628
spec 25365 1808 25366
spec 25301 1845 25367
spec 25237 1933 25368
spec 25174 142 25369
spec 25123 127 25370
spec 25084 394 25371
mp 23791 25372 24857
mp 25046 25373 6628
mp 23808 25374 6628
mp 24021 25375 6628
mp 24770 25376 6628
subst 3995 394 542 25038 20047
subst 25078 542 394 25378 25036
mp 25045 25377 25379
subst 3995 394 2293 25380 20047
mp 2814 25043 25381
mp 24167 25382 6628
mp 23670 25383 6628
mp 23652 25384 6628
subst 2762 17 8 25385 8838
= 19 23661
subst 25387 2293 394 25381 24119
subst 24125 8 17 25386 25388
subst 23659 23660 3828 24124 25389
imp 16419 16783
imp 15919 16437
all 25392
all 25393
imp 25394 21228
imp 25395 89
imp 25396 89
imp 1134 25397
imp 25398 89
imp 25399 89
all 25400
imp 25401 89
imp 25402 89
all 25403
imp 25404 89
imp 25405 4341
imp 25406 89
imp 25407 89
all 25408
imp 25409 89
imp 25410 21432
imp 25411 89
imp 25412 89
imp 23715 25413
imp 25414 89
imp 25415 89
imp 25391 25416
imp 25417 89
imp 25418 89
all 25419
imp 25420 89
imp 16414 25421
imp 16482 15887
imp 25423 89
imp 25422 25424
imp 25425 89
imp 25426 89
imp 21408 25427
imp 25428 89
imp 25429 89
all 25430
imp 25431 89
imp 16526 16895
imp 983 16895
imp 16372 16544
all 25435
all 25436
imp 25437 21397
imp 25438 89
imp 25439 89
imp 1134 25440
imp 25441 89
imp 25442 89
all 25443
imp 25444 89
imp 25445 89
all 25446
imp 25447 89
imp 25448 4341
imp 25449 89
imp 25450 89
all 25451
imp 25452 89
imp 25453 21600
imp 25454 89
imp 25455 89
imp 25434 25456
imp 25457 89
imp 25458 89
imp 25433 25459
imp 25460 89
imp 25461 89
all 25462
imp 25463 89
imp 16521 25464
imp 16589 16783
imp 25466 89
imp 25465 25467
imp 25468 89
imp 25469 89
imp 21577 25470
imp 25471 89
imp 25472 89
all 25473
imp 25474 89
imp 23775 21667
imp 25476 89
imp 25477 89
all 25478
imp 25479 89
= 1933 23781
imp 25480 25481
imp 25475 25482
imp 21733 21798
imp 25484 89
imp 25485 89
all 25486
imp 25487 89
imp 19608 21823
imp 25489 89
imp 25490 89
all 25491
imp 25492 89
+ 1 549
= 5 25494
imp 25493 25495
imp 25488 25496
all 25497
imp 21891 22017
imp 25499 89
imp 25500 89
all 25501
imp 25502 89
imp 25503 23842
all 25504
all 25505
imp 24785 25506
imp 16414 25507
spec 23887 1808 23888
spec 25508 394 25509
mp 16287 25510 6628
mp 24770 25511 6628
spec 25498 1797 25512
spec 25483 17 25513
mp 25432 25514 6628
mp 24167 25515 6628
subst 23657 12435 3828 25390 25516
mp 23656 6628 25517
intro 25518
gen 25519
mp 23654 23655 25520
intro 25521
dne 25522
mp 23647 6628 25523
intro 25524
gen 25525
mp 23645 23646 25526
intro 25527
dne 25528
mp 23638 6628 25529
intro 25530
gen 25531
mp 23627 23637 25532
intro 25533
dne 25534
mp 23600 6628 25535
intro 25536
gen 25537
mp 23598 23599 25538
intro 25539
dne 25540
mp 23574 6628 25541
intro 25542
gen 25543
mp 23572 23573 25544
intro 25545
dne 25546
mp 23552 6628 25547
intro 25548
gen 25549
mp 23535 23551 25550
intro 25551
dne 25552
mp 23511 6628 25553
intro 25554
gen 25555
mp 211 23510 25556
intro 25557
dne 25558
mp 21074 6628 25559
intro 25560
gen 25561
mp 23476 23477 25562
intro 25563
dne 25564
intro 25565
intro 25566
intro 25567
intro 25568
intro 25569
intro 25570
gen 25571
gen 25572
gen 25573
gen 25574
gen 25575
gen 25576
gen 25577
intro 25578
gen 25579
mp 22901 23474 25580
intro 25581
gen 25582
mp 5813 22867 25583
intro 25584
= 21052 5
imp 25586 89
all 25587
imp 25588 89
= 8 3822
imp 25590 89
all 25591
imp 25592 89
spec 228 18 7113
s 3822
= 7 25595
imp 25596 89
all 25597
imp 25598 89
spec 281 18 8108
s 25595
= 9644 25601
imp 25602 89
all 25603
imp 25604 89
= 9803 6
imp 25606 89
all 25607
imp 25608 89
imp 25609 201
s 18
spec 282 208 6628
spec 25610 25611 25612
* 6 549
s 25614
+ 25615 1
* 25601 549
= 25616 25617
imp 25618 89
all 25619
imp 25620 89
s 2293
s 25622
* 25623 5
= 1636 25624
imp 25625 89
all 25626
imp 25627 89
= 9803 25623
imp 25629 89
all 25630
imp 25631 89
imp 25628 25632
+ 6451 1
= 25634 69
imp 25635 89
all 25636
imp 25637 89
= 916 17
imp 25639 89
all 25640
imp 25641 89
imp 25638 25642
all 25643
s 25611
spec 5483 208 6628
spec 25644 25645 25646
spec 25633 542 25647
* 25623 720
= 7 25649
imp 25650 89
all 25651
imp 25652 89
* 208 542
* 549 6
= 25655 1
* 1 542
+ 25657 542
= 1 25614
= 25614 1
* 246 542
* 11835 549
= 25662 1
+ 542 25657
= 3725 25494
spec 15 542 6628
spec 25665 25657 25666
* 51 542
+ 25668 25657
* 51 549
+ 25670 1194
+ 1 1194
= 25671 25672
spec 56 542 6628
refl 25669
law 25675
subst 25673 25668 542 25674 25676
spec 11888 1 11889
spec 11887 542 25678
subst 25663 25669 25664 25677 25679
subst 25663 25664 25658 25667 25680
* 1 549
= 25614 25682
refl 25654
law 25684
subst 25683 208 246 9882 25685
subst 25660 25661 25658 25681 25686
subst 25659 25654 25658 25687 25685
* 542 246
* 549 11835
= 25690 1
* 542 51
+ 25692 2676
* 549 51
+ 25694 5523
= 25695 1
+ 542 2676
+ 549 5523
= 25698 3725
= 3769 25682
spec 66 542 6628
spec 25700 1 25701
refl 25697
law 25703
subst 25699 2676 25657 25702 25704
+ 1 5523
= 25695 25706
spec 53 542 6628
refl 25693
law 25709
subst 25707 25692 542 25708 25710
subst 25696 25697 25664 25705 25711
* 549 246
+ 25694 3769
= 25713 25714
* 720 8
+ 10910 5855
= 25716 25717
all 25718
spec 74 542 6628
spec 25719 51 25720
spec 25715 1 25721
subst 25691 25693 25664 25712 25722
subst 25691 25664 25658 25667 25723
= 25655 3769
refl 5536
law 25726
subst 25725 208 246 9882 25727
subst 25656 25689 25658 25724 25728
subst 25656 25658 25654 25688 25729
subst 23218 5536 25654 25730 6628
= 18096 5
imp 25732 89
all 25733
imp 25734 89
* 542 25645
* 25645 542
* 549 25601
= 25738 1
* 17 542
+ 542 542
+ 25740 25741
+ 1139 25742
= 1 25617
= 25617 1
+ 51 15809
+ 51 25746
* 25747 542
+ 51 18739
+ 51 25749
* 25750 549
= 25751 1
+ 25740 542
+ 1139 25753
+ 542 25754
* 17 549
* 127 549
+ 25757 549
+ 25756 25758
+ 549 25759
= 25760 1
+ 542 25753
+ 1139 25762
+ 549 25758
+ 25756 25764
+ 25756 1
= 25765 25766
+ 25757 1
+ 549 25768
+ 25757 3725
= 25769 25770
+ 720 8
+ 5 5826
= 25772 25773
all 25774
spec 34 542 6628
spec 25775 25740 25776
spec 25771 542 25777
refl 25763
law 25779
subst 25767 25762 25742 25778 25780
+ 549 25766
+ 25756 3725
= 25782 25783
spec 25775 1139 25776
spec 25784 25753 25785
subst 25761 25763 25743 25781 25786
* 25746 542
+ 25668 25788
* 25749 549
+ 25670 25790
= 25791 1
+ 542 25788
+ 549 25790
= 25794 3725
= 25790 1
+ 1139 25740
+ 542 25797
+ 25756 25757
+ 549 25799
= 25800 1
+ 542 25740
+ 1139 25802
+ 549 25757
+ 25756 25804
= 25805 25766
spec 25665 25740 25666
refl 25803
law 25808
subst 25806 25802 25753 25807 25809
spec 25784 25740 25785
subst 25801 25803 25754 25810 25811
* 15809 542
+ 25668 25813
* 18739 549
+ 25670 25815
= 25816 1
+ 542 25813
+ 549 25815
= 25819 3725
* 18739 1
+ 70 268
= 25821 25822
* 150 1
+ 268 59
= 25824 25825
all 25826
spec 80 5 6628
spec 25827 17 25828
spec 25823 542 25829
refl 25818
law 25831
subst 25820 25813 25797 25830 25832
+ 1 25815
= 25816 25834
refl 25814
law 25836
subst 25835 25668 542 25674 25837
subst 25817 25818 25798 25833 25838
* 25749 1
+ 55 25821
= 25840 25841
spec 11888 15809 11889
spec 25842 542 25843
subst 25796 25814 25798 25839 25844
subst 25796 25798 25754 25812 25845
refl 25793
law 25847
subst 25795 25788 25754 25846 25848
+ 1 25790
= 25791 25850
refl 25789
law 25852
subst 25851 25668 542 25674 25853
subst 25792 25793 25755 25849 25854
* 25750 1
+ 55 25840
= 25856 25857
spec 11888 25746 11889
spec 25858 542 25859
subst 25752 25789 25755 25855 25860
subst 25752 25755 25743 25787 25861
= 25617 25682
= 25601 1
+ 25746 51
+ 25749 51
= 25866 1
+ 15809 51
+ 51 25868
+ 18739 51
+ 51 25870
= 25871 246
= 25870 1
+ 51 17
+ 5 25874
+ 17 246
+ 51 25
= 25876 25877
spec 24064 51 24065
spec 25878 17 25879
+ 17 51
+ 5 25881
+ 127 51
+ 17 25883
= 25884 25
spec 18765 51 18766
refl 25882
law 25887
subst 25885 25881 25874 25886 25888
+ 18739 1
+ 17 128
= 25890 25891
spec 18782 17 18783
spec 25892 51 25893
subst 25873 25882 25875 25889 25894
subst 25873 25875 25746 25880 25895
refl 25869
law 25897
subst 25872 25868 25746 25896 25898
+ 25749 1
+ 51 25890
= 25900 25901
spec 11839 15809 11840
spec 25902 51 25903
subst 25867 25869 25747 25899 25904
s 25746
= 1 25866
+ 25746 0
s 25908
+ 25749 0
s 25910
= 25911 208
add0 25746
law 25913
refl 25909
law 25915
subst 25912 25908 25746 25914 25916
addS 25746 0
law 25918
subst 25867 25909 25906 25917 25919
refl 25865
law 25921
subst 25907 25865 25906 25920 25922
= 25601 208
= 25595 1
s 15809
= 1 25870
+ 15809 0
s 25928
+ 18739 0
s 25930
= 25931 208
add0 15809
law 25933
refl 25929
law 25935
subst 25932 25928 15809 25934 25936
addS 15809 0
law 25938
subst 25873 25929 25926 25937 25939
refl 25868
law 25941
subst 25927 25868 25926 25940 25942
= 25595 208
refl 25611
law 25945
subst 25944 18 15809 18767 25946
subst 25925 25926 25868 25943 25947
subst 25925 25868 25746 25896 25948
refl 25645
law 25950
subst 25924 25611 25746 25949 25951
subst 25864 25906 25865 25923 25952
subst 25864 25865 25747 25905 25953
refl 25737
law 25955
subst 25863 25645 25747 25954 25956
subst 25745 25748 25743 25862 25957
subst 25744 25737 25743 25958 25956
* 542 25747
* 549 25750
= 25961 1
* 542 25746
+ 25692 25963
* 549 25749
+ 25694 25965
= 25966 1
+ 542 25963
+ 549 25965
= 25969 3725
= 25965 1
* 542 15809
+ 25692 25972
* 549 18739
+ 25694 25974
= 25975 1
+ 542 25972
+ 549 25974
= 25978 3725
= 25974 1
* 542 17
+ 10671 25981
+ 5509 5495
= 25983 1
+ 1139 25981
+ 25756 5495
= 25986 25766
spec 25700 17 25701
refl 25985
law 25989
subst 25987 25981 25740 25988 25990
+ 1 5495
= 25983 25992
spec 25700 5 25701
refl 25982
law 25995
subst 25993 10671 1139 25994 25996
subst 25984 25985 25797 25991 25997
* 549 25
+ 5509 3769
= 25999 26000
spec 25719 5 25720
spec 26001 17 26002
subst 25980 25982 25797 25998 26003
refl 25977
law 26005
subst 25979 25972 25797 26004 26006
+ 1 25974
= 25975 26008
refl 25973
law 26010
subst 26009 25692 542 25708 26011
subst 25976 25977 25798 26007 26012
spec 25715 15809 25721
subst 25971 25973 25798 26013 26014
subst 25971 25798 25754 25812 26015
refl 25968
law 26017
subst 25970 25963 25754 26016 26018
+ 1 25965
= 25966 26020
refl 25964
law 26022
subst 26021 25692 542 25708 26023
subst 25967 25968 25755 26019 26024
spec 25715 25746 25721
subst 25962 25964 25755 26025 26026
subst 25962 25755 25743 25787 26027
= 25738 3769
refl 25736
law 26030
subst 26029 25645 25747 25954 26031
subst 25739 25960 25743 26028 26032
subst 25739 25743 25737 25959 26033
* 720 25623
= 7 26035
imp 26036 89
all 26037
imp 26038 89
s 3081
= 26040 208
refl 25622
law 26042
subst 26041 2293 394 6628 26043
+ 593 591
+ 26045 1
= 26046 25738
imp 26047 89
all 26048
imp 26049 89
s 26040
+ 26051 1
= 26052 26045
imp 26053 89
all 26054
imp 26055 89
s 4147
+ 26057 1
+ 1189 593
= 26058 26059
imp 26060 89
all 26061
imp 26062 89
+ 26059 1
= 26064 5
imp 26065 89
all 26066
imp 26067 89
= 26058 5
imp 26069 89
all 26070
imp 26071 89
imp 26068 26072
imp 26063 26073
s 3837
+ 26075 1
= 26076 17
imp 26077 89
all 26078
imp 26079 89
= 26076 5
imp 26081 89
all 26082
imp 26083 89
imp 123 26084
imp 26080 26085
all 26086
+ 591 313
spec 140 25623 6628
spec 26087 26088 26089
spec 26074 25736 26090
= 25623 26088
= 26051 1
imp 26093 26072
spec 125 25623 6628
spec 26094 26088 26095
+ 51 23291
+ 51 26097
= 1 26045
= 26045 1
+ 9910 6197
+ 51 394
+ 26102 9910
= 26103 1
+ 142 6197
+ 51 26105
+ 394 9910
+ 51 26107
= 26108 246
= 26107 1
+ 51 2293
+ 51 3081
= 26112 246
refl 26111
law 26114
subst 26113 2293 23291 23392 26115
+ 394 246
+ 51 2528
= 26117 26118
spec 24086 51 24087
spec 26119 127 26120
subst 26110 26111 26097 26116 26121
refl 26106
law 26123
subst 26109 26105 26097 26122 26124
+ 26102 1
= 26126 26118
spec 11839 142 11840
spec 26127 6197 26128
subst 26104 26106 26098 26125 26129
+ 9910 313
+ 26102 591
= 26132 26126
= 591 1
= 143 23990
spec 15 127 6628
spec 26135 51 26136
= 1 12422
= 12422 1
s 23309
= 12449 208
refl 26140
law 26142
subst 26141 23309 127 23316 26143
addS 127 0
law 26145
subst 26139 26140 313 26144 26146
refl 25883
law 26148
subst 26138 25883 313 26147 26149
subst 26134 25883 6197 26137 26150
refl 26131
law 26152
subst 26133 313 6197 26151 26153
+ 1 591
= 26045 26155
refl 26088
law 26157
subst 26156 591 9910 12462 26158
subst 26100 26131 26101 26154 26159
subst 26100 26101 26098 26130 26160
subst 26099 26088 26098 26161 26158
+ 26097 51
+ 51 23269
+ 26164 51
= 26165 1
+ 23291 51
+ 51 26167
+ 23269 51
+ 51 26169
= 26170 246
= 26169 1
+ 127 9910
+ 142 246
+ 51 143
= 26174 26175
all 24082
spec 34 127 6628
spec 26177 51 26178
spec 26176 142 26179
+ 127 12422
+ 142 12438
= 26182 143
refl 26181
law 26184
subst 26183 12422 9910 12443 26185
+ 142 2528
= 23270 26187
+ 505 1
= 26189 24080
all 26190
spec 23 127 6628
spec 26191 142 26192
spec 26188 51 26193
subst 26172 26181 26173 26186 26194
subst 26172 26173 26097 26180 26195
refl 26168
law 26197
subst 26171 26167 26097 26196 26198
+ 26164 1
+ 51 23270
= 26200 26201
spec 11839 23291 11840
spec 26202 51 26203
subst 26166 26168 26098 26199 26204
s 26097
= 1 26165
+ 26097 0
s 26208
+ 26164 0
s 26210
= 26211 208
add0 26097
law 26213
refl 26209
law 26215
subst 26212 26208 26097 26214 26216
addS 26097 0
law 26218
subst 26166 26209 26206 26217 26219
refl 26163
law 26221
subst 26207 26163 26206 26220 26222
= 26051 208
= 26040 1
s 23291
= 1 26169
+ 23291 0
s 26228
+ 23269 0
s 26230
= 26231 208
add0 23291
law 26233
refl 26229
law 26235
subst 26232 26228 23291 26234 26236
addS 23291 0
law 26238
subst 26172 26229 26226 26237 26239
refl 26167
law 26241
subst 26227 26167 26226 26240 26242
subst 26041 2293 23291 23392 26043
subst 26225 26226 26167 26243 26244
subst 26225 26167 26097 26196 26245
refl 25623
law 26247
subst 26224 25622 26097 26246 26248
subst 26093 26206 26163 26223 26249
subst 26093 26163 26098 26205 26250
subst 26093 26098 26088 26162 26251
mp 26092 26096 26252
mp 26056 26091 26253
* 549 313
* 549 183
+ 26255 26256
+ 26257 1
= 26258 25738
imp 26259 89
all 26260
imp 26261 89
= 26046 26257
imp 26263 89
all 26264
imp 26265 89
* 720 313
+ 18004 26267
= 26064 26268
imp 26269 89
all 26270
imp 26271 89
+ 26268 1
= 26273 5
imp 26274 89
all 26275
imp 26276 89
imp 26277 26068
imp 26272 26278
+ 1783 1189
+ 26280 1
= 26281 17
imp 26282 89
all 26283
imp 26284 89
= 26281 5
imp 26286 89
all 26287
imp 26288 89
imp 123 26289
imp 26285 26290
all 26291
* 542 183
* 542 6
+ 26293 26294
spec 140 26088 6628
spec 26292 26295 26296
spec 26279 25736 26297
= 592 26256
imp 26299 89
all 26300
imp 26301 89
= 1807 26255
imp 26303 89
all 26304
imp 26305 89
= 5896 18004
imp 26307 89
all 26308
imp 26309 89
+ 18004 5
= 26064 26311
imp 26312 89
all 26313
imp 26314 89
imp 12273 26315
imp 26310 26316
= 1784 18005
imp 26318 89
all 26319
imp 26320 89
+ 1783 17
+ 26322 1
+ 18005 5
= 26323 26324
imp 26325 89
all 26326
imp 26327 89
imp 123 26328
imp 26321 26329
all 26330
+ 1976 17
+ 26332 1
= 26333 150
imp 26334 89
all 26335
imp 26336 89
imp 123 26337
imp 12328 26338
all 26339
all 26340
spec 159 591 6628
spec 26341 26293 26342
spec 26331 313 26343
spec 26317 26294 26344
imp 10618 206
= 7 1361
imp 26347 89
all 26348
imp 26349 89
+ 10910 1
= 26351 542
imp 26352 89
imp 26350 26353
imp 26354 89
imp 26355 89
all 26356
imp 26357 89
imp 10625 26358
imp 26359 89
imp 26346 26360
imp 26361 89
* 720 6
= 5896 26363
imp 26364 89
all 26365
imp 26366 89
imp 26362 26367
imp 10625 26368
= 3285 549
imp 26370 89
imp 453 26371
imp 26372 89
imp 26373 89
all 26374
imp 26375 89
imp 255 26376
imp 26377 89
imp 3495 26378
imp 26379 89
= 1784 5371
imp 26381 89
all 26382
imp 26383 89
imp 26380 26384
imp 255 26385
all 26386
spec 5379 142 6628
spec 26387 542 26388
spec 26369 17 26389
mp 5488 26390 6628
mp 5507 26391 6628
mp 26306 26345 26392
= 26351 394
imp 26394 89
imp 26350 26395
imp 26396 89
imp 26397 89
all 26398
imp 26399 89
imp 10625 26400
imp 26401 89
imp 26346 26402
imp 26403 89
= 1807 26363
imp 26405 89
all 26406
imp 26407 89
imp 26404 26408
imp 10625 26409
= 3285 542
imp 26411 89
imp 453 26412
imp 26413 89
imp 26414 89
all 26415
imp 26416 89
imp 255 26417
imp 26418 89
imp 3495 26419
imp 26420 89
= 5896 5371
imp 26422 89
all 26423
imp 26424 89
imp 26421 26425
imp 255 26426
all 26427
spec 5379 127 6628
spec 26428 542 26429
spec 26410 5 26430
mp 5488 26431 6628
mp 5521 26432 6628
mp 26302 26393 26433
mp 26266 26298 26434
= 26295 25736
= 26257 1
imp 26437 26277
spec 125 26295 6628
spec 26438 25736 26439
= 1 25738
subst 26441 25736 25743 26033 26031
+ 1139 542
+ 25753 26443
+ 25756 549
+ 25758 26445
= 26446 1
+ 1139 25741
+ 25740 26448
+ 25757 25766
+ 25756 25768
= 26450 26451
* 142 720
+ 26453 8
+ 26453 1
+ 5 26455
= 26454 26456
all 26457
spec 34 25740 6628
spec 26458 1139 26459
spec 26452 25741 26460
+ 542 26443
+ 25740 26462
+ 549 26445
+ 25757 26464
= 26465 25768
spec 25784 542 25785
refl 26463
law 26468
subst 26466 26462 26448 26467 26469
+ 25758 1
= 26471 25770
+ 26453 5
+ 26473 1
= 26474 26454
all 26475
spec 23 25740 6628
spec 26476 542 26477
spec 26472 26443 26478
subst 26447 26463 26449 26470 26479
subst 26447 26449 25743 26461 26480
+ 25753 26294
+ 25758 26256
= 26483 26471
= 26256 1
* 542 11835
* 549 25874
= 26487 1
+ 542 1139
spec 25665 1139 25666
+ 25692 10671
+ 25694 5509
= 26492 1
+ 542 10671
+ 549 5509
= 26495 3725
refl 26494
law 26497
subst 26496 10671 1139 25994 26498
+ 1 5509
= 26492 26500
refl 26491
law 26502
subst 26501 25692 542 25708 26503
subst 26493 26494 26489 26499 26504
spec 25715 5 25721
subst 26488 26491 26489 26505 26506
subst 26488 26489 26443 26490 26507
= 26256 3769
= 183 1
spec 24115 51 24116
= 1 25881
= 25881 1
+ 17 0
s 26514
= 26515 208
add0 5
law 26517
refl 9869
law 26519
subst 26516 9868 5 26518 26520
addS 5 0
law 26522
subst 26513 9869 6 26521 26523
refl 9863
law 26525
subst 26512 9863 6 26524 26526
subst 26510 9863 11835 26511 26527
refl 26294
law 26529
subst 26509 6 11835 26528 26530
subst 26485 26486 26443 26508 26531
refl 26482
law 26533
subst 26484 26294 26443 26532 26534
+ 1 26256
= 26257 26536
= 26255 1
* 542 25874
* 549 6197
= 26540 1
+ 25692 25981
+ 25694 5495
= 26543 1
+ 542 25981
+ 549 5495
= 26546 3725
refl 26545
law 26548
subst 26547 25981 25740 25988 26549
= 26543 25992
refl 26542
law 26552
subst 26551 25692 542 25708 26553
subst 26544 26545 25802 26550 26554
spec 25715 17 25721
subst 26541 26542 25802 26555 26556
subst 26541 25802 25753 25807 26557
= 26255 3769
= 313 1
= 1 25883
= 25883 1
= 26140 208
add0 17
law 26564
refl 26515
law 26566
subst 26563 26514 17 26565 26567
addS 17 0
law 26569
subst 26562 26515 183 26568 26570
refl 25881
law 26572
subst 26561 25881 183 26571 26573
subst 26560 25881 25874 25886 26574
refl 26293
law 26576
subst 26559 183 25874 26575 26577
subst 26538 26539 25753 26558 26578
refl 26295
law 26580
subst 26537 26293 25753 26579 26581
subst 26437 26482 26444 26535 26582
subst 26437 26444 25743 26481 26583
subst 26437 25743 25736 26442 26584
mp 26436 26440 26585
mp 26262 26435 26586
mp 26050 26254 26587
subst 26039 25622 593 26044 26588
subst 25735 25736 25737 26034 26589
subst 25653 593 25654 25731 26590
mp 25621 25648 26591
mp 25605 25613 26592
mp 25599 25600 26593
mp 25593 25594 26594
* 549 3822
+ 26596 1
= 26597 542
imp 26598 89
all 26599
imp 26600 89
imp 25589 26601
imp 26601 25589
imp 26603 89
imp 26602 26604
+ 15804 1
= 26606 549
imp 26607 89
imp 26350 26608
imp 26609 89
imp 26610 89
all 26611
imp 26612 89
imp 10625 26613
imp 26614 89
imp 12867 26615
imp 26616 89
= 26351 549
imp 26618 89
all 26619
imp 26620 89
imp 219 26621
imp 26621 219
imp 26623 89
imp 26622 26624
imp 26625 89
imp 26617 26626
imp 10625 26627
= 7 1797
imp 26629 89
all 26630
imp 26631 89
+ 10912 1
= 26633 720
imp 26634 89
imp 26632 26635
imp 26636 89
imp 26637 89
all 26638
imp 26639 89
imp 17722 26640
imp 26641 89
imp 13082 26642
imp 26643 89
* 1361 5
+ 26645 1
= 26646 720
imp 26647 89
all 26648
imp 26649 89
imp 219 26650
imp 26650 219
imp 26652 89
imp 26651 26653
imp 26654 89
imp 26644 26655
imp 17722 26656
all 26657
= 3478 1361
imp 26659 89
imp 3477 26660
imp 26661 89
imp 26662 89
all 26663
imp 26664 89
imp 523 26665
imp 26666 89
imp 2350 26667
imp 26668 89
= 5322 1361
imp 26670 89
all 26671
imp 26672 89
imp 219 26673
imp 26673 219
imp 26675 89
imp 26674 26676
imp 26677 89
imp 26669 26678
imp 523 26679
all 26680
all 26681
spec 5394 394 6628
spec 26682 542 26683
spec 26658 1 26684
spec 26628 18 26685
mp 5488 26686 6628
mp 5535 26687 6628
mp 26603 6628 6628
intro 26689
intro 26690
mp 26605 26688 26691
intro 26692
dne 26693
+ 5495 5509
+ 26695 1
= 26696 542
imp 26697 89
all 26698
imp 26699 89
= 26597 26695
imp 26701 89
all 26702
imp 26703 89
* 720 2293
+ 26705 1
* 720 142
+ 26707 10665
= 26706 26708
imp 26709 89
all 26710
imp 26711 89
+ 26708 1
= 26713 5
imp 26714 89
all 26715
imp 26716 89
= 26706 5
imp 26718 89
all 26719
imp 26720 89
imp 26717 26721
imp 26712 26722
* 1361 3081
+ 26724 1
= 26725 17
imp 26726 89
all 26727
imp 26728 89
= 26725 5
imp 26730 89
all 26731
imp 26732 89
imp 123 26733
imp 26729 26734
all 26735
+ 25981 10671
* 542 18
spec 140 26738 6628
spec 26736 26737 26739
spec 26723 394 26740
= 26738 26737
= 26596 1
imp 26743 26721
spec 125 26738 6628
spec 26744 26737 26745
= 1 26695
= 26695 1
+ 25740 1139
+ 1 25757
= 25768 26750
spec 15 25740 6628
spec 26751 1139 26752
+ 25740 10671
+ 25757 5509
= 26755 25768
refl 26754
law 26757
subst 26756 10671 1139 25994 26758
= 26695 26500
refl 26737
law 26761
subst 26760 25981 25740 25988 26762
subst 26748 26754 26749 26759 26763
subst 26748 26749 25797 26753 26764
subst 26747 26737 25797 26765 26762
= 26596 3769
refl 26738
law 26768
subst 26767 18 15809 18767 26769
subst 26743 25972 25797 26004 26770
subst 26743 25797 26737 26766 26771
mp 26742 26746 26772
mp 26704 26741 26773
= 23062 542
imp 26775 89
all 26776
imp 26777 89
= 26696 3081
imp 26779 89
all 26780
imp 26781 89
= 26713 4146
imp 26783 89
all 26784
imp 26785 89
imp 23079 26717
imp 26786 26787
* 1361 394
+ 26789 10668
+ 26790 1
= 26791 17
imp 26792 89
all 26793
imp 26794 89
= 26791 5
imp 26796 89
all 26797
imp 26798 89
imp 123 26799
imp 26795 26800
all 26801
spec 140 26737 6628
spec 26802 2293 26803
spec 26788 394 26804
all 5512
imp 26806 89
all 5498
imp 26808 89
+ 26707 1
= 26810 542
imp 26811 89
all 26812
imp 26813 89
+ 10665 1
= 26815 5
imp 26816 89
all 26817
imp 26818 89
= 26713 23147
imp 26820 89
all 26821
imp 26822 89
imp 26819 26823
imp 26814 26824
+ 26789 1
= 26826 549
imp 26827 89
all 26828
imp 26829 89
+ 26789 17
+ 26831 1
= 26832 23160
imp 26833 89
all 26834
imp 26835 89
imp 123 26836
imp 26830 26837
all 26838
* 1797 542
+ 26840 1
= 26841 127
imp 26842 89
all 26843
imp 26844 89
+ 26840 17
+ 26846 1
= 26847 150
imp 26848 89
all 26849
imp 26850 89
imp 123 26851
imp 26845 26852
all 26853
all 26854
spec 159 25981 6628
spec 26855 142 26856
spec 26839 10671 26857
spec 26825 127 26858
all 26353
imp 26860 89
imp 26362 26861
all 26371
imp 26863 89
imp 26380 26864
all 26865
spec 5357 142 6628
spec 26866 542 26867
spec 26862 17 26868
mp 5507 26869 6628
mp 26809 26859 26870
all 26395
imp 26872 89
imp 26404 26873
all 26412
imp 26875 89
imp 26421 26876
all 26877
spec 5357 127 6628
spec 26878 542 26879
spec 26874 5 26880
mp 5521 26881 6628
mp 26807 26871 26882
mp 26782 26805 26883
spec 23191 394 23192
mp 2814 26885 6628
mp 26778 26884 26886
mp 26700 26774 26887
mp 26601 26694 26888
mp 25589 26595 26889
intro 26890
intro 26891
intro 26892
intro 26893
intro 26894
intro 26895
gen 26896
gen 26897
gen 26898
gen 26899
gen 26900
gen 26901
gen 26902
mp 5551 25585 26903
intro 26904
= 5476 163
imp 26906 89
all 26907
imp 26908 89
spec 196 70 6628
= 3285 163
imp 26911 89
all 26912
imp 26913 89
= 939 378
imp 26915 89
all 26916
imp 26917 89
= 3478 5
imp 26919 89
all 26920
imp 26921 89
= 939 5
imp 26923 89
all 26924
imp 26925 89
imp 26922 26926
imp 26918 26927
= 1502 17
imp 26929 89
all 26930
imp 26931 89
= 1502 5
imp 26933 89
all 26934
imp 26935 89
imp 123 26936
imp 26932 26937
all 26938
spec 140 432 6628
spec 26939 59 26940
spec 26928 70 26941
mp 5480 26942 6628
= 3478 3415
imp 26944 89
all 26945
imp 26946 89
imp 123 26947
imp 2060 26948
= 162 3383
imp 26950 89
all 26951
imp 26952 89
imp 123 26953
imp 2882 26954
all 26955
* 394 17
+ 26957 1
= 26958 163
imp 26959 89
all 26960
imp 26961 89
imp 123 26962
imp 10180 26963
all 26964
all 26965
spec 172 5 6628
spec 26966 17 26967
spec 26956 1 26968
spec 26949 1 26969
mp 405 26970 6628
spec 107 1 6628
mp 107 26971 26972
mp 26914 26943 26973
mp 26909 26910 26974
intro 26975
mp 15014 15025 26976
intro 26977
gen 26978
gen 26979
gen 26980
mp 5484 26905 26981
intro 26982
s 4984
+ 26984 1
= 26985 5441
imp 26986 89
all 26987
imp 26988 89
+ 5446 4984
= 17 26990
imp 26991 89
all 26992
imp 26993 89
imp 26994 89
imp 26989 26995
imp 26996 89
imp 26997 89
imp 5439 26998
imp 26999 89
imp 27000 89
imp 1134 27001
imp 27002 89
imp 27003 89
all 27004
imp 27005 89
imp 27006 89
all 27007
imp 27008 89
imp 11411 119
imp 10414 27010
= 592 9661
imp 27012 89
all 27013
imp 27014 89
+ 9666 142
= 17 27016
imp 27017 89
all 27018
imp 27019 89
imp 27020 89
imp 27015 27021
imp 27022 89
imp 27023 89
imp 10417 27024
imp 27025 89
imp 27026 89
imp 1134 27027
imp 27028 89
imp 27029 89
all 27030
imp 27031 89
imp 27032 89
all 27033
imp 27034 89
imp 10441 119
imp 27035 27036
all 27037
imp 2708 119
imp 10155 27039
all 27040
all 27041
spec 1460 127 6628
spec 27042 183 27043
spec 27038 1 27044
spec 27011 5467 27045
mp 5466 27046 6628
s 25757
+ 27048 1
= 27049 10389
imp 27050 89
all 27051
imp 27052 89
+ 10394 25757
= 17 27054
imp 27055 89
all 27056
imp 27057 89
imp 27058 89
imp 27053 27059
imp 27060 89
imp 27061 89
imp 10386 27062
imp 27063 89
imp 27064 89
imp 1134 27065
imp 27066 89
imp 27067 89
all 27068
imp 27069 89
imp 27070 89
all 27071
imp 27072 89
imp 2781 27073
imp 1193 2458
all 27075
all 27076
s 10866
+ 27078 1
= 27079 1215
imp 27080 89
all 27081
imp 27082 89
+ 1220 10866
= 17 27084
imp 27085 89
all 27086
imp 27087 89
imp 27088 89
imp 27083 27089
imp 27090 89
imp 27091 89
imp 27077 27092
imp 27093 89
imp 27094 89
imp 1134 27095
imp 27096 89
imp 27097 89
all 27098
imp 27099 89
imp 27100 89
all 27101
imp 27102 89
imp 4886 27103
all 27104
spec 1425 127 6628
spec 27105 17 27106
spec 27074 5 27107
mp 1455 27108 6628
mp 27009 27047 27109
intro 27110
intro 27111
gen 27112
gen 27113
gen 27114
gen 27115
mp 5474 26983 27116
intro 27117
+ 1500 1
= 27119 142
imp 27120 89
all 27121
imp 27122 89
* 394 313
= 592 27124
imp 27125 89
all 27126
imp 27127 89
imp 1789 206
= 7 542
imp 27130 89
all 27131
imp 27132 89
+ 3383 1
= 27134 142
imp 27135 89
imp 27133 27136
imp 27137 89
imp 27138 89
all 27139
imp 27140 89
imp 1598 27141
imp 27142 89
imp 27129 27143
imp 27144 89
imp 27145 1043
imp 27128 27146
imp 27123 27147
imp 1598 27148
+ 25981 1
= 27150 394
imp 27151 89
all 27152
imp 27153 89
= 1807 26293
imp 27155 89
all 27156
imp 27157 89
imp 3723 206
= 7 549
imp 27160 89
all 27161
imp 27162 89
+ 10671 1
= 27164 394
imp 27165 89
imp 27163 27166
imp 27167 89
imp 27168 89
all 27169
imp 27170 89
imp 7274 27171
imp 27172 89
imp 27159 27173
imp 27174 89
imp 27175 847
imp 27158 27176
imp 27154 27177
imp 7274 27178
all 27179
= 5510 127
imp 27181 89
all 27182
imp 27183 89
= 695 26256
imp 27185 89
all 27186
imp 27187 89
= 5524 127
imp 27189 89
imp 5494 27190
imp 27191 89
imp 27192 89
all 27193
imp 27194 89
imp 5488 27195
imp 27196 89
imp 5522 27197
imp 27198 89
imp 27199 847
imp 27188 27200
imp 27184 27201
imp 5488 27202
all 27203
all 27204
spec 5423 127 6628
spec 27205 17 27206
spec 27180 5 27207
spec 27149 1 27208
mp 389 27209 6628
= 939 313
imp 27211 89
all 27212
imp 27213 89
= 1502 6
imp 27215 89
all 27216
imp 27217 89
= 27119 5
imp 27219 89
all 27220
imp 27221 89
imp 27218 27222
spec 282 163 6628
spec 27223 17 27224
+ 161 51
+ 27226 1
= 27227 313
imp 27228 89
all 27229
imp 27230 89
= 939 27226
imp 27232 89
all 27233
imp 27234 89
+ 1500 51
= 1502 27236
imp 27237 89
all 27238
imp 27239 89
+ 27236 1
= 27241 5
imp 27242 89
all 27243
imp 27244 89
imp 27245 26936
imp 27240 27246
* 542 142
s 27248
+ 27249 1
= 27250 17
imp 27251 89
all 27252
imp 27253 89
= 27250 5
imp 27255 89
all 27256
imp 27257 89
imp 123 27258
imp 27254 27259
all 27260
+ 163 51
spec 140 5475 6628
spec 27261 27262 27263
spec 27247 183 27264
= 5475 27262
= 938 1
imp 27267 26936
spec 125 5475 6628
spec 27268 27262 27269
+ 51 5467
= 1 27226
= 27226 1
+ 5467 51
+ 3632 1
+ 1 3632
= 27275 27276
spec 15 5467 6628
spec 27277 51 27278
= 27226 5095
refl 27262
law 27281
subst 27280 163 5467 10893 27282
subst 27273 27274 27271 27279 27283
subst 27272 27262 27271 27284 27282
s 5467
+ 3632 51
= 1 27287
= 27287 1
+ 5467 0
s 27290
+ 3632 0
s 27292
= 27293 208
add0 5467
law 27295
refl 27291
law 27297
subst 27294 27290 5467 27296 27298
addS 5467 0
law 27300
subst 27289 27291 27286 27299 27301
refl 27274
law 27303
subst 27288 27274 27286 27302 27304
= 938 208
refl 5475
law 27307
subst 27306 163 5467 10893 27308
subst 27267 27286 27274 27305 27309
subst 27267 27274 27271 27279 27310
subst 27267 27271 27262 27285 27311
mp 27266 27270 27312
mp 27235 27265 27313
+ 161 142
+ 27315 1
= 27316 313
imp 27317 89
all 27318
imp 27319 89
= 27227 27315
imp 27321 89
all 27322
imp 27323 89
+ 1500 394
= 27241 27325
imp 27326 89
all 27327
imp 27328 89
+ 27325 1
= 27330 5
imp 27331 89
all 27332
imp 27333 89
imp 27334 27245
imp 27329 27335
+ 27248 51
+ 27337 1
= 27338 17
imp 27339 89
all 27340
imp 27341 89
= 27338 5
imp 27343 89
all 27344
imp 27345 89
imp 123 27346
imp 27342 27347
all 27348
+ 163 127
spec 140 27262 6628
spec 27349 27350 27351
spec 27336 183 27352
= 162 161
imp 27354 89
all 27355
imp 27356 89
= 27119 1500
imp 27358 89
all 27359
imp 27360 89
+ 1500 5
= 27241 27362
imp 27363 89
all 27364
imp 27365 89
imp 259 27366
imp 27361 27367
+ 27248 1
= 27369 27248
imp 27370 89
all 27371
imp 27372 89
+ 27248 17
+ 27374 1
+ 27248 5
= 27375 27376
imp 27377 89
all 27378
imp 27379 89
imp 123 27380
imp 27373 27381
all 27382
* 549 394
+ 27384 1
= 27385 127
imp 27386 89
all 27387
imp 27388 89
+ 27384 17
+ 27390 1
= 27391 150
imp 27392 89
all 27393
imp 27394 89
imp 123 27395
imp 27389 27396
all 27397
all 27398
spec 159 163 6628
spec 27399 163 27400
spec 27383 51 27401
spec 27368 127 27402
spec 107 163 6628
mp 27357 27403 27404
mp 389 27405 6628
mp 27324 27353 27406
= 27350 183
= 27315 1
imp 27409 27334
spec 125 27350 6628
spec 27410 183 27411
= 1 313
refl 183
law 27414
subst 27413 183 5425 6628 27415
+ 5467 127
= 1 5400
= 5400 1
* 127 11835
* 142 25874
= 27421 1
+ 127 5467
spec 26135 5467 26136
+ 7698 163
* 142 51
+ 27426 161
= 27427 1
+ 127 163
+ 142 161
= 27430 143
refl 27429
law 27432
subst 27431 163 5467 10893 27433
+ 1 161
= 27427 27435
spec 53 127 6628
refl 27425
law 27438
subst 27436 7698 127 27437 27439
subst 27428 27429 27423 27434 27440
* 142 246
+ 27426 2363
= 27442 27443
* 394 8
+ 3383 2475
= 27445 27446
all 27447
spec 74 127 6628
spec 27448 51 27449
spec 27444 5 27450
subst 27422 27425 27423 27441 27451
subst 27422 27423 27417 27424 27452
= 5400 2363
refl 5425
law 27455
subst 27454 6 11835 26528 27456
subst 27419 27420 27417 27453 27457
subst 27418 5425 27417 27458 27456
= 27315 23990
refl 27350
law 27461
subst 27460 163 5467 10893 27462
subst 27409 27417 5425 27459 27463
subst 27409 5425 183 27416 27464
mp 27408 27412 27465
mp 27320 27407 27466
mp 27231 27314 27467
mp 27214 27225 27468
mp 5399 27210 27469
spec 107 183 6628
subst 14792 183 5425 6628 27471
mp 5404 27470 27472
mp 5416 27473 6628
intro 27474
intro 27475
intro 27476
gen 27477
gen 27478
gen 27479
gen 27480
mp 5432 27118 27481
intro 27482
spec 196 17 6628
+ 5400 1
= 27485 127
imp 27486 89
all 27487
imp 27488 89
+ 27124 1
= 27490 5
imp 27491 89
all 27492
imp 27493 89
imp 27494 14792
imp 27128 27495
imp 123 12273
imp 6316 27497
all 27498
spec 140 183 6628
spec 27499 5425 27500
spec 27496 17 27501
mp 5404 27502 6628
imp 201 27489
imp 27489 201
imp 27505 89
imp 27504 27506
= 26958 142
imp 27508 89
imp 27133 27509
imp 27510 89
imp 27511 89
all 27512
imp 27513 89
imp 1598 27514
imp 27515 89
imp 2694 27516
imp 27517 89
all 27136
imp 27519 89
imp 219 27520
imp 27520 219
imp 27522 89
imp 27521 27523
imp 27524 89
imp 27518 27525
imp 1598 27526
imp 27163 27152
imp 27528 89
imp 27529 89
all 27530
imp 27531 89
imp 7274 27532
imp 27533 89
imp 5007 27534
imp 27535 89
all 27166
imp 27537 89
imp 219 27538
imp 27538 219
imp 27540 89
imp 27539 27541
imp 27542 89
imp 27536 27543
imp 7274 27544
all 27545
= 3478 542
imp 27547 89
imp 3477 27548
imp 27549 89
imp 27550 89
all 27551
imp 27552 89
imp 523 27553
imp 27554 89
imp 2350 27555
imp 27556 89
= 5322 542
imp 27558 89
all 27559
imp 27560 89
imp 219 27561
imp 27561 219
imp 27563 89
imp 27562 27564
imp 27565 89
imp 27557 27566
imp 523 27567
all 27568
all 27569
spec 5394 17 6628
spec 27570 127 27571
spec 27546 1 27572
spec 27527 6 27573
mp 389 27574 6628
mp 5416 27575 6628
mp 27504 6628 6628
intro 27577
intro 27578
mp 27507 27576 27579
intro 27580
dne 27581
mp 201 27582 6628
mp 27489 27503 27583
mp 14830 27484 27584
intro 27585
mp 802 7855 27586
mp 219 7114 27587
imp 123 5399
imp 5399 123
imp 27590 89
imp 27589 27591
spec 27527 5 27573
mp 389 27593 6628
mp 5416 27594 6628
mp 27590 6628 6628
intro 27596
intro 27597
mp 27592 27595 27598
intro 27599
dne 27600
mp 5399 27601 6628
mp 123 27588 27602
intro 27603
intro 27604
intro 27605
intro 27606
gen 27607
gen 27608
gen 27609
gen 27610
mp 5424 27483 27611
intro 27612
all 3480
imp 27614 89
= 5322 378
imp 27616 89
all 27617
imp 27618 89
= 162 3509
imp 27620 89
all 27621
imp 27622 89
+ 3509 1
= 27624 5
imp 27625 89
all 27626
imp 27627 89
= 162 5
imp 27629 89
all 27630
imp 27631 89
imp 27628 27632
imp 27623 27633
= 27119 17
imp 27635 89
all 27636
imp 27637 89
imp 123 27222
imp 27638 27639
all 27640
spec 140 70 6628
spec 27641 69 27642
spec 27634 127 27643
= 162 3415
imp 27645 89
all 27646
imp 27647 89
imp 123 27648
imp 14891 27649
= 26958 3383
imp 27651 89
all 27652
imp 27653 89
imp 123 27654
imp 14949 27655
all 27656
= 1791 127
imp 27658 89
all 27659
imp 27660 89
= 27150 163
imp 27662 89
all 27663
imp 27664 89
imp 123 27665
imp 27661 27666
all 27667
all 27668
spec 172 17 6628
spec 27669 17 27670
spec 27657 1 27671
spec 27650 5 27672
spec 107 17 6628
mp 14835 27673 27674
mp 219 27675 6628
mp 27619 27644 27676
imp 3523 89
all 27678
imp 27679 89
imp 389 27680
imp 27681 89
imp 5405 27682
imp 27683 89
all 3521
imp 27685 89
imp 27684 27686
spec 26878 17 26879
spec 27687 5 27688
mp 3489 27689 6628
mp 27615 27677 27690
intro 27691
mp 5385 6628 27692
= 592 163
imp 27694 89
all 27695
imp 27696 89
= 1807 161
imp 27698 89
all 27699
imp 27700 89
imp 27632 12273
imp 27701 27702
spec 15075 70 15076
spec 27703 127 27704
* 127 183
+ 27706 1
= 27707 163
imp 27708 89
all 27709
imp 27710 89
= 592 27706
imp 27712 89
all 27713
imp 27714 89
* 142 313
= 1807 27716
imp 27717 89
all 27718
imp 27719 89
+ 27716 1
= 27721 5
imp 27722 89
all 27723
imp 27724 89
imp 27725 12273
imp 27720 27726
spec 15075 5371 15076
spec 27727 70 27728
* 142 6
= 1807 27730
imp 27731 89
all 27732
imp 27733 89
imp 27684 27734
imp 389 27735
spec 26428 17 26429
spec 27736 5 27737
mp 523 27738 6628
mp 3489 27739 6628
mp 27715 27729 27740
= 27721 3415
imp 27742 89
all 27743
imp 27744 89
imp 7851 27745
imp 14891 27746
spec 27657 6 27671
spec 27747 1 27748
mp 14835 27749 27674
imp 219 89
spec 589 1 6628
spec 588 5 27752
mp 27751 27753 6628
mp 201 27750 27754
mp 27711 27741 27755
mp 27697 27705 27756
mp 5384 27757 6628
mp 14886 15066 27758
intro 27759
dne 27760
intro 27761
mp 5386 27693 27762
intro 27763
intro 27764
intro 27765
gen 27766
gen 27767
gen 27768
gen 27769
mp 5395 27613 27770
intro 27771
mp 3496 6628 6628
intro 27773
intro 27774
mp 3498 6628 27775
intro 27776
dne 27777
mp 255 27778 6628
+ 5 378
s 27780
+ 27781 1
= 27782 27706
imp 27783 89
all 27784
imp 27785 89
= 592 27781
imp 27787 89
all 27788
imp 27789 89
+ 17 3509
s 27791
= 1807 27792
imp 27793 89
all 27794
imp 27795 89
+ 27792 1
= 27797 5
imp 27798 89
all 27799
imp 27800 89
imp 27801 12273
imp 27796 27802
+ 1 69
s 27804
spec 15075 27805 15076
spec 27803 5371 27806
= 313 27805
imp 26134 12273
spec 125 313 6628
spec 27809 27805 27810
= 591 208
= 475 1
* 5 17
+ 1 27814
= 1 27780
= 27780 8
= 268 1291
spec 66 17 6628
spec 27818 5 27819
refl 27804
law 27821
subst 27817 69 27814 27820 27822
subst 27816 27804 27815 27823 27822
+ 27814 1
+ 3637 1
+ 1 3637
= 27826 27827
spec 15 27814 6628
spec 27828 1 27829
= 475 13
refl 3285
law 27832
subst 27831 69 27814 27820 27833
subst 27813 27825 27815 27830 27834
subst 27813 27815 27804 27824 27835
= 1 475
subst 27837 3285 127 6628 27833
subst 10054 3285 27804 27836 27838
refl 313
law 27840
subst 27812 127 27804 27839 27841
mp 27808 27811 27842
mp 27790 27807 27843
+ 127 378
+ 27845 1
= 27846 27706
imp 27847 89
all 27848
imp 27849 89
= 27782 27845
imp 27851 89
all 27852
imp 27853 89
+ 142 3509
= 27797 27855
imp 27856 89
all 27857
imp 27858 89
+ 27855 1
= 27860 5
imp 27861 89
all 27862
imp 27863 89
imp 27864 27801
imp 27859 27865
+ 127 3825
s 27867
+ 27868 1
= 27869 17
imp 27870 89
all 27871
imp 27872 89
= 27869 5
imp 27874 89
all 27875
imp 27876 89
imp 123 27877
imp 27873 27878
all 27879
+ 17 69
spec 140 27805 6628
spec 27880 27881 27882
spec 27866 5371 27883
= 3478 378
imp 27885 89
all 27886
imp 27887 89
= 27797 12421
imp 27889 89
all 27890
imp 27891 89
imp 27628 27892
imp 3566 27893
+ 25595 1
= 27895 505
imp 27896 89
all 27897
imp 27898 89
imp 123 27899
imp 3508 27900
all 27901
spec 5369 1 6628
spec 5368 17 27903
spec 27902 69 27904
spec 27894 69 27905
mp 453 27906 6628
spec 107 69 6628
mp 27888 27907 27908
mp 27854 27884 27909
= 27881 5371
= 27845 1
imp 27912 27864
spec 125 27881 6628
spec 27913 5371 27914
+ 27814 17
= 1 27706
= 27706 1
* 17 11835
* 127 25874
= 27920 1
+ 17 27814
spec 18765 27814 18766
* 17 51
+ 27924 69
+ 7698 378
= 27926 1
= 27845 128
refl 27881
law 27929
subst 27928 69 27814 27820 27930
+ 1 378
= 27926 27932
spec 53 17 6628
refl 27925
law 27935
subst 27933 27924 17 27934 27936
subst 27927 27881 27922 27931 27937
* 127 246
+ 7698 268
= 27939 27940
* 142 8
+ 3415 2363
= 27942 27943
all 27944
spec 74 17 6628
spec 27945 51 27946
spec 27941 5 27947
subst 27921 27925 27922 27938 27948
subst 27921 27922 27916 27923 27949
= 27706 268
refl 5371
law 27952
subst 27951 6 11835 26528 27953
subst 27918 27919 27916 27950 27954
subst 27917 5371 27916 27955 27953
subst 27912 27922 27916 27923 27931
subst 27912 27916 5371 27956 27957
mp 27911 27915 27958
mp 27850 27910 27959
mp 27786 27844 27960
intro 27961
mp 3286 6628 6628
intro 27963
intro 27964
mp 3288 6628 27965
intro 27966
dne 27967
mp 3286 27962 27968
intro 27969
mp 453 6628 6628
intro 27971
intro 27972
mp 3288 6628 27973
intro 27974
dne 27975
mp 453 27970 27976
intro 27977
mp 3289 27978 6628
mp 27715 6628 27979
intro 27980
gen 27981
mp 3291 27779 27982
intro 27983
dne 27984
intro 27985
intro 27986
gen 27987
gen 27988
gen 27989
mp 5380 27772 27990
intro 27991
+ 591 17
+ 27993 1
= 27994 150
imp 27995 89
all 27996
imp 27997 89
= 5360 27993
imp 27999 89
all 28000
imp 28001 89
s 1931
+ 28003 1
+ 593 127
= 28004 28005
imp 28006 89
all 28007
imp 28008 89
+ 28005 1
= 28010 5
imp 28011 89
all 28012
imp 28013 89
= 28004 5
imp 28015 89
all 28016
imp 28017 89
imp 28014 28018
imp 28009 28019
+ 1504 1
= 28021 17
imp 28022 89
all 28023
imp 28024 89
= 28021 5
imp 28026 89
all 28027
imp 28028 89
imp 123 28029
imp 28025 28030
all 28031
+ 313 5
s 150
spec 140 28034 6628
spec 28032 28033 28035
spec 28020 25 28036
= 28034 28033
= 5359 1
imp 28039 28018
spec 125 28034 6628
spec 28040 28033 28041
= 1 27993
s 143
= 592 28044
spec 11 127 6628
spec 28045 5 28046
refl 28033
law 28048
subst 28043 28033 28034 28047 28049
mp 28038 28042 28050
mp 28002 28037 28051
= 28010 12421
imp 28053 89
all 28054
imp 28055 89
imp 136 28056
imp 2877 28057
+ 1189 17
+ 28059 1
= 28060 505
imp 28061 89
all 28062
imp 28063 89
imp 123 28064
imp 15245 28065
all 28066
= 26323 150
imp 28068 89
all 28069
imp 28070 89
imp 123 28071
imp 8583 28072
all 28073
all 28074
spec 159 313 6628
spec 28075 17 28076
spec 28067 5 28077
spec 28058 1 28078
mp 937 28079 6628
mp 123 28080 6628
mp 27998 28052 28081
intro 28082
intro 28083
gen 28084
gen 28085
gen 28086
gen 28087
mp 5370 27992 28088
intro 28089
imp 3311 89
all 28091
imp 983 4126
= 3318 394
imp 28094 89
all 28095
imp 28096 89
imp 28097 89
imp 409 28098
imp 28099 89
imp 255 28100
imp 28101 89
imp 28093 28102
imp 28103 89
imp 28104 89
all 28105
imp 28106 89
spec 3333 17 6628
spec 28107 5 28108
spec 3480 1 6628
= 27624 394
imp 28111 89
imp 3518 28112
imp 28113 89
imp 28114 89
all 28115
imp 28116 89
imp 389 28117
imp 28118 89
imp 2534 28119
imp 28120 89
imp 2393 4126
+ 2363 5
= 28123 394
imp 28124 89
all 28125
imp 28126 89
imp 28127 89
imp 3477 28128
imp 28129 89
imp 389 28130
imp 28131 89
imp 28122 28132
imp 28133 89
imp 28134 3479
imp 28121 28135
= 26958 542
imp 28137 89
imp 27133 28138
imp 28139 89
imp 28140 89
all 28141
imp 28142 89
imp 1598 28143
imp 28144 89
imp 2694 28145
imp 28146 89
imp 1789 4551
+ 2475 5
= 28149 542
imp 28150 89
all 28151
imp 28152 89
imp 28153 89
imp 3518 28154
imp 28155 89
imp 1598 28156
imp 28157 89
imp 28148 28158
imp 28159 89
imp 28160 3520
imp 28147 28161
all 28162
= 3478 549
imp 28164 89
imp 3477 28165
imp 28166 89
imp 28167 89
all 28168
imp 28169 89
imp 523 28170
imp 28171 89
imp 2350 28172
imp 28173 89
imp 2349 3995
= 3300 549
imp 28176 89
all 28177
imp 28178 89
imp 28179 89
imp 453 28180
imp 28181 89
imp 523 28182
imp 28183 89
imp 28175 28184
imp 28185 89
imp 28186 26411
imp 28174 28187
all 28188
all 28189
spec 3547 127 6628
spec 28190 17 28191
spec 28163 5 28192
spec 28136 1 28193
mp 3489 28194 6628
mp 3311 28195 6628
mp 3286 28110 28196
intro 28197
mp 27615 6628 28198
intro 28199
gen 28200
mp 28092 28109 28201
intro 28202
dne 28203
intro 28204
gen 28205
gen 28206
gen 28207
mp 5358 28090 28208
intro 28209
imp 3723 4126
+ 2676 5
= 28212 394
imp 28213 89
all 28214
imp 28215 89
imp 28216 89
imp 27133 28217
imp 28218 89
imp 7274 28219
imp 28220 89
imp 28211 28221
imp 28222 89
imp 28223 89
all 28224
imp 983 4551
= 3318 542
imp 28227 89
all 28228
imp 28229 89
imp 28230 89
imp 409 28231
imp 28232 89
imp 255 28233
imp 28234 89
imp 28226 28235
imp 28236 89
imp 28237 89
all 28238
imp 28239 89
spec 3333 127 6628
spec 28240 142 28241
= 17 18728
* 1845 1797
= 184 28244
imp 28245 89
all 28246
imp 28247 89
imp 28248 1649
all 28249
all 28250
* 1797 720
s 28252
* 28253 5
s 28254
= 695 28255
imp 28256 89
all 28257
imp 28258 89
* 1 28255
+ 28260 127
= 17 28261
imp 28262 89
all 28263
imp 28264 89
imp 28265 89
imp 28259 28266
imp 28267 89
imp 28268 89
imp 28251 28269
imp 28270 89
imp 28271 89
imp 1134 28272
imp 28273 89
imp 28274 89
all 28275
imp 28276 89
imp 28277 89
all 28278
imp 28279 89
imp 12476 4341
imp 28281 89
imp 28282 89
all 28283
imp 28284 89
imp 984 12030
imp 12029 28286
imp 28287 89
imp 28285 28288
imp 28289 89
imp 28290 89
imp 4339 28291
imp 28292 89
imp 28293 89
imp 12465 28294
imp 28295 89
imp 28296 89
all 28297
imp 28298 89
imp 6866 28299
imp 28300 12498
imp 28301 89
imp 28302 89
imp 28280 28303
imp 28304 89
imp 28305 89
all 28306
imp 28307 89
imp 28308 89
all 28309
* 1808 1933
= 184 28311
imp 28312 89
all 28313
imp 28314 89
imp 28315 1649
all 28316
all 28317
* 1933 1361
s 28319
* 28320 5
s 28321
= 695 28322
imp 28323 89
all 28324
imp 28325 89
* 1 28322
+ 28327 127
= 17 28328
imp 28329 89
all 28330
imp 28331 89
imp 28332 89
imp 28326 28333
imp 28334 89
imp 28335 89
imp 28318 28336
imp 28337 89
imp 28338 89
imp 1134 28339
imp 28340 89
imp 28341 89
all 28342
imp 28343 89
imp 28344 89
all 28345
imp 28346 89
imp 28347 4364
imp 28348 89
imp 28349 89
all 28350
imp 28351 89
imp 28352 89
all 28353
imp 28354 89
spec 4381 1500 6628
spec 28355 394 28356
+ 17 142
= 127 28358
imp 12019 1789
imp 1972 8972
all 28361
all 28362
imp 28363 4539
imp 28364 89
imp 28365 89
imp 1134 28366
imp 28367 89
imp 28368 89
all 28369
imp 28370 89
imp 28371 89
all 28372
imp 28373 89
imp 28374 4341
imp 28375 89
imp 28376 89
all 28377
imp 28378 89
imp 28379 28288
imp 28380 89
imp 28381 89
imp 4559 28382
imp 28383 89
imp 28384 89
imp 28360 28385
imp 28386 89
imp 28387 89
all 28388
imp 28389 89
imp 6866 28390
imp 12046 2393
imp 28392 89
imp 28391 28393
imp 28394 89
imp 28395 89
imp 4550 28396
imp 28397 89
imp 28398 89
all 28399
imp 28400 89
imp 28347 22993
imp 28402 89
imp 28403 89
all 28404
imp 28405 89
imp 5620 23018
imp 28407 89
imp 28408 89
all 28409
imp 28410 89
imp 28411 24004
imp 28406 28412
* 1837 1845
= 184 28414
imp 28415 89
all 28416
imp 28417 89
imp 28418 1649
all 28419
all 28420
s 28244
* 28422 5
s 28423
= 695 28424
imp 28425 89
all 28426
imp 28427 89
* 1 28424
+ 28429 127
= 17 28430
imp 28431 89
all 28432
imp 28433 89
imp 28434 89
imp 28428 28435
imp 28436 89
imp 28437 89
imp 28421 28438
imp 28439 89
imp 28440 89
imp 1134 28441
imp 28442 89
imp 28443 89
all 28444
imp 28445 89
imp 28446 89
all 28447
imp 28448 89
imp 28449 5750
imp 28450 89
imp 28451 89
all 28452
imp 28453 89
imp 23775 5792
imp 28455 89
imp 28456 89
all 28457
imp 28458 89
imp 28459 23782
imp 28454 28460
all 28461
* 1799 720
= 184 28463
imp 28464 89
all 28465
imp 28466 89
imp 28467 1649
all 28468
all 28469
* 1808 542
s 28471
* 28472 5
s 28473
= 695 28474
imp 28475 89
all 28476
imp 28477 89
* 1 28474
+ 28479 127
= 17 28480
imp 28481 89
all 28482
imp 28483 89
imp 28484 89
imp 28478 28485
imp 28486 89
imp 28487 89
imp 28470 28488
imp 28489 89
imp 28490 89
imp 1134 28491
imp 28492 89
imp 28493 89
all 28494
imp 28495 89
imp 28496 89
all 28497
imp 28498 89
imp 12819 2393
imp 2206 11119
all 28501
all 28502
imp 28503 2496
imp 28504 89
imp 28505 89
imp 1134 28506
imp 28507 89
imp 28508 89
all 28509
imp 28510 89
imp 28511 89
all 28512
imp 28513 89
imp 28514 4341
imp 28515 89
imp 28516 89
all 28517
imp 28518 89
imp 984 12845
imp 12366 28520
imp 28521 89
imp 28519 28522
imp 28523 89
imp 28524 89
imp 4463 28525
imp 28526 89
imp 28527 89
imp 28500 28528
imp 28529 89
imp 28530 89
all 28531
imp 28532 89
imp 12814 28533
imp 12861 2349
imp 28535 89
imp 28534 28536
imp 28537 89
imp 28538 89
imp 28499 28539
imp 28540 89
imp 28541 89
all 28542
imp 28543 89
imp 12834 4341
imp 28545 89
imp 28546 89
all 28547
imp 28548 89
imp 28549 28522
imp 28550 89
imp 28551 89
imp 4339 28552
imp 28553 89
imp 28554 89
imp 12820 28555
imp 28556 89
imp 28557 89
all 28558
imp 28559 89
imp 12814 28560
imp 28561 12863
imp 28562 89
imp 28563 89
imp 1900 28564
imp 28565 89
imp 28566 89
all 28567
imp 28568 89
imp 28569 5313
imp 28544 28570
all 28571
all 28572
spec 5319 542 6628
mp 3722 28574 6628
spec 28573 142 28575
spec 28462 1 28576
spec 28413 17 28577
mp 28308 28578 6628
mp 28401 28579 6628
+ 28244 549
= 184 28581
imp 28582 89
all 28583
imp 28584 89
imp 28585 1649
all 28586
all 28587
+ 28252 394
s 28589
* 28590 5
s 28591
= 695 28592
imp 28593 89
all 28594
imp 28595 89
* 1 28592
+ 28597 127
= 17 28598
imp 28599 89
all 28600
imp 28601 89
imp 28602 89
imp 28596 28603
imp 28604 89
imp 28605 89
imp 28588 28606
imp 28607 89
imp 28608 89
imp 1134 28609
imp 28610 89
imp 28611 89
all 28612
imp 28613 89
imp 28614 89
all 28615
imp 28616 89
imp 12019 3723
imp 12284 5609
imp 28619 89
imp 28620 89
imp 1134 28621
imp 28622 89
imp 28623 89
all 28624
imp 28625 89
imp 28626 89
all 28627
imp 28628 89
imp 28629 4341
imp 28630 89
imp 28631 89
all 28632
imp 28633 89
imp 28634 28288
imp 28635 89
imp 28636 89
imp 20055 28637
imp 28638 89
imp 28639 89
imp 28618 28640
imp 28641 89
imp 28642 89
all 28643
imp 28644 89
imp 6866 28645
imp 12046 1789
imp 28647 89
imp 28646 28648
imp 28649 89
imp 28650 89
imp 28617 28651
imp 28652 89
imp 28653 89
all 28654
imp 28655 89
+ 28311 720
= 184 28657
imp 28658 89
all 28659
imp 28660 89
imp 28661 1649
all 28662
all 28663
+ 28319 542
s 28665
* 28666 5
s 28667
= 695 28668
imp 28669 89
all 28670
imp 28671 89
* 1 28668
+ 28673 127
= 17 28674
imp 28675 89
all 28676
imp 28677 89
imp 28678 89
imp 28672 28679
imp 28680 89
imp 28681 89
imp 28664 28682
imp 28683 89
imp 28684 89
imp 1134 28685
imp 28686 89
imp 28687 89
all 28688
imp 28689 89
imp 28690 89
all 28691
imp 28692 89
imp 12534 5489
imp 12331 10551
imp 28695 89
imp 28696 89
imp 1134 28697
imp 28698 89
imp 28699 89
all 28700
imp 28701 89
imp 28702 89
all 28703
imp 28704 89
imp 28705 4341
imp 28706 89
imp 28707 89
all 28708
imp 28709 89
imp 28710 22951
imp 28711 89
imp 28712 89
imp 21240 28713
imp 28714 89
imp 28715 89
imp 28694 28716
imp 28717 89
imp 28718 89
all 28719
imp 28720 89
imp 12529 28721
imp 12575 3723
imp 28723 89
imp 28722 28724
imp 28725 89
imp 28726 89
imp 28693 28727
imp 28728 89
imp 28729 89
all 28730
imp 28731 89
imp 28347 23018
imp 28733 89
imp 28734 89
all 28735
imp 28736 89
imp 28737 10054
imp 28732 28738
+ 28414 1361
= 184 28740
imp 28741 89
all 28742
imp 28743 89
imp 28744 1649
all 28745
all 28746
s 28581
* 28748 5
s 28749
= 695 28750
imp 28751 89
all 28752
imp 28753 89
* 1 28750
+ 28755 127
= 17 28756
imp 28757 89
all 28758
imp 28759 89
imp 28760 89
imp 28754 28761
imp 28762 89
imp 28763 89
imp 28747 28764
imp 28765 89
imp 28766 89
imp 1134 28767
imp 28768 89
imp 28769 89
all 28770
imp 28771 89
imp 28772 89
all 28773
imp 28774 89
imp 28775 5750
imp 28776 89
imp 28777 89
all 28778
imp 28779 89
imp 28449 5792
imp 28781 89
imp 28782 89
all 28783
imp 28784 89
imp 28785 119
imp 28780 28786
all 28787
* 1799 1808
+ 28789 720
= 184 28790
imp 28791 89
all 28792
imp 28793 89
imp 28794 1649
all 28795
all 28796
+ 28311 542
s 28798
* 28799 5
s 28800
= 695 28801
imp 28802 89
all 28803
imp 28804 89
* 1 28801
+ 28806 127
= 17 28807
imp 28808 89
all 28809
imp 28810 89
imp 28811 89
imp 28805 28812
imp 28813 89
imp 28814 89
imp 28797 28815
imp 28816 89
imp 28817 89
imp 1134 28818
imp 28819 89
imp 28820 89
all 28821
imp 28822 89
imp 28823 89
all 28824
imp 28825 89
imp 28826 28539
imp 28827 89
imp 28828 89
all 28829
imp 28830 89
= 184 28789
imp 28832 89
all 28833
imp 28834 89
imp 28835 1649
all 28836
all 28837
s 28311
* 28839 5
s 28840
= 695 28841
imp 28842 89
all 28843
imp 28844 89
* 1 28841
+ 28846 127
= 17 28847
imp 28848 89
all 28849
imp 28850 89
imp 28851 89
imp 28845 28852
imp 28853 89
imp 28854 89
imp 28838 28855
imp 28856 89
imp 28857 89
imp 1134 28858
imp 28859 89
imp 28860 89
all 28861
imp 28862 89
imp 28863 89
all 28864
imp 28865 89
imp 28866 28564
imp 28867 89
imp 28868 89
all 28869
imp 28870 89
imp 28871 119
imp 28831 28872
all 28873
all 28874
imp 5494 28875
* 5642 1361
+ 28877 720
= 184 28878
imp 28879 89
all 28880
imp 28881 89
imp 28882 1649
all 28883
all 28884
* 1837 549
+ 28886 542
s 28887
* 28888 5
s 28889
= 695 28890
imp 28891 89
all 28892
imp 28893 89
* 1 28890
+ 28895 127
= 17 28896
imp 28897 89
all 28898
imp 28899 89
imp 28900 89
imp 28894 28901
imp 28902 89
imp 28903 89
imp 28885 28904
imp 28905 89
imp 28906 89
imp 1134 28907
imp 28908 89
imp 28909 89
all 28910
imp 28911 89
imp 28912 89
all 28913
imp 28914 89
imp 13012 2393
imp 2206 13030
all 28917
all 28918
imp 28919 2496
imp 28920 89
imp 28921 89
imp 1134 28922
imp 28923 89
imp 28924 89
all 28925
imp 28926 89
imp 28927 89
all 28928
imp 28929 89
imp 28930 4341
imp 28931 89
imp 28932 89
all 28933
imp 28934 89
imp 984 13059
imp 13053 28936
imp 28937 89
imp 28935 28938
imp 28939 89
imp 28940 89
imp 4463 28941
imp 28942 89
imp 28943 89
imp 28916 28944
imp 28945 89
imp 28946 89
all 28947
imp 28948 89
imp 13007 28949
imp 13075 2349
imp 28951 89
imp 28950 28952
imp 28953 89
imp 28954 89
imp 28915 28955
imp 28956 89
imp 28957 89
all 28958
imp 28959 89
= 184 28877
imp 28961 89
all 28962
imp 28963 89
imp 28964 1649
all 28965
all 28966
s 28886
* 28968 5
s 28969
= 695 28970
imp 28971 89
all 28972
imp 28973 89
* 1 28970
+ 28975 127
= 17 28976
imp 28977 89
all 28978
imp 28979 89
imp 28980 89
imp 28974 28981
imp 28982 89
imp 28983 89
imp 28967 28984
imp 28985 89
imp 28986 89
imp 1134 28987
imp 28988 89
imp 28989 89
all 28990
imp 28991 89
imp 28992 89
all 28993
imp 28994 89
imp 13044 4341
imp 28996 89
imp 28997 89
all 28998
imp 28999 89
imp 29000 28938
imp 29001 89
imp 29002 89
imp 4339 29003
imp 29004 89
imp 29005 89
imp 13013 29006
imp 29007 89
imp 29008 89
all 29009
imp 29010 89
imp 13007 29011
imp 29012 13077
imp 29013 89
imp 29014 89
imp 28995 29015
imp 29016 89
imp 29017 89
all 29018
imp 29019 89
imp 29020 119
imp 28960 29021
all 29022
all 29023
imp 26350 29024
all 29025
spec 4871 542 6628
spec 29026 142 29027
spec 28876 5 29028
+ 3769 17
= 29030 542
imp 29031 89
all 29032
imp 29033 89
imp 29034 89
imp 1244 29035
= 5 394
imp 5489 29037
imp 29036 89
imp 5488 29039
imp 29040 89
imp 29038 29041
mp 29040 6628 6628
intro 29043
intro 29044
mp 29042 6628 29045
intro 29046
dne 29047
mp 5488 29048 15661
mp 1244 6628 6628
intro 29050
intro 29051
mp 29036 29049 29052
intro 29053
dne 29054
mp 1244 29029 29055
spec 28788 127 29056
spec 28739 1 29057
imp 1677 28727
imp 29059 89
imp 29060 89
all 29061
imp 29062 89
= 1 27390
imp 29042 89
imp 5489 1789
= 27385 542
imp 29067 89
imp 5494 29068
imp 29069 89
imp 29070 89
all 29071
imp 29072 89
imp 5488 29073
imp 29074 89
imp 29066 29075
imp 29076 89
imp 10618 3723
* 720 542
+ 29079 1
= 29080 549
imp 29081 89
imp 26350 29082
imp 29083 89
imp 29084 89
all 29085
imp 29086 89
imp 10625 29087
imp 29088 89
imp 29078 29089
imp 29090 89
imp 10618 3995
+ 5855 5
= 29093 549
imp 29094 89
all 29095
imp 29096 89
imp 29097 89
imp 5494 29098
imp 29099 89
imp 10625 29100
imp 29101 89
imp 29092 29102
imp 29103 89
imp 29104 29067
imp 29091 29105
imp 13081 3716
+ 9219 5
= 29108 720
imp 29109 89
all 29110
imp 29111 89
imp 29112 89
imp 26350 29113
imp 29114 89
imp 17722 29115
imp 29116 89
imp 29107 29117
imp 29118 89
imp 29119 26618
imp 26644 29120
all 29121
imp 2349 6860
= 3300 1361
imp 29124 89
all 29125
imp 29126 89
imp 29127 89
imp 453 29128
imp 29129 89
imp 523 29130
imp 29131 89
imp 29123 29132
imp 29133 89
= 3285 720
imp 29134 29135
imp 26669 29136
all 29137
all 29138
spec 3547 394 6628
spec 29139 542 29140
spec 29122 142 29141
spec 29106 5 29142
mp 29077 29143 6628
mp 29065 29144 6628
refl 27376
law 29146
subst 29064 27376 394 29145 29147
subst 29063 394 27376 29148 6628
mp 28656 29058 29149
mp 28308 29150 6628
subst 10054 1 28358 28580 29151
mp 28359 6628 29152
intro 29153
gen 29154
mp 28310 28357 29155
intro 29156
dne 29157
mp 28243 6628 29158
intro 29159
gen 29160
mp 28225 28242 29161
intro 29162
dne 29163
intro 29164
intro 29165
gen 29166
gen 29167
intro 29168
intro 29169
gen 29170
gen 29171
gen 29172
mp 5352 28210 29173
intro 29174
* 1361 1976
= 184 29176
imp 29177 89
all 29178
imp 29179 89
imp 29180 1649
all 29181
all 29182
* 549 1189
s 29184
* 29185 5
s 29186
= 695 29187
imp 29188 89
all 29189
imp 29190 89
* 1 29187
+ 29192 127
= 17 29193
imp 29194 89
all 29195
imp 29196 89
imp 29197 89
imp 29191 29198
imp 29199 89
imp 29200 89
imp 29183 29201
imp 29202 89
imp 29203 89
imp 1134 29204
imp 29205 89
imp 29206 89
all 29207
imp 29208 89
imp 29209 89
all 29210
imp 29211 89
imp 29212 4661
imp 29213 89
imp 29214 89
all 29215
imp 29216 89
imp 10383 1649
all 29218
all 29219
imp 29220 11062
imp 29221 89
imp 29222 89
imp 1134 29223
imp 29224 89
imp 29225 89
all 29226
imp 29227 89
imp 29228 89
all 29229
imp 29230 89
imp 29231 5307
imp 29232 89
imp 29233 89
all 29234
imp 29235 89
+ 1 183
= 5 29237
imp 29236 29238
imp 29217 29239
all 29240
all 29241
imp 5317 29242
all 29243
* 720 0
= 184 29245
imp 29246 89
all 29247
imp 29248 89
imp 29249 1649
all 29250
all 29251
* 542 0
s 29253
* 29254 5
s 29255
= 695 29256
imp 29257 89
all 29258
imp 29259 89
* 1 29256
+ 29261 127
= 17 29262
imp 29263 89
all 29264
imp 29265 89
imp 29266 89
imp 29260 29267
imp 29268 89
imp 29269 89
imp 29252 29270
imp 29271 89
imp 29272 89
imp 1134 29273
imp 29274 89
imp 29275 89
all 29276
imp 29277 89
imp 29278 89
all 29279
imp 29280 89
imp 29281 4488
imp 29282 89
imp 29283 89
all 29284
imp 29285 89
imp 1725 4515
imp 29287 89
imp 29288 89
all 29289
imp 29290 89
= 5 9866
imp 29291 29292
imp 29286 29293
all 29294
all 29295
ind 5317
= 1 9868
refl 9866
law 29299
subst 29298 9866 1 9872 29300
imp 1725 4488
imp 29302 89
imp 29303 89
all 29304
imp 29305 89
imp 1725 4599
imp 29307 89
imp 29308 89
all 29309
imp 29310 89
imp 1725 5307
imp 29312 89
imp 29313 89
all 29314
imp 29315 89
imp 29316 3524
imp 29311 29317
imp 1725 4799
imp 29319 89
imp 29320 89
all 29321
imp 29322 89
imp 1725 4859
imp 29324 89
imp 29325 89
all 29326
imp 29327 89
imp 29328 119
imp 29323 29329
all 29330
imp 29291 119
imp 29306 29332
all 29333
all 29334
spec 4525 0 6628
spec 29335 17 29336
spec 29331 5 29337
spec 29318 1 29338
imp 1677 4599
imp 29340 89
imp 29341 89
all 29342
imp 29343 89
* 17 0
mul0 17
law 29346
subst 29344 29345 0 29347 6628
mp 29306 29339 29348
mp 29291 29349 6628
subst 3524 1 9866 29301 29350
intro 29351
intro 29352
gen 29353
gen 29354
mp 29296 29297 29355
imp 4864 89
all 29357
* 1933 1797
= 184 29359
imp 29360 89
all 29361
imp 29362 89
imp 29363 1649
all 29364
all 29365
s 5229
* 29367 5
s 29368
= 695 29369
imp 29370 89
all 29371
imp 29372 89
* 1 29369
+ 29374 127
= 17 29375
imp 29376 89
all 29377
imp 29378 89
imp 29379 89
imp 29373 29380
imp 29381 89
imp 29382 89
imp 29366 29383
imp 29384 89
imp 29385 89
imp 1134 29386
imp 29387 89
imp 29388 89
all 29389
imp 29390 89
imp 29391 89
all 29392
imp 29393 89
imp 29394 4364
imp 29395 89
imp 29396 89
all 29397
imp 29398 89
imp 29399 89
all 29400
imp 29401 89
spec 4381 378 6628
spec 29402 127 29403
+ 5 313
= 17 29405
imp 5971 4341
imp 29407 89
imp 29408 89
all 29409
imp 29410 89
imp 984 5860
imp 5854 29412
imp 29413 89
imp 29411 29414
imp 29415 89
imp 29416 89
imp 4339 29417
imp 29418 89
imp 29419 89
imp 5957 29420
imp 29421 89
imp 29422 89
all 29423
imp 29424 89
imp 3722 29425
imp 29426 5993
imp 29427 89
imp 29428 89
imp 4550 29429
imp 29430 89
imp 29431 89
all 29432
imp 29433 89
imp 29434 89
all 29435
imp 5620 4364
imp 29437 89
imp 29438 89
all 29439
imp 29440 89
imp 29441 89
all 29442
imp 29443 89
spec 4381 127 6628
spec 29444 142 29445
+ 17 591
= 127 29447
= 1189 0
imp 29449 983
= 64 1783
imp 29451 89
imp 5845 29452
imp 29453 89
imp 29454 89
all 29455
imp 29456 89
imp 29449 89
imp 29458 5860
imp 5854 29459
imp 29460 89
imp 29457 29461
imp 29462 89
imp 29463 89
imp 29450 29464
imp 29465 89
imp 29466 89
imp 5831 29467
imp 29468 89
imp 29469 89
all 29470
imp 29471 89
imp 3722 29472
imp 29473 5878
imp 29474 89
imp 29475 89
all 29476
= 1783 0
imp 29478 983
= 64 1976
imp 29480 89
imp 1290 29481
imp 29482 89
imp 29483 89
all 29484
imp 29485 89
imp 29478 89
imp 29487 2407
imp 2405 29488
imp 29489 89
imp 29486 29490
imp 29491 89
imp 29492 89
imp 29479 29493
imp 29494 89
imp 29495 89
imp 2392 29496
imp 29497 89
imp 29498 89
all 29499
imp 29500 89
imp 1049 29501
imp 29502 2425
imp 29503 89
imp 29504 89
all 29505
imp 29506 89
spec 2431 591 6628
spec 29507 394 29508
+ 127 593
= 142 29510
+ 25 51
+ 13 51
+ 142 1189
= 29513 29514
+ 5 394
imp 14382 4341
imp 29517 89
imp 29518 89
all 29519
imp 29520 89
imp 29521 28288
imp 29522 89
imp 29523 89
imp 4463 29524
imp 29525 89
imp 29526 89
imp 15273 29527
imp 29528 89
imp 29529 89
all 29530
imp 29531 89
imp 6866 29532
imp 29533 15292
imp 29534 89
imp 29535 89
imp 5620 29536
imp 29537 89
imp 29538 89
all 29539
imp 29540 89
* 1845 1933
= 184 29542
imp 29543 89
all 29544
imp 29545 89
imp 29546 1649
all 29547
all 29548
s 4738
* 29550 5
s 29551
= 695 29552
imp 29553 89
all 29554
imp 29555 89
* 1 29552
+ 29557 127
= 17 29558
imp 29559 89
all 29560
imp 29561 89
imp 29562 89
imp 29556 29563
imp 29564 89
imp 29565 89
imp 29549 29566
imp 29567 89
imp 29568 89
imp 1134 29569
imp 29570 89
imp 29571 89
all 29572
imp 29573 89
imp 29574 89
all 29575
imp 29576 89
imp 29577 28396
imp 29578 89
imp 29579 89
all 29580
imp 29581 89
* 1808 1845
= 184 29583
imp 29584 89
all 29585
imp 29586 89
imp 29587 1649
all 29588
all 29589
s 29359
* 29591 5
s 29592
= 695 29593
imp 29594 89
all 29595
imp 29596 89
* 1 29593
+ 29598 127
= 17 29599
imp 29600 89
all 29601
imp 29602 89
imp 29603 89
imp 29597 29604
imp 29605 89
imp 29606 89
imp 29590 29607
imp 29608 89
imp 29609 89
imp 1134 29610
imp 29611 89
imp 29612 89
all 29613
imp 29614 89
imp 29615 89
all 29616
imp 29617 89
imp 12534 3723
imp 1937 10582
all 29620
all 29621
imp 29622 5609
imp 29623 89
imp 29624 89
imp 1134 29625
imp 29626 89
imp 29627 89
all 29628
imp 29629 89
imp 29630 89
all 29631
imp 29632 89
imp 29633 4341
imp 29634 89
imp 29635 89
all 29636
imp 29637 89
imp 29638 22951
imp 29639 89
imp 29640 89
imp 20055 29641
imp 29642 89
imp 29643 89
imp 29619 29644
imp 29645 89
imp 29646 89
all 29647
imp 29648 89
imp 12529 29649
imp 12575 1789
imp 29651 89
imp 29650 29652
imp 29653 89
imp 29654 89
imp 29618 29655
imp 29656 89
imp 29657 89
all 29658
imp 29659 89
imp 23775 23018
imp 29661 89
imp 29662 89
all 29663
imp 29664 89
= 127 23781
imp 29665 29666
imp 29660 29667
* 1837 1808
= 184 29669
imp 29670 89
all 29671
imp 29672 89
imp 29673 1649
all 29674
all 29675
s 29542
* 29677 5
s 29678
= 695 29679
imp 29680 89
all 29681
imp 29682 89
* 1 29679
+ 29684 127
= 17 29685
imp 29686 89
all 29687
imp 29688 89
imp 29689 89
imp 29683 29690
imp 29691 89
imp 29692 89
imp 29676 29693
imp 29694 89
imp 29695 89
imp 1134 29696
imp 29697 89
imp 29698 89
all 29699
imp 29700 89
imp 29701 89
all 29702
imp 29703 89
imp 29704 5750
imp 29705 89
imp 29706 89
all 29707
imp 29708 89
imp 19608 5792
imp 29710 89
imp 29711 89
all 29712
imp 29713 89
imp 29714 25495
imp 29709 29715
all 29716
spec 29717 17 6628
spec 29668 5 29718
mp 29582 29719 6628
mp 29541 29720 6628
subst 2762 17 29516 29721 8838
+ 17 542
+ 29723 5
+ 29724 51
+ 1 1189
= 29725 29726
= 695 3140
imp 29728 89
all 29729
imp 29730 89
+ 3145 127
= 17 29732
imp 29733 89
all 29734
imp 29735 89
imp 29736 89
imp 29731 29737
imp 29738 89
imp 29739 89
imp 3137 29740
imp 29741 89
imp 29742 89
imp 1134 29743
imp 29744 89
imp 29745 89
all 29746
imp 29747 89
imp 29748 89
all 29749
imp 29750 89
imp 29751 28651
imp 29752 89
imp 29753 89
all 29754
imp 29755 89
imp 23775 22968
imp 29757 89
imp 29758 89
all 29759
imp 29760 89
= 695 2988
imp 29762 89
all 29763
imp 29764 89
+ 2993 127
= 17 29766
imp 29767 89
all 29768
imp 29769 89
imp 29770 89
imp 29765 29771
imp 29772 89
imp 29773 89
imp 2985 29774
imp 29775 89
imp 29776 89
imp 1134 29777
imp 29778 89
imp 29779 89
all 29780
imp 29781 89
imp 29782 89
all 29783
imp 29784 89
imp 29785 28727
imp 29786 89
imp 29787 89
all 29788
imp 29789 89
imp 9000 29481
imp 29791 89
imp 29792 89
all 29793
imp 29794 89
imp 29487 12030
imp 12029 29796
imp 29797 89
imp 29795 29798
imp 29799 89
imp 29800 89
imp 29479 29801
imp 29802 89
imp 29803 89
imp 12020 29804
imp 29805 89
imp 29806 89
all 29807
imp 29808 89
imp 6866 29809
imp 29810 12048
imp 29811 89
= 142 25
imp 29812 29813
imp 29790 29814
imp 29761 29815
imp 19608 23452
imp 29817 89
imp 29818 89
all 29819
imp 29820 89
imp 3052 10753
imp 29822 89
imp 29823 89
imp 1134 29824
imp 29825 89
imp 29826 89
all 29827
imp 29828 89
imp 29829 89
all 29830
imp 29831 89
imp 29832 5750
imp 29833 89
imp 29834 89
all 29835
imp 29836 89
= 1976 0
imp 29838 983
= 64 1941
imp 29840 89
imp 12356 29841
imp 29842 89
imp 29843 89
all 29844
imp 29845 89
imp 29838 89
imp 29847 12559
imp 5624 29848
imp 29849 89
imp 29846 29850
imp 29851 89
imp 29852 89
imp 29839 29853
imp 29854 89
imp 29855 89
imp 12580 29856
imp 29857 89
imp 29858 89
all 29859
imp 29860 89
imp 12529 29861
imp 29862 12602
imp 29863 89
= 5 128
imp 29864 29865
imp 29837 29866
imp 29821 29867
all 29868
imp 12819 1789
imp 15536 4539
imp 29871 89
imp 29872 89
imp 1134 29873
imp 29874 89
imp 29875 89
all 29876
imp 29877 89
imp 29878 89
all 29879
imp 29880 89
imp 29881 4341
imp 29882 89
imp 29883 89
all 29884
imp 29885 89
imp 29886 28522
imp 29887 89
imp 29888 89
imp 4559 29889
imp 29890 89
imp 29891 89
imp 29870 29892
imp 29893 89
imp 29894 89
all 29895
imp 29896 89
imp 12814 29897
imp 12861 2393
imp 29899 89
imp 29898 29900
imp 29901 89
imp 29902 89
imp 21321 29903
imp 29904 89
imp 29905 89
all 29906
imp 29907 89
imp 18023 10805
imp 29909 89
imp 29910 89
imp 1134 29911
imp 29912 89
imp 29913 89
all 29914
imp 29915 89
imp 29916 89
all 29917
imp 29918 89
imp 29919 28539
imp 29920 89
imp 29921 89
all 29922
imp 29923 89
= 1941 0
imp 29925 983
= 64 2070
imp 29927 89
imp 12388 29928
imp 29929 89
imp 29930 89
all 29931
imp 29932 89
imp 29925 89
imp 29934 5687
imp 5681 29935
imp 29936 89
imp 29933 29937
imp 29938 89
imp 29939 89
imp 29926 29940
imp 29941 89
imp 29942 89
imp 12687 29943
imp 29944 89
imp 29945 89
all 29946
imp 29947 89
imp 5635 29948
imp 29949 12712
imp 29950 89
imp 29951 4694
imp 29924 29952
imp 29908 29953
all 29954
all 29955
imp 21490 4599
imp 29957 89
imp 29958 89
all 29959
imp 29960 89
= 695 18117
imp 29962 89
all 29963
imp 29964 89
+ 18122 127
= 17 29966
imp 29967 89
all 29968
imp 29969 89
imp 29970 89
imp 29965 29971
imp 29972 89
imp 29973 89
imp 18114 29974
imp 29975 89
imp 29976 89
imp 1134 29977
imp 29978 89
imp 29979 89
all 29980
imp 29981 89
imp 29982 89
all 29983
imp 29984 89
imp 29985 4661
imp 29986 89
imp 29987 89
all 29988
imp 29989 89
= 2070 0
imp 29991 983
= 64 2892
imp 29993 89
imp 2472 29994
imp 29995 89
imp 29996 89
all 29997
imp 29998 89
imp 29991 89
imp 30000 2480
imp 1611 30001
imp 30002 89
imp 29999 30003
imp 30004 89
imp 30005 89
imp 29992 30006
imp 30007 89
imp 30008 89
imp 4094 30009
imp 30010 89
imp 30011 89
all 30012
imp 30013 89
imp 4132 30014
imp 30015 4136
imp 30016 89
imp 30017 4694
imp 29990 30018
imp 29961 30019
all 30020
all 30021
all 30022
spec 4701 394 6628
spec 30023 542 30024
spec 29956 5 30025
spec 29869 127 30026
spec 29816 1 30027
mp 29541 30028 6628
mp 29756 30029 6628
mp 29475 30030 6628
subst 4126 127 8 30031 10128
= 29725 1
+ 1 29516
+ 51 30034
+ 8 593
+ 18 1189
= 1 30037
= 30037 1
+ 13 26102
+ 51 542
+ 15809 30041
= 30042 1
+ 51 29516
+ 1 30044
+ 5 246
= 30046 11837
spec 34 1 6628
spec 33 51 30048
spec 30047 29516 30049
+ 5 26102
+ 1 30051
+ 17 30041
+ 5 30053
= 30054 8
spec 25878 394 25879
refl 30052
law 30057
subst 30055 30051 30044 30056 30058
spec 24103 26102 24105
subst 30043 30052 30045 30059 30060
subst 30043 30045 30035 30050 30061
+ 13 593
+ 15809 1189
= 30064 24102
= 1791 23781
spec 15 394 6628
spec 30066 51 30067
+ 542 51
= 1 30069
= 30069 1
s 23093
= 30072 208
add0 394
law 30074
refl 12451
law 30076
subst 30073 12450 394 30075 30077
addS 394 0
law 30079
subst 30071 12451 593 30078 30080
refl 12438
law 30082
subst 30070 12438 593 30081 30083
subst 23218 12438 26102 30068 30084
refl 30063
law 30086
subst 30065 593 26102 30085 30087
= 30037 29726
refl 30036
law 30090
subst 30089 8 13 24117 30091
subst 30039 30063 30040 30088 30092
subst 30039 30040 30035 30062 30093
subst 30038 30036 30035 30094 30091
+ 30034 51
+ 5 29723
+ 30097 51
= 30098 1
+ 29516 51
+ 1 30100
+ 29723 51
+ 5 30102
= 30103 8
= 30102 1
+ 5 12438
+ 17 30069
= 30107 25
refl 30106
law 30109
subst 30108 12438 26102 30068 30110
+ 29723 1
+ 17 1791
= 30112 30113
spec 18782 394 18783
spec 30114 51 30115
subst 30105 30106 30051 30111 30116
subst 30105 30051 30044 30056 30117
refl 30101
law 30119
subst 30104 30100 30044 30118 30120
+ 30097 1
+ 5 30112
= 30122 30123
spec 22 29516 24104
spec 30124 51 30125
subst 30099 30101 30045 30121 30126
subst 30099 30045 30035 30050 30127
= 29725 5095
+ 29516 1
= 29724 1
+ 5 12440
spec 32 394 24066
+ 17 23147
= 30134 25
spec 30066 1 30067
refl 24081
law 30137
subst 30135 2528 12440 30136 30138
spec 30114 1 30115
subst 30131 24081 30132 30139 30140
subst 30131 30132 30034 30133 30141
+ 30130 51
refl 30143
law 30144
subst 30129 30130 30034 30142 30145
subst 30033 30096 30035 30128 30146
subst 30033 30035 30036 30095 30147
subst 29727 8 127 30032 30148
subst 29515 29516 17 29722 30149
* 1845 2892
= 184 30151
imp 30152 89
all 30153
imp 30154 89
imp 30155 1649
all 30156
all 30157
s 5105
* 30159 5
s 30160
= 695 30161
imp 30162 89
all 30163
imp 30164 89
* 1 30161
+ 30166 127
= 17 30167
imp 30168 89
all 30169
imp 30170 89
imp 30171 89
imp 30165 30172
imp 30173 89
imp 30174 89
imp 30158 30175
imp 30176 89
imp 30177 89
imp 1134 30178
imp 30179 89
imp 30180 89
all 30181
imp 30182 89
imp 30183 89
all 30184
imp 30185 89
imp 12019 5489
imp 2066 8972
all 30188
all 30189
imp 30190 10551
imp 30191 89
imp 30192 89
imp 1134 30193
imp 30194 89
imp 30195 89
all 30196
imp 30197 89
imp 30198 89
all 30199
imp 30200 89
imp 30201 4341
imp 30202 89
imp 30203 89
all 30204
imp 30205 89
imp 30206 28288
imp 30207 89
imp 30208 89
imp 21240 30209
imp 30210 89
imp 30211 89
imp 30187 30212
imp 30213 89
imp 30214 89
all 30215
imp 30216 89
imp 6866 30217
imp 12046 3723
imp 30219 89
imp 30218 30220
imp 30221 89
imp 30222 89
imp 30186 30223
imp 30224 89
imp 30225 89
all 30226
imp 30227 89
* 1808 1846
= 184 30229
imp 30230 89
all 30231
imp 30232 89
imp 30233 1649
all 30234
all 30235
* 1933 2070
s 30237
* 30238 5
s 30239
= 695 30240
imp 30241 89
all 30242
imp 30243 89
* 1 30240
+ 30245 127
= 17 30246
imp 30247 89
all 30248
imp 30249 89
imp 30250 89
imp 30244 30251
imp 30252 89
imp 30253 89
imp 30236 30254
imp 30255 89
imp 30256 89
imp 1134 30257
imp 30258 89
imp 30259 89
all 30260
imp 30261 89
imp 30262 89
all 30263
imp 30264 89
imp 12534 10618
imp 2888 10582
all 30267
all 30268
imp 30269 12308
imp 30270 89
imp 30271 89
imp 1134 30272
imp 30273 89
imp 30274 89
all 30275
imp 30276 89
imp 30277 89
all 30278
imp 30279 89
imp 30280 4341
imp 30281 89
imp 30282 89
all 30283
imp 30284 89
imp 30285 22951
imp 30286 89
imp 30287 89
imp 21410 30288
imp 30289 89
imp 30290 89
imp 30266 30291
imp 30292 89
imp 30293 89
all 30294
imp 30295 89
imp 12529 30296
imp 12575 5489
imp 30298 89
imp 30297 30299
imp 30300 89
imp 30301 89
imp 30265 30302
imp 30303 89
imp 30304 89
all 30305
imp 30306 89
+ 128 51
= 394 30308
imp 29812 30309
imp 29660 30310
imp 30307 30311
* 1837 1809
= 184 30313
imp 30314 89
all 30315
imp 30316 89
imp 30317 1649
all 30318
all 30319
s 30151
* 30321 5
s 30322
= 695 30323
imp 30324 89
all 30325
imp 30326 89
* 1 30323
+ 30328 127
= 17 30329
imp 30330 89
all 30331
imp 30332 89
imp 30333 89
imp 30327 30334
imp 30335 89
imp 30336 89
imp 30320 30337
imp 30338 89
imp 30339 89
imp 1134 30340
imp 30341 89
imp 30342 89
all 30343
imp 30344 89
imp 30345 89
all 30346
imp 30347 89
imp 5640 13081
imp 983 13081
imp 1841 5658
all 30351
all 30352
imp 30353 13473
imp 30354 89
imp 30355 89
imp 1134 30356
imp 30357 89
imp 30358 89
all 30359
imp 30360 89
imp 30361 89
all 30362
imp 30363 89
imp 30364 4341
imp 30365 89
imp 30366 89
all 30367
imp 30368 89
imp 30369 5690
imp 30370 89
imp 30371 89
imp 30350 30372
imp 30373 89
imp 30374 89
imp 30349 30375
imp 30376 89
imp 30377 89
all 30378
imp 30379 89
imp 5635 30380
imp 5703 10618
imp 30382 89
imp 30381 30383
imp 30384 89
imp 30385 89
imp 30348 30386
imp 30387 89
imp 30388 89
all 30389
imp 30390 89
= 542 5218
imp 29864 30392
imp 29709 30393
imp 30391 30394
all 30395
* 1799 8631
= 184 30397
imp 30398 89
all 30399
imp 30400 89
imp 30401 1649
all 30402
all 30403
s 30229
* 30405 5
s 30406
= 695 30407
imp 30408 89
all 30409
imp 30410 89
* 1 30407
+ 30412 127
= 17 30413
imp 30414 89
all 30415
imp 30416 89
imp 30417 89
imp 30411 30418
imp 30419 89
imp 30420 89
imp 30404 30421
imp 30422 89
imp 30423 89
imp 1134 30424
imp 30425 89
imp 30426 89
all 30427
imp 30428 89
imp 30429 89
all 30430
imp 30431 89
imp 30432 29903
imp 30433 89
imp 30434 89
all 30435
imp 30436 89
* 1799 1837
= 184 30438
imp 30439 89
all 30440
imp 30441 89
imp 30442 1649
all 30443
all 30444
s 29583
* 30446 5
s 30447
= 695 30448
imp 30449 89
all 30450
imp 30451 89
* 1 30448
+ 30453 127
= 17 30454
imp 30455 89
all 30456
imp 30457 89
imp 30458 89
imp 30452 30459
imp 30460 89
imp 30461 89
imp 30445 30462
imp 30463 89
imp 30464 89
imp 1134 30465
imp 30466 89
imp 30467 89
all 30468
imp 30469 89
imp 30470 89
all 30471
imp 30472 89
imp 30473 28539
imp 30474 89
imp 30475 89
all 30476
imp 30477 89
imp 29951 5219
imp 30478 30479
imp 30437 30480
all 30481
all 30482
* 5642 1941
= 184 30484
imp 30485 89
all 30486
imp 30487 89
imp 30488 1649
all 30489
all 30490
* 1837 1783
s 30492
* 30493 5
s 30494
= 695 30495
imp 30496 89
all 30497
imp 30498 89
* 1 30495
+ 30500 127
= 17 30501
imp 30502 89
all 30503
imp 30504 89
imp 30505 89
imp 30499 30506
imp 30507 89
imp 30508 89
imp 30491 30509
imp 30510 89
imp 30511 89
imp 1134 30512
imp 30513 89
imp 30514 89
all 30515
imp 30516 89
imp 30517 89
all 30518
imp 30519 89
imp 13012 1789
imp 13305 4539
imp 30522 89
imp 30523 89
imp 1134 30524
imp 30525 89
imp 30526 89
all 30527
imp 30528 89
imp 30529 89
all 30530
imp 30531 89
imp 30532 4341
imp 30533 89
imp 30534 89
all 30535
imp 30536 89
imp 30537 28938
imp 30538 89
imp 30539 89
imp 4559 30540
imp 30541 89
imp 30542 89
imp 30521 30543
imp 30544 89
imp 30545 89
all 30546
imp 30547 89
imp 13007 30548
imp 13075 2393
imp 30550 89
imp 30549 30551
imp 30552 89
imp 30553 89
imp 30520 30554
imp 30555 89
imp 30556 89
all 30557
imp 30558 89
imp 28995 28955
imp 30560 89
imp 30561 89
all 30562
imp 30563 89
imp 12878 5192
imp 30565 89
imp 30566 89
all 30567
imp 30568 89
imp 5198 12845
imp 12366 30570
imp 30571 89
imp 30569 30572
imp 30573 89
imp 30574 89
imp 5190 30575
imp 30576 89
imp 30577 89
imp 12866 30578
imp 30579 89
imp 30580 89
all 30581
imp 30582 89
imp 12814 30583
imp 30584 12902
imp 30585 89
imp 30586 5219
imp 30564 30587
imp 30559 30588
all 30589
all 30590
all 30591
imp 6866 30592
spec 5227 542 6628
spec 30593 394 30594
mp 3722 30595 6628
spec 30483 142 30596
spec 30396 17 30597
spec 30312 1 30598
mp 30228 30599 6628
mp 29582 30600 6628
mp 29475 30601 6628
subst 10474 29512 29510 30150 30602
mp 29511 6628 30603
intro 30604
gen 30605
mp 29477 29509 30606
intro 30607
dne 30608
mp 29448 6628 30609
intro 30610
gen 30611
mp 29436 29446 30612
intro 30613
dne 30614
mp 29406 6628 30615
intro 30616
gen 30617
mp 29358 29404 30618
intro 30619
dne 30620
intro 30621
intro 30622
gen 30623
gen 30624
intro 30625
gen 30626
mp 29244 29356 30627
intro 30628
gen 30629
mp 5320 29175 30630
intro 30631
= 394 208
imp 30633 89
all 30634
spec 367 142 6628
spec 7898 142 7903
mp 7896 30637 7905
mp 1611 30638 9198
mp 1598 30636 30639
+ 18 51
= 127 30641
+ 29542 549
= 184 30643
imp 30644 89
all 30645
imp 30646 89
imp 30647 1649
all 30648
all 30649
+ 4738 394
s 30651
* 30652 5
s 30653
= 695 30654
imp 30655 89
all 30656
imp 30657 89
* 1 30654
+ 30659 127
= 17 30660
imp 30661 89
all 30662
imp 30663 89
imp 30664 89
imp 30658 30665
imp 30666 89
imp 30667 89
imp 30650 30668
imp 30669 89
imp 30670 89
imp 1134 30671
imp 30672 89
imp 30673 89
all 30674
imp 30675 89
imp 30676 89
all 30677
imp 30678 89
imp 30679 28303
imp 30680 89
imp 30681 89
all 30682
imp 30683 89
imp 30684 89
all 30685
+ 29583 720
= 184 30687
imp 30688 89
all 30689
imp 30690 89
imp 30691 1649
all 30692
all 30693
+ 29359 542
s 30695
* 30696 5
s 30697
= 695 30698
imp 30699 89
all 30700
imp 30701 89
* 1 30698
+ 30703 127
= 17 30704
imp 30705 89
all 30706
imp 30707 89
imp 30708 89
imp 30702 30709
imp 30710 89
imp 30711 89
imp 30694 30712
imp 30713 89
imp 30714 89
imp 1134 30715
imp 30716 89
imp 30717 89
all 30718
imp 30719 89
imp 30720 89
all 30721
imp 30722 89
imp 30723 4364
imp 30724 89
imp 30725 89
all 30726
imp 30727 89
imp 30728 89
all 30729
imp 30730 89
+ 3825 1
spec 4381 30732 6628
spec 30731 394 30733
+ 3822 51
= 142 30735
= 5113 0
imp 30737 983
= 64 29176
imp 30739 89
imp 9000 30740
imp 30741 89
imp 30742 89
all 30743
imp 30744 89
imp 30737 89
imp 30746 12030
imp 12029 30747
imp 30748 89
imp 30745 30749
imp 30750 89
imp 30751 89
imp 30738 30752
imp 30753 89
imp 30754 89
imp 12020 30755
imp 30756 89
imp 30757 89
all 30758
imp 30759 89
imp 6866 30760
imp 30761 12048
imp 30762 89
imp 30763 89
all 30764
= 29176 0
imp 30766 983
= 64 5105
imp 30768 89
imp 1290 30769
imp 30770 89
imp 30771 89
all 30772
imp 30773 89
imp 30766 89
imp 30775 2407
imp 2405 30776
imp 30777 89
imp 30774 30778
imp 30779 89
imp 30780 89
imp 30767 30781
imp 30782 89
imp 30783 89
imp 2392 30784
imp 30785 89
imp 30786 89
all 30787
imp 30788 89
imp 1049 30789
imp 30790 2425
imp 30791 89
imp 30792 89
all 30793
imp 30794 89
* 542 593
spec 2431 30796 6628
spec 30795 542 30797
+ 2293 51
= 394 30799
+ 3081 51
= 13 30801
imp 29618 28727
imp 30803 89
imp 30804 89
all 30805
imp 30806 89
imp 30723 22993
imp 30808 89
imp 30809 89
all 30810
imp 30811 89
+ 29669 1361
= 184 30813
imp 30814 89
all 30815
imp 30816 89
imp 30817 1649
all 30818
all 30819
s 30643
* 30821 5
s 30822
= 695 30823
imp 30824 89
all 30825
imp 30826 89
* 1 30823
+ 30828 127
= 17 30829
imp 30830 89
all 30831
imp 30832 89
imp 30833 89
imp 30827 30834
imp 30835 89
imp 30836 89
imp 30820 30837
imp 30838 89
imp 30839 89
imp 1134 30840
imp 30841 89
imp 30842 89
all 30843
imp 30844 89
imp 30845 89
all 30846
imp 30847 89
imp 30848 5708
imp 30849 89
imp 30850 89
all 30851
imp 30852 89
imp 29704 5792
imp 30854 89
imp 30855 89
all 30856
imp 30857 89
imp 30858 3524
imp 30853 30859
+ 30438 1797
= 184 30861
imp 30862 89
all 30863
imp 30864 89
imp 30865 1649
all 30866
all 30867
s 30687
* 30869 5
s 30870
= 695 30871
imp 30872 89
all 30873
imp 30874 89
* 1 30871
+ 30876 127
= 17 30877
imp 30878 89
all 30879
imp 30880 89
imp 30881 89
imp 30875 30882
imp 30883 89
imp 30884 89
imp 30868 30885
imp 30886 89
imp 30887 89
imp 1134 30888
imp 30889 89
imp 30890 89
all 30891
imp 30892 89
imp 30893 89
all 30894
imp 30895 89
imp 30896 28539
imp 30897 89
imp 30898 89
all 30899
imp 30900 89
imp 30473 28564
imp 30902 89
imp 30903 89
all 30904
imp 30905 89
imp 30906 119
imp 30901 30907
all 30908
= 695 720
imp 30910 89
all 30911
imp 30912 89
* 5642 1799
+ 30914 720
= 184 30915
imp 30916 89
all 30917
imp 30918 89
imp 30919 1649
all 30920
all 30921
+ 29669 542
s 30923
* 30924 5
s 30925
= 695 30926
imp 30927 89
all 30928
imp 30929 89
* 1 30926
+ 30931 127
= 17 30932
imp 30933 89
all 30934
imp 30935 89
imp 30936 89
imp 30930 30937
imp 30938 89
imp 30939 89
imp 30922 30940
imp 30941 89
imp 30942 89
imp 1134 30943
imp 30944 89
imp 30945 89
all 30946
imp 30947 89
imp 30948 89
all 30949
imp 30950 89
imp 30951 28955
imp 30952 89
imp 30953 89
all 30954
imp 30955 89
= 184 30914
imp 30957 89
all 30958
imp 30959 89
imp 30960 1649
all 30961
all 30962
s 29669
* 30964 5
s 30965
= 695 30966
imp 30967 89
all 30968
imp 30969 89
* 1 30966
+ 30971 127
= 17 30972
imp 30973 89
all 30974
imp 30975 89
imp 30976 89
imp 30970 30977
imp 30978 89
imp 30979 89
imp 30963 30980
imp 30981 89
imp 30982 89
imp 1134 30983
imp 30984 89
imp 30985 89
all 30986
imp 30987 89
imp 30988 89
all 30989
imp 30990 89
imp 30991 29015
imp 30992 89
imp 30993 89
all 30994
imp 30995 89
imp 30996 119
imp 30956 30997
all 30998
all 30999
imp 26350 31000
* 8695 1361
+ 31002 720
= 184 31003
imp 31004 89
all 31005
imp 31006 89
imp 31007 1649
all 31008
all 31009
* 1799 549
+ 31011 542
s 31012
* 31013 5
s 31014
= 695 31015
imp 31016 89
all 31017
imp 31018 89
* 1 31015
+ 31020 127
= 17 31021
imp 31022 89
all 31023
imp 31024 89
imp 31025 89
imp 31019 31026
imp 31027 89
imp 31028 89
imp 31010 31029
imp 31030 89
imp 31031 89
imp 1134 31032
imp 31033 89
imp 31034 89
all 31035
imp 31036 89
imp 31037 89
all 31038
imp 31039 89
imp 16159 4341
imp 31041 89
imp 31042 89
all 31043
imp 31044 89
imp 984 13229
imp 13223 31046
imp 31047 89
imp 31045 31048
imp 31049 89
imp 31050 89
imp 4463 31051
imp 31052 89
imp 31053 89
imp 16145 31054
imp 31055 89
imp 31056 89
all 31057
imp 31058 89
imp 13177 31059
imp 31060 16181
imp 31061 89
imp 31062 89
imp 31040 31063
imp 31064 89
imp 31065 89
all 31066
imp 31067 89
= 184 31002
imp 31069 89
all 31070
imp 31071 89
imp 31072 1649
all 31073
all 31074
s 31011
* 31076 5
s 31077
= 695 31078
imp 31079 89
all 31080
imp 31081 89
* 1 31078
+ 31083 127
= 17 31084
imp 31085 89
all 31086
imp 31087 89
imp 31088 89
imp 31082 31089
imp 31090 89
imp 31091 89
imp 31075 31092
imp 31093 89
imp 31094 89
imp 1134 31095
imp 31096 89
imp 31097 89
all 31098
imp 31099 89
imp 31100 89
all 31101
imp 31102 89
imp 13214 4341
imp 31104 89
imp 31105 89
all 31106
imp 31107 89
imp 31108 31048
imp 31109 89
imp 31110 89
imp 4339 31111
imp 31112 89
imp 31113 89
imp 13183 31114
imp 31115 89
imp 31116 89
all 31117
imp 31118 89
imp 13177 31119
imp 31120 13247
imp 31121 89
imp 31122 89
imp 31103 31123
imp 31124 89
imp 31125 89
all 31126
imp 31127 89
imp 31128 119
imp 31068 31129
all 31130
all 31131
imp 26632 31132
all 31133
spec 4871 549 6628
spec 31134 542 31135
spec 31001 17 31136
subst 6860 549 183 6628 10640
subst 14792 183 549 31138 27471
mp 30913 31137 31139
spec 30909 5 31140
spec 30860 142 31141
mp 30812 31142 6628
mp 30807 31143 6628
subst 1043 5 142 31144 7589
= 2528 30801
imp 29478 1789
imp 28374 29481
imp 31148 89
imp 31149 89
all 31150
imp 31151 89
imp 31152 29798
imp 31153 89
imp 31154 89
imp 31147 31155
imp 31156 89
imp 31157 89
imp 28360 31158
imp 31159 89
imp 31160 89
all 31161
imp 31162 89
imp 30766 2349
imp 11177 30769
imp 31165 89
imp 31166 89
all 31167
imp 31168 89
imp 30775 12559
imp 5624 31170
imp 31171 89
imp 31169 31172
imp 31173 89
imp 31174 89
imp 31164 31175
imp 31176 89
imp 31177 89
imp 15139 31178
imp 31179 89
imp 31180 89
all 31181
imp 31182 89
imp 29861 5096
imp 31183 31184
= 5105 0
imp 31186 2349
= 64 30237
imp 31188 89
imp 5770 31189
imp 31190 89
imp 31191 89
all 31192
imp 31193 89
imp 31186 89
imp 31195 5687
imp 5681 31196
imp 31197 89
imp 31194 31198
imp 31199 89
imp 31200 89
imp 31187 31201
imp 31202 89
imp 31203 89
imp 5756 31204
imp 31205 89
imp 31206 89
all 31207
imp 31208 89
imp 29948 5096
imp 31209 31210
all 31211
* 1933 127
= 31213 0
imp 31214 2349
* 1845 142
= 64 31216
imp 31217 89
imp 12834 31218
imp 31219 89
imp 31220 89
all 31221
imp 31222 89
imp 31214 89
imp 31224 12845
imp 12366 31225
imp 31226 89
imp 31223 31227
imp 31228 89
imp 31229 89
imp 31215 31230
imp 31231 89
imp 31232 89
imp 12820 31233
imp 31234 89
imp 31235 89
all 31236
imp 31237 89
imp 12878 2396
imp 31239 89
imp 31240 89
all 31241
imp 31242 89
imp 31243 12848
imp 31244 89
imp 31245 89
imp 2394 31246
imp 31247 89
imp 31248 89
imp 12866 31249
imp 31250 89
imp 31251 89
all 31252
imp 31253 89
imp 31254 5096
imp 31238 31255
all 31256
all 31257
imp 207 31258
imp 12029 31259
spec 5103 549 6628
spec 31260 1189 31261
mp 5854 31262 10636
= 0 1189
= 246 1783
imp 31265 89
all 31266
imp 31267 89
spec 10626 1189 10627
spec 250 542 6628
mp 31268 31269 31270
= 1 1783
refl 1189
law 31273
subst 31272 1189 0 6628 31274
mp 31264 31271 31275
intro 31276
mp 29458 31263 31277
spec 31212 1 31278
spec 31185 127 31279
mp 30761 6628 6628
intro 31281
intro 31282
mp 30762 6628 31283
intro 31284
dne 31285
mp 6866 31286 6628
mp 30760 31280 31287
imp 6866 31163
imp 31289 28393
mp 31289 6628 6628
intro 31291
intro 31292
mp 31290 6628 31293
intro 31294
dne 31295
mp 6866 31296 6628
mp 31163 31288 31297
subst 847 1 25883 31298 6731
+ 394 12422
= 31300 1
= 1 30801
= 30801 1
= 30801 5095
refl 30799
law 31305
subst 31304 2293 23291 23392 31306
subst 31303 26167 26097 26196 31307
subst 31302 30799 26097 31308 31306
= 31300 2528
+ 142 25883
refl 31311
law 31312
subst 31310 25883 6197 26137 31313
subst 31301 26105 26097 26122 31314
subst 31301 26097 30799 31309 31315
subst 31146 25883 1 31299 31316
subst 30802 142 5 31145 31317
+ 4747 127
s 31319
= 31320 0
imp 31321 983
+ 5229 142
s 31323
= 64 31324
imp 31325 89
imp 9000 31326
imp 31327 89
imp 31328 89
all 31329
imp 31330 89
imp 31321 89
imp 31332 12030
imp 12029 31333
imp 31334 89
imp 31331 31335
imp 31336 89
imp 31337 89
imp 31322 31338
imp 31339 89
imp 31340 89
imp 12020 31341
imp 31342 89
imp 31343 89
all 31344
imp 31345 89
imp 6866 31346
imp 31347 12048
imp 31348 89
= 184 30869
imp 31350 89
all 31351
imp 31352 89
imp 31353 1649
all 31354
all 31355
s 30696
* 31357 5
s 31358
= 695 31359
imp 31360 89
all 31361
imp 31362 89
* 1 31359
+ 31364 127
= 17 31365
imp 31366 89
all 31367
imp 31368 89
imp 31369 89
imp 31363 31370
imp 31371 89
imp 31372 89
imp 31356 31373
imp 31374 89
imp 31375 89
imp 1134 31376
imp 31377 89
imp 31378 89
all 31379
imp 31380 89
imp 31381 89
all 31382
imp 31383 89
imp 31384 30302
imp 31385 89
imp 31386 89
all 31387
imp 31388 89
s 30813
= 184 31390
imp 31391 89
all 31392
imp 31393 89
imp 31394 1649
all 31395
all 31396
s 30821
* 31398 5
s 31399
= 695 31400
imp 31401 89
all 31402
imp 31403 89
* 1 31400
+ 31405 127
= 17 31406
imp 31407 89
all 31408
imp 31409 89
imp 31410 89
imp 31404 31411
imp 31412 89
imp 31413 89
imp 31397 31414
imp 31415 89
imp 31416 89
imp 1134 31417
imp 31418 89
imp 31419 89
all 31420
imp 31421 89
imp 31422 89
all 31423
imp 31424 89
imp 31425 30386
imp 31426 89
imp 31427 89
all 31428
imp 31429 89
= 31324 0
imp 31431 983
= 64 30652
imp 31433 89
imp 12356 31434
imp 31435 89
imp 31436 89
all 31437
imp 31438 89
imp 31431 89
imp 31440 12559
imp 5624 31441
imp 31442 89
imp 31439 31443
imp 31444 89
imp 31445 89
imp 31432 31446
imp 31447 89
imp 31448 89
imp 12580 31449
imp 31450 89
imp 31451 89
all 31452
imp 31453 89
imp 12529 31454
imp 31455 12602
imp 31456 89
= 542 25
imp 31457 31458
imp 31430 31459
imp 30853 31460
imp 12819 3723
imp 1937 11119
all 31463
all 31464
imp 31465 5609
imp 31466 89
imp 31467 89
imp 1134 31468
imp 31469 89
imp 31470 89
all 31471
imp 31472 89
imp 31473 89
all 31474
imp 31475 89
imp 31476 4341
imp 31477 89
imp 31478 89
all 31479
imp 31480 89
imp 31481 28522
imp 31482 89
imp 31483 89
imp 20055 31484
imp 31485 89
imp 31486 89
imp 31462 31487
imp 31488 89
imp 31489 89
all 31490
imp 31491 89
imp 12814 31492
imp 12861 1789
imp 31494 89
imp 31493 31495
imp 31496 89
imp 31497 89
imp 30896 31498
imp 31499 89
imp 31500 89
all 31501
imp 31502 89
s 30861
= 184 31504
imp 31505 89
all 31506
imp 31507 89
imp 31508 1649
all 31509
all 31510
s 30869
* 31512 5
s 31513
= 695 31514
imp 31515 89
all 31516
imp 31517 89
* 1 31514
+ 31519 127
= 17 31520
imp 31521 89
all 31522
imp 31523 89
imp 31524 89
imp 31518 31525
imp 31526 89
imp 31527 89
imp 31511 31528
imp 31529 89
imp 31530 89
imp 1134 31531
imp 31532 89
imp 31533 89
all 31534
imp 31535 89
imp 31536 89
all 31537
imp 31538 89
imp 31539 28539
imp 31540 89
imp 31541 89
all 31542
imp 31543 89
= 30652 0
imp 31545 983
= 64 30696
imp 31547 89
imp 12388 31548
imp 31549 89
imp 31550 89
all 31551
imp 31552 89
imp 31545 89
imp 31554 5687
imp 5681 31555
imp 31556 89
imp 31553 31557
imp 31558 89
imp 31559 89
imp 31546 31560
imp 31561 89
imp 31562 89
imp 12687 31563
imp 31564 89
imp 31565 89
all 31566
imp 31567 89
imp 5635 31568
imp 31569 12712
imp 31570 89
imp 31571 29865
imp 31544 31572
imp 31503 31573
all 31574
+ 30914 1933
= 184 31576
imp 31577 89
all 31578
imp 31579 89
imp 31580 1649
all 31581
all 31582
* 31390 5
s 31584
= 695 31585
imp 31586 89
all 31587
imp 31588 89
* 1 31585
+ 31590 127
= 17 31591
imp 31592 89
all 31593
imp 31594 89
imp 31595 89
imp 31589 31596
imp 31597 89
imp 31598 89
imp 31583 31599
imp 31600 89
imp 31601 89
imp 1134 31602
imp 31603 89
imp 31604 89
all 31605
imp 31606 89
imp 31607 89
all 31608
imp 31609 89
imp 31610 30554
imp 31611 89
imp 31612 89
all 31613
imp 31614 89
s 31576
= 184 31616
imp 31617 89
all 31618
imp 31619 89
imp 31620 1649
all 31621
all 31622
s 31390
* 31624 5
s 31625
= 695 31626
imp 31627 89
all 31628
imp 31629 89
* 1 31626
+ 31631 127
= 17 31632
imp 31633 89
all 31634
imp 31635 89
imp 31636 89
imp 31630 31637
imp 31638 89
imp 31639 89
imp 31623 31640
imp 31641 89
imp 31642 89
imp 1134 31643
imp 31644 89
imp 31645 89
all 31646
imp 31647 89
imp 31648 89
all 31649
imp 31650 89
imp 31651 28955
imp 31652 89
imp 31653 89
all 31654
imp 31655 89
= 30696 0
imp 31657 983
= 64 30821
imp 31659 89
imp 12878 31660
imp 31661 89
imp 31662 89
all 31663
imp 31664 89
imp 31657 89
imp 31666 12845
imp 12366 31667
imp 31668 89
imp 31665 31669
imp 31670 89
imp 31671 89
imp 31658 31672
imp 31673 89
imp 31674 89
imp 12866 31675
imp 31676 89
imp 31677 89
all 31678
imp 31679 89
imp 12814 31680
imp 31681 12902
imp 31682 89
imp 31683 4694
imp 31656 31684
imp 31615 31685
all 31686
all 31687
* 8695 5642
+ 31689 1845
= 184 31690
imp 31691 89
all 31692
imp 31693 89
imp 31694 1649
all 31695
all 31696
* 31504 5
s 31698
= 695 31699
imp 31700 89
all 31701
imp 31702 89
* 1 31699
+ 31704 127
= 17 31705
imp 31706 89
all 31707
imp 31708 89
imp 31709 89
imp 31703 31710
imp 31711 89
imp 31712 89
imp 31697 31713
imp 31714 89
imp 31715 89
imp 1134 31716
imp 31717 89
imp 31718 89
all 31719
imp 31720 89
imp 31721 89
all 31722
imp 31723 89
imp 31724 4599
imp 31725 89
imp 31726 89
all 31727
imp 31728 89
s 31690
= 184 31730
imp 31731 89
all 31732
imp 31733 89
imp 31734 1649
all 31735
all 31736
s 31504
* 31738 5
s 31739
= 695 31740
imp 31741 89
all 31742
imp 31743 89
* 1 31740
+ 31745 127
= 17 31746
imp 31747 89
all 31748
imp 31749 89
imp 31750 89
imp 31744 31751
imp 31752 89
imp 31753 89
imp 31737 31754
imp 31755 89
imp 31756 89
imp 1134 31757
imp 31758 89
imp 31759 89
all 31760
imp 31761 89
imp 31762 89
all 31763
imp 31764 89
imp 31765 4661
imp 31766 89
imp 31767 89
all 31768
imp 31769 89
= 30821 0
imp 31771 983
= 64 30869
imp 31773 89
imp 2472 31774
imp 31775 89
imp 31776 89
all 31777
imp 31778 89
imp 31771 89
imp 31780 2480
imp 1611 31781
imp 31782 89
imp 31779 31783
imp 31784 89
imp 31785 89
imp 31772 31786
imp 31787 89
imp 31788 89
imp 4094 31789
imp 31790 89
imp 31791 89
all 31792
imp 31793 89
imp 4132 31794
imp 31795 4136
imp 31796 89
imp 31797 4694
imp 31770 31798
imp 31729 31799
all 31800
all 31801
all 31802
+ 5237 17
spec 4701 31804 6628
spec 31803 549 31805
spec 31688 5 31806
spec 31575 394 31807
spec 31461 1 31808
mp 30812 31809 6628
imp 1677 30386
imp 31811 89
imp 31812 89
all 31813
imp 31814 89
s 31804
= 1 31320
+ 25682 127
s 31818
* 1 1783
= 31819 31820
* 313 549
+ 31822 127
s 31823
= 31824 1
+ 17 25753
+ 51 31826
* 183 1189
* 313 1783
= 1 31829
= 31829 1
* 25874 30041
+ 51 549
* 6197 31833
= 31834 1
+ 17 25740
+ 30041 31836
+ 127 25757
+ 31833 31838
= 31839 1
+ 542 31836
+ 51 31841
+ 549 31838
+ 51 31843
= 31844 246
= 31843 1
+ 17 25802
+ 127 25804
= 31848 128
refl 31847
law 31850
subst 31849 25802 25753 25807 31851
+ 549 128
+ 127 3725
= 31853 31854
spec 25775 17 25776
spec 31855 25740 31856
subst 31846 31847 31826 31852 31857
refl 31842
law 31859
subst 31845 31841 31826 31858 31860
+ 31833 1
+ 51 3725
= 31862 31863
spec 11839 542 11840
spec 31864 31836 31865
subst 31840 31842 31827 31861 31866
* 51 30041
* 17 30041
+ 31868 31869
* 51 31833
* 127 31833
+ 31871 31872
= 31873 1
+ 30041 31869
+ 31833 31872
= 31876 31862
= 31872 1
+ 27924 25740
+ 7698 25757
= 31880 26750
refl 31879
law 31882
subst 31881 27924 17 27934 31883
spec 27941 542 27947
subst 31878 31879 31836 31884 31885
refl 31875
law 31887
subst 31877 31869 31836 31886 31888
+ 1 31872
= 31873 31890
= 31871 1
+ 875 25668
+ 875 25670
= 31894 1
+ 51 25668
+ 51 25670
= 31897 246
refl 31896
law 31899
subst 31898 25668 542 25674 31900
+ 1 25670
= 31894 31902
refl 31893
law 31904
subst 31903 875 51 7683 31905
subst 31895 31896 30041 31901 31906
spec 11864 542 11870
subst 31892 31893 30041 31907 31908
refl 31870
law 31910
subst 31891 31868 30041 31909 31911
subst 31874 31875 31837 31889 31912
* 6197 1
+ 55 268
= 31914 31915
spec 11888 17 11889
spec 31916 30041 31917
subst 31835 31870 31837 31913 31918
subst 31835 31837 31827 31867 31919
* 25874 1189
* 6197 1783
= 31922 31914
= 1783 1
spec 25665 51 25666
+ 549 51
= 1 31926
= 31926 1
s 23127
= 31929 208
add0 542
law 31931
refl 30072
law 31933
subst 31930 23093 542 31932 31934
addS 542 0
law 31936
subst 31928 30072 1189 31935 31937
refl 30069
law 31939
subst 31927 30069 1189 31938 31940
subst 31924 30069 30041 31925 31941
refl 31921
law 31943
subst 31923 1189 30041 31942 31944
= 31829 31820
refl 31828
law 31947
subst 31946 183 25874 26575 31948
subst 31831 31921 31832 31945 31949
subst 31831 31832 31827 31920 31950
subst 31830 31828 31827 31951 31948
+ 31826 51
+ 127 25758
+ 31954 51
= 31955 1
+ 51 25753
+ 17 31957
+ 127 246
+ 51 128
= 31959 31960
+ 142 8
+ 5 143
= 31962 31963
all 31964
spec 34 17 6628
spec 31965 51 31966
spec 31961 25753 31967
+ 25753 51
+ 17 31969
+ 25758 51
+ 127 31971
= 31972 128
= 31971 1
+ 25740 30041
+ 25757 246
+ 51 25768
= 31976 31977
spec 26458 51 26459
spec 31978 542 31979
+ 25740 30069
+ 25757 31926
= 31982 25768
refl 31981
law 31984
subst 31983 30069 30041 31925 31985
spec 26472 51 26478
subst 31974 31981 31975 31986 31987
subst 31974 31975 31957 31980 31988
refl 31970
law 31990
subst 31973 31969 31957 31989 31991
+ 31954 1
+ 127 26471
= 31993 31994
+ 12421 1
= 31996 31962
all 31997
spec 23 17 6628
spec 31998 25753 31999
spec 31995 51 32000
subst 31956 31970 31958 31992 32001
subst 31956 31958 31827 31968 32002
s 31826
= 1 31955
+ 31826 0
s 32006
+ 31954 0
s 32008
= 32009 208
add0 31826
law 32011
refl 32007
law 32013
subst 32010 32006 31826 32012 32014
addS 31826 0
law 32016
subst 31956 32007 32004 32015 32017
refl 31953
law 32019
subst 32005 31953 32004 32018 32020
= 31824 208
+ 543 17
= 31823 1
+ 25753 17
+ 25758 127
= 32026 1
+ 25740 29723
+ 25757 128
+ 127 25768
= 32029 32030
spec 26458 17 26459
spec 32031 542 32032
+ 25740 23348
+ 25757 2883
= 32035 25768
spec 25665 17 25666
refl 32034
law 32038
subst 32036 23348 29723 32037 32039
spec 26472 17 26478
subst 32027 32034 32028 32040 32041
subst 32027 32028 31826 32033 32042
= 31823 5024
= 31822 1
* 25874 542
* 6197 549
= 32047 1
+ 25668 25740
+ 25670 25757
= 32050 26750
refl 32049
law 32052
subst 32051 25668 542 25674 32053
spec 31916 542 31917
subst 32048 32049 25802 32054 32055
subst 32048 25802 25753 25807 32056
= 31822 25682
refl 543
law 32059
subst 32058 183 25874 26575 32060
subst 32045 32046 25753 32057 32061
refl 32023
law 32063
subst 32044 543 25753 32062 32064
subst 32024 32025 31826 32043 32065
s 32023
refl 32067
law 32068
subst 32022 32023 31826 32066 32069
subst 31825 32004 31953 32021 32070
subst 31825 31953 31827 32003 32071
subst 31825 31827 31828 31952 32072
subst 31821 183 549 31138 32073
refl 31816
law 32075
subst 31817 31816 29184 32074 32076
subst 31815 29184 31816 32077 6628
mp 31389 31810 32078
subst 23017 29184 31816 32077 6628
mp 31349 32079 32080
subst 10494 8 30799 31318 32081
mp 30800 6628 32082
intro 32083
gen 32084
mp 30765 30798 32085
intro 32086
dne 32087
mp 30736 6628 32088
intro 32089
gen 32090
mp 30686 30734 32091
intro 32092
dne 32093
mp 30642 6628 32094
intro 32095
gen 32096
mp 30635 30640 32097
intro 32098
dne 32099
intro 32100
intro 32101
intro 32102
gen 32103
gen 32104
gen 32105
intro 32106
gen 32107
gen 32108
mp 5228 30632 32109
intro 32110
imp 5040 1260
all 32112
all 32113
= 5896 5044
imp 32115 89
all 32116
imp 32117 89
+ 5049 542
= 17 32119
imp 32120 89
all 32121
imp 32122 89
imp 32123 89
imp 32118 32124
imp 32125 89
imp 32126 89
imp 32114 32127
imp 32128 89
imp 32129 89
imp 1134 32130
imp 32131 89
imp 32132 89
all 32133
imp 32134 89
imp 32135 89
all 32136
imp 32137 89
imp 2663 3905
imp 32139 89
imp 32140 89
all 32141
imp 32142 89
imp 3874 2720
imp 2674 32144
imp 32145 89
imp 32143 32146
imp 32147 89
imp 32148 89
imp 3903 32149
imp 32150 89
imp 32151 89
imp 2632 32152
imp 32153 89
imp 32154 89
all 32155
imp 32156 89
= 17 5095
imp 3262 32158
imp 32157 32159
imp 7239 32160
= 3866 0
imp 32162 2349
= 64 5237
imp 32164 89
imp 3800 32165
imp 32166 89
imp 32167 89
all 32168
imp 32169 89
imp 32162 89
imp 32171 3810
imp 3711 32172
imp 32173 89
imp 32170 32174
imp 32175 89
imp 32176 89
imp 32163 32177
imp 32178 89
imp 32179 89
imp 3786 32180
imp 32181 89
imp 32182 89
all 32183
imp 32184 89
imp 5023 5096
imp 32185 32186
imp 7267 32187
all 32188
= 1807 5044
imp 32190 89
all 32191
imp 32192 89
+ 5049 394
= 17 32194
imp 32195 89
all 32196
imp 32197 89
imp 32198 89
imp 32193 32199
imp 32200 89
imp 32201 89
imp 7277 32202
imp 32203 89
imp 32204 89
imp 1134 32205
imp 32206 89
imp 32207 89
all 32208
imp 32209 89
imp 32210 89
all 32211
imp 32212 89
* 127 542
= 32214 0
imp 32215 2349
* 142 549
= 64 32217
imp 32218 89
imp 5971 32219
imp 32220 89
imp 32221 89
all 32222
imp 32223 89
imp 32215 89
imp 32225 5860
imp 5854 32226
imp 32227 89
imp 32224 32228
imp 32229 89
imp 32230 89
imp 32216 32231
imp 32232 89
imp 32233 89
imp 5957 32234
imp 32235 89
imp 32236 89
all 32237
imp 32238 89
imp 5845 12689
imp 32240 89
imp 32241 89
all 32242
imp 32243 89
imp 12695 5860
imp 5854 32245
imp 32246 89
imp 32244 32247
imp 32248 89
imp 32249 89
imp 5508 32250
imp 32251 89
imp 32252 89
imp 5831 32253
imp 32254 89
imp 32255 89
all 32256
imp 32257 89
imp 32258 5096
imp 32239 32259
imp 32213 32260
all 32261
all 32262
imp 3789 4970
imp 32264 89
imp 32265 89
imp 1134 32266
imp 32267 89
imp 32268 89
all 32269
imp 32270 89
imp 32271 89
all 32272
imp 32273 89
= 25757 0
imp 32275 2349
= 64 26453
imp 32277 89
imp 12476 32278
imp 32279 89
imp 32280 89
all 32281
imp 32282 89
imp 32275 89
imp 32284 12030
imp 12029 32285
imp 32286 89
imp 32283 32287
imp 32288 89
imp 32289 89
imp 32276 32290
imp 32291 89
imp 32292 89
imp 12465 32293
imp 32294 89
imp 32295 89
all 32296
imp 32297 89
imp 9000 12880
imp 32299 89
imp 32300 89
all 32301
imp 32302 89
imp 10619 12030
imp 12029 32304
imp 32305 89
imp 32303 32306
imp 32307 89
imp 32308 89
imp 12867 32309
imp 32310 89
imp 32311 89
imp 12020 32312
imp 32313 89
imp 32314 89
all 32315
imp 32316 89
imp 32317 5025
imp 32298 32318
imp 32274 32319
all 32320
all 32321
all 32322
imp 2406 32323
imp 1611 32324
imp 11177 4986
imp 32326 89
imp 32327 89
all 32328
imp 32329 89
imp 4992 12559
imp 5624 32331
imp 32332 89
imp 32330 32333
imp 32334 89
imp 32335 89
imp 4983 32336
imp 32337 89
imp 32338 89
imp 15139 32339
imp 32340 89
imp 32341 89
all 32342
imp 32343 89
imp 12599 5025
imp 32344 32345
imp 7058 32346
all 32347
all 32348
all 32349
imp 984 32350
imp 2674 32351
all 32352
spec 5035 127 6628
spec 32353 17 32354
spec 32325 51 32355
mp 2361 32356 6628
mp 2362 32357 6628
spec 32263 127 32358
spec 32189 5 32359
spec 32161 1 32360
spec 5069 127 6628
mp 32138 32361 32362
mp 5094 32363 6628
mp 4417 32364 6628
intro 32365
intro 32366
gen 32367
gen 32368
intro 32369
intro 32370
gen 32371
gen 32372
mp 5104 32111 32373
intro 32374
imp 5040 1158
all 32376
all 32377
imp 32378 5058
imp 32379 89
imp 32380 89
imp 1134 32381
imp 32382 89
imp 32383 89
all 32384
imp 32385 89
imp 32386 89
all 32387
imp 32388 89
spec 56 1 6628
* 127 142
s 32391
+ 32392 1
= 32393 5044
imp 32394 89
all 32395
imp 32396 89
+ 5049 32391
= 17 32398
imp 32399 89
all 32400
imp 32401 89
imp 32402 89
imp 32397 32403
imp 32404 89
imp 32405 89
imp 32378 32406
imp 32407 89
imp 32408 89
imp 1134 32409
imp 32410 89
imp 32411 89
all 32412
imp 32413 89
imp 32414 89
all 32415
imp 32416 89
imp 1185 32417
spec 1425 1 6628
spec 1424 0 32419
spec 32418 51 32420
spec 1353 1 6628
mp 1353 32421 32422
subst 32389 55 1 32390 32423
gen 32424
mp 5070 32375 32425
intro 32426
= 17 12434
imp 5830 2393
= 4984 0
imp 32430 2393
imp 10183 2496
imp 32432 89
imp 32433 89
imp 1134 32434
imp 32435 89
imp 32436 89
all 32437
imp 32438 89
imp 32439 89
all 32440
imp 32441 89
* 394 549
= 64 32443
imp 32444 89
imp 32442 32445
imp 32446 89
imp 32447 89
all 32448
imp 32449 89
imp 32430 89
imp 32451 5860
imp 5854 32452
imp 32453 89
imp 32450 32454
imp 32455 89
imp 32456 89
imp 32431 32457
imp 32458 89
imp 32459 89
imp 32429 32460
imp 32461 89
imp 32462 89
all 32463
imp 32464 89
= 32443 0
imp 32466 983
* 542 720
= 64 32468
imp 32469 89
imp 9000 32470
imp 32471 89
imp 32472 89
all 32473
imp 32474 89
imp 32466 89
imp 32476 12030
imp 12029 32477
imp 32478 89
imp 32475 32479
imp 32480 89
imp 32481 89
imp 32467 32482
imp 32483 89
imp 32484 89
imp 12020 32485
imp 32486 89
imp 32487 89
all 32488
imp 32489 89
= 1 12435
imp 32490 32491
= 12434 0
imp 3729 32493
imp 4982 32493
= 184 20995
imp 32496 89
all 32497
imp 32498 89
imp 32499 3747
all 32500
all 32501
+ 394 720
s 32503
* 32504 5
s 32505
= 695 32506
imp 32507 89
all 32508
imp 32509 89
* 1 32506
+ 32511 127
= 17 32512
imp 32513 89
all 32514
imp 32515 89
imp 32516 89
imp 32510 32517
imp 32518 89
imp 32519 89
imp 32502 32520
imp 32521 89
imp 32522 89
imp 1134 32523
imp 32524 89
imp 32525 89
all 32526
imp 32527 89
imp 32528 89
all 32529
imp 32530 89
imp 32531 4986
imp 32532 89
imp 32533 89
all 32534
imp 32535 89
imp 32536 4995
imp 32537 89
imp 32538 89
imp 32495 32539
imp 32540 89
imp 32541 89
imp 32494 32542
imp 32543 89
= 12435 0
imp 5830 32545
imp 32430 32545
= 184 20117
imp 32548 89
all 32549
imp 32550 89
imp 32551 5567
all 32552
all 32553
+ 542 1361
s 32555
* 32556 5
s 32557
= 695 32558
imp 32559 89
all 32560
imp 32561 89
* 1 32558
+ 32563 127
= 17 32564
imp 32565 89
all 32566
imp 32567 89
imp 32568 89
imp 32562 32569
imp 32570 89
imp 32571 89
imp 32554 32572
imp 32573 89
imp 32574 89
imp 1134 32575
imp 32576 89
imp 32577 89
all 32578
imp 32579 89
imp 32580 89
all 32581
imp 32582 89
imp 32583 32445
imp 32584 89
imp 32585 89
all 32586
imp 32587 89
imp 32588 32454
imp 32589 89
imp 32590 89
imp 32547 32591
imp 32592 89
imp 32593 89
imp 32546 32594
imp 32595 89
= 32468 0
imp 32597 983
* 549 1361
= 64 32599
imp 32600 89
imp 12356 32601
imp 32602 89
imp 32603 89
all 32604
imp 32605 89
imp 32597 89
imp 32607 12559
imp 5624 32608
imp 32609 89
imp 32606 32610
imp 32611 89
imp 32612 89
imp 32598 32613
imp 32614 89
imp 32615 89
imp 12580 32616
imp 32617 89
imp 32618 89
all 32619
imp 32620 89
= 1 23658
imp 32621 32622
all 32623
imp 32596 32624
= 32599 0
imp 32626 983
= 64 17999
imp 32628 89
imp 12388 32629
imp 32630 89
imp 32631 89
all 32632
imp 32633 89
imp 32626 89
imp 32635 5687
imp 5681 32636
imp 32637 89
imp 32634 32638
imp 32639 89
imp 32640 89
imp 32627 32641
imp 32642 89
imp 32643 89
imp 12687 32644
imp 32645 89
imp 32646 89
all 32647
imp 32648 89
imp 32649 1043
all 32650
imp 32487 32651
all 32652
imp 12356 2352
imp 32654 89
imp 32655 89
all 32656
imp 32657 89
imp 2362 12559
imp 5624 32659
imp 32660 89
imp 32658 32661
imp 32662 89
imp 32663 89
imp 2350 32664
imp 32665 89
imp 32666 89
imp 12580 32667
imp 32668 89
imp 12878 2710
imp 32670 89
imp 32671 89
all 32672
imp 32673 89
imp 2675 12845
imp 12366 32675
imp 32676 89
imp 32674 32677
imp 32678 89
imp 32679 89
imp 2694 32680
imp 32681 89
imp 32682 89
imp 12866 32683
imp 32684 89
imp 32685 89
all 32686
imp 32687 89
imp 32688 1043
all 32689
imp 32669 32690
all 32691
all 32692
spec 3268 542 6628
spec 32693 1396 32694
spec 32653 12434 32695
spec 32625 1 32696
imp 2652 6660
imp 32698 89
imp 32699 89
imp 1134 32700
imp 32701 89
imp 32702 89
all 32703
imp 32704 89
imp 32705 89
all 32706
imp 32707 89
= 2549 549
imp 32709 89
imp 5971 32710
imp 32711 89
imp 32712 89
all 32713
imp 32714 89
= 5855 17
imp 32716 89
all 32717
imp 32718 89
imp 32719 89
imp 12695 32720
imp 5854 32721
imp 32722 89
imp 32715 32723
imp 32724 89
imp 32725 89
imp 5490 32726
imp 32727 89
imp 32728 89
imp 5957 32729
imp 32730 89
= 25657 0
imp 32732 32545
= 2549 1194
imp 32734 89
imp 32583 32735
imp 32736 89
imp 32737 89
all 32738
imp 32739 89
imp 32732 89
imp 32741 32720
imp 5854 32742
imp 32743 89
imp 32740 32744
imp 32745 89
imp 32746 89
imp 32733 32747
imp 32748 89
imp 32749 89
imp 32546 32750
imp 32751 89
imp 5156 32752
imp 32731 32753
imp 12695 32754
imp 5854 32755
imp 10618 2393
= 1291 720
imp 32758 89
imp 14382 32759
imp 32760 89
imp 32761 89
all 32762
imp 32763 89
= 9219 127
imp 32765 89
all 32766
imp 32767 89
imp 32768 89
imp 10619 32769
imp 12029 32770
imp 32771 89
imp 32764 32772
imp 32773 89
imp 32774 89
imp 32757 32775
imp 32776 89
imp 32777 89
imp 15273 32778
imp 32779 89
imp 12019 4887
= 25682 0
imp 32782 4887
imp 4896 8972
all 32784
all 32785
imp 32786 4917
imp 32787 89
imp 32788 89
imp 1134 32789
imp 32790 89
imp 32791 89
all 32792
imp 32793 89
imp 32794 89
all 32795
imp 32796 89
= 1291 1245
imp 32798 89
imp 32797 32799
imp 32800 89
imp 32801 89
all 32802
imp 32803 89
imp 32782 89
imp 32805 32769
imp 12029 32806
imp 32807 89
imp 32804 32808
imp 32809 89
imp 32810 89
imp 32783 32811
imp 32812 89
imp 32813 89
imp 32781 32814
imp 32815 89
imp 10093 32816
imp 32780 32817
imp 10619 32818
imp 12029 32819
all 32820
imp 13081 1789
= 1291 1361
imp 32823 89
imp 22943 32824
imp 32825 89
imp 32826 89
all 32827
imp 32828 89
= 11160 127
imp 32830 89
all 32831
imp 32832 89
imp 32833 89
imp 13104 32834
imp 5624 32835
imp 32836 89
imp 32829 32837
imp 32838 89
imp 32839 89
imp 32822 32840
imp 32841 89
imp 32842 89
imp 22929 32843
imp 32844 89
= 12421 0
imp 12534 32846
* 1 720
= 32848 0
imp 32849 32846
= 184 20997
imp 32851 89
all 32852
imp 32853 89
imp 32854 10582
all 32855
all 32856
+ 720 394
s 32858
* 32859 5
s 32860
= 695 32861
imp 32862 89
all 32863
imp 32864 89
* 1 32861
+ 32866 127
= 17 32867
imp 32868 89
all 32869
imp 32870 89
imp 32871 89
imp 32865 32872
imp 32873 89
imp 32874 89
imp 32857 32875
imp 32876 89
imp 32877 89
imp 1134 32878
imp 32879 89
imp 32880 89
all 32881
imp 32882 89
imp 32883 89
all 32884
imp 32885 89
= 1291 1462
imp 32887 89
imp 32886 32888
imp 32889 89
imp 32890 89
all 32891
imp 32892 89
imp 32849 89
imp 32894 32834
imp 5624 32895
imp 32896 89
imp 32893 32897
imp 32898 89
imp 32899 89
imp 32850 32900
imp 32901 89
imp 32902 89
imp 32847 32903
imp 32904 89
imp 10528 32905
imp 32845 32906
imp 13104 32907
imp 5624 32908
all 32909
all 32910
imp 15680 2393
= 1291 1797
imp 32913 89
imp 5728 32914
imp 32915 89
imp 32916 89
all 32917
imp 32918 89
= 5682 127
imp 32920 89
all 32921
imp 32922 89
imp 32923 89
imp 15689 32924
imp 5681 32925
imp 32926 89
imp 32919 32927
imp 32928 89
imp 32929 89
imp 32912 32930
imp 32931 89
imp 32932 89
imp 5714 32933
imp 32934 89
imp 5640 4887
= 10889 0
imp 32937 4887
imp 4896 5658
all 32939
all 32940
imp 32941 4917
imp 32942 89
imp 32943 89
imp 1134 32944
imp 32945 89
imp 32946 89
all 32947
imp 32948 89
imp 32949 89
all 32950
imp 32951 89
= 1291 2443
imp 32953 89
imp 32952 32954
imp 32955 89
imp 32956 89
all 32957
imp 32958 89
imp 32937 89
imp 32960 32924
imp 5681 32961
imp 32962 89
imp 32959 32963
imp 32964 89
imp 32965 89
imp 32938 32966
imp 32967 89
imp 32968 89
imp 32936 32969
imp 32970 89
imp 10596 32971
imp 32935 32972
imp 15689 32973
imp 5681 32974
all 32975
all 32976
all 32977
imp 28514 2665
imp 32979 89
imp 32980 89
all 32981
imp 32982 89
= 12840 127
imp 32984 89
all 32985
imp 32986 89
imp 32987 89
imp 2675 32988
imp 12366 32989
imp 32990 89
imp 32983 32991
imp 32992 89
imp 32993 89
imp 2633 32994
imp 32995 89
imp 32996 89
imp 28500 32997
imp 32998 89
imp 12819 4887
imp 4896 11119
all 33001
all 33002
imp 33003 4917
imp 33004 89
imp 33005 89
imp 1134 33006
imp 33007 89
imp 33008 89
all 33009
imp 33010 89
imp 33011 89
all 33012
imp 33013 89
imp 33014 4930
imp 33015 89
imp 33016 89
all 33017
imp 33018 89
imp 4936 32988
imp 12366 33020
imp 33021 89
imp 33019 33022
imp 33023 89
imp 33024 89
imp 4891 33025
imp 33026 89
imp 33027 89
imp 33000 33028
imp 33029 89
imp 23493 33030
imp 32999 33031
imp 2675 33032
imp 12366 33033
all 33034
all 33035
all 33036
all 33037
spec 4956 542 6628
spec 33038 394 33039
spec 32978 5 33040
spec 32911 1 33041
spec 32821 142 33042
spec 32756 127 33043
mp 3711 33044 6628
mp 3724 33045 6628
mp 5020 33046 6628
mp 32708 33047 6628
mp 32544 32697 33048
spec 32492 17 33049
mp 32465 33050 6628
mp 32428 6628 33051
intro 33052
gen 33053
mp 5022 6628 33054
intro 33055
dne 33056
intro 33057
intro 33058
intro 33059
gen 33060
gen 33061
gen 33062
intro 33063
intro 33064
gen 33065
gen 33066
gen 33067
mp 5036 32427 33068
intro 33069
= 148 0
imp 3729 33071
= 1323 0
imp 33073 33071
+ 1797 720
= 184 33075
imp 33076 89
all 33077
imp 33078 89
imp 33079 3747
all 33080
all 33081
s 1492
* 33083 5
s 33084
= 695 33085
imp 33086 89
all 33087
imp 33088 89
* 1 33085
+ 33090 127
= 17 33091
imp 33092 89
all 33093
imp 33094 89
imp 33095 89
imp 33089 33096
imp 33097 89
imp 33098 89
imp 33082 33099
imp 33100 89
imp 33101 89
imp 1134 33102
imp 33103 89
imp 33104 89
all 33105
imp 33106 89
imp 33107 89
all 33108
imp 33109 89
= 4889 25740
imp 33111 89
imp 33110 33112
imp 33113 89
imp 33114 89
all 33115
imp 33116 89
imp 33073 89
= 3769 142
imp 33119 89
all 33120
imp 33121 89
imp 33122 89
imp 33118 33123
imp 3711 33124
imp 33125 89
imp 33117 33126
imp 33127 89
imp 33128 89
imp 33074 33129
imp 33130 89
imp 33131 89
imp 33072 33132
imp 33133 89
= 5826 5
imp 33135 89
all 33136
imp 33137 89
imp 33138 758
imp 5854 33139
spec 11954 542 11955
spec 33140 51 33141
mp 3711 33142 6628
mp 3729 33143 6628
mp 7152 7153 33144
intro 33145
dne 33146
intro 33147
mp 33072 6628 33148
= 0 1323
= 246 25740
imp 33151 89
all 33152
imp 33153 89
spec 10626 1323 10627
= 246 163
imp 33156 89
all 33157
imp 33158 89
imp 259 33159
imp 523 33160
spec 266 5 6628
spec 33161 394 33162
imp 3800 259
mp 3711 15654 6628
mp 5488 15652 33165
spec 15651 17 33166
spec 33164 5 33167
mp 10155 33168 6628
mp 255 33163 33169
imp 20004 89
= 2 542
imp 33172 89
all 33173
imp 33174 89
spec 7343 394 7344
spec 112 394 6628
mp 33175 33176 33177
subst 206 0 394 6628 7349
mp 3723 6628 33179
intro 33180
mp 33171 33178 33181
mp 7274 33170 33182
mp 33154 33155 33183
= 1 25740
refl 1323
law 33186
subst 33185 1323 0 6628 33187
mp 33150 33184 33188
intro 33189
mp 33073 33190 6628
intro 33191
dne 33192
intro 33193
mp 33074 6628 33194
= 32393 4903
imp 33196 89
all 33197
imp 33198 89
+ 4908 32391
= 17 33200
imp 33201 89
all 33202
imp 33203 89
imp 33204 89
imp 33199 33205
imp 33206 89
imp 33207 89
imp 4899 33208
imp 33209 89
imp 33210 89
imp 1134 33211
imp 33212 89
imp 33213 89
all 33214
imp 33215 89
imp 33216 89
all 33217
imp 33218 89
* 64 127
= 33220 1323
imp 33221 89
imp 33219 33222
imp 33223 89
spec 33115 64 6628
s 3509
+ 33226 1
= 33227 33085
imp 33228 89
all 33229
imp 33230 89
+ 33090 3509
= 17 33232
imp 33233 89
all 33234
imp 33235 89
imp 33236 89
imp 33231 33237
imp 33238 89
imp 33239 89
imp 33082 33240
imp 33241 89
imp 33242 89
imp 1134 33243
imp 33244 89
imp 33245 89
all 33246
imp 33247 89
imp 33248 89
all 33249
imp 33250 89
imp 3800 33251
+ 1933 542
= 184 33253
imp 33254 89
all 33255
imp 33256 89
imp 33257 5567
all 33258
all 33259
+ 1361 142
s 33261
* 33262 5
s 33263
= 1502 33264
imp 33265 89
all 33266
imp 33267 89
* 1 33264
+ 33269 1500
= 17 33270
imp 33271 89
all 33272
imp 33273 89
imp 33274 89
imp 33268 33275
imp 33276 89
imp 33277 89
imp 33260 33278
imp 33279 89
imp 33280 89
imp 1134 33281
imp 33282 89
imp 33283 89
all 33284
imp 33285 89
imp 33286 89
all 33287
imp 33288 89
imp 10093 33289
all 33290
+ 1845 542
= 184 33292
imp 33293 89
all 33294
imp 33295 89
imp 33296 8972
all 33297
all 33298
+ 1797 142
s 33300
* 33301 5
s 33302
= 1502 33303
imp 33304 89
all 33305
imp 33306 89
* 1 33303
+ 33308 1500
= 17 33309
imp 33310 89
all 33311
imp 33312 89
imp 33313 89
imp 33307 33314
imp 33315 89
imp 33316 89
imp 33299 33317
imp 33318 89
imp 33319 89
imp 1134 33320
imp 33321 89
imp 33322 89
all 33323
imp 33324 89
imp 33325 89
all 33326
imp 33327 89
imp 10528 33328
all 33329
all 33330
imp 5156 33331
imp 1496 10582
all 33333
all 33334
imp 33335 1520
imp 33336 89
imp 33337 89
imp 1134 33338
imp 33339 89
imp 33340 89
all 33341
imp 33342 89
imp 33343 89
all 33344
imp 33345 89
imp 10596 33346
all 33347
all 33348
imp 10093 33349
all 33350
spec 1537 542 6628
spec 33351 142 33352
spec 33332 1 33353
mp 2663 33354 6628
spec 33291 17 33355
spec 33252 5 33356
mp 10155 33357 6628
mp 33219 6628 33358
* 27814 142
= 33360 1
* 5 1291
* 17 11346
= 33363 70
refl 33362
law 33365
subst 33364 1291 394 6628 33366
* 1 5467
= 1 33363
= 33363 1
* 27814 1
* 5 70
= 33371 33372
spec 86 1 6628
spec 85 5 33374
spec 33373 127 33375
* 59 127
* 69 142
= 33378 4889
refl 33377
law 33380
subst 33379 59 64 11546 33381
= 1 33378
spec 10884 1 10885
spec 84 127 33384
subst 33383 33377 33362 33385 33381
subst 33370 33377 33220 33382 33386
subst 33370 33220 33368 33376 33387
subst 33369 33362 33368 33388 33366
subst 33361 33368 33362 33389 33376
subst 33361 33362 1323 33367 33390
mp 33221 33359 33391
intro 33392
mp 33224 33225 33393
intro 33394
mp 33117 6628 33395
imp 3723 1789
= 4889 542
imp 33398 89
imp 5156 33399
imp 33400 89
imp 33401 89
all 33402
imp 33403 89
imp 3724 33123
imp 3711 33405
imp 33406 89
imp 33404 33407
imp 33408 89
imp 33409 89
imp 33397 33410
imp 33411 89
imp 33412 89
imp 5142 33413
imp 33414 89
imp 5830 3723
imp 5489 3723
imp 1937 5567
all 33418
all 33419
imp 33420 5609
imp 33421 89
imp 33422 89
imp 1134 33423
imp 33424 89
imp 33425 89
all 33426
imp 33427 89
imp 33428 89
all 33429
imp 33430 89
imp 33431 12689
imp 33432 89
imp 33433 89
all 33434
imp 33435 89
imp 33436 32247
imp 33437 89
imp 33438 89
imp 33417 33439
imp 33440 89
imp 33441 89
imp 33416 33442
imp 33443 89
imp 33444 32246
imp 32314 32305
all 33446
imp 32669 32660
all 33448
all 33449
spec 2589 542 6628
spec 33450 394 33451
spec 33447 142 33452
spec 33445 127 33453
mp 33415 33454 6628
mp 3711 33455 6628
mp 3724 33456 6628
intro 33457
intro 33458
mp 33125 33396 33459
intro 33460
mp 33128 33195 33461
intro 33462
mp 33131 33149 33463
intro 33464
intro 33465
mp 2664 6628 6628
intro 33467
intro 33468
mp 2666 6628 33469
intro 33470
dne 33471
mp 2664 33466 33472
intro 33473
mp 2663 6628 6628
intro 33475
intro 33476
mp 2666 6628 33477
intro 33478
dne 33479
mp 2663 33474 33480
intro 33481
mp 2667 33482 6628
mp 33134 6628 33483
intro 33484
gen 33485
mp 2669 6628 33486
intro 33487
dne 33488
intro 33489
mp 2683 6628 6628
intro 33491
intro 33492
mp 2685 6628 33493
intro 33494
dne 33495
mp 2683 33490 33496
intro 33497
mp 2670 6628 6628
intro 33499
intro 33500
mp 2685 6628 33501
intro 33502
dne 33503
mp 2670 33498 33504
intro 33505
mp 2686 6628 6628
intro 33507
intro 33508
mp 2688 6628 33509
intro 33510
dne 33511
mp 2686 33506 33512
intro 33513
mp 2633 6628 6628
intro 33515
intro 33516
mp 2688 6628 33517
intro 33518
dne 33519
mp 2633 33514 33520
intro 33521
mp 2689 6628 6628
intro 33523
intro 33524
mp 2691 6628 33525
intro 33526
dne 33527
mp 2689 33522 33528
intro 33529
mp 2632 6628 6628
intro 33531
intro 33532
mp 2691 6628 33533
intro 33534
dne 33535
mp 2632 33530 33536
intro 33537
mp 2692 33538 6628
intro 33539
intro 33540
intro 33541
intro 33542
gen 33543
gen 33544
gen 33545
gen 33546
gen 33547
gen 33548
mp 4957 33070 33549
intro 33550
= 9644 127
imp 33552 89
all 33553
imp 33554 89
+ 4738 1976
= 184 33556
imp 33557 89
all 33558
imp 33559 89
imp 33560 1649
all 33561
all 33562
+ 4747 1189
s 33564
* 33565 5
s 33566
= 695 33567
imp 33568 89
all 33569
imp 33570 89
* 1 33567
+ 33572 127
= 17 33573
imp 33574 89
all 33575
imp 33576 89
imp 33577 89
imp 33571 33578
imp 33579 89
imp 33580 89
imp 33563 33581
imp 33582 89
imp 33583 89
imp 1134 33584
imp 33585 89
imp 33586 89
all 33587
imp 33588 89
imp 33589 89
all 33590
imp 33591 89
imp 33592 4799
imp 33593 89
imp 33594 89
all 33595
imp 33596 89
imp 33597 4865
all 33598
all 33599
imp 33555 33600
imp 4869 33601
all 33602
+ 5229 0
= 184 33604
imp 33605 89
all 33606
imp 33607 89
imp 33608 1649
all 33609
all 33610
+ 5237 0
s 33612
* 33613 5
s 33614
= 695 33615
imp 33616 89
all 33617
imp 33618 89
* 1 33615
+ 33620 127
= 17 33621
imp 33622 89
all 33623
imp 33624 89
imp 33625 89
imp 33619 33626
imp 33627 89
imp 33628 89
imp 33611 33629
imp 33630 89
imp 33631 89
imp 1134 33632
imp 33633 89
imp 33634 89
all 33635
imp 33636 89
imp 33637 89
all 33638
imp 33639 89
imp 33640 4661
imp 33641 89
imp 33642 89
all 33643
imp 33644 89
imp 5265 5307
imp 33646 89
imp 33647 89
all 33648
imp 33649 89
imp 33650 119
imp 33645 33651
all 33652
all 33653
imp 255 33654
ind 4869
imp 4839 5178
imp 33657 89
imp 33658 89
all 33659
imp 33660 89
imp 4864 3524
imp 33661 33662
imp 32442 4341
imp 33664 89
imp 33665 89
all 33666
imp 33667 89
imp 33668 29414
imp 33669 89
imp 33670 89
imp 4463 33671
imp 33672 89
imp 33673 89
imp 32429 33674
imp 33675 89
imp 33676 89
all 33677
imp 33678 89
imp 3722 33679
imp 5876 2349
imp 33681 89
imp 33680 33682
imp 33683 89
imp 33684 89
imp 29394 33685
imp 33686 89
imp 33687 89
all 33688
imp 33689 89
imp 29394 29429
imp 33691 89
imp 33692 89
all 33693
imp 33694 89
imp 33695 119
imp 33690 33696
all 33697
imp 29577 4488
imp 33699 89
imp 33700 89
all 33701
imp 33702 89
imp 29577 4515
imp 33704 89
imp 33705 89
all 33706
imp 33707 89
imp 33708 119
imp 33703 33709
all 33710
all 33711
spec 4525 378 6628
spec 33712 127 33713
spec 33698 5 33714
spec 33663 1 33715
imp 1677 5178
imp 33717 89
imp 33718 89
all 33719
imp 33720 89
+ 378 0
+ 3509 0
= 33723 1
= 1 3509
spec 10891 17 10892
refl 378
law 33727
subst 33725 378 3637 33726 33728
+ 3637 0
add0 3637
law 33731
= 33723 9866
refl 33722
law 33734
subst 33733 378 3637 33726 33735
subst 33724 33730 3637 33732 33736
subst 33724 3637 378 33729 33737
subst 33721 33722 378 33738 6628
mp 5270 33716 33739
mp 33650 33740 6628
intro 33741
intro 33742
gen 33743
gen 33744
intro 33745
mp 33655 33656 33746
+ 29359 1361
= 184 33748
imp 33749 89
all 33750
imp 33751 89
imp 33752 1649
all 33753
all 33754
+ 5229 549
s 33756
* 33757 5
s 33758
= 695 33759
imp 33760 89
all 33761
imp 33762 89
* 1 33759
+ 33764 127
= 17 33765
imp 33766 89
all 33767
imp 33768 89
imp 33769 89
imp 33763 33770
imp 33771 89
imp 33772 89
imp 33755 33773
imp 33774 89
imp 33775 89
imp 1134 33776
imp 33777 89
imp 33778 89
all 33779
imp 33780 89
imp 33781 89
all 33782
imp 33783 89
imp 33784 29429
imp 33785 89
imp 33786 89
all 33787
imp 33788 89
imp 33789 89
all 33790
+ 29542 1797
= 184 33792
imp 33793 89
all 33794
imp 33795 89
imp 33796 1649
all 33797
all 33798
s 4739
* 33800 5
s 33801
= 695 33802
imp 33803 89
all 33804
imp 33805 89
* 1 33802
+ 33807 127
= 17 33808
imp 33809 89
all 33810
imp 33811 89
imp 33812 89
imp 33806 33813
imp 33814 89
imp 33815 89
imp 33799 33816
imp 33817 89
imp 33818 89
imp 1134 33819
imp 33820 89
imp 33821 89
all 33822
imp 33823 89
imp 33824 89
all 33825
imp 33826 89
imp 33827 4364
imp 33828 89
imp 33829 89
all 33830
imp 33831 89
imp 33832 89
all 33833
imp 33834 89
spec 4381 3510 6628
spec 33835 142 33836
+ 5237 593
= 33838 0
imp 33839 983
= 64 33564
imp 33841 89
imp 5845 33842
imp 33843 89
imp 33844 89
all 33845
imp 33846 89
imp 33839 89
imp 33848 5860
imp 5854 33849
imp 33850 89
imp 33847 33851
imp 33852 89
imp 33853 89
imp 33840 33854
imp 33855 89
imp 33856 89
imp 5831 33857
imp 33858 89
imp 33859 89
all 33860
imp 33861 89
imp 3722 33862
imp 33863 5878
imp 33864 89
imp 33865 89
all 33866
= 33564 0
imp 33868 983
+ 5229 1783
= 64 33870
imp 33871 89
imp 1290 33872
imp 33873 89
imp 33874 89
all 33875
imp 33876 89
imp 33868 89
imp 33878 2407
imp 2405 33879
imp 33880 89
imp 33877 33881
imp 33882 89
imp 33883 89
imp 33869 33884
imp 33885 89
imp 33886 89
imp 2392 33887
imp 33888 89
imp 33889 89
all 33890
imp 33891 89
imp 1049 33892
imp 33893 2425
imp 33894 89
imp 33895 89
all 33896
imp 33897 89
+ 3825 313
spec 2431 33899 6628
spec 33898 394 33900
= 127 17
= 13 127
imp 33827 29536
imp 33904 89
imp 33905 89
all 33906
imp 33907 89
+ 29583 1933
= 184 33909
imp 33910 89
all 33911
imp 33912 89
imp 33913 1649
all 33914
all 33915
s 33748
* 33917 5
s 33918
= 695 33919
imp 33920 89
all 33921
imp 33922 89
* 1 33919
+ 33924 127
= 17 33925
imp 33926 89
all 33927
imp 33928 89
imp 33929 89
imp 33923 33930
imp 33931 89
imp 33932 89
imp 33916 33933
imp 33934 89
imp 33935 89
imp 1134 33936
imp 33937 89
imp 33938 89
all 33939
imp 33940 89
imp 33941 89
all 33942
imp 33943 89
imp 33944 22968
imp 33945 89
imp 33946 89
all 33947
imp 33948 89
imp 29618 23018
imp 33950 89
imp 33951 89
all 33952
imp 33953 89
imp 33954 3524
imp 33949 33955
+ 29669 1845
= 184 33957
imp 33958 89
all 33959
imp 33960 89
imp 33961 1649
all 33962
all 33963
s 33792
* 33965 5
s 33966
= 695 33967
imp 33968 89
all 33969
imp 33970 89
* 1 33967
+ 33972 127
= 17 33973
imp 33974 89
all 33975
imp 33976 89
imp 33977 89
imp 33971 33978
imp 33979 89
imp 33980 89
imp 33964 33981
imp 33982 89
imp 33983 89
imp 1134 33984
imp 33985 89
imp 33986 89
all 33987
imp 33988 89
imp 33989 89
all 33990
imp 33991 89
imp 33992 5750
imp 33993 89
imp 33994 89
all 33995
imp 33996 89
imp 30858 119
imp 33997 33998
all 33999
= 1807 593
imp 34001 89
all 34002
imp 34003 89
= 5896 1189
imp 34005 89
all 34006
imp 34007 89
imp 12405 12405
imp 34008 34009
imp 123 13604
imp 6783 34011
all 34012
spec 140 591 6628
spec 34013 591 34014
spec 34010 542 34015
mp 34004 34016 12409
= 3039 549
imp 34018 89
all 34019
imp 34020 89
= 1807 3038
imp 34022 89
all 34023
imp 34024 89
= 5896 10387
imp 34026 89
all 34027
imp 34028 89
= 18013 5
imp 34030 89
all 34031
imp 34032 89
imp 34033 12405
imp 34029 34034
spec 34013 1213 34014
spec 34035 542 34036
spec 117 591 6628
mp 34025 34037 34038
mp 34021 34039 6628
mp 12097 34017 34040
mp 12097 6628 34041
spec 34000 5 34042
spec 33956 17 34043
mp 33908 34044 6628
mp 29582 34045 6628
subst 1043 5 17 34046 7589
imp 9000 33872
imp 34048 89
imp 34049 89
all 34050
imp 34051 89
imp 33878 12030
imp 12029 34053
imp 34054 89
imp 34052 34055
imp 34056 89
imp 34057 89
imp 33869 34058
imp 34059 89
imp 34060 89
imp 12020 34061
imp 34062 89
imp 34063 89
all 34064
imp 34065 89
imp 6866 34066
imp 34067 12048
imp 34068 89
imp 34069 206
= 246 593
imp 34071 89
all 34072
imp 34073 89
+ 5229 17
= 34075 0
imp 34076 983
+ 4738 127
= 64 34078
imp 34079 89
imp 12356 34080
imp 34081 89
imp 34082 89
all 34083
imp 34084 89
imp 34076 89
imp 34086 12559
imp 5624 34087
imp 34088 89
imp 34085 34089
imp 34090 89
imp 34091 89
imp 34077 34092
imp 34093 89
imp 34094 89
imp 12580 34095
imp 34096 89
imp 34097 89
all 34098
imp 34099 89
imp 12529 34100
imp 34101 12602
imp 34102 89
imp 34103 206
all 34104
imp 5494 34105
imp 259 34106
* 1797 127
+ 34108 17
= 34109 0
imp 34110 983
* 1933 142
+ 34112 127
= 64 34113
imp 34114 89
imp 12388 34115
imp 34116 89
imp 34117 89
all 34118
imp 34119 89
imp 34110 89
imp 34121 5687
imp 5681 34122
imp 34123 89
imp 34120 34124
imp 34125 89
imp 34126 89
imp 34111 34127
imp 34128 89
imp 34129 89
imp 12687 34130
imp 34131 89
imp 34132 89
all 34133
imp 34134 89
imp 5635 34135
imp 34136 12712
imp 34137 89
imp 34138 206
all 34139
imp 26350 34140
imp 259 34141
all 34142
spec 4736 542 6628
spec 34143 394 34144
spec 34107 591 34145
spec 250 142 6628
mp 34074 34146 34147
mp 34021 34148 6628
spec 34070 1 34149
mp 33865 34150 6628
subst 847 1 0 34151 6731
subst 14832 0 1 34152 26565
subst 33903 17 5 34047 34153
+ 5237 394
s 34155
= 34156 0
imp 34157 983
= 64 4749
imp 34159 89
imp 5845 34160
imp 34161 89
imp 34162 89
all 34163
imp 34164 89
imp 34157 89
imp 34166 5860
imp 5854 34167
imp 34168 89
imp 34165 34169
imp 34170 89
imp 34171 89
imp 34158 34172
imp 34173 89
imp 34174 89
imp 5831 34175
imp 34176 89
imp 34177 89
all 34178
imp 34179 89
imp 3722 34180
imp 34181 5878
imp 34182 89
= 184 33965
imp 34184 89
all 34185
imp 34186 89
imp 34187 1649
all 34188
all 34189
s 33800
* 34191 5
s 34192
= 695 34193
imp 34194 89
all 34195
imp 34196 89
* 1 34193
+ 34198 127
= 17 34199
imp 34200 89
all 34201
imp 34202 89
imp 34203 89
imp 34197 34204
imp 34205 89
imp 34206 89
imp 34190 34207
imp 34208 89
imp 34209 89
imp 1134 34210
imp 34211 89
imp 34212 89
all 34213
imp 34214 89
imp 34215 89
all 34216
imp 34217 89
imp 34218 28651
imp 34219 89
imp 34220 89
all 34221
imp 34222 89
s 33909
= 184 34224
imp 34225 89
all 34226
imp 34227 89
imp 34228 1649
all 34229
all 34230
s 33917
* 34232 5
s 34233
= 695 34234
imp 34235 89
all 34236
imp 34237 89
* 1 34234
+ 34239 127
= 17 34240
imp 34241 89
all 34242
imp 34243 89
imp 34244 89
imp 34238 34245
imp 34246 89
imp 34247 89
imp 34231 34248
imp 34249 89
imp 34250 89
imp 1134 34251
imp 34252 89
imp 34253 89
all 34254
imp 34255 89
imp 34256 89
all 34257
imp 34258 89
imp 34259 28727
imp 34260 89
imp 34261 89
all 34262
imp 34263 89
= 4749 0
imp 34265 983
= 64 33757
imp 34267 89
imp 9000 34268
imp 34269 89
imp 34270 89
all 34271
imp 34272 89
imp 34265 89
imp 34274 12030
imp 12029 34275
imp 34276 89
imp 34273 34277
imp 34278 89
imp 34279 89
imp 34266 34280
imp 34281 89
imp 34282 89
imp 12020 34283
imp 34284 89
imp 34285 89
all 34286
imp 34287 89
imp 6866 34288
imp 34289 12048
imp 34290 89
imp 34291 29813
imp 34264 34292
imp 33949 34293
imp 33992 23452
imp 34295 89
imp 34296 89
all 34297
imp 34298 89
s 33957
= 184 34300
imp 34301 89
all 34302
imp 34303 89
imp 34304 1649
all 34305
all 34306
s 33965
* 34308 5
s 34309
= 695 34310
imp 34311 89
all 34312
imp 34313 89
* 1 34310
+ 34315 127
= 17 34316
imp 34317 89
all 34318
imp 34319 89
imp 34320 89
imp 34314 34321
imp 34322 89
imp 34323 89
imp 34307 34324
imp 34325 89
imp 34326 89
imp 1134 34327
imp 34328 89
imp 34329 89
all 34330
imp 34331 89
imp 34332 89
all 34333
imp 34334 89
imp 34335 5750
imp 34336 89
imp 34337 89
all 34338
imp 34339 89
= 33757 0
imp 34341 983
= 64 33800
imp 34343 89
imp 12356 34344
imp 34345 89
imp 34346 89
all 34347
imp 34348 89
imp 34341 89
imp 34350 12559
imp 5624 34351
imp 34352 89
imp 34349 34353
imp 34354 89
imp 34355 89
imp 34342 34356
imp 34357 89
imp 34358 89
imp 12580 34359
imp 34360 89
imp 34361 89
all 34362
imp 34363 89
imp 12529 34364
imp 34365 12602
imp 34366 89
imp 34367 29865
imp 34340 34368
imp 34299 34369
all 34370
+ 30438 1808
= 184 34372
imp 34373 89
all 34374
imp 34375 89
imp 34376 1649
all 34377
all 34378
* 34224 5
s 34380
= 695 34381
imp 34382 89
all 34383
imp 34384 89
* 1 34381
+ 34386 127
= 17 34387
imp 34388 89
all 34389
imp 34390 89
imp 34391 89
imp 34385 34392
imp 34393 89
imp 34394 89
imp 34379 34395
imp 34396 89
imp 34397 89
imp 1134 34398
imp 34399 89
imp 34400 89
all 34401
imp 34402 89
imp 34403 89
all 34404
imp 34405 89
imp 34406 29903
imp 34407 89
imp 34408 89
all 34409
imp 34410 89
s 34372
= 184 34412
imp 34413 89
all 34414
imp 34415 89
imp 34416 1649
all 34417
all 34418
s 34224
* 34420 5
s 34421
= 695 34422
imp 34423 89
all 34424
imp 34425 89
* 1 34422
+ 34427 127
= 17 34428
imp 34429 89
all 34430
imp 34431 89
imp 34432 89
imp 34426 34433
imp 34434 89
imp 34435 89
imp 34419 34436
imp 34437 89
imp 34438 89
imp 1134 34439
imp 34440 89
imp 34441 89
all 34442
imp 34443 89
imp 34444 89
all 34445
imp 34446 89
imp 34447 28539
imp 34448 89
imp 34449 89
all 34450
imp 34451 89
= 33800 0
imp 34453 983
= 64 33917
imp 34455 89
imp 12388 34456
imp 34457 89
imp 34458 89
all 34459
imp 34460 89
imp 34453 89
imp 34462 5687
imp 5681 34463
imp 34464 89
imp 34461 34465
imp 34466 89
imp 34467 89
imp 34454 34468
imp 34469 89
imp 34470 89
imp 12687 34471
imp 34472 89
imp 34473 89
all 34474
imp 34475 89
imp 5635 34476
imp 34477 12712
imp 34478 89
imp 34479 4694
imp 34452 34480
imp 34411 34481
all 34482
all 34483
+ 30914 1837
= 184 34485
imp 34486 89
all 34487
imp 34488 89
imp 34489 1649
all 34490
all 34491
* 34300 5
s 34493
= 695 34494
imp 34495 89
all 34496
imp 34497 89
* 1 34494
+ 34499 127
= 17 34500
imp 34501 89
all 34502
imp 34503 89
imp 34504 89
imp 34498 34505
imp 34506 89
imp 34507 89
imp 34492 34508
imp 34509 89
imp 34510 89
imp 1134 34511
imp 34512 89
imp 34513 89
all 34514
imp 34515 89
imp 34516 89
all 34517
imp 34518 89
imp 34519 4599
imp 34520 89
imp 34521 89
all 34522
imp 34523 89
s 34485
= 184 34525
imp 34526 89
all 34527
imp 34528 89
imp 34529 1649
all 34530
all 34531
s 34300
* 34533 5
s 34534
= 695 34535
imp 34536 89
all 34537
imp 34538 89
* 1 34535
+ 34540 127
= 17 34541
imp 34542 89
all 34543
imp 34544 89
imp 34545 89
imp 34539 34546
imp 34547 89
imp 34548 89
imp 34532 34549
imp 34550 89
imp 34551 89
imp 1134 34552
imp 34553 89
imp 34554 89
all 34555
imp 34556 89
imp 34557 89
all 34558
imp 34559 89
imp 34560 4661
imp 34561 89
imp 34562 89
all 34563
imp 34564 89
= 33917 0
imp 34566 983
= 64 33965
imp 34568 89
imp 2472 34569
imp 34570 89
imp 34571 89
all 34572
imp 34573 89
imp 34566 89
imp 34575 2480
imp 1611 34576
imp 34577 89
imp 34574 34578
imp 34579 89
imp 34580 89
imp 34567 34581
imp 34582 89
imp 34583 89
imp 4094 34584
imp 34585 89
imp 34586 89
all 34587
imp 34588 89
imp 4132 34589
imp 34590 4136
imp 34591 89
imp 34592 4694
imp 34565 34593
imp 34524 34594
all 34595
all 34596
all 34597
+ 3866 142
spec 4701 34599 6628
spec 34598 542 34600
spec 34484 5 34601
spec 34371 127 34602
spec 34294 1 34603
mp 33908 34604 6628
+ 3866 591
s 34599
= 33838 1
* 394 542
+ 142 34609
+ 51 34610
= 1 34156
= 34156 1
+ 34610 51
* 542 549
+ 394 34615
+ 34616 51
= 34617 1
+ 51 34609
+ 142 34619
spec 26119 34609 26120
+ 34609 51
+ 142 34622
+ 34615 51
+ 394 34624
= 34625 2528
+ 34615 1
+ 1 34615
= 34627 34628
spec 15 34609 6628
spec 34629 51 34630
refl 34623
law 34632
subst 34626 34622 34619 34631 34633
+ 34616 1
+ 394 34627
= 34635 34636
+ 23147 1
= 34638 24083
all 34639
spec 23 142 6628
spec 34640 34609 34641
spec 34637 51 34642
subst 34618 34623 34620 34634 34643
subst 34618 34620 34611 34621 34644
s 34610
= 1 34617
+ 34610 0
s 34648
+ 34616 0
s 34650
= 34651 208
add0 34610
law 34653
refl 34649
law 34655
subst 34652 34648 34610 34654 34656
addS 34610 0
law 34658
subst 34618 34649 34646 34657 34659
refl 34614
law 34661
subst 34647 34614 34646 34660 34662
= 34156 208
= 34155 1
+ 34609 142
spec 34629 142 34630
= 34155 12440
spec 25700 394 25701
refl 34599
law 34670
subst 34668 3866 34609 34669 34671
subst 34665 34666 34610 34667 34672
refl 34607
law 34674
subst 34664 34599 34610 34673 34675
subst 34613 34646 34614 34663 34676
subst 34613 34614 34611 34645 34677
subst 34612 34607 34611 34678 34675
+ 34609 9910
+ 34615 26102
= 34681 1
+ 51 34666
+ 34615 394
+ 51 34684
= 34685 246
refl 34683
law 34687
subst 34686 34666 34610 34667 34688
+ 34615 246
+ 51 34627
= 34690 34691
* 549 720
+ 34693 8
+ 34693 1
+ 5 34695
= 34694 34696
all 34697
spec 34 34609 6628
spec 34698 51 34699
spec 34692 142 34700
subst 34682 34683 34611 34689 34701
+ 34609 591
+ 34615 593
= 34704 34627
refl 34703
law 34706
subst 34705 591 9910 12462 34707
+ 1 593
= 33838 34709
refl 34606
law 34711
subst 34710 3866 34609 34669 34712
subst 34608 34703 34680 34708 34713
subst 34608 34680 34611 34702 34714
subst 34608 34611 34607 34679 34715
subst 29063 34606 34607 34716 6628
mp 34223 34605 34717
subst 28302 34606 34607 34716 6628
mp 34183 34718 34719
subst 10054 8 17 34154 34720
mp 33902 6628 34721
intro 34722
gen 34723
mp 33867 33901 34724
intro 34725
dne 34726
mp 37 6628 34727
intro 34728
gen 34729
mp 33791 33837 34730
intro 34731
dne 34732
intro 34733
intro 34734
gen 34735
gen 34736
intro 34737
intro 34738
gen 34739
mp 33603 33747 34740
gen 34741
gen 34742
mp 4872 33551 34743
intro 34744
= 268 475
imp 34746 89
all 34747
imp 34748 89
imp 34749 89
= 59 3510
imp 34751 89
all 34752
imp 34753 89
imp 34754 89
= 4705 0
imp 34756 983
= 64 34599
imp 34758 89
imp 1290 34759
imp 34760 89
imp 34761 89
all 34762
imp 34763 89
imp 34756 89
imp 34765 2407
imp 2405 34766
imp 34767 89
imp 34764 34768
imp 34769 89
imp 34770 89
imp 34757 34771
imp 34772 89
imp 34773 89
imp 2392 34774
imp 34775 89
imp 34776 89
all 34777
imp 34778 89
imp 1049 34779
imp 34780 2425
imp 34781 89
imp 34782 206
all 34783
imp 34755 34784
spec 2750 3285 6628
spec 34785 17 34786
imp 665 201
imp 3566 34788
spec 8092 17 8093
spec 34789 1 34790
mp 453 34791 6628
imp 207 665
imp 2367 34793
spec 991 17 6628
spec 34794 1 34795
= 268 378
imp 34797 89
all 34798
imp 34799 89
= 2363 3509
imp 34801 89
all 34802
imp 34803 89
+ 3509 5
= 2363 34805
imp 34806 89
all 34807
imp 34808 89
imp 34809 2367
imp 34804 34810
= 2475 18
imp 34812 89
all 34813
imp 34814 89
imp 34815 2479
imp 2560 34816
all 34817
spec 3364 17 6628
spec 34818 69 34819
spec 34811 1 34820
= 69 69
spec 34798 5 6628
refl 69
law 34824
mp 34822 34823 34825
intro 34826
mp 34800 34821 34827
mp 34749 34828 6628
mp 796 34796 34829
spec 10626 1 10627
mp 259 34831 6628
mp 7340 34832 7972
intro 34833
mp 207 34830 34834
mp 136 34792 34835
mp 195 8087 34836
intro 34837
mp 34750 34787 34838
intro 34839
intro 34840
gen 34841
gen 34842
gen 34843
mp 4737 34745 34844
intro 34845
= 17 150
imp 29751 5178
imp 34848 89
imp 34849 89
all 34850
= 127 148
= 1 1931
spec 12441 17 12442
refl 148
law 34855
subst 34853 148 28358 34854 34856
imp 3729 3723
imp 2349 3723
imp 10172 2352
imp 34860 89
imp 34861 89
all 34862
imp 34863 89
imp 34864 14154
imp 34865 89
imp 34866 89
imp 34859 34867
imp 34868 89
imp 34869 89
imp 34858 34870
imp 34871 89
imp 34872 89
all 34873
imp 34874 89
imp 4001 34875
imp 4003 1789
imp 34877 89
imp 34876 34878
imp 34879 89
imp 29478 2393
imp 3761 29481
imp 34882 89
imp 34883 89
all 34884
imp 34885 89
imp 29487 3810
imp 3711 34887
imp 34888 89
imp 34886 34889
imp 34890 89
imp 34891 89
imp 34881 34892
imp 34893 89
imp 34894 89
imp 3730 34895
imp 34896 89
imp 34897 89
all 34898
imp 34899 89
imp 4001 34900
imp 34901 4005
imp 34902 89
* 1783 17
= 34904 0
imp 34905 1789
* 1976 127
= 64 34907
imp 34908 89
imp 5156 34909
imp 34910 89
imp 34911 89
all 34912
imp 34913 89
imp 34905 89
imp 34915 3810
imp 3711 34916
imp 34917 89
imp 34914 34918
imp 34919 89
imp 34920 89
imp 34906 34921
imp 34922 89
imp 34923 89
imp 5142 34924
imp 34925 89
imp 34926 89
all 34927
imp 34928 89
imp 4001 34929
imp 34930 5175
imp 34931 89
= 34907 0
imp 34933 3723
* 1941 142
= 64 34935
imp 34936 89
imp 33431 34937
imp 34938 89
imp 34939 89
all 34940
imp 34941 89
imp 34933 89
imp 34943 5860
imp 5854 34944
imp 34945 89
imp 34942 34946
imp 34947 89
imp 34948 89
imp 34934 34949
imp 34950 89
imp 34951 89
imp 33416 34952
imp 34953 89
imp 34954 89
all 34955
imp 34956 89
imp 3722 34957
imp 5876 1789
imp 34959 89
imp 34958 34960
imp 34961 89
imp 5830 1789
imp 29838 1789
imp 12221 29841
imp 34965 89
imp 34966 89
all 34967
imp 34968 89
imp 29847 5860
imp 5854 34970
imp 34971 89
imp 34969 34972
imp 34973 89
imp 34974 89
imp 34964 34975
imp 34976 89
imp 34977 89
imp 34963 34978
imp 34979 89
imp 34980 89
all 34981
imp 34982 89
imp 3722 34983
imp 5876 2393
imp 34985 89
imp 34984 34986
imp 34987 89
imp 5845 2396
imp 34989 89
imp 34990 89
all 34991
imp 34992 89
imp 34993 5979
imp 34994 89
imp 34995 89
imp 2394 34996
imp 34997 89
imp 34998 89
imp 5831 34999
imp 35000 89
imp 35001 89
all 35002
imp 35003 89
imp 3722 35004
imp 35005 5878
imp 35006 89
imp 35007 21347
imp 34988 35008
imp 34962 35009
= 34935 0
imp 35011 5489
* 2070 394
= 64 35013
imp 35014 89
imp 30201 35015
imp 35016 89
imp 35017 89
all 35018
imp 35019 89
imp 35011 89
imp 35021 12030
imp 12029 35022
imp 35023 89
imp 35020 35024
imp 35025 89
imp 35026 89
imp 35012 35027
imp 35028 89
imp 35029 89
imp 30187 35030
imp 35031 89
imp 35032 89
all 35033
imp 35034 89
imp 6866 35035
imp 35036 30220
imp 35037 89
imp 29925 2349
imp 12476 29928
imp 35040 89
imp 35041 89
all 35042
imp 35043 89
imp 29934 12030
imp 12029 35045
imp 35046 89
imp 35044 35047
imp 35048 89
imp 35049 89
imp 35039 35050
imp 35051 89
imp 35052 89
imp 12465 35053
imp 35054 89
imp 35055 89
all 35056
imp 35057 89
imp 6866 35058
imp 35059 12498
imp 35060 89
imp 12050 19830
imp 35061 35062
imp 35038 35063
all 35064
= 35013 0
imp 35066 2393
* 2892 542
= 64 35068
imp 35069 89
imp 12549 35070
imp 35071 89
imp 35072 89
all 35073
imp 35074 89
imp 35066 89
imp 35076 12559
imp 5624 35077
imp 35078 89
imp 35075 35079
imp 35080 89
imp 35081 89
imp 35067 35082
imp 35083 89
imp 35084 89
imp 12535 35085
imp 35086 89
imp 35087 89
all 35088
imp 35089 89
imp 12529 35090
imp 35091 12577
imp 35092 89
imp 29991 2349
imp 11177 29994
imp 35095 89
imp 35096 89
all 35097
imp 35098 89
imp 30000 12559
imp 5624 35100
imp 35101 89
imp 35099 35102
imp 35103 89
imp 35104 89
imp 35094 35105
imp 35106 89
imp 35107 89
imp 15139 35108
imp 35109 89
imp 35110 89
all 35111
imp 35112 89
imp 12529 35113
imp 35114 15161
imp 35115 89
imp 12604 3978
imp 35116 35117
imp 35093 35118
all 35119
all 35120
* 2892 142
= 35122 0
imp 35123 2393
* 1846 394
= 64 35125
imp 35126 89
imp 5728 35127
imp 35128 89
imp 35129 89
all 35130
imp 35131 89
imp 35123 89
imp 35133 5687
imp 5681 35134
imp 35135 89
imp 35132 35136
imp 35137 89
imp 35138 89
imp 35124 35139
imp 35140 89
imp 35141 89
imp 5714 35142
imp 35143 89
imp 35144 89
all 35145
imp 35146 89
imp 5635 35147
imp 35148 5747
imp 35149 89
= 2892 0
imp 35151 2349
= 64 1846
imp 35153 89
imp 5770 35154
imp 35155 89
imp 35156 89
all 35157
imp 35158 89
imp 35151 89
imp 35160 5687
imp 5681 35161
imp 35162 89
imp 35159 35163
imp 35164 89
imp 35165 89
imp 35152 35166
imp 35167 89
imp 35168 89
imp 5756 35169
imp 35170 89
imp 35171 89
all 35172
imp 35173 89
imp 5635 35174
imp 35175 5789
imp 35176 89
imp 12388 2710
imp 35178 89
imp 35179 89
all 35180
imp 35181 89
imp 2675 5687
imp 5681 35183
imp 35184 89
imp 35182 35185
imp 35186 89
imp 35187 89
imp 2694 35188
imp 35189 89
imp 35190 89
imp 12687 35191
imp 35192 89
imp 35193 89
all 35194
imp 35195 89
imp 5635 35196
imp 35197 12712
imp 35198 89
imp 35199 3978
imp 35177 35200
imp 35150 35201
all 35202
all 35203
all 35204
imp 207 35205
imp 29487 35206
imp 28514 3905
imp 35208 89
imp 35209 89
all 35210
imp 35211 89
imp 3874 12845
imp 12366 35213
imp 35214 89
imp 35212 35215
imp 35216 89
imp 35217 89
imp 3903 35218
imp 35219 89
imp 35220 89
imp 28500 35221
imp 35222 89
imp 35223 89
all 35224
imp 35225 89
imp 12814 35226
imp 35227 28536
imp 35228 89
imp 12834 3927
imp 35230 89
imp 35231 89
all 35232
imp 35233 89
imp 3724 12845
imp 12366 35235
imp 35236 89
imp 35234 35237
imp 35238 89
imp 35239 89
imp 3925 35240
imp 35241 89
imp 35242 89
imp 12820 35243
imp 35244 89
imp 35245 89
all 35246
imp 35247 89
imp 12814 35248
imp 35249 12863
imp 35250 89
imp 12814 32688
imp 35252 12902
imp 35253 89
imp 35254 3978
imp 35251 35255
imp 35229 35256
all 35257
all 35258
all 35259
imp 207 35260
imp 984 35261
all 35262
spec 4027 394 6628
spec 35263 1189 35264
spec 35207 5 35265
mp 29458 35266 31277
imp 23775 259
spec 1765 542 6628
spec 35268 5 35269
mp 2121 35270 6628
mp 255 14551 35271
mp 9015 35272 14553
intro 35273
mp 984 35267 35274
spec 35121 127 35275
spec 35065 17 35276
spec 35010 142 35277
imp 33431 4341
imp 35279 89
imp 35280 89
all 35281
imp 35282 89
imp 35283 29414
imp 35284 89
imp 35285 89
imp 20055 35286
imp 35287 89
imp 35288 89
imp 33416 35289
imp 35290 89
imp 35291 89
all 35292
imp 35293 89
imp 3722 35294
imp 35295 34960
imp 35296 89
s 34935
+ 35298 1
= 35299 3140
imp 35300 89
all 35301
imp 35302 89
+ 3145 34935
= 17 35304
imp 35305 89
all 35306
imp 35307 89
imp 35308 89
imp 35303 35309
imp 35310 89
imp 35311 89
imp 3137 35312
imp 35313 89
imp 35314 89
imp 1134 35315
imp 35316 89
imp 35317 89
all 35318
imp 35319 89
imp 35320 89
all 35321
imp 35322 89
imp 29785 119
imp 3013 35324
imp 29832 119
imp 18071 35326
all 35327
spec 1781 1189 6628
spec 35328 1 35329
spec 35325 1546 35330
mp 29751 35331 6628
* 2070 127
s 35333
+ 35334 1
= 35335 2988
imp 35336 89
all 35337
imp 35338 89
+ 2993 35333
= 17 35340
imp 35341 89
all 35342
imp 35343 89
imp 35344 89
imp 35339 35345
imp 35346 89
imp 35347 89
imp 2985 35348
imp 35349 89
imp 35350 89
imp 1134 35351
imp 35352 89
imp 35353 89
all 35354
imp 35355 89
imp 35356 89
all 35357
imp 35358 89
imp 23775 35359
spec 1709 542 6628
spec 35360 5 35361
mp 2121 35362 6628
mp 35323 35332 35363
subst 35297 1 1546 35364 6628
mp 34932 35278 35365
mp 34903 35366 6628
mp 34880 35367 6628
subst 10054 28358 148 34857 35368
intro 35369
mp 5177 6628 6628
intro 35371
intro 35372
mp 34848 6628 35373
intro 35374
dne 35375
mp 5177 35370 35376
intro 35377
mp 29751 6628 6628
intro 35379
intro 35380
mp 34848 6628 35381
intro 35382
dne 35383
mp 29751 35378 35384
intro 35385
mp 34849 35386 6628
mp 34852 6628 35387
intro 35388
gen 35389
mp 34851 6628 35390
intro 35391
dne 35392
intro 35393
mp 4598 6628 6628
intro 35395
intro 35396
mp 4600 6628 35397
intro 35398
dne 35399
mp 4598 35394 35400
intro 35401
mp 4550 6628 6628
intro 35403
intro 35404
mp 4600 6628 35405
intro 35406
dne 35407
mp 4550 35402 35408
intro 35409
mp 4601 35410 6628
mp 34847 6628 35411
intro 35412
gen 35413
mp 4603 6628 35414
intro 35415
dne 35416
intro 35417
intro 35418
intro 35419
gen 35420
gen 35421
gen 35422
gen 35423
gen 35424
mp 4702 34846 35425
intro 35426
imp 4550 4661
imp 35428 89
imp 35429 89
all 35430
imp 15036 10054
imp 34880 35432
imp 35007 119
imp 5995 35434
all 35435
spec 4449 1 6628
spec 4448 142 35437
spec 35436 127 35438
spec 35433 17 35439
imp 10172 4341
imp 35441 89
imp 35442 89
all 35443
imp 35444 89
imp 35445 4784
imp 35446 89
imp 35447 89
imp 20055 35448
imp 35449 89
imp 35450 89
imp 34858 35451
imp 35452 89
imp 35453 89
all 35454
imp 35455 89
imp 4001 35456
imp 35457 34878
imp 35458 89
imp 5620 3524
imp 1968 35460
imp 23775 119
imp 2943 35462
all 35463
spec 1781 394 6628
spec 35464 5 35465
spec 35461 1 35466
mp 2003 35467 6628
mp 4550 35468 6628
subst 35459 5 1 35469 6628
mp 4598 35440 35470
mp 4660 35471 6628
intro 35472
mp 4660 6628 6628
intro 35474
intro 35475
mp 35428 6628 35476
intro 35477
dne 35478
mp 4660 35473 35479
intro 35480
mp 35428 6628 35405
intro 35482
dne 35483
mp 4550 35481 35484
intro 35485
mp 35429 35486 6628
mp 33902 6628 35487
intro 35488
gen 35489
mp 35431 6628 35490
intro 35491
dne 35492
intro 35493
mp 4487 6628 6628
intro 35495
intro 35496
mp 4489 6628 35497
intro 35498
dne 35499
mp 4487 35494 35500
intro 35501
mp 4461 6628 6628
intro 35503
intro 35504
mp 4489 6628 35505
intro 35506
dne 35507
mp 4461 35502 35508
intro 35509
mp 4490 35510 6628
mp 37 6628 35511
intro 35512
gen 35513
mp 4492 6628 35514
intro 35515
dne 35516
intro 35517
intro 35518
gen 35519
gen 35520
gen 35521
gen 35522
mp 4526 35427 35523
intro 35524
mp 4441 6628 6628
intro 35526
intro 35527
mp 4443 6628 35528
intro 35529
dne 35530
mp 2802 35531 6628
subst 847 1 0 35532 6731
mp 2803 6628 6628
intro 35534
intro 35535
mp 2805 6628 35536
intro 35537
dne 35538
mp 2802 35539 6628
subst 3524 0 1 35533 35540
mp 119 6628 35541
intro 35542
imp 2507 3927
imp 35544 89
imp 35545 89
all 35546
imp 35547 89
imp 3724 2480
imp 1611 35549
imp 35550 89
imp 35548 35551
imp 35552 89
imp 35553 89
imp 3731 35554
imp 35555 89
imp 35556 89
imp 4462 35557
imp 35558 89
imp 35559 89
all 35560
imp 35561 89
imp 2472 3927
imp 35563 89
imp 35564 89
all 35565
imp 35566 89
imp 35567 35551
imp 35568 89
imp 35569 89
imp 5007 35570
imp 35571 89
imp 35572 89
imp 4094 35573
imp 35574 89
imp 35575 89
all 35576
imp 35577 89
imp 35578 3524
imp 35562 35579
imp 5285 12689
imp 35581 89
imp 35582 89
all 35583
imp 35584 89
imp 12695 2720
imp 2674 35586
imp 35587 89
imp 35585 35588
imp 35589 89
imp 35590 89
imp 5490 35591
imp 35592 89
imp 35593 89
imp 5271 35594
imp 35595 89
imp 35596 89
all 35597
imp 35598 89
imp 2708 12689
imp 35600 89
imp 35601 89
all 35602
imp 35603 89
imp 35604 35588
imp 35605 89
imp 35606 89
imp 5508 35607
imp 35608 89
imp 35609 89
imp 2693 35610
imp 35611 89
imp 35612 89
all 35613
imp 35614 89
imp 35615 119
imp 35599 35616
all 35617
imp 3800 2396
imp 35619 89
imp 35620 89
all 35621
imp 35622 89
imp 2406 3810
imp 3711 35624
imp 35625 89
imp 35623 35626
imp 35627 89
imp 35628 89
imp 2534 35629
imp 35630 89
imp 35631 89
imp 3786 35632
imp 35633 89
imp 35634 89
all 35635
imp 35636 89
imp 3961 2396
imp 35638 89
imp 35639 89
all 35640
imp 35641 89
imp 35642 35626
imp 35643 89
imp 35644 89
imp 2394 35645
imp 35646 89
imp 35647 89
imp 3947 35648
imp 35649 89
imp 35650 89
all 35651
imp 35652 89
imp 35653 119
imp 35637 35654
all 35655
all 35656
spec 4422 17 6628
spec 35657 127 35658
spec 35618 5 35659
spec 35580 1 35660
mp 2801 6628 6628
intro 35662
intro 35663
mp 2805 6628 35664
intro 35665
dne 35666
mp 2768 35667 6628
mp 2800 35661 35668
mp 4440 6628 6628
intro 35670
intro 35671
mp 4443 6628 35672
intro 35673
dne 35674
mp 2768 35675 6628
mp 4439 35669 35676
mp 119 6628 35677
intro 35678
mp 2802 35543 35679
intro 35680
dne 35681
intro 35682
intro 35683
gen 35684
gen 35685
gen 35686
gen 35687
mp 4450 35525 35688
intro 35689
imp 5285 2710
imp 35691 89
imp 35692 89
all 35693
imp 35694 89
imp 35695 2723
imp 35696 89
imp 35697 89
imp 2770 35698
imp 35699 89
imp 35700 89
imp 5271 35701
imp 35702 89
imp 35703 89
all 35704
= 2549 394
imp 35706 89
imp 2663 35707
imp 35708 89
imp 35709 89
all 35710
imp 35711 89
imp 2675 11364
imp 2674 35713
imp 35714 89
imp 35712 35715
imp 35716 89
imp 35717 89
imp 2633 35718
imp 35719 89
imp 35720 89
imp 2632 35721
imp 35722 89
= 1291 542
imp 35724 89
imp 5156 35725
imp 35726 89
imp 35727 89
all 35728
imp 35729 89
= 3769 127
imp 35731 89
all 35732
imp 35733 89
imp 35734 89
imp 3724 35735
imp 3711 35736
imp 35737 89
imp 35730 35738
imp 35739 89
imp 35740 89
imp 33397 35741
imp 35742 89
imp 35743 89
imp 5142 35744
imp 35745 89
imp 3761 3927
imp 35747 89
imp 35748 89
all 35749
imp 35750 89
imp 35751 3935
imp 35752 89
imp 35753 89
imp 3731 35754
imp 35755 89
imp 35756 89
imp 3730 35757
imp 35758 89
= 142 127
imp 35759 35760
imp 35746 35761
= 4889 549
imp 35763 89
imp 33431 35764
imp 35765 89
imp 35766 89
all 35767
imp 35768 89
= 5855 142
imp 35770 89
all 35771
imp 35772 89
imp 35773 89
imp 12695 35774
imp 5854 35775
imp 35776 89
imp 35769 35777
imp 35778 89
imp 35779 89
imp 33417 35780
imp 35781 89
imp 35782 89
imp 33416 35783
imp 35784 89
= 394 5
imp 32255 35786
imp 35785 35787
all 35788
imp 10618 5489
imp 30201 32759
imp 35791 89
imp 35792 89
all 35793
imp 35794 89
imp 35795 32772
imp 35796 89
imp 35797 89
imp 35790 35798
imp 35799 89
imp 35800 89
imp 30187 35801
imp 35802 89
= 542 5
imp 32314 35804
imp 35803 35805
all 35806
all 35807
imp 13081 2393
imp 12549 32824
imp 35810 89
imp 35811 89
all 35812
imp 35813 89
imp 35814 32837
imp 35815 89
imp 35816 89
imp 35809 35817
imp 35818 89
imp 35819 89
imp 12535 35820
imp 35821 89
imp 12356 13098
imp 35823 89
imp 35824 89
all 35825
imp 35826 89
imp 13104 12559
imp 5624 35828
imp 35829 89
imp 35827 35830
imp 35831 89
imp 35832 89
imp 13082 35833
imp 35834 89
imp 35835 89
imp 12580 35836
imp 35837 89
imp 35838 2732
imp 35822 35839
all 35840
all 35841
all 35842
imp 5728 2665
imp 35844 89
imp 35845 89
all 35846
imp 35847 89
imp 2675 32924
imp 5681 35849
imp 35850 89
imp 35848 35851
imp 35852 89
imp 35853 89
imp 2633 35854
imp 35855 89
imp 35856 89
imp 5714 35857
imp 35858 89
imp 35193 2732
imp 35859 35860
all 35861
all 35862
all 35863
all 35864
spec 2739 394 6628
spec 35865 142 35866
spec 35843 127 35867
spec 35808 5 35868
spec 35789 17 35869
spec 35762 1 35870
mp 35723 35871 6628
mp 35703 35872 6628
mp 33902 6628 35873
intro 35874
gen 35875
mp 35705 6628 35876
intro 35877
dne 35878
mp 37 6628 35879
intro 35880
gen 35881
mp 4400 6628 35882
intro 35883
dne 35884
intro 35885
intro 35886
gen 35887
gen 35888
gen 35889
gen 35890
mp 4423 35690 35891
intro 35892
imp 1752 89
all 35894
spec 1713 5 6628
imp 4520 89
all 35897
imp 35898 89
imp 2768 2382
imp 35900 4442
imp 35901 89
imp 35902 89
all 35903
spec 2430 5 11999
imp 4550 5307
imp 35906 89
imp 35907 89
all 35908
imp 35909 89
imp 35910 89
all 35911
imp 35912 89
spec 35911 1 6628
imp 1876 1561
imp 35915 89
imp 35916 89
imp 1134 35917
imp 35918 89
imp 35919 89
all 35920
imp 35921 89
imp 35922 89
all 35923
imp 35924 89
imp 35925 35903
imp 35926 89
spec 4518 5 6628
mp 35925 6628 6628
mp 35902 35929 6628
intro 35930
mp 35927 35928 35931
intro 35932
mp 4520 35914 35933
intro 35934
mp 35913 6628 35935
intro 35936
gen 35937
mp 35904 35905 35938
intro 35939
dne 35940
mp 35899 6628 35941
intro 35942
gen 35943
mp 35895 35896 35944
intro 35945
dne 35946
gen 35947
gen 35948
mp 4382 35893 35949
intro 35950
imp 2199 2349
imp 2781 4309
imp 35953 89
imp 35954 89
all 35955
imp 35956 89
imp 4315 2368
imp 2361 35958
imp 35959 89
imp 35957 35960
imp 35961 89
imp 35962 89
imp 35952 35963
imp 35964 89
imp 35965 89
imp 2769 35966
imp 35967 89
imp 35968 89
all 35969
imp 35970 89
imp 2768 35971
imp 35972 2804
imp 35973 89
imp 2472 4309
imp 35975 89
imp 35976 89
all 35977
imp 35978 89
imp 4315 2480
imp 1611 35980
imp 35981 89
imp 35979 35982
imp 35983 89
imp 35984 89
imp 4307 35985
imp 35986 89
imp 35987 89
imp 4094 35988
imp 35989 89
imp 35990 89
all 35991
imp 35992 89
imp 4132 35993
imp 35994 4136
imp 35995 89
imp 35996 206
spec 4337 17 6628
spec 35997 5 35998
imp 1725 119
imp 2260 36000
all 36001
spec 1781 0 6628
spec 36002 1 36003
spec 36001 51 36004
mp 1725 36005 6628
mp 1663 36006 6628
subst 4487 1 51 36007 6628
mp 35974 35999 36008
intro 36009
mp 4363 6628 6628
intro 36011
intro 36012
mp 4365 6628 36013
intro 36014
dne 36015
mp 4363 36010 36016
intro 36017
mp 1725 6628 6628
intro 36019
intro 36020
mp 4365 6628 36021
intro 36022
dne 36023
mp 1725 36018 36024
intro 36025
mp 4366 36026 6628
mp 983 6628 36027
intro 36028
gen 36029
mp 4368 6628 36030
intro 36031
dne 36032
intro 36033
gen 36034
gen 36035
mp 4372 35951 36036
intro 36037
mp 2424 6628 6628
intro 36039
intro 36040
mp 4334 6628 36041
intro 36042
dne 36043
mp 2423 36044 6628
mp 206 6628 36045
intro 36046
imp 1586 4309
imp 36048 89
imp 36049 89
all 36050
imp 36051 89
imp 36052 35960
imp 36053 89
imp 36054 89
imp 4307 36055
imp 36056 89
imp 36057 89
imp 2348 36058
imp 36059 89
imp 36060 89
all 36061
imp 36062 89
imp 36063 206
spec 4331 5 6628
spec 36064 1 36065
mp 4333 6628 6628
intro 36067
intro 36068
mp 4334 6628 36069
intro 36070
dne 36071
mp 1049 36072 6628
mp 4329 36066 36073
mp 206 6628 36074
intro 36075
mp 2423 36047 36076
intro 36077
dne 36078
intro 36079
gen 36080
gen 36081
mp 4338 36038 36082
intro 36083
imp 11779 89
spec 2745 1 6628
spec 2744 51 36086
spec 125 1 6628
spec 124 51 36088
spec 1629 1 6628
mp 1628 36090 6628
mp 845 36089 36091
mp 11779 6628 36092
intro 36093
mp 1631 36087 36094
mp 4331 6628 36095
intro 36096
spec 4305 1 6628
spec 4304 51 36098
mp 11779 36099 6628
mp 4331 6628 36100
intro 36101
mp 36085 36097 36102
intro 36103
dne 36104
gen 36105
mp 4332 36084 36106
intro 36107
imp 4398 2533
imp 2731 2693
all 36110
imp 14162 3947
all 36112
all 36113
spec 2626 127 6628
spec 36114 17 36115
spec 36111 5 36116
spec 36109 1 36117
mp 2379 36118 6628
mp 2347 36119 6628
mp 983 6628 36120
intro 36121
gen 36122
mp 2381 6628 36123
intro 36124
dne 36125
intro 36126
gen 36127
intro 36128
gen 36129
gen 36130
mp 4306 36108 36131
intro 36132
* 3509 17
= 36134 1
* 69 127
* 378 142
= 36137 1
* 27814 127
= 23269 3081
+ 3837 1
= 36141 542
imp 36142 89
all 36143
imp 36144 89
imp 36145 1789
= 1791 3836
imp 36147 89
all 36148
imp 36149 89
= 1796 4251
= 184 25124
imp 36152 89
all 36153
imp 36154 89
imp 36155 1649
all 36156
all 36157
s 25047
* 36159 5
s 36160
= 1807 36161
imp 36162 89
all 36163
imp 36164 89
* 1 36161
+ 36166 394
= 17 36167
imp 36168 89
all 36169
imp 36170 89
imp 36171 89
imp 36165 36172
imp 36173 89
imp 36174 89
imp 36158 36175
imp 36176 89
imp 36177 89
imp 1134 36178
imp 36179 89
imp 36180 89
all 36181
imp 36182 89
imp 36183 89
all 36184
imp 36185 89
imp 36186 1909
imp 36187 89
imp 36188 89
imp 36151 36189
imp 36190 89
imp 36191 89
all 36192
imp 36193 89
imp 36194 89
all 36195
imp 36196 89
imp 36197 89
all 36198
imp 36199 89
imp 36200 89
all 36201
imp 36202 89
imp 36150 36203
imp 36204 89
imp 36146 36205
imp 36206 89
= 23279 4146
+ 1933 1797
= 184 36209
imp 36210 89
all 36211
imp 36212 89
imp 36213 1649
all 36214
all 36215
s 3828
* 36217 5
s 36218
= 592 36219
imp 36220 89
all 36221
imp 36222 89
* 1 36219
+ 36224 142
= 17 36225
imp 36226 89
all 36227
imp 36228 89
imp 36229 89
imp 36223 36230
imp 36231 89
imp 36232 89
imp 36216 36233
imp 36234 89
imp 36235 89
imp 1134 36236
imp 36237 89
imp 36238 89
all 36239
imp 36240 89
imp 36241 89
all 36242
imp 36243 89
* 70 142
= 36245 5
imp 5620 36246
imp 2838 36247
imp 36244 36248
imp 36208 36249
imp 36207 36250
+ 4260 1
= 36252 549
imp 36253 89
all 36254
imp 36255 89
imp 36256 3723
= 3725 4259
imp 36258 89
all 36259
imp 36260 89
= 12754 36209
+ 5642 1799
= 184 36263
imp 36264 89
all 36265
imp 36266 89
imp 36267 1649
all 36268
all 36269
s 4160
* 36271 5
s 36272
= 1807 36273
imp 36274 89
all 36275
imp 36276 89
* 1 36273
+ 36278 394
= 17 36279
imp 36280 89
all 36281
imp 36282 89
imp 36283 89
imp 36277 36284
imp 36285 89
imp 36286 89
imp 36270 36287
imp 36288 89
imp 36289 89
imp 1134 36290
imp 36291 89
imp 36292 89
all 36293
imp 36294 89
imp 36295 89
all 36296
imp 36297 89
* 59 1361
= 36299 17
imp 36300 89
imp 1900 36301
imp 36302 89
imp 36303 89
imp 12779 36304
imp 36305 89
imp 36306 89
imp 36298 36307
imp 36308 89
imp 36309 89
imp 36262 36310
imp 36311 89
imp 36312 89
all 36313
imp 36314 89
imp 36315 89
all 36316
imp 36317 89
imp 36318 89
all 36319
imp 36320 89
imp 36321 89
all 36322
imp 36323 89
imp 36261 36324
imp 36325 89
imp 36257 36326
imp 36327 89
+ 542 549
= 36329 3836
= 184 4168
imp 36331 89
all 36332
imp 36333 89
imp 36334 1649
all 36335
all 36336
s 4251
* 36338 5
s 36339
= 1807 36340
imp 36341 89
all 36342
imp 36343 89
* 1 36340
+ 36345 394
= 17 36346
imp 36347 89
all 36348
imp 36349 89
imp 36350 89
imp 36344 36351
imp 36352 89
imp 36353 89
imp 36337 36354
imp 36355 89
imp 36356 89
imp 1134 36357
imp 36358 89
imp 36359 89
all 36360
imp 36361 89
imp 36362 89
all 36363
imp 36364 89
imp 23775 2123
imp 2121 36366
imp 36365 36367
imp 36330 36368
imp 36328 36369
all 36370
+ 36217 1
= 36372 720
imp 36373 89
all 36374
imp 36375 89
imp 36376 5489
= 5826 3828
imp 36378 89
all 36379
imp 36380 89
= 12947 4168
+ 8695 5642
= 184 36383
imp 36384 89
all 36385
imp 36386 89
imp 36387 1649
all 36388
all 36389
s 25124
* 36391 5
s 36392
= 1807 36393
imp 36394 89
all 36395
imp 36396 89
* 1 36393
+ 36398 394
= 17 36399
imp 36400 89
all 36401
imp 36402 89
imp 36403 89
imp 36397 36404
imp 36405 89
imp 36406 89
imp 36390 36407
imp 36408 89
imp 36409 89
imp 1134 36410
imp 36411 89
imp 36412 89
all 36413
imp 36414 89
imp 36415 89
all 36416
imp 36417 89
* 59 1797
= 36419 17
imp 36420 89
imp 1900 36421
imp 36422 89
imp 36423 89
imp 12972 36424
imp 36425 89
imp 36426 89
imp 36418 36427
imp 36428 89
imp 36429 89
imp 36382 36430
imp 36431 89
imp 36432 89
all 36433
imp 36434 89
imp 36435 89
all 36436
imp 36437 89
imp 36438 89
all 36439
imp 36440 89
imp 36441 89
all 36442
imp 36443 89
imp 36381 36444
imp 36445 89
imp 36377 36446
imp 36447 89
+ 549 720
= 36449 4259
= 184 25047
imp 36451 89
all 36452
imp 36453 89
imp 36454 1649
all 36455
all 36456
s 36209
* 36458 5
s 36459
= 1807 36460
imp 36461 89
all 36462
imp 36463 89
* 1 36460
+ 36465 394
= 17 36466
imp 36467 89
all 36468
imp 36469 89
imp 36470 89
imp 36464 36471
imp 36472 89
imp 36473 89
imp 36457 36474
imp 36475 89
imp 36476 89
imp 1134 36477
imp 36478 89
imp 36479 89
all 36480
imp 36481 89
imp 36482 89
all 36483
imp 36484 89
imp 19608 5928
imp 2943 36486
imp 36485 36487
imp 36450 36488
imp 36448 36489
all 36490
all 36491
+ 36338 1
= 36493 1361
imp 36494 89
all 36495
imp 36496 89
imp 36497 10618
= 12015 4251
imp 36499 89
all 36500
imp 36501 89
+ 1845 127
= 36503 25047
+ 13014 8695
= 184 36505
imp 36506 89
all 36507
imp 36508 89
imp 36509 1649
all 36510
all 36511
s 36263
* 36513 5
s 36514
= 1807 36515
imp 36516 89
all 36517
imp 36518 89
* 1 36515
+ 36520 394
= 17 36521
imp 36522 89
all 36523
imp 36524 89
imp 36525 89
imp 36519 36526
imp 36527 89
imp 36528 89
imp 36512 36529
imp 36530 89
imp 36531 89
imp 1134 36532
imp 36533 89
imp 36534 89
all 36535
imp 36536 89
imp 36537 89
all 36538
imp 36539 89
* 59 1933
= 36541 17
imp 36542 89
imp 1900 36543
imp 36544 89
imp 36545 89
imp 20507 36546
imp 36547 89
imp 36548 89
imp 36540 36549
imp 36550 89
imp 36551 89
imp 36504 36552
imp 36553 89
imp 36554 89
all 36555
imp 36556 89
imp 36557 89
all 36558
imp 36559 89
imp 36560 89
all 36561
imp 36562 89
imp 36563 89
all 36564
imp 36565 89
imp 36502 36566
imp 36567 89
imp 36498 36568
imp 36569 89
imp 1900 4222
imp 4220 36571
imp 4196 36572
imp 4159 36573
imp 36570 36574
all 36575
all 36576
all 36577
+ 36458 1
= 36579 1797
imp 36580 89
all 36581
imp 36582 89
imp 36583 1789
= 12530 36209
imp 36585 89
all 36586
imp 36587 89
+ 1808 127
= 36589 4160
+ 13184 13014
= 184 36591
imp 36592 89
all 36593
imp 36594 89
imp 36595 1649
all 36596
all 36597
s 36383
* 36599 5
s 36600
= 1807 36601
imp 36602 89
all 36603
imp 36604 89
* 1 36601
+ 36606 394
= 17 36607
imp 36608 89
all 36609
imp 36610 89
imp 36611 89
imp 36605 36612
imp 36613 89
imp 36614 89
imp 36598 36615
imp 36616 89
imp 36617 89
imp 1134 36618
imp 36619 89
imp 36620 89
all 36621
imp 36622 89
imp 36623 89
all 36624
imp 36625 89
imp 20662 1906
imp 36627 89
imp 36628 89
imp 36626 36629
imp 36630 89
imp 36631 89
imp 36590 36632
imp 36633 89
imp 36634 89
all 36635
imp 36636 89
imp 36637 89
all 36638
imp 36639 89
imp 36640 89
all 36641
imp 36642 89
imp 36643 89
all 36644
imp 36645 89
imp 36588 36646
imp 36647 89
imp 36584 36648
imp 36649 89
imp 1873 2006
imp 36186 36651
imp 36151 36652
imp 36650 36653
all 36654
all 36655
all 36656
all 36657
+ 4169 1
= 36659 542
imp 36660 89
all 36661
imp 36662 89
imp 36663 1789
= 1791 4168
imp 36665 89
all 36666
imp 36667 89
= 1796 25124
+ 13334 13184
= 184 36670
imp 36671 89
all 36672
imp 36673 89
imp 36674 1649
all 36675
all 36676
s 36505
* 36678 5
s 36679
= 1807 36680
imp 36681 89
all 36682
imp 36683 89
* 1 36680
+ 36685 394
= 17 36686
imp 36687 89
all 36688
imp 36689 89
imp 36690 89
imp 36684 36691
imp 36692 89
imp 36693 89
imp 36677 36694
imp 36695 89
imp 36696 89
imp 1134 36697
imp 36698 89
imp 36699 89
all 36700
imp 36701 89
imp 36702 89
all 36703
imp 36704 89
imp 36705 1909
imp 36706 89
imp 36707 89
imp 36669 36708
imp 36709 89
imp 36710 89
all 36711
imp 36712 89
imp 36713 89
all 36714
imp 36715 89
imp 36716 89
all 36717
imp 36718 89
imp 36719 89
all 36720
imp 36721 89
imp 36668 36722
imp 36723 89
imp 36664 36724
imp 36725 89
= 1931 36209
imp 36298 2007
imp 36727 36728
imp 36726 36729
all 36730
all 36731
all 36732
all 36733
all 36734
spec 2016 3081 6628
spec 36735 142 36736
spec 36658 127 36737
spec 36578 394 36738
spec 36492 1 36739
spec 36371 5 36740
spec 36251 17 36741
mp 4250 36742 6628
= 1 4146
spec 30066 142 30067
refl 3081
law 36746
subst 36744 3081 23269 36745 36747
mp 36140 36743 36748
mp 4287 36749 6628
mp 2318 36750 6628
mp 2838 36751 6628
* 5 3637
* 3637 142
= 1 36754
* 3637 1
* 17 268
= 36756 36757
spec 10884 17 10885
spec 36758 127 36759
refl 36139
law 36761
subst 36755 36139 36753 36760 36762
= 36137 4889
refl 36136
law 36765
subst 36764 69 27814 27820 36766
subst 36138 36139 36753 36760 36767
subst 36138 36753 36139 36763 36768
subst 36138 36139 1 36752 36769
= 1 36137
subst 36771 36136 36753 36768 36766
* 3637 5
* 32391 17
= 36774 1
* 17 5467
* 127 3632
= 36777 1
* 127 70
= 2433 36779
* 3415 1
* 142 59
= 36781 36782
all 36783
spec 86 17 6628
spec 36784 5 36785
spec 36780 127 36786
subst 36771 36136 36776 36787 36766
subst 36778 36136 36139 36767 36788
subst 36778 36139 36753 36760 36789
* 17 163
* 127 161
= 36792 268
refl 36791
law 36794
subst 36793 163 5467 10893 36795
* 32391 1
* 127 2363
= 36797 36798
spec 36784 127 36785
spec 36799 5 36800
subst 36775 36791 36776 36796 36801
subst 36775 36776 36753 36790 36802
= 36134 2549
refl 4288
law 36805
subst 36804 378 3637 33726 36806
subst 36135 36773 36753 36803 36807
subst 36135 36753 36136 36772 36808
subst 36135 36136 1 36770 36809
intro 36810
intro 36811
intro 36812
intro 36813
gen 36814
gen 36815
gen 36816
gen 36817
gen 36818
gen 36819
mp 4299 36133 36820
intro 36821
imp 14101 2762
imp 5824 36823
imp 14165 4126
imp 11425 36825
all 36826
imp 5874 1043
imp 10155 36828
all 36829
all 36830
imp 1611 36831
spec 4119 127 6628
spec 36832 17 36833
mp 2361 36834 9404
spec 36827 5 36835
spec 36824 1 36836
mp 1455 36837 6628
imp 14199 14101
imp 4557 36839
imp 14223 14220
imp 1049 36841
all 36842
spec 4124 5 6628
spec 36843 127 36844
spec 36840 1 36845
mp 4132 36846 6628
mp 4138 36847 6628
mp 4113 36838 36848
intro 36849
intro 36850
gen 36851
gen 36852
intro 36853
gen 36854
gen 36855
mp 4145 36822 36856
intro 36857
mp 2422 6628 6628
intro 36859
intro 36860
mp 2426 6628 36861
intro 36862
dne 36863
mp 1049 36864 6628
intro 36865
intro 36866
gen 36867
gen 36868
gen 36869
mp 4125 36858 36870
intro 36871
= 52 17
imp 36873 89
imp 2781 36874
imp 36875 89
imp 36876 89
all 36877
imp 36878 89
= 2363 51
imp 36880 89
all 36881
imp 36882 89
imp 36883 89
imp 984 36884
imp 2361 36885
imp 36886 89
imp 36879 36887
imp 36888 89
imp 36889 89
imp 4339 36890
imp 36891 89
imp 36892 89
imp 2769 36893
imp 36894 89
imp 2349 2393
imp 2507 2352
imp 36897 89
imp 36898 89
all 36899
imp 36900 89
imp 36901 4102
imp 36902 89
imp 36903 89
imp 36896 36904
imp 36905 89
imp 36906 89
imp 4462 36907
imp 36908 89
imp 3977 4126
all 36910
imp 36909 36911
imp 6014 1043
all 36913
imp 14098 36914
all 36915
imp 12044 1043
all 36917
imp 14162 36918
all 36919
all 36920
spec 3268 127 6628
spec 36921 5 36922
spec 36916 17 36923
spec 36912 51 36924
imp 206 2393
imp 2507 4067
imp 36927 89
imp 36928 89
all 36929
imp 36930 89
imp 7375 89
imp 207 36932
imp 1611 36933
imp 36934 89
imp 36931 36935
imp 36936 89
imp 36937 89
imp 36926 36938
imp 36939 89
imp 36940 89
imp 4462 36941
imp 36942 89
imp 2781 36943
imp 1611 36944
imp 2708 4067
imp 36946 89
imp 36947 89
all 36948
imp 36949 89
= 2676 51
imp 36951 89
all 36952
imp 36953 89
imp 36954 89
imp 207 36955
imp 2674 36956
imp 36957 89
imp 36950 36958
imp 36959 89
imp 36960 89
imp 4065 36961
imp 36962 89
imp 36963 89
imp 2693 36964
imp 36965 89
imp 4886 36966
imp 2674 36967
all 36968
spec 4092 127 6628
spec 36969 17 36970
spec 36945 5 36971
mp 2361 36972 6628
mp 1455 36973 6628
mp 36895 36925 36974
spec 36823 1 36975
mp 4113 36976 6628
intro 36977
intro 36978
gen 36979
gen 36980
intro 36981
gen 36982
gen 36983
mp 4120 36872 36984
intro 36985
imp 665 758
imp 2361 36987
spec 11954 17 11955
spec 36988 51 36989
mp 2405 36990 6628
mp 2391 36991 6628
mp 7152 7153 36992
intro 36993
dne 36994
intro 36995
mp 2392 6628 36996
imp 1290 259
imp 1491 259
all 36999
spec 1321 17 6628
spec 7898 17 7903
mp 7896 37002 7905
mp 2405 37003 6628
mp 523 37001 37004
spec 37000 5 37005
spec 36998 1 37006
mp 1317 37007 6628
mp 259 34831 37008
mp 7340 37009 7972
intro 37010
mp 206 37011 6628
intro 37012
dne 37013
intro 37014
mp 4065 6628 37015
imp 53 89
imp 1317 37017
imp 37018 89
spec 4070 1 6628
mp 1317 6628 6628
spec 53 1 6628
mp 53 37021 37022
intro 37023
mp 37019 37020 37024
intro 37025
mp 4072 6628 37026
= 51 17
spec 9190 17 9191
mp 2405 37029 6628
subst 2762 17 51 6628 8838
mp 37028 37030 37031
intro 37032
mp 4076 11330 6628
mp 6412 37033 37034
intro 37035
intro 37036
intro 37037
mp 4079 37027 37038
intro 37039
mp 4082 37016 37040
intro 37041
mp 4085 36997 37042
intro 37043
intro 37044
intro 37045
gen 37046
gen 37047
gen 37048
mp 4093 36986 37049
intro 37050
imp 937 89
imp 12273 89
imp 37053 8397
spec 804 127 6628
spec 37054 17 37055
mp 37052 37056 6628
* 591 17
* 5 313
= 37058 37059
* 17 591
= 18001 37061
* 127 593
= 18002 37063
* 1783 394
* 142 1189
= 37065 37066
= 69 208
imp 37068 89
all 37069
spec 213 59 6628
= 0 59
spec 10626 59 10627
spec 33161 1 33162
mp 255 37074 35271
imp 4461 259
spec 1765 127 6628
spec 37076 1 37077
mp 1900 37078 6628
mp 259 37075 37079
mp 263 37073 37080
subst 11543 59 0 6628 11548
mp 37072 37081 37082
intro 37083
mp 100 37071 37084
* 1976 542
* 394 1783
= 37086 37087
* 37086 208
* 37087 208
= 37089 37090
* 1941 549
* 37092 208
* 542 1976
* 37094 208
= 37093 37095
= 37092 37094
imp 37096 37097
* 2070 720
* 37099 208
= 37100 236
= 37099 5
imp 37101 37102
all 37103
spec 244 37086 6628
spec 37104 37087 37105
spec 37098 1 37106
* 37092 1
* 37094 1
= 37108 37109
* 37092 378
= 37111 1
* 69 542
* 1976 37113
* 37087 69
* 378 549
* 1941 37116
= 37117 1
= 34935 1
* 34904 5
* 37120 394
* 34907 17
* 37122 542
= 37123 1
* 5 3627
* 17 32443
* 5 37126
+ 37125 37127
* 37094 378
= 1 37129
= 37129 1
+ 394 32443
* 37132 27814
+ 542 32468
* 37134 3637
= 37135 1
* 394 27814
* 32443 27814
+ 37137 37138
* 542 3637
* 32468 3637
+ 37140 37141
= 37142 1
+ 37125 37138
* 17 32214
+ 37145 37141
+ 37145 1
= 37146 37147
= 37141 1
* 5 25756
* 394 37150
* 17 10866
* 542 37152
= 37153 1
* 394 25756
* 5 37155
* 542 10866
* 17 37157
= 37158 70
= 37157 1
* 3627 549
* 32214 1
* 127 2676
= 37162 37163
spec 36784 394 36785
spec 37164 549 37165
* 26957 549
* 542 127
* 37168 720
= 37169 32848
= 2676 25657
spec 66 394 6628
spec 37171 17 37172
refl 37167
law 37174
subst 37170 26957 3627 37173 37175
= 1 37169
* 37168 1
* 542 268
= 37178 37179
* 5523 1
* 549 59
= 37181 37182
all 37183
spec 86 394 6628
spec 37184 17 37185
spec 37180 549 37186
subst 37177 37167 37155 37187 37175
subst 37160 37167 37161 37176 37188
subst 37160 37161 37126 37166 37189
refl 37156
law 37191
subst 37159 37155 37126 37190 37192
* 1323 25756
* 25740 1
* 17 2676
= 37195 37196
spec 10884 394 10885
spec 37197 25756 37198
* 3383 25756
* 25981 10866
* 1 10866
= 37201 37202
spec 37171 5 37172
refl 37200
law 37205
subst 37203 3383 1323 37204 37206
= 1 37201
* 25981 1
* 542 70
= 37209 37210
spec 37184 5 37185
spec 37211 25756 37212
subst 37208 37200 37151 37213 37206
subst 37154 37200 37194 37207 37214
subst 37154 37194 37156 37199 37215
subst 37154 37156 37127 37193 37216
* 549 27814
* 394 37218
* 720 3637
* 542 37220
= 37221 2676
= 37220 1
* 5 5509
* 17 10665
= 37225 70
= 5855 32848
spec 66 549 6628
spec 37227 17 37228
refl 37224
law 37230
subst 37226 5509 25756 37229 37231
* 1194 17
* 10667 1
* 17 5855
= 37234 37235
spec 10884 549 10885
spec 37236 17 37237
* 5523 17
* 15804 127
= 37240 1291
spec 37227 5 37228
refl 37239
law 37243
subst 37241 5523 1194 37242 37244
= 1 37240
* 15804 1
* 720 70
= 37247 37248
* 26645 1
* 1361 59
= 37250 37251
all 37252
spec 86 549 6628
spec 37253 5 37254
spec 37249 17 37255
subst 37246 37239 37218 37256 37244
subst 37223 37239 37233 37245 37257
subst 37223 37233 37224 37238 37258
subst 37223 37224 37150 37232 37259
refl 37219
law 37261
subst 37222 37218 37150 37260 37262
* 32468 1
* 542 5855
= 37264 37265
spec 37184 549 37185
spec 37266 27814 37267
subst 37149 37219 37151 37263 37268
subst 37149 37151 37127 37217 37269
refl 37144
law 37271
subst 37148 37138 37127 37270 37272
+ 1 37141
= 37142 37274
= 37140 1
* 5 26957
* 17 37168
= 37278 70
refl 37277
law 37280
subst 37279 26957 3627 37173 37281
* 1323 17
spec 37197 17 37198
* 3383 17
* 25981 127
= 37286 1291
refl 37285
law 37288
subst 37287 3383 1323 37204 37289
= 1 37286
spec 37211 17 37212
subst 37291 37285 37137 37292 37289
subst 37276 37285 37283 37290 37293
subst 37276 37283 37277 37284 37294
subst 37276 37277 37125 37282 37295
refl 37139
law 37297
subst 37275 37137 37125 37296 37298
subst 37143 37144 37128 37273 37299
* 37134 1
+ 2676 37264
= 37301 37302
* 23160 1
+ 3769 59
= 37304 37305
all 37306
spec 80 394 6628
spec 37307 32443 37308
spec 37303 27814 37309
subst 37136 37139 37128 37300 37310
* 37132 69
* 37134 378
= 37313 37301
refl 37312
law 37315
subst 37314 69 27814 27820 37316
* 1 378
= 37129 37318
= 37094 1
* 394 31833
+ 51 720
* 542 37322
= 37323 1
* 394 51
+ 37325 32443
+ 25692 32468
+ 1 32468
= 37327 37328
spec 53 394 6628
refl 37326
law 37331
subst 37329 37325 394 37330 37332
= 25689 25693
* 549 8
+ 5523 3769
= 37335 37336
all 37337
spec 74 394 6628
spec 37338 51 37339
spec 37334 549 37340
subst 37324 37326 37132 37333 37341
= 37094 2676
= 1976 1
+ 1 720
= 5826 37345
spec 15 549 6628
spec 37346 51 37347
+ 720 51
= 1 37349
= 37349 1
+ 720 0
s 37352
= 37353 208
add0 549
law 37355
refl 31929
law 37357
subst 37354 23127 549 37356 37358
addS 549 0
law 37360
subst 37351 31929 1783 37359 37361
refl 31926
law 37363
subst 37350 31926 1783 37362 37364
subst 37344 31926 31833 37348 37365
refl 37087
law 37367
subst 37343 1783 31833 37366 37368
subst 37320 37321 37132 37342 37369
refl 37115
law 37371
subst 37319 37087 37132 37370 37372
subst 37131 37312 37133 37317 37373
subst 37131 37133 37128 37311 37374
subst 37130 37115 37128 37375 37372
+ 27814 37150
* 37377 394
+ 3637 37152
* 37379 542
= 37380 1
* 27814 394
* 37150 394
+ 37382 37383
* 3637 542
* 37152 542
+ 37385 37386
= 37387 1
+ 37125 37383
+ 37145 37386
= 37390 37147
= 37386 1
* 25756 394
* 5 37393
* 10866 542
* 17 37395
= 37396 70
= 37395 1
* 17 27384
* 127 29079
= 37400 268
spec 37227 394 37228
refl 37399
law 37403
subst 37401 27384 32443 37402 37404
* 10866 1
* 127 5855
= 37406 37407
spec 36784 549 36785
spec 37408 394 37409
subst 37398 37399 37126 37405 37410
refl 37394
law 37412
subst 37397 37393 37126 37411 37413
* 37152 1
* 17 37406
= 37415 37416
spec 10884 25756 10885
spec 37417 394 37418
subst 37392 37394 37127 37414 37419
refl 37389
law 37421
subst 37391 37383 37127 37420 37422
+ 1 37386
= 37387 37424
spec 36758 394 36759
refl 37384
law 37427
subst 37425 37382 37125 37426 37428
subst 37388 37389 37128 37423 37429
* 37379 1
+ 36756 37415
= 37431 37432
+ 32391 5
* 37434 1
+ 36797 59
= 37435 37436
all 37437
spec 80 27814 6628
spec 37438 37150 37439
spec 37433 394 37440
subst 37381 37384 37128 37430 37441
= 37123 25657
= 37122 1
+ 17 25756
* 37445 5
+ 127 10866
* 37447 17
= 37448 1
* 25756 5
+ 69 37450
* 10866 17
+ 378 37452
= 37453 1
+ 27814 37450
+ 3637 37452
= 37456 27826
= 37452 1
* 17 1194
* 127 10667
= 37460 1
* 27814 549
spec 36758 549 36759
* 69 549
* 378 720
= 37465 32848
refl 37464
law 37467
subst 37466 69 27814 27820 37468
= 1 37465
spec 36780 549 36786
subst 37470 37464 37459 37471 37468
subst 37461 37464 37462 37469 37472
subst 37461 37462 37150 37463 37473
* 17 5523
* 127 15804
= 37476 268
refl 37475
law 37478
subst 37477 5523 1194 37242 37479
spec 37408 5 37409
subst 37458 37475 37459 37480 37481
subst 37458 37459 37150 37474 37482
refl 37455
law 37484
subst 37457 37450 37150 37483 37485
+ 1 37452
= 37453 37487
refl 37451
law 37489
subst 37488 69 27814 27820 37490
subst 37454 37455 37377 37486 37491
* 37447 1
+ 268 37406
= 37493 37494
* 12421 1
+ 2363 59
= 37496 37497
all 37498
spec 80 17 6628
spec 37499 25756 37500
spec 37495 5 37501
subst 37449 37451 37377 37492 37502
= 37122 2549
= 34907 1
* 31833 17
* 37322 127
= 37507 1
* 51 17
+ 37509 5509
* 51 127
+ 37511 10665
= 37512 1
+ 17 5509
+ 127 10665
= 37515 128
refl 37514
law 37517
subst 37516 5509 25756 37229 37518
+ 1 10665
= 37512 37520
spec 56 17 6628
refl 37510
law 37523
subst 37521 37509 17 37522 37524
subst 37513 37514 37445 37519 37525
* 37322 1
+ 55 5855
= 37527 37528
spec 11888 549 11889
spec 37529 17 37530
subst 37508 37510 37445 37526 37531
= 34907 1291
refl 34904
law 37534
subst 37533 1783 31833 37366 37535
subst 37505 37506 37445 37532 37536
refl 37120
law 37538
subst 37504 34904 37445 37537 37539
subst 37444 37446 37377 37503 37540
refl 37121
law 37542
subst 37443 37120 37377 37541 37543
subst 37124 37378 37128 37442 37544
subst 37124 37128 37115 37376 37545
= 1 37123
s 35013
+ 37548 1
= 37549 2988
imp 37550 89
all 37551
imp 37552 89
+ 2993 35013
= 17 37554
imp 37555 89
all 37556
imp 37557 89
imp 37558 89
imp 37553 37559
imp 37560 89
imp 37561 89
imp 2985 37562
imp 37563 89
imp 37564 89
imp 1134 37565
imp 37566 89
imp 37567 89
all 37568
imp 37569 89
imp 37570 89
all 37571
imp 37572 89
s 35068
+ 37574 1
= 37575 3055
imp 37576 89
all 37577
imp 37578 89
+ 3060 35068
= 17 37580
imp 37581 89
all 37582
imp 37583 89
imp 37584 89
imp 37579 37585
imp 37586 89
imp 37587 89
imp 3052 37588
imp 37589 89
imp 37590 89
imp 1134 37591
imp 37592 89
imp 37593 89
all 37594
imp 37595 89
imp 37596 89
all 37597
imp 37598 89
+ 1783 142
= 37600 1976
= 18295 1976
imp 37602 89
all 37603
imp 37604 89
imp 37605 3723
= 7243 1941
imp 37607 89
all 37608
imp 37609 89
+ 2892 127
= 37611 1846
= 592 18216
imp 37613 89
all 37614
imp 37615 89
+ 18221 142
= 17 37617
imp 37618 89
all 37619
imp 37620 89
imp 37621 89
imp 37616 37622
imp 37623 89
imp 37624 89
imp 18213 37625
imp 37626 89
imp 37627 89
imp 1134 37628
imp 37629 89
imp 37630 89
all 37631
imp 37632 89
imp 37633 89
all 37634
imp 37635 89
imp 37636 36304
imp 37637 89
imp 37638 89
imp 18340 37639
imp 37640 89
imp 37641 89
imp 37612 37642
imp 37643 89
imp 37644 89
all 37645
imp 37646 89
imp 37647 89
all 37648
imp 37649 89
imp 37650 89
all 37651
imp 37652 89
imp 37653 89
all 37654
imp 37655 89
imp 37610 37656
imp 37657 89
imp 37606 37658
imp 37659 89
+ 2986 1
= 37661 1941
imp 37662 89
all 37663
imp 37664 89
imp 37665 5489
= 5571 2070
imp 37667 89
all 37668
imp 37669 89
+ 1846 127
= 37671 1809
= 184 17848
imp 37673 89
all 37674
imp 37675 89
imp 37676 1649
all 37677
all 37678
s 15923
* 37680 5
s 37681
= 1807 37682
imp 37683 89
all 37684
imp 37685 89
* 1 37682
+ 37687 394
= 17 37688
imp 37689 89
all 37690
imp 37691 89
imp 37692 89
imp 37686 37693
imp 37694 89
imp 37695 89
imp 37679 37696
imp 37697 89
imp 37698 89
imp 1134 37699
imp 37700 89
imp 37701 89
all 37702
imp 37703 89
imp 37704 89
all 37705
imp 37706 89
= 592 18315
imp 37708 89
all 37709
imp 37710 89
+ 18320 142
= 17 37712
imp 37713 89
all 37714
imp 37715 89
imp 37716 89
imp 37711 37717
imp 37718 89
imp 37719 89
imp 18312 37720
imp 37721 89
imp 37722 89
imp 1134 37723
imp 37724 89
imp 37725 89
all 37726
imp 37727 89
imp 37728 89
all 37729
imp 37730 89
imp 37731 36424
imp 37732 89
imp 37733 89
imp 37707 37734
imp 37735 89
imp 37736 89
imp 37672 37737
imp 37738 89
imp 37739 89
all 37740
imp 37741 89
imp 37742 89
all 37743
imp 37744 89
imp 37745 89
all 37746
imp 37747 89
imp 37748 89
all 37749
imp 37750 89
imp 37670 37751
imp 37752 89
imp 37666 37753
imp 37754 89
+ 1976 394
= 37756 1941
* 1846 549
s 37758
+ 37759 1
= 37760 10791
imp 37761 89
all 37762
imp 37763 89
+ 10796 37758
= 17 37765
imp 37766 89
all 37767
imp 37768 89
imp 37769 89
imp 37764 37770
imp 37771 89
imp 37772 89
imp 18023 37773
imp 37774 89
imp 37775 89
imp 1134 37776
imp 37777 89
imp 37778 89
all 37779
imp 37780 89
imp 37781 89
all 37782
imp 37783 89
* 34907 1
* 37785 542
= 37786 34935
imp 4550 37787
imp 37599 37788
imp 37784 37789
imp 37757 37790
imp 37755 37791
+ 3053 1
= 37793 2070
imp 37794 89
all 37795
imp 37796 89
imp 37797 10618
= 12609 2892
imp 37799 89
all 37800
imp 37801 89
+ 1809 127
= 37803 8631
= 184 19443
imp 37805 89
all 37806
imp 37807 89
imp 37808 1649
all 37809
all 37810
s 16376
* 37812 5
s 37813
= 1807 37814
imp 37815 89
all 37816
imp 37817 89
* 1 37814
+ 37819 394
= 17 37820
imp 37821 89
all 37822
imp 37823 89
imp 37824 89
imp 37818 37825
imp 37826 89
imp 37827 89
imp 37811 37828
imp 37829 89
imp 37830 89
imp 1134 37831
imp 37832 89
imp 37833 89
all 37834
imp 37835 89
imp 37836 89
all 37837
imp 37838 89
= 592 37682
imp 37840 89
all 37841
imp 37842 89
+ 37687 142
= 17 37844
imp 37845 89
all 37846
imp 37847 89
imp 37848 89
imp 37843 37849
imp 37850 89
imp 37851 89
imp 37679 37852
imp 37853 89
imp 37854 89
imp 1134 37855
imp 37856 89
imp 37857 89
all 37858
imp 37859 89
imp 37860 89
all 37861
imp 37862 89
imp 37863 36546
imp 37864 89
imp 37865 89
imp 37839 37866
imp 37867 89
imp 37868 89
imp 37804 37869
imp 37870 89
imp 37871 89
all 37872
imp 37873 89
imp 37874 89
all 37875
imp 37876 89
imp 37877 89
all 37878
imp 37879 89
imp 37880 89
all 37881
imp 37882 89
imp 37802 37883
imp 37884 89
imp 37798 37885
imp 37886 89
+ 1941 542
= 37888 2070
* 1809 720
s 37890
+ 37891 1
= 37892 18117
imp 37893 89
all 37894
imp 37895 89
+ 18122 37890
= 17 37897
imp 37898 89
all 37899
imp 37900 89
imp 37901 89
imp 37896 37902
imp 37903 89
imp 37904 89
imp 18114 37905
imp 37906 89
imp 37907 89
imp 1134 37908
imp 37909 89
imp 37910 89
all 37911
imp 37912 89
imp 37913 89
all 37914
imp 37915 89
= 4221 35013
imp 5620 37917
imp 18166 37918
imp 37916 37919
imp 37889 37920
imp 37887 37921
all 37922
+ 10789 1
= 37924 2892
imp 37925 89
all 37926
imp 37927 89
imp 37928 13081
= 12720 1846
imp 37930 89
all 37931
imp 37932 89
+ 8631 127
= 37934 8703
imp 24877 1649
all 37936
all 37937
= 1807 24883
imp 37939 89
all 37940
imp 37941 89
+ 24888 394
= 17 37943
imp 37944 89
all 37945
imp 37946 89
imp 37947 89
imp 37942 37948
imp 37949 89
imp 37950 89
imp 37938 37951
imp 37952 89
imp 37953 89
imp 1134 37954
imp 37955 89
imp 37956 89
all 37957
imp 37958 89
imp 37959 89
all 37960
imp 37961 89
= 592 37814
imp 37963 89
all 37964
imp 37965 89
+ 37819 142
= 17 37967
imp 37968 89
all 37969
imp 37970 89
imp 37971 89
imp 37966 37972
imp 37973 89
imp 37974 89
imp 37811 37975
imp 37976 89
imp 37977 89
imp 1134 37978
imp 37979 89
imp 37980 89
all 37981
imp 37982 89
imp 37983 89
all 37984
imp 37985 89
imp 37986 17794
imp 37987 89
imp 37988 89
imp 37962 37989
imp 37990 89
imp 37991 89
imp 37935 37992
imp 37993 89
imp 37994 89
all 37995
imp 37996 89
imp 37997 89
all 37998
imp 37999 89
imp 38000 89
all 38001
imp 38002 89
imp 38003 89
all 38004
imp 38005 89
imp 37933 38006
imp 38007 89
imp 37929 38008
imp 38009 89
+ 2070 549
= 38011 2892
imp 23775 1902
imp 18265 38013
imp 18241 38014
imp 38012 38015
imp 38010 38016
all 38017
all 38018
+ 18115 1
= 38020 1846
imp 38021 89
all 38022
imp 38023 89
imp 38024 15680
= 15834 1809
imp 38026 89
all 38027
imp 38028 89
+ 8703 127
= 38030 15923
imp 24912 1649
all 38032
all 38033
= 1807 24918
imp 38035 89
all 38036
imp 38037 89
+ 24923 394
= 17 38039
imp 38040 89
all 38041
imp 38042 89
imp 38043 89
imp 38038 38044
imp 38045 89
imp 38046 89
imp 38034 38047
imp 38048 89
imp 38049 89
imp 1134 38050
imp 38051 89
imp 38052 89
all 38053
imp 38054 89
imp 38055 89
all 38056
imp 38057 89
= 592 24883
imp 38059 89
all 38060
imp 38061 89
+ 24888 142
= 17 38063
imp 38064 89
all 38065
imp 38066 89
imp 38067 89
imp 38062 38068
imp 38069 89
imp 38070 89
imp 37938 38071
imp 38072 89
imp 38073 89
imp 1134 38074
imp 38075 89
imp 38076 89
all 38077
imp 38078 89
imp 38079 89
all 38080
imp 38081 89
imp 38082 18383
imp 38083 89
imp 38084 89
imp 38058 38085
imp 38086 89
imp 38087 89
imp 38031 38088
imp 38089 89
imp 38090 89
all 38091
imp 38092 89
imp 38093 89
all 38094
imp 38095 89
imp 38096 89
all 38097
imp 38098 89
imp 38099 89
all 38100
imp 38101 89
imp 38029 38102
imp 38103 89
imp 38025 38104
imp 38105 89
imp 1900 36300
imp 37636 38107
imp 18340 38108
imp 37612 38109
imp 38106 38110
all 38111
all 38112
all 38113
+ 18214 1
= 38115 1809
imp 38116 89
all 38117
imp 38118 89
imp 38119 1789
= 15862 8631
imp 38121 89
all 38122
imp 38123 89
+ 15923 127
= 38125 16376
imp 24962 1649
all 38127
all 38128
= 1807 24968
imp 38130 89
all 38131
imp 38132 89
+ 24973 394
= 17 38134
imp 38135 89
all 38136
imp 38137 89
imp 38138 89
imp 38133 38139
imp 38140 89
imp 38141 89
imp 38129 38142
imp 38143 89
imp 38144 89
imp 1134 38145
imp 38146 89
imp 38147 89
all 38148
imp 38149 89
imp 38150 89
all 38151
imp 38152 89
= 592 24918
imp 38154 89
all 38155
imp 38156 89
+ 24923 142
= 17 38158
imp 38159 89
all 38160
imp 38161 89
imp 38162 89
imp 38157 38163
imp 38164 89
imp 38165 89
imp 38034 38166
imp 38167 89
imp 38168 89
imp 1134 38169
imp 38170 89
imp 38171 89
all 38172
imp 38173 89
imp 38174 89
all 38175
imp 38176 89
imp 38177 1906
imp 38178 89
imp 38179 89
imp 38153 38180
imp 38181 89
imp 38182 89
imp 38126 38183
imp 38184 89
imp 38185 89
all 38186
imp 38187 89
imp 38188 89
all 38189
imp 38190 89
imp 38191 89
all 38192
imp 38193 89
imp 38194 89
all 38195
imp 38196 89
imp 38124 38197
imp 38198 89
imp 38120 38199
imp 38200 89
imp 37731 2006
imp 37707 38202
imp 37672 38203
imp 38201 38204
all 38205
all 38206
all 38207
all 38208
+ 18313 1
= 38210 542
imp 38211 89
all 38212
imp 38213 89
imp 38214 1789
= 1791 8703
imp 38216 89
all 38217
imp 38218 89
= 1796 17848
= 184 22303
imp 38221 89
all 38222
imp 38223 89
imp 38224 1649
all 38225
all 38226
s 20762
* 38228 5
s 38229
= 1807 38230
imp 38231 89
all 38232
imp 38233 89
* 1 38230
+ 38235 394
= 17 38236
imp 38237 89
all 38238
imp 38239 89
imp 38240 89
imp 38234 38241
imp 38242 89
imp 38243 89
imp 38227 38244
imp 38245 89
imp 38246 89
imp 1134 38247
imp 38248 89
imp 38249 89
all 38250
imp 38251 89
imp 38252 89
all 38253
imp 38254 89
imp 38255 1909
imp 38256 89
imp 38257 89
imp 38220 38258
imp 38259 89
imp 38260 89
all 38261
imp 38262 89
imp 38263 89
all 38264
imp 38265 89
imp 38266 89
all 38267
imp 38268 89
imp 38269 89
all 38270
imp 38271 89
imp 38219 38272
imp 38273 89
imp 38215 38274
imp 38275 89
= 1931 8631
imp 37839 2007
imp 38277 38278
imp 38276 38279
all 38280
all 38281
all 38282
all 38283
all 38284
spec 2016 1976 6628
spec 38285 1783 38286
spec 38209 394 38287
spec 38114 142 38288
spec 38019 34907 38289
spec 37923 34904 38290
spec 37792 5 38291
mp 37660 38292 6628
= 37756 1
+ 549 142
s 38295
= 32859 208
refl 38296
law 38298
subst 38297 38295 720 6628 38299
+ 142 549
+ 51 38301
= 1 32859
= 32859 1
+ 38301 51
+ 32503 51
= 38306 1
+ 142 31833
spec 26119 549 26120
+ 142 31926
+ 394 37349
= 38311 2528
refl 38310
law 38313
subst 38312 31926 31833 37348 38314
+ 32503 1
+ 394 5826
= 38316 38317
spec 34640 549 34641
spec 38318 51 38319
subst 38307 38310 38308 38315 38320
subst 38307 38308 38302 38309 38321
s 38301
= 1 38306
+ 38301 0
s 38325
+ 32503 0
s 38327
= 38328 208
add0 38301
law 38330
refl 38326
law 38332
subst 38329 38325 38301 38331 38333
addS 38301 0
law 38335
subst 38307 38326 38323 38334 38336
refl 38305
law 38338
subst 38324 38305 38323 38337 38339
spec 37346 142 37347
subst 38297 38295 38301 38341 38299
subst 38304 38323 38305 38340 38342
subst 38304 38305 38302 38322 38343
subst 38303 38296 38302 38344 38299
+ 31833 142
+ 37322 394
= 38347 1
+ 51 38295
+ 51 32858
= 38350 246
refl 38349
law 38352
subst 38351 38295 38301 38341 38353
+ 37322 1
+ 51 5826
= 38355 38356
spec 11839 549 11840
spec 38357 142 38358
subst 38348 38349 38302 38354 38359
= 37756 12440
refl 37600
law 38362
subst 38361 1783 31833 37366 38363
subst 38294 38346 38302 38360 38364
subst 38294 38302 38296 38345 38365
subst 38294 38296 1976 38300 38366
mp 37601 38293 38367
imp 2891 10726
imp 38369 89
imp 38370 89
imp 1134 38371
imp 38372 89
imp 38373 89
all 38374
imp 38375 89
imp 38376 89
all 38377
imp 38378 89
* 1846 127
s 38380
+ 38381 1
= 38382 10791
imp 38383 89
all 38384
imp 38385 89
+ 10796 38380
= 17 38387
imp 38388 89
all 38389
imp 38390 89
imp 38391 89
imp 38386 38392
imp 38393 89
imp 38394 89
imp 18023 38395
imp 38396 89
imp 38397 89
imp 1134 38398
imp 38399 89
imp 38400 89
all 38401
imp 38402 89
imp 38403 89
all 38404
imp 38405 89
imp 21321 38406
spec 1709 720 6628
spec 38407 127 38408
mp 38379 38409 6628
mp 37599 38368 38410
* 2892 127
s 38412
+ 38413 1
= 38414 3055
imp 38415 89
all 38416
imp 38417 89
+ 3060 38412
= 17 38419
imp 38420 89
all 38421
imp 38422 89
imp 38423 89
imp 38418 38424
imp 38425 89
imp 38426 89
imp 3052 38427
imp 38428 89
imp 38429 89
imp 1134 38430
imp 38431 89
imp 38432 89
all 38433
imp 38434 89
imp 38435 89
all 38436
imp 38437 89
imp 19608 38438
spec 1709 549 6628
spec 38439 17 38440
mp 2097 38441 6628
mp 37573 38411 38442
mp 2318 38443 6628
subst 37547 37121 34907 38444 37543
subst 37119 37121 37115 37546 38445
* 1941 1
= 37117 38447
= 38295 720
= 5571 720
imp 38450 89
all 38451
imp 38452 89
imp 38453 5489
= 5826 1361
imp 38455 89
all 38456
imp 38457 89
= 12947 1845
imp 8730 36427
imp 38460 89
imp 38461 89
imp 38459 38462
imp 38463 89
imp 38464 89
all 38465
imp 38466 89
imp 38467 89
all 38468
imp 38469 89
imp 38470 89
all 38471
imp 38472 89
imp 38473 89
all 38474
imp 38475 89
imp 38458 38476
imp 38477 89
imp 38454 38478
imp 38479 89
= 12609 1361
imp 38481 89
all 38482
imp 38483 89
imp 38484 10618
= 12015 1797
imp 38486 89
all 38487
imp 38488 89
= 36503 1808
imp 17761 36549
imp 38491 89
imp 38492 89
imp 38490 38493
imp 38494 89
imp 38495 89
all 38496
imp 38497 89
imp 38498 89
all 38499
imp 38500 89
imp 38501 89
all 38502
imp 38503 89
imp 38504 89
all 38505
imp 38506 89
imp 38489 38507
imp 38508 89
imp 38485 38509
imp 38510 89
= 32858 1361
= 1784 1848
imp 38513 89
all 38514
imp 38515 89
+ 1853 549
= 17 38517
imp 38518 89
all 38519
imp 38520 89
imp 38521 89
imp 38516 38522
imp 38523 89
imp 38524 89
imp 1844 38525
imp 38526 89
imp 38527 89
imp 1134 38528
imp 38529 89
imp 38530 89
all 38531
imp 38532 89
imp 38533 89
all 38534
imp 38535 89
* 268 549
= 38537 142
imp 4550 38538
imp 38379 38539
imp 38536 38540
imp 38512 38541
imp 38511 38542
= 12720 1797
imp 38544 89
all 38545
imp 38546 89
imp 38547 13081
= 12530 1933
imp 38549 89
all 38550
imp 38551 89
= 36589 1837
imp 20662 17794
imp 38554 89
imp 38555 89
imp 17840 38556
imp 38557 89
imp 38558 89
imp 38553 38559
imp 38560 89
imp 38561 89
all 38562
imp 38563 89
imp 38564 89
all 38565
imp 38566 89
imp 38567 89
all 38568
imp 38569 89
imp 38570 89
all 38571
imp 38572 89
imp 38552 38573
imp 38574 89
imp 38548 38575
imp 38576 89
+ 1361 542
= 38578 1797
= 1901 394
imp 5620 38580
imp 1873 38581
imp 20029 38582
imp 38579 38583
imp 38577 38584
all 38585
imp 23775 36300
imp 12779 38587
imp 8658 38588
imp 21162 38589
imp 19425 38590
all 38591
all 38592
imp 19433 15709
imp 19470 20247
imp 38595 89
imp 38596 89
imp 19435 38597
imp 38598 89
imp 38599 89
all 38600
imp 38601 89
imp 38602 89
all 38603
imp 38604 89
imp 38605 89
all 38606
imp 38607 89
imp 38608 89
all 38609
imp 38610 89
imp 19429 38611
imp 38612 89
imp 38594 38613
imp 38614 89
imp 1900 36420
imp 12972 38616
imp 8730 38617
imp 38459 38618
imp 38615 38619
all 38620
all 38621
all 38622
= 16251 1808
imp 38624 89
all 38625
imp 38626 89
imp 38627 1789
= 13008 1837
imp 38629 89
all 38630
imp 38631 89
imp 20429 1906
imp 38633 89
imp 38634 89
imp 19538 38635
imp 38636 89
imp 38637 89
imp 25179 38638
imp 38639 89
imp 38640 89
all 38641
imp 38642 89
imp 38643 89
all 38644
imp 38645 89
imp 38646 89
all 38647
imp 38648 89
imp 38649 89
all 38650
imp 38651 89
imp 38632 38652
imp 38653 89
imp 38628 38654
imp 38655 89
imp 20507 2006
imp 17761 38657
imp 38490 38658
imp 38656 38659
all 38660
all 38661
all 38662
all 38663
= 21164 542
imp 38665 89
all 38666
imp 38667 89
imp 38668 1789
= 1791 1799
imp 38670 89
all 38671
imp 38672 89
= 1796 13014
= 1807 20764
imp 38675 89
all 38676
imp 38677 89
+ 20769 394
= 17 38679
imp 38680 89
all 38681
imp 38682 89
imp 38683 89
imp 38678 38684
imp 38685 89
imp 38686 89
imp 20761 38687
imp 38688 89
imp 38689 89
imp 1134 38690
imp 38691 89
imp 38692 89
all 38693
imp 38694 89
imp 38695 89
all 38696
imp 38697 89
imp 38698 1909
imp 38699 89
imp 38700 89
imp 38674 38701
imp 38702 89
imp 38703 89
all 38704
imp 38705 89
imp 38706 89
all 38707
imp 38708 89
imp 38709 89
all 38710
imp 38711 89
imp 38712 89
all 38713
imp 38714 89
imp 38673 38715
imp 38716 89
imp 38669 38717
imp 38718 89
= 1931 1837
imp 17840 2007
imp 38720 38721
imp 38719 38722
all 38723
all 38724
all 38725
all 38726
all 38727
spec 2016 720 6628
spec 38728 549 38729
spec 38664 542 38730
spec 38623 142 38731
spec 38593 127 38732
spec 38586 17 38733
spec 38543 5 38734
mp 38480 38735 6628
mp 38449 38736 6628
mp 38379 38737 6628
mp 2097 38738 6628
mp 2318 38739 6628
refl 37114
law 38741
subst 38448 37113 127 38740 38742
subst 37118 34907 37115 38446 38743
* 5 25740
* 17 32468
* 5 38746
+ 38745 38747
= 1 37117
* 37322 38745
+ 51 1361
* 17 25757
* 38751 38752
= 38753 1
* 51 38745
* 720 38745
+ 38755 38756
* 51 38752
* 1361 38752
+ 38758 38759
= 38760 1
+ 38745 38756
+ 38752 38759
+ 38752 1
= 38763 38764
= 38759 1
* 720 25740
* 5 38767
* 1361 25757
* 17 38769
= 38770 70
= 38769 1
* 17 29079
* 1361 549
* 127 38774
= 38775 268
spec 10915 542 10916
refl 38773
law 38778
subst 38776 29079 32468 38777 38779
* 10667 542
* 9045 1
* 127 9219
= 38782 38783
spec 36784 720 36785
spec 38784 542 38785
* 15804 542
* 17998 549
= 38788 25682
spec 10915 17 10916
refl 38787
law 38791
subst 38789 15804 10667 38790 38792
= 1 38788
* 17998 1
* 1361 268
= 38795 38796
* 11004 1
* 1797 59
= 38798 38799
all 38800
spec 86 720 6628
spec 38801 17 38802
spec 38797 542 38803
subst 38794 38787 38767 38804 38792
subst 38772 38787 38781 38793 38805
subst 38772 38781 38773 38786 38806
subst 38772 38773 38746 38780 38807
refl 38768
law 38809
subst 38771 38767 38746 38808 38810
* 1245 25740
* 10874 1
* 17 9219
= 38813 38814
spec 10884 720 10885
spec 38815 25740 38816
* 10910 25740
* 10912 25757
* 1 25757
= 38819 38820
refl 38818
law 38822
subst 38821 10910 1245 10917 38823
= 1 38819
* 10912 1
* 1361 70
= 38826 38827
spec 38801 5 38802
spec 38828 25740 38829
subst 38825 38818 38756 38830 38823
subst 38766 38818 38812 38824 38831
subst 38766 38812 38768 38817 38832
subst 38766 38768 38747 38811 38833
refl 38762
law 38835
subst 38765 38756 38747 38834 38836
+ 1 38759
= 38760 38838
spec 56 38745 6628
refl 38757
law 38841
subst 38839 38755 38745 38840 38842
subst 38761 38762 38748 38837 38843
* 38751 1
+ 55 9219
= 38845 38846
spec 11888 720 11889
spec 38847 38745 38848
subst 38754 38757 38748 38844 38849
* 37322 37113
* 38751 37116
= 38852 38845
= 37116 1
* 27814 542
spec 36758 542 36759
= 37116 25682
refl 37113
law 38858
subst 38857 69 27814 27820 38859
subst 38854 38855 38745 38856 38860
refl 38851
law 38862
subst 38853 37113 38745 38861 38863
* 1 37116
= 37117 38865
= 1941 1
spec 18747 51 18748
+ 1361 51
= 1 38869
= 38869 1
+ 1361 0
s 38872
= 38873 208
add0 720
law 38875
refl 37353
law 38877
subst 38874 37352 720 38876 38878
addS 720 0
law 38880
subst 38871 37353 1976 38879 38881
refl 37349
law 38883
subst 38870 37349 1976 38882 38884
subst 38867 37349 37322 38868 38885
subst 38866 1976 37322 38886 38742
subst 37118 38851 38750 38864 38887
subst 37118 38750 38748 38850 38888
subst 38749 37114 38748 38889 38742
* 37134 27814
+ 549 32599
* 38892 3637
= 38893 1
* 542 27814
* 32468 27814
+ 38895 38896
* 549 3637
* 32599 3637
+ 38898 38899
= 38900 1
+ 38745 38896
+ 38752 38899
= 38903 38764
= 38899 1
* 5 10667
* 542 38906
* 17 9045
* 549 38908
= 38909 1
* 542 10667
* 5 38911
* 549 9045
* 17 38913
= 38914 70
= 38913 1
* 25740 720
* 25757 1
* 127 3769
= 38918 38919
spec 36784 542 36785
spec 38920 720 38921
* 25981 720
* 5495 1361
= 38924 10889
refl 38923
law 38926
subst 38925 25981 25740 25988 38927
= 1 38924
* 5495 1
* 549 268
= 38930 38931
* 10910 1
* 720 59
= 38933 38934
all 38935
spec 86 542 6628
spec 38936 17 38937
spec 38932 720 38938
subst 38929 38923 38911 38939 38927
subst 38916 38923 38917 38928 38940
subst 38916 38917 38746 38922 38941
refl 38912
law 38943
subst 38915 38911 38746 38942 38944
* 1139 10667
* 25756 1
* 17 3769
= 38947 38948
spec 10884 542 10885
spec 38949 10667 38950
* 10671 10667
* 5509 9045
* 1 9045
= 38953 38954
refl 38952
law 38956
subst 38955 10671 1139 25994 38957
= 1 38953
* 5509 1
* 549 70
= 38960 38961
spec 38936 5 38937
spec 38962 10667 38963
subst 38959 38952 38907 38964 38957
subst 38910 38952 38946 38958 38965
subst 38910 38946 38912 38951 38966
subst 38910 38912 38747 38945 38967
* 720 27814
* 542 38969
* 1361 3637
* 549 38971
= 38972 3769
= 38971 1
* 5 15804
* 17 17998
= 38976 70
refl 38975
law 38978
subst 38977 15804 10667 38790 38979
* 1245 17
spec 38815 17 38816
* 10910 17
* 10912 127
= 38984 1291
refl 38983
law 38986
subst 38985 10910 1245 10917 38987
= 1 38984
spec 38828 17 38829
subst 38989 38983 38969 38990 38987
subst 38974 38983 38981 38988 38991
subst 38974 38981 38975 38982 38992
subst 38974 38975 38906 38980 38993
refl 38970
law 38995
subst 38973 38969 38906 38994 38996
* 32599 1
* 549 9219
= 38998 38999
spec 38936 720 38937
spec 39000 27814 39001
subst 38905 38970 38907 38997 39002
subst 38905 38907 38747 38968 39003
refl 38902
law 39005
subst 38904 38896 38747 39004 39006
+ 1 38899
= 38900 39008
= 38898 1
* 5 25981
* 17 5495
= 39012 70
refl 39011
law 39014
subst 39013 25981 25740 25988 39015
* 1139 17
spec 38949 17 38950
* 10671 17
* 5509 127
= 39020 1291
refl 39019
law 39022
subst 39021 10671 1139 25994 39023
= 1 39020
spec 38962 17 38963
subst 39025 39019 38895 39026 39023
subst 39010 39019 39017 39024 39027
subst 39010 39017 39011 39018 39028
subst 39010 39011 38745 39016 39029
refl 38897
law 39031
subst 39009 38895 38745 39030 39032
subst 38901 38902 38748 39007 39033
* 38892 1
+ 3769 38998
= 39035 39036
* 18730 1
+ 5855 59
= 39038 39039
all 39040
spec 80 542 6628
spec 39041 32468 39042
spec 39037 27814 39043
subst 38894 38897 38748 39034 39044
* 37134 69
* 38892 378
= 39047 39035
refl 39046
law 39049
subst 39048 69 27814 27820 39050
= 37111 37318
= 37092 1
* 37322 542
* 38751 549
= 39055 1
+ 25668 29079
+ 25670 38774
= 39058 1
+ 542 29079
+ 549 38774
= 39061 3725
refl 39060
law 39063
subst 39062 29079 32468 38777 39064
+ 1 38774
= 39058 39066
refl 39057
law 39068
subst 39067 25668 542 25674 39069
subst 39059 39060 37134 39065 39070
spec 38847 542 38848
subst 39056 39057 37134 39071 39072
= 37092 25682
refl 37086
law 39075
subst 39074 1976 37322 38886 39076
subst 39053 39054 37134 39073 39077
* 37086 69
refl 39079
law 39080
subst 39052 37086 37134 39078 39081
subst 37112 39046 38891 39051 39082
subst 37112 38891 38748 39045 39083
subst 37112 38748 37114 38890 39084
subst 37112 37114 37115 38744 39085
subst 37110 69 208 6628 39086
mp 37091 37107 39087
mp 37088 6628 39088
intro 39089
gen 39090
mp 37070 37085 39091
intro 39092
dne 39093
mp 37067 6628 39094
intro 39095
gen 39096
mp 18509 18510 39097
intro 39098
dne 39099
mp 37064 6628 39100
intro 39101
gen 39102
mp 18506 18507 39103
intro 39104
dne 39105
mp 37062 6628 39106
intro 39107
gen 39108
mp 18506 18507 39109
intro 39110
dne 39111
mp 37060 6628 39112
intro 39113
gen 39114
mp 2059 37057 39115
intro 39116
dne 39117
mp 4058 6628 39118
intro 39119
= 601 37059
imp 2877 206
imp 2919 14917
imp 39123 89
imp 39124 89
imp 2884 39125
imp 39126 89
imp 39127 89
all 39128
imp 39129 89
imp 39130 89
all 39131
imp 39132 89
imp 39133 89
all 39134
imp 39135 89
imp 39136 89
all 39137
imp 39138 89
imp 2882 39139
imp 39140 89
imp 39122 39141
imp 39142 89
imp 39143 206
imp 2877 39144
imp 6593 206
imp 6542 39146
all 39147
spec 2054 127 6628
spec 39148 17 39149
spec 39145 5 39150
mp 937 39151 6628
mp 2151 39152 6628
subst 1043 5 0 39153 7589
* 591 0
* 1 313
= 39155 39156
imp 3043 206
imp 3080 3016
imp 39159 89
imp 39160 89
imp 3045 39161
imp 39162 89
imp 39163 89
all 39164
imp 39165 89
imp 39166 89
all 39167
imp 39168 89
imp 39169 89
all 39170
imp 39171 89
imp 39172 89
all 39173
imp 39174 89
imp 597 39175
imp 39176 89
imp 39158 39177
imp 39178 89
imp 39179 206
imp 3043 39180
= 18013 17
imp 39182 89
all 39183
imp 39184 89
imp 39185 206
= 25 1189
imp 39187 89
all 39188
imp 39189 89
= 1931 1941
imp 18047 2029
imp 39192 89
imp 39193 89
imp 39191 39194
imp 39195 89
imp 39196 89
all 39197
imp 39198 89
imp 39199 89
all 39200
imp 39201 89
imp 39202 89
all 39203
imp 39204 89
imp 39205 89
all 39206
imp 39207 89
imp 39190 39208
imp 39209 89
imp 39186 39210
imp 39211 89
imp 39212 206
imp 39185 39213
all 39214
spec 2054 313 6628
spec 39215 183 39216
spec 39181 1 39217
= 3039 6
imp 39219 89
all 39220
imp 39221 89
imp 12273 39222
spec 190 313 6628
spec 39223 17 39224
mp 937 39225 6628
mp 3194 39218 39226
mp 4055 39227 6628
subst 847 1 0 39228 6731
= 39155 1
* 0 183
* 0 313
= 1 39232
= 39232 1
* 0 25874
spec 49 25874 6628
= 39232 48
refl 39231
law 39238
subst 39237 183 25874 26575 39239
subst 39234 39235 0 39236 39240
subst 39233 39231 0 39241 39239
* 6197 0
mul0 6197
law 39244
= 39155 7983
* 313 0
refl 39247
law 39248
subst 39246 313 6197 26151 39249
subst 39230 39243 0 39245 39250
subst 39230 0 39231 39242 39251
subst 39157 0 1 39229 39252
subst 39121 0 5 39154 39253
mp 4058 6628 39254
intro 39255
mp 37052 39120 39256
intro 39257
dne 39258
intro 39259
intro 39260
gen 39261
gen 39262
gen 39263
gen 39264
mp 4064 37051 39265
intro 39266
imp 4461 89
all 39268
spec 1713 127 6628
imp 19572 89
spec 7343 142 7344
mp 14684 39272 23375
spec 35268 17 35269
mp 1968 39274 6628
mp 523 13804 39275
mp 9406 39276 13835
intro 39277
= 82 0
* 69 0
= 39280 1
* 64 0
mul0 64
law 39283
= 39280 7983
refl 2839
law 39286
subst 39285 59 64 11546 39287
subst 39281 39282 0 39284 39288
subst 39279 0 142 19614 39289
* 69 394
= 1 39291
imp 15364 3723
imp 8658 36307
imp 39294 89
imp 39295 89
imp 15370 39296
imp 39297 89
imp 39298 89
all 39299
imp 39300 89
imp 39301 89
all 39302
imp 39303 89
imp 39304 89
all 39305
imp 39306 89
imp 39307 89
all 39308
imp 39309 89
imp 15369 39310
imp 39311 89
imp 39293 39312
imp 39313 89
= 1503 549
= 5896 2072
imp 39316 89
all 39317
imp 39318 89
+ 2077 542
= 17 39320
imp 39321 89
all 39322
imp 39323 89
imp 39324 89
imp 39319 39325
imp 39326 89
imp 39327 89
imp 2069 39328
imp 39329 89
imp 39330 89
imp 1134 39331
imp 39332 89
imp 39333 89
all 39334
imp 39335 89
imp 39336 89
all 39337
imp 39338 89
* 70 394
= 39340 127
imp 4461 39341
imp 1968 39342
imp 39339 39343
imp 39315 39344
imp 39314 39345
= 4900 720
= 1784 2894
imp 39348 89
all 39349
imp 39350 89
+ 2899 549
= 17 39352
imp 39353 89
all 39354
imp 39355 89
imp 39356 89
imp 39351 39357
imp 39358 89
imp 39359 89
imp 2891 39360
imp 39361 89
imp 39362 89
imp 1134 39363
imp 39364 89
imp 39365 89
all 39366
imp 39367 89
imp 39368 89
all 39369
imp 39370 89
= 5927 142
imp 4550 39372
imp 2943 39373
imp 39371 39374
imp 39347 39375
imp 38480 39376
all 39377
= 1492 1361
imp 5620 4222
imp 4220 39380
imp 6572 39381
imp 39379 39382
imp 38511 39383
all 39384
all 39385
imp 1900 1902
imp 1873 39387
imp 1836 39388
imp 1798 39389
imp 38577 39390
all 39391
all 39392
all 39393
imp 19395 1789
imp 17788 1906
imp 39396 89
imp 39397 89
imp 17935 39398
imp 39399 89
imp 39400 89
imp 19401 39401
imp 39402 89
imp 39403 89
all 39404
imp 39405 89
imp 39406 89
all 39407
imp 39408 89
imp 39409 89
all 39410
imp 39411 89
imp 39412 89
all 39413
imp 39414 89
imp 19400 39415
imp 39416 89
imp 39395 39417
imp 39418 89
imp 12779 2006
imp 8658 39420
imp 15370 39421
imp 39419 39422
all 39423
all 39424
all 39425
all 39426
= 15862 542
imp 39428 89
all 39429
imp 39430 89
imp 39431 1789
= 1791 1808
imp 39433 89
all 39434
imp 39435 89
= 1796 5642
imp 19470 1909
imp 39438 89
imp 39439 89
imp 39437 39440
imp 39441 89
imp 39442 89
all 39443
imp 39444 89
imp 39445 89
all 39446
imp 39447 89
imp 39448 89
all 39449
imp 39450 89
imp 39451 89
all 39452
imp 39453 89
imp 39436 39454
imp 39455 89
imp 39432 39456
imp 39457 89
imp 8730 2007
imp 8694 39459
imp 39458 39460
all 39461
all 39462
all 39463
all 39464
all 39465
spec 2016 542 6628
spec 39466 394 39467
spec 39427 142 39468
spec 39394 127 39469
spec 39386 17 39470
spec 39378 5 39471
spec 39346 1 39472
mp 1930 39473 6628
mp 1932 39474 6628
mp 1968 39475 6628
mp 2003 39476 6628
mp 1900 39477 6628
refl 2004
law 39479
subst 39292 2004 17 39478 39480
subst 6157 2004 0 39290 39481
mp 2349 39278 39482
intro 39483
subst 206 0 142 6628 7349
mp 1789 39484 39485
intro 39486
mp 39271 39273 39487
mp 1598 6628 39488
intro 39489
gen 39490
mp 18509 18510 39491
intro 39492
dne 39493
mp 389 6628 39494
intro 39495
gen 39496
mp 39269 39270 39497
intro 39498
dne 39499
mp 523 6628 39500
intro 39501
gen 39502
mp 39269 39270 39503
intro 39504
dne 39505
mp 255 6628 39506
intro 39507
gen 39508
mp 404 6628 39509
intro 39510
dne 39511
intro 39512
intro 39513
gen 39514
gen 39515
gen 39516
mp 4033 39267 39517
intro 39518
= 13 0
mp 4009 6628 6628
intro 39521
intro 39522
mp 4011 6628 39523
intro 39524
dne 39525
mp 4003 39526 6628
subst 1043 5 0 39527 7589
mp 4014 6628 6628
intro 39529
intro 39530
mp 4016 6628 39531
intro 39532
dne 39533
mp 4003 39534 6628
subst 847 1 0 39535 6731
subst 10287 0 1 39536 23404
subst 39520 0 5 39528 39537
subst 5538 8 0 39538 15217
mp 4004 6628 6628
intro 39540
intro 39541
mp 4006 6628 39542
intro 39543
dne 39544
mp 4003 39545 6628
subst 6157 0 8 39539 39546
mp 3978 6628 39547
intro 39548
imp 32162 1789
imp 12221 32165
imp 39551 89
imp 39552 89
all 39553
imp 39554 89
imp 32171 5860
imp 5854 39556
imp 39557 89
imp 39555 39558
imp 39559 89
imp 39560 89
imp 39550 39561
imp 39562 89
imp 39563 89
imp 34963 39564
imp 39565 89
imp 39566 89
all 39567
imp 39568 89
imp 32442 12689
imp 39570 89
imp 39571 89
all 39572
imp 39573 89
imp 39574 32247
imp 39575 89
imp 39576 89
imp 19628 39577
imp 39578 89
imp 39579 89
imp 32429 39580
imp 39581 89
imp 39582 89
all 39583
imp 39584 89
imp 6014 24266
imp 39585 39586
imp 39569 39587
= 5237 0
imp 39589 3723
= 64 4747
imp 39591 89
imp 28629 39592
imp 39593 89
imp 39594 89
all 39595
imp 39596 89
imp 39589 89
imp 39598 12030
imp 12029 39599
imp 39600 89
imp 39597 39601
imp 39602 89
imp 39603 89
imp 39590 39604
imp 39605 89
imp 39606 89
imp 28618 39607
imp 39608 89
imp 39609 89
all 39610
imp 39611 89
imp 12476 12880
imp 39613 89
imp 39614 89
all 39615
imp 39616 89
imp 39617 32306
imp 39618 89
imp 39619 89
imp 15167 39620
imp 39621 89
imp 39622 89
imp 12465 39623
imp 39624 89
imp 39625 89
all 39626
imp 39627 89
imp 9000 12689
imp 39629 89
imp 39630 89
all 39631
imp 39632 89
imp 12695 12030
imp 12029 39634
imp 39635 89
imp 39633 39636
imp 39637 89
imp 39638 89
imp 5508 39639
imp 39640 89
imp 39641 89
imp 12020 39642
imp 39643 89
imp 39644 89
all 39645
imp 39646 89
imp 39647 19739
imp 39628 39648
imp 39612 39649
all 39650
= 4747 0
imp 39652 2393
= 64 5229
imp 39654 89
imp 12549 39655
imp 39656 89
imp 39657 89
all 39658
imp 39659 89
imp 39652 89
imp 39661 12559
imp 5624 39662
imp 39663 89
imp 39660 39664
imp 39665 89
imp 39666 89
imp 39653 39667
imp 39668 89
imp 39669 89
imp 12535 39670
imp 39671 89
imp 39672 89
all 39673
imp 39674 89
imp 13081 2349
imp 11177 13098
imp 39677 89
imp 39678 89
all 39679
imp 39680 89
imp 39681 35830
imp 39682 89
imp 39683 89
imp 39676 39684
imp 39685 89
imp 39686 89
imp 15139 39687
imp 39688 89
imp 39689 89
all 39690
imp 39691 89
imp 12356 12880
imp 39693 89
imp 39694 89
all 39695
imp 39696 89
imp 10619 12559
imp 5624 39698
imp 39699 89
imp 39697 39700
imp 39701 89
imp 39702 89
imp 12867 39703
imp 39704 89
imp 39705 89
imp 12580 39706
imp 39707 89
imp 39708 89
all 39709
imp 39710 89
imp 39711 3978
imp 39692 39712
imp 39675 39713
all 39714
all 39715
imp 19910 2393
= 64 11002
imp 39718 89
imp 5728 39719
imp 39720 89
imp 39721 89
all 39722
imp 39723 89
imp 19911 5687
imp 5681 39725
imp 39726 89
imp 39724 39727
imp 39728 89
imp 39729 89
imp 39717 39730
imp 39731 89
imp 39732 89
imp 5714 39733
imp 39734 89
imp 39735 89
all 39736
imp 39737 89
imp 15680 2349
imp 5770 15683
imp 39740 89
imp 39741 89
all 39742
imp 39743 89
imp 15689 5687
imp 5681 39745
imp 39746 89
imp 39744 39747
imp 39748 89
imp 39749 89
imp 39739 39750
imp 39751 89
imp 39752 89
imp 5756 39753
imp 39754 89
imp 39755 89
all 39756
imp 39757 89
imp 35196 3978
imp 39758 39759
imp 39738 39760
all 39761
all 39762
all 39763
imp 207 39764
imp 3724 39765
imp 3722 39766
imp 32688 3978
imp 35248 39768
imp 35226 39769
all 39770
all 39771
all 39772
imp 207 39773
imp 984 39774
imp 6866 39775
all 39776
spec 3989 394 6628
spec 39777 142 39778
spec 39767 127 39779
mp 4001 39780 6628
mp 2675 39781 6628
mp 2406 39782 6628
spec 39716 17 39783
spec 39651 5 39784
spec 39588 1 39785
mp 4002 6628 6628
intro 39787
intro 39788
mp 4006 6628 39789
intro 39790
dne 39791
mp 4001 39792 6628
mp 3924 39786 39793
mp 4008 6628 6628
intro 39795
intro 39796
mp 4011 6628 39797
intro 39798
dne 39799
mp 4001 39800 6628
mp 3946 39794 39801
mp 4013 6628 6628
intro 39803
intro 39804
mp 4016 6628 39805
intro 39806
dne 39807
mp 4001 39808 6628
mp 3977 39802 39809
mp 3978 6628 39810
intro 39811
mp 4003 39549 39812
intro 39813
dne 39814
intro 39815
intro 39816
intro 39817
gen 39818
gen 39819
gen 39820
intro 39821
intro 39822
gen 39823
gen 39824
gen 39825
mp 4028 39519 39826
intro 39827
imp 39652 983
imp 12356 39655
imp 39830 89
imp 39831 89
all 39832
imp 39833 89
imp 39834 39664
imp 39835 89
imp 39836 89
imp 39829 39837
imp 39838 89
imp 39839 89
imp 12580 39840
imp 39841 89
imp 39842 89
all 39843
imp 39844 89
= 1 2293
imp 39845 39846
imp 5830 3823
imp 32162 3823
imp 3832 5567
all 39850
all 39851
imp 39852 3853
imp 39853 89
imp 39854 89
imp 1134 39855
imp 39856 89
imp 39857 89
all 39858
imp 39859 89
imp 39860 89
all 39861
imp 39862 89
= 3865 5237
imp 39864 89
imp 39863 39865
imp 39866 89
imp 39867 89
all 39868
imp 39869 89
= 5855 69
imp 39871 89
all 39872
imp 39873 89
imp 39874 89
imp 32171 39875
imp 5854 39876
imp 39877 89
imp 39870 39878
imp 39879 89
imp 39880 89
imp 39849 39881
imp 39882 89
imp 39883 89
imp 39848 39884
imp 39885 89
imp 12019 9775
imp 39589 9775
imp 4255 8972
all 39889
all 39890
imp 39891 4276
imp 39892 89
imp 39893 89
imp 1134 39894
imp 39895 89
imp 39896 89
all 39897
imp 39898 89
imp 39899 89
all 39900
imp 39901 89
imp 39902 39592
imp 39903 89
imp 39904 89
all 39905
imp 39906 89
imp 39907 39601
imp 39908 89
imp 39909 89
imp 39888 39910
imp 39911 89
imp 39912 89
imp 39887 39913
imp 39914 89
= 5229 0
imp 39916 983
= 64 4738
imp 39918 89
imp 12388 39919
imp 39920 89
imp 39921 89
all 39922
imp 39923 89
imp 39916 89
imp 39925 5687
imp 5681 39926
imp 39927 89
imp 39924 39928
imp 39929 89
imp 39930 89
imp 39917 39931
imp 39932 89
imp 39933 89
imp 12687 39934
imp 39935 89
imp 39936 89
all 39937
imp 39938 89
imp 39939 23391
all 39940
imp 39915 39941
= 4738 0
imp 39943 983
= 64 29359
imp 39945 89
imp 12878 39946
imp 39947 89
imp 39948 89
all 39949
imp 39950 89
imp 39943 89
imp 39952 12845
imp 12366 39953
imp 39954 89
imp 39951 39955
imp 39956 89
imp 39957 89
imp 39944 39958
imp 39959 89
imp 39960 89
imp 12866 39961
imp 39962 89
imp 39963 89
all 39964
imp 39965 89
imp 39966 1043
all 39967
imp 39842 39968
all 39969
imp 18529 1043
all 39971
imp 13648 39972
all 39973
all 39974
spec 3268 549 6628
spec 39975 3866 39976
spec 39970 3822 39977
spec 39942 59 39978
imp 32442 32710
imp 39980 89
imp 39981 89
all 39982
imp 39983 89
imp 39984 32723
imp 39985 89
imp 39986 89
imp 19628 39987
imp 39988 89
imp 39989 89
imp 32429 39990
imp 39991 89
imp 28374 32759
imp 39993 89
imp 39994 89
all 39995
imp 39996 89
imp 39997 32772
imp 39998 89
imp 39999 89
imp 22729 40000
imp 40001 89
imp 40002 89
imp 28360 40003
imp 40004 89
imp 14382 12689
imp 40006 89
imp 40007 89
all 40008
imp 40009 89
imp 40010 39636
imp 40011 89
imp 40012 89
imp 19628 40013
imp 40014 89
imp 40015 89
imp 15273 40016
imp 40017 89
* 1 163
= 40019 4747
imp 40020 89
imp 39902 40021
imp 40022 89
imp 40023 89
all 40024
imp 40025 89
= 9219 163
imp 40027 89
all 40028
imp 40029 89
imp 40030 89
imp 39598 40031
imp 12029 40032
imp 40033 89
imp 40026 40034
imp 40035 89
imp 40036 89
imp 39888 40037
imp 40038 89
imp 40039 89
imp 39887 40040
imp 40041 89
imp 40018 40042
imp 40005 40043
imp 12695 40044
imp 10619 40045
imp 12529 40046
imp 13081 3723
= 2549 1361
imp 40049 89
imp 29633 40050
imp 40051 89
imp 40052 89
all 40053
imp 40054 89
= 11160 17
imp 40056 89
all 40057
imp 40058 89
imp 40059 89
imp 13104 40060
imp 5624 40061
imp 40062 89
imp 40055 40063
imp 40064 89
imp 40065 89
imp 40048 40066
imp 40067 89
imp 40068 89
imp 29619 40069
imp 40070 89
imp 22943 12880
imp 40072 89
imp 40073 89
all 40074
imp 40075 89
imp 40076 39700
imp 40077 89
imp 40078 89
imp 22729 40079
imp 40080 89
imp 40081 89
imp 22929 40082
imp 40083 89
= 3081 0
imp 12534 40085
imp 39652 40085
imp 36213 10582
all 40088
all 40089
= 695 36219
imp 40091 89
all 40092
imp 40093 89
+ 36224 127
= 17 40095
imp 40096 89
all 40097
imp 40098 89
imp 40099 89
imp 40094 40100
imp 40101 89
imp 40102 89
imp 40090 40103
imp 40104 89
imp 40105 89
imp 1134 40106
imp 40107 89
imp 40108 89
all 40109
imp 40110 89
imp 40111 89
all 40112
imp 40113 89
= 3865 5229
imp 40115 89
imp 40114 40116
imp 40117 89
imp 40118 89
all 40119
imp 40120 89
= 11160 69
imp 40122 89
all 40123
imp 40124 89
imp 40125 89
imp 39661 40126
imp 5624 40127
imp 40128 89
imp 40121 40129
imp 40130 89
imp 40131 89
imp 40087 40132
imp 40133 89
imp 40134 89
imp 40086 40135
imp 40136 89
imp 40084 40137
imp 40071 40138
imp 10619 40139
imp 13104 40140
imp 5635 40141
all 40142
imp 5640 5489
imp 15680 5489
imp 2066 5658
all 40146
all 40147
imp 40148 10551
imp 40149 89
imp 40150 89
imp 1134 40151
imp 40152 89
imp 40153 89
all 40154
imp 40155 89
imp 40156 89
all 40157
imp 40158 89
= 2549 1797
imp 40160 89
imp 40159 40161
imp 40162 89
imp 40163 89
all 40164
imp 40165 89
= 5682 17
imp 40167 89
all 40168
imp 40169 89
imp 40170 89
imp 15689 40171
imp 5681 40172
imp 40173 89
imp 40166 40174
imp 40175 89
imp 40176 89
imp 40145 40177
imp 40178 89
imp 40179 89
imp 40144 40180
imp 40181 89
imp 5770 13098
imp 40183 89
imp 40184 89
all 40185
imp 40186 89
imp 13104 5687
imp 5681 40188
imp 40189 89
imp 40187 40190
imp 40191 89
imp 40192 89
imp 39676 40193
imp 40194 89
imp 40195 89
imp 5756 40196
imp 40197 89
= 23348 0
imp 5640 40199
imp 39916 40199
+ 1845 720
= 184 40202
imp 40203 89
all 40204
imp 40205 89
imp 40206 5658
all 40207
all 40208
+ 1797 542
s 40210
* 40211 5
s 40212
= 695 40213
imp 40214 89
all 40215
imp 40216 89
* 1 40213
+ 40218 127
= 17 40219
imp 40220 89
all 40221
imp 40222 89
imp 40223 89
imp 40217 40224
imp 40225 89
imp 40226 89
imp 40209 40227
imp 40228 89
imp 40229 89
imp 1134 40230
imp 40231 89
imp 40232 89
all 40233
imp 40234 89
imp 40235 89
all 40236
imp 40237 89
= 3865 4738
imp 40239 89
imp 40238 40240
imp 40241 89
imp 40242 89
all 40243
imp 40244 89
= 5682 69
imp 40246 89
all 40247
imp 40248 89
imp 40249 89
imp 39925 40250
imp 5681 40251
imp 40252 89
imp 40245 40253
imp 40254 89
imp 40255 89
imp 40201 40256
imp 40257 89
imp 40258 89
imp 40200 40259
imp 40260 89
imp 40198 40261
imp 40182 40262
imp 13104 40263
imp 15689 40264
imp 12814 40265
all 40266
all 40267
imp 15709 2393
= 2549 1933
imp 40270 89
imp 28514 40271
imp 40272 89
imp 40273 89
all 40274
imp 40275 89
= 12840 17
imp 40277 89
all 40278
imp 40279 89
imp 40280 89
imp 15718 40281
imp 12366 40282
imp 40283 89
imp 40276 40284
imp 40285 89
imp 40286 89
imp 40269 40287
imp 40288 89
imp 40289 89
imp 28500 40290
imp 40291 89
imp 12834 15683
imp 40293 89
imp 40294 89
all 40295
imp 40296 89
imp 15689 12845
imp 12366 40298
imp 40299 89
imp 40297 40300
imp 40301 89
imp 40302 89
imp 39739 40303
imp 40304 89
imp 40305 89
imp 12820 40306
imp 40307 89
imp 12819 3823
imp 39943 3823
imp 3832 11119
all 40311
all 40312
imp 40313 3853
imp 40314 89
imp 40315 89
imp 1134 40316
imp 40317 89
imp 40318 89
all 40319
imp 40320 89
imp 40321 89
all 40322
imp 40323 89
= 3865 29359
imp 40325 89
imp 40324 40326
imp 40327 89
imp 40328 89
all 40329
imp 40330 89
= 12840 69
imp 40332 89
all 40333
imp 40334 89
imp 40335 89
imp 39952 40336
imp 12366 40337
imp 40338 89
imp 40331 40339
imp 40340 89
imp 40341 89
imp 40310 40342
imp 40343 89
imp 40344 89
imp 40309 40345
imp 40346 89
imp 40308 40347
imp 40292 40348
imp 15689 40349
imp 15718 40350
imp 13007 40351
all 40352
all 40353
all 40354
= 2549 1845
imp 40356 89
imp 28930 40357
imp 40358 89
imp 40359 89
all 40360
imp 40361 89
= 13054 17
imp 40363 89
all 40364
imp 40365 89
imp 40366 89
imp 15896 40367
imp 13053 40368
imp 40369 89
imp 40362 40370
imp 40371 89
imp 40372 89
imp 16698 40373
imp 40374 89
imp 40375 89
imp 28916 40376
imp 40377 89
imp 13044 2710
imp 40379 89
imp 40380 89
all 40381
imp 40382 89
imp 40383 18518
imp 40384 89
imp 40385 89
imp 2770 40386
imp 40387 89
imp 40388 89
imp 13013 40389
imp 40390 89
imp 13012 3823
= 34112 0
imp 40393 3823
imp 3832 13030
all 40395
all 40396
imp 40397 3853
imp 40398 89
imp 40399 89
imp 1134 40400
imp 40401 89
imp 40402 89
all 40403
imp 40404 89
imp 40405 89
all 40406
imp 40407 89
* 1845 394
= 3865 40409
imp 40410 89
imp 40408 40411
imp 40412 89
imp 40413 89
all 40414
imp 40415 89
imp 40393 89
= 13054 69
imp 40418 89
all 40419
imp 40420 89
imp 40421 89
imp 40417 40422
imp 13053 40423
imp 40424 89
imp 40416 40425
imp 40426 89
imp 40427 89
imp 40394 40428
imp 40429 89
imp 40430 89
imp 40392 40431
imp 40432 89
imp 40391 40433
imp 40378 40434
imp 2675 40435
imp 15896 40436
imp 13177 40437
all 40438
all 40439
all 40440
all 40441
imp 16159 3763
imp 40443 89
imp 40444 89
all 40445
imp 40446 89
= 13224 17
imp 40448 89
all 40449
imp 40450 89
imp 40451 89
imp 3724 40452
imp 13223 40453
imp 40454 89
imp 40447 40455
imp 40456 89
imp 40457 89
imp 3731 40458
imp 40459 89
imp 40460 89
imp 16145 40461
imp 40462 89
imp 13214 2710
imp 40464 89
imp 40465 89
all 40466
imp 40467 89
imp 40468 16167
imp 40469 89
imp 40470 89
imp 2770 40471
imp 40472 89
imp 40473 89
imp 13183 40474
imp 40475 89
imp 13182 3823
imp 3832 13200
all 40478
all 40479
imp 40480 3853
imp 40481 89
imp 40482 89
imp 1134 40483
imp 40484 89
imp 40485 89
all 40486
imp 40487 89
imp 40488 89
all 40489
imp 40490 89
imp 40491 3868
imp 40492 89
imp 40493 89
all 40494
imp 40495 89
= 13224 69
imp 40497 89
all 40498
imp 40499 89
imp 40500 89
imp 3874 40501
imp 13223 40502
imp 40503 89
imp 40496 40504
imp 40505 89
imp 40506 89
imp 3827 40507
imp 40508 89
imp 40509 89
imp 40477 40510
imp 40511 89
imp 40476 40512
imp 40463 40513
imp 2675 40514
imp 3724 40515
imp 13327 40516
all 40517
all 40518
all 40519
all 40520
all 40521
spec 3901 549 6628
spec 40522 542 40523
spec 40442 394 40524
spec 40355 127 40525
spec 40268 17 40526
spec 40143 5 40527
spec 40047 1 40528
mp 6866 40529 6628
mp 12695 40530 6628
mp 3724 40531 6628
mp 39992 40532 6628
mp 14262 40533 6628
mp 39886 39979 40534
spec 39847 142 40535
mp 39612 40536 6628
mp 23511 6628 40537
intro 40538
gen 40539
mp 14264 6628 40540
intro 40541
dne 40542
mp 21074 6628 40543
intro 40544
gen 40545
mp 3945 6628 40546
intro 40547
dne 40548
intro 40549
intro 40550
intro 40551
gen 40552
gen 40553
gen 40554
intro 40555
intro 40556
intro 40557
gen 40558
gen 40559
gen 40560
mp 3990 39828 40561
intro 40562
imp 5830 9775
imp 32162 9775
imp 4255 5567
all 40566
all 40567
imp 40568 4276
imp 40569 89
imp 40570 89
imp 1134 40571
imp 40572 89
imp 40573 89
all 40574
imp 40575 89
imp 40576 89
all 40577
imp 40578 89
= 37318 5237
imp 40580 89
imp 40579 40581
imp 40582 89
imp 40583 89
all 40584
imp 40585 89
= 5855 378
imp 40587 89
all 40588
imp 40589 89
imp 40590 89
imp 32171 40591
imp 5854 40592
imp 40593 89
imp 40586 40594
imp 40595 89
imp 40596 89
imp 40565 40597
imp 40598 89
imp 40599 89
imp 40564 40600
imp 40601 89
imp 32442 3763
imp 40603 89
imp 40604 89
all 40605
imp 40606 89
imp 3724 32720
imp 5854 40608
imp 40609 89
imp 40607 40610
imp 40611 89
imp 40612 89
imp 3731 40613
imp 40614 89
imp 40615 89
imp 32429 40616
imp 40617 89
imp 12019 40085
imp 39589 40085
imp 36213 8972
all 40621
all 40622
imp 40623 40103
imp 40624 89
imp 40625 89
imp 1134 40626
imp 40627 89
imp 40628 89
all 40629
imp 40630 89
imp 40631 89
all 40632
imp 40633 89
* 1 3509
= 40635 4747
imp 40636 89
imp 40634 40637
imp 40638 89
imp 40639 89
all 40640
imp 40641 89
= 9219 3509
imp 40643 89
all 40644
imp 40645 89
imp 40646 89
imp 39598 40647
imp 12029 40648
imp 40649 89
imp 40642 40650
imp 40651 89
imp 40652 89
imp 40620 40653
imp 40654 89
imp 40655 89
imp 40619 40656
imp 40657 89
= 12530 5
imp 40659 89
all 40660
imp 40661 89
imp 40662 758
imp 5624 40663
spec 11954 720 11955
spec 40664 51 40665
mp 12029 40666 13599
mp 12019 40667 6628
mp 7152 7153 40668
intro 40669
dne 40670
intro 40671
mp 40619 6628 40672
= 0 5237
= 246 4747
imp 40675 89
all 40676
imp 40677 89
spec 10626 5237 10627
= 246 26645
imp 40680 89
all 40681
imp 40682 89
imp 259 40683
imp 17722 40684
spec 266 549 6628
spec 40685 542 40686
imp 10621 89
= 2 720
imp 40689 89
all 40690
imp 40691 89
spec 7343 549 7344
spec 112 549 6628
mp 40692 40693 40694
subst 206 0 549 6628 7349
mp 10618 6628 40696
intro 40697
mp 40688 40695 40698
mp 10625 40687 40699
= 0 542
imp 40701 89
= 2 549
imp 40703 89
all 40704
imp 40705 89
spec 7343 542 7344
spec 112 542 6628
mp 40706 40707 40708
subst 206 0 542 6628 7349
mp 5489 6628 40710
intro 40711
mp 40702 40709 40712
mp 5488 40700 40713
mp 40678 40679 40714
= 1 4747
refl 5237
law 40717
subst 40716 5237 0 6628 40718
mp 40674 40715 40719
intro 40720
mp 39589 40721 6628
intro 40722
dne 40723
intro 40724
mp 40620 6628 40725
= 33227 4262
imp 40727 89
all 40728
imp 40729 89
+ 4267 3509
= 17 40731
imp 40732 89
all 40733
imp 40734 89
imp 40735 89
imp 40730 40736
imp 40737 89
imp 40738 89
imp 40568 40739
imp 40740 89
imp 40741 89
imp 1134 40742
imp 40743 89
imp 40744 89
all 40745
imp 40746 89
imp 40747 89
all 40748
imp 40749 89
* 59 378
= 40751 5237
imp 40752 89
imp 40750 40753
imp 40754 89
spec 40640 59 6628
= 1502 36219
imp 40757 89
all 40758
imp 40759 89
+ 36224 1500
= 17 40761
imp 40762 89
all 40763
imp 40764 89
imp 40765 89
imp 40760 40766
imp 40767 89
imp 40768 89
imp 40623 40769
imp 40770 89
imp 40771 89
imp 1134 40772
imp 40773 89
imp 40774 89
all 40775
imp 40776 89
imp 40777 89
all 40778
imp 40779 89
imp 28374 40780
imp 33296 10582
all 40782
all 40783
s 37168
+ 40785 1
= 40786 33303
imp 40787 89
all 40788
imp 40789 89
+ 33308 37168
= 17 40791
imp 40792 89
all 40793
imp 40794 89
imp 40795 89
imp 40790 40796
imp 40797 89
imp 40798 89
imp 40784 40799
imp 40800 89
imp 40801 89
imp 1134 40802
imp 40803 89
imp 40804 89
all 40805
imp 40806 89
imp 40807 89
all 40808
imp 40809 89
imp 10596 40810
all 40811
imp 12210 1992
imp 40813 89
imp 40814 89
imp 1134 40815
imp 40816 89
imp 40817 89
all 40818
imp 40819 89
imp 40820 89
all 40821
imp 40822 89
+ 1808 542
= 184 40824
imp 40825 89
all 40826
imp 40827 89
imp 40828 5658
all 40829
all 40830
+ 1933 142
s 40832
* 40833 5
s 40834
= 1502 40835
imp 40836 89
all 40837
imp 40838 89
* 1 40835
+ 40840 1500
= 17 40841
imp 40842 89
all 40843
imp 40844 89
imp 40845 89
imp 40839 40846
imp 40847 89
imp 40848 89
imp 40831 40849
imp 40850 89
imp 40851 89
imp 1134 40852
imp 40853 89
imp 40854 89
all 40855
imp 40856 89
imp 40857 89
all 40858
imp 40859 89
imp 23493 40860
all 40861
all 40862
imp 28629 40863
imp 713 11119
all 40865
all 40866
imp 40867 1306
imp 40868 89
imp 40869 89
imp 1134 40870
imp 40871 89
imp 40872 89
all 40873
imp 40874 89
imp 40875 89
all 40876
imp 40877 89
imp 1496 11119
all 40879
all 40880
imp 40881 1520
imp 40882 89
imp 40883 89
imp 1134 40884
imp 40885 89
imp 40886 89
all 40887
imp 40888 89
imp 40889 89
all 40890
imp 40891 89
imp 40878 40892
all 40893
all 40894
imp 10596 40895
all 40896
spec 1537 720 6628
spec 40897 394 40898
spec 40864 5 40899
mp 40823 40900 6628
spec 40812 142 40901
spec 40781 1 40902
mp 32442 40903 6628
mp 40750 6628 40904
* 69 3509
= 40906 1
* 5467 2549
* 3632 5467
= 40909 1
* 549 2549
* 720 5467
= 40912 5855
refl 40911
law 40914
subst 40913 2549 542 6628 40915
= 40909 33368
refl 40908
law 40918
subst 40917 5467 549 6628 40919
subst 40910 40911 5237 40916 40920
* 1 36753
= 1 40909
* 1 3637
* 5 40924
* 5 32391
* 17 40926
= 40927 1
* 64 3637
spec 33373 3637 33375
* 59 3637
* 69 32391
* 1 32391
= 40932 40933
refl 40931
law 40935
subst 40934 59 64 11546 40936
= 1 40932
spec 84 3637 33384
subst 40938 40931 40925 40939 40936
subst 40928 40931 40929 40937 40940
subst 40928 40929 40922 40930 40941
* 127 2549
* 5 40943
* 142 5467
* 17 40945
= 40946 70
= 40945 1
* 5 3509
= 40949 59
refl 37318
law 40951
subst 40950 378 3637 33726 40952
* 1291 17
* 11346 1
* 5 2363
= 40955 40956
spec 85 127 33374
spec 40957 17 40958
* 268 17
* 3415 127
= 40961 1291
spec 10891 1 10892
refl 40960
law 40964
subst 40962 268 1291 40963 40965
= 1 40961
spec 10903 1 10904
spec 36783 17 40968
subst 40967 40960 40943 40969 40965
subst 40948 40960 40954 40966 40970
subst 40948 40954 37318 40959 40971
subst 40948 37318 40924 40953 40972
refl 40944
law 40974
subst 40947 40943 40924 40973 40975
spec 10880 2549 10886
subst 40910 40944 40925 40976 40977
subst 40910 40925 40922 40942 40978
subst 40923 40908 40922 40979 40919
* 64 378
* 27814 3509
= 40982 33371
refl 40981
law 40984
subst 40983 378 3637 33726 40985
= 40906 40635
refl 40751
law 40988
subst 40987 59 64 11546 40989
subst 40907 40981 40929 40986 40990
subst 40907 40929 40922 40930 40991
subst 40907 40922 40908 40980 40992
subst 40907 40908 5237 40921 40993
mp 40752 40905 40994
intro 40995
mp 40755 40756 40996
intro 40997
mp 40642 6628 40998
= 9219 142
imp 41000 89
all 41001
imp 41002 89
imp 41003 89
= 11160 394
imp 41005 89
all 41006
imp 41007 89
imp 41008 89
= 11160 3383
imp 41010 89
all 41011
imp 41012 89
imp 41013 89
imp 12559 41014
imp 41009 41015
imp 5635 41016
imp 5687 40250
imp 40171 41018
imp 12814 41019
all 41020
spec 3706 720 6628
spec 41021 127 41022
spec 41017 17 41023
mp 12529 41024 6628
= 4889 720
imp 41026 89
imp 28629 41027
imp 41028 89
imp 41029 89
all 41030
imp 41031 89
imp 10619 41004
imp 12029 41033
imp 41034 89
imp 41032 41035
imp 41036 89
imp 41037 89
imp 29078 41038
imp 41039 89
imp 41040 89
imp 28618 41041
imp 41042 89
imp 13081 5489
imp 28705 13098
imp 41045 89
imp 41046 89
all 41047
imp 41048 89
imp 41049 35830
imp 41050 89
imp 41051 89
imp 41044 41052
imp 41053 89
imp 41054 89
imp 28694 41055
imp 41056 89
imp 41057 35829
imp 12388 15683
imp 41059 89
imp 41060 89
all 41061
imp 41062 89
imp 41063 39747
imp 41064 89
imp 41065 89
imp 15681 41066
imp 41067 89
imp 41068 89
imp 12687 41069
imp 41070 89
imp 41071 39746
all 41072
imp 13684 13675
all 41074
all 41075
spec 2589 720 6628
spec 41076 549 41077
spec 41073 394 41078
spec 41058 127 41079
mp 41043 41080 6628
mp 12029 41081 13599
mp 10619 41082 6628
mp 41004 41025 41083
= 1291 549
imp 41085 89
imp 28374 41086
imp 41087 89
imp 41088 89
all 41089
imp 41090 89
imp 12695 32769
imp 12029 41092
imp 41093 89
imp 41091 41094
imp 41095 89
imp 41096 89
imp 29066 41097
imp 41098 89
imp 41099 89
imp 28360 41100
imp 41101 89
imp 29633 12880
imp 41103 89
imp 41104 89
all 41105
imp 41106 89
imp 41107 39700
imp 41108 89
imp 41109 89
imp 29078 41110
imp 41111 89
imp 41112 89
imp 29619 41113
imp 41114 89
imp 41115 39699
imp 12388 13098
imp 41117 89
imp 41118 89
all 41119
imp 41120 89
imp 41121 40190
imp 41122 89
imp 41123 89
imp 13082 41124
imp 41125 89
imp 41126 89
imp 12687 41127
imp 41128 89
imp 41129 40189
all 41130
spec 41076 542 41077
spec 41131 142 41132
spec 41116 17 41133
mp 41102 41134 6628
mp 12029 41135 13599
mp 12695 41136 6628
mp 32769 41084 41137
intro 41138
intro 41139
mp 40649 40999 41140
intro 41141
mp 40652 40726 41142
intro 41143
mp 40655 40673 41144
intro 41145
intro 41146
mp 3762 6628 6628
intro 41148
intro 41149
mp 40603 6628 41150
intro 41151
dne 41152
mp 3762 41147 41153
intro 41154
mp 32442 6628 6628
intro 41156
intro 41157
mp 40603 6628 41158
intro 41159
dne 41160
mp 32442 41155 41161
intro 41162
mp 40604 41163 6628
mp 40658 6628 41164
intro 41165
gen 41166
mp 40606 6628 41167
intro 41168
dne 41169
intro 41170
mp 40609 6628 6628
intro 41172
intro 41173
mp 40611 6628 41174
intro 41175
dne 41176
mp 40609 41171 41177
intro 41178
mp 40607 6628 6628
intro 41180
intro 41181
mp 40611 6628 41182
intro 41183
dne 41184
mp 40607 41179 41185
intro 41186
mp 40612 6628 6628
intro 41188
intro 41189
mp 40614 6628 41190
intro 41191
dne 41192
mp 40612 41187 41193
intro 41194
mp 3731 6628 6628
intro 41196
intro 41197
mp 40614 6628 41198
intro 41199
dne 41200
mp 3731 41195 41201
intro 41202
mp 40615 6628 6628
intro 41204
intro 41205
mp 40617 6628 41206
intro 41207
dne 41208
mp 40615 41203 41209
intro 41210
mp 32429 6628 6628
intro 41212
intro 41213
mp 40617 6628 41214
intro 41215
dne 41216
mp 32429 41211 41217
intro 41218
mp 40618 41219 6628
intro 41220
mp 3764 6628 41150
intro 41222
dne 41223
mp 3762 41221 41224
intro 41225
mp 3761 6628 6628
intro 41227
intro 41228
mp 3764 6628 41229
intro 41230
dne 41231
mp 3761 41226 41232
intro 41233
mp 3765 41234 6628
mp 40602 6628 41235
intro 41236
gen 41237
mp 3767 6628 41238
intro 41239
dne 41240
intro 41241
mp 3776 6628 6628
intro 41243
intro 41244
mp 3778 6628 41245
intro 41246
dne 41247
mp 3776 41242 41248
intro 41249
mp 3768 6628 6628
intro 41251
intro 41252
mp 3778 6628 41253
intro 41254
dne 41255
mp 3768 41250 41256
intro 41257
mp 3779 6628 6628
intro 41259
intro 41260
mp 3781 6628 41261
intro 41262
dne 41263
mp 3779 41258 41264
intro 41265
mp 3781 6628 41198
intro 41267
dne 41268
mp 3731 41266 41269
intro 41270
mp 3782 6628 6628
intro 41272
intro 41273
mp 3784 6628 41274
intro 41275
dne 41276
mp 3782 41271 41277
intro 41278
mp 3730 6628 6628
intro 41280
intro 41281
mp 3784 6628 41282
intro 41283
dne 41284
mp 3730 41279 41285
intro 41286
mp 3785 41287 6628
intro 41288
intro 41289
intro 41290
intro 41291
intro 41292
gen 41293
gen 41294
gen 41295
gen 41296
gen 41297
gen 41298
gen 41299
mp 3902 40563 41300
intro 41301
mp 796 6628 11539
intro 41303
intro 41304
intro 41305
intro 41306
gen 41307
gen 41308
gen 41309
mp 3707 41302 41310
intro 41311
imp 3641 298
imp 298 3641
imp 41314 89
imp 41313 41315
= 59 32391
imp 41317 89
all 41318
imp 41319 89
imp 41320 446
imp 446 41320
imp 41322 89
imp 41321 41323
imp 41324 89
imp 11501 41325
imp 11505 527
imp 527 11505
imp 41328 89
imp 41327 41329
imp 41330 89
imp 3674 41331
all 41332
spec 3686 5 6628
spec 41333 17 41334
spec 41326 1 41335
mp 3690 41336 6628
mp 41313 6628 6628
intro 41338
intro 41339
mp 41316 41337 41340
intro 41341
dne 41342
subst 792 69 27814 27820 6628
mp 3641 41343 41344
intro 41345
mp 3691 6628 41346
= 1 378
subst 41348 69 27814 27820 34825
= 70 163
imp 41350 89
all 41351
imp 41352 89
imp 6482 41353
spec 279 1 6628
spec 278 5 41355
spec 41354 17 41356
mp 298 41357 6628
subst 792 27814 69 41349 41358
intro 41359
mp 3692 41347 41360
intro 41361
intro 41362
gen 41363
gen 41364
gen 41365
mp 3699 41312 41366
intro 41367
= 59 163
imp 41369 89
all 41370
imp 41371 89
imp 446 1628
imp 298 41373
all 41374
imp 41375 89
imp 3659 41376
imp 41377 89
imp 41378 89
imp 97 41379
imp 41380 89
= 55 127
imp 41382 89
all 41383
imp 41384 89
imp 527 1628
imp 446 41386
all 41387
imp 41388 89
imp 41385 41389
imp 41390 89
imp 41391 89
imp 3659 41392
imp 41393 89
= 59 3509
imp 41395 89
all 41396
imp 41397 89
= 59 27426
imp 41399 89
all 41400
imp 41401 89
imp 41398 41402
imp 11505 41403
imp 41394 41404
= 55 142
imp 41406 89
all 41407
imp 41408 89
imp 398 1628
imp 527 41410
all 41411
imp 41412 89
imp 41409 41413
imp 41414 89
imp 41415 89
imp 41385 41416
imp 41417 89
= 59 27924
imp 41419 89
all 41420
imp 41421 89
imp 3636 41422
imp 3641 41423
imp 41418 41424
all 41425
imp 3617 527
imp 398 41427
all 41428
imp 41429 89
imp 3609 41430
imp 41431 89
imp 41432 89
imp 3613 41433
imp 41434 89
imp 3631 3641
imp 3636 41436
imp 41435 41437
all 41438
all 41439
spec 3648 1 6628
spec 3647 5 41441
spec 41440 51 41442
spec 41426 17 41443
spec 41405 1 41444
spec 3670 1 6628
spec 3669 5 41446
mp 3674 41447 6628
mp 41381 41445 41448
= 2549 70
spec 41370 17 6628
= 1 163
spec 27818 1 27819
refl 70
law 41454
subst 41452 70 2549 41453 41455
mp 41450 41451 41456
intro 41457
mp 41372 41449 41458
mp 3678 41459 6628
subst 792 27924 17 27934 41460
intro 41461
mp 3679 6628 41462
= 70 3415
imp 41464 89
all 41465
imp 41466 89
imp 10460 41467
spec 278 17 41355
spec 41468 5 41469
mp 446 41470 6628
intro 41471
mp 3680 41463 41472
intro 41473
intro 41474
gen 41475
gen 41476
gen 41477
mp 3687 41368 41478
intro 41479
mp 3659 6628 7760
spec 97 1 6628
mp 97 6628 41482
spec 3651 1 6628
spec 3650 51 41484
spec 11497 1 6628
mp 446 41486 6628
mp 298 41487 6628
mp 845 41485 41488
intro 41489
intro 41490
gen 41491
mp 3662 41483 41492
intro 41493
mp 3665 41481 41494
intro 41495
intro 41496
gen 41497
gen 41498
mp 3671 41480 41499
intro 41500
gen 11612
gen 41502
mp 3652 41501 41503
intro 41504
= 59 32214
imp 41506 89
all 41507
imp 41508 89
= 59 1396
imp 41510 89
all 41511
imp 41512 89
= 59 32217
imp 41514 89
all 41515
imp 41516 89
= 59 4984
imp 41518 89
all 41519
imp 41520 89
imp 41521 298
imp 41517 41522
all 41523
imp 41524 89
imp 41513 41525
imp 41526 89
imp 41527 89
imp 41509 41528
imp 41529 89
imp 41530 89
all 41531
* 394 720
= 59 41533
imp 41534 89
all 41535
imp 41536 89
imp 41537 3335
all 41538
imp 41539 89
imp 298 41540
imp 41541 89
imp 41542 89
imp 41517 41543
imp 41544 89
imp 41545 89
all 41546
imp 41547 89
spec 3600 11346 6628
spec 41548 5467 41549
= 70 32391
imp 41551 89
all 41552
imp 41553 89
= 268 1396
imp 41555 89
all 41556
imp 41557 89
= 268 32214
imp 41559 89
all 41560
imp 41561 89
mp 41527 6628 6628
intro 41563
intro 41564
mp 41529 6628 41565
intro 41566
dne 41567
mp 41524 6628 6628
intro 41569
intro 41570
mp 41526 41568 41571
intro 41572
dne 41573
spec 41523 17 41574
= 3627 3627
spec 41560 394 6628
refl 3627
law 41578
mp 41576 41577 41579
intro 41580
mp 41562 41575 41581
= 3632 3632
spec 41556 142 6628
refl 3632
law 41585
mp 41583 41584 41586
intro 41587
mp 41558 41582 41588
* 142 394
= 268 41590
imp 41591 89
all 41592
imp 41593 89
= 70 41590
imp 41595 89
all 41596
imp 41597 89
imp 796 2367
imp 3441 41599
imp 792 2479
imp 2560 41601
all 41602
spec 800 17 6628
spec 41603 5 41604
spec 41600 32391 41605
= 268 4984
imp 41607 89
all 41608
imp 41609 89
= 268 32217
imp 41611 89
all 41612
imp 41613 89
= 59 32443
imp 41615 89
all 41616
imp 41617 89
imp 41618 446
imp 41537 41619
= 70 4984
imp 41621 89
all 41622
imp 41623 89
all 41620
imp 41625 89
imp 41624 41626
= 70 32217
imp 41628 89
all 41629
imp 41630 89
imp 41627 89
imp 41632 89
imp 41631 41633
mp 41632 6628 6628
intro 41635
intro 41636
mp 41634 6628 41637
intro 41638
dne 41639
mp 41625 6628 6628
intro 41641
intro 41642
mp 41627 41640 41643
intro 41644
dne 41645
spec 41620 17 41646
mp 41614 41647 6628
mp 41610 41648 6628
mp 272 41606 41649
= 59 34609
imp 41651 89
all 41652
imp 41653 89
* 26957 1
= 41655 3383
imp 41656 89
all 41657
imp 41658 89
imp 792 41659
= 37209 10671
imp 41661 89
all 41662
imp 41663 89
imp 792 41664
all 41665
spec 3604 127 6628
spec 41666 1 41667
spec 41660 142 41668
imp 3994 3617
imp 3715 41670
= 2475 542
imp 41672 89
all 41673
imp 41674 89
all 41671
imp 41676 89
imp 41675 41677
= 2475 549
imp 41679 89
all 41680
imp 41681 89
imp 41678 89
imp 41683 89
imp 41682 41684
mp 41683 6628 6628
intro 41686
intro 41687
mp 41685 6628 41688
intro 41689
dne 41690
mp 41676 6628 6628
intro 41692
intro 41693
mp 41678 41691 41694
intro 41695
dne 41696
spec 41671 1 41697
= 36781 32217
imp 41699 89
all 41700
imp 41701 89
imp 41659 792
imp 2675 41703
imp 41664 792
imp 3724 41705
all 41706
spec 2441 127 6628
spec 41707 1 41708
spec 41704 542 41709
mp 2406 41710 6628
= 1 3415
refl 268
law 41713
subst 41712 268 5 6628 41714
mp 41631 6628 6628
intro 41716
intro 41717
mp 41634 6628 41718
intro 41719
dne 41720
subst 41537 5 268 41715 41721
mp 41702 41711 41722
mp 3994 41698 41723
= 36781 4984
imp 41725 89
all 41726
imp 41727 89
spec 41704 394 41709
mp 2406 41729 6628
mp 41624 6628 6628
intro 41731
intro 41732
mp 41627 41640 41733
intro 41734
dne 41735
subst 41618 5 268 41715 41736
mp 41728 41730 41737
mp 3617 41724 41738
mp 398 41669 41739
subst 41654 268 5 6628 41740
mp 41598 41650 41741
mp 41594 6628 41742
intro 41743
gen 41744
mp 795 41589 41745
intro 41746
dne 41747
mp 41554 6628 41748
intro 41749
gen 41750
mp 41532 41550 41751
intro 41752
dne 41753
mp 3641 6628 41754
intro 41755
= 1 3637
= 1291 0
spec 49 17 6628
subst 41758 0 5 14553 41759
refl 27814
law 41761
subst 41757 27814 0 41760 41762
spec 102 1 6628
subst 792 0 27814 41763 41764
mp 3641 6628 41765
intro 41766
mp 984 41756 41767
intro 41768
dne 41769
intro 41770
intro 41771
intro 41772
gen 41773
gen 41774
gen 41775
gen 41776
gen 41777
mp 3649 41505 41778
intro 41779
* 3509 1
= 41781 161
imp 41782 89
all 41783
imp 41784 89
spec 41783 1 6628
* 3509 5
= 41787 1
* 142 163
= 41789 2363
refl 36779
law 41791
subst 41790 70 5 6628 41792
= 1 41789
= 41789 1
subst 41790 70 2549 41453 41792
subst 41795 40943 40924 40973 41796
subst 41794 36779 40924 41797 41792
* 32391 5
= 41799 1
* 17 1291
* 127 11346
= 41802 1
* 2549 127
* 5467 1
* 5 268
= 41805 41806
spec 85 17 33374
spec 41807 127 41808
* 70 127
* 163 142
= 41811 4889
refl 41810
law 41813
subst 41812 70 2549 41453 41814
= 1 41811
spec 36784 1 36785
spec 10883 127 41817
subst 41816 41810 41801 41818 41814
subst 41803 41810 41804 41815 41819
subst 41803 41804 40924 41809 41820
* 127 3415
= 41822 268
refl 36757
law 41824
subst 41823 268 1291 40963 41825
spec 36799 1 36800
subst 41800 36757 41801 41826 41827
subst 41800 41801 40924 41821 41828
= 41787 64
refl 2433
law 41831
subst 41830 378 3637 33726 41832
subst 41788 36756 40924 41829 41833
subst 41788 40924 36779 41798 41834
subst 41788 36779 163 41793 41835
mp 2434 41786 41836
intro 41837
mp 41785 6628 41838
intro 41839
gen 41840
mp 791 6628 41841
intro 41842
dne 41843
intro 41844
gen 41845
gen 41846
gen 41847
mp 3605 41780 41848
intro 41849
= 25 17
imp 41851 89
all 41852
imp 41853 89
imp 398 3335
all 41855
imp 41856 89
imp 298 41857
imp 41858 89
imp 41859 89
imp 527 41860
imp 41861 89
imp 41862 89
all 41863
imp 41864 89
imp 14835 41865
imp 6285 3595
all 41867
spec 3598 5 6628
spec 41868 5 41869
spec 41866 1 41870
spec 107 5 6628
mp 41854 41871 41872
gen 41873
gen 41874
mp 3601 41850 41875
intro 41876
= 25 313
imp 41878 89
all 41879
imp 41880 89
imp 41881 3595
all 41882
all 41883
imp 3598 41884
all 41885
= 25 0
imp 41887 89
all 41888
imp 41889 89
imp 41890 3595
all 41891
all 41892
ind 3598
imp 446 3275
all 41895
imp 41896 89
imp 92 41897
imp 41898 89
imp 41899 89
imp 298 41900
imp 41901 89
spec 3593 1 6628
imp 446 446
imp 298 41904
all 41905
imp 41906 89
imp 1071 41907
imp 41908 89
imp 41909 89
imp 792 41910
imp 41911 89
spec 3273 5 6628
mp 41890 41913 6628
subst 1043 5 0 41914 7589
spec 3283 1 6628
subst 41912 0 5 41915 41916
mp 41902 41903 41917
intro 41918
intro 41919
gen 41920
gen 41921
mp 41893 41894 41922
imp 2349 847
= 3300 17
imp 41925 89
all 41926
imp 41927 89
imp 41928 89
imp 453 41929
imp 41930 89
imp 523 41931
imp 41932 89
imp 41924 41933
imp 41934 89
imp 41935 89
all 41936
spec 3333 1 6628
spec 3332 5 41938
imp 3586 89
all 41940
imp 41941 89
imp 3467 89
all 41943
imp 6321 3595
imp 6547 3595
all 41946
spec 41947 1 6628
spec 41945 17 41948
= 7 591
imp 41950 89
all 41951
imp 41952 89
spec 281 127 8108
= 128 591
imp 41955 89
all 41956
imp 41957 89
spec 34789 313 34790
mp 41932 6628 6628
intro 41960
intro 41961
mp 41934 6628 41962
intro 41963
dne 41964
mp 523 41965 9418
mp 41930 41966 27973
intro 41967
dne 41968
mp 453 41959 41969
mp 41958 41970 6628
mp 41953 41954 41971
mp 393 41949 41972
imp 3617 3451
all 41974
imp 41975 89
imp 527 41976
imp 41977 89
imp 41978 89
imp 398 41979
imp 41980 89
imp 41981 89
all 41982
imp 41983 89
spec 41982 1 6628
imp 1789 14491
+ 2475 127
= 41987 142
imp 41988 89
all 41989
imp 41990 89
imp 41991 89
imp 3508 41992
imp 41993 89
imp 1598 41994
imp 41995 89
imp 41986 41996
imp 41997 89
imp 3617 298
imp 527 41999
all 42000
imp 42001 89
imp 398 42002
imp 42003 89
imp 42004 89
imp 446 42005
imp 42006 89
imp 42007 41981
imp 41998 42008
imp 3723 6641
+ 2676 17
= 42011 394
imp 42012 89
all 42013
imp 42014 89
imp 42015 89
imp 713 42016
imp 42017 89
imp 7274 42018
imp 42019 89
imp 42010 42020
imp 42021 89
imp 3994 298
imp 446 42023
all 42024
imp 42025 89
imp 3617 42026
imp 42027 89
imp 42028 89
imp 298 42029
imp 42030 89
imp 3994 41999
all 42032
imp 42033 89
imp 398 42034
imp 42035 89
imp 42036 89
imp 3617 42037
imp 42038 89
imp 42031 42039
imp 42022 42040
all 42041
imp 5489 3561
= 29030 127
imp 42044 89
all 42045
imp 42046 89
imp 42047 89
imp 1244 42048
imp 42049 89
imp 5488 42050
imp 42051 89
imp 42043 42052
imp 42053 89
imp 3715 298
imp 446 42055
all 42056
imp 42057 89
imp 3994 42058
imp 42059 89
imp 42060 89
imp 298 42061
imp 42062 89
imp 3715 3344
all 42064
imp 42065 89
imp 446 42066
imp 42067 89
imp 42068 89
imp 3994 42069
imp 42070 89
imp 42063 42071
imp 42054 42072
all 42073
all 42074
spec 3591 127 6628
spec 42075 17 42076
spec 42042 5 42077
spec 42009 1 42078
mp 3578 42079 6628
mp 3467 42080 6628
mp 3586 41985 42081
intro 42082
mp 41984 6628 42083
intro 42084
gen 42085
mp 41944 41973 42086
intro 42087
dne 42088
mp 41942 6628 42089
intro 42090
gen 42091
mp 41937 41939 42092
intro 42093
dne 42094
mp 3595 6628 42095
intro 42096
subst 41912 0 5 14553 41916
mp 41902 41903 42098
intro 42099
mp 3595 6628 42100
intro 42101
mp 984 42097 42102
intro 42103
dne 42104
intro 42105
gen 42106
gen 42107
intro 42108
gen 42109
mp 41886 41923 42110
mp 3599 41877 42111
intro 42112
imp 398 41999
all 42114
imp 42115 89
imp 398 42116
imp 42117 89
imp 42118 89
imp 527 42119
imp 42120 89
imp 42121 41981
imp 3617 3335
all 42123
imp 42124 89
imp 298 42125
imp 42126 89
imp 42127 89
imp 398 42128
imp 42129 89
imp 446 41999
all 42131
imp 42132 89
imp 398 42133
imp 42134 89
imp 42135 89
imp 298 42136
imp 42137 89
imp 42130 42138
all 42139
spec 3355 17 6628
spec 42140 127 42141
spec 42122 1 42142
+ 142 2475
= 3393 42144
imp 42145 89
all 42146
imp 42147 89
imp 42148 89
all 42149
imp 42150 89
+ 142 10671
+ 394 2676
= 42152 42153
imp 42154 89
all 42155
imp 42156 89
imp 42157 89
all 42158
imp 42159 89
imp 42007 42121
imp 42160 42161
+ 394 5523
+ 127 3769
= 42163 42164
imp 42165 89
all 42166
imp 42167 89
imp 42168 89
all 42169
imp 42170 89
imp 398 42023
all 42172
imp 42173 89
imp 3617 42174
imp 42175 89
imp 42176 89
imp 527 42177
imp 42178 89
imp 42179 42031
imp 42171 42180
all 42181
+ 142 10910
+ 127 5855
= 42183 42184
imp 42185 89
all 42186
imp 42187 89
imp 42188 89
all 42189
imp 42190 89
imp 527 42055
all 42192
imp 42193 89
imp 3994 42194
imp 42195 89
imp 42196 89
imp 446 42197
imp 42198 89
imp 42199 42063
imp 42191 42200
all 42201
all 42202
spec 3472 127 6628
spec 42203 5 42204
spec 42182 17 42205
spec 42162 1 42206
imp 1789 2762
= 28149 142
imp 42209 89
all 42210
imp 42211 89
imp 42212 89
imp 3518 42213
imp 42214 89
imp 1598 42215
imp 42216 89
imp 42208 42217
imp 42218 89
+ 17 10671
= 42220 42153
imp 42221 89
all 42222
imp 42223 89
imp 42224 89
all 42225
imp 42226 89
imp 42219 42227
+ 542 268
= 3371 42229
imp 42230 89
all 42231
imp 42232 89
imp 42233 89
all 42234
imp 42235 89
imp 28104 42236
all 42237
spec 3559 17 6628
spec 42238 127 42239
spec 42228 5 42240
mp 3578 42241 6628
mp 42151 42207 42242
mp 3467 42243 6628
mp 3459 42143 42244
intro 42245
intro 42246
gen 42247
gen 42248
gen 42249
gen 42250
mp 3592 42113 42251
intro 42252
imp 3477 5382
imp 42254 89
imp 42255 89
all 42256
imp 42257 89
imp 523 42258
imp 42259 89
imp 5321 42260
imp 42261 89
imp 42262 89
all 42263
= 3285 394
imp 42265 89
imp 453 42266
imp 42267 89
imp 42268 89
all 42269
imp 42270 89
imp 255 42271
imp 42272 89
imp 3495 42273
imp 42274 89
imp 42275 89
all 42276
imp 42277 89
spec 3503 17 6628
spec 42278 5 42279
+ 394 2363
= 3416 42281
imp 42282 89
all 42283
imp 42284 89
imp 42285 89
all 42286
imp 42287 89
spec 42286 1 6628
+ 5 70
+ 127 29345
= 42290 42291
spec 3551 0 6628
= 3371 1
+ 163 17
= 42295 1
* 127 0
+ 142 42297
= 1 42298
= 42298 1
= 42298 143
refl 42291
law 42302
subst 42301 29345 0 29347 42303
subst 42300 23309 127 23316 42304
subst 42299 42291 127 42305 42303
= 5 127
imp 2349 42307
+ 268 17
= 42309 142
imp 42310 89
all 42311
imp 42312 89
imp 42313 89
imp 1378 42314
imp 42315 89
imp 523 42316
imp 42317 89
imp 42308 42318
imp 42319 89
= 162 394
imp 42321 89
imp 3518 42322
imp 42323 89
imp 42324 89
all 42325
imp 42326 89
imp 389 42327
imp 42328 89
imp 2394 42329
imp 42330 89
imp 28134 5381
imp 42331 42332
spec 28163 1 28192
spec 42333 5 42334
mp 42262 42335 6628
mp 42320 42336 6628
subst 42296 127 42291 42306 42337
+ 2549 5
= 1 42295
= 42295 42
refl 3318
law 42342
subst 42341 70 2549 41453 42343
subst 42340 3318 42339 42344 42343
+ 5 2549
spec 24115 2549 24116
= 3371 25
refl 42290
law 42349
subst 42348 70 2549 41453 42350
subst 42294 42346 42339 42347 42351
subst 42294 42339 3318 42345 42352
subst 42294 3318 42291 42338 42353
mp 42292 42293 42354
intro 42355
mp 3553 42289 42356
intro 42357
mp 42288 6628 42358
intro 42359
gen 42360
mp 42264 42280 42361
intro 42362
dne 42363
intro 42364
gen 42365
gen 42366
gen 42367
mp 3560 42253 42368
intro 42369
imp 28134 3482
imp 28121 42371
imp 389 42372
imp 28160 3523
imp 28147 42374
imp 1598 42375
all 42376
imp 28186 26414
imp 28174 42378
imp 523 42379
all 42380
all 42381
spec 3541 127 6628
spec 42382 17 42383
spec 42377 5 42384
spec 42373 1 42385
mp 523 42386 9418
mp 3489 42387 6628
mp 3311 42388 6628
mp 3288 42389 27965
intro 42390
dne 42391
mp 3286 6628 42392
intro 42393
mp 3299 6628 6628
intro 42395
intro 42396
mp 3310 6628 42397
intro 42398
dne 42399
mp 2349 42400 6628
= 378 1
* 0 5
spec 49 5 6628
= 378 2549
subst 42405 17 0 6628 34825
subst 42402 42403 0 42404 42406
subst 27831 69 0 42407 27833
subst 27813 2 1 15214 42408
subst 27813 1 127 42401 42409
mp 3286 6628 42410
intro 42411
mp 2362 42394 42412
intro 42413
dne 42414
intro 42415
intro 42416
gen 42417
gen 42418
gen 42419
gen 42420
mp 3548 42370 42421
intro 42422
mp 3486 6628 6628
intro 42424
intro 42425
mp 3488 6628 42426
intro 42427
dne 42428
mp 523 42429 6628
= 475 142
imp 42431 89
imp 3566 42432
imp 42433 89
= 3567 394
imp 42435 89
all 42436
imp 42437 89
imp 42438 89
imp 3566 42439
imp 42440 89
imp 3508 42436
imp 42442 89
= 30732 542
imp 42444 89
imp 27133 42445
imp 42446 89
imp 6157 6033
= 34805 394
imp 42449 89
imp 541 42450
imp 42451 89
= 695 542
imp 42453 89
all 42454
imp 42455 89
+ 3825 17
= 42457 542
imp 42458 89
imp 42456 42459
imp 42460 89
= 27134 542
imp 42462 89
imp 27133 42463
imp 42464 89
= 142 5
imp 42466 3525
imp 42467 89
imp 42465 42468
imp 42461 42469
= 592 549
imp 42471 89
all 42472
imp 42473 89
+ 3866 127
= 42475 549
imp 42476 89
imp 42474 42477
imp 42478 89
= 27164 549
imp 42480 89
imp 27163 42481
imp 42482 89
imp 6157 89
imp 35786 42484
imp 42485 89
imp 42483 42486
imp 42479 42487
all 42488
= 31804 720
imp 42490 89
imp 30913 42491
imp 42492 89
= 5524 720
imp 42494 89
imp 5494 42495
imp 42496 89
imp 35804 3525
imp 42498 89
imp 42497 42499
imp 42493 42500
all 42501
all 42502
= 695 1361
imp 42504 89
all 42505
imp 42506 89
+ 10665 17
= 42508 1361
imp 42509 89
imp 42507 42510
imp 42511 89
= 26351 1361
imp 42513 89
imp 26350 42514
imp 42515 89
imp 42516 3527
imp 42512 42517
all 42518
all 42519
all 42520
= 3510 1797
imp 42522 89
imp 3508 42523
imp 42524 89
= 3519 1797
imp 42526 89
imp 3518 42527
imp 42528 89
imp 42529 3527
imp 42525 42530
all 42531
all 42532
all 42533
all 42534
spec 3534 394 6628
spec 42535 142 42536
spec 42521 127 42537
spec 42503 5 42538
spec 42489 1 42539
spec 42470 17 42540
mp 42452 42541 6628
mp 42443 42542 6628
mp 3561 6628 6628
intro 42544
intro 42545
mp 42448 42543 42546
intro 42547
dne 42548
subst 42447 5 17 42549 6628
intro 42550
mp 3508 6628 6628
mp 42435 42552 6628
intro 42553
mp 42443 42551 42554
mp 3514 6628 42555
intro 42556
gen 42557
mp 42437 6628 42558
intro 42559
dne 42560
intro 42561
mp 42438 6628 6628
intro 42563
intro 42564
mp 42440 6628 42565
intro 42566
dne 42567
mp 42438 42562 42568
intro 42569
mp 42440 6628 8342
intro 42571
dne 42572
mp 3566 42570 42573
intro 42574
imp 2393 6641
imp 389 42441
imp 42577 89
imp 42576 42578
mp 42577 6628 6628
intro 42580
intro 42581
mp 42579 6628 42582
intro 42583
dne 42584
mp 389 42585 6628
mp 42441 42575 42586
intro 42587
mp 3479 6628 6628
intro 42589
intro 42590
mp 3481 6628 42591
intro 42592
dne 42593
mp 3479 42588 42594
intro 42595
mp 3477 6628 6628
intro 42597
intro 42598
mp 3481 6628 42599
intro 42600
dne 42601
mp 3477 42596 42602
intro 42603
mp 3482 42604 6628
mp 42434 6628 42605
intro 42606
gen 42607
mp 3484 42430 42608
intro 42609
dne 42610
intro 42611
intro 42612
intro 42613
gen 42614
gen 42615
gen 42616
gen 42617
mp 3542 42423 42618
intro 42619
= 246 591
imp 42621 89
all 42622
imp 42623 89
imp 14792 259
imp 42624 42625
spec 7901 183 7902
spec 42626 142 42627
spec 24845 17 24846
mp 9411 42629 9413
mp 9981 42628 42630
intro 42552
intro 42632
mp 3513 6628 42633
intro 42634
dne 42635
mp 3508 42631 42636
mp 1598 30636 42637
= 142 17
imp 2732 89
imp 42639 42640
imp 42641 89
= 592 6
imp 42643 89
all 42644
imp 42645 89
* 208 142
+ 42647 127
= 42648 542
imp 42649 89
imp 42646 42650
imp 42651 89
* 208 17
+ 42653 5
= 42654 542
imp 42655 89
imp 188 42656
imp 42657 89
imp 10068 10474
imp 13458 42659
spec 229 142 6628
spec 42660 17 42661
= 695 183
imp 42663 89
all 42664
imp 42665 89
* 6 127
+ 42667 17
= 42668 549
+ 58 142
= 42670 549
imp 42671 393
imp 42669 42672
imp 42666 42673
+ 1634 127
= 42675 720
+ 1753 394
= 42677 720
imp 42678 219
imp 42676 42679
imp 3123 42680
all 42681
+ 4056 142
= 42683 1361
= 617 1361
imp 42685 219
imp 42684 42686
imp 2971 42687
all 42688
all 42689
= 599 1797
= 602 1797
imp 42692 219
imp 42691 42693
imp 597 42694
all 42695
all 42696
all 42697
= 599 1933
= 602 1933
imp 42700 219
imp 42699 42701
imp 597 42702
all 42703
all 42704
all 42705
all 42706
spec 611 542 6628
spec 42707 1 42708
spec 42698 5 42709
spec 42690 127 42710
spec 42682 17 42711
spec 42674 142 42712
mp 188 42713 6628
mp 42655 42714 6628
mp 42649 42715 6628
mp 10180 42662 42716
= 1807 183
imp 42718 89
all 42719
imp 42720 89
* 6 394
+ 42722 142
= 42723 549
+ 58 17
= 42725 549
imp 42726 10068
imp 42724 42727
imp 42721 42728
= 5896 313
imp 42730 89
all 42731
imp 42732 89
+ 1634 394
= 42734 720
+ 1753 127
= 42736 720
imp 42737 219
imp 42735 42738
imp 42733 42739
all 42740
= 1784 591
imp 42742 89
all 42743
imp 42744 89
+ 4056 542
= 42746 1361
imp 42747 42686
imp 42745 42748
all 42749
all 42750
spec 42698 127 42709
spec 42751 5 42752
spec 42741 142 42753
spec 42729 17 42754
mp 42646 42755 6628
mp 42649 42756 6628
mp 42655 42757 6628
mp 8267 42717 42758
mp 42639 6628 42759
+ 42647 5
= 42648 42761
= 23990 42
imp 42763 42639
= 12440 13
imp 42765 35786
all 42766
spec 46 127 6628
spec 42767 5 42768
spec 42764 42647 42769
= 42723 1
= 42668 42725
subst 4551 142 17 42759 9201
refl 42654
law 42774
subst 42772 17 142 42773 42775
= 1 42668
subst 42777 42654 542 6628 42775
subst 10956 42654 42761 42776 42778
subst 42771 542 42761 42779 6628
mp 42762 42770 42780
mp 2732 42760 42781
intro 42782
intro 42783
mp 42655 6628 6628
intro 42785
intro 42786
mp 42657 6628 42787
intro 42788
dne 42789
mp 42655 42784 42790
intro 42791
mp 188 6628 6628
intro 42793
intro 42794
mp 42657 6628 42795
intro 42796
dne 42797
mp 188 42792 42798
intro 42799
+ 1291 17
= 42801 549
imp 42802 89
imp 7851 42803
imp 42804 89
subst 42805 394 208 6628 6628
mp 42658 42800 42806
intro 42807
mp 42649 6628 6628
intro 42809
intro 42810
mp 42651 6628 42811
intro 42812
dne 42813
mp 42649 42808 42814
intro 42815
mp 42646 6628 6628
intro 42817
intro 42818
mp 42651 6628 42819
intro 42820
dne 42821
mp 42646 42816 42822
intro 42823
* 1 394
+ 42825 142
= 42826 549
imp 42827 89
imp 12273 42828
imp 42829 89
subst 42830 394 208 6628 6628
mp 42652 42824 42831
mp 42642 6628 42832
intro 42833
gen 42834
mp 30635 42638 42835
intro 42836
dne 42837
intro 42838
intro 42839
gen 42840
gen 42841
gen 42842
gen 42843
gen 42844
gen 42845
mp 3535 42620 42846
intro 42847
= 3285 142
imp 42849 89
imp 453 42850
imp 42851 89
imp 42852 89
all 42853
imp 42854 89
imp 42855 89
all 42856
imp 42857 89
imp 259 42858
spec 3297 5 6628
spec 42859 1 42860
mp 259 42861 7936
imp 42264 89
imp 27684 89
all 42864
imp 42865 89
spec 42864 5 6628
imp 3482 28121
imp 3523 28147
all 42869
imp 26414 28174
all 42871
all 42872
spec 3493 127 6628
spec 42873 17 42874
spec 42870 5 42875
spec 42868 1 42876
mp 3289 42877 6628
mp 3489 42867 42878
intro 42879
mp 42866 6628 42880
intro 42881
gen 42882
mp 3291 6628 42883
intro 42884
dne 42885
mp 42863 6628 42886
intro 42887
gen 42888
mp 3294 42862 42889
intro 42890
dne 42891
mp 3502 6628 42892
intro 42893
imp 206 2598
* 5 0
+ 42896 1
= 42897 17
imp 42898 89
imp 409 42899
imp 42900 89
imp 42901 89
all 42902
imp 42903 89
imp 259 42904
imp 42905 89
imp 42895 42906
imp 42907 89
spec 3500 0 6628
intro 7349
mp 42895 6628 42910
dne 34834
intro 42912
mp 42905 42911 42913
intro 42914
mp 42908 42909 42915
intro 42916
mp 3502 6628 42917
intro 42918
mp 207 42894 42919
intro 42920
dne 42921
gen 42922
gen 42923
mp 3504 42848 42924
intro 42925
imp 201 259
imp 9812 42927
spec 7901 208 7902
spec 42928 17 42929
spec 24845 1 24846
mp 112 42931 7931
mp 250 42930 42932
mp 453 42933 27976
mp 523 13804 42934
mp 9406 42935 13835
intro 42936
dne 42937
intro 42938
mp 2350 6628 42939
spec 3483 1 6628
mp 3289 42941 6628
intro 42942
intro 42943
mp 3486 42940 42944
intro 42945
intro 42946
gen 42947
gen 42948
gen 42949
gen 42950
mp 3494 42926 42951
intro 42952
+ 127 69
+ 0 70
= 42954 42955
imp 42956 89
all 42957
imp 42958 89
imp 42959 89
all 42960
imp 42961 89
spec 3381 1 6628
spec 3380 5 42963
+ 142 69
= 42965 42955
imp 42966 89
all 42967
imp 42968 89
imp 42969 89
all 42970
imp 42971 89
+ 142 70
= 42954 42973
imp 42974 89
all 42975
imp 42976 89
imp 42977 89
all 42978
imp 42979 89
+ 142 163
+ 394 268
= 42981 42982
imp 42983 89
all 42984
imp 42985 89
imp 42986 89
all 42987
imp 42988 89
+ 394 163
+ 17 268
= 42990 42991
imp 42992 89
all 42993
imp 42994 89
imp 42995 89
all 42996
imp 42997 89
= 42981 42991
imp 42999 89
all 43000
imp 43001 89
imp 43002 89
all 43003
imp 43004 89
imp 42998 43005
imp 42989 43006
+ 394 3415
= 43008 3426
imp 43009 89
all 43010
imp 43011 89
imp 43012 89
all 43013
imp 43014 89
= 43008 3417
imp 43016 89
all 43017
imp 43018 89
imp 43019 89
all 43020
imp 43021 89
imp 3424 43022
imp 43015 43023
all 43024
spec 3413 1 6628
spec 3412 5 43026
spec 43025 17 43027
spec 43007 0 43028
+ 127 70
= 42965 43030
imp 43031 89
all 43032
imp 43033 89
imp 43034 89
all 43035
imp 43036 89
= 3371 42982
imp 43038 89
all 43039
imp 43040 89
imp 43041 89
all 43042
imp 43043 89
imp 42998 43044
spec 3436 1 6628
spec 3435 17 43046
spec 43045 5 43047
+ 394 10671
+ 17 2676
= 43049 43050
imp 43051 89
all 43052
imp 43053 89
imp 43054 89
all 43055
imp 43056 89
imp 43057 42998
imp 6977 43058
+ 127 5523
+ 17 3769
= 43060 43061
imp 43062 89
all 43063
imp 43064 89
imp 43065 89
all 43066
imp 43067 89
imp 43068 3424
imp 7391 43069
all 43070
spec 3446 1 6628
spec 3445 127 43072
spec 43071 17 43073
spec 43059 5 43074
mp 3456 6628 6628
intro 43076
intro 43077
mp 3458 6628 43078
intro 43079
dne 43080
mp 527 6628 6628
intro 43082
intro 43083
mp 3455 43081 43084
intro 43085
dne 43086
mp 527 43075 43087
mp 3392 43088 6628
mp 43037 43048 43089
mp 42980 43029 43090
spec 3449 1 6628
spec 3448 17 43092
mp 3458 6628 11239
intro 43094
dne 43095
mp 446 43093 43096
mp 42972 43091 43097
mp 42962 42964 43098
mp 298 6628 43099
mp 527 6628 43087
imp 3617 446
imp 398 43102
all 43103
imp 43104 89
imp 6977 43105
imp 43106 89
imp 43107 89
imp 10460 43108
mp 43107 6628 6628
intro 43110
intro 43111
mp 43109 6628 43112
intro 43113
dne 43114
mp 43104 6628 6628
intro 43116
intro 43117
mp 43106 43115 43118
intro 43119
dne 43120
spec 43103 1 43121
+ 394 69
= 43123 42955
imp 43124 89
all 43125
imp 43126 89
imp 43127 89
all 43128
imp 43129 89
spec 3380 127 42963
= 43123 42973
imp 43132 89
all 43133
imp 43134 89
imp 43135 89
all 43136
imp 43137 89
+ 542 163
= 43139 42982
imp 43140 89
all 43141
imp 43142 89
imp 43143 89
all 43144
imp 43145 89
= 43139 42991
imp 43147 89
all 43148
imp 43149 89
imp 43150 89
all 43151
imp 43152 89
imp 42998 43153
imp 43146 43154
+ 549 3415
= 43156 3426
imp 43157 89
all 43158
imp 43159 89
imp 43160 89
all 43161
imp 43162 89
= 43156 3417
imp 43164 89
all 43165
imp 43166 89
imp 43167 89
all 43168
imp 43169 89
imp 3424 43170
imp 43163 43171
all 43172
spec 3412 127 43026
spec 43173 17 43174
spec 43155 0 43175
+ 394 70
= 42965 43177
imp 43178 89
all 43179
imp 43180 89
imp 43181 89
all 43182
imp 43183 89
spec 43045 127 43047
= 42163 43061
imp 43186 89
all 43187
imp 43188 89
imp 43189 89
all 43190
imp 43191 89
imp 43192 42998
imp 7202 43193
+ 127 10910
+ 17 5855
= 43195 43196
imp 43197 89
all 43198
imp 43199 89
imp 43200 89
all 43201
imp 43202 89
imp 43203 3424
imp 10447 43204
all 43205
spec 3445 142 43072
spec 43206 17 43207
spec 43194 127 43208
mp 398 43209 6628
+ 142 2676
= 43049 43211
imp 43212 89
all 43213
imp 43214 89
imp 43215 89
all 43216
imp 43217 89
+ 542 5523
= 43219 43061
imp 43220 89
all 43221
imp 43222 89
imp 43223 89
all 43224
imp 43225 89
+ 17 5523
+ 542 3769
= 43227 43228
imp 43229 89
all 43230
imp 43231 89
imp 43232 89
all 43233
imp 43234 89
imp 43226 43235
+ 17 10910
= 43237 42184
imp 43238 89
all 43239
imp 43240 89
imp 43241 89
all 43242
imp 43243 89
imp 43203 43244
all 43245
spec 3436 142 6628
spec 43246 127 43247
spec 43236 17 43248
mp 43218 43249 6628
mp 42160 43210 43250
mp 43184 43185 43251
mp 43138 43176 43252
mp 446 43093 6628
mp 42972 43253 43254
mp 43130 43131 43255
mp 527 43122 43256
mp 398 43257 6628
intro 43258
intro 43259
gen 43260
mp 3461 43101 43261
intro 43262
mp 3464 43100 43263
intro 43264
intro 43265
intro 43266
gen 43267
gen 43268
gen 43269
gen 43270
mp 3473 42953 43271
intro 43272
+ 0 2363
= 3416 43274
imp 43275 89
all 43276
imp 43277 89
imp 43278 89
all 43279
imp 43280 89
+ 17 42297
= 43282 3372
imp 43283 89
all 43284
imp 43285 89
spec 43279 0 6628
+ 5 29345
= 43288 42955
spec 43284 1 6628
= 43282 1
= 163 1
+ 0 163
= 1 43293
= 43293 1
+ 0 2549
spec 3 2549 6628
= 43293 2
refl 42955
law 43299
subst 43298 70 2549 41453 43300
subst 43295 43296 2549 43297 43301
subst 43294 42955 2549 43302 43300
subst 43292 2549 42955 43303 41453
subst 41452 70 5 6628 41455
subst 3524 70 42955 43304 43305
= 43282 25
refl 43288
law 43308
subst 43307 29345 0 29347 43309
subst 43291 9868 5 26518 43310
subst 43291 5 42955 43306 43311
mp 43289 43290 43312
intro 43313
mp 43286 43287 43314
intro 43315
mp 43281 6628 43316
intro 43317
gen 43318
mp 791 6628 43319
intro 43320
dne 43321
intro 43322
gen 43323
gen 43324
mp 3450 43273 43325
intro 43326
+ 127 2676
= 42152 43328
imp 43329 89
all 43330
imp 43331 89
imp 43332 89
all 43333
imp 43334 89
+ 142 3769
= 42163 43336
imp 43337 89
all 43338
imp 43339 89
imp 43340 89
all 43341
imp 43342 89
+ 542 10910
+ 394 5855
= 43344 43345
imp 43346 89
all 43347
imp 43348 89
imp 43349 89
all 43350
imp 43351 89
* 549 378
+ 394 43353
= 43354 43336
imp 43355 89
all 43356
imp 43357 89
spec 43350 69 6628
* 542 69
+ 142 43360
+ 127 37210
= 43361 43362
spec 43356 70 6628
= 43354 1
* 25981 5
+ 142 43366
* 5495 17
+ 394 43368
= 43369 1
+ 394 25981
= 43371 1
= 42152 1
+ 127 37209
* 5495 5
+ 142 43375
= 43376 1
* 1 25740
+ 43378 127
* 549 163
+ 142 43380
= 1 43381
= 43381 1
+ 127 43378
spec 26135 43378 26136
= 43381 143
= 43380 1
* 542 2549
* 549 5467
= 43389 1
* 1 25981
* 5 5495
= 43392 59
refl 43391
law 43394
subst 43393 25981 25740 25988 43395
* 25657 17
* 1194 1
* 5 3769
= 43398 43399
spec 85 542 33374
spec 43400 17 43401
* 2676 17
* 5523 127
= 43404 1291
refl 43403
law 43406
subst 43405 2676 25657 25702 43407
= 1 43404
spec 38936 1 38937
spec 37183 17 43410
subst 43409 43403 43388 43411 43407
subst 43390 43403 43397 43408 43412
subst 43390 43397 43391 43402 43413
subst 43390 43391 43378 43396 43414
= 43380 3769
refl 37210
law 43417
subst 43416 70 2549 41453 43418
subst 43387 43388 43378 43415 43419
refl 43362
law 43421
subst 43386 37210 43378 43420 43422
subst 43383 43384 43379 43385 43423
subst 43382 43362 43379 43424 43422
= 43376 143
= 43375 1
* 25757 5
= 43428 1
* 17 25657
* 127 1194
= 43431 1
* 2549 542
spec 41807 542 41808
* 70 542
* 163 549
= 43436 25682
refl 43435
law 43438
subst 43437 70 2549 41453 43439
= 1 43436
spec 10883 542 41817
subst 43441 43435 43430 43442 43439
subst 43432 43435 43433 43440 43443
subst 43432 43433 43378 43434 43444
* 127 5523
= 43446 268
refl 37196
law 43448
subst 43447 2676 25657 25702 43449
spec 38920 1 38921
subst 43429 37196 43430 43450 43451
subst 43429 43430 43378 43445 43452
= 43375 64
refl 37209
law 43455
subst 43454 25981 25740 25988 43456
subst 43427 37195 43378 43453 43457
refl 43374
law 43459
subst 43426 37209 43378 43458 43460
subst 43377 43384 43379 43385 43461
subst 43377 43379 43362 43425 43462
+ 142 64
= 42152 43464
= 1 5495
refl 25981
law 43467
subst 43466 25981 394 6628 43468
refl 3385
law 43470
subst 43465 394 25981 43469 43471
subst 43373 43374 43362 43463 43472
subst 43372 3385 43362 43473 6628
+ 394 2549
= 43369 43475
refl 43367
law 43477
subst 43476 25981 394 6628 43478
subst 43370 3384 43362 43474 43479
+ 38745 142
= 1 43369
+ 142 38745
spec 12441 38745 12442
= 43369 2528
= 43368 1
* 25740 5
* 25757 17
= 43488 1
* 17 1139
* 127 25756
= 43491 1
= 1 37116
spec 36780 542 36786
subst 43493 37113 43490 43494 38859
subst 43492 37113 38855 38860 43495
subst 43492 38855 38745 38856 43496
* 17 10671
* 127 5509
= 43499 268
refl 43498
law 43501
subst 43500 10671 1139 25994 43502
spec 38920 5 38921
subst 43489 43498 43490 43503 43504
subst 43489 43490 38745 43497 43505
= 43368 2549
refl 43366
law 43508
subst 43507 25981 25740 25988 43509
subst 43486 43487 38745 43506 43510
subst 43485 43366 38745 43511 43478
subst 43370 43483 43481 43484 43512
subst 43482 43367 43481 43513 43478
= 43354 2528
= 43353 1
= 43353 3769
refl 43360
law 43518
subst 43517 69 27814 27820 43519
subst 43516 38895 38745 39030 43520
refl 43361
law 43522
subst 43515 43360 38745 43521 43523
subst 43365 43483 43481 43484 43524
subst 43365 43481 43367 43514 43525
subst 43365 43367 43362 43480 43526
mp 43363 43364 43527
intro 43528
mp 43358 43359 43529
intro 43530
mp 43352 6628 43531
intro 43532
gen 43533
mp 3388 6628 43534
intro 43535
dne 43536
mp 43343 6628 43537
intro 43538
gen 43539
mp 3391 6628 43540
intro 43541
dne 43542
mp 43335 6628 43543
intro 43544
gen 43545
mp 3440 6628 43546
intro 43547
dne 43548
intro 43549
intro 43550
gen 43551
gen 43552
gen 43553
gen 43554
mp 3447 43327 43555
intro 43556
spec 42158 1 6628
= 3417 3416
spec 42146 5 6628
+ 142 26957
= 1 43561
refl 3416
law 43563
subst 43562 3416 3417 6628 43564
mp 43559 43560 43565
intro 43566
mp 42148 43558 43567
intro 43568
mp 42160 6628 43569
intro 43570
gen 43571
mp 3420 6628 43572
intro 43573
dne 43574
mp 42151 6628 43575
intro 43576
gen 43577
mp 3423 6628 43578
intro 43579
dne 43580
intro 43581
gen 43582
gen 43583
gen 43584
mp 3437 43557 43585
intro 43586
= 43049 43328
imp 43588 89
all 43589
imp 43590 89
imp 43591 89
all 43592
imp 43593 89
= 43219 43336
imp 43595 89
all 43596
imp 43597 89
imp 43598 89
all 43599
imp 43600 89
+ 549 10910
= 43602 43345
imp 43603 89
all 43604
imp 43605 89
imp 43606 89
all 43607
imp 43608 89
+ 720 26645
+ 542 9219
= 43610 43611
imp 43612 89
all 43613
imp 43614 89
imp 43615 89
all 43616
imp 43617 89
* 720 148
+ 549 43619
= 43620 43345
imp 43621 89
all 43622
imp 43623 89
spec 43616 150 6628
* 549 150
+ 542 43626
+ 142 25999
= 43627 43628
spec 43622 25 6628
= 43620 1
+ 542 5495
+ 43632 5523
+ 549 26707
+ 43634 15804
= 43635 1
+ 394 5509
+ 43637 5523
+ 542 10665
+ 43639 15804
= 43640 1
+ 42163 5509
+ 542 15804
+ 43643 10665
= 43644 1
+ 43336 5509
+ 394 10910
+ 43647 10665
= 43648 1
+ 25756 142
+ 25682 43650
* 720 150
+ 394 43652
= 1 43653
= 43653 1
+ 25682 25756
+ 142 43656
+ 1245 10866
+ 394 43658
= 43659 1
+ 142 25756
+ 25682 43661
+ 394 10866
+ 1245 43663
+ 1245 1
= 43664 43665
spec 12441 25756 12442
refl 43662
law 43668
subst 43666 43661 43650 43667 43669
+ 394 43665
+ 1245 2528
= 43671 43672
spec 24086 25682 24087
spec 43673 25756 43674
subst 43660 43662 43651 43670 43675
= 43653 2528
= 43652 1
* 549 42
* 720 18728
= 43680 1
+ 3769 5509
+ 10910 10665
= 43683 1
+ 25682 5509
+ 1245 10665
= 43686 43665
refl 43685
law 43688
subst 43687 5509 25756 37229 43689
= 43683 37520
spec 37227 1 37228
refl 43682
law 43693
subst 43691 3769 25682 43692 43694
subst 43684 43685 43656 43690 43695
* 1361 8
+ 26645 9219
= 43697 43698
all 43699
spec 74 549 6628
spec 43700 1 43701
spec 25718 17 43702
subst 43681 43682 43656 43696 43703
= 43652 5855
spec 18765 1 18766
refl 25999
law 43707
subst 43705 25 42 43706 43708
subst 43678 43679 43656 43704 43709
refl 43628
law 43711
subst 43677 25999 43656 43710 43712
subst 43655 43657 43651 43676 43713
subst 43654 43628 43651 43714 43712
+ 25682 142
+ 43716 25756
+ 1245 394
+ 43718 10866
= 43719 1
+ 43718 1
= 43721 43672
+ 10874 5
+ 43723 1
+ 10874 8
= 43724 43725
all 43726
spec 23 25682 6628
spec 43727 142 43728
spec 43722 25756 43729
subst 43720 43662 43651 43670 43730
+ 43716 5509
+ 43718 10665
= 43733 43721
refl 43732
law 43735
subst 43734 5509 25756 37229 43736
= 43648 37520
= 43647 1
+ 142 25682
spec 12441 25682 12442
= 43647 2528
refl 43336
law 43743
subst 43742 3769 25682 43692 43744
subst 43739 43740 43716 43741 43745
refl 43646
law 43747
subst 43738 43336 43716 43746 43748
subst 43649 43732 43717 43737 43749
subst 43649 43717 43651 43731 43750
subst 43649 43651 43628 43715 43751
= 43644 37520
refl 43642
law 43754
subst 43753 42163 43336 6628 43755
subst 43645 43646 43628 43752 43756
+ 25756 394
+ 1194 43758
= 1 43644
+ 1194 394
+ 43761 25756
+ 10667 542
+ 43763 10866
= 43764 1
+ 394 25756
+ 1194 43766
+ 542 10866
+ 10667 43768
+ 10667 1
= 43769 43770
spec 30066 25756 30067
refl 43767
law 43773
subst 43771 43766 43758 43772 43774
+ 43763 1
+ 10667 1791
= 43776 43777
+ 9045 5
+ 43779 1
+ 9045 8
= 43780 43781
all 43782
spec 23 1194 6628
spec 43783 394 43784
spec 43778 25756 43785
subst 43765 43767 43759 43775 43786
+ 43761 5509
+ 43763 10665
= 43789 43776
refl 43788
law 43791
subst 43790 5509 25756 37229 43792
= 43643 1
+ 394 1194
spec 30066 1194 30067
= 43643 1791
refl 42163
law 43798
subst 43797 5523 1194 37242 43799
subst 43794 43795 43761 43796 43800
subst 43753 42163 43761 43801 43755
subst 43645 43788 43762 43793 43802
subst 43645 43762 43759 43787 43803
subst 43760 43642 43759 43804 43755
+ 43758 1194
+ 10866 542
+ 43807 10667
= 43808 1
+ 25756 43761
+ 10866 43770
+ 10866 1
+ 10667 43812
= 43811 43813
+ 10870 8
+ 10870 1
+ 5 43816
= 43815 43817
all 43818
spec 34 25756 6628
spec 43819 1194 43820
spec 43814 394 43821
+ 25756 43795
+ 542 10667
+ 10866 43824
= 43825 43812
refl 43823
law 43827
subst 43826 43795 43761 43796 43828
+ 43807 1
+ 10866 1791
= 43830 43831
+ 10870 5
+ 43833 1
= 43834 43815
all 43835
spec 23 25756 6628
spec 43836 394 43837
spec 43832 1194 43838
subst 43809 43823 43810 43829 43839
subst 43809 43810 43759 43822 43840
+ 43758 5523
+ 43807 15804
= 43843 43830
refl 43842
law 43845
subst 43844 5523 1194 37242 43846
+ 1 15804
= 43640 43848
= 43639 1
= 43639 1791
refl 43637
law 43852
subst 43851 5509 25756 37229 43853
subst 43850 43766 43758 43772 43854
refl 43638
law 43856
subst 43849 43637 43758 43855 43857
subst 43641 43842 43806 43847 43858
subst 43641 43806 43759 43841 43859
subst 43641 43759 43642 43805 43860
subst 43641 43642 43628 43757 43861
= 43635 43848
refl 43633
law 43864
subst 43863 43632 43637 6628 43865
subst 43636 43638 43628 43862 43866
+ 25757 542
+ 1194 43868
= 1 43635
+ 43868 1194
+ 26453 549
+ 43872 10667
= 43873 1
+ 1194 542
+ 25757 43875
+ 26453 43770
+ 10667 26455
= 43877 43878
* 394 1361
+ 43880 8
+ 43880 1
+ 5 43882
= 43881 43883
all 43884
spec 34 25757 6628
spec 43885 1194 43886
spec 43879 542 43887
+ 542 1194
+ 25757 43889
+ 549 10667
+ 26453 43891
= 43892 26455
spec 25665 1194 25666
refl 43890
law 43895
subst 43893 43889 43875 43894 43896
+ 43872 1
+ 26453 3725
= 43898 43899
+ 43880 5
+ 43901 1
= 43902 43881
all 43903
spec 23 25757 6628
spec 43904 542 43905
spec 43900 1194 43906
subst 43874 43890 43876 43897 43907
subst 43874 43876 43869 43888 43908
+ 43868 5523
+ 43872 15804
= 43911 43898
refl 43910
law 43913
subst 43912 5523 1194 37242 43914
= 43634 1
+ 542 25757
spec 25665 25757 25666
= 43634 3725
spec 37227 127 37228
refl 43632
law 43921
subst 43919 5495 25757 43920 43922
subst 43916 43917 43868 43918 43923
subst 43863 43632 43868 43924 43865
subst 43636 43910 43871 43915 43925
subst 43636 43871 43869 43909 43926
subst 43870 43633 43869 43927 43865
+ 1194 25757
+ 542 43929
+ 10667 26453
+ 549 43931
= 43932 1
+ 1194 43917
+ 549 26453
+ 10667 43935
= 43936 43770
refl 43934
law 43938
subst 43937 43917 43868 43918 43939
+ 549 43770
+ 10667 3725
= 43941 43942
spec 25775 1194 25776
spec 43943 25757 43944
subst 43933 43934 43869 43940 43945
= 43620 3725
= 43619 1
* 549 18728
* 720 28358
= 43950 1
+ 5523 5495
+ 15804 26707
= 43953 1
+ 1194 5495
+ 10667 26707
= 43956 43770
refl 43955
law 43958
subst 43957 5495 25757 43920 43959
+ 1 26707
= 43953 43961
refl 43952
law 43963
subst 43962 5523 1194 37242 43964
subst 43954 43955 43929 43960 43965
* 720 25
+ 15804 5855
= 43967 43968
spec 43700 5 43701
spec 43969 127 43970
subst 43951 43952 43929 43966 43971
= 43619 5855
spec 26135 5 26136
refl 43626
law 43975
subst 43973 150 18728 43974 43976
subst 43948 43949 43929 43972 43977
refl 43627
law 43979
subst 43947 43626 43929 43978 43980
subst 43631 43930 43869 43946 43981
subst 43631 43869 43633 43928 43982
subst 43631 43633 43628 43867 43983
mp 43629 43630 43984
intro 43985
mp 43624 43625 43986
intro 43987
mp 43618 6628 43988
intro 43989
gen 43990
mp 43339 6628 43991
intro 43992
dne 43993
mp 43609 6628 43994
intro 43995
gen 43996
mp 43342 6628 43997
intro 43998
dne 43999
mp 43601 6628 44000
intro 44001
gen 44002
mp 3388 6628 44003
intro 44004
dne 44005
mp 43594 6628 44006
intro 44007
gen 44008
mp 3391 6628 44009
intro 44010
dne 44011
intro 44012
intro 44013
gen 44014
gen 44015
gen 44016
gen 44017
mp 3414 43587 44018
intro 44019
+ 127 161
= 2363 44021
imp 44022 89
all 44023
imp 44024 89
= 2363 161
imp 44026 89
all 44027
imp 44028 89
= 2475 12421
imp 44030 89
all 44031
imp 44032 89
imp 44033 11344
imp 2479 44034
= 2676 18
imp 44036 89
all 44037
imp 44038 89
imp 44039 11363
imp 2719 44040
all 44041
spec 3369 127 6628
spec 44042 17 44043
spec 44035 163 44044
= 163 163
spec 44027 5 6628
refl 163
law 44048
mp 44046 44047 44049
intro 44050
mp 44029 44045 44051
= 268 3371
spec 44023 1 6628
= 3415 1
= 1 44021
refl 3371
law 44057
subst 44056 3371 3372 6628 44058
+ 0 3415
= 1 44060
= 44060 1
+ 0 1291
spec 3 1291 6628
= 44060 2
refl 3372
law 44066
subst 44065 268 1291 40963 44067
subst 44062 44063 1291 44064 44068
subst 44061 3372 1291 44069 44067
subst 44055 1291 3372 44070 40963
subst 44055 3372 3371 44059 44071
mp 44053 44054 44072
intro 44073
mp 44025 44052 44074
mp 3441 6628 44075
intro 44076
gen 44077
mp 3375 6628 44078
intro 44079
dne 44080
mp 272 6628 44081
intro 44082
gen 44083
mp 3378 6628 44084
intro 44085
dne 44086
intro 44087
gen 44088
gen 44089
mp 3382 44020 44090
intro 44091
= 268 15809
imp 44093 89
all 44094
imp 44095 89
= 2363 18
imp 44097 89
all 44098
imp 44099 89
imp 44100 2367
imp 11553 44101
spec 34818 1 34819
spec 44102 5 44103
mp 796 44104 6628
subst 2367 8 13 24117 6628
mp 44096 44105 44106
intro 44107
intro 44108
gen 44109
gen 44110
gen 44111
mp 3370 44092 44112
intro 44113
= 2363 3822
imp 44115 89
all 44116
= 21065 142
imp 44118 89
all 44119
imp 44120 89
subst 2719 0 17 13835 15030
intro 44122
= 128 0
imp 44124 89
all 44125
imp 44126 89
spec 3273 17 6628
+ 23291 1
+ 0 142
= 44129 44130
imp 44131 89
all 44132
imp 44133 89
= 31996 18660
imp 44135 89
all 44136
imp 44137 89
imp 44138 23267
= 26189 18
imp 44140 89
all 44141
imp 44142 89
= 2528 17
imp 44144 89
all 44145
imp 44146 89
imp 44143 44147
all 44148
spec 181 17 6628
spec 44149 0 44150
spec 44139 127 44151
= 21065 44130
imp 44153 89
all 44154
imp 44155 89
= 44129 2293
imp 44157 89
all 44158
imp 44159 89
= 23270 3081
imp 44161 89
all 44162
imp 44163 89
= 23062 5
imp 44165 89
all 44166
imp 44167 89
= 23270 5
imp 44169 89
all 44170
imp 44171 89
imp 44168 44172
imp 44164 44173
= 23284 17
imp 44175 89
all 44176
imp 44177 89
imp 123 23288
imp 44178 44179
all 44180
spec 140 18739 6628
spec 44181 3822 44182
spec 44174 2201 44183
= 18739 3822
= 23291 1
imp 44186 44172
spec 125 18739 6628
spec 44187 3822 44188
spec 26135 17 26136
refl 3822
law 44191
subst 39846 3822 18739 44190 44192
mp 44185 44189 44193
mp 44160 44184 44194
= 143 44130
imp 44196 89
all 44197
imp 44198 89
= 23062 394
imp 44200 89
all 44201
imp 44202 89
imp 13135 44168
imp 44203 44204
= 23075 17
imp 44206 89
all 44207
imp 44208 89
imp 123 23079
imp 44209 44210
all 44211
spec 140 3822 6628
spec 44212 127 44213
spec 44205 2201 44214
mp 44121 44215 6628
= 127 2201
spec 21075 2201 21076
= 1 44130
spec 3 127 6628
refl 2201
law 44221
subst 44219 2201 127 44220 44222
mp 44217 44218 44223
mp 44199 44216 44224
mp 44156 44195 44225
mp 44134 44152 44226
mp 44127 44128 44227
mp 2349 44123 44228
intro 44229
= 21065 3383
imp 44231 89
all 44232
imp 44233 89
= 23062 25981
imp 44235 89
all 44236
imp 44237 89
= 27150 5
imp 44239 89
all 44240
imp 44241 89
imp 44242 44168
imp 44238 44243
spec 44212 2363 44213
spec 44244 127 44245
= 3822 2363
= 2293 1
imp 44248 44168
spec 125 3822 6628
spec 44249 2363 44250
= 1 3383
refl 2363
law 44253
subst 44252 2363 3822 6628 44254
mp 44247 44251 44255
mp 44234 44246 44256
all 27509
imp 44258 89
= 27134 26957
imp 44260 89
all 44261
imp 44262 89
= 27150 37168
imp 44264 89
all 44265
imp 44266 89
+ 37168 1
= 44268 5
imp 44269 89
all 44270
imp 44271 89
imp 44272 44242
imp 44267 44273
= 5496 17
imp 44275 89
all 44276
imp 44277 89
= 5496 5
imp 44279 89
all 44280
imp 44281 89
imp 123 44282
imp 44278 44283
all 44284
spec 140 2363 6628
spec 44285 3415 44286
spec 44274 127 44287
= 27150 10671
imp 44289 89
all 44290
imp 44291 89
imp 123 44292
imp 23146 44293
= 5510 5523
imp 44295 89
all 44296
imp 44297 89
imp 123 44298
imp 23157 44299
all 44300
= 26606 163
imp 44302 89
all 44303
imp 44304 89
imp 123 44305
imp 23171 44306
all 44307
all 44308
spec 172 142 6628
spec 44309 142 44310
spec 44301 1 44311
spec 44294 5 44312
mp 14949 44313 23185
imp 302 294
spec 221 5 6628
spec 44315 1 44316
mp 215 44317 6628
mp 219 44314 44318
mp 44263 44288 44319
= 3415 127
= 26957 1
imp 44322 44272
spec 125 3415 6628
spec 44323 127 44324
mp 44321 44325 6628
mp 44259 44320 44326
mp 27520 44257 44327
mp 44121 44230 44328
mp 7198 6628 44329
intro 44330
= 2676 142
imp 44332 89
all 44333
imp 44334 89
spec 44333 1 6628
= 42144 2293
+ 1 10671
= 44338 23990
= 10671 142
imp 44339 44340
= 26500 13
= 5509 5
imp 44342 44343
all 44344
spec 46 2475 6628
spec 44345 127 44346
spec 44341 142 44347
= 43049 1
+ 26957 2475
+ 37168 10671
= 44351 1
* 394 25
* 542 150
= 44354 1
= 44354 2676
refl 44353
law 44357
subst 44356 25 5 6628 44358
subst 44355 3383 2293 6628 44359
= 1 44354
* 542 128
+ 37168 2676
= 44362 44363
spec 37338 17 37339
spec 44364 1 44365
subst 44361 44353 44350 44366 44358
subst 44352 44353 2293 44360 44367
= 43049 44338
= 1 37168
refl 26957
law 44371
subst 44370 26957 142 6628 44372
refl 42144
law 44374
subst 44369 142 26957 44373 44375
subst 44349 44350 2293 44368 44376
mp 44337 44348 44377
mp 7195 44336 44378
intro 44379
mp 44335 6628 44380
intro 44381
gen 44382
mp 122 6628 44383
intro 44384
dne 44385
mp 7198 6628 44386
intro 44387
mp 215 44331 44388
intro 44389
dne 44390
mp 7198 6628 44391
intro 44392
gen 44393
mp 44117 6628 44394
intro 44395
dne 44396
mp 11553 6628 44397
intro 44398
gen 44399
mp 271 6628 44400
intro 44401
dne 44402
intro 44403
intro 44404
gen 44405
gen 44406
gen 44407
mp 3365 44114 44408
intro 44409
mp 3340 6628 6628
intro 44411
intro 44412
mp 3342 6628 44413
intro 44414
dne 44415
mp 3339 44416 7746
intro 44417
dne 44418
mp 298 6628 44419
mp 3342 6628 11239
intro 44421
dne 44422
mp 446 6628 44423
imp 527 446
imp 398 44425
all 44426
imp 44427 89
imp 6482 44428
imp 44429 89
imp 44430 89
imp 10460 44431
mp 44430 6628 6628
intro 44433
intro 44434
mp 44432 6628 44435
intro 44436
dne 44437
mp 44427 6628 6628
intro 44439
intro 44440
mp 44429 44438 44441
intro 44442
dne 44443
spec 44426 1 44444
mp 527 44445 6628
mp 446 44446 6628
intro 44447
intro 44448
gen 44449
mp 3346 44424 44450
intro 44451
mp 3349 44420 44452
intro 44453
intro 44454
gen 44455
gen 44456
gen 44457
mp 3356 44410 44458
intro 44459
imp 28092 89
imp 28134 89
all 44462
imp 44463 89
spec 44462 1 6628
imp 3482 28134
imp 3523 28160
all 44467
imp 26414 28186
all 44469
all 44470
spec 3315 127 6628
spec 44471 17 44472
spec 44468 5 44473
spec 44466 1 44474
mp 3289 44475 6628
mp 3311 44465 44476
intro 44477
mp 44464 6628 44478
intro 44479
gen 44480
mp 3291 6628 44481
intro 44482
dne 44483
mp 44461 6628 44484
intro 44485
gen 44486
mp 3294 42862 44487
intro 44488
dne 44489
mp 3332 6628 44490
intro 44491
= 5 5
imp 206 44493
+ 59 17
= 44495 17
imp 44496 89
all 44497
imp 44498 89
imp 44499 89
imp 201 44500
imp 44501 89
imp 259 44502
imp 44503 89
imp 44494 44504
imp 44505 89
spec 3330 5 6628
intro 7589
mp 44494 6628 44508
mp 44503 44509 42913
intro 44510
mp 44506 44507 44511
intro 44512
mp 3332 6628 44513
intro 44514
mp 207 44492 44515
intro 44516
dne 44517
gen 44518
gen 44519
mp 3334 44460 44520
intro 44521
mp 3299 6628 42939
mp 453 6628 27976
spec 3302 5 6628
mp 3286 44525 27968
intro 44526
mp 3304 44524 44527
intro 44528
intro 44529
mp 3308 44523 44530
intro 44531
intro 44532
gen 44533
gen 44534
gen 44535
gen 44536
mp 3316 44522 44537
intro 44538
mp 259 23478 6628
imp 42258 89
all 44541
imp 44542 89
imp 42271 89
all 44544
imp 44545 89
subst 1043 5 208 6628 7589
+ 1753 5
= 44548 142
imp 44549 89
all 44550
imp 44551 89
imp 44552 89
imp 8060 44553
imp 44554 89
imp 44555 89
all 44556
spec 330 1 6628
spec 329 17 44558
+ 4056 1
= 44560 394
imp 44561 89
imp 41953 44562
imp 44563 89
imp 44564 89
all 44565
imp 44566 89
imp 44567 89
all 44568
imp 44569 89
= 7 593
imp 44571 89
all 44572
imp 44573 89
+ 598 1
= 44575 542
imp 44576 89
imp 44574 44577
imp 44578 89
imp 44579 89
all 44580
imp 44581 89
imp 44582 89
all 44583
imp 44584 89
spec 44583 1 6628
imp 616 44550
imp 44587 89
spec 44565 5 6628
mp 616 6628 6628
mp 44549 44590 6628
intro 44591
mp 44588 44589 44592
intro 44593
mp 44567 44586 44594
intro 44595
mp 44585 6628 44596
intro 44597
gen 44598
mp 44551 6628 44599
intro 44600
dne 44601
intro 44602
mp 44552 6628 6628
intro 44604
intro 44605
mp 44554 6628 44606
intro 44607
dne 44608
mp 44552 44603 44609
intro 44610
mp 8060 6628 6628
intro 44612
intro 44613
mp 44554 6628 44614
intro 44615
dne 44616
mp 8060 44611 44617
intro 44618
mp 44555 44619 6628
mp 44570 6628 44620
intro 44621
gen 44622
mp 44557 44559 44623
intro 44624
dne 44625
subst 44546 208 5 44547 44626
mp 44543 6628 44627
intro 44628
gen 44629
mp 211 44540 44630
intro 44631
dne 44632
intro 44633
gen 44634
gen 44635
mp 3298 44539 44636
intro 44637
mp 102 6628 41764
mp 92 6628 7945
intro 7956
gen 44641
mp 3277 44640 44642
intro 44643
mp 3280 44639 44644
intro 44645
gen 44646
mp 3284 44638 44647
intro 44648
spec 228 0 7113
mp 3272 44650 6628
mp 112 44651 7931
intro 44652
gen 44653
mp 3274 44649 44654
intro 44655
imp 3800 3763
imp 44657 89
imp 44658 89
all 44659
imp 44660 89
imp 44661 3777
imp 44662 89
imp 44663 89
imp 3925 44664
imp 44665 89
imp 44666 89
imp 3786 44667
imp 44668 89
imp 5156 3927
imp 44670 89
imp 44671 89
all 44672
imp 44673 89
imp 44674 3935
imp 44675 89
imp 44676 89
imp 33397 44677
imp 44678 89
imp 44679 89
imp 5142 44680
imp 44681 89
= 17 142
imp 44682 44683
imp 44669 44684
imp 32442 41086
imp 44686 89
imp 44687 89
all 44688
imp 44689 89
= 5855 127
imp 44691 89
all 44692
imp 44693 89
imp 44694 89
imp 12695 44695
imp 5854 44696
imp 44697 89
imp 44690 44698
imp 44699 89
imp 44700 89
imp 19628 44701
imp 44702 89
imp 44703 89
imp 32429 44704
imp 44705 89
imp 32255 2732
imp 44706 44707
all 44708
imp 32314 42466
imp 40005 44710
all 44711
all 44712
spec 35843 5 35867
spec 44713 1 44714
spec 44709 127 44715
spec 44685 17 44716
mp 2731 44717 6628
mp 2692 44718 6628
mp 42307 6628 44719
intro 44720
gen 44721
mp 3261 6628 44722
intro 44723
dne 44724
intro 44725
gen 44726
intro 44727
gen 44728
gen 44729
gen 44730
gen 44731
mp 3269 44656 44732
intro 44733
imp 25642 206
= 1931 1189
imp 10006 2029
imp 44737 89
imp 44738 89
imp 44736 44739
imp 44740 89
imp 44741 89
all 44742
imp 44743 89
imp 44744 89
all 44745
imp 44746 89
imp 44747 89
all 44748
imp 44749 89
imp 44750 89
all 44751
imp 44752 89
imp 41881 44753
imp 44754 89
imp 44735 44755
imp 44756 89
imp 44757 89
all 44758
imp 44759 89
all 44760
imp 3258 44761
all 44762
imp 255 206
= 1931 0
imp 9748 2029
imp 44766 89
imp 44767 89
imp 44765 44768
imp 44769 89
imp 44770 89
all 44771
imp 44772 89
imp 44773 89
all 44774
imp 44775 89
imp 44776 89
all 44777
imp 44778 89
imp 44779 89
all 44780
imp 44781 89
imp 41890 44782
imp 44783 89
imp 44764 44784
imp 44785 89
imp 44786 89
all 44787
imp 44788 89
all 44789
ind 3258
spec 44787 0 6628
spec 9797 1 9798
mp 259 44793 7936
mp 9796 44792 44794
intro 44795
mp 44789 6628 44796
intro 44797
imp 259 2199
imp 9748 2321
imp 44800 89
imp 44801 89
imp 9775 44802
imp 44803 89
imp 44804 89
all 44805
imp 44806 89
imp 44807 89
all 44808
imp 44809 89
imp 44810 89
all 44811
imp 44812 89
imp 44813 89
all 44814
imp 44815 89
imp 3272 44816
imp 44817 89
imp 44799 44818
imp 44819 89
spec 44787 51 6628
spec 2290 0 6628
subst 44820 0 1 7972 44822
mp 44820 44821 44823
intro 44824
mp 44789 6628 44825
intro 44826
mp 207 44798 44827
intro 44828
dne 44829
gen 44830
mp 44790 44791 44831
spec 213 1 6628
mp 207 44833 6628
= 3190 127
imp 44835 89
all 44836
imp 44837 89
imp 44838 206
= 2061 1783
imp 3224 2155
imp 44841 89
imp 44842 89
imp 44840 44843
imp 44844 89
imp 44845 89
all 44846
imp 44847 89
imp 44848 89
all 44849
imp 44850 89
imp 44851 89
all 44852
imp 44853 89
imp 44854 89
all 44855
imp 44856 89
imp 41958 44857
imp 44858 89
imp 44839 44859
imp 44860 89
imp 44861 89
all 44862
imp 44863 89
spec 11993 1 6628
= 3039 142
imp 44866 89
all 44867
imp 44868 89
imp 44869 206
= 143 593
imp 44871 89
all 44872
imp 44873 89
= 2883 1976
imp 3080 14917
imp 44876 89
imp 44877 89
imp 44875 44878
imp 44879 89
imp 44880 89
all 44881
imp 44882 89
imp 44883 89
all 44884
imp 44885 89
imp 44886 89
all 44887
imp 44888 89
imp 44889 89
all 44890
imp 44891 89
imp 44874 44892
imp 44893 89
imp 44870 44894
imp 44895 89
imp 44896 89
all 44897
imp 44898 89
= 1807 313
imp 44900 89
all 44901
imp 44902 89
imp 44903 206
= 3129 720
imp 2919 3168
imp 44906 89
imp 44907 89
imp 44905 44908
imp 44909 89
imp 44910 89
all 44911
imp 44912 89
imp 44913 89
all 44914
imp 44915 89
imp 44916 89
all 44917
imp 44918 89
imp 44919 89
all 44920
imp 44921 89
imp 3508 44922
imp 44923 89
imp 44904 44924
imp 44925 89
imp 44926 89
all 44927
imp 6593 89
all 44929
imp 44930 89
spec 44931 6 6628
= 18013 394
imp 44933 89
all 44934
imp 44935 89
imp 44936 206
= 2528 1189
imp 44938 89
all 44939
imp 44940 89
= 4158 1941
imp 18047 12110
imp 44943 89
imp 44944 89
imp 44942 44945
imp 44946 89
imp 44947 89
all 44948
imp 44949 89
imp 44950 89
all 44951
imp 44952 89
imp 44953 89
all 44954
imp 44955 89
imp 44956 89
all 44957
imp 44958 89
imp 44941 44959
imp 44960 89
imp 44937 44961
imp 44962 89
imp 44963 89
all 44964
imp 44965 89
imp 44869 231
imp 2943 3087
imp 44968 89
imp 44969 89
imp 3080 44970
imp 44971 89
imp 44972 89
imp 44875 44973
imp 44974 89
imp 44975 89
all 44976
imp 44977 89
imp 44978 89
all 44979
imp 44980 89
imp 44981 89
all 44982
imp 44983 89
imp 44984 89
all 44985
imp 44986 89
imp 44874 44987
imp 44988 89
imp 44967 44989
imp 44990 89
spec 44964 8 6628
= 18 0
imp 34033 44993
= 2293 1941
* 59 4146
= 44996 17
imp 44997 89
imp 1900 44998
imp 44999 89
imp 45000 89
imp 2318 45001
imp 45002 89
imp 45003 89
imp 18047 45004
imp 45005 89
imp 45006 89
imp 44995 45007
imp 45008 89
imp 45009 89
all 45010
imp 45011 89
imp 45012 89
all 45013
imp 45014 89
imp 45015 89
all 45016
imp 45017 89
imp 45018 89
all 45019
imp 45020 89
imp 10473 45021
imp 45022 89
imp 44994 45023
imp 45024 89
subst 4126 127 183 6628 10128
= 5896 591
imp 45027 89
all 45028
imp 45029 89
imp 45030 206
= 2977 1361
imp 6572 3016
imp 45033 89
imp 45034 89
imp 45032 45035
imp 45036 89
imp 45037 89
all 45038
imp 45039 89
imp 45040 89
all 45041
imp 45042 89
imp 45043 89
all 45044
imp 45045 89
imp 45046 89
all 45047
imp 45048 89
imp 12147 45049
imp 45050 89
imp 45031 45051
imp 45052 89
= 18013 591
imp 45054 89
all 45055
imp 45056 89
imp 45057 41887
= 592 1189
imp 45059 89
all 45060
imp 45061 89
= 2977 1941
* 59 1503
= 45064 17
imp 45065 89
imp 1900 45066
imp 45067 89
imp 45068 89
imp 3013 45069
imp 45070 89
imp 45071 89
imp 18047 45072
imp 45073 89
imp 45074 89
imp 45063 45075
imp 45076 89
imp 45077 89
all 45078
imp 45079 89
imp 45080 89
all 45081
imp 45082 89
imp 45083 89
all 45084
imp 45085 89
imp 45086 89
all 45087
imp 45088 89
imp 45062 45089
imp 45090 89
imp 45058 45091
imp 45092 89
imp 45053 45093
imp 12181 45094
imp 12101 983
imp 1836 14953
imp 45097 89
imp 45098 89
imp 12107 45099
imp 45100 89
imp 45101 89
all 45102
imp 45103 89
imp 45104 89
all 45105
imp 45106 89
imp 45107 89
all 45108
imp 45109 89
imp 45110 89
all 45111
imp 45112 89
imp 12106 45113
imp 45114 89
imp 45096 45115
imp 45116 89
= 1784 593
imp 45118 89
all 45119
imp 45120 89
imp 45121 206
= 18019 1797
imp 18071 2026
imp 45124 89
imp 45125 89
imp 1836 45126
imp 45127 89
imp 45128 89
imp 45123 45129
imp 45130 89
imp 45131 89
all 45132
imp 45133 89
imp 45134 89
all 45135
imp 45136 89
imp 45137 89
all 45138
imp 45139 89
imp 45140 89
all 45141
imp 45142 89
imp 12097 45143
imp 45144 89
imp 45122 45145
imp 45146 89
= 18096 593
imp 45148 89
all 45149
imp 45150 89
imp 45151 231
= 1807 1783
imp 45153 89
all 45154
imp 45155 89
= 18019 2070
imp 18071 3087
imp 45158 89
imp 45159 89
imp 18142 45160
imp 45161 89
imp 45162 89
imp 45157 45163
imp 45164 89
imp 45165 89
all 45166
imp 45167 89
imp 45168 89
all 45169
imp 45170 89
imp 45171 89
all 45172
imp 45173 89
imp 45174 89
all 45175
imp 45176 89
imp 45156 45177
imp 45178 89
imp 45152 45179
imp 45180 89
imp 45147 45181
imp 45117 45182
all 45183
imp 12328 983
= 128 720
imp 45186 89
all 45187
imp 45188 89
= 2061 1933
imp 8658 2130
imp 45191 89
imp 45192 89
imp 45190 45193
imp 45194 89
imp 45195 89
all 45196
imp 45197 89
imp 45198 89
all 45199
imp 45200 89
imp 45201 89
all 45202
imp 45203 89
imp 45204 89
all 45205
imp 45206 89
imp 45189 45207
imp 45208 89
imp 45185 45209
imp 45210 89
= 7243 313
imp 45212 89
all 45213
imp 45214 89
imp 45215 206
= 3129 1933
imp 8658 3168
imp 45218 89
imp 45219 89
imp 45217 45220
imp 45221 89
imp 45222 89
all 45223
imp 45224 89
imp 45225 89
all 45226
imp 45227 89
imp 45228 89
all 45229
imp 45230 89
imp 45231 89
all 45232
imp 45233 89
imp 30913 45234
imp 45235 89
imp 45216 45236
imp 45237 89
= 18195 313
imp 45239 89
all 45240
imp 45241 89
imp 45242 231
= 695 1976
imp 45244 89
all 45245
imp 45246 89
= 3129 2892
imp 18241 3227
imp 45249 89
imp 45250 89
imp 45248 45251
imp 45252 89
imp 45253 89
all 45254
imp 45255 89
imp 45256 89
all 45257
imp 45258 89
imp 45259 89
all 45260
imp 45261 89
imp 45262 89
all 45263
imp 45264 89
imp 45247 45265
imp 45266 89
imp 45243 45267
imp 45268 89
imp 45238 45269
imp 45211 45270
all 45271
all 45272
spec 3253 142 6628
spec 45273 17 45274
spec 45184 5 45275
spec 45095 1 45276
mp 9626 45277 6628
mp 44926 45278 6628
subst 45025 183 127 45026 45279
mp 44991 44992 45280
intro 45281
mp 44966 6628 45282
intro 45283
gen 45284
mp 44928 44932 45285
intro 45286
dne 45287
mp 44899 6628 45288
intro 45289
gen 45290
mp 9464 44865 45291
intro 45292
dne 45293
mp 44864 6628 45294
intro 45295
gen 45296
mp 211 44834 45297
intro 45298
dne 45299
mp 44760 6628 45300
intro 45301
= 9803 5
imp 45303 89
all 45304
imp 45305 89
imp 45306 2199
= 8 183
imp 45308 89
all 45309
imp 45310 89
= 2293 593
imp 9837 2321
imp 45313 89
imp 45314 89
imp 45312 45315
imp 45316 89
imp 45317 89
all 45318
imp 45319 89
imp 45320 89
all 45321
imp 45322 89
imp 45323 89
all 45324
imp 45325 89
imp 45326 89
all 45327
imp 45328 89
imp 45311 45329
imp 45330 89
imp 45307 45331
imp 45332 89
spec 44758 51 6628
= 916 5
imp 45335 89
all 45336
imp 45337 89
imp 45338 2199
= 8 313
imp 45340 89
all 45341
imp 45342 89
= 2293 1189
imp 10006 2321
imp 45345 89
imp 45346 89
imp 45344 45347
imp 45348 89
imp 45349 89
all 45350
imp 45351 89
imp 45352 89
all 45353
imp 45354 89
imp 45355 89
all 45356
imp 45357 89
imp 45358 89
all 45359
imp 45360 89
imp 45343 45361
imp 45362 89
imp 45339 45363
imp 45364 89
spec 2290 6 6628
subst 45365 0 1 7972 45366
mp 45333 45334 45367
intro 45368
mp 44760 6628 45369
intro 45370
mp 207 45302 45371
intro 45372
dne 45373
gen 45374
intro 45375
gen 45376
mp 44763 44832 45377
mp 3259 44734 45378
intro 45379
imp 33902 89
imp 42484 14792
imp 665 45382
spec 225 17 6628
spec 45383 127 45384
mp 2060 45385 37057
subst 2762 17 127 6628 8838
mp 33902 6628 45387
intro 45388
mp 14492 45386 45389
imp 3043 44993
imp 3013 45001
imp 45392 89
imp 45393 89
imp 3080 45394
imp 45395 89
imp 45396 89
imp 3045 45397
imp 45398 89
imp 45399 89
all 45400
imp 45401 89
imp 45402 89
all 45403
imp 45404 89
imp 45405 89
all 45406
imp 45407 89
imp 45408 89
all 45409
imp 45410 89
imp 597 45411
imp 45412 89
imp 45391 45413
imp 45414 89
imp 2971 983
imp 3013 2127
imp 45417 89
imp 45418 89
imp 2919 45419
imp 45420 89
imp 45421 89
imp 2978 45422
imp 45423 89
imp 45424 89
all 45425
imp 45426 89
imp 45427 89
all 45428
imp 45429 89
imp 45430 89
all 45431
imp 45432 89
imp 45433 89
all 45434
imp 45435 89
imp 2976 45436
imp 45437 89
imp 45416 45438
imp 45439 89
+ 591 5
= 45441 394
= 5896 593
imp 45443 89
all 45444
imp 45445 89
imp 45446 206
= 18019 1361
imp 6572 45126
imp 45449 89
imp 45450 89
imp 45448 45451
imp 45452 89
imp 45453 89
all 45454
imp 45455 89
imp 45456 89
all 45457
imp 45458 89
imp 45459 89
all 45460
imp 45461 89
imp 45462 89
all 45463
imp 45464 89
imp 15070 45465
imp 45466 89
imp 45447 45467
imp 45468 89
imp 18017 44124
* 59 38295
= 45471 17
imp 45472 89
imp 1900 45473
imp 45474 89
imp 45475 89
imp 18071 45476
imp 45477 89
imp 45478 89
imp 18047 45479
imp 45480 89
imp 45481 89
imp 18020 45482
imp 45483 89
imp 45484 89
all 45485
imp 45486 89
imp 45487 89
all 45488
imp 45489 89
imp 45490 89
all 45491
imp 45492 89
imp 45493 89
all 45494
imp 45495 89
imp 16619 45496
imp 45497 89
imp 45470 45498
imp 45499 89
imp 45469 45500
imp 15272 45501
imp 45442 45502
+ 593 17
= 45504 542
imp 1788 983
imp 1873 2127
imp 45507 89
imp 45508 89
imp 1836 45509
imp 45510 89
imp 45511 89
imp 1798 45512
imp 45513 89
imp 45514 89
all 45515
imp 45516 89
imp 45517 89
all 45518
imp 45519 89
imp 45520 89
all 45521
imp 45522 89
imp 45523 89
all 45524
imp 45525 89
imp 1795 45526
imp 45527 89
imp 45506 45528
imp 45529 89
= 1784 1189
imp 45531 89
all 45532
imp 45533 89
imp 45534 206
= 5896 549
imp 45536 89
all 45537
imp 45538 89
= 18106 1797
imp 1836 18169
imp 45541 89
imp 45542 89
imp 45540 45543
imp 45544 89
imp 45545 89
all 45546
imp 45547 89
imp 45548 89
all 45549
imp 45550 89
imp 45551 89
all 45552
imp 45553 89
imp 45554 89
all 45555
imp 45556 89
imp 45539 45557
imp 45558 89
imp 45535 45559
imp 45560 89
imp 18100 231
imp 18166 3087
imp 45563 89
imp 45564 89
imp 18142 45565
imp 45566 89
imp 45567 89
imp 18107 45568
imp 45569 89
imp 45570 89
all 45571
imp 45572 89
imp 45573 89
all 45574
imp 45575 89
imp 45576 89
all 45577
imp 45578 89
imp 45579 89
all 45580
imp 45581 89
imp 18105 45582
imp 45583 89
imp 45562 45584
imp 45585 89
imp 45561 45586
imp 45530 45587
imp 45505 45588
all 45589
= 28059 549
= 7243 1783
imp 45592 89
all 45593
imp 45594 89
imp 45595 206
= 1784 720
imp 45597 89
all 45598
imp 45599 89
= 18205 1933
imp 8658 18268
imp 45602 89
imp 45603 89
imp 45601 45604
imp 45605 89
imp 45606 89
all 45607
imp 45608 89
imp 45609 89
all 45610
imp 45611 89
imp 45612 89
all 45613
imp 45614 89
imp 45615 89
all 45616
imp 45617 89
imp 45600 45618
imp 45619 89
imp 45596 45620
imp 45621 89
imp 18199 231
imp 18265 3087
imp 45624 89
imp 45625 89
imp 18241 45626
imp 45627 89
imp 45628 89
imp 18206 45629
imp 45630 89
imp 45631 89
all 45632
imp 45633 89
imp 45634 89
all 45635
imp 45636 89
imp 45637 89
all 45638
imp 45639 89
imp 45640 89
all 45641
imp 45642 89
imp 18204 45643
imp 45644 89
imp 45623 45645
imp 45646 89
imp 45622 45647
imp 16210 45648
imp 45591 45649
all 45650
all 45651
= 2872 720
= 5571 142
imp 45654 89
all 45655
imp 45656 89
imp 45657 983
= 143 1361
imp 45659 89
all 45660
imp 45661 89
= 2883 1845
imp 8730 2946
imp 45664 89
imp 45665 89
imp 45663 45666
imp 45667 89
imp 45668 89
all 45669
imp 45670 89
imp 45671 89
all 45672
imp 45673 89
imp 45674 89
all 45675
imp 45676 89
imp 45677 89
all 45678
imp 45679 89
imp 45662 45680
imp 45681 89
imp 45658 45682
imp 45683 89
= 5571 591
imp 45685 89
all 45686
imp 45687 89
imp 45688 206
= 592 1361
imp 45690 89
all 45691
imp 45692 89
= 2977 1845
imp 8730 3016
imp 45695 89
imp 45696 89
imp 45694 45697
imp 45698 89
imp 45699 89
all 45700
imp 45701 89
imp 45702 89
all 45703
imp 45704 89
imp 45705 89
all 45706
imp 45707 89
imp 45708 89
all 45709
imp 45710 89
imp 45693 45711
imp 45712 89
imp 45689 45713
imp 45714 89
= 18295 591
imp 45716 89
all 45717
imp 45718 89
imp 45719 231
= 592 1941
imp 45721 89
all 45722
imp 45723 89
= 2977 1846
imp 18340 3090
imp 45726 89
imp 45727 89
imp 45725 45728
imp 45729 89
imp 45730 89
all 45731
imp 45732 89
imp 45733 89
all 45734
imp 45735 89
imp 45736 89
all 45737
imp 45738 89
imp 45739 89
all 45740
imp 45741 89
imp 45724 45742
imp 45743 89
imp 45720 45744
imp 45745 89
imp 45715 45746
imp 45684 45747
imp 45653 45748
all 45749
all 45750
all 45751
spec 3118 142 6628
spec 45752 127 45753
spec 45652 1 45754
spec 45590 17 45755
spec 45503 5 45756
mp 3125 45757 6628
mp 15241 45758 6628
mp 45440 45759 6628
mp 45415 6628 45760
intro 45761
gen 45762
mp 3127 45390 45763
intro 45764
dne 45765
mp 3248 6628 45766
intro 45767
= 13 51
imp 14830 983
imp 1968 2130
imp 45771 89
imp 45772 89
imp 14836 45773
imp 45774 89
imp 45775 89
all 45776
imp 45777 89
imp 45778 89
all 45779
imp 45780 89
imp 45781 89
all 45782
imp 45783 89
imp 45784 89
all 45785
imp 45786 89
imp 14835 45787
imp 45788 89
imp 45770 45789
imp 45790 89
imp 14886 2349
imp 2097 12160
imp 45793 89
imp 45794 89
imp 14892 45795
imp 45796 89
imp 45797 89
all 45798
imp 45799 89
imp 45800 89
all 45801
imp 45802 89
imp 45803 89
all 45804
imp 45805 89
imp 45806 89
all 45807
imp 45808 89
imp 14891 45809
imp 45810 89
imp 45792 45811
imp 45812 89
imp 14938 3524
imp 45813 45814
spec 14999 5 15000
spec 45815 51 45816
imp 3477 2349
= 2883 142
imp 2236 12160
imp 45820 89
imp 45821 89
imp 45819 45822
imp 45823 89
imp 45824 89
all 45825
imp 45826 89
imp 45827 89
all 45828
imp 45829 89
imp 45830 89
all 45831
imp 45832 89
imp 45833 89
all 45834
imp 45835 89
imp 665 45836
imp 45837 89
imp 45818 45838
imp 45839 89
subst 45840 127 17 6628 6628
mp 45791 45817 45841
mp 14860 45842 15005
subst 1043 5 51 45843 7589
imp 3037 206
imp 2971 45845
spec 39148 183 39149
spec 45846 1 45847
subst 4126 127 17 6628 10128
subst 41953 17 127 45849 27471
mp 3123 45848 45850
mp 3189 45851 6628
subst 847 1 0 45852 6731
subst 9499 0 1 45853 7991
subst 45769 51 5 45844 45854
subst 5538 8 51 45855 15217
imp 41953 2199
= 2977 142
imp 3013 2266
imp 45859 89
imp 45860 89
imp 2236 45861
imp 45862 89
imp 45863 89
imp 45858 45864
imp 45865 89
imp 45866 89
all 45867
imp 45868 89
imp 45869 89
all 45870
imp 45871 89
imp 45872 89
all 45873
imp 45874 89
imp 45875 89
all 45876
imp 45877 89
imp 14792 45878
imp 45879 89
imp 45857 45880
imp 45881 89
= 313 208
subst 45883 17 127 45849 27415
spec 2342 183 6628
subst 45882 183 313 45884 45885
subst 39179 51 8 45856 45886
mp 3248 6628 45887
intro 45888
mp 45381 45768 45889
intro 45890
dne 45891
mp 3248 6628 45892
intro 45893
= 128 313
imp 45895 89
all 45896
imp 45897 89
imp 665 12273
imp 2877 45899
spec 15075 17 15076
spec 45900 183 45901
mp 937 45902 6628
spec 117 17 6628
mp 45898 45903 45904
mp 3123 45848 45905
mp 3189 45906 6628
subst 847 1 0 45907 6731
subst 10287 0 1 45908 23404
subst 39520 0 5 39154 45909
subst 5538 8 0 45910 15217
= 3039 5
imp 45912 89
all 45913
imp 45914 89
imp 45915 2598
= 2293 1976
imp 3080 2847
imp 45918 89
imp 45919 89
imp 45917 45920
imp 45921 89
imp 45922 89
all 45923
imp 45924 89
imp 45925 89
all 45926
imp 45927 89
imp 45928 89
all 45929
imp 45930 89
imp 45931 89
all 45932
imp 45933 89
imp 10360 45934
imp 45935 89
imp 45916 45936
imp 45937 89
imp 45915 45938
spec 2870 313 6628
spec 45939 183 45940
mp 3194 45941 39226
subst 39179 0 8 45911 45942
mp 3248 6628 45943
intro 45944
mp 37052 45894 45945
intro 45946
dne 45947
intro 45948
intro 45949
gen 45950
gen 45951
gen 45952
gen 45953
mp 3254 45380 45954
intro 45955
imp 18017 44993
imp 18071 45001
imp 45958 89
imp 45959 89
imp 18047 45960
imp 45961 89
imp 45962 89
imp 18020 45963
imp 45964 89
imp 45965 89
all 45966
imp 45967 89
imp 45968 89
all 45969
imp 45970 89
imp 45971 89
all 45972
imp 45973 89
imp 45974 89
all 45975
imp 45976 89
imp 16619 45977
imp 45978 89
imp 45957 45979
imp 45980 89
imp 18100 3823
* 59 3836
= 45983 17
imp 45984 89
imp 1900 45985
imp 45986 89
imp 45987 89
imp 18166 45988
imp 45989 89
imp 45990 89
imp 18142 45991
imp 45992 89
imp 45993 89
imp 18107 45994
imp 45995 89
imp 45996 89
all 45997
imp 45998 89
imp 45999 89
all 46000
imp 46001 89
imp 46002 89
all 46003
imp 46004 89
imp 46005 89
all 46006
imp 46007 89
imp 18105 46008
imp 46009 89
imp 45982 46010
imp 46011 89
imp 18199 9775
* 59 4259
= 46014 17
imp 46015 89
imp 1900 46016
imp 46017 89
imp 46018 89
imp 18265 46019
imp 46020 89
imp 46021 89
imp 18241 46022
imp 46023 89
imp 46024 89
imp 18206 46025
imp 46026 89
imp 46027 89
all 46028
imp 46029 89
imp 46030 89
all 46031
imp 46032 89
imp 46033 89
all 46034
imp 46035 89
imp 46036 89
all 46037
imp 46038 89
imp 18204 46039
imp 46040 89
imp 46013 46041
imp 46042 89
* 593 1
* 1546 46044
* 46045 2293
= 46046 34904
s 34907
+ 46048 1
= 46049 4614
imp 46050 89
all 46051
imp 46052 89
+ 4619 34907
= 17 46054
imp 46055 89
all 46056
imp 46057 89
imp 46058 89
imp 46053 46059
imp 46060 89
imp 46061 89
imp 4611 46062
imp 46063 89
imp 46064 89
imp 1134 46065
imp 46066 89
imp 46067 89
all 46068
imp 46069 89
imp 46070 89
all 46071
imp 46072 89
= 26059 1783
= 26280 1976
* 34904 1
* 46076 3081
= 46077 34907
imp 37605 40085
* 59 3828
= 46080 17
imp 46081 89
imp 1900 46082
imp 46083 89
imp 46084 89
imp 37636 46085
imp 46086 89
imp 46087 89
imp 18340 46088
imp 46089 89
imp 46090 89
imp 37612 46091
imp 46092 89
imp 46093 89
all 46094
imp 46095 89
imp 46096 89
all 46097
imp 46098 89
imp 46099 89
all 46100
imp 46101 89
imp 46102 89
all 46103
imp 46104 89
imp 37610 46105
imp 46106 89
imp 46079 46107
imp 46108 89
imp 46078 46109
imp 29751 46110
imp 37573 46111
imp 37599 46112
imp 46075 46113
+ 1976 1783
= 46115 1941
= 44996 34935
= 4146 0
imp 37665 46118
* 59 4251
= 46120 17
imp 46121 89
imp 1900 46122
imp 46123 89
imp 46124 89
imp 37731 46125
imp 46126 89
imp 46127 89
imp 37707 46128
imp 46129 89
imp 46130 89
imp 37672 46131
imp 46132 89
imp 46133 89
all 46134
imp 46135 89
imp 46136 89
all 46137
imp 46138 89
imp 46139 89
all 46140
imp 46141 89
imp 46142 89
all 46143
imp 46144 89
imp 37670 46145
imp 46146 89
imp 46119 46147
imp 46148 89
imp 46117 46149
imp 29785 46150
imp 18071 46151
imp 37784 46152
imp 46116 46153
all 46154
+ 1941 1976
= 46156 2070
= 3836 0
imp 37797 46158
* 59 36209
= 46160 17
imp 46161 89
imp 1900 46162
imp 46163 89
imp 46164 89
imp 37863 46165
imp 46166 89
imp 46167 89
imp 37839 46168
imp 46169 89
imp 46170 89
imp 37804 46171
imp 46172 89
imp 46173 89
all 46174
imp 46175 89
imp 46176 89
all 46177
imp 46178 89
imp 46179 89
all 46180
imp 46181 89
imp 46182 89
all 46183
imp 46184 89
imp 37802 46185
imp 46186 89
imp 46159 46187
imp 46188 89
imp 45984 46189
imp 29832 46190
imp 18166 46191
imp 18142 46192
imp 46157 46193
all 46194
all 46195
= 4259 0
imp 37928 46197
* 59 4168
= 46199 17
imp 46200 89
imp 1900 46201
imp 46202 89
imp 46203 89
imp 37986 46204
imp 46205 89
imp 46206 89
imp 37962 46207
imp 46208 89
imp 46209 89
imp 37935 46210
imp 46211 89
imp 46212 89
all 46213
imp 46214 89
imp 46215 89
all 46216
imp 46217 89
imp 46218 89
all 46219
imp 46220 89
imp 46221 89
all 46222
imp 46223 89
imp 37933 46224
imp 46225 89
imp 46198 46226
imp 46227 89
imp 46015 46228
imp 1900 46229
imp 18265 46230
imp 18241 46231
imp 18206 46232
all 46233
all 46234
all 46235
imp 38024 1789
imp 38082 1906
imp 46238 89
imp 46239 89
imp 38058 46240
imp 46241 89
imp 46242 89
imp 38031 46243
imp 46244 89
imp 46245 89
all 46246
imp 46247 89
imp 46248 89
all 46249
imp 46250 89
imp 46251 89
all 46252
imp 46253 89
imp 46254 89
all 46255
imp 46256 89
imp 38029 46257
imp 46258 89
imp 46237 46259
imp 46260 89
imp 2005 46261
imp 1900 46262
imp 37636 46263
imp 18340 46264
imp 37612 46265
all 46266
all 46267
all 46268
all 46269
= 1931 1809
= 38115 542
imp 46272 89
all 46273
imp 46274 89
imp 46275 1789
= 1791 8631
imp 46277 89
all 46278
imp 46279 89
= 1796 16376
imp 38153 1909
imp 46282 89
imp 46283 89
imp 46281 46284
imp 46285 89
imp 46286 89
all 46287
imp 46288 89
imp 46289 89
all 46290
imp 46291 89
imp 46292 89
all 46293
imp 46294 89
imp 46295 89
all 46296
imp 46297 89
imp 46280 46298
imp 46299 89
imp 46276 46300
imp 46301 89
imp 2005 46302
imp 1900 46303
imp 2003 46304
imp 37707 46305
imp 46271 46306
all 46307
all 46308
all 46309
all 46310
all 46311
spec 2193 1783 6628
spec 46312 1189 46313
spec 46270 2293 46314
spec 46236 593 46315
spec 46196 34904 46316
spec 46155 1546 46317
spec 46114 46044 46318
= 26280 1
+ 1189 394
s 46321
+ 1783 542
s 46323
= 46324 208
refl 46322
law 46326
subst 46325 46321 549 6628 46327
+ 51 23279
+ 51 46329
= 1 46324
= 46324 1
+ 46329 51
+ 51 36329
+ 46334 51
= 46335 1
+ 23279 51
+ 51 46337
+ 36329 51
+ 51 46339
= 46340 246
= 46339 1
+ 394 30041
+ 542 246
+ 51 1791
= 46344 46345
+ 549 8
+ 5 3725
= 46347 46348
all 46349
spec 34 394 6628
spec 46350 51 46351
spec 46346 542 46352
+ 394 30069
+ 542 31926
= 46355 1791
refl 46354
law 46357
subst 46356 30069 30041 31925 46358
+ 36329 1
+ 542 3725
= 46360 46361
+ 23160 1
= 46363 46347
all 46364
spec 23 394 6628
spec 46365 542 46366
spec 46362 51 46367
subst 46342 46354 46343 46359 46368
subst 46342 46343 46329 46353 46369
refl 46338
law 46371
subst 46341 46337 46329 46370 46372
+ 46334 1
+ 51 46360
= 46374 46375
spec 11839 23279 11840
spec 46376 51 46377
subst 46336 46338 46330 46373 46378
s 46329
= 1 46335
+ 46329 0
s 46382
+ 46334 0
s 46384
= 46385 208
add0 46329
law 46387
refl 46383
law 46389
subst 46386 46382 46329 46388 46390
addS 46329 0
law 46392
subst 46336 46383 46380 46391 46393
refl 46333
law 46395
subst 46381 46333 46380 46394 46396
= 46323 1
+ 30041 394
+ 31833 542
= 46400 1
+ 51 4146
+ 51 3836
= 46403 246
spec 25665 394 25666
refl 46402
law 46406
subst 46404 4146 23279 46405 46407
spec 31864 394 31865
subst 46401 46402 46329 46408 46409
= 46323 23781
refl 46321
law 46412
subst 46411 1189 30041 31942 46413
subst 46398 46399 46329 46410 46414
subst 46325 46321 46329 46415 46327
subst 46332 46380 46333 46397 46416
subst 46332 46333 46330 46379 46417
subst 46331 46322 46330 46418 46327
+ 30041 26102
+ 31833 30041
= 46421 1
+ 542 26102
+ 51 46423
+ 549 30041
+ 51 46425
= 46426 246
= 46425 1
+ 549 246
= 46429 31863
spec 25775 51 25776
spec 46430 394 46431
subst 46428 46402 46329 46408 46432
refl 46424
law 46434
subst 46427 46423 46329 46433 46435
spec 31864 26102 31865
subst 46422 46424 46330 46436 46437
+ 30041 593
+ 31833 1189
= 46440 31862
refl 46439
law 46442
subst 46441 593 26102 30085 46443
= 26280 29726
refl 26059
law 46446
subst 46445 1189 30041 31942 46447
subst 46320 46439 46420 46444 46448
subst 46320 46420 46330 46438 46449
subst 46320 46330 46322 46419 46450
subst 46320 46322 1783 46328 46451
mp 46074 46319 46452
mp 37573 46453 38442
mp 35323 46454 35363
* 1941 127
s 46456
+ 46457 1
= 46458 3140
imp 46459 89
all 46460
imp 46461 89
+ 3145 46456
= 17 46463
imp 46464 89
all 46465
imp 46466 89
imp 46467 89
imp 46462 46468
imp 46469 89
imp 46470 89
imp 3137 46471
imp 46472 89
imp 46473 89
imp 1134 46474
imp 46475 89
imp 46476 89
all 46477
imp 46478 89
imp 46479 89
all 46480
imp 46481 89
imp 5620 46482
spec 1709 394 6628
spec 46483 1 46484
mp 4550 46485 6628
mp 46073 46455 46486
* 34904 1546
* 46488 3081
= 46489 1
* 5 46044
* 46491 142
* 1189 46492
* 1546 1
* 46494 127
* 593 46495
+ 46493 46496
* 17 1546
* 46498 394
* 1783 46499
* 37120 142
* 1189 46501
+ 46500 46502
= 46503 1
* 1189 17
* 593 17
+ 46505 46506
* 1783 127
* 1189 127
+ 46508 46509
* 208 127
= 46510 46511
= 1 46323
subst 46513 46321 549 6628 46413
subst 6860 549 46321 46514 10640
= 46510 1
+ 3627 25740
+ 17 46517
+ 17 46518
* 46322 17
* 46324 127
= 1 46521
= 46521 1
* 46330 17
+ 51 46334
* 46525 127
= 46526 1
* 46329 17
+ 37509 46528
* 46334 127
+ 37511 46530
= 46531 1
+ 17 46528
+ 127 46530
= 46534 128
= 46530 1
* 23279 17
+ 37509 46537
* 36329 127
+ 37511 46539
= 46540 1
+ 17 46537
+ 127 46539
= 46543 128
= 46539 1
+ 26957 25981
+ 37168 5495
= 46547 1
+ 3627 25981
+ 32214 5495
+ 32214 1
= 46550 46551
refl 46549
law 46553
subst 46552 25981 25740 25988 46554
= 46547 25992
refl 46546
law 46557
subst 46556 26957 3627 37173 46558
subst 46548 46549 46517 46555 46559
* 36329 1
+ 2676 3769
= 46561 46562
spec 37307 542 37308
spec 46563 17 46564
subst 46545 46546 46517 46560 46565
refl 46542
law 46567
subst 46544 46537 46517 46566 46568
+ 1 46539
= 46540 46570
refl 46538
law 46572
subst 46571 37509 17 37522 46573
subst 46541 46542 46518 46569 46574
* 46334 1
+ 55 46561
= 46576 46577
spec 11888 23279 11889
spec 46578 17 46579
subst 46536 46538 46518 46575 46580
refl 46533
law 46582
subst 46535 46528 46518 46581 46583
+ 1 46530
= 46531 46585
refl 46529
law 46587
subst 46586 37509 17 37522 46588
subst 46532 46533 46519 46584 46589
* 46525 1
+ 55 46576
= 46591 46592
spec 11888 46329 11889
spec 46593 17 46594
subst 46527 46529 46519 46590 46595
= 46521 1291
refl 46520
law 46598
subst 46597 46322 46330 46418 46599
subst 46523 46524 46519 46596 46600
subst 46522 46520 46519 46601 46599
+ 17 3627
+ 31836 46603
+ 127 32214
+ 31838 46605
= 46606 1
+ 25740 46603
+ 17 46608
+ 25757 46605
+ 127 46610
= 46611 128
= 46610 1
+ 25740 3627
+ 17 46614
+ 25757 32214
+ 127 46616
= 46617 128
spec 26751 3627 26752
refl 46615
law 46620
subst 46618 46614 46517 46619 46621
spec 32031 3627 32032
subst 46613 46615 46518 46622 46623
refl 46609
law 46625
subst 46612 46608 46518 46624 46626
+ 31838 1
= 46628 32030
spec 31998 25740 31999
spec 46629 46603 46630
subst 46607 46609 46519 46627 46631
+ 31836 46506
+ 31838 46509
= 46634 46628
= 46509 1
* 26102 17
* 30041 127
= 46638 1
+ 37509 26957
+ 37511 37168
= 46641 1
+ 17 26957
+ 127 37168
= 46644 128
refl 46643
law 46646
subst 46645 26957 3627 37173 46647
+ 1 37168
= 46641 46649
refl 46640
law 46651
subst 46650 37509 17 37522 46652
subst 46642 46643 46603 46648 46653
* 30041 1
+ 55 2676
= 46655 46656
spec 11888 394 11889
spec 46657 17 46658
subst 46639 46640 46603 46654 46659
= 46509 1291
refl 46506
law 46662
subst 46661 593 26102 30085 46663
subst 46636 46637 46603 46660 46664
refl 46633
law 46666
subst 46635 46506 46603 46665 46667
+ 1 46509
= 46510 46669
= 46508 1
* 30041 17
* 31833 127
= 46673 1
+ 37509 25981
+ 37511 5495
= 46676 1
+ 17 25981
+ 127 5495
= 46679 128
refl 46678
law 46681
subst 46680 25981 25740 25988 46682
= 46676 25992
refl 46675
law 46685
subst 46684 37509 17 37522 46686
subst 46677 46678 31836 46683 46687
* 31833 1
+ 55 3769
= 46689 46690
spec 11888 542 11889
spec 46691 17 46692
subst 46674 46675 31836 46688 46693
= 46508 1291
refl 46505
law 46696
subst 46695 1189 30041 31942 46697
subst 46671 46672 31836 46694 46698
refl 46507
law 46700
subst 46670 46505 31836 46699 46701
subst 46516 46633 46604 46668 46702
subst 46516 46604 46519 46632 46703
subst 46516 46519 46520 46602 46704
subst 46512 46321 549 46515 46705
* 1783 1
+ 46707 46502
= 46708 46510
= 1 46499
+ 542 593
= 46711 549
imp 15364 1789
imp 12779 1906
imp 46714 89
imp 46715 89
imp 8658 46716
imp 46717 89
imp 46718 89
imp 15370 46719
imp 46720 89
imp 46721 89
all 46722
imp 46723 89
imp 46724 89
all 46725
imp 46726 89
imp 46727 89
all 46728
imp 46729 89
imp 46730 89
all 46731
imp 46732 89
imp 15369 46733
imp 46734 89
imp 46713 46735
imp 46736 89
imp 38453 3723
imp 12972 36304
imp 46739 89
imp 46740 89
imp 8730 46741
imp 46742 89
imp 46743 89
imp 38459 46744
imp 46745 89
imp 46746 89
all 46747
imp 46748 89
imp 46749 89
all 46750
imp 46751 89
imp 46752 89
all 46753
imp 46754 89
imp 46755 89
all 46756
imp 46757 89
imp 38458 46758
imp 46759 89
imp 46738 46760
imp 46761 89
+ 549 1189
= 46763 720
imp 29751 39341
imp 2097 46765
imp 38379 46766
imp 46764 46767
imp 46762 46768
imp 38484 5489
imp 20507 36424
imp 46771 89
imp 46772 89
imp 17761 46773
imp 46774 89
imp 46775 89
imp 38490 46776
imp 46777 89
imp 46778 89
all 46779
imp 46780 89
imp 46781 89
all 46782
imp 46783 89
imp 46784 89
all 46785
imp 46786 89
imp 46787 89
all 46788
imp 46789 89
imp 38489 46790
imp 46791 89
imp 46770 46792
imp 46793 89
+ 720 1783
= 46795 1361
imp 29785 39372
imp 4220 46797
imp 38536 46798
imp 46796 46799
imp 46794 46800
all 46801
imp 38547 10618
imp 20662 36546
imp 46804 89
imp 46805 89
imp 17840 46806
imp 46807 89
imp 46808 89
imp 38553 46809
imp 46810 89
imp 46811 89
all 46812
imp 46813 89
imp 46814 89
all 46815
imp 46816 89
imp 46817 89
all 46818
imp 46819 89
imp 46820 89
all 46821
imp 46822 89
imp 38552 46823
imp 46824 89
imp 46803 46825
imp 46826 89
+ 1361 1976
= 46828 1797
imp 29832 4222
imp 1873 46830
imp 1836 46831
imp 46829 46832
imp 46827 46833
all 46834
all 46835
imp 19395 13081
imp 17935 17797
imp 46838 89
imp 46839 89
imp 19401 46840
imp 46841 89
imp 46842 89
all 46843
imp 46844 89
imp 46845 89
all 46846
imp 46847 89
imp 46848 89
all 46849
imp 46850 89
imp 46851 89
all 46852
imp 46853 89
imp 19400 46854
imp 46855 89
imp 46837 46856
imp 46857 89
imp 12779 39387
imp 8658 46859
imp 15370 46860
imp 46858 46861
all 46862
all 46863
all 46864
imp 19433 1789
imp 17875 1906
imp 46867 89
imp 46868 89
imp 19470 46869
imp 46870 89
imp 46871 89
imp 19435 46872
imp 46873 89
imp 46874 89
all 46875
imp 46876 89
imp 46877 89
all 46878
imp 46879 89
imp 46880 89
all 46881
imp 46882 89
imp 46883 89
all 46884
imp 46885 89
imp 19429 46886
imp 46887 89
imp 46866 46888
imp 46889 89
imp 12972 2006
imp 8730 46891
imp 38459 46892
imp 46890 46893
all 46894
all 46895
all 46896
all 46897
= 16251 542
imp 46899 89
all 46900
imp 46901 89
imp 46902 1789
= 1791 1837
imp 46904 89
all 46905
imp 46906 89
= 1796 8695
imp 19538 1909
imp 46909 89
imp 46910 89
imp 46908 46911
imp 46912 89
imp 46913 89
all 46914
imp 46915 89
imp 46916 89
all 46917
imp 46918 89
imp 46919 89
all 46920
imp 46921 89
imp 46922 89
all 46923
imp 46924 89
imp 46907 46925
imp 46926 89
imp 46903 46927
imp 46928 89
= 1931 1808
imp 17761 2007
imp 46930 46931
imp 46929 46932
all 46933
all 46934
all 46935
all 46936
all 46937
spec 2016 549 6628
spec 46938 542 46939
spec 46898 142 46940
spec 46865 593 46941
spec 46836 17 46942
spec 46802 5 46943
spec 46769 46044 46944
mp 46737 46945 6628
= 46763 1
subst 46513 46321 46329 46415 46413
= 46763 3725
refl 46711
law 46950
subst 46949 593 26102 30085 46951
subst 46947 46423 46329 46433 46952
subst 46947 46329 46321 46948 46953
subst 46947 46321 549 6628 46954
mp 46712 46946 46955
mp 2097 46956 6628
mp 2121 46957 6628
mp 46073 46958 46486
refl 46492
law 46960
subst 46710 46492 17 46959 46961
* 1189 1
+ 46508 46963
= 46964 46510
= 1 46501
= 46321 549
imp 45595 2393
imp 18265 4226
imp 46969 89
imp 46970 89
imp 8658 46971
imp 46972 89
imp 46973 89
imp 45601 46974
imp 46975 89
imp 46976 89
all 46977
imp 46978 89
imp 46979 89
all 46980
imp 46981 89
imp 46982 89
all 46983
imp 46984 89
imp 46985 89
all 46986
imp 46987 89
imp 45600 46988
imp 46989 89
imp 46968 46990
imp 46991 89
= 5571 1976
imp 46993 89
all 46994
imp 46995 89
imp 46996 1789
= 7243 1361
imp 46998 89
all 46999
imp 47000 89
= 37611 1845
imp 37636 1906
imp 47003 89
imp 47004 89
imp 8730 47005
imp 47006 89
imp 47007 89
imp 47002 47008
imp 47009 89
imp 47010 89
all 47011
imp 47012 89
imp 47013 89
all 47014
imp 47015 89
imp 47016 89
all 47017
imp 47018 89
imp 47019 89
all 47020
imp 47021 89
imp 47001 47022
imp 47023 89
imp 46997 47024
imp 47025 89
= 46323 720
* 46076 142
= 47028 127
imp 5620 47029
imp 37573 47030
imp 38379 47031
imp 47027 47032
imp 47026 47033
= 12609 1941
imp 47035 89
all 47036
imp 47037 89
imp 47038 3723
= 5571 1797
imp 47040 89
all 47041
imp 47042 89
= 37671 1808
imp 37731 36304
imp 47045 89
imp 47046 89
imp 17761 47047
imp 47048 89
imp 47049 89
imp 47044 47050
imp 47051 89
imp 47052 89
all 47053
imp 47054 89
imp 47055 89
all 47056
imp 47057 89
imp 47058 89
all 47059
imp 47060 89
imp 47061 89
all 47062
imp 47063 89
imp 47043 47064
imp 47065 89
imp 47039 47066
imp 47067 89
+ 1976 549
= 47069 1361
= 2122 142
imp 23775 47071
imp 18071 47072
imp 38536 47073
imp 47070 47074
imp 47068 47075
all 47076
= 12720 2070
imp 47078 89
all 47079
imp 47080 89
imp 47081 5489
= 37803 1837
imp 37863 36424
imp 47084 89
imp 47085 89
imp 17840 47086
imp 47087 89
imp 47088 89
imp 47083 47089
imp 47090 89
imp 47091 89
all 47092
imp 47093 89
imp 47094 89
all 47095
imp 47096 89
imp 47097 89
all 47098
imp 47099 89
imp 47100 89
all 47101
imp 47102 89
imp 17727 47103
imp 47104 89
imp 47082 47105
imp 47106 89
+ 1941 720
= 47108 1797
imp 18166 36486
imp 1836 47110
imp 47109 47111
imp 47107 47112
all 47113
all 47114
= 15834 2892
imp 47116 89
all 47117
imp 47118 89
imp 47119 10618
= 37934 1799
imp 37986 36546
imp 47122 89
imp 47123 89
imp 17935 47124
imp 47125 89
imp 47126 89
imp 47121 47127
imp 47128 89
imp 47129 89
all 47130
imp 47131 89
imp 47132 89
all 47133
imp 47134 89
imp 47135 89
all 47136
imp 47137 89
imp 47138 89
all 47139
imp 47140 89
imp 17826 47141
imp 47142 89
imp 47120 47143
imp 47144 89
imp 18265 36571
imp 8658 47146
imp 45601 47147
imp 47145 47148
all 47149
all 47150
all 47151
= 15862 1846
imp 47153 89
all 47154
imp 47155 89
imp 47156 1789
= 15834 1808
imp 47158 89
all 47159
imp 47160 89
= 38030 5642
imp 19470 46240
imp 47163 89
imp 47164 89
imp 47162 47165
imp 47166 89
imp 47167 89
all 47168
imp 47169 89
imp 47170 89
all 47171
imp 47172 89
imp 47173 89
all 47174
imp 47175 89
imp 47176 89
all 47177
imp 47178 89
imp 47161 47179
imp 47180 89
imp 47157 47181
imp 47182 89
imp 37636 2006
imp 8730 47184
imp 47002 47185
imp 47183 47186
all 47187
all 47188
all 47189
all 47190
spec 46938 1189 46939
spec 47191 127 47192
spec 47152 394 47193
spec 47115 17 47194
spec 47077 1546 47195
spec 47034 1 47196
mp 46992 47197 6628
mp 46967 47198 6628
mp 2097 47199 6628
mp 35323 47200 35363
mp 4550 47201 6628
refl 46495
law 47203
subst 46966 46495 17 47202 47204
subst 46965 17 46495 47205 46701
subst 46709 17 46492 46962 47206
subst 46504 46507 34904 46706 47207
* 5 1396
* 1 47209
* 127 34609
* 5 47211
* 1 47212
* 5 32214
* 1 47214
* 1 11346
* 5 41590
* 1 47217
* 142 34609
* 5 47219
* 1 47220
* 5 4984
* 1 47222
+ 47221 47223
+ 47218 47224
+ 47216 47225
+ 47215 47226
+ 47213 47227
+ 47210 47228
+ 33368 47229
= 1 46503
+ 47213 47215
+ 47210 47232
+ 33368 47233
+ 47226 47234
* 17 34609
* 5 47236
* 394 34615
* 17 47238
* 5 47239
+ 47240 37127
+ 47237 47241
+ 37125 47242
* 5 3632
* 17 4984
* 5 47245
* 142 34615
* 17 47247
* 5 47248
* 17 32217
* 5 47250
+ 47249 47251
+ 47246 47252
+ 47244 47253
+ 47243 47254
= 47255 1
+ 47215 47225
+ 47213 47257
+ 47210 47258
+ 33368 47259
+ 47216 47260
+ 47251 47242
+ 47249 47262
+ 47246 47263
+ 47244 47264
+ 37125 47265
= 47266 1
+ 47216 47259
+ 33368 47268
+ 37125 47264
+ 47244 47270
+ 47244 1
= 47271 47272
= 47270 1
+ 47216 47258
+ 47210 47275
+ 37125 47263
+ 47246 47277
+ 47246 1
= 47278 47279
= 47277 1
+ 47216 47257
+ 47213 47282
+ 37125 47262
+ 47249 47284
+ 47249 1
= 47285 47286
+ 47251 1
+ 37125 47288
+ 37125 1
+ 47251 47290
= 47289 47291
+ 37145 8
+ 5 37147
= 47293 47294
all 47295
spec 34 47216 6628
spec 47296 47215 47297
spec 47292 47225 47298
refl 47283
law 47300
subst 47287 47282 47227 47299 47301
+ 37125 47286
+ 47249 47290
= 47303 47304
spec 47296 47213 47297
spec 47305 47257 47306
subst 47281 47283 47228 47302 47307
refl 47276
law 47309
subst 47280 47275 47228 47308 47310
+ 37125 47279
+ 47246 47290
= 47312 47313
spec 47296 47210 47297
spec 47314 47258 47315
subst 47274 47276 47229 47311 47316
refl 47269
law 47318
subst 47273 47268 47229 47317 47319
+ 37125 47272
+ 47244 47290
= 47321 47322
spec 47296 33368 47297
spec 47323 47259 47324
subst 47267 47269 47230 47320 47325
+ 47225 47234
+ 47216 47327
+ 47242 47254
+ 37125 47329
= 47330 47290
= 47329 1
+ 47215 47224
+ 47213 47333
+ 47210 47334
+ 33368 47335
+ 47218 47336
+ 47251 47241
+ 47249 47338
+ 47246 47339
+ 47244 47340
+ 47237 47341
= 47342 1
+ 47218 47335
+ 33368 47344
+ 47237 47340
+ 47244 47346
= 47347 47272
= 47346 1
+ 47218 47334
+ 47210 47350
+ 47237 47339
+ 47246 47352
= 47353 47279
= 47352 1
+ 47218 47333
+ 47213 47356
+ 47237 47338
+ 47249 47358
= 47359 47286
+ 47237 47288
+ 47237 1
+ 47251 47362
= 47361 47363
* 127 34615
* 17 47365
+ 47366 8
+ 47366 1
+ 5 47368
= 47367 47369
all 47370
spec 34 47218 6628
spec 47371 47215 47372
spec 47364 47224 47373
refl 47357
law 47375
subst 47360 47356 47257 47374 47376
+ 47237 47286
+ 47249 47362
= 47378 47379
spec 47371 47213 47372
spec 47380 47333 47381
subst 47355 47357 47258 47377 47382
refl 47351
law 47384
subst 47354 47350 47258 47383 47385
+ 47237 47279
+ 47246 47362
= 47387 47388
spec 47371 47210 47372
spec 47389 47334 47390
subst 47349 47351 47259 47386 47391
refl 47345
law 47393
subst 47348 47344 47259 47392 47394
+ 47237 47272
+ 47244 47362
= 47396 47397
spec 47371 33368 47372
spec 47398 47335 47399
subst 47343 47345 47260 47395 47400
+ 47224 47234
+ 47218 47402
+ 47241 47254
+ 47237 47404
= 47405 47362
= 47404 1
+ 47215 47223
+ 47213 47408
+ 47210 47409
+ 33368 47410
+ 47221 47411
+ 47251 37127
+ 47249 47413
+ 47246 47414
+ 47244 47415
+ 47240 47416
= 47417 1
+ 47221 47410
+ 33368 47419
+ 47240 47415
+ 47244 47421
= 47422 47272
= 47421 1
+ 47221 47409
+ 47210 47425
+ 47240 47414
+ 47246 47427
= 47428 47279
= 47427 1
+ 47221 47408
+ 47213 47431
+ 47240 47413
+ 47249 47433
= 47434 47286
+ 47240 47288
+ 47240 1
+ 47251 47437
= 47436 47438
* 542 34693
* 127 47440
* 17 47441
+ 47442 8
+ 47442 1
+ 5 47444
= 47443 47445
all 47446
spec 34 47221 6628
spec 47447 47215 47448
spec 47439 47223 47449
refl 47432
law 47451
subst 47435 47431 47333 47450 47452
+ 47240 47286
+ 47249 47437
= 47454 47455
spec 47447 47213 47448
spec 47456 47408 47457
subst 47430 47432 47334 47453 47458
refl 47426
law 47460
subst 47429 47425 47334 47459 47461
+ 47240 47279
+ 47246 47437
= 47463 47464
spec 47447 47210 47448
spec 47465 47409 47466
subst 47424 47426 47335 47462 47467
refl 47420
law 47469
subst 47423 47419 47335 47468 47470
+ 47240 47272
+ 47244 47437
= 47472 47473
spec 47447 33368 47448
spec 47474 47410 47475
subst 47418 47420 47336 47471 47476
+ 47223 47234
+ 47221 47478
+ 37127 47254
+ 47240 47480
= 47481 47437
= 47480 1
+ 47223 47233
+ 33368 47484
+ 37127 47253
+ 47244 47486
= 47487 47272
= 47486 1
+ 47223 47232
+ 47210 47490
+ 37127 47252
+ 47246 47492
= 47493 47279
= 47492 1
+ 47223 47215
+ 47213 47496
+ 37127 47251
+ 47249 47498
= 47499 47286
+ 37127 1
+ 1 37127
= 47501 47502
spec 15 47223 6628
spec 47503 47215 47504
refl 47497
law 47506
subst 47500 47496 47408 47505 47507
+ 37127 47286
+ 47249 47501
= 47509 47510
* 127 32468
* 17 47512
+ 47513 8
+ 47513 1
+ 5 47515
= 47514 47516
all 47517
spec 34 47223 6628
spec 47518 47213 47519
spec 47511 47215 47520
subst 47495 47497 47409 47508 47521
refl 47491
law 47523
subst 47494 47490 47409 47522 47524
+ 37127 47279
+ 47246 47501
= 47526 47527
spec 47518 47210 47519
spec 47528 47232 47529
subst 47489 47491 47410 47525 47530
refl 47485
law 47532
subst 47488 47484 47410 47531 47533
+ 37127 47272
+ 47244 47501
= 47535 47536
spec 47518 33368 47519
spec 47537 47233 47538
subst 47483 47485 47411 47534 47539
refl 47479
law 47541
subst 47482 47478 47411 47540 47542
+ 47241 1
+ 47240 47501
= 47544 47545
+ 47442 5
+ 47547 1
= 47548 47443
all 47549
spec 23 47221 6628
spec 47550 47223 47551
spec 47546 47234 47552
subst 47407 47479 47412 47543 47553
subst 47407 47412 47336 47477 47554
refl 47403
law 47556
subst 47406 47402 47336 47555 47557
+ 47242 1
+ 47237 47544
= 47559 47560
+ 47366 5
+ 47562 1
= 47563 47367
all 47564
spec 23 47218 6628
spec 47565 47224 47566
spec 47561 47234 47567
subst 47332 47403 47337 47558 47568
subst 47332 47337 47260 47401 47569
refl 47328
law 47571
subst 47331 47327 47260 47570 47572
+ 47243 1
+ 37125 47559
= 47574 47575
+ 37145 5
+ 47577 1
= 47578 47293
all 47579
spec 23 47216 6628
spec 47580 47225 47581
spec 47576 47234 47582
subst 47256 47328 47261 47573 47583
subst 47256 47261 47230 47326 47584
+ 47226 46496
+ 47243 46502
= 47587 47574
= 46502 1
+ 33368 47215
* 26102 47590
+ 47244 47251
* 30041 47592
= 47593 1
+ 47210 47213
+ 47590 47595
+ 47246 47249
+ 47592 47597
= 47598 1
+ 47215 47595
+ 33368 47600
+ 47251 47597
+ 47244 47602
= 47603 47272
= 47602 1
+ 47215 47213
+ 47210 47606
+ 47251 47249
+ 47246 47608
= 47609 47279
+ 1 47251
= 47288 47611
spec 15 47215 6628
spec 47612 47213 47613
refl 47607
law 47615
subst 47610 47606 47232 47614 47616
+ 47251 47279
+ 47246 47288
= 47618 47619
* 127 41533
* 17 47621
+ 47622 8
+ 47622 1
+ 5 47624
= 47623 47625
all 47626
spec 34 47215 6628
spec 47627 47210 47628
spec 47620 47213 47629
subst 47605 47607 47233 47617 47630
refl 47601
law 47632
subst 47604 47600 47233 47631 47633
+ 47592 1
+ 47244 47288
= 47635 47636
* 17 1396
+ 47638 5
+ 47639 1
+ 47638 8
= 47640 47641
all 47642
spec 23 33368 6628
spec 47643 47215 47644
spec 47637 47595 47645
subst 47599 47601 47234 47634 47646
* 51 47590
* 394 47590
+ 47648 47649
* 51 47592
* 542 47592
+ 47651 47652
= 47653 1
+ 47590 47649
+ 47592 47652
= 47656 47635
= 47652 1
* 394 33368
* 394 47215
+ 47659 47660
* 542 47244
* 542 47251
+ 47662 47663
= 47664 1
+ 47210 47660
+ 47246 47663
= 47667 47279
= 47663 1
* 394 47214
* 1 47670
* 542 47250
* 5 47672
= 47673 59
= 47672 1
* 394 32214
* 5 47676
* 542 32217
* 17 47678
= 47679 70
= 47678 1
* 1396 542
* 4984 1
* 142 2676
= 47683 47684
spec 10903 394 10904
spec 47685 542 47686
* 1500 542
* 27248 549
= 47689 25682
spec 37171 127 37172
refl 47688
law 47692
subst 47690 1500 1396 47691 47693
= 1 47689
* 27248 1
* 542 2363
= 47696 47697
spec 37184 127 37185
spec 47698 542 47699
subst 47695 47688 47676 47700 47693
subst 47681 47688 47682 47694 47701
subst 47681 47682 47211 47687 47702
refl 47677
law 47704
subst 47680 47676 47211 47703 47705
* 1323 32214
spec 37197 32214 37198
* 3383 32214
* 25981 32217
* 1 32217
= 47710 47711
refl 47709
law 47713
subst 47712 3383 1323 37204 47714
= 1 47710
spec 37211 32214 37212
subst 47716 47709 47670 47717 47714
subst 47675 47709 47707 47715 47718
subst 47675 47707 47677 47708 47719
subst 47675 47677 47212 47706 47720
refl 47671
law 47722
subst 47674 47670 47212 47721 47723
* 42825 47214
* 1139 1
* 5 2676
= 47726 47727
spec 85 394 33374
spec 47728 47214 47729
* 2475 47214
* 10671 47250
* 1 47250
= 47732 47733
spec 37171 1 37172
refl 47731
law 47736
subst 47734 2475 42825 47735 47737
= 1 47732
* 10671 1
* 542 59
= 47740 47741
spec 37184 1 37185
spec 47742 47214 47743
subst 47739 47731 47660 47744 47737
subst 47669 47731 47725 47738 47745
subst 47669 47725 47671 47730 47746
subst 47669 47671 47213 47724 47747
refl 47666
law 47749
subst 47668 47660 47213 47748 47750
+ 1 47663
= 47664 47752
= 47662 1
* 394 5467
* 1 47755
* 542 3632
* 5 47757
= 47758 59
= 47757 1
* 5 1500
* 17 27248
= 47762 70
refl 47761
law 47764
subst 47763 1500 1396 47691 47765
* 1323 127
spec 37197 127 37198
* 3383 127
* 25981 142
= 47770 4889
refl 47769
law 47772
subst 47771 3383 1323 37204 47773
= 1 47770
spec 37211 127 37212
subst 47775 47769 47755 47776 47773
subst 47760 47769 47767 47774 47777
subst 47760 47767 47761 47768 47778
subst 47760 47761 47209 47766 47779
refl 47756
law 47781
subst 47759 47755 47209 47780 47782
* 42825 5467
spec 47728 5467 47729
* 2475 5467
* 10671 3632
* 1 3632
= 47787 47788
refl 47786
law 47790
subst 47789 2475 42825 47735 47791
= 1 47787
spec 47742 5467 47743
subst 47793 47786 47659 47794 47791
subst 47754 47786 47784 47792 47795
subst 47754 47784 47756 47785 47796
subst 47754 47756 47210 47783 47797
refl 47661
law 47799
subst 47753 47659 47210 47798 47800
subst 47665 47666 47595 47751 47801
* 542 47272
+ 47662 2676
= 47803 47804
spec 37338 33368 37339
spec 47805 47215 47806
subst 47658 47661 47595 47802 47807
refl 47655
law 47809
subst 47657 47649 47595 47808 47810
+ 1 47652
= 47653 47812
= 47651 1
* 51 33368
* 51 47215
+ 47815 47816
* 51 47244
* 51 47251
+ 47818 47819
= 47820 1
+ 33368 47816
+ 47244 47819
= 47823 47272
spec 56 47215 6628
refl 47822
law 47826
subst 47824 47816 47215 47825 47827
+ 1 47819
= 47820 47829
spec 56 33368 6628
refl 47817
law 47832
subst 47830 47815 33368 47831 47833
subst 47821 47822 47590 47828 47834
* 51 47272
+ 47818 55
= 47836 47837
spec 11868 33368 11869
spec 47838 47215 47839
subst 47814 47817 47590 47835 47840
refl 47650
law 47842
subst 47813 47648 47590 47841 47843
subst 47654 47655 47596 47811 47844
spec 46657 47590 46658
subst 47594 47650 47596 47845 47846
subst 47594 47596 47234 47647 47847
* 26102 46495
* 30041 46501
= 47850 46655
= 46501 1
* 1 1139
+ 64 47853
* 47854 127
* 37377 142
= 47856 1
* 47853 127
+ 33220 47858
* 37150 142
+ 33360 47860
= 47861 1
+ 33368 47858
+ 47244 47860
= 47864 47272
= 47860 1
* 1139 127
* 1 47867
* 25756 142
* 5 47869
= 47870 59
= 47869 1
* 5 37168
* 549 142
* 17 47874
= 47875 70
spec 25700 127 25701
refl 47873
law 47878
subst 47876 37168 32214 47877 47879
spec 38949 127 38950
subst 47872 47873 47214 47880 47881
refl 47868
law 47883
subst 47871 47867 47214 47882 47884
* 37150 1
* 5 38947
= 47886 47887
spec 85 1139 33374
spec 47888 127 47889
subst 47866 47868 47215 47885 47890
refl 47863
law 47892
subst 47865 47858 47215 47891 47893
+ 1 47860
= 47861 47895
refl 47859
law 47897
subst 47896 33220 33368 33376 47898
subst 47862 47863 47590 47894 47899
* 37377 1
+ 33371 47886
= 47901 47902
+ 3637 5
* 47904 1
+ 36756 59
= 47905 47906
all 47907
spec 80 64 6628
spec 47908 47853 47909
spec 47903 127 47910
subst 47857 47859 47590 47900 47911
= 46501 4889
= 37120 1
+ 5 1139
* 47915 1
= 37446 1
+ 59 47726
= 37451 1
+ 64 47726
= 37455 27825
= 37450 1
* 5 25657
= 37459 1
* 64 542
spec 33373 542 33375
= 37464 25682
refl 5927
law 47928
subst 47927 59 64 11546 47929
= 1 37464
spec 84 542 33384
subst 47931 5927 47923 47932 47929
subst 47924 5927 47925 47930 47933
subst 47924 47925 47853 47926 47934
= 37475 70
refl 47727
law 47937
subst 47936 2676 25657 25702 47938
spec 38949 1 38950
subst 47922 47727 47923 47939 47940
subst 47922 47923 47853 47935 47941
refl 47920
law 47943
subst 47921 47726 47853 47942 47944
+ 1 37450
= 37451 47946
refl 47918
law 47948
subst 47947 59 64 11546 47949
subst 47919 47920 47854 47945 47950
* 37445 1
+ 70 38947
= 47952 47953
spec 25827 1139 25828
spec 47954 1 47955
subst 47917 47918 47854 47951 47956
= 37120 64
= 34904 1
* 30041 5
= 37506 1
+ 1120 10671
= 37510 1
+ 5 10671
= 37514 25
refl 47964
law 47966
subst 47965 10671 1139 25994 47967
= 37510 26500
spec 56 5 6628
refl 47962
law 47971
subst 47969 1120 5 47970 47972
subst 47963 47964 47915 47968 47973
spec 46691 5 46692
subst 47961 47962 47915 47974 47975
= 34904 2549
refl 1546
law 47978
subst 47977 1189 30041 31942 47979
subst 47959 47960 47915 47976 47980
refl 46494
law 47982
subst 47958 1546 47915 47981 47983
subst 47914 47916 47854 47957 47984
subst 47913 46494 47854 47985 47204
subst 47852 47855 47590 47912 47986
refl 47849
law 47988
subst 47851 46495 47590 47987 47989
* 1 46501
= 46502 47991
refl 46496
law 47993
subst 47992 593 26102 30085 47994
subst 47589 47849 47591 47990 47995
subst 47589 47591 47234 47848 47996
refl 47586
law 47998
subst 47588 46496 47234 47997 47999
+ 1 46502
= 46503 48001
= 46500 1
+ 47216 47218
* 30041 48004
+ 37125 47237
* 31833 48006
= 48007 1
+ 48004 47224
+ 48006 1
+ 37125 47362
= 48010 48011
spec 47580 47218 47581
spec 48012 47224 48013
* 51 48004
* 542 48004
+ 48015 48016
* 51 48006
* 549 48006
+ 48018 48019
= 48020 1
+ 48004 48016
+ 48006 48019
= 48023 48010
= 48019 1
+ 47223 47221
spec 47503 47221 47504
* 542 47216
* 542 47218
+ 48028 48029
* 549 37125
* 549 47237
+ 48031 48032
= 48033 1
+ 47223 48029
+ 37127 48032
= 48036 47501
= 48032 1
* 542 47217
* 1 48039
* 549 47236
* 5 48041
= 48042 59
= 48041 1
* 542 41590
* 5 48045
* 549 34609
* 17 48047
= 48048 70
= 48047 1
* 142 3866
* 394 5237
= 48052 2475
refl 48051
law 48054
subst 48053 3866 34609 34669 48055
* 4984 394
* 32443 1
* 394 3769
= 48058 48059
all 47742
spec 86 142 6628
spec 48061 542 48062
spec 48060 394 48063
* 27248 394
* 27384 542
= 48066 25657
spec 25700 142 25701
refl 48065
law 48069
subst 48067 27248 4984 48068 48070
= 1 48066
* 27384 1
* 549 2475
= 48073 48074
spec 38936 142 38937
spec 48075 394 48076
subst 48072 48065 48045 48077 48070
subst 48050 48065 48057 48071 48078
subst 48050 48057 48051 48064 48079
subst 48050 48051 47219 48056 48080
refl 48046
law 48082
subst 48049 48045 47219 48081 48083
* 1139 41590
spec 38949 41590 38950
* 10671 41590
* 5509 34609
* 1 34609
= 48088 48089
refl 48087
law 48091
subst 48090 10671 1139 25994 48092
= 1 48088
spec 38962 41590 38963
subst 48094 48087 48039 48095 48092
subst 48044 48087 48085 48093 48096
subst 48044 48085 48046 48086 48097
subst 48044 48046 47220 48084 48098
refl 48040
law 48100
subst 48043 48039 47220 48099 48101
* 25657 47217
spec 43400 47217 43401
* 2676 47217
* 5523 47236
* 1 47236
= 48106 48107
refl 48105
law 48109
subst 48108 2676 25657 25702 48110
= 1 48106
spec 37183 47217 43410
subst 48112 48105 48029 48113 48110
subst 48038 48105 48103 48111 48114
subst 48038 48103 48040 48104 48115
subst 48038 48040 47221 48102 48116
refl 48035
law 48118
subst 48037 48029 47221 48117 48119
+ 1 48032
= 48033 48121
= 48031 1
* 542 11346
* 1 48124
* 549 3627
* 5 48126
= 48127 59
= 48126 1
* 5 27248
= 37399 70
refl 48130
law 48132
subst 48131 27248 4984 48068 48133
* 1139 142
spec 38949 142 38950
* 10671 142
* 5509 394
= 48138 42825
refl 48137
law 48140
subst 48139 10671 1139 25994 48141
= 1 48138
spec 38962 142 38963
subst 48143 48137 48124 48144 48141
subst 48129 48137 48135 48142 48145
subst 48129 48135 48130 48136 48146
subst 48129 48130 47222 48134 48147
refl 48125
law 48149
subst 48128 48124 47222 48148 48150
* 25657 11346
spec 43400 11346 43401
* 2676 11346
* 5523 3627
* 1 3627
= 48155 48156
refl 48154
law 48158
subst 48157 2676 25657 25702 48159
= 1 48155
spec 37183 11346 43410
subst 48161 48154 48028 48162 48159
subst 48123 48154 48152 48160 48163
subst 48123 48152 48125 48153 48164
subst 48123 48125 47223 48151 48165
refl 48030
law 48167
subst 48122 48028 47223 48166 48168
subst 48034 48035 48026 48120 48169
* 549 47290
+ 48031 3769
= 48171 48172
spec 25719 47216 25720
spec 48173 47218 48174
subst 48025 48030 48026 48170 48175
subst 48025 48026 47224 48027 48176
refl 48022
law 48178
subst 48024 48016 47224 48177 48179
+ 1 48019
= 48020 48181
= 48018 1
* 51 47216
* 51 47218
+ 48184 48185
* 51 37125
* 51 47237
+ 48187 48188
= 48189 1
+ 47216 48185
+ 37125 48188
= 48192 47290
spec 56 47218 6628
refl 48191
law 48195
subst 48193 48185 47218 48194 48196
+ 1 48188
= 48189 48198
spec 56 47216 6628
refl 48186
law 48201
subst 48199 48184 47216 48200 48202
subst 48190 48191 48004 48197 48203
* 51 47290
+ 48187 55
= 48205 48206
spec 11868 47216 11869
spec 48207 47218 48208
subst 48183 48186 48004 48204 48209
refl 48017
law 48211
subst 48182 48015 48004 48210 48212
subst 48021 48022 48009 48180 48213
spec 46691 48004 46692
subst 48008 48017 48009 48214 48215
subst 48008 48009 47226 48014 48216
* 30041 46492
* 31833 46499
= 48219 46689
= 46499 1
* 1 1323
+ 64 48222
* 48223 142
+ 27814 38745
* 48225 394
= 48226 1
* 64 142
* 48222 142
+ 48228 48229
* 38745 394
+ 37382 48231
= 48232 1
+ 47216 48229
+ 37125 48231
= 48235 47290
= 48231 1
* 1323 142
* 1 48238
* 25740 394
* 5 48240
= 48241 59
= 48240 1
* 5 3825
* 17 3866
= 48245 70
spec 37171 142 37172
refl 48244
law 48248
subst 48246 3825 41590 48247 48249
spec 37197 142 37198
subst 48243 48244 47217 48250 48251
refl 48239
law 48253
subst 48242 48238 47217 48252 48254
* 38745 1
* 5 37195
= 48256 48257
spec 85 1323 33374
spec 48258 142 48259
subst 48237 48239 47218 48255 48260
refl 48234
law 48262
subst 48236 48229 47218 48261 48263
+ 1 48231
= 48232 48265
spec 33373 142 33375
refl 48230
law 48268
subst 48266 48228 47216 48267 48269
subst 48233 48234 48004 48264 48270
* 48225 1
+ 33371 48256
= 48272 48273
spec 47908 48222 47909
spec 48274 142 48275
subst 48227 48230 48004 48271 48276
= 46499 42825
= 46498 1
+ 1 42825
* 5 48280
* 17 47915
= 48282 1
* 5 42825
+ 59 48284
+ 69 43490
= 48286 1
+ 64 48284
+ 27814 43490
= 48289 27825
= 43490 1
* 64 394
spec 33373 394 33375
= 37113 25657
refl 2122
law 48295
subst 48294 59 64 11546 48296
= 1 37113
spec 84 394 33384
subst 48298 2122 48284 48299 48296
subst 48291 2122 48292 48297 48300
subst 48291 48292 48222 48293 48301
refl 48288
law 48303
subst 48290 48284 48222 48302 48304
+ 1 43490
= 48286 48306
refl 48285
law 48308
subst 48307 59 64 11546 48309
subst 48287 48288 48223 48305 48310
* 127 8
+ 163 268
= 48312 48313
all 48314
spec 74 5 6628
spec 48315 1 48316
spec 72 42825 48317
subst 48283 48285 48223 48311 48318
= 46498 70
= 1546 1
* 26102 1
= 47960 1
+ 55 2475
= 47962 1
+ 1 2475
= 47964 8
refl 48326
law 48328
subst 48327 2475 42825 47735 48329
= 47962 44338
refl 48324
law 48332
subst 48331 55 1 32390 48333
subst 48325 48326 48280 48330 48334
spec 46657 1 46658
subst 48323 48324 48280 48335 48336
= 1546 64
refl 46044
law 48339
subst 48338 593 26102 30085 48340
subst 48321 48322 48280 48337 48341
refl 46491
law 48343
subst 48320 46044 48280 48342 48344
subst 48279 48281 48223 48319 48345
subst 48278 46491 48223 48346 46961
subst 48221 48224 48004 48277 48347
refl 48218
law 48349
subst 48220 46492 48004 48348 48350
* 1 46499
= 46500 48352
refl 46493
law 48354
subst 48353 1189 30041 31942 48355
subst 48003 48218 48005 48351 48356
subst 48003 48005 47226 48217 48357
refl 46497
law 48359
subst 48002 46493 47226 48358 48360
subst 46504 47586 47235 48000 48361
subst 46504 47235 47230 47585 48362
subst 47231 46497 47230 48363 48360
* 5 34609
* 1 48365
+ 48366 47853
+ 48222 48367
+ 64 48368
* 48369 23291
* 17 34615
* 5 48371
+ 48372 37150
+ 38745 48373
+ 27814 48374
* 48375 23269
= 48376 1
+ 33368 47216
+ 48378 47259
+ 47244 37125
+ 48380 47264
= 48381 1
+ 48380 1
= 48383 47322
spec 47643 47216 47644
spec 48384 47259 48385
subst 48382 47269 47230 47320 48386
* 64 23291
* 48368 23291
+ 48388 48389
* 27814 23269
* 48374 23269
+ 48391 48392
= 48393 1
+ 48378 48389
+ 48380 48392
= 48396 48383
= 48392 1
+ 47210 47218
+ 48399 47334
+ 47246 47237
+ 48401 47339
= 48402 1
+ 48401 1
= 48404 47388
* 127 32443
* 17 48406
+ 48407 5
+ 48408 1
+ 48407 8
= 48409 48410
all 48411
spec 23 47210 6628
spec 48412 47218 48413
spec 48405 47334 48414
subst 48403 47351 47259 47386 48415
* 48222 23291
* 48367 23291
+ 48417 48418
* 38745 23269
* 48373 23269
+ 48420 48421
= 48422 1
+ 48399 48418
+ 48401 48421
= 48425 48404
= 48421 1
+ 47213 47221
+ 48428 47408
+ 47249 47240
+ 48430 47413
= 48431 1
+ 48430 1
= 48433 47455
* 394 34693
* 127 48435
* 17 48436
+ 48437 5
+ 48438 1
+ 48437 8
= 48439 48440
all 48441
spec 23 47213 6628
spec 48442 47221 48443
spec 48434 47408 48444
subst 48432 47432 47334 47453 48445
* 48366 23291
* 47853 23291
+ 48447 48448
* 48372 23269
* 37150 23269
+ 48450 48451
= 48452 1
+ 48428 48448
+ 48430 48451
= 48455 48433
= 48451 1
* 47853 142
+ 47858 48458
+ 47860 37383
= 48460 1
+ 47215 48458
+ 47251 37383
= 48463 47288
= 37383 1
* 1 48135
= 37394 59
= 37393 1
subst 48468 48130 47222 48134 48136
refl 48466
law 48470
subst 48467 48135 47222 48469 48471
spec 47888 142 47889
subst 48465 48466 47223 48472 48473
refl 48462
law 48475
subst 48464 48458 47223 48474 48476
+ 1 37383
= 48460 48478
refl 48459
law 48480
subst 48479 47858 47215 47891 48481
subst 48461 48462 47408 48477 48482
* 37150 143
+ 47860 47886
= 48484 48485
* 37152 8
* 37152 5
+ 48488 37415
= 48487 48489
all 48490
spec 74 47853 6628
spec 48491 127 48492
spec 48486 142 48493
subst 48457 48459 47408 48483 48494
refl 48454
law 48496
subst 48456 48448 47408 48495 48497
+ 1 48451
= 48452 48499
= 48450 1
* 48366 127
* 48366 142
+ 48502 48503
* 48372 142
* 48372 394
+ 48505 48506
= 48507 1
+ 47213 48503
+ 47249 48506
= 48510 47286
= 48506 1
* 48365 142
* 1 48513
* 48371 394
* 5 48515
= 48516 59
= 48515 1
* 34609 142
* 5 48519
* 34615 394
* 17 48521
= 48522 70
= 48521 1
* 394 4984
* 542 32443
= 48526 1
* 41590 542
* 34609 1
* 394 2676
= 48529 48530
spec 48061 394 48062
spec 48531 542 48532
* 3825 542
* 3866 549
= 48535 25682
refl 48534
law 48537
subst 48536 3825 41590 48247 48538
= 1 48535
* 3866 1
* 542 2475
= 48541 48542
spec 37184 142 37185
spec 48543 542 48544
subst 48540 48534 48525 48545 48538
subst 48527 48534 48528 48539 48546
subst 48527 48528 47219 48533 48547
* 394 27248
* 542 27384
= 48550 2676
refl 48549
law 48552
subst 48551 27248 4984 48068 48553
* 34615 1
* 542 3769
= 48555 48556
spec 37184 542 37185
spec 48557 142 48558
subst 48524 48549 48525 48554 48559
subst 48524 48525 47219 48548 48560
refl 48520
law 48562
subst 48523 48519 47219 48561 48563
* 48371 1
* 17 48555
= 48565 48566
spec 10884 34609 10885
spec 48567 142 48568
subst 48518 48520 47220 48564 48569
refl 48514
law 48571
subst 48517 48513 47220 48570 48572
* 48372 1
* 5 48565
= 48574 48575
spec 85 48365 33374
spec 48576 142 48577
subst 48512 48514 47221 48573 48578
refl 48509
law 48580
subst 48511 48503 47221 48579 48581
+ 1 48506
= 48507 48583
= 48505 1
* 48365 127
* 1 48586
* 48371 142
* 5 48588
= 48589 59
= 48588 1
* 34609 127
* 5 48592
* 34615 142
* 17 48594
= 48595 70
= 48594 1
* 394 37168
* 542 47874
= 48599 2676
refl 48598
law 48601
subst 48600 37168 32214 47877 48602
spec 48557 127 48558
subst 48597 48598 47676 48603 48604
subst 48597 47676 47211 47703 48605
refl 48593
law 48607
subst 48596 48592 47211 48606 48608
spec 48567 127 48568
subst 48591 48593 47212 48609 48610
refl 48587
law 48612
subst 48590 48586 47212 48611 48613
spec 48576 127 48577
subst 48585 48587 47213 48614 48615
refl 48504
law 48617
subst 48584 48502 47213 48616 48618
subst 48508 48509 48428 48582 48619
* 48372 143
+ 48505 48574
= 48621 48622
* 127 34693
* 17 48624
* 48625 8
* 48625 5
* 48625 1
+ 48627 48628
= 48626 48629
all 48630
spec 74 48366 6628
spec 48631 127 48632
spec 48623 142 48633
subst 48501 48504 48428 48620 48634
refl 48449
law 48636
subst 48500 48447 48428 48635 48637
subst 48453 48454 48429 48498 48638
* 48373 1
+ 48574 47886
= 48640 48641
+ 48625 5
* 48643 1
+ 48628 59
= 48644 48645
all 48646
spec 80 48366 6628
spec 48647 47853 48648
spec 48642 23291 48649
subst 48427 48449 48429 48639 48650
subst 48427 48429 47334 48446 48651
refl 48424
law 48653
subst 48426 48418 47334 48652 48654
+ 1 48421
= 48422 48656
= 48420 1
* 48222 127
+ 48659 48229
* 38745 142
+ 48661 48231
= 48662 1
+ 47210 48229
+ 47246 48231
= 48665 47279
refl 48664
law 48667
subst 48666 48229 47218 48261 48668
= 48662 48265
= 48661 1
* 1 47767
* 25740 142
* 5 48673
= 48674 59
= 48673 1
subst 48676 47761 47209 47766 47768
refl 48672
law 48678
subst 48675 47767 47209 48677 48679
spec 48258 127 48259
subst 48671 48672 47210 48680 48681
refl 48660
law 48683
subst 48670 48659 47210 48682 48684
subst 48663 48664 48399 48669 48685
* 38745 143
+ 48661 48256
= 48687 48688
* 38752 8
* 38752 5
* 38752 1
+ 48691 48692
= 48690 48693
all 48694
spec 74 48222 6628
spec 48695 127 48696
spec 48689 142 48697
subst 48658 48660 48399 48686 48698
refl 48419
law 48700
subst 48657 48417 48399 48699 48701
subst 48423 48424 48400 48655 48702
* 48374 1
+ 48256 48640
= 48704 48705
+ 38752 5
* 48707 1
+ 48692 59
= 48708 48709
all 48710
spec 80 48222 6628
spec 48711 48367 48712
spec 48706 23291 48713
subst 48398 48419 48400 48703 48714
subst 48398 48400 47259 48416 48715
refl 48395
law 48717
subst 48397 48389 47259 48716 48718
+ 1 48392
= 48393 48720
= 48391 1
+ 33220 48228
+ 33360 37382
= 48724 1
+ 33368 48228
+ 47244 37382
= 48727 47272
refl 48726
law 48729
subst 48728 48228 47216 48267 48730
+ 1 37382
= 48724 48732
refl 48723
law 48734
subst 48733 33220 33368 33376 48735
subst 48725 48726 48378 48731 48736
* 27814 143
+ 33360 33371
= 48738 48739
* 3637 8
+ 36773 36756
= 48741 48742
all 48743
spec 74 64 6628
spec 48744 127 48745
spec 48740 142 48746
subst 48722 48723 48378 48737 48747
refl 48390
law 48749
subst 48721 48388 48378 48748 48750
subst 48394 48395 48379 48719 48751
* 48375 1
+ 33371 48704
= 48753 48754
spec 47908 48368 47909
spec 48755 23291 48756
subst 48377 48390 48379 48752 48757
subst 48377 48379 47230 48387 48758
* 48369 2293
* 48375 3081
= 48761 48753
refl 48760
law 48763
subst 48762 2293 23291 23392 48764
* 1 3081
= 46489 48766
= 46488 1
* 47915 48280
* 37445 47915
= 48770 1
+ 48223 48367
+ 48225 1
+ 38745 1
+ 27814 48774
= 48773 48775
+ 47904 1
+ 3637 8
= 48777 48778
all 48779
spec 23 64 6628
spec 48780 48222 48781
spec 48776 48367 48782
* 1139 48280
+ 48281 48784
* 25756 47915
+ 48282 48786
= 48787 1
+ 48223 48784
+ 48225 48786
= 48790 48773
= 48786 1
+ 47853 48366
+ 37150 1
+ 1 37150
= 48794 48795
spec 15 47853 6628
spec 48796 48366 48797
* 1139 42825
+ 47726 48799
* 25756 1139
+ 37450 48801
= 48802 1
+ 47853 48799
+ 37150 48801
= 48805 48794
= 48801 1
* 5 48089
* 5 34615
* 17 48809
= 48810 1
* 64 34609
spec 33373 34609 33375
* 59 34609
* 69 34615
* 1 34615
= 48815 48816
refl 48814
law 48818
subst 48817 59 64 11546 48819
= 1 48815
spec 84 34609 33384
subst 48821 48814 48808 48822 48819
subst 48811 48814 48812 48820 48823
subst 48811 48812 48366 48813 48824
* 542 42825
* 5 48826
* 549 1139
* 17 48828
= 48829 70
= 48828 1
* 1 3866
* 5 5237
= 48833 59
refl 48832
law 48835
subst 48834 3866 34609 34669 48836
* 25657 394
spec 43400 394 43401
* 2676 394
* 5523 542
= 48841 25657
refl 48840
law 48843
subst 48842 2676 25657 25702 48844
= 1 48841
spec 37183 394 43410
subst 48846 48840 48826 48847 48844
subst 48831 48840 48838 48845 48848
subst 48831 48838 48832 48839 48849
subst 48831 48832 48089 48837 48850
refl 48827
law 48852
subst 48830 48826 48089 48851 48853
spec 38949 42825 38950
subst 48807 48827 48808 48854 48855
subst 48807 48808 48366 48825 48856
refl 48804
law 48858
subst 48806 48799 48366 48857 48859
+ 1 48801
= 48802 48861
refl 48800
law 48863
subst 48862 47726 47853 47942 48864
subst 48803 48804 48793 48860 48865
* 25756 8
+ 37450 38947
= 48867 48868
* 10866 8
+ 10869 37406
= 48870 48871
all 48872
spec 74 1139 6628
spec 48873 1 48874
spec 48869 42825 48875
subst 48792 48800 48793 48866 48876
subst 48792 48793 48367 48798 48877
refl 48789
law 48879
subst 48791 48784 48367 48878 48880
+ 1 48786
= 48787 48882
refl 48785
law 48884
subst 48883 48281 48223 48319 48885
subst 48788 48789 48772 48881 48886
spec 47954 48280 47955
subst 48771 48785 48772 48887 48888
subst 48771 48772 48369 48783 48889
* 47915 46044
* 37445 1546
= 48892 47952
refl 48891
law 48894
subst 48893 46044 48280 48342 48895
* 1 1546
= 46488 48897
refl 46045
law 48899
subst 48898 1546 47915 47981 48900
subst 48768 48891 48769 48896 48901
subst 48768 48769 48369 48890 48902
refl 46046
law 48904
subst 48767 46045 48369 48903 48905
subst 46490 48760 48370 48765 48906
subst 46490 48370 47230 48759 48907
subst 46490 47230 46497 48364 48908
subst 46490 46497 34904 47208 48909
mp 46047 46487 48910
mp 46043 6628 48911
intro 48912
gen 48913
mp 18506 18507 48914
intro 48915
dne 48916
mp 46012 6628 48917
intro 48918
gen 48919
mp 18506 18507 48920
intro 48921
dne 48922
mp 45981 6628 48923
intro 48924
gen 48925
mp 18506 18507 48926
intro 48927
dne 48928
intro 48929
intro 48930
intro 48931
gen 48932
gen 48933
gen 48934
gen 48935
gen 48936
mp 3119 45956 48937
intro 48938
mp 2813 6628 42910
= 184 17
imp 48941 89
all 48942
imp 48943 89
spec 196 5 6628
imp 123 14792
imp 6280 48946
all 48947
spec 140 6 6628
spec 48948 1 48949
spec 8091 5 48950
mp 201 48951 6628
mp 219 48952 6628
mp 48944 48945 48953
intro 48954
dne 48955
intro 48956
mp 2865 48940 48957
intro 48958
intro 48959
gen 48960
gen 48961
mp 2871 48939 48962
intro 48963
imp 541 1260
all 48965
all 48966
= 592 6451
imp 48968 89
all 48969
imp 48970 89
+ 6456 142
= 17 48972
imp 48973 89
all 48974
imp 48975 89
imp 48976 89
imp 48971 48977
imp 48978 89
imp 48979 89
imp 48967 48980
imp 48981 89
imp 48982 89
imp 1134 48983
imp 48984 89
imp 48985 89
all 48986
imp 48987 89
imp 48988 89
all 48989
imp 48990 89
subst 48991 5 0 35540 6628
mp 10273 10341 48992
subst 847 1 51 48993 6731
spec 97 127 6628
subst 398 51 1 48994 48995
mp 527 6628 48996
intro 48997
spec 6975 1 6628
imp 2507 3763
imp 49000 89
imp 49001 89
all 49002
imp 49003 89
imp 3724 2561
imp 1611 49005
imp 49006 89
imp 49004 49007
imp 49008 89
imp 49009 89
imp 3731 49010
imp 49011 89
imp 49012 89
imp 4462 49013
imp 49014 89
imp 2781 2709
imp 49015 49016
imp 4573 32710
imp 49018 89
imp 49019 89
all 49020
imp 49021 89
imp 12695 11364
imp 2674 49023
imp 49024 89
imp 49022 49025
imp 49026 89
imp 49027 89
imp 29066 49028
imp 49029 89
imp 49030 89
imp 4558 49031
imp 49032 89
imp 2507 3926
imp 49033 49034
all 49035
= 2549 720
imp 49037 89
imp 3800 49038
imp 49039 89
imp 49040 89
all 49041
imp 49042 89
imp 10619 3774
imp 3711 49044
imp 49045 89
imp 49043 49046
imp 49047 89
imp 49048 89
imp 15167 49049
imp 49050 89
imp 49051 89
imp 3786 49052
imp 49053 89
imp 2708 12688
imp 49054 49055
all 49056
all 49057
imp 5971 2551
imp 49059 89
imp 49060 89
all 49061
imp 49062 89
imp 2406 32720
imp 5854 49064
imp 49065 89
imp 49063 49066
imp 49067 89
imp 49068 89
imp 2534 49069
imp 49070 89
imp 49071 89
imp 5957 49072
imp 49073 89
imp 3961 2351
imp 49074 49075
all 49076
all 49077
all 49078
spec 2578 127 6628
spec 49079 142 49080
spec 49058 17 49081
spec 49036 1 49082
spec 49017 5 49083
mp 2797 49084 6628
mp 1455 49085 6628
mp 524 48999 49086
intro 49087
mp 6977 6628 49088
intro 49089
gen 49090
mp 2799 35668 49091
intro 49092
dne 49093
mp 527 6628 49094
intro 49095
mp 2802 48998 49096
intro 49097
dne 49098
intro 49099
intro 49100
gen 49101
gen 49102
gen 49103
gen 49104
mp 2812 48964 49105
intro 49106
imp 14223 259
all 49108
imp 49109 446
spec 2755 5 6628
spec 49110 1 49111
imp 4444 207
spec 49113 1 6628
mp 2427 49114 6628
mp 206 49115 7933
intro 49116
mp 7341 7932 49117
intro 49118
gen 49119
mp 2753 49112 49120
intro 49121
gen 49122
gen 49123
mp 2761 49107 49124
intro 49125
spec 14226 1 14227
imp 4444 259
spec 49128 1 6628
mp 2427 49129 6628
mp 259 34831 49130
imp 4444 206
imp 6482 89
imp 12074 206
all 49134
imp 6386 49135
spec 2750 17 6628
spec 49136 5 49137
mp 49133 49138 6628
spec 49132 1 49139
mp 2427 49140 6628
subst 847 1 0 49141 6731
mp 7340 49131 49142
mp 89 6628 49143
intro 49144
gen 49145
mp 2429 49127 49146
intro 49147
dne 49148
intro 49149
dne 49150
intro 49151
gen 49152
gen 49153
mp 2756 49126 49154
intro 49155
mp 2426 6628 36041
intro 49157
dne 49158
mp 2423 49159 6628
mp 206 6628 49160
intro 49161
imp 4439 206
imp 4113 206
all 49164
imp 2407 49165
spec 2745 5 6628
spec 49166 17 49167
mp 49133 49168 6628
spec 49163 1 49169
mp 2421 49170 36865
mp 206 6628 49171
intro 49172
mp 2423 49162 49173
intro 49174
dne 49175
intro 49176
gen 49177
intro 49178
gen 49179
gen 49180
mp 2751 49156 49181
intro 49182
imp 2347 2598
imp 2349 2598
= 1291 127
imp 49186 89
imp 10320 49187
imp 49188 89
imp 49189 89
all 49190
imp 49191 89
imp 3441 89
imp 2362 49193
imp 2361 49194
imp 49195 89
imp 49192 49196
imp 49197 89
imp 49198 89
imp 49185 49199
imp 49200 89
imp 49201 89
imp 49184 49202
imp 49203 89
imp 2532 2598
imp 2393 2598
imp 11284 2396
imp 49207 89
imp 49208 89
all 49209
imp 49210 89
imp 49211 4390
imp 49212 89
imp 49213 89
imp 49206 49214
imp 49215 89
imp 49216 89
imp 49205 49217
imp 49218 89
imp 49219 2349
imp 2572 49220
imp 5020 42466
imp 35746 49222
all 49223
all 49224
all 44709
all 49226
imp 14382 2665
imp 49228 89
imp 49229 89
all 49230
imp 49231 89
imp 2675 32769
imp 12029 49233
imp 49234 89
imp 49232 49235
imp 49236 89
imp 49237 89
imp 2633 49238
imp 49239 89
imp 49240 89
imp 15273 49241
imp 49242 89
imp 12041 2732
imp 49243 49244
all 49245
all 49246
all 49247
all 49248
spec 2739 127 6628
spec 49249 17 49250
spec 49227 5 49251
spec 49225 1 49252
spec 2735 0 49253
spec 49221 17 49254
mp 2379 49255 6628
mp 49184 6628 42910
mp 49185 6628 42910
= 37509 17
imp 49259 89
imp 9318 49260
imp 49261 89
spec 49190 51 6628
mp 9318 6628 9420
mp 49259 49264 37522
intro 49265
mp 49262 49263 49266
intro 49267
mp 49192 6628 49268
mp 49195 49269 44641
intro 49270
mp 49198 49258 49271
intro 49272
mp 49201 49257 49273
intro 49274
mp 49204 49256 49275
mp 983 6628 49276
intro 49277
gen 49278
mp 2381 6628 49279
intro 49280
dne 49281
intro 49282
gen 49283
intro 49284
gen 49285
gen 49286
mp 2746 49183 49287
intro 49288
imp 2631 89
imp 8397 10054
imp 13135 49291
spec 229 127 6628
spec 49292 5 49293
imp 2663 3617
all 49295
imp 49296 2513
imp 2513 49296
imp 49298 89
imp 49297 49299
imp 2708 2709
all 49301
imp 3800 3926
all 49303
imp 5156 3994
all 49305
imp 49306 10180
imp 10180 49306
imp 49308 89
imp 49307 49309
imp 49310 89
imp 3810 49311
imp 49304 49312
imp 3724 49313
imp 3711 49314
imp 5845 12688
all 49316
imp 33431 3715
all 49318
imp 49319 13822
imp 13822 49319
imp 49321 89
imp 49320 49322
imp 49323 89
imp 5860 49324
imp 49317 49325
imp 12695 49326
imp 5854 49327
all 49328
imp 30201 527
all 49330
imp 49331 13511
imp 13511 49331
imp 49333 89
imp 49332 49334
imp 49335 89
imp 12030 49336
imp 14368 49337
imp 2362 49338
imp 12029 49339
all 49340
all 49341
imp 12356 2351
all 49343
imp 12549 527
all 49345
imp 49346 2513
imp 2513 49346
imp 49348 89
imp 49347 49349
imp 49350 89
imp 12559 49351
imp 49344 49352
imp 2362 49353
imp 5624 49354
all 49355
all 49356
all 49357
spec 2526 394 6628
spec 49358 127 49359
spec 49342 142 49360
spec 49329 5 49361
spec 49315 1 49362
imp 13515 89
imp 49364 27163
spec 589 394 6628
spec 49365 51 49366
mp 49290 49367 6628
mp 2674 49363 49368
mp 2675 49369 6628
imp 3943 49304
imp 32255 49317
all 49372
imp 9000 2352
imp 49374 89
imp 49375 89
all 49376
imp 49377 89
imp 2362 12030
imp 12029 49379
imp 49380 89
imp 49378 49381
imp 49382 89
imp 49383 89
imp 2350 49384
imp 49385 89
imp 49386 89
imp 12020 49387
imp 49388 89
imp 49389 14368
all 49390
all 49391
spec 2584 394 6628
spec 49392 142 49393
spec 49373 5 49394
spec 49371 1 49395
mp 2731 49396 6628
mp 49302 49370 49397
imp 3943 3934
imp 32255 32246
all 49400
imp 49389 49380
all 49402
all 49403
spec 2589 394 6628
spec 49404 142 49405
spec 49401 5 49406
spec 49399 1 49407
mp 2731 49408 6628
mp 2674 49409 49368
mp 2675 49410 6628
mp 2720 49398 49411
mp 49297 6628 6628
intro 49413
intro 49414
mp 49300 49412 49415
intro 49416
dne 49417
imp 44682 49306
imp 5845 3715
all 49420
imp 32255 49421
all 49422
imp 9000 527
all 49424
imp 49389 49425
all 49426
all 49427
spec 2596 394 6628
spec 49428 142 49429
spec 49423 127 49430
spec 49419 17 49431
mp 2692 49432 6628
mp 49296 49418 49433
mp 2513 49294 49434
imp 2708 3617
all 49436
imp 49437 6285
imp 6285 49437
imp 49439 89
imp 49438 49440
imp 2663 2664
all 49442
imp 5156 3926
all 49444
imp 3800 3994
all 49446
imp 49447 8267
imp 8267 49447
imp 49449 89
imp 49448 49450
imp 49451 89
imp 3810 49452
imp 49445 49453
imp 3724 49454
imp 3711 49455
imp 32442 3715
all 49457
imp 49458 2513
imp 2513 49458
imp 49460 89
imp 49459 49461
imp 49462 89
imp 5860 49463
imp 49317 49464
imp 12695 49465
imp 5854 49466
all 49467
imp 28374 527
all 49469
imp 49470 44147
imp 44147 49470
imp 49472 89
imp 49471 49473
imp 49474 89
imp 12030 49475
imp 14368 49476
imp 2362 49477
imp 12029 49478
all 49479
all 49480
spec 49358 5 49359
spec 49481 142 49482
spec 49468 127 49483
spec 49456 17 49484
mp 2674 49485 49368
mp 2675 49486 6628
imp 44682 49445
spec 49373 127 49394
spec 49488 17 49489
mp 2692 49490 6628
mp 49443 49487 49491
imp 44682 3934
spec 49401 127 49406
spec 49493 17 49494
mp 2692 49495 6628
mp 2674 49496 49368
mp 2675 49497 6628
mp 2681 49492 49498
mp 49438 6628 6628
intro 49500
intro 49501
mp 49441 49499 49502
intro 49503
dne 49504
imp 3943 49447
spec 49423 5 49430
spec 49506 1 49507
mp 2731 49508 6628
mp 49437 49505 49509
mp 6285 49435 49510
mp 2732 6628 49511
intro 49512
imp 2708 2601
imp 49514 89
imp 49515 89
all 49516
imp 49517 89
imp 2607 2720
imp 2674 49519
imp 49520 89
imp 49518 49521
imp 49522 89
imp 49523 89
imp 2599 49524
imp 49525 89
imp 49526 89
imp 2693 49527
imp 49528 89
imp 2598 2349
imp 3800 2601
imp 49531 89
imp 49532 89
all 49533
imp 49534 89
imp 2607 3810
imp 3711 49536
imp 49537 89
imp 49535 49538
imp 49539 89
imp 49540 89
imp 49530 49541
imp 49542 89
imp 49543 89
imp 3786 49544
imp 49545 89
imp 49546 2349
imp 5845 2601
imp 49548 89
imp 49549 89
all 49550
imp 49551 89
imp 2607 5860
imp 5854 49553
imp 49554 89
imp 49552 49555
imp 49556 89
imp 49557 89
imp 2599 49558
imp 49559 89
imp 49560 89
imp 5831 49561
imp 49562 89
imp 49563 983
all 49564
spec 2621 394 6628
spec 49565 5 49566
spec 49547 1 49567
imp 206 2349
= 2549 5
imp 49570 89
imp 3800 49571
imp 49572 89
imp 49573 89
all 49574
imp 49575 89
imp 207 3774
imp 3711 49577
imp 49578 89
imp 49576 49579
imp 49580 89
imp 49581 89
imp 49569 49582
imp 49583 89
imp 49584 89
imp 3786 49585
imp 49586 89
subst 49587 142 0 6628 6628
mp 49529 49568 49588
subst 1043 5 0 49589 7589
imp 2598 2393
imp 41758 89
imp 2663 49592
imp 49593 89
imp 49594 89
all 49595
imp 49596 89
imp 2607 2681
imp 2674 49598
imp 49599 89
imp 49597 49600
imp 49601 89
imp 49602 89
imp 49591 49603
imp 49604 89
imp 49605 89
imp 2632 49606
imp 49607 89
imp 2598 1789
imp 5156 2601
imp 49610 89
imp 49611 89
all 49612
imp 49613 89
imp 49614 49538
imp 49615 89
imp 49616 89
imp 49609 49617
imp 49618 89
imp 49619 89
imp 5142 49620
imp 49621 89
imp 49622 1789
spec 49565 127 49566
spec 49623 17 49624
imp 206 1789
= 4889 5
imp 49627 89
imp 5156 49628
imp 49629 89
imp 49630 89
all 49631
imp 49632 89
imp 207 33123
imp 3711 49634
imp 49635 89
imp 49633 49636
imp 49637 89
imp 49638 89
imp 49626 49639
imp 49640 89
imp 49641 89
imp 5142 49642
imp 49643 89
subst 49644 142 0 6628 6628
mp 49608 49625 49645
subst 10054 0 5 49590 49646
mp 2732 6628 49647
intro 49648
mp 2675 49513 49649
intro 49650
dne 49651
mp 2732 6628 49652
intro 49653
imp 3943 3786
imp 32255 5831
all 49656
imp 49389 12020
all 49658
all 49659
spec 2626 394 6628
spec 49660 142 49661
spec 49657 5 49662
spec 49655 1 49663
mp 2731 49664 6628
mp 2631 49665 6628
subst 1043 5 0 49666 7589
imp 44682 5142
spec 49657 127 49662
spec 49668 17 49669
mp 2692 49670 6628
mp 2631 49671 6628
subst 10054 0 5 49667 49672
mp 2732 6628 49673
intro 49674
mp 49290 49654 49675
intro 49676
dne 49677
intro 49678
intro 49679
gen 49680
gen 49681
gen 49682
gen 49683
gen 49684
gen 49685
mp 2740 49289 49686
intro 49687
mp 2347 6628 6628
intro 49689
mp 2370 6628 6628
intro 49691
intro 49692
mp 2372 6628 49693
intro 49694
dne 49695
mp 2370 49690 49696
intro 49697
mp 2357 6628 6628
intro 49699
intro 49700
mp 2372 6628 49701
intro 49702
dne 49703
mp 2357 49698 49704
intro 49705
mp 2373 6628 6628
intro 49707
intro 49708
mp 2375 6628 49709
intro 49710
dne 49711
mp 2373 49706 49712
intro 49713
mp 2350 6628 6628
intro 49715
intro 49716
mp 2375 6628 49717
intro 49718
dne 49719
mp 2350 49714 49720
intro 49721
mp 2376 6628 6628
intro 49723
intro 49724
mp 2378 6628 49725
intro 49726
dne 49727
mp 2376 49722 49728
intro 49729
mp 2348 6628 6628
intro 49731
intro 49732
mp 2378 6628 49733
intro 49734
dne 49735
mp 2348 49730 49736
intro 49737
mp 2379 49738 6628
intro 49739
intro 49740
gen 49741
gen 49742
gen 49743
gen 49744
mp 2627 49688 49745
intro 49746
mp 2598 6628 7349
intro 49748
mp 2609 6628 6628
intro 49750
intro 49751
mp 2611 6628 49752
intro 49753
dne 49754
mp 2609 49749 49755
intro 49756
mp 2606 6628 6628
intro 49758
intro 49759
mp 2611 6628 49760
intro 49761
dne 49762
mp 2606 49757 49763
intro 49764
mp 2612 6628 6628
intro 49766
intro 49767
mp 2614 6628 49768
intro 49769
dne 49770
mp 2612 49765 49771
intro 49772
mp 2599 6628 6628
intro 49774
intro 49775
mp 2614 6628 49776
intro 49777
dne 49778
mp 2599 49773 49779
intro 49780
mp 2615 6628 6628
intro 49782
intro 49783
mp 2617 6628 49784
intro 49785
dne 49786
mp 2615 49781 49787
intro 49788
mp 2392 6628 6628
intro 49790
intro 49791
mp 2617 6628 49792
intro 49793
dne 49794
mp 2392 49789 49795
intro 49796
mp 2618 49797 6628
intro 49798
gen 49799
gen 49800
gen 49801
mp 2622 49747 49802
intro 49803
spec 525 5 6628
imp 2548 2550
imp 2692 49806
imp 5156 3763
imp 49808 89
imp 49809 89
all 49810
imp 49811 89
imp 49812 3777
imp 49813 89
imp 49814 89
imp 33397 49815
imp 49816 89
imp 49817 89
imp 5142 49818
imp 49819 89
imp 2663 2709
imp 49820 49821
all 49822
imp 3961 3926
imp 32731 49824
all 49825
all 49826
imp 12476 2551
imp 49828 89
imp 49829 89
all 49830
imp 49831 89
= 9219 17
imp 49833 89
all 49834
imp 49835 89
imp 49836 89
imp 2406 49837
imp 12029 49838
imp 49839 89
imp 49832 49840
imp 49841 89
imp 49842 89
imp 2534 49843
imp 49844 89
imp 49845 89
imp 12465 49846
imp 49847 89
imp 49848 14352
all 49849
all 49850
all 49851
spec 2578 142 6628
spec 49852 127 49853
spec 49827 17 49854
spec 49823 5 49855
spec 49807 1 49856
mp 2572 49857 6628
mp 1586 49858 6628
mp 2351 49805 49859
intro 49860
intro 49861
gen 49862
intro 49863
gen 49864
gen 49865
gen 49866
gen 49867
mp 2597 49804 49868
intro 49869
mp 2362 9399 6628
intro 49871
mp 2370 49872 49696
intro 49873
mp 2357 49874 49704
intro 49875
mp 2373 49876 49712
intro 49877
mp 2350 49878 49720
intro 49879
mp 2376 49880 49728
intro 49881
mp 2348 49882 49736
intro 49883
mp 2379 49884 6628
intro 49885
intro 49886
intro 49887
gen 49888
gen 49889
gen 49890
gen 49891
mp 2590 49870 49892
intro 49893
intro 49859
gen 49895
intro 49896
gen 49897
gen 49898
gen 49899
gen 49900
mp 2585 49894 49901
intro 49902
= 27814 142
imp 2537 1561
imp 49905 89
imp 49906 89
imp 1134 49907
imp 49908 89
imp 49909 89
all 49910
imp 49911 89
imp 49912 89
all 49913
imp 49914 89
imp 2652 2307
imp 49916 89
imp 49917 89
imp 1134 49918
imp 49919 89
imp 49920 89
all 49921
imp 49922 89
imp 49923 89
all 49924
imp 49925 89
imp 2663 119
imp 49926 49927
imp 5145 1992
imp 49929 89
imp 49930 89
imp 1134 49931
imp 49932 89
imp 49933 89
all 49934
imp 49935 89
imp 49936 89
all 49937
imp 49938 89
imp 5156 119
imp 49939 49940
all 49941
imp 5834 1444
imp 49943 89
imp 49944 89
imp 1134 49945
imp 49946 89
imp 49947 89
all 49948
imp 49949 89
imp 49950 89
all 49951
imp 49952 89
imp 5845 119
imp 49953 49954
all 49955
all 49956
spec 1460 394 6628
spec 49957 127 49958
spec 49942 1 49959
spec 49928 5 49960
mp 2548 49961 6628
mp 49915 49962 6628
subst 2664 1 5 49963 6628
intro 49964
mp 2550 6628 6628
intro 49966
intro 49967
mp 2552 6628 49968
intro 49969
dne 49970
mp 2550 49965 49971
intro 49972
mp 2548 6628 6628
intro 49974
intro 49975
mp 2552 6628 49976
intro 49977
dne 49978
mp 2548 49973 49979
intro 49980
mp 2553 49981 6628
mp 49904 6628 49982
intro 49983
gen 49984
mp 2555 6628 49985
intro 49986
dne 49987
intro 49988
mp 2563 6628 6628
intro 49990
intro 49991
mp 2565 6628 49992
intro 49993
dne 49994
mp 2563 49989 49995
intro 49996
mp 2556 6628 6628
intro 49998
intro 49999
mp 2565 6628 50000
intro 50001
dne 50002
mp 2556 49997 50003
intro 50004
mp 2566 6628 6628
intro 50006
intro 50007
mp 2568 6628 50008
intro 50009
dne 50010
mp 2566 50005 50011
intro 50012
mp 2534 6628 6628
intro 50014
intro 50015
mp 2568 6628 50016
intro 50017
dne 50018
mp 2534 50013 50019
intro 50020
mp 2569 6628 6628
intro 50022
intro 50023
mp 2571 6628 50024
intro 50025
dne 50026
mp 2569 50021 50027
intro 50028
mp 2533 6628 6628
intro 50030
intro 50031
mp 2571 6628 50032
intro 50033
dne 50034
mp 2533 50029 50035
intro 50036
mp 2572 50037 6628
intro 50038
intro 50039
gen 50040
gen 50041
gen 50042
gen 50043
gen 50044
mp 2579 49903 50045
intro 50046
imp 2472 89
all 50048
spec 8482 5 8483
= 38947 394
imp 50051 89
all 50052
imp 50053 89
= 38947 3637
imp 50055 89
all 50056
imp 50057 89
= 37406 163
imp 50059 89
all 50060
imp 50061 89
imp 50062 5859
imp 2362 50063
= 10661 3415
imp 50065 89
all 50066
imp 50067 89
imp 50068 792
imp 2406 50069
all 50070
spec 2441 5 6628
spec 50071 542 50072
spec 50064 17 50073
subst 41757 27814 142 6628 41762
subst 10474 27814 0 41760 50075
mp 1789 6628 50076
intro 50077
mp 984 50074 50078
= 37406 5
imp 50080 89
all 50081
imp 50082 89
subst 50083 142 27814 50075 6628
mp 50058 50079 50084
mp 35734 6628 50085
intro 50086
= 38947 5
imp 50088 89
all 50089
imp 50090 89
= 37406 17
imp 50092 89
all 50093
imp 50094 89
imp 792 50083
imp 50095 50096
= 10921 17
imp 50098 89
all 50099
imp 50100 89
= 10921 5
imp 50102 89
all 50103
imp 50104 89
imp 792 50105
imp 50101 50106
all 50107
spec 800 1139 6628
spec 50108 1 50109
spec 50097 142 50110
imp 10383 2649
all 50112
all 50113
s 10870
+ 50115 1
= 50116 10389
imp 50117 89
all 50118
imp 50119 89
+ 10394 10870
= 17 50121
imp 50122 89
all 50123
imp 50124 89
imp 50125 89
imp 50120 50126
imp 50127 89
imp 50128 89
imp 50114 50129
imp 50130 89
imp 50131 89
imp 1134 50132
imp 50133 89
imp 50134 89
all 50135
imp 50136 89
imp 50137 89
all 50138
imp 50139 89
imp 9655 3747
all 50141
all 50142
* 394 1797
s 50144
+ 50145 1
= 50146 9661
imp 50147 89
all 50148
imp 50149 89
+ 9666 50144
= 17 50151
imp 50152 89
all 50153
imp 50154 89
imp 50155 89
imp 50150 50156
imp 50157 89
imp 50158 89
imp 50143 50159
imp 50160 89
imp 50161 89
imp 1134 50162
imp 50163 89
imp 50164 89
all 50165
imp 50166 89
imp 50167 89
all 50168
imp 50169 89
imp 10172 50083
imp 50170 50171
imp 12097 50172
imp 4608 5567
all 50174
all 50175
= 592 4614
imp 50177 89
all 50178
imp 50179 89
+ 4619 142
= 17 50181
imp 50182 89
all 50183
imp 50184 89
imp 50185 89
imp 50180 50186
imp 50187 89
imp 50188 89
imp 50176 50189
imp 50190 89
imp 50191 89
imp 1134 50192
imp 50193 89
imp 50194 89
all 50195
imp 50196 89
imp 50197 89
all 50198
imp 50199 89
imp 10562 792
imp 50200 50201
imp 12258 50202
all 50203
imp 3134 8972
all 50205
all 50206
imp 50207 3154
imp 50208 89
imp 50209 89
imp 1134 50210
imp 50211 89
imp 50212 89
all 50213
imp 50214 89
imp 50215 89
all 50216
imp 50217 89
imp 50218 9001
imp 8583 50219
all 50220
all 50221
imp 12356 792
imp 11046 50223
imp 147 50224
all 50225
all 50226
all 50227
spec 1593 542 6628
spec 50228 313 50229
spec 50222 394 50230
spec 50204 1139 50231
spec 50173 1 50232
= 1791 142
imp 50234 89
all 50235
imp 50236 89
imp 50237 89
spec 49365 127 49366
mp 50238 50239 6628
mp 12147 50233 50240
imp 5274 1561
imp 50242 89
imp 50243 89
imp 1134 50244
imp 50245 89
imp 50246 89
all 50247
imp 50248 89
imp 50249 89
all 50250
imp 50251 89
= 9078 9661
imp 50253 89
all 50254
imp 50255 89
+ 9666 9076
= 17 50257
imp 50258 89
all 50259
imp 50260 89
imp 50261 89
imp 50256 50262
imp 50263 89
imp 50264 89
imp 50143 50265
imp 50266 89
imp 50267 89
imp 1134 50268
imp 50269 89
imp 50270 89
all 50271
imp 50272 89
imp 50273 89
all 50274
imp 50275 89
imp 3761 50276
* 127 1933
s 50278
+ 50279 1
= 50280 1215
imp 50281 89
all 50282
imp 50283 89
+ 1220 50278
= 17 50285
imp 50286 89
all 50287
imp 50288 89
imp 50289 89
imp 50284 50290
imp 50291 89
imp 50292 89
imp 10971 50293
imp 50294 89
imp 50295 89
imp 1134 50296
imp 50297 89
imp 50298 89
all 50299
imp 50300 89
imp 50301 89
all 50302
imp 50303 89
imp 10093 50304
all 50305
spec 1425 542 6628
spec 50306 127 50307
spec 50277 5 50308
mp 50252 50309 6628
mp 50140 50241 50310
mp 4573 50311 6628
mp 50091 50111 50312
spec 14340 1 6628
mp 4573 50314 6628
mp 398 50313 50315
mp 50054 50087 50316
intro 50317
imp 3761 2664
spec 50319 5 6628
mp 50252 50320 6628
mp 49904 50318 50321
mp 89 6628 50322
intro 50323
gen 50324
mp 10484 10489 50325
intro 50326
dne 50327
mp 89 6628 50328
intro 50329
gen 50330
mp 50049 50050 50331
intro 50332
dne 50333
intro 50334
dne 50335
intro 50336
mp 2514 6628 50337
imp 5285 89
all 50339
spec 10487 17 10488
imp 792 2367
imp 11553 50342
all 50343
spec 800 5 6628
spec 50344 1 50345
spec 798 142 50346
= 3725 394
imp 50348 89
all 50349
imp 50350 89
imp 3761 796
imp 7025 50352
imp 50351 50353
= 5826 542
imp 50355 89
all 50356
imp 50357 89
imp 5570 2932
imp 50359 89
imp 50360 89
imp 1134 50361
imp 50362 89
imp 50363 89
all 50364
imp 50365 89
imp 50366 89
all 50367
imp 50368 89
imp 12221 792
imp 50369 50370
imp 50358 50371
all 50372
= 12015 127
imp 50374 89
all 50375
imp 50376 89
imp 15576 9001
imp 50377 50378
all 50379
all 50380
spec 50228 394 50229
spec 50381 127 50382
spec 50373 5 50383
spec 50354 1 50384
mp 50237 50385 6628
mp 6701 50386 6628
mp 5285 50387 6628
mp 792 50347 50388
spec 396 17 6628
spec 50319 1 6628
mp 5285 50391 6628
mp 2550 50390 50392
intro 50393
mp 398 50389 50394
mp 6977 6628 50395
intro 50396
gen 50397
mp 50340 50341 50398
intro 50399
dne 50400
intro 50401
gen 50402
intro 50403
mp 2515 50338 50404
intro 50405
intro 50406
intro 50407
intro 50408
intro 50409
gen 50410
gen 50411
gen 50412
gen 50413
gen 50414
mp 2527 50047 50415
intro 50416
spec 213 127 6628
mp 2406 50418 6628
* 161 394
= 50420 1
* 3825 17
= 50422 1
= 2475 42825
spec 66 142 6628
spec 50424 17 50425
subst 50423 161 3632 50426 6628
= 1 50422
* 41590 17
= 50429 1
* 142 3627
= 50431 1
* 5467 142
spec 10880 142 10886
= 50420 42825
refl 41811
law 50436
subst 50435 163 5467 10893 50437
= 1 50420
spec 10899 142 10905
subst 50439 41811 41802 50440 50437
subst 50432 41811 50433 50438 50441
subst 50432 50433 40926 50434 50442
* 142 26957
= 50444 2363
spec 50424 5 50425
refl 41822
law 50447
subst 50445 3415 11346 50446 50448
* 41590 1
* 142 2475
= 50450 50451
spec 10903 142 10904
spec 50452 5 50453
subst 50430 41822 41802 50449 50454
subst 50430 41802 40926 50443 50455
= 50422 2549
spec 50424 127 50425
refl 41787
law 50459
subst 50457 3509 32391 50458 50460
subst 50423 41799 40926 50456 50461
subst 50428 41787 40926 50462 50460
subst 50421 50433 40926 50434 50438
subst 50421 40926 41787 50463 50464
subst 50421 41787 3632 50427 50465
subst 10662 142 208 6628 50466
mp 10647 10660 50467
mp 10645 6628 50468
intro 50469
gen 50470
mp 15647 50419 50471
intro 50472
dne 50473
mp 789 10614 50474
intro 50475
mp 272 6628 50476
intro 50477
gen 50478
mp 2436 6628 50479
intro 50480
dne 50481
intro 50482
intro 50483
gen 50484
gen 50485
gen 50486
mp 2442 50417 50487
intro 50488
imp 4303 2598
imp 10273 2352
imp 50491 89
imp 50492 89
all 50493
imp 50494 89
imp 2362 2741
imp 863 50496
imp 50497 89
imp 50495 50498
imp 50499 89
imp 50500 89
imp 49185 50501
imp 50502 89
imp 50503 89
imp 50490 50504
imp 50505 89
imp 50506 89
all 50507
imp 50508 89
imp 853 50509
imp 854 2598
imp 50511 89
imp 50510 50512
imp 50513 89
spec 2428 0 6628
dne 11246
intro 50516
mp 50510 6628 50517
mp 50511 50518 42910
intro 50519
mp 50514 50515 50520
intro 50521
mp 2430 6628 50522
intro 50523
imp 2421 89
all 50525
spec 2386 1 6628
spec 2385 5 50527
imp 4444 89
all 50529
imp 50530 89
spec 50529 1 6628
mp 2422 6628 7956
mp 1049 6628 6628
intro 50534
dne 50535
intro 50536
mp 2424 50533 50537
intro 50538
mp 2427 50532 50539
intro 50540
mp 50531 6628 50541
intro 50542
gen 50543
mp 50526 50528 50544
intro 50545
dne 50546
mp 2430 6628 50547
intro 50548
mp 854 50524 50549
intro 50550
dne 50551
gen 50552
gen 50553
mp 2432 50489 50554
intro 50555
imp 14448 89
spec 2386 5 6628
spec 50557 1 50558
imp 4417 89
all 50560
imp 50561 89
imp 3262 89
all 50563
imp 50564 89
spec 50563 5 6628
spec 4399 1 6628
mp 2379 50567 6628
intro 50568
mp 4401 50566 50569
intro 50570
mp 50565 6628 50571
intro 50572
gen 50573
mp 2381 6628 50574
intro 50575
dne 50576
mp 50562 6628 50577
intro 50578
gen 50579
mp 2384 50559 50580
intro 50581
dne 50582
gen 50583
gen 50584
mp 2387 50556 50585
intro 50586
imp 409 50557
all 50588
all 50589
imp 8060 50557
imp 409 14451
all 50592
spec 50593 208 6628
spec 50591 1 50594
mp 8056 50595 8069
gen 50596
intro 50597
all 50591
imp 50589 50599
all 50600
imp 2198 2385
all 50602
ind 50589
mp 50603 50604 11638
imp 2391 89
imp 983 2598
imp 10320 4341
imp 50608 89
imp 50609 89
all 50610
imp 50611 89
imp 50612 4349
imp 50613 89
imp 50614 89
imp 50607 50615
imp 50616 89
imp 50617 89
imp 49184 50618
imp 50619 89
imp 50620 89
all 50621
imp 50622 89
spec 14447 0 6628
imp 2391 2598
= 64 5
imp 50626 89
imp 10301 50627
imp 50628 89
imp 50629 89
all 50630
imp 50631 89
imp 207 2407
imp 2405 50633
imp 50634 89
imp 50632 50635
imp 50636 89
imp 50637 89
imp 42895 50638
imp 50639 89
imp 50640 89
imp 50625 50641
imp 50642 89
spec 50621 1 6628
mp 50625 6628 42910
imp 10262 1342
imp 50646 89
imp 50647 89
imp 1134 50648
imp 50649 89
imp 50650 89
all 50651
imp 50652 89
imp 50653 89
all 50654
imp 50655 89
imp 56 89
imp 50656 50657
imp 50658 89
spec 50630 51 6628
spec 1353 17 6628
mp 50656 6628 50661
mp 56 50662 32390
intro 50663
mp 50659 50660 50664
intro 50665
mp 50632 6628 50666
mp 50634 50667 44641
intro 50668
mp 50637 42911 50669
intro 50670
mp 50640 50645 50671
intro 50672
mp 50643 50644 50673
intro 50674
mp 50623 50624 50675
intro 50676
mp 50557 6628 50677
intro 50678
imp 14101 89
all 50680
imp 50681 89
imp 14165 89
all 50683
imp 50684 89
imp 453 50685
spec 50686 1 6628
+ 1121 1
= 50688 17
imp 50689 89
all 50690
imp 50691 89
= 7 1121
imp 50693 89
all 50694
imp 50695 89
s 37509
= 184 50697
imp 50698 89
all 50699
imp 50700 89
+ 50697 1
= 50702 5
imp 50703 89
all 50704
imp 50705 89
imp 50706 201
imp 50701 50707
s 55
spec 8092 50709 8093
spec 50708 5 50710
= 208 50709
imp 9860 201
spec 125 208 6628
spec 50713 50709 50714
= 1 1121
= 1121 1
= 1121 208
refl 50709
law 50719
subst 50718 55 1 32390 50720
subst 50717 208 5095 9881 50721
subst 50717 5095 246 9862 50722
subst 50716 50709 246 50723 50720
subst 9860 246 50709 50724 9882
mp 50712 50715 50725
mp 50696 50711 50726
= 3519 17
imp 50728 89
all 50729
imp 50730 89
= 50688 3415
imp 50732 89
all 50733
imp 50734 89
= 50702 26957
imp 50736 89
all 50737
imp 50738 89
= 26958 5
imp 50740 89
all 50741
imp 50742 89
imp 50743 50706
imp 50739 50744
s 37511
+ 50746 1
= 50747 17
imp 50748 89
all 50749
imp 50750 89
= 50747 5
imp 50752 89
all 50753
imp 50754 89
imp 123 50755
imp 50751 50756
all 50757
spec 140 50709 6628
spec 50758 268 50759
spec 50745 5 50760
= 50702 3383
imp 50762 89
all 50763
imp 50764 89
imp 123 50765
imp 255 50766
imp 1611 50767
= 50702 10671
imp 50769 89
all 50770
imp 50771 89
imp 123 50772
imp 255 50773
imp 2674 50774
all 50775
= 50702 163
imp 50777 89
all 50778
imp 50779 89
imp 123 50780
imp 255 50781
imp 2405 50782
all 50783
all 50784
spec 949 51 6628
spec 50785 127 50786
spec 50776 1 50787
spec 50768 1 50788
imp 2347 89
imp 13135 89
imp 50791 3518
spec 589 127 6628
spec 50792 51 50793
mp 50790 50794 6628
mp 2361 50789 50795
= 2363 0
mul0 127
law 50798
subst 50797 0 1 7972 50799
subst 3524 268 0 50800 41715
mp 983 6628 50801
intro 50802
mp 206 50803 7933
intro 50804
mp 7341 7932 50805
mp 259 50796 50806
mp 107 50807 26972
mp 50735 50761 50808
imp 44055 50743
spec 125 268 6628
spec 50810 5 50811
mp 793 50812 6628
mp 50731 50809 50813
mp 50692 50727 50814
mp 409 50687 50815
imp 3977 89
all 50817
imp 50818 89
imp 6014 89
all 50820
imp 50821 89
imp 39647 89
all 50823
imp 50824 89
= 313 0
imp 5830 50826
imp 3723 50826
imp 9655 5567
all 50829
all 50830
imp 50831 10430
imp 50832 89
imp 50833 89
imp 1134 50834
imp 50835 89
imp 50836 89
all 50837
imp 50838 89
imp 50839 89
all 50840
imp 50841 89
imp 50842 3927
imp 50843 89
imp 50844 89
all 50845
imp 50846 89
imp 50847 6003
imp 50848 89
imp 50849 89
imp 50828 50850
imp 50851 89
imp 50852 89
imp 50827 50853
imp 50854 89
imp 50855 89
all 50856
imp 50857 89
spec 50823 183 6628
= 183 0
imp 3729 50860
imp 1789 50860
imp 10383 3747
all 50863
all 50864
imp 50865 11062
imp 50866 89
imp 50867 89
imp 1134 50868
imp 50869 89
imp 50870 89
all 50871
imp 50872 89
imp 50873 89
all 50874
imp 50875 89
imp 50876 35707
imp 50877 89
imp 50878 89
all 50879
imp 50880 89
imp 2675 3774
imp 3711 50882
imp 50883 89
imp 50881 50884
imp 50885 89
imp 50886 89
imp 50862 50887
imp 50888 89
imp 50889 89
imp 50861 50890
imp 50891 89
spec 50856 5 6628
mp 3729 6628 6628
intro 50894
dne 50895
intro 50896
mp 50861 6628 50897
mp 1789 6628 6628
intro 50899
dne 50900
intro 50901
mp 50862 6628 50902
= 9047 5441
imp 50904 89
all 50905
imp 50906 89
+ 5446 9045
= 17 50908
imp 50909 89
all 50910
imp 50911 89
imp 50912 89
imp 50907 50913
imp 50914 89
imp 50915 89
imp 11432 50916
imp 50917 89
imp 50918 89
imp 1134 50919
imp 50920 89
imp 50921 89
all 50922
imp 50923 89
imp 50924 89
all 50925
imp 50926 89
* 25657 5
= 50928 142
imp 50929 89
imp 50927 50930
imp 50931 89
spec 50879 25657 6628
= 9078 10389
imp 50934 89
all 50935
imp 50936 89
+ 10394 9076
= 17 50938
imp 50939 89
all 50940
imp 50941 89
imp 50942 89
imp 50937 50943
imp 50944 89
imp 50945 89
imp 50865 50946
imp 50947 89
imp 50948 89
imp 1134 50949
imp 50950 89
imp 50951 89
all 50952
imp 50953 89
imp 50954 89
all 50955
imp 50956 89
imp 3800 50957
spec 50306 17 50307
spec 50958 1 50959
mp 2708 50960 6628
mp 50927 6628 50961
= 37233 1
* 542 64
= 37218 1
= 37218 3769
refl 50964
law 50967
subst 50966 64 127 6628 50968
subst 50965 37168 142 6628 50969
= 1 37218
* 1 10671
= 37224 59
refl 50972
law 50974
subst 50973 10671 1139 25994 50975
spec 43400 5 43401
* 2676 5
= 37239 2549
refl 50978
law 50980
subst 50979 2676 25657 25702 50981
= 1 37239
spec 37183 5 43410
subst 50983 50978 50964 50984 50981
subst 50965 50978 50928 50982 50985
subst 50965 50928 50972 50977 50986
subst 50965 50972 47853 50976 50987
subst 50971 50964 47853 50988 50968
subst 50963 50972 47853 50976 50977
subst 50963 47853 50964 50989 50990
subst 50963 50964 142 50970 50991
mp 50929 50962 50992
intro 50993
mp 50932 50933 50994
intro 50995
mp 50881 6628 50996
= 3769 0
mul0 542
law 50999
subst 50998 0 127 13618 51000
= 1 47874
refl 37168
law 51003
subst 51002 37168 142 6628 51004
subst 10474 37168 0 51001 51005
mp 1789 6628 51006
intro 51007
mp 2406 15655 51008
intro 51009
intro 51010
mp 50883 50997 51011
intro 51012
mp 50886 50903 51013
intro 51014
mp 50889 50898 51015
intro 51016
mp 50892 50893 51017
intro 51018
mp 50858 50859 51019
intro 51020
intro 51021
mp 2351 6628 6628
intro 51023
intro 51024
mp 14117 6628 51025
intro 51026
dne 51027
mp 2351 51022 51028
intro 51029
mp 2708 6628 6628
intro 51031
intro 51032
mp 14117 6628 51033
intro 51034
dne 51035
mp 2708 51030 51036
intro 51037
mp 14118 51038 6628
mp 50825 6628 51039
intro 51040
gen 51041
mp 14120 6628 51042
intro 51043
dne 51044
intro 51045
mp 14123 6628 6628
intro 51047
intro 51048
mp 14125 6628 51049
intro 51050
dne 51051
mp 14123 51046 51052
intro 51053
mp 14121 6628 6628
intro 51055
intro 51056
mp 14125 6628 51057
intro 51058
dne 51059
mp 14121 51054 51060
intro 51061
mp 14126 6628 6628
intro 51063
intro 51064
mp 14128 6628 51065
intro 51066
dne 51067
mp 14126 51062 51068
intro 51069
mp 14128 6628 49717
intro 51071
dne 51072
mp 2350 51070 51073
intro 51074
mp 14129 6628 6628
intro 51076
intro 51077
mp 14131 6628 51078
intro 51079
dne 51080
mp 14129 51075 51081
intro 51082
mp 2693 6628 6628
intro 51084
intro 51085
mp 14131 6628 51086
intro 51087
dne 51088
mp 2693 51083 51089
intro 51090
mp 14132 51091 6628
mp 50822 6628 51092
intro 51093
gen 51094
mp 14134 6628 51095
intro 51096
dne 51097
mp 50819 6628 51098
intro 51099
gen 51100
mp 14450 50816 51101
intro 51102
dne 51103
mp 50682 6628 51104
intro 51105
gen 51106
mp 795 6628 51107
intro 51108
dne 51109
mp 50557 6628 51110
intro 51111
mp 2407 50679 51112
intro 51113
dne 51114
mp 50557 6628 51115
intro 51116
mp 206 6628 6628
intro 51118
dne 51119
intro 51120
intro 51121
mp 50634 50667 51122
intro 51123
mp 50637 42911 51124
intro 51125
mp 50640 50645 51126
intro 51127
mp 50643 50644 51128
intro 51129
mp 50623 50624 51130
intro 51131
mp 50557 6628 51132
intro 51133
mp 207 51117 51134
intro 51135
dne 51136
mp 50557 6628 51137
intro 51138
intro 36996
mp 50634 50667 51140
intro 51141
mp 50637 42911 51142
intro 51143
mp 50640 50645 51144
intro 51145
mp 50643 50644 51146
intro 51147
mp 50623 50624 51148
intro 51149
mp 50557 6628 51150
intro 51151
mp 50606 51139 51152
intro 51153
dne 51154
intro 51155
imp 3477 50685
spec 51157 1 6628
mp 453 51158 11763
intro 51159
gen 51160
mp 50593 51156 51161
intro 51162
gen 51163
intro 51164
gen 51165
mp 50601 50605 51166
mp 50590 50598 51167
gen 51168
mp 2387 50587 51169
intro 51170
spec 1713 1 6628
imp 48944 2199
= 1931 394
imp 2003 2266
imp 51175 89
imp 51176 89
imp 2838 51177
imp 51178 89
imp 51179 89
imp 51174 51180
imp 51181 89
imp 51182 89
all 51183
imp 51184 89
imp 51185 89
all 51186
imp 51187 89
imp 51188 89
all 51189
imp 51190 89
imp 51191 89
all 51192
imp 51193 89
imp 41854 51194
imp 51195 89
imp 51173 51196
imp 51197 89
* 52 51
= 51199 1
= 9868 5
= 26514 17
= 2261 5
imp 51203 14860
imp 1725 51204
imp 1777 51205
imp 1777 51206
imp 51202 51207
= 23309 127
imp 1876 4970
imp 51210 89
imp 51211 89
imp 1134 51212
imp 51213 89
imp 51214 89
all 51215
imp 51216 89
imp 51217 89
all 51218
imp 51219 89
imp 14886 2199
imp 2943 2266
imp 51222 89
imp 51223 89
imp 2097 51224
imp 51225 89
imp 51226 89
imp 14892 51227
imp 51228 89
imp 51229 89
all 51230
imp 51231 89
imp 51232 89
all 51233
imp 51234 89
imp 51235 89
all 51236
imp 51237 89
imp 51238 89
all 51239
imp 51240 89
imp 14891 51241
imp 51242 89
imp 51221 51243
imp 51244 89
imp 2262 51245
imp 1725 51246
imp 35925 51247
imp 51220 51248
imp 51209 51249
all 51250
= 12448 142
imp 14944 2199
imp 4220 2266
imp 51254 89
imp 51255 89
imp 2919 51256
imp 51257 89
imp 51258 89
imp 14950 51259
imp 51260 89
imp 51261 89
all 51262
imp 51263 89
imp 51264 89
all 51265
imp 51266 89
imp 51267 89
all 51268
imp 51269 89
imp 51270 89
all 51271
imp 51272 89
imp 14949 51273
imp 51274 89
imp 51253 51275
imp 51276 89
imp 2262 51277
imp 1725 51278
imp 2318 51279
imp 2236 51280
imp 51252 51281
all 51282
all 51283
= 5896 542
imp 51285 89
all 51286
imp 51287 89
imp 51288 2199
= 1796 1361
imp 1873 2266
imp 51291 89
imp 51292 89
imp 6572 51293
imp 51294 89
imp 51295 89
imp 51290 51296
imp 51297 89
imp 51298 89
all 51299
imp 51300 89
imp 51301 89
all 51302
imp 51303 89
imp 51304 89
all 51305
imp 51306 89
imp 51307 89
all 51308
imp 51309 89
imp 23146 51310
imp 51311 89
imp 51289 51312
imp 51313 89
imp 2262 51314
imp 1900 51315
imp 2003 51316
imp 2838 51317
imp 51174 51318
all 51319
all 51320
all 51321
= 1784 549
imp 51323 89
all 51324
imp 51325 89
imp 51326 1789
= 12754 1797
imp 1836 46716
imp 51329 89
imp 51330 89
imp 51328 51331
imp 51332 89
imp 51333 89
all 51334
imp 51335 89
imp 51336 89
all 51337
imp 51338 89
imp 51339 89
all 51340
imp 51341 89
imp 51342 89
all 51343
imp 51344 89
imp 23157 51345
imp 51346 89
imp 51327 51347
imp 51348 89
imp 2005 51349
imp 1900 51350
imp 2121 51351
imp 1968 51352
imp 14836 51353
all 51354
all 51355
all 51356
all 51357
imp 2005 12664
imp 1900 51359
imp 2003 51360
imp 2097 51361
imp 6286 51362
all 51363
all 51364
all 51365
all 51366
all 51367
spec 2193 5 6628
spec 51368 5 51369
spec 51358 51 51370
spec 51322 0 51371
spec 51284 1 51372
spec 51251 1 51373
spec 51208 51 51374
mp 51201 51375 26518
mp 1677 51376 6628
mp 1677 51377 6628
mp 1663 51378 6628
* 6432 51
= 51380 1
= 51380 52
refl 51199
law 51383
subst 51382 52 1 37022 51384
subst 51381 52 1 37022 51385
mp 51200 51379 51386
mp 51198 6628 51387
intro 51388
gen 51389
mp 1712 51172 51390
intro 51391
dne 51392
gen 51393
mp 2343 51171 51394
intro 51395
* 55 51
= 51397 1
= 18660 5
+ 0 17
= 51400 17
= 51397 5
imp 51402 14599
imp 1752 51403
imp 1663 51404
imp 1777 51405
imp 51401 51406
= 2201 127
imp 14628 2199
imp 2097 2269
imp 51410 89
imp 51411 89
imp 14630 51412
imp 51413 89
imp 51414 89
all 51415
imp 51416 89
imp 51417 89
all 51418
imp 51419 89
imp 51420 89
all 51421
imp 51422 89
imp 51423 89
all 51424
imp 51425 89
imp 7339 51426
imp 51427 89
imp 51409 51428
imp 51429 89
imp 2262 51430
imp 1900 51431
imp 2260 51432
imp 51220 51433
imp 51408 51434
all 51435
= 44130 142
imp 14679 2199
imp 2919 2269
imp 51439 89
imp 51440 89
imp 14685 51441
imp 51442 89
imp 51443 89
all 51444
imp 51445 89
imp 51446 89
all 51447
imp 51448 89
imp 51449 89
all 51450
imp 51451 89
imp 51452 89
all 51453
imp 51454 89
imp 14684 51455
imp 51456 89
imp 51438 51457
imp 51458 89
imp 2262 51459
imp 4461 51460
imp 2260 51461
imp 2236 51462
imp 51437 51463
all 51464
all 51465
= 5896 0
imp 51467 89
all 51468
imp 51469 89
imp 51470 2199
= 2201 1361
imp 6572 2269
imp 51473 89
imp 51474 89
imp 51472 51475
imp 51476 89
imp 51477 89
all 51478
imp 51479 89
imp 51480 89
all 51481
imp 51482 89
imp 51483 89
all 51484
imp 51485 89
imp 51486 89
all 51487
imp 51488 89
imp 33175 51489
imp 51490 89
imp 51471 51491
imp 51492 89
imp 2262 51493
imp 1900 51494
imp 2260 51495
imp 2838 51496
imp 9887 51497
all 51498
all 51499
all 51500
= 1784 0
imp 51502 89
all 51503
imp 51504 89
imp 51505 1789
= 2201 1797
imp 2260 1906
imp 51508 89
imp 51509 89
imp 1836 51510
imp 51511 89
imp 51512 89
imp 51507 51513
imp 51514 89
imp 51515 89
all 51516
imp 51517 89
imp 51518 89
all 51519
imp 51520 89
imp 51521 89
all 51522
imp 51523 89
imp 51524 89
all 51525
imp 51526 89
imp 40706 51527
imp 51528 89
imp 51506 51529
imp 51530 89
imp 2005 51531
imp 1900 51532
imp 2260 51533
imp 1968 51534
imp 9948 51535
all 51536
all 51537
all 51538
all 51539
spec 51368 0 51369
spec 51540 51 51541
spec 51501 5 51542
spec 51466 1 51543
spec 51436 51 51544
spec 51407 1 51545
spec 3 5 6628
mp 51399 51546 51547
mp 1677 51548 6628
mp 1663 51549 6628
mp 1677 51550 6628
* 1120 51
= 51552 1
= 51552 52
refl 51397
law 51555
subst 51554 55 1 32390 51556
subst 51553 52 1 37022 51557
mp 51398 51551 51558
mp 9908 6628 51559
intro 51560
gen 51561
mp 1712 51172 51562
intro 51563
dne 51564
gen 51565
mp 2291 51396 51566
intro 51567
spec 196 542 6628
= 7243 5
imp 51570 89
all 51571
imp 51572 89
imp 13515 51573
imp 15364 51574
= 5571 5
imp 51576 89
all 51577
imp 51578 89
imp 123 51579
imp 8688 51580
all 51581
spec 140 1189 6628
spec 51582 394 51583
spec 51575 542 51584
mp 1788 51585 6628
spec 1793 127 6628
mp 1932 51587 6628
intro 51588
mp 1795 51586 51589
mp 51326 51569 51590
intro 51591
dne 51592
intro 51593
mp 1790 6628 51594
imp 5620 4223
imp 51596 89
imp 51597 89
imp 4220 51598
imp 51599 89
imp 51600 89
imp 6572 51601
imp 51602 89
imp 51603 89
imp 39379 51604
imp 51605 89
imp 51606 89
all 51607
imp 51608 89
imp 51609 89
all 51610
imp 51611 89
imp 51612 89
all 51613
imp 51614 89
spec 1924 127 6628
imp 39372 89
imp 4550 51617
imp 51618 89
imp 51619 89
imp 2943 51620
imp 51621 89
imp 51622 89
imp 39371 51623
imp 51624 89
imp 51625 89
imp 39347 51626
imp 51627 89
imp 51628 89
all 51629
imp 51630 89
imp 51631 89
all 51632
imp 51633 89
spec 51613 17 6628
imp 39341 89
imp 4461 51636
imp 51637 89
imp 51638 89
imp 1968 51639
imp 51640 89
imp 51641 89
imp 39339 51642
imp 51643 89
imp 51644 89
imp 39315 51645
imp 51646 89
imp 51647 89
all 51648
imp 51649 89
spec 51632 5 6628
spec 51648 1 6628
mp 1932 6628 6628
mp 1968 6628 6628
mp 2003 6628 6628
mp 1900 6628 6628
mp 2005 51656 6628
intro 51657
mp 2025 51655 51658
intro 51659
mp 2028 51654 51660
intro 51661
mp 2031 51653 51662
intro 51663
mp 2034 51652 51664
intro 51665
mp 51650 51651 51666
intro 51667
mp 51634 51635 51668
intro 51669
mp 51615 51616 51670
intro 51671
intro 51672
mp 1927 51595 51673
intro 51674
intro 51675
intro 51676
intro 51677
intro 51678
intro 51679
gen 51680
gen 51681
gen 51682
gen 51683
gen 51684
gen 51685
gen 51686
mp 2194 51568 51687
intro 51688
= 394 142
= 542 394
* 394 208
= 5536 51692
* 549 208
= 51694 5536
= 549 542
imp 51695 51696
* 720 208
= 51698 236
= 720 5
imp 51699 51700
all 51701
spec 244 542 6628
spec 51702 394 51703
spec 51697 1 51704
= 3769 2676
* 394 69
* 378 542
= 51708 1
* 542 378
= 1 51710
= 51710 1
= 51710 2676
refl 51707
law 51714
subst 51713 69 27814 27820 51715
subst 51712 37137 37125 37296 51716
subst 51711 51707 37125 51717 51715
= 51708 25657
refl 39291
law 51720
subst 51719 69 27814 27820 51721
subst 51709 37382 37125 37426 51722
subst 51709 37125 51707 51718 51723
= 1 51708
* 268 542
= 51726 142
imp 4550 51727
imp 38379 51728
imp 38536 51729
imp 38512 51730
imp 46794 51731
= 4221 394
imp 5620 51733
imp 1873 51734
imp 20029 51735
imp 38579 51736
imp 46827 51737
all 51738
imp 12779 38013
imp 8658 51740
imp 21162 51741
imp 46858 51742
all 51743
all 51744
imp 19433 15680
imp 17875 18383
imp 51747 89
imp 51748 89
imp 19470 51749
imp 51750 89
imp 51751 89
imp 19435 51752
imp 51753 89
imp 51754 89
all 51755
imp 51756 89
imp 51757 89
all 51758
imp 51759 89
imp 51760 89
all 51761
imp 51762 89
imp 51763 89
all 51764
imp 51765 89
imp 19429 51766
imp 51767 89
imp 51746 51768
imp 51769 89
imp 12972 38107
imp 8730 51771
imp 38459 51772
imp 51770 51773
all 51774
all 51775
all 51776
spec 38664 394 38730
spec 51777 142 51778
spec 51745 127 51779
spec 51739 17 51780
spec 51732 5 51781
mp 46762 51782 6628
mp 38449 51783 6628
mp 38379 51784 6628
mp 2097 51785 6628
mp 2318 51786 6628
subst 51725 39291 127 51787 51721
subst 10054 39291 51707 51724 51788
subst 38854 127 51707 51789 38740
subst 43493 37113 38745 38861 38859
subst 43516 38745 37113 51791 43521
subst 43516 37113 51707 51790 51792
subst 51706 69 208 6628 51793
mp 51693 51705 51794
mp 51691 6628 51795
intro 51796
gen 51797
mp 37070 37085 51798
intro 51799
dne 51800
mp 51690 6628 51801
intro 51802
gen 51803
mp 18509 18510 51804
intro 51805
dne 51806
mp 35760 6628 51807
intro 51808
gen 51809
mp 18506 18507 51810
intro 51811
dne 51812
mp 33902 6628 51813
intro 51814
gen 51815
mp 18506 18507 51816
intro 51817
dne 51818
mp 37 6628 51819
intro 51820
gen 51821
mp 2059 37057 51822
intro 51823
dne 51824
mp 119 6628 51825
intro 51826
spec 39145 1 39150
mp 937 51828 6628
mp 2176 51829 6628
subst 847 1 0 51830 6731
subst 3524 0 1 51831 39153
mp 119 6628 51832
intro 51833
mp 37052 51827 51834
intro 51835
dne 51836
intro 51837
intro 51838
gen 51839
gen 51840
gen 51841
gen 51842
mp 2182 51689 51843
intro 51844
mp 2022 6628 6628
intro 51846
intro 51847
mp 2049 6628 51848
intro 51849
dne 51850
mp 2021 51851 6628
intro 51852
intro 51853
gen 51854
gen 51855
gen 51856
mp 2055 51845 51857
intro 51858
mp 1927 6628 6628
intro 51860
intro 51861
mp 1929 6628 51862
intro 51863
dne 51864
mp 1795 51865 51589
= 39291 127
= 51708 142
* 3509 549
= 51869 394
* 3825 720
= 51871 542
* 3866 1361
= 51873 1
= 5571 1811
imp 51875 89
all 51876
imp 51877 89
+ 1816 1361
= 17 51879
imp 51880 89
all 51881
imp 51882 89
imp 51883 89
imp 51878 51884
imp 51885 89
imp 51886 89
imp 1806 51887
imp 51888 89
imp 51889 89
imp 1134 51890
imp 51891 89
imp 51892 89
all 51893
imp 51894 89
imp 51895 89
all 51896
imp 51897 89
= 12609 8633
imp 51899 89
all 51900
imp 51901 89
+ 8638 1797
= 17 51903
imp 51904 89
all 51905
imp 51906 89
imp 51907 89
imp 51902 51908
imp 51909 89
imp 51910 89
imp 8630 51911
imp 51912 89
imp 51913 89
imp 1134 51914
imp 51915 89
imp 51916 89
all 51917
imp 51918 89
imp 51919 89
all 51920
imp 51921 89
imp 20040 10956
imp 51922 51923
imp 21155 119
imp 20507 51925
all 51926
spec 1781 1797 6628
spec 51927 542 51928
spec 51924 17 51929
mp 51898 51930 6628
mp 1836 51931 6628
subst 3716 542 17 51932 12407
* 42825 1361
= 51934 127
= 7243 1848
imp 51936 89
all 51937
imp 51938 89
+ 1853 720
= 17 51940
imp 51941 89
all 51942
imp 51943 89
imp 51944 89
imp 51939 51945
imp 51946 89
imp 51947 89
imp 1844 51948
imp 51949 89
imp 51950 89
imp 1134 51951
imp 51952 89
imp 51953 89
all 51954
imp 51955 89
imp 51956 89
all 51957
imp 51958 89
imp 21490 10494
imp 51898 51960
imp 20040 119
imp 12972 51962
all 51963
spec 1781 1361 6628
spec 51964 394 51965
spec 51961 5 51966
mp 51959 51967 6628
mp 1873 51968 6628
subst 3995 394 5 51969 20047
* 70 1361
= 51971 127
imp 19608 10474
imp 20292 51973
imp 21321 119
imp 1873 51975
all 51976
spec 1781 549 6628
spec 51977 142 51978
spec 51974 1 51979
mp 19597 51980 6628
imp 21014 48980
imp 51982 89
imp 51983 89
imp 1134 51984
imp 51985 89
imp 51986 89
all 51987
imp 51988 89
imp 51989 89
all 51990
imp 51991 89
= 1796 4892
= 23990 37345
= 142 720
imp 51994 51995
spec 42767 549 42768
spec 51996 1361 51997
= 33300 1
= 1 33075
refl 4892
law 52001
subst 52000 4892 1797 6628 52002
subst 51999 1797 4892 52003 6628
mp 51993 51998 52004
subst 51992 127 549 52005 6628
mp 23775 51981 52006
subst 4551 142 1 52007 9201
subst 51972 1 142 52008 6628
subst 51935 5 394 51970 52009
subst 51874 17 542 51933 52010
intro 52011
mp 1902 6628 6628
intro 52013
intro 52014
mp 1904 6628 52015
intro 52016
dne 52017
mp 1902 52012 52018
intro 52019
intro 51656
intro 52021
mp 1904 6628 52022
intro 52023
dne 52024
mp 1900 52020 52025
intro 52026
mp 1905 6628 6628
intro 52028
intro 52029
mp 1907 6628 52030
intro 52031
dne 52032
mp 1905 52027 52033
intro 52034
mp 1873 6628 6628
intro 52036
intro 52037
mp 1907 6628 52038
intro 52039
dne 52040
mp 1873 52035 52041
intro 52042
mp 1908 6628 6628
intro 52044
intro 52045
mp 1910 6628 52046
intro 52047
dne 52048
mp 1908 52043 52049
intro 52050
mp 1836 6628 6628
intro 52052
intro 52053
mp 1910 6628 52054
intro 52055
dne 52056
mp 1836 52051 52057
intro 52058
mp 1911 6628 6628
intro 52060
intro 52061
mp 1913 6628 52062
intro 52063
dne 52064
mp 1911 52059 52065
intro 52066
mp 1798 6628 6628
intro 52068
intro 52069
mp 1913 6628 52070
intro 52071
dne 52072
mp 1798 52067 52073
intro 52074
mp 1914 52075 6628
mp 51872 6628 52076
intro 52077
gen 52078
mp 1916 6628 52079
intro 52080
dne 52081
mp 51870 6628 52082
intro 52083
gen 52084
mp 1919 6628 52085
intro 52086
dne 52087
mp 51868 6628 52088
intro 52089
gen 52090
mp 1922 6628 52091
intro 52092
dne 52093
mp 51867 6628 52094
intro 52095
gen 52096
mp 1925 51866 52097
intro 52098
dne 52099
intro 52100
intro 52101
intro 52102
intro 52103
intro 52104
gen 52105
gen 52106
gen 52107
gen 52108
gen 52109
gen 52110
gen 52111
mp 2017 51859 52112
intro 52113
imp 5436 1649
all 52115
all 52116
imp 52117 11021
imp 52118 89
imp 52119 89
imp 1134 52120
imp 52121 89
imp 52122 89
all 52123
imp 52124 89
imp 52125 89
all 52126
imp 52127 89
imp 52117 5455
imp 52129 89
imp 52130 89
imp 1134 52131
imp 52132 89
imp 52133 89
all 52134
imp 52135 89
imp 52136 89
all 52137
imp 52138 89
imp 52139 119
imp 52128 52140
all 52141
all 52142
imp 1781 52143
all 52144
all 36002
ind 1781
spec 1726 1 6628
mp 1725 52148 6628
subst 847 1 51 52149 6731
spec 1726 5 6628
mp 2260 52151 6628
subst 3524 51 1 52150 52152
intro 52153
intro 52154
gen 52155
gen 52156
mp 52146 52147 52157
= 17 318
imp 52159 89
imp 1900 52160
imp 52161 89
imp 52162 89
all 52163
= 5 601
imp 52165 89
imp 4461 52166
imp 52167 89
imp 52168 89
all 52169
imp 52170 89
imp 29231 52171
spec 1762 17 6628
spec 52172 5 52173
mp 52128 52174 6628
= 17 601
imp 52176 89
imp 4461 52177
imp 52178 89
imp 52179 89
all 52180
imp 29220 10403
imp 52182 89
imp 52183 89
imp 1134 52184
imp 52185 89
imp 52186 89
all 52187
imp 52188 89
imp 52189 89
all 52190
imp 52191 89
imp 9658 10430
imp 52193 89
imp 52194 89
imp 1134 52195
imp 52196 89
imp 52197 89
all 52198
imp 52199 89
imp 52200 89
all 52201
imp 52202 89
= 5 46044
imp 52204 89
imp 4550 52205
imp 52206 89
imp 52207 89
all 52208
imp 52209 89
imp 52203 52210
spec 1762 127 6628
spec 52211 5 52212
mp 52192 52213 6628
= 46506 1
mp 52176 6628 6628
intro 52216
intro 52217
mp 52178 6628 52218
intro 52219
dne 52220
subst 2762 17 601 52221 8838
= 46506 46044
imp 4550 3524
imp 2838 52224
imp 5620 119
imp 2121 52226
all 52227
spec 52228 5 6628
spec 52225 1 52229
= 127 598
imp 52231 89
imp 2318 52232
mp 2318 6628 6628
intro 52234
intro 52235
mp 52233 6628 52236
intro 52237
dne 52238
mp 2318 52230 52239
mp 52178 6628 35505
intro 52241
dne 52242
mp 4461 52240 52243
refl 598
law 52245
subst 52223 5 1 52244 52246
subst 52215 601 17 52222 52247
mp 52231 6628 6628
intro 52249
intro 52250
mp 52233 6628 52251
intro 52252
dne 52253
subst 10054 598 17 52248 52254
mp 33902 6628 52255
intro 52256
gen 52257
mp 52181 52214 52258
intro 52259
dne 52260
mp 37 6628 52261
intro 52262
gen 52263
mp 52164 52175 52264
intro 52265
dne 52266
intro 52267
intro 52268
gen 52269
gen 52270
intro 52271
gen 52272
mp 52145 52158 52273
mp 1782 52114 52274
intro 52275
imp 1738 259
all 52277
imp 1765 52278
all 52279
imp 1725 259
all 52281
ind 1765
subst 259 51 1 52150 9514
intro 52284
gen 52285
mp 52282 52283 52286
= 5 318
imp 52288 89
imp 1900 52289
imp 52290 89
imp 52291 89
all 52292
imp 52293 89
imp 52139 52294
spec 1762 5 6628
spec 52295 1 52296
mp 1738 52297 6628
subst 1043 5 1753 6628 7589
= 246 598
imp 52300 89
all 52301
imp 52302 89
imp 259 52303
imp 42624 52304
spec 266 183 6628
spec 52305 1 52306
spec 250 17 6628
mp 9981 52307 52308
imp 1900 259
spec 52310 1 6628
mp 1752 52311 6628
mp 259 52309 52312
subst 259 1753 5 52299 52313
intro 52314
mp 1754 6628 6628
intro 52316
intro 52317
mp 1756 6628 52318
intro 52319
dne 52320
mp 1754 52315 52321
intro 52322
mp 1752 6628 6628
intro 52324
intro 52325
mp 1756 6628 52326
intro 52327
dne 52328
mp 1752 52323 52329
intro 52330
mp 1757 52331 6628
mp 255 6628 52332
intro 52333
gen 52334
mp 1759 52298 52335
intro 52336
dne 52337
intro 52338
gen 52339
intro 52340
gen 52341
mp 52280 52287 52342
mp 1766 52276 52343
intro 52344
imp 52164 89
= 127 601
imp 52347 89
imp 4461 52348
imp 52349 89
imp 52350 89
all 52351
imp 52352 89
s 46506
= 7 52354
imp 52355 89
all 52356
imp 52357 89
* 1 52354
+ 52359 5
= 127 52360
imp 52361 89
all 52362
imp 52363 89
imp 52364 89
imp 52358 52365
imp 52366 89
imp 52367 89
all 52368
= 394 348
imp 52370 89
all 52371
imp 52372 89
imp 52373 89
imp 337 52374
imp 52375 89
imp 52376 89
all 52377
imp 52378 89
all 52379
spec 365 5 6628
spec 52380 1 52381
spec 363 127 52382
= 142 46044
imp 52384 89
imp 4550 52385
imp 52386 89
imp 52387 89
all 52388
imp 52389 89
spec 52388 1 6628
= 142 1127
imp 52392 89
all 52393
imp 52394 89
imp 52395 89
imp 1125 52396
imp 52397 89
= 542 348
imp 52399 89
all 52400
imp 52401 89
imp 52402 89
imp 337 52403
imp 52404 89
= 542 1641
imp 52406 89
all 52407
imp 52408 89
imp 52409 89
imp 1640 52410
imp 52411 89
imp 52405 52412
imp 1542 52413
all 52414
all 52415
= 184 1547
imp 52417 89
all 52418
imp 52419 89
+ 1552 17
= 142 52421
imp 52422 89
all 52423
imp 52424 89
imp 52425 89
imp 52420 52426
imp 52427 89
imp 52428 89
imp 52416 52429
imp 52430 89
imp 52431 89
imp 52398 52432
imp 52433 89
imp 52434 89
all 52435
imp 52436 89
spec 4459 17 6628
= 754 50697
imp 52439 89
all 52440
imp 52441 89
* 1 50697
+ 52443 51
= 127 52444
imp 52445 89
all 52446
imp 52447 89
imp 52448 89
imp 52442 52449
imp 52450 89
* 1142 142
s 52452
= 1636 52453
imp 52454 89
all 52455
imp 52456 89
* 1 52453
+ 52458 1634
= 394 52459
imp 52460 89
all 52461
imp 52462 89
imp 52463 89
imp 52457 52464
imp 52465 89
imp 1385 52466
imp 1244 52467
all 52468
all 52469
imp 52470 52368
imp 52471 89
imp 52472 89
imp 52451 52473
imp 52474 89
spec 52435 5 6628
mp 52451 6628 6628
= 7 414
imp 52478 89
all 52479
imp 52480 89
* 1 414
+ 52482 5
= 542 52483
imp 52484 89
all 52485
imp 52486 89
imp 52487 89
imp 52481 52488
imp 52489 89
* 915 394
s 52491
= 25634 52492
imp 52493 89
all 52494
imp 52495 89
* 1 52492
+ 52497 4056
= 542 52498
imp 52499 89
all 52500
imp 52501 89
imp 52502 89
imp 52496 52503
imp 52504 89
imp 52490 52505
imp 45247 52506
* 1142 542
s 52508
= 1636 52509
imp 52510 89
all 52511
imp 52512 89
* 1 52509
+ 52514 1634
= 549 52515
imp 52516 89
all 52517
imp 52518 89
imp 52519 89
imp 52513 52520
imp 52521 89
imp 558 52522
imp 9655 52523
all 52524
spec 52525 5 6628
spec 52507 1 52526
= 3725 1783
imp 52528 89
all 52529
imp 52530 89
imp 33138 7851
imp 30913 52532
spec 48948 542 48949
spec 52533 1189 52534
mp 1244 52535 6628
spec 117 542 6628
mp 52531 52536 52537
mp 5436 52527 52538
mp 1385 52539 6628
intro 52540
intro 52541
gen 52542
gen 52543
mp 52470 6628 52544
mp 52367 52545 6628
intro 52546
mp 52472 52477 52547
intro 52548
mp 52475 52476 52549
intro 52550
mp 52437 52438 52551
intro 52552
mp 4461 6628 52553
+ 1265 1
* 3038 17
s 52556
= 52555 52557
imp 52558 89
all 52559
imp 52560 89
* 1 52557
+ 52562 1264
= 127 52563
imp 52564 89
all 52565
imp 52566 89
imp 52567 89
imp 52561 52568
imp 52569 89
= 592 52557
imp 52571 89
all 52572
imp 52573 89
+ 52562 142
= 127 52575
imp 52576 89
all 52577
imp 52578 89
imp 52579 89
imp 52574 52580
imp 52581 89
* 10387 127
s 52583
= 1807 52584
imp 52585 89
all 52586
imp 52587 89
* 1 52584
+ 52589 394
= 142 52590
imp 52591 89
all 52592
imp 52593 89
imp 52594 89
imp 52588 52595
imp 52596 89
= 7 52584
imp 52598 89
all 52599
imp 52600 89
+ 52589 5
= 142 52602
imp 52603 89
all 52604
imp 52605 89
imp 52606 89
imp 52601 52607
imp 52608 89
imp 52609 10054
imp 52597 52610
* 9659 142
s 52612
= 184 52613
imp 52614 89
all 52615
imp 52616 89
* 1 52613
+ 52618 17
= 394 52619
imp 52620 89
all 52621
imp 52622 89
imp 52623 89
imp 52617 52624
imp 52625 89
= 7 52613
imp 52627 89
all 52628
imp 52629 89
+ 52618 5
= 394 52631
imp 52632 89
all 52633
imp 52634 89
imp 52635 89
imp 52630 52636
imp 52637 89
imp 52638 119
imp 52626 52639
all 52640
= 184 414
imp 52642 89
all 52643
imp 52644 89
+ 52482 17
= 542 52646
imp 52647 89
all 52648
imp 52649 89
imp 52650 89
imp 52645 52651
imp 52652 89
imp 52490 119
imp 52653 52654
all 52655
all 52656
= 549 492
imp 52658 89
all 52659
imp 52660 89
imp 52661 89
imp 490 52662
imp 52663 89
= 549 647
imp 52665 89
all 52666
imp 52667 89
imp 52668 89
imp 646 52669
imp 52670 89
imp 52671 119
imp 52664 52672
all 52673
all 52674
all 52675
spec 660 17 6628
spec 52676 5 52677
spec 52657 591 52678
spec 52641 127 52679
spec 52611 601 52680
mp 52582 52681 6628
s 46509
= 7 52683
imp 52684 89
all 52685
imp 52686 89
* 1 52683
+ 52688 5
= 142 52689
imp 52690 89
all 52691
imp 52692 89
imp 52693 89
imp 52687 52694
imp 52695 89
+ 1547 1
= 52697 52584
imp 52698 89
all 52699
imp 52700 89
+ 52589 1546
= 142 52702
imp 52703 89
all 52704
imp 52705 89
imp 52706 89
imp 52701 52707
imp 52708 89
imp 52696 52709
imp 34008 52710
imp 5436 52467
all 52712
spec 52713 142 6628
spec 52711 1 52714
mp 34004 52715 12409
mp 52367 52716 6628
mp 52570 52682 52717
mp 52347 52554 52718
intro 52719
mp 52350 52391 52720
intro 52721
mp 52390 6628 52722
intro 52723
gen 52724
mp 52369 52383 52725
intro 52726
dne 52727
intro 52728
mp 1228 6628 6628
intro 52730
intro 52731
mp 1728 6628 52732
intro 52733
dne 52734
mp 1228 52729 52735
intro 52736
mp 1680 6628 6628
intro 52738
intro 52739
mp 1728 6628 52740
intro 52741
dne 52742
mp 1680 52737 52743
intro 52744
mp 1729 6628 6628
intro 52746
intro 52747
mp 1731 6628 52748
intro 52749
dne 52750
mp 1729 52745 52751
intro 52752
mp 1134 6628 6628
intro 52754
intro 52755
mp 1731 6628 52756
intro 52757
dne 52758
mp 1134 52753 52759
intro 52760
mp 1732 52761 6628
mp 52353 6628 52762
intro 52763
gen 52764
mp 1734 6628 52765
intro 52766
dne 52767
mp 52346 6628 52768
intro 52769
gen 52770
mp 1737 6628 52771
intro 52772
dne 52773
intro 52774
gen 52775
gen 52776
mp 1763 52345 52777
intro 52778
= 592 50697
imp 52780 89
all 52781
imp 52782 89
+ 52443 142
= 127 52784
imp 52785 89
all 52786
imp 52787 89
imp 52788 89
imp 52783 52789
imp 52790 89
= 7 50697
imp 52792 89
all 52793
imp 52794 89
+ 52443 5
= 127 52796
imp 52797 89
all 52798
imp 52799 89
imp 52800 89
imp 52795 52801
imp 52802 89
imp 52803 6157
imp 52791 52804
= 184 50746
imp 52806 89
all 52807
imp 52808 89
* 1 50746
+ 52810 17
= 142 52811
imp 52812 89
all 52813
imp 52814 89
imp 52815 89
imp 52809 52816
imp 52817 89
= 7 50746
imp 52819 89
all 52820
imp 52821 89
+ 52810 5
= 142 52823
imp 52824 89
all 52825
imp 52826 89
imp 52827 89
imp 52822 52828
imp 52829 89
imp 52830 119
imp 52818 52831
all 52832
= 542 492
imp 52834 89
all 52835
imp 52836 89
imp 52837 89
imp 490 52838
imp 52839 89
= 542 647
imp 52841 89
all 52842
imp 52843 89
imp 52844 89
imp 646 52845
imp 52846 89
imp 52847 119
imp 52840 52848
all 52849
all 52850
all 52851
spec 660 5 6628
spec 52852 1 52853
spec 658 0 52854
spec 52833 17 52855
spec 52805 51 52856
mp 1173 52857 6628
mp 1134 52858 6628
intro 52859
mp 1173 6628 6628
intro 52861
intro 52862
mp 1715 6628 52863
intro 52864
dne 52865
mp 1173 52860 52866
intro 52867
mp 1652 6628 6628
intro 52869
intro 52870
mp 1715 6628 52871
intro 52872
dne 52873
mp 1652 52868 52874
intro 52875
mp 1716 6628 6628
intro 52877
intro 52878
mp 1718 6628 52879
intro 52880
dne 52881
mp 1716 52876 52882
intro 52883
mp 1718 6628 52756
intro 52885
dne 52886
mp 1134 52884 52887
intro 52888
mp 1719 52889 6628
mp 6412 6628 52890
intro 52891
gen 52892
mp 1721 6628 52893
intro 52894
dne 52895
mp 843 6628 52896
intro 52897
gen 52898
mp 1724 6628 52899
intro 52900
dne 52901
intro 52902
gen 52903
mp 1727 52779 52904
intro 52905
imp 1738 89
all 52907
imp 52908 89
imp 1713 52909
all 52910
imp 1725 89
all 52912
imp 52913 89
ind 1713
spec 52912 51 6628
mp 1663 52916 6628
intro 52917
mp 52914 52915 52918
imp 52139 89
all 52920
imp 52921 89
spec 52920 58 6628
s 18001
+ 52924 1
= 52925 5441
imp 52926 89
all 52927
imp 52928 89
+ 5446 18001
= 17 52930
imp 52931 89
all 52932
imp 52933 89
imp 52934 89
imp 52929 52935
imp 52936 89
imp 52937 89
imp 52117 52938
imp 52939 89
imp 52940 89
imp 1134 52941
imp 52942 89
imp 52943 89
all 52944
imp 52945 89
imp 52946 89
all 52947
imp 52948 89
imp 1752 52949
spec 1709 5 6628
spec 52950 1 52951
mp 1677 52952 6628
mp 1707 52923 52953
intro 52954
mp 52922 6628 52955
intro 52956
gen 52957
mp 1712 6628 52958
intro 52959
dne 52960
intro 52961
gen 52962
mp 52911 52919 52963
mp 1714 52906 52964
intro 52965
* 593 142
s 52967
+ 52968 1
= 52969 5441
imp 52970 89
all 52971
imp 52972 89
+ 5446 52967
= 17 52974
imp 52975 89
all 52976
imp 52977 89
imp 52978 89
imp 52973 52979
imp 52980 89
imp 52981 89
imp 52117 52982
imp 52983 89
imp 52984 89
imp 1134 52985
imp 52986 89
imp 52987 89
all 52988
imp 52989 89
imp 52990 89
all 52991
imp 52992 89
* 1189 394
s 52994
+ 52995 1
= 52996 10389
imp 52997 89
all 52998
imp 52999 89
+ 10394 52994
= 17 53001
imp 53002 89
all 53003
imp 53004 89
imp 53005 89
imp 53000 53006
imp 53007 89
imp 53008 89
imp 29220 53009
imp 53010 89
imp 53011 89
imp 1134 53012
imp 53013 89
imp 53014 89
all 53015
imp 53016 89
imp 53017 89
all 53018
imp 53019 89
= 7 411
imp 53021 89
all 53022
imp 53023 89
* 1 411
+ 53025 5
= 542 53026
imp 53027 89
all 53028
imp 53029 89
imp 53030 89
imp 53024 53031
imp 53032 89
imp 53033 355
imp 10383 53034
all 53035
all 53036
imp 53037 89
imp 53008 53038
imp 53039 89
imp 53040 89
all 53041
imp 53042 89
imp 53043 89
all 53044
imp 558 355
imp 9655 53046
all 53047
all 53048
imp 53049 89
imp 10429 53050
imp 53051 89
imp 53052 89
all 53053
imp 53054 89
imp 53055 89
all 53056
imp 53057 89
* 313 17
= 1361 722
imp 53060 89
all 53061
imp 53062 89
imp 53063 89
imp 719 53064
imp 53065 89
imp 53066 355
imp 713 53067
all 53068
all 53069
imp 53070 89
imp 709 53071
imp 53072 89
imp 53073 89
all 53074
imp 53075 89
imp 53076 89
all 53077
imp 53078 89
all 53079
all 53080
spec 745 5 6628
spec 53081 1 53082
spec 743 313 53083
spec 53058 53059 53084
* 1783 542
s 53086
+ 53087 1
= 53088 9661
imp 53089 89
all 53090
imp 53091 89
+ 9666 53086
= 17 53093
imp 53094 89
all 53095
imp 53096 89
imp 53097 89
imp 53092 53098
imp 53099 89
imp 53100 89
imp 9658 53101
imp 53102 89
imp 53103 89
imp 1134 53104
imp 53105 89
imp 53106 89
all 53107
imp 53108 89
imp 53109 89
all 53110
imp 53111 89
* 1976 549
s 53113
+ 53114 1
= 53115 4614
imp 53116 89
all 53117
imp 53118 89
+ 4619 53113
= 17 53120
imp 53121 89
all 53122
imp 53123 89
imp 53124 89
imp 53119 53125
imp 53126 89
imp 53127 89
imp 4611 53128
imp 53129 89
imp 53130 89
imp 1134 53131
imp 53132 89
imp 53133 89
all 53134
imp 53135 89
imp 53136 89
all 53137
imp 53138 89
= 127 1127
imp 53140 89
all 53141
imp 53142 89
imp 53143 89
imp 1125 53144
imp 53145 89
= 394 1641
imp 53147 89
all 53148
imp 53149 89
imp 53150 89
imp 1640 53151
imp 53152 89
imp 52376 53153
imp 9655 53154
all 53155
all 53156
= 127 53093
imp 53158 89
all 53159
imp 53160 89
imp 53161 89
imp 53092 53162
imp 53163 89
imp 53164 89
imp 53157 53165
imp 53166 89
imp 53167 89
imp 53146 53168
imp 53169 89
imp 53170 89
all 53171
imp 53172 89
spec 53137 5 6628
spec 53171 1 6628
= 754 50746
imp 53176 89
all 53177
imp 53178 89
+ 52810 51
= 142 53180
imp 53181 89
all 53182
imp 53183 89
imp 53184 89
imp 53179 53185
imp 53186 89
= 246 1189
imp 53188 89
all 53189
imp 53190 89
* 51 142
s 53192
= 7 53193
imp 53194 89
all 53195
imp 53196 89
* 1 53193
+ 53198 5
= 394 53199
imp 53200 89
all 53201
imp 53202 89
imp 53203 89
imp 53197 53204
imp 53205 89
imp 53206 52803
imp 31268 53207
spec 53036 0 6628
spec 53208 51 53209
spec 250 394 6628
mp 53191 53210 53211
mp 53187 53212 6628
mp 1134 6628 53213
= 5 549
imp 53215 89
* 1142 394
s 53217
= 1636 53218
imp 53219 89
all 53220
imp 53221 89
* 1 53218
+ 53223 1634
= 542 53224
imp 53225 89
all 53226
imp 53227 89
imp 53228 89
imp 53222 53229
imp 53230 89
= 9803 1976
imp 53232 89
all 53233
imp 53234 89
= 916 1941
imp 53236 89
all 53237
imp 53238 89
* 915 542
s 53240
= 7 53241
imp 53242 89
all 53243
imp 53244 89
* 1 53241
+ 53246 5
= 549 53247
imp 53248 89
all 53249
imp 53250 89
imp 53251 89
imp 53245 53252
imp 53253 89
* 915 142
s 53255
= 7 53256
imp 53257 89
all 53258
imp 53259 89
* 1 53256
+ 53261 5
= 394 53262
imp 53263 89
all 53264
imp 53265 89
imp 53266 89
imp 53260 53267
imp 53268 89
imp 53254 53269
imp 53239 53270
imp 729 53033
imp 4608 53272
all 53273
spec 53274 6 6628
spec 53271 58 53275
= 916 6
imp 53277 89
all 53278
imp 53279 89
imp 7851 53280
spec 190 6 6628
spec 53281 549 53282
mp 1542 53283 6628
mp 53235 53276 53284
* 313 542
s 53286
= 7 53287
imp 53288 89
all 53289
imp 53290 89
* 1 53287
+ 53292 5
= 549 53293
imp 53294 89
all 53295
imp 53296 89
imp 53297 89
imp 53291 53298
imp 53299 89
= 25634 53241
imp 53301 89
all 53302
imp 53303 89
+ 53246 4056
= 549 53305
imp 53306 89
all 53307
imp 53308 89
imp 53309 89
imp 53304 53310
imp 53311 89
imp 53300 53312
imp 42507 53313
* 1142 549
s 53315
= 1636 53316
imp 53317 89
all 53318
imp 53319 89
* 1 53316
+ 53321 1634
= 720 53322
imp 53323 89
all 53324
imp 53325 89
imp 53326 89
imp 53320 53327
imp 53328 89
imp 729 53329
imp 1972 53330
all 53331
spec 53332 5 6628
spec 53314 1 53333
mp 1542 53334 6628
all 53274
imp 3134 1371
all 53337
all 53338
imp 654 53300
imp 18304 53340
imp 53339 53341
* 183 1361
s 53343
= 7 53344
imp 53345 89
all 53346
imp 53347 89
* 1 53344
+ 53349 5
= 1797 53350
imp 53351 89
all 53352
imp 53353 89
imp 53354 89
imp 53348 53355
imp 53356 89
imp 53357 729
imp 2982 53358
all 53359
all 53360
imp 53033 729
imp 4608 53362
imp 53361 53363
all 53364
* 183 1797
s 53366
= 7 53367
imp 53368 89
all 53369
imp 53370 89
* 1 53367
+ 53372 5
= 1933 53373
imp 53374 89
all 53375
imp 53376 89
imp 53377 89
imp 53371 53378
imp 53379 89
imp 53380 1370
imp 541 53381
all 53382
all 53383
imp 558 1370
imp 1378 53385
imp 53384 53386
all 53387
all 53388
* 183 1933
s 53390
= 7 53391
imp 53392 89
all 53393
imp 53394 89
* 1 53391
+ 53396 5
= 1845 53397
imp 53398 89
all 53399
imp 53400 89
imp 53401 89
imp 53395 53402
imp 53403 89
= 1797 551
imp 53405 89
all 53406
imp 53407 89
imp 53408 89
imp 548 53409
imp 53410 89
imp 53404 53411
imp 541 53412
all 53413
all 53414
= 720 673
imp 53416 89
all 53417
imp 53418 89
imp 53419 89
imp 671 53420
imp 53421 89
imp 53422 53357
imp 1378 53423
imp 53415 53424
all 53425
all 53426
all 53427
* 183 1845
s 53429
= 7 53430
imp 53431 89
all 53432
imp 53433 89
* 1 53430
+ 53435 5
= 1808 53436
imp 53437 89
all 53438
imp 53439 89
imp 53440 89
imp 53434 53441
imp 53442 89
imp 53443 558
imp 541 53444
all 53445
all 53446
imp 1385 53380
imp 1378 53448
imp 53447 53449
all 53450
all 53451
all 53452
all 53453
= 1837 1363
imp 53455 89
all 53456
imp 53457 89
imp 53458 89
imp 1360 53459
imp 53460 89
imp 53461 558
imp 541 53462
all 53463
all 53464
= 1845 551
imp 53466 89
all 53467
imp 53468 89
imp 53469 89
imp 548 53470
imp 53471 89
imp 1385 53472
imp 1378 53473
imp 53465 53474
all 53475
all 53476
all 53477
all 53478
all 53479
spec 1394 394 6628
spec 53480 142 53481
spec 53454 127 53482
spec 53428 17 53483
spec 53389 1783 53484
spec 53365 5 53485
spec 53342 1 53486
mp 53336 53487 6628
mp 10383 53488 6628
mp 355 53489 6628
mp 53033 53335 53490
mp 53231 53285 53491
intro 53492
imp 3525 7851
imp 136 53494
spec 225 5 6628
spec 53495 549 53496
spec 11759 549 11760
mp 10383 53498 6628
mp 8622 53497 53499
mp 53216 53500 6628
mp 1542 53493 53501
mp 1648 6628 53502
intro 53503
* 6 17
s 53505
+ 53506 1
* 9643 142
s 53508
= 53507 53509
imp 53510 89
all 53511
imp 53512 89
* 1 53509
+ 53514 53505
= 394 53515
imp 53516 89
all 53517
imp 53518 89
imp 53519 89
imp 53513 53520
imp 53521 89
subst 1043 5 549 6628 7589
+ 1943 1
* 3138 142
s 53525
= 53524 53526
imp 53527 89
all 53528
imp 53529 89
* 1 53526
+ 53531 1942
= 394 53532
imp 53533 89
all 53534
imp 53535 89
imp 53536 89
imp 53530 53537
imp 53538 89
= 7 46048
imp 53540 89
all 53541
imp 53542 89
* 1 46048
+ 53544 5
= 142 53545
imp 53546 89
all 53547
imp 53548 89
imp 53549 89
imp 53543 53550
imp 53551 89
= 1784 46048
imp 53553 89
all 53554
imp 53555 89
+ 53544 549
= 142 53557
imp 53558 89
all 53559
imp 53560 89
imp 53561 89
imp 53556 53562
imp 53563 89
= 7243 35298
imp 53565 89
all 53566
imp 53567 89
* 1 35298
+ 53569 720
= 394 53570
imp 53571 89
all 53572
imp 53573 89
imp 53574 89
imp 53568 53575
imp 53576 89
= 7 35298
imp 53578 89
all 53579
imp 53580 89
+ 53569 5
= 394 53582
imp 53583 89
all 53584
imp 53585 89
imp 53586 89
imp 53581 53587
imp 53588 89
imp 53589 10956
imp 53577 53590
= 184 37548
imp 53592 89
all 53593
imp 53594 89
* 1 37548
+ 53596 17
= 542 53597
imp 53598 89
all 53599
imp 53600 89
imp 53601 89
imp 53595 53602
imp 53603 89
= 7 37548
imp 53605 89
all 53606
imp 53607 89
+ 53596 5
= 542 53609
imp 53610 89
all 53611
imp 53612 89
imp 53613 89
imp 53608 53614
imp 53615 89
imp 53616 119
imp 53604 53617
all 53618
= 184 53287
imp 53620 89
all 53621
imp 53622 89
+ 53292 17
= 549 53624
imp 53625 89
all 53626
imp 53627 89
imp 53628 89
imp 53623 53629
imp 53630 89
imp 53300 119
imp 53631 53632
all 53633
all 53634
= 720 492
imp 53636 89
all 53637
imp 53638 89
imp 53639 89
imp 490 53640
imp 53641 89
= 720 647
imp 53643 89
all 53644
imp 53645 89
imp 53646 89
imp 646 53647
imp 53648 89
imp 53649 119
imp 53642 53650
all 53651
all 53652
all 53653
spec 660 127 6628
spec 53654 17 53655
spec 53635 549 53656
spec 53619 542 53657
spec 53591 1 53658
* 1976 394
s 53660
= 1784 53661
imp 53662 89
all 53663
imp 53664 89
* 1 53661
+ 53666 549
= 542 53667
imp 53668 89
all 53669
imp 53670 89
imp 53671 89
imp 53665 53672
imp 53673 89
= 7243 1976
imp 53675 89
all 53676
imp 53677 89
= 5571 1941
imp 53679 89
all 53680
imp 53681 89
* 1941 542
s 53683
= 7 53684
imp 53685 89
all 53686
imp 53687 89
* 1 53684
+ 53689 5
= 549 53690
imp 53691 89
all 53692
imp 53693 89
imp 53694 89
imp 53688 53695
imp 53696 89
imp 53697 53589
imp 53682 53698
spec 53274 549 6628
spec 53699 542 53700
spec 107 1783 6628
mp 53678 53701 53702
mp 53674 53703 6628
mp 53564 53659 53704
= 184 455
imp 53706 89
all 53707
imp 53708 89
* 1 455
+ 53710 17
= 394 53711
imp 53712 89
all 53713
imp 53714 89
imp 53715 89
imp 53709 53716
imp 53717 89
subst 53718 5 549 6628 6628
mp 53552 53705 53719
subst 53539 542 1 53720 6628
subst 53522 549 5 53523 53721
mp 1648 6628 53722
intro 53723
mp 53216 53504 53724
intro 53725
dne 53726
intro 53727
intro 53728
gen 53729
gen 53730
mp 29220 6628 53731
mp 53008 53732 6628
intro 53733
mp 53011 53214 53734
intro 53735
mp 53014 53175 53736
intro 53737
mp 53173 53174 53738
intro 53739
intro 53740
mp 53037 6628 6628
intro 53742
intro 53743
mp 53039 6628 53744
intro 53745
dne 53746
mp 53037 53741 53747
intro 53748
mp 53008 6628 6628
intro 53750
intro 53751
mp 53039 6628 53752
intro 53753
dne 53754
mp 53008 53749 53755
intro 53756
mp 53040 53757 6628
mp 53139 6628 53758
intro 53759
gen 53760
mp 53042 6628 53761
intro 53762
dne 53763
mp 53112 6628 53764
intro 53765
gen 53766
mp 53045 53085 53767
intro 53768
dne 53769
intro 53770
mp 709 6628 6628
intro 53772
intro 53773
mp 1667 6628 53774
intro 53775
dne 53776
mp 709 53771 53777
intro 53778
mp 1666 6628 6628
intro 53780
intro 53781
mp 1667 6628 53782
intro 53783
dne 53784
mp 1666 53779 53785
intro 53786
mp 1668 6628 6628
intro 53788
intro 53789
mp 1670 6628 53790
intro 53791
dne 53792
mp 1668 53787 53793
intro 53794
mp 1670 6628 52756
intro 53796
dne 53797
mp 1134 53795 53798
intro 53799
mp 1671 53800 6628
mp 53020 6628 53801
intro 53802
gen 53803
mp 1673 6628 53804
intro 53805
dne 53806
mp 52993 6628 53807
intro 53808
gen 53809
mp 1676 6628 53810
intro 53811
dne 53812
intro 53813
gen 53814
gen 53815
mp 1710 52966 53816
intro 53817
= 51 1127
imp 53819 89
all 53820
imp 53821 89
imp 53822 89
imp 1125 53823
imp 53824 89
= 51 348
imp 53826 89
all 53827
imp 53828 89
imp 53829 89
imp 337 53830
imp 53831 89
= 51 1641
imp 53833 89
all 53834
imp 53835 89
imp 53836 89
imp 1640 53837
imp 53838 89
imp 53832 53839
imp 1138 53840
all 53841
all 53842
imp 53825 89
imp 53843 53844
imp 53845 89
imp 53846 89
imp 53825 53847
imp 53848 89
imp 53849 89
all 53850
imp 53851 89
spec 1661 51 6628
s 875
= 754 53854
imp 53855 89
all 53856
imp 53857 89
* 1 53854
+ 53859 51
= 51 53860
imp 53861 89
all 53862
imp 53863 89
imp 53864 89
imp 53858 53865
imp 53866 89
* 183 51
s 53868
= 7 53869
imp 53870 89
all 53871
imp 53872 89
* 1 53869
+ 53874 5
= 51 53875
imp 53876 89
all 53877
imp 53878 89
imp 53879 89
imp 53873 53880
imp 53881 89
* 1142 51
s 53883
= 1636 53884
imp 53885 89
all 53886
imp 53887 89
* 1 53884
+ 53889 1634
= 51 53890
imp 53891 89
all 53892
imp 53893 89
imp 53894 89
imp 53888 53895
imp 53896 89
imp 53882 53897
imp 1138 53898
all 53899
all 53900
imp 53867 89
imp 53901 53902
imp 53903 89
imp 53904 89
imp 53867 53905
imp 53906 89
spec 53850 51 6628
= 11802 53854
spec 53856 0 6628
= 1 53854
= 53854 1
= 53854 208
refl 53854
law 53914
subst 53913 875 51 7683 53915
subst 53912 747 7979 8000 53916
subst 53911 53854 7979 53917 53915
subst 11805 7979 53854 53918 11816
mp 53909 53910 53919
intro 53920
mp 53858 6628 53921
* 0 53854
+ 53923 51
= 51 53924
spec 53862 0 6628
= 1 53924
= 53924 1
+ 0 51
spec 3 51 6628
= 53924 5095
= 53923 1
* 0 7979
spec 49 7979 6628
= 53923 48
refl 53923
law 53936
subst 53935 53854 7979 53917 53937
subst 53932 53933 0 53934 53938
refl 53924
law 53940
subst 53931 53923 0 53939 53941
subst 53928 53929 51 53930 53942
subst 53927 53924 51 53943 53941
mp 53925 53926 53944
intro 53945
mp 53864 53922 53946
intro 53947
mp 53867 6628 53948
imp 112 7851
imp 9946 53950
spec 48948 0 48949
spec 53951 5 53952
mp 1138 53953 6628
mp 9020 53954 9022
mp 48944 48945 53955
intro 53956
dne 53957
intro 53958
intro 53959
gen 53960
gen 53961
mp 53901 6628 53962
mp 53867 53963 53948
intro 53964
mp 53904 53949 53965
intro 53966
mp 53907 53908 53967
intro 53968
mp 53852 53853 53969
intro 53970
mp 1663 53818 53971
intro 53972
mp 852 6628 7160
intro 53974
dne 53975
mp 758 11647 53976
mp 7924 53977 9179
intro 53978
mp 845 53979 36091
intro 53980
intro 53981
gen 53982
mp 1633 53973 53983
intro 53984
spec 1623 1 6628
spec 1622 51 53986
mp 1628 53987 6628
mp 97 53988 41482
intro 53989
gen 53990
mp 1630 53985 53991
intro 53992
imp 207 136
imp 796 53994
spec 991 5 6628
spec 53995 1 53996
mp 792 53997 6628
mp 207 53998 6628
mp 123 7179 53999
spec 991 1 6628
spec 990 5 54001
mp 298 54002 6628
mp 984 54003 6628
mp 219 54000 54004
mp 119 6628 54005
intro 54006
subst 119 0 5 14553 6628
intro 54008
= 48 17
imp 54010 89
all 54011
imp 54012 89
spec 981 5 6628
subst 446 1 0 6628 6628
mp 54013 54014 54015
mp 983 54009 54016
subst 847 1 5 54017 6731
mp 119 6628 54018
intro 54019
mp 207 54007 54020
intro 54021
dne 54022
mp 119 6628 54023
intro 54024
subst 3524 0 1 7972 6628
intro 54026
spec 981 1 6628
subst 298 5 0 6628 6628
mp 980 54028 54029
mp 206 54027 54030
mp 119 6628 54031
intro 54032
mp 984 54025 54033
intro 54034
dne 54035
intro 54036
intro 54037
gen 54038
gen 54039
mp 1624 53993 54040
intro 54041
+ 3627 1
= 54043 5
imp 54044 89
all 54045
imp 54046 89
= 184 3627
imp 54048 89
all 54049
imp 54050 89
= 695 32214
imp 54052 89
all 54053
imp 54054 89
= 46551 5
imp 54056 89
all 54057
imp 54058 89
imp 54059 7851
imp 54055 54060
spec 48948 11346 48949
spec 54061 1 54062
= 50702 3627
imp 54064 89
all 54065
imp 54066 89
= 695 50746
imp 54068 89
all 54069
imp 54070 89
imp 50755 7851
imp 54071 54072
spec 48948 1121 48949
spec 54073 11346 54074
= 6 1121
imp 26510 7851
spec 125 6 6628
spec 54077 1121 54078
= 1 50697
= 50697 1
= 50697 208
refl 1121
law 54083
subst 54082 1120 5 47970 54084
subst 54081 6 9863 26527 54085
subst 54081 9863 11835 26511 54086
subst 54080 1121 11835 54087 54084
subst 26510 11835 1121 54088 26528
mp 54076 54079 54089
mp 50701 54075 54090
= 26958 3627
imp 54092 89
all 54093
imp 54094 89
= 50747 37168
imp 54096 89
all 54097
imp 54098 89
imp 44272 50755
imp 54099 54100
+ 53193 1
= 54102 17
imp 54103 89
all 54104
imp 54105 89
= 54102 5
imp 54107 89
all 54108
imp 54109 89
imp 123 54110
imp 54106 54111
all 54112
spec 140 1121 6628
spec 54113 3415 54114
spec 54101 11346 54115
= 50747 10671
imp 54117 89
all 54118
imp 54119 89
imp 136 54120
imp 523 54121
imp 2674 54122
= 50702 5523
imp 54124 89
all 54125
imp 54126 89
imp 123 54127
imp 255 54128
imp 3711 54129
all 54130
spec 50785 142 50786
spec 54131 5 54132
spec 54123 5 54133
mp 1611 54134 6628
imp 2507 259
imp 7407 259
all 54137
spec 1321 142 6628
mp 1611 30638 6628
mp 1598 54139 54140
spec 54138 127 54141
spec 54136 5 54142
mp 1572 54143 6628
mp 255 54135 54144
mp 41854 54145 41872
mp 50739 54116 54146
= 3415 11346
spec 44323 11346 44324
mp 54148 54149 50446
mp 54095 54147 54150
mp 54067 54091 54151
mp 54051 54063 54152
s 32217
+ 54154 1
= 54155 10389
imp 54156 89
all 54157
imp 54158 89
+ 10394 32217
= 17 54160
imp 54161 89
all 54162
imp 54163 89
imp 54164 89
imp 54159 54165
imp 54166 89
imp 54167 89
imp 10386 54168
imp 54169 89
imp 54170 89
imp 1134 54171
imp 54172 89
imp 54173 89
all 54174
imp 54175 89
imp 54176 89
all 54177
imp 54178 89
s 41533
+ 54180 1
= 54181 9661
imp 54182 89
all 54183
imp 54184 89
+ 9666 41533
= 17 54186
imp 54187 89
all 54188
imp 54189 89
imp 54190 89
imp 54185 54191
imp 54192 89
imp 54193 89
imp 10417 54194
imp 54195 89
imp 54196 89
imp 1134 54197
imp 54198 89
imp 54199 89
all 54200
imp 54201 89
imp 54202 89
all 54203
imp 54204 89
imp 2548 54059
imp 54205 54206
imp 2877 54207
imp 7274 54208
imp 4608 2649
all 54210
all 54211
imp 54212 50189
imp 54213 89
imp 54214 89
imp 1134 54215
imp 54216 89
imp 54217 89
all 54218
imp 54219 89
imp 54220 89
all 54221
imp 54222 89
imp 2663 123
imp 54223 54224
imp 15245 54225
imp 5488 54226
all 54227
imp 3134 3747
all 54229
all 54230
imp 54231 3154
imp 54232 89
imp 54233 89
imp 1134 54234
imp 54235 89
imp 54236 89
all 54237
imp 54238 89
imp 54239 89
all 54240
imp 54241 89
imp 3961 123
imp 54242 54243
imp 8583 54244
imp 10625 54245
all 54246
all 54247
imp 5845 123
imp 7322 54249
imp 147 54250
imp 17722 54251
all 54252
all 54253
all 54254
spec 1606 142 6628
spec 54255 313 54256
spec 54248 17 54257
spec 54228 11346 54258
spec 54209 1 54259
mp 1598 54260 54140
mp 937 54261 6628
= 27079 9661
imp 54263 89
all 54264
imp 54265 89
+ 9666 10866
= 17 54267
imp 54268 89
all 54269
imp 54270 89
imp 54271 89
imp 54266 54272
imp 54273 89
imp 54274 89
imp 10417 54275
imp 54276 89
imp 54277 89
imp 1134 54278
imp 54279 89
imp 54280 89
all 54281
imp 54282 89
imp 54283 89
all 54284
imp 54285 89
imp 2507 54286
imp 1193 2649
all 54288
all 54289
= 9047 1215
imp 54291 89
all 54292
imp 54293 89
+ 1220 9045
= 17 54295
imp 54296 89
all 54297
imp 54298 89
imp 54299 89
imp 54294 54300
imp 54301 89
imp 54302 89
imp 54290 54303
imp 54304 89
imp 54305 89
imp 1134 54306
imp 54307 89
imp 54308 89
all 54309
imp 54310 89
imp 54311 89
all 54312
imp 54313 89
imp 7407 54314
all 54315
spec 1425 142 6628
spec 54316 127 54317
spec 54287 5 54318
mp 1572 54319 6628
mp 54179 54262 54320
mp 1586 54321 6628
mp 54047 54153 54322
intro 54323
intro 54324
intro 54325
intro 54326
gen 54327
gen 54328
gen 54329
gen 54330
gen 54331
mp 1620 54042 54332
intro 54333
imp 2548 796
imp 10140 54335
imp 5925 54336
= 1791 394
imp 54338 89
all 54339
imp 54340 89
imp 2663 792
imp 6701 54342
imp 54341 54343
all 54344
imp 7014 2110
imp 54346 89
imp 54347 89
imp 1134 54348
imp 54349 89
imp 54350 89
all 54351
imp 54352 89
imp 54353 89
all 54354
imp 54355 89
imp 54356 7307
imp 23360 54357
all 54358
all 54359
spec 7328 127 7329
spec 54360 17 54361
spec 54345 5 54362
spec 54337 1 54363
mp 147 54364 6628
mp 1572 54365 6628
mp 1586 54366 6628
mp 792 53997 54367
imp 2548 259
mp 1598 54139 6628
spec 54138 17 54370
spec 54369 1 54371
mp 1586 54372 6628
mp 259 34831 54373
mp 7340 54374 7972
intro 54375
mp 207 54368 54376
intro 54377
intro 54378
intro 54379
intro 54380
gen 54381
gen 54382
gen 54383
gen 54384
gen 54385
mp 1607 54334 54386
intro 54387
spec 10487 1 10488
imp 2652 2225
imp 54390 89
imp 54391 89
imp 1134 54392
imp 54393 89
imp 54394 89
all 54395
imp 54396 89
imp 54397 89
all 54398
imp 54399 89
= 40786 2211
imp 54401 89
all 54402
imp 54403 89
+ 2216 37168
= 17 54405
imp 54406 89
all 54407
imp 54408 89
imp 54409 89
imp 54404 54410
imp 54411 89
imp 54412 89
imp 2652 54413
imp 54414 89
imp 54415 89
imp 1134 54416
imp 54417 89
imp 54418 89
all 54419
imp 54420 89
imp 54421 89
all 54422
imp 54423 89
s 47874
+ 54425 1
= 54426 1978
imp 54427 89
all 54428
imp 54429 89
+ 1983 47874
= 17 54431
imp 54432 89
all 54433
imp 54434 89
imp 54435 89
imp 54430 54436
imp 54437 89
imp 54438 89
imp 5145 54439
imp 54440 89
imp 54441 89
imp 1134 54442
imp 54443 89
imp 54444 89
all 54445
imp 54446 89
imp 54447 89
all 54448
imp 54449 89
imp 5156 44055
imp 54450 54451
imp 33420 2110
imp 54453 89
imp 54454 89
imp 1134 54455
imp 54456 89
imp 54457 89
all 54458
imp 54459 89
imp 54460 89
all 54461
imp 54462 89
imp 33431 119
imp 54463 54464
all 54465
imp 8989 1444
imp 54467 89
imp 54468 89
imp 1134 54469
imp 54470 89
imp 54471 89
all 54472
imp 54473 89
imp 54474 89
all 54475
imp 54476 89
imp 9000 119
imp 54477 54478
all 54479
all 54480
spec 1460 542 6628
spec 54481 142 54482
spec 54466 268 54483
spec 54452 17 54484
= 54426 6451
imp 54486 89
all 54487
imp 54488 89
+ 6456 47874
= 17 54490
imp 54491 89
all 54492
imp 54493 89
imp 54494 89
imp 54489 54495
imp 54496 89
imp 54497 89
imp 15201 54498
imp 54499 89
imp 54500 89
imp 1134 54501
imp 54502 89
imp 54503 89
all 54504
imp 54505 89
imp 54506 89
all 54507
imp 54508 89
+ 1933 549
= 184 54510
imp 54511 89
all 54512
imp 54513 89
imp 54514 3747
all 54515
all 54516
s 5495
+ 54518 1
+ 1361 394
s 54520
* 54521 5
s 54522
= 54519 54523
imp 54524 89
all 54525
imp 54526 89
* 1 54523
+ 54528 5495
= 17 54529
imp 54530 89
all 54531
imp 54532 89
imp 54533 89
imp 54527 54534
imp 54535 89
imp 54536 89
imp 54517 54537
imp 54538 89
imp 54539 89
imp 1134 54540
imp 54541 89
imp 54542 89
all 54543
imp 54544 89
imp 54545 89
all 54546
imp 54547 89
imp 3961 54548
imp 33296 5567
all 54550
all 54551
s 10665
+ 54553 1
= 54554 33303
imp 54555 89
all 54556
imp 54557 89
+ 33308 10665
= 17 54559
imp 54560 89
all 54561
imp 54562 89
imp 54563 89
imp 54558 54564
imp 54565 89
imp 54566 89
imp 54552 54567
imp 54568 89
imp 54569 89
imp 1134 54570
imp 54571 89
imp 54572 89
all 54573
imp 54574 89
imp 54575 89
all 54576
imp 54577 89
imp 10093 54578
all 54579
imp 40828 8972
all 54581
all 54582
imp 54583 40849
imp 54584 89
imp 54585 89
imp 1134 54586
imp 54587 89
imp 54588 89
all 54589
imp 54590 89
imp 54591 89
all 54592
imp 54593 89
imp 10528 54594
all 54595
all 54596
imp 10172 54597
spec 33351 394 33352
spec 54598 127 54599
mp 5920 54600 6628
spec 54580 5 54601
spec 54549 1 54602
mp 7407 54603 6628
subst 54509 505 142 6628 54604
mp 54424 54485 54605
mp 54400 54606 6628
= 268 268
= 2363 3415
imp 54609 89
spec 54610 1 6628
mp 54608 54611 41714
intro 54612
subst 2479 268 17 54607 54613
mp 3441 6628 54614
intro 54615
gen 54616
mp 8481 54389 54617
intro 54618
dne 54619
mp 272 6628 54620
intro 54621
gen 54622
mp 146 6628 54623
intro 54624
dne 54625
intro 54626
intro 54627
intro 54628
gen 54629
gen 54630
gen 54631
gen 54632
gen 54633
mp 1594 54388 54634
intro 54635
imp 1193 1477
all 54637
all 54638
imp 54639 1229
imp 54640 89
imp 54641 89
imp 1134 54642
imp 54643 89
imp 54644 89
all 54645
imp 54646 89
imp 54647 89
all 54648
imp 54649 89
+ 720 1189
= 184 54651
imp 54652 89
all 54653
imp 54654 89
imp 54655 1477
all 54656
all 54657
+ 542 591
s 54659
* 54660 5
s 54661
= 1502 54662
imp 54663 89
all 54664
imp 54665 89
* 1 54662
+ 54667 1500
= 17 54668
imp 54669 89
all 54670
imp 54671 89
imp 54672 89
imp 54666 54673
imp 54674 89
imp 54675 89
imp 54658 54676
imp 54677 89
imp 54678 89
imp 1134 54679
imp 54680 89
imp 54681 89
all 54682
imp 54683 89
imp 54684 89
all 54685
imp 54686 89
imp 54650 54687
all 54688
imp 1533 54689
all 54690
= 184 23127
imp 54692 89
all 54693
imp 54694 89
imp 54695 1260
all 54696
all 54697
* 12451 5
s 54699
= 33227 54700
imp 54701 89
all 54702
imp 54703 89
* 1 54700
+ 54705 3509
= 17 54706
imp 54707 89
all 54708
imp 54709 89
imp 54710 89
imp 54704 54711
imp 54712 89
imp 54713 89
imp 54698 54714
imp 54715 89
imp 54716 89
imp 1134 54717
imp 54718 89
imp 54719 89
all 54720
imp 54721 89
imp 54722 89
all 54723
imp 54724 89
imp 10301 54725
all 54726
ind 1533
= 184 37352
imp 54729 89
all 54730
imp 54731 89
imp 54732 1477
all 54733
all 54734
* 30072 5
s 54736
= 695 54737
imp 54738 89
all 54739
imp 54740 89
* 1 54737
+ 54742 127
= 17 54743
imp 54744 89
all 54745
imp 54746 89
imp 54747 89
imp 54741 54748
imp 54749 89
imp 54750 89
imp 54735 54751
imp 54752 89
imp 54753 89
imp 1134 54754
imp 54755 89
imp 54756 89
all 54757
imp 54758 89
imp 54759 89
all 54760
imp 54761 89
spec 53 5 6628
subst 1068 51 1 10325 54763
subst 11543 59 5 54764 11548
= 1807 6451
imp 54766 89
all 54767
imp 54768 89
+ 6456 394
= 17 54770
imp 54771 89
all 54772
imp 54773 89
imp 54774 89
imp 54769 54775
imp 54776 89
imp 54777 89
imp 9126 54778
imp 54779 89
imp 54780 89
imp 1134 54781
imp 54782 89
imp 54783 89
all 54784
imp 54785 89
imp 54786 89
all 54787
imp 54788 89
= 1 23309
refl 26514
law 54791
subst 54790 26514 17 26565 54792
subst 54789 17 26514 54793 6628
subst 54762 5 59 54765 54794
intro 54795
gen 54796
mp 54727 54728 54797
= 5 42825
imp 54799 89
imp 2472 54800
imp 54801 89
imp 54802 89
all 54803
imp 5436 2458
all 54805
all 54806
imp 54807 5455
imp 54808 89
imp 54809 89
imp 1134 54810
imp 54811 89
imp 54812 89
all 54813
imp 54814 89
imp 54815 89
all 54816
imp 54817 89
= 5 25657
imp 54819 89
imp 5285 54820
imp 54821 89
imp 54822 89
all 54823
imp 54824 89
imp 54818 54825
imp 54290 1229
imp 54827 89
imp 54828 89
imp 1134 54829
imp 54830 89
imp 54831 89
all 54832
imp 54833 89
imp 54834 89
all 54835
imp 54836 89
= 5 25682
imp 54838 89
imp 3961 54839
imp 54840 89
imp 54841 89
all 54842
imp 54843 89
imp 54837 54844
all 54845
spec 1301 142 6628
spec 54846 5 54847
spec 54826 1 54848
mp 54650 54849 6628
+ 1361 1783
= 184 54851
imp 54852 89
all 54853
imp 54854 89
imp 54855 2458
all 54856
all 54857
+ 549 593
s 54859
* 54860 5
s 54861
= 27250 54862
imp 54863 89
all 54864
imp 54865 89
* 1 54862
+ 54867 27248
= 17 54868
imp 54869 89
all 54870
imp 54871 89
imp 54872 89
imp 54866 54873
imp 54874 89
imp 54875 89
imp 54858 54876
imp 54877 89
imp 54878 89
imp 1134 54879
imp 54880 89
imp 54881 89
all 54882
imp 54883 89
imp 54884 89
all 54885
imp 54886 89
+ 1797 1976
= 184 54888
imp 54889 89
all 54890
imp 54891 89
imp 54892 2649
all 54893
all 54894
s 54651
* 54896 5
s 54897
= 695 54898
imp 54899 89
all 54900
imp 54901 89
* 1 54898
+ 54903 127
= 17 54904
imp 54905 89
all 54906
imp 54907 89
imp 54908 89
imp 54902 54909
imp 54910 89
imp 54911 89
imp 54895 54912
imp 54913 89
imp 54914 89
imp 1134 54915
imp 54916 89
imp 54917 89
all 54918
imp 54919 89
imp 54920 89
all 54921
imp 54922 89
* 268 394
* 3415 542
= 54925 1
* 127 42825
* 142 1139
= 54928 2363
subst 1043 5 42825 6628 7589
refl 54927
law 54931
subst 54929 42825 5 54930 54932
* 1 1396
= 1 54928
= 54928 1
* 1291 394
spec 40957 394 40958
= 54925 25657
refl 54924
law 54940
subst 54939 268 1291 40963 54941
= 1 54925
spec 36783 394 40968
subst 54943 54924 54927 54944 54941
subst 54936 54924 54937 54942 54945
subst 54936 54937 54934 54938 54946
subst 54935 54927 54934 54947 54932
subst 54926 54937 54934 54938 54942
subst 54926 54934 54927 54948 54949
subst 54926 54927 163 54933 54950
* 47874 1361
s 54952
+ 54953 1
= 54954 6451
imp 54955 89
all 54956
imp 54957 89
+ 6456 54952
= 17 54959
imp 54960 89
all 54961
imp 54962 89
imp 54963 89
imp 54958 54964
imp 54965 89
imp 54966 89
imp 15103 54967
imp 54968 89
imp 54969 89
imp 1134 54970
imp 54971 89
imp 54972 89
all 54973
imp 54974 89
imp 54975 89
all 54976
imp 54977 89
+ 142 183
= 28003 1
+ 51 28358
+ 394 313
= 1 54982
= 54982 1
+ 142 25874
+ 394 6197
= 54986 1
+ 51 148
+ 51 1931
= 54989 246
refl 54988
law 54991
subst 54990 148 28358 34854 54992
spec 26119 17 26120
subst 54987 54988 54981 54993 54994
= 54982 2528
refl 54979
law 54997
subst 54996 183 25874 26575 54998
subst 54984 54985 54981 54995 54999
subst 54983 54979 54981 55000 54998
+ 28358 51
+ 127 394
+ 55003 51
= 55004 1
+ 17 9910
spec 31961 142 31967
+ 17 12422
+ 127 12438
= 55009 128
refl 55008
law 55011
subst 55010 12422 9910 12443 55012
+ 55003 1
+ 127 2528
= 55014 55015
spec 31998 142 31999
spec 55016 51 55017
subst 55005 55008 55006 55013 55018
subst 55005 55006 54981 55007 55019
s 28358
= 1 55004
+ 28358 0
s 55023
+ 55003 0
s 55025
= 55026 208
add0 28358
law 55028
refl 55024
law 55030
subst 55027 55023 28358 55029 55031
addS 28358 0
law 55033
subst 55005 55024 55021 55032 55034
refl 55002
law 55036
subst 55022 55002 55021 55035 55037
= 28003 208
refl 5359
law 55040
subst 55039 148 28358 34854 55041
subst 54980 55021 55002 55038 55042
subst 54980 55002 54981 55020 55043
subst 54980 54981 54979 55001 55044
imp 4896 2458
all 55046
all 55047
= 40786 4903
imp 55049 89
all 55050
imp 55051 89
+ 4908 37168
= 17 55053
imp 55054 89
all 55055
imp 55056 89
imp 55057 89
imp 55052 55058
imp 55059 89
imp 55060 89
imp 55048 55061
imp 55062 89
imp 55063 89
imp 1134 55064
imp 55065 89
imp 55066 89
all 55067
imp 55068 89
imp 55069 89
all 55070
imp 55071 89
imp 33079 2649
all 55073
all 55074
imp 55075 33099
imp 55076 89
imp 55077 89
imp 1134 55078
imp 55079 89
imp 55080 89
all 55081
imp 55082 89
imp 55083 89
all 55084
imp 55085 89
s 33075
= 184 55087
imp 55088 89
all 55089
imp 55090 89
imp 55091 2649
all 55092
all 55093
s 33083
* 55095 5
s 55096
= 9047 55097
imp 55098 89
all 55099
imp 55100 89
* 1 55097
+ 55102 9045
= 17 55103
imp 55104 89
all 55105
imp 55106 89
imp 55107 89
imp 55101 55108
imp 55109 89
imp 55110 89
imp 55094 55111
imp 55112 89
imp 55113 89
imp 1134 55114
imp 55115 89
imp 55116 89
all 55117
imp 55118 89
imp 55119 89
all 55120
imp 55121 89
imp 55086 55122
spec 9104 148 9105
spec 55123 268 55124
= 54519 33085
imp 55126 89
all 55127
imp 55128 89
+ 33090 5495
= 17 55130
imp 55131 89
all 55132
imp 55133 89
imp 55134 89
imp 55129 55135
imp 55136 89
imp 55137 89
imp 55075 55138
imp 55139 89
imp 55140 89
imp 1134 55141
imp 55142 89
imp 55143 89
all 55144
imp 55145 89
imp 55146 89
all 55147
imp 55148 89
imp 5285 55149
spec 55150 1 6628
mp 2472 55151 6628
mp 55072 55125 55152
subst 54978 5359 54979 55045 55153
subst 54923 54924 163 54951 55154
intro 55155
mp 54799 6628 6628
intro 55157
intro 55158
mp 54801 6628 55159
intro 55160
dne 55161
mp 54799 55156 55162
intro 55163
mp 2472 6628 6628
intro 55165
intro 55166
mp 54801 6628 55167
intro 55168
dne 55169
mp 2472 55164 55170
intro 55171
mp 54802 55172 6628
mp 54887 6628 55173
intro 55174
gen 55175
mp 54804 54850 55176
intro 55177
dne 55178
intro 55179
gen 55180
intro 55181
gen 55182
mp 54691 54798 55183
intro 55184
gen 55185
gen 55186
gen 55187
mp 1538 54636 55188
intro 55189
imp 5466 119
imp 11400 55191
all 55192
all 55193
imp 1459 55194
all 55195
imp 10262 2249
imp 55197 89
imp 55198 89
imp 1134 55199
imp 55200 89
imp 55201 89
all 55202
imp 55203 89
imp 55204 89
all 55205
imp 55206 89
imp 10273 119
imp 55207 55208
all 55209
all 55210
ind 1459
subst 847 1 51 10342 6731
spec 10339 5 10340
mp 55207 55214 6628
subst 3524 51 1 55213 55215
intro 55216
intro 55217
gen 55218
gen 55219
mp 55211 55212 55220
= 17 4889
imp 55222 89
imp 2781 55223
imp 55224 89
imp 55225 89
all 55226
imp 2507 54800
imp 55228 89
imp 55229 89
all 55230
imp 55231 89
imp 11411 55232
imp 27077 1229
imp 55234 89
imp 55235 89
imp 1134 55236
imp 55237 89
imp 55238 89
all 55239
imp 55240 89
imp 55241 89
all 55242
imp 55243 89
imp 2708 54820
imp 55245 89
imp 55246 89
all 55247
imp 55248 89
imp 55244 55249
all 55250
spec 1301 127 6628
spec 55251 17 55252
spec 55233 5 55253
mp 11400 55254 6628
= 17 42825
imp 55256 89
imp 2507 55257
imp 55258 89
imp 55259 89
all 55260
imp 4573 54820
imp 55262 89
imp 55263 89
all 55264
imp 55265 89
imp 10441 55266
spec 54846 127 54847
spec 55267 5 55268
mp 10414 55269 6628
= 25740 1
mp 55256 6628 6628
intro 55272
intro 55273
mp 55258 6628 55274
intro 55275
dne 55276
subst 2762 17 42825 55277 8838
= 25740 25657
imp 4562 2827
imp 55280 89
imp 55281 89
imp 1134 55282
imp 55283 89
imp 55284 89
all 55285
imp 55286 89
imp 55287 89
all 55288
imp 55289 89
imp 4573 3524
imp 55290 55291
imp 10172 119
imp 54356 55293
all 55294
spec 55295 5 6628
spec 55292 1 55296
= 127 1323
imp 55298 89
imp 11425 55299
mp 11425 6628 6628
intro 55301
intro 55302
mp 55300 6628 55303
intro 55304
dne 55305
mp 11425 55297 55306
mp 2507 6628 6628
intro 55308
intro 55309
mp 55258 6628 55310
intro 55311
dne 55312
mp 2507 55307 55313
subst 55279 5 1 55314 33187
subst 55271 42825 17 55278 55315
mp 55298 6628 6628
intro 55317
intro 55318
mp 55300 6628 55319
intro 55320
dne 55321
subst 10054 1323 17 55316 55322
mp 33902 6628 55323
intro 55324
gen 55325
mp 55261 55270 55326
intro 55327
dne 55328
mp 37 6628 55329
intro 55330
gen 55331
mp 55227 55255 55332
intro 55333
dne 55334
intro 55335
intro 55336
gen 55337
gen 55338
intro 55339
gen 55340
mp 55196 55221 55341
gen 55342
mp 1461 55190 55343
intro 55344
imp 1240 89
all 55346
imp 55347 89
imp 1429 55348
all 55349
imp 1185 89
all 55351
imp 55352 89
ind 1429
spec 55351 51 6628
mp 1353 55355 32422
intro 55356
mp 55353 55354 55357
imp 5466 89
all 55359
imp 55360 89
spec 55359 2549 6628
s 32214
+ 55363 1
= 55364 5441
imp 55365 89
all 55366
imp 55367 89
+ 5446 32214
= 17 55369
imp 55370 89
all 55371
imp 55372 89
imp 55373 89
imp 55368 55374
imp 55375 89
imp 55376 89
imp 5439 55377
imp 55378 89
imp 55379 89
imp 1134 55380
imp 55381 89
imp 55382 89
all 55383
imp 55384 89
imp 55385 89
all 55386
imp 55387 89
imp 1290 55388
= 27049 1215
imp 55390 89
all 55391
imp 55392 89
+ 1220 25757
= 17 55394
imp 55395 89
all 55396
imp 55397 89
imp 55398 89
imp 55393 55399
imp 55400 89
imp 55401 89
imp 54639 55402
imp 55403 89
imp 55404 89
imp 1134 55405
imp 55406 89
imp 55407 89
all 55408
imp 55409 89
imp 55410 89
all 55411
imp 55412 89
imp 1491 55413
all 55414
spec 1425 17 6628
spec 55415 5 55416
spec 55389 1 55417
mp 1317 55418 6628
mp 1422 55362 55419
intro 55420
mp 55361 6628 55421
intro 55422
gen 55423
mp 1428 6628 55424
intro 55425
dne 55426
intro 55427
gen 55428
mp 55350 55358 55429
gen 55430
mp 1431 55345 55431
intro 55432
s 32443
+ 55434 1
= 55435 10389
imp 55436 89
all 55437
imp 55438 89
+ 10394 32443
= 17 55440
imp 55441 89
all 55442
imp 55443 89
imp 55444 89
imp 55439 55445
imp 55446 89
imp 55447 89
imp 10386 55448
imp 55449 89
imp 55450 89
imp 1134 55451
imp 55452 89
imp 55453 89
all 55454
imp 55455 89
imp 55456 89
all 55457
imp 55458 89
imp 55447 53038
imp 55460 89
imp 55461 89
all 55462
imp 55463 89
imp 55464 89
all 55465
spec 53058 3632 53084
s 32468
+ 55468 1
= 55469 9661
imp 55470 89
all 55471
imp 55472 89
+ 9666 32468
= 17 55474
imp 55475 89
all 55476
imp 55477 89
imp 55478 89
imp 55473 55479
imp 55480 89
imp 55481 89
imp 10417 55482
imp 55483 89
imp 55484 89
imp 1134 55485
imp 55486 89
imp 55487 89
all 55488
imp 55489 89
imp 55490 89
all 55491
imp 55492 89
s 32599
+ 55494 1
= 55495 4614
imp 55496 89
all 55497
imp 55498 89
+ 4619 32599
= 17 55500
imp 55501 89
all 55502
imp 55503 89
imp 55504 89
imp 55499 55505
imp 55506 89
imp 55507 89
imp 54212 55508
imp 55509 89
imp 55510 89
imp 1134 55511
imp 55512 89
imp 55513 89
all 55514
imp 55515 89
imp 55516 89
all 55517
imp 55518 89
= 394 2450
imp 55520 89
all 55521
imp 55522 89
imp 55523 89
imp 2449 55524
imp 55525 89
imp 52376 55526
imp 9655 55527
all 55528
all 55529
= 127 55474
imp 55531 89
all 55532
imp 55533 89
imp 55534 89
imp 55473 55535
imp 55536 89
imp 55537 89
imp 55530 55538
imp 55539 89
imp 55540 89
imp 53146 55541
imp 55542 89
imp 55543 89
all 55544
imp 55545 89
spec 55517 5 6628
spec 55544 1 6628
= 1464 53218
imp 55549 89
all 55550
imp 55551 89
+ 53223 1462
= 542 55553
imp 55554 89
all 55555
imp 55556 89
imp 55557 89
imp 55552 55558
imp 55559 89
spec 53271 32848 53275
mp 53235 55561 53284
= 2445 53241
imp 55563 89
all 55564
imp 55565 89
+ 53246 2443
= 549 55567
imp 55568 89
all 55569
imp 55570 89
imp 55571 89
imp 55566 55572
imp 55573 89
imp 53300 55574
imp 42507 55575
= 2636 53316
imp 55577 89
all 55578
imp 55579 89
+ 53321 2634
= 720 55581
imp 55582 89
all 55583
imp 55584 89
imp 55585 89
imp 55580 55586
imp 55587 89
imp 729 55588
imp 1972 55589
all 55590
spec 55591 5 6628
spec 55576 1 55592
mp 1542 55593 6628
mp 53033 55594 53490
mp 55560 55562 55595
intro 55596
mp 1542 55597 53501
mp 1476 6628 55598
intro 55599
* 17 1797
s 55601
+ 55602 1
= 55603 53509
imp 55604 89
all 55605
imp 55606 89
+ 53514 55601
= 394 55608
imp 55609 89
all 55610
imp 55611 89
imp 55612 89
imp 55607 55613
imp 55614 89
= 2445 53526
imp 55616 89
all 55617
imp 55618 89
+ 53531 2443
= 394 55620
imp 55621 89
all 55622
imp 55623 89
imp 55624 89
imp 55619 55625
imp 55626 89
subst 55627 542 1 53720 6628
subst 55615 549 5 53523 55628
mp 1476 6628 55629
intro 55630
mp 53216 55600 55631
intro 55632
dne 55633
intro 55634
intro 55635
gen 55636
gen 55637
mp 10386 6628 55638
mp 55447 55639 6628
intro 55640
mp 55450 53214 55641
intro 55642
mp 55453 55548 55643
intro 55644
mp 55546 55547 55645
intro 55646
intro 55647
mp 55460 6628 53744
intro 55649
dne 55650
mp 53037 55648 55651
intro 55652
mp 55447 6628 6628
intro 55654
intro 55655
mp 55460 6628 55656
intro 55657
dne 55658
mp 55447 55653 55659
intro 55660
mp 55461 55661 6628
mp 55519 6628 55662
intro 55663
gen 55664
mp 55463 6628 55665
intro 55666
dne 55667
mp 55493 6628 55668
intro 55669
gen 55670
mp 55466 55467 55671
intro 55672
dne 55673
intro 55674
mp 1307 6628 53774
intro 55676
dne 55677
mp 709 55675 55678
intro 55679
mp 1305 6628 6628
intro 55681
intro 55682
mp 1307 6628 55683
intro 55684
dne 55685
mp 1305 55680 55686
intro 55687
mp 1308 6628 6628
intro 55689
intro 55690
mp 1310 6628 55691
intro 55692
dne 55693
mp 1308 55688 55694
intro 55695
mp 1310 6628 52756
intro 55697
dne 55698
mp 1134 55696 55699
intro 55700
mp 1311 55701 6628
mp 55459 6628 55702
intro 55703
gen 55704
mp 1313 6628 55705
intro 55706
dne 55707
mp 27009 6628 55708
intro 55709
gen 55710
mp 1316 6628 55711
intro 55712
dne 55713
intro 55714
gen 55715
gen 55716
gen 55717
mp 1426 55433 55718
intro 55719
s 31822
= 7 55721
imp 55722 89
all 55723
imp 55724 89
* 1 55721
+ 55726 5
= 720 55727
imp 55728 89
all 55729
imp 55730 89
imp 55731 89
imp 55725 55732
imp 55733 89
imp 55734 89
all 55735
imp 1370 89
all 55737
imp 55738 89
= 1797 348
imp 55740 89
all 55741
imp 55742 89
imp 55743 89
imp 337 55744
imp 55745 89
imp 55746 89
all 55747
imp 55748 89
all 55749
spec 365 542 6628
spec 55750 394 55751
spec 55739 5 55752
= 184 55721
imp 55754 89
all 55755
imp 55756 89
+ 55726 17
= 720 55758
imp 55759 89
all 55760
imp 55761 89
imp 55762 89
imp 55757 55763
imp 55764 89
* 591 720
s 55766
= 7 55767
imp 55768 89
all 55769
imp 55770 89
* 1 55767
+ 55772 5
= 1361 55773
imp 55774 89
all 55775
imp 55776 89
imp 55777 89
imp 55771 55778
imp 55779 89
* 591 542
s 55781
= 184 55782
imp 55783 89
all 55784
imp 55785 89
* 1 55782
+ 55787 17
= 549 55788
imp 55789 89
all 55790
imp 55791 89
imp 55792 89
imp 55786 55793
imp 55794 89
= 7 55782
imp 55796 89
all 55797
imp 55798 89
+ 55787 5
= 549 55800
imp 55801 89
all 55802
imp 55803 89
imp 55804 89
imp 55799 55805
imp 55806 89
imp 55807 119
imp 55795 55808
* 593 549
s 55810
= 184 55811
imp 55812 89
all 55813
imp 55814 89
* 1 55811
+ 55816 17
= 720 55817
imp 55818 89
all 55819
imp 55820 89
imp 55821 89
imp 55815 55822
imp 55823 89
= 7 55811
imp 55825 89
all 55826
imp 55827 89
+ 55816 5
= 720 55829
imp 55830 89
all 55831
imp 55832 89
imp 55833 89
imp 55828 55834
imp 55835 89
imp 55836 119
imp 55824 55837
all 55838
* 313 720
s 55840
= 184 55841
imp 55842 89
all 55843
imp 55844 89
* 1 55841
+ 55846 17
= 1361 55847
imp 55848 89
all 55849
imp 55850 89
imp 55851 89
imp 55845 55852
imp 55853 89
= 7 55841
imp 55855 89
all 55856
imp 55857 89
+ 55846 5
= 1361 55859
imp 55860 89
all 55861
imp 55862 89
imp 55863 89
imp 55858 55864
imp 55865 89
imp 55866 119
imp 55854 55867
all 55868
all 55869
= 1797 492
imp 55871 89
all 55872
imp 55873 89
imp 55874 89
imp 490 55875
imp 55876 89
= 1797 647
imp 55878 89
all 55879
imp 55880 89
imp 55881 89
imp 646 55882
imp 55883 89
imp 55884 119
imp 55877 55885
all 55886
all 55887
all 55888
spec 660 394 6628
spec 55889 142 55890
spec 55870 17 55891
spec 55839 1 55892
spec 55809 5 55893
imp 55780 55807
imp 2976 55895
imp 713 53358
all 55897
spec 55898 17 6628
spec 55896 1 55899
mp 3128 55900 6628
mp 55734 55901 6628
mp 52490 55894 55902
mp 52653 55903 6628
subst 55780 1 5 55904 6628
mp 55765 6628 55905
intro 55906
gen 55907
mp 55736 55753 55908
intro 55909
dne 55910
intro 55911
intro 55912
intro 55913
gen 55914
gen 55915
gen 55916
gen 55917
gen 55918
gen 55919
gen 55920
mp 1395 55720 55921
intro 55922
s 11346
+ 55924 1
= 55925 1144
imp 55926 89
all 55927
imp 55928 89
+ 1149 11346
= 51 55930
imp 55931 89
all 55932
imp 55933 89
imp 55934 89
imp 55929 55935
imp 55936 89
imp 53832 55937
imp 1138 55938
all 55939
all 55940
imp 55941 53844
imp 55942 89
imp 55943 89
imp 53825 55944
imp 55945 89
imp 55946 89
all 55947
imp 55948 89
spec 1351 51 6628
+ 27286 1
= 55951 53884
imp 55952 89
all 55953
imp 55954 89
+ 53889 5467
= 51 55956
imp 55957 89
all 55958
imp 55959 89
imp 55960 89
imp 55955 55961
imp 55962 89
imp 53882 55963
imp 1138 55964
all 55965
all 55966
imp 55967 53902
imp 55968 89
imp 55969 89
imp 53867 55970
imp 55971 89
spec 55947 51 6628
mp 55967 6628 53962
mp 53867 55974 53948
intro 55975
mp 55969 53949 55976
intro 55977
mp 55972 55973 55978
intro 55979
mp 55949 55950 55980
intro 55981
gen 55982
mp 1354 55923 55983
intro 55984
imp 1240 259
all 55986
imp 1319 55987
all 55988
imp 1185 259
all 55990
ind 1319
subst 847 1 51 11334 6731
subst 259 51 1 55993 9800
intro 55994
gen 55995
mp 55991 55992 55996
= 5 4889
imp 55998 89
imp 2781 55999
imp 56000 89
imp 56001 89
all 56002
imp 56003 89
imp 5466 56004
imp 54804 89
imp 54650 56006
all 56007
spec 1301 17 6628
spec 56008 5 56009
spec 56005 1 56010
mp 1240 56011 6628
mp 1292 6628 6628
intro 56013
intro 56014
mp 1294 6628 56015
intro 56016
dne 56017
subst 1043 5 1291 56018 7589
spec 266 1 6628
spec 265 127 56020
imp 2781 259
spec 56022 1 6628
mp 1290 6628 6628
intro 56024
intro 56025
mp 1294 6628 56026
intro 56027
dne 56028
mp 1290 56023 56029
mp 259 56021 56030
mp 389 56031 6628
subst 259 1291 5 56019 56032
mp 255 6628 56033
intro 56034
gen 56035
mp 1297 56012 56036
intro 56037
dne 56038
intro 56039
gen 56040
intro 56041
gen 56042
mp 55989 55997 56043
intro 56044
gen 56045
mp 1322 55985 56046
intro 56047
imp 55227 89
= 127 42825
imp 56050 89
imp 2507 56051
imp 56052 89
imp 56053 89
all 56054
imp 56055 89
= 142 25657
imp 56057 89
imp 4573 56058
imp 56059 89
imp 56060 89
all 56061
imp 56062 89
spec 56061 1 6628
= 542 1469
imp 56065 89
all 56066
imp 56067 89
imp 56068 89
imp 1468 56069
imp 56070 89
imp 52405 56071
imp 1542 56072
all 56073
all 56074
imp 56075 52429
imp 56076 89
imp 56077 89
imp 52398 56078
imp 56079 89
imp 56080 89
all 56081
imp 56082 89
spec 2505 17 6628
= 1247 52453
imp 56085 89
all 56086
imp 56087 89
+ 52458 1245
= 394 56089
imp 56090 89
all 56091
imp 56092 89
imp 56093 89
imp 56088 56094
imp 56095 89
imp 1385 56096
imp 1244 56097
all 56098
all 56099
imp 56100 52368
imp 56101 89
imp 56102 89
imp 52451 56103
imp 56104 89
spec 56081 5 6628
= 1464 52492
imp 56107 89
all 56108
imp 56109 89
+ 52497 1462
= 542 56111
imp 56112 89
all 56113
imp 56114 89
imp 56115 89
imp 56110 56116
imp 56117 89
imp 52490 56118
imp 45247 56119
= 2445 52509
imp 56121 89
all 56122
imp 56123 89
+ 52514 2443
= 549 56125
imp 56126 89
all 56127
imp 56128 89
imp 56129 89
imp 56124 56130
imp 56131 89
imp 558 56132
imp 9655 56133
all 56134
spec 56135 5 6628
spec 56120 1 56136
mp 5436 56137 52538
mp 1385 56138 6628
intro 56139
intro 56140
gen 56141
gen 56142
mp 56100 6628 56143
mp 52367 56144 6628
intro 56145
mp 56102 52477 56146
intro 56147
mp 56105 56106 56148
intro 56149
mp 56083 56084 56150
intro 56151
mp 2507 6628 56152
= 1141 52557
imp 56154 89
all 56155
imp 56156 89
+ 52562 1139
= 127 56158
imp 56159 89
all 56160
imp 56161 89
imp 56162 89
imp 56157 56163
imp 56164 89
spec 52611 42825 52680
mp 52582 56166 6628
= 1196 52584
imp 56168 89
all 56169
imp 56170 89
+ 52589 1194
= 142 56172
imp 56173 89
all 56174
imp 56175 89
imp 56176 89
imp 56171 56177
imp 56178 89
imp 52696 56179
imp 34008 56180
imp 5436 56097
all 56182
spec 56183 142 6628
spec 56181 1 56184
mp 34004 56185 12409
mp 52367 56186 6628
mp 56165 56167 56187
mp 56050 56153 56188
intro 56189
mp 56053 56064 56190
intro 56191
mp 56063 6628 56192
intro 56193
gen 56194
mp 52369 52383 56195
intro 56196
dne 56197
intro 56198
mp 1230 6628 52732
intro 56200
dne 56201
mp 1228 56199 56202
intro 56203
mp 1212 6628 6628
intro 56205
intro 56206
mp 1230 6628 56207
intro 56208
dne 56209
mp 1212 56204 56210
intro 56211
mp 1231 6628 6628
intro 56213
intro 56214
mp 1233 6628 56215
intro 56216
dne 56217
mp 1231 56212 56218
intro 56219
mp 1233 6628 52756
intro 56221
dne 56222
mp 1134 56220 56223
intro 56224
mp 1234 56225 6628
mp 56056 6628 56226
intro 56227
gen 56228
mp 1236 6628 56229
intro 56230
dne 56231
mp 56049 6628 56232
intro 56233
gen 56234
mp 1239 6628 56235
intro 56236
dne 56237
intro 56238
gen 56239
gen 56240
gen 56241
mp 1302 56048 56242
intro 56243
mp 1175 6628 52863
intro 56245
dne 56246
mp 1173 52860 56247
intro 56248
mp 1161 6628 6628
intro 56250
intro 56251
mp 1175 6628 56252
intro 56253
dne 56254
mp 1161 56249 56255
intro 56256
mp 1176 6628 6628
intro 56258
intro 56259
mp 1178 6628 56260
intro 56261
dne 56262
mp 1176 56257 56263
intro 56264
mp 1178 6628 52756
intro 56266
dne 56267
mp 1134 56265 56268
intro 56269
mp 1179 56270 6628
mp 6412 6628 56271
intro 56272
gen 56273
mp 1181 6628 56274
intro 56275
dne 56276
mp 843 6628 56277
intro 56278
gen 56279
mp 1184 6628 56280
intro 56281
dne 56282
intro 56283
gen 56284
gen 56285
mp 1188 56244 56286
intro 56287
mp 769 6628 6628
mp 788 6628 6628
mp 842 6628 6628
mp 1086 6628 6628
mp 1107 56292 6628
intro 56293
mp 1110 56291 56294
intro 56295
mp 1113 56290 56296
intro 56297
mp 1116 56289 56298
intro 56299
mp 1119 56288 56300
intro 56301
mp 446 8129 7809
intro 56303
intro 56304
intro 56305
gen 56306
mp 1089 7158 56307
intro 56308
mp 1092 7788 56309
intro 56310
mp 1061 56311 7824
intro 56312
mp 298 56313 7829
intro 56314
mp 1101 56315 7834
intro 56316
mp 758 56317 7839
intro 56318
mp 1104 56319 6628
intro 56320
gen 56321
gen 56322
mp 1107 56302 56323
intro 56324
mp 758 6628 53976
mp 298 7137 6628
mp 758 56327 6628
mp 409 56328 6628
mp 1049 56329 6628
intro 56330
intro 56331
intro 56332
gen 56333
mp 1089 56326 56334
intro 56335
intro 56336
mp 1093 6628 56337
mp 758 11640 6628
mp 854 56339 6628
spec 1073 1 6628
mp 758 56341 6628
mp 409 56342 6628
mp 298 56343 6628
intro 56344
mp 409 56345 11686
intro 56346
mp 758 56347 11691
intro 56348
mp 995 56349 11699
intro 56350
mp 298 56351 11704
intro 56352
mp 998 56353 6628
mp 89 6628 56354
intro 56355
gen 56356
mp 1000 56340 56357
intro 56358
dne 56359
intro 56360
dne 56361
intro 56362
mp 1089 6628 6628
intro 56364
intro 56365
mp 1091 6628 56366
intro 56367
dne 56368
mp 1089 56363 56369
intro 56370
mp 1091 6628 7160
intro 56372
dne 56373
mp 758 56371 56374
intro 56375
mp 1092 56376 6628
intro 56377
mp 1094 56338 56378
intro 56379
gen 56380
mp 1098 56325 56381
intro 56382
mp 1071 6628 7129
spec 866 17 7136
mp 446 56385 6628
mp 758 56386 6628
mp 453 56387 6628
= 695 1005
imp 56389 89
all 56390
imp 56391 89
= 592 369
imp 56393 89
all 56394
imp 56395 89
imp 6678 4132
imp 56396 56397
imp 758 56398
imp 2361 56399
spec 1066 17 6628
spec 56400 5 56401
mp 2405 56402 6628
mp 863 56403 6628
mp 56392 56404 6628
mp 6485 56405 6628
mp 2768 56388 56406
intro 56407
intro 56408
intro 56409
gen 56410
mp 1074 56384 56411
intro 56412
mp 1077 7122 56413
intro 56414
intro 56415
intro 56416
intro 56417
intro 56418
gen 56419
gen 56420
mp 1086 56383 56421
intro 56422
spec 7898 1 7903
mp 7896 56424 7905
mp 758 56425 6628
mp 259 23478 56426
imp 219 6386
imp 758 56428
all 56429
= 592 885
imp 56431 89
all 56432
imp 56433 89
imp 219 6675
imp 758 56435
all 56436
imp 56437 4132
imp 56434 56438
imp 2361 56439
spec 1053 17 6628
spec 56440 1 56441
mp 2405 56442 6628
subst 56396 5 208 6628 6628
mp 1018 56443 56444
spec 6934 1 6628
mp 758 56446 6628
subst 2762 17 6 6628 8838
spec 189 5 10989
mp 219 56449 6628
subst 201 6 17 56448 56450
mp 453 56447 56451
intro 56452
intro 56453
gen 56454
mp 56430 56445 56455
mp 2768 6628 56456
intro 56457
gen 56458
mp 211 56427 56459
intro 56460
dne 56461
intro 56462
intro 56463
intro 56464
intro 56465
gen 56466
gen 56467
mp 1067 56423 56468
intro 56469
= 891 142
imp 56471 89
all 56472
imp 56473 89
imp 56434 89
imp 56474 56475
imp 56476 89
imp 56477 123
all 56478
imp 56479 812
imp 758 56480
all 56481
imp 56482 89
imp 863 56483
imp 56484 89
imp 1049 56485
imp 56485 1049
imp 56487 89
imp 56486 56488
spec 1038 5 6628
mp 56487 6628 6628
intro 56491
intro 56492
mp 56489 56490 56493
intro 56494
dne 56495
imp 294 6386
imp 758 56497
spec 56498 1 6628
mp 758 56499 6628
imp 56477 89
all 56501
spec 932 17 6628
* 313 313
+ 56504 1
= 56505 142
imp 56506 89
all 56507
imp 56508 89
= 592 56504
imp 56510 89
all 56511
imp 56512 89
* 591 591
= 1807 56514
imp 56515 89
all 56516
imp 56517 89
+ 56514 1
= 56519 5
imp 56520 89
all 56521
imp 56522 89
imp 56523 12273
imp 56518 56524
* 183 183
spec 15075 56526 15076
spec 56525 127 56527
mp 56513 56528 6628
= 56505 369
imp 56530 89
all 56531
imp 56532 89
= 56519 1005
imp 56534 89
all 56535
imp 56536 89
= 1006 5
imp 56538 89
all 56539
imp 56540 89
imp 56541 56523
imp 56537 56542
* 593 593
+ 56544 1
= 56545 17
imp 56546 89
all 56547
imp 56548 89
= 56545 5
imp 56550 89
all 56551
imp 56552 89
imp 123 56553
imp 56549 56554
all 56555
* 1 1
spec 140 56526 6628
spec 56556 56557 56558
spec 56543 127 56559
= 56519 69
imp 56561 89
all 56562
imp 56563 89
imp 14792 56564
imp 6280 56565
+ 46506 1
= 56567 163
imp 56568 89
all 56569
imp 56570 89
imp 123 56571
imp 8262 56572
all 56573
+ 46505 1
= 56575 163
imp 56576 89
all 56577
imp 56578 89
imp 123 56579
imp 14735 56580
all 56581
all 56582
spec 172 183 6628
spec 56583 1 56584
spec 56574 183 56585
spec 56566 1 56586
imp 136 14792
imp 937 56588
spec 27499 5 27500
spec 56589 1 56590
mp 2021 56591 6628
= 891 394
imp 56593 89
all 56594
imp 56595 89
= 1807 885
imp 56597 89
all 56598
imp 56599 89
imp 56600 89
imp 56596 56601
imp 56602 89
imp 56603 136
spec 56604 1 6628
mp 56477 56605 6628
mp 123 56592 56606
mp 7851 56587 56607
mp 7851 56608 56607
mp 56533 56560 56609
mp 56474 6628 6628
intro 56611
intro 56612
mp 56476 6628 56613
intro 56614
dne 56615
mp 56474 56610 56616
mp 56509 56529 56617
mp 14886 15066 56618
mp 89 6628 56619
intro 56620
gen 56621
mp 56502 56503 56622
intro 56623
dne 56624
intro 56625
mp 802 7855 56626
mp 219 56500 56627
mp 446 56628 6628
intro 56629
intro 56630
intro 56631
gen 56632
mp 56482 7122 56633
intro 56634
mp 56485 56496 56635
intro 56636
intro 56637
intro 56638
gen 56639
gen 56640
mp 1054 56470 56641
intro 56642
imp 1021 89
all 56644
spec 932 5 6628
imp 7851 854
imp 2405 56647
imp 796 56648
spec 867 5 6628
spec 56649 17 56650
mp 6482 56651 6628
mp 863 56652 6628
imp 201 7851
imp 42666 56654
spec 48948 208 48949
spec 56655 17 56656
imp 136 11758
spec 190 5 6628
spec 56658 1 56659
imp 56477 136
spec 56661 1 6628
mp 1021 56662 6628
mp 123 56660 56663
mp 188 56657 56664
imp 56477 3477
spec 962 17 6628
mp 2405 56667 11326
spec 56666 1 56668
mp 1021 56669 6628
mp 453 56665 56670
mp 1378 56653 56671
mp 2768 56672 6628
mp 89 6628 56673
intro 56674
gen 56675
mp 56645 56646 56676
intro 56677
dne 56678
intro 56679
intro 56680
intro 56681
gen 56682
mp 1030 56326 56683
intro 56684
intro 56685
mp 1034 6628 56686
imp 56603 123
all 56688
imp 56689 6386
imp 758 56690
spec 56691 1 6628
spec 987 1 6628
spec 986 17 56693
spec 444 5 6628
= 27814 1
subst 56696 59 17 6628 11549
mp 4340 56695 56697
intro 56698
mp 446 56694 56699
mp 523 13804 37004
mp 9406 56701 13835
intro 56702
mp 2362 56700 56703
mp 206 56704 7933
intro 56705
mp 7341 7932 56706
mp 259 7929 56707
subst 1068 51 1 9179 54763
subst 11543 59 5 56709 11548
subst 3524 59 17 6628 56710
mp 3561 14560 56711
intro 56712
mp 845 56713 7940
intro 56714
mp 7925 56708 56715
mp 758 56692 56716
= 1006 142
imp 56718 89
all 56719
imp 56720 89
* 127 127
+ 56722 1
= 56723 394
imp 56724 89
all 56725
imp 56726 89
imp 56727 56604
= 1006 542
imp 56729 89
all 56730
imp 56731 89
= 891 542
imp 56733 89
all 56734
imp 56735 89
= 5896 885
imp 56737 89
all 56738
imp 56739 89
imp 56740 89
imp 56736 56741
imp 56742 89
imp 56743 123
imp 56732 56744
all 56745
spec 1025 127 6628
spec 56746 5 56747
spec 56728 1 56748
= 1006 378
imp 56750 89
all 56751
imp 56752 89
= 56723 3509
imp 56754 89
all 56755
imp 56756 89
= 56723 5
imp 56758 89
all 56759
imp 56760 89
imp 27628 56761
imp 56757 56762
+ 6358 1
= 56764 17
imp 56765 89
all 56766
imp 56767 89
= 56764 5
imp 56769 89
all 56770
imp 56771 89
imp 123 56772
imp 56768 56773
all 56774
spec 140 369 6628
spec 56775 69 56776
spec 56763 127 56777
= 56723 3415
imp 56779 89
all 56780
imp 56781 89
imp 136 56782
imp 2060 56783
spec 26956 5 26968
spec 56784 5 56785
imp 132 89
imp 665 89
imp 56788 393
spec 221 17 6628
spec 56789 5 56790
mp 56787 56791 6628
mp 405 56786 56792
mp 41854 56793 41872
mp 56753 56778 56794
= 69 127
imp 42402 27628
spec 125 69 6628
spec 56797 127 56798
mp 56796 56799 6628
mp 27615 56795 56800
mp 56721 56749 56801
mp 56477 56802 6628
intro 56803
gen 56804
mp 56479 56717 56805
mp 446 56806 56699
mp 89 6628 56807
intro 56808
all 56661
spec 56691 5 6628
mp 863 56811 6628
= 56723 142
imp 56813 89
all 56814
imp 56815 89
= 56764 394
imp 56817 89
all 56818
imp 56819 89
imp 56603 665
imp 56820 56821
spec 56746 17 56747
spec 56822 1 56823
= 56723 378
imp 56825 89
all 56826
imp 56827 89
= 56764 3509
imp 56829 89
all 56830
imp 56831 89
imp 27628 56772
imp 56832 56833
+ 6086 1
= 56835 17
imp 56836 89
all 56837
imp 56838 89
= 56835 5
imp 56840 89
all 56841
imp 56842 89
imp 123 56843
imp 56839 56844
all 56845
spec 140 1005 6628
spec 56846 69 56847
spec 56834 127 56848
= 56764 3415
imp 56850 89
all 56851
imp 56852 89
imp 665 56853
imp 14891 56854
spec 27657 17 27671
spec 56855 5 56856
mp 14835 56857 27674
mp 132 56858 6628
mp 56828 56849 56859
mp 27615 56860 56800
mp 56816 56824 56861
mp 56477 56862 6628
intro 56863
gen 56864
mp 56810 56812 56865
mp 6482 56866 6628
mp 89 6628 56867
intro 56868
mp 215 56809 56869
intro 56870
dne 56871
mp 89 6628 56872
intro 56873
gen 56874
mp 297 6628 56875
intro 56876
dne 56877
intro 56878
mp 409 56879 11686
intro 56880
mp 758 56881 11691
intro 56882
mp 995 56883 11699
intro 56884
mp 298 56885 11704
intro 56886
mp 998 56887 6628
mp 89 6628 56888
intro 56889
gen 56890
mp 1000 56340 56891
intro 56892
dne 56893
intro 56894
dne 56895
intro 56896
mp 1030 6628 6628
intro 56898
intro 56899
mp 1032 6628 56900
intro 56901
dne 56902
mp 1030 56897 56903
intro 56904
mp 1032 6628 7160
intro 56906
dne 56907
mp 758 56905 56908
intro 56909
mp 1033 56910 6628
intro 56911
mp 1035 56687 56912
intro 56913
gen 56914
mp 1039 56643 56915
intro 56916
+ 885 1
= 56918 127
imp 56919 89
all 56920
imp 56921 89
= 592 56526
imp 56923 89
all 56924
imp 56925 89
+ 56526 1
= 56927 5
imp 56928 89
all 56929
imp 56930 89
imp 56931 14792
imp 56926 56932
* 208 208
spec 27499 56934 27500
spec 56933 17 56935
mp 1018 6628 6628
intro 56937
intro 56938
mp 1020 6628 56939
intro 56940
dne 56941
mp 1018 56936 56942
= 56918 1005
imp 56944 89
all 56945
imp 56946 89
= 56927 56722
imp 56948 89
all 56949
imp 56950 89
imp 56761 56931
imp 56951 56952
= 56505 17
imp 56954 89
all 56955
imp 56956 89
= 56505 5
imp 56958 89
all 56959
imp 56960 89
imp 123 56961
imp 56957 56962
all 56963
spec 140 56934 6628
spec 56964 369 56965
spec 56953 17 56966
= 56927 163
imp 56968 89
all 56969
imp 56970 89
imp 201 56971
imp 1378 56972
+ 53059 1
= 56974 3415
imp 56975 89
all 56976
imp 56977 89
imp 123 56978
imp 3128 56979
all 56980
+ 37058 1
= 56982 163
imp 56983 89
all 56984
imp 56985 89
imp 123 56986
imp 937 56987
all 56988
all 56989
spec 172 208 6628
spec 56990 5 56991
spec 56981 208 56992
spec 56973 5 56993
mp 409 56994 6628
mp 409 56995 6628
mp 56947 56967 56996
mp 1010 56997 6628
mp 56922 56943 56998
mp 14830 27484 56999
intro 57000
mp 993 7135 57001
intro 57002
intro 57003
gen 57004
gen 57005
gen 57006
mp 1026 56917 57007
intro 57008
spec 975 1 6628
mp 758 57010 6628
mp 854 57011 6628
imp 453 89
imp 758 57013
imp 57014 89
imp 57015 89
imp 446 57016
imp 57017 89
imp 57018 89
all 57019
imp 57020 89
spec 57019 1 6628
spec 986 5 56693
mp 298 57023 6628
mp 255 14551 7907
mp 9015 57025 14553
intro 57026
mp 984 57024 57027
mp 206 57028 7933
intro 57029
mp 7341 7932 57030
mp 259 7929 57031
mp 7925 57032 7942
mp 758 6628 57033
spec 225 1 6628
spec 224 5 57035
mp 984 54003 57027
mp 219 57036 57037
mp 964 57038 6628
mp 409 57034 57039
intro 57040
mp 995 7744 57041
intro 57042
mp 998 57022 57043
intro 57044
intro 57045
mp 964 6628 6628
intro 57047
intro 57048
mp 966 6628 57049
intro 57050
dne 57051
mp 964 57046 57052
intro 57053
mp 846 6628 6628
intro 57055
intro 57056
mp 966 6628 57057
intro 57058
dne 57059
mp 846 57054 57060
intro 57061
mp 967 6628 6628
intro 57063
intro 57064
mp 969 6628 57065
intro 57066
dne 57067
mp 967 57062 57068
intro 57069
mp 969 6628 7746
intro 57071
dne 57072
mp 298 57070 57073
intro 57074
mp 970 57075 6628
mp 57021 6628 57076
intro 57077
gen 57078
mp 972 57012 57079
intro 57080
dne 57081
intro 57082
intro 57083
gen 57084
mp 1004 57009 57085
intro 57086
all 5324
imp 57088 89
= 128 163
imp 57090 89
all 57091
imp 57092 89
= 143 161
imp 57094 89
all 57095
imp 57096 89
imp 27632 665
imp 57097 57098
imp 123 13135
imp 44147 57100
all 57101
spec 140 17 6628
spec 57102 70 57103
spec 57099 5 57104
= 143 3415
imp 57106 89
all 57107
imp 57108 89
imp 259 57109
spec 289 17 6628
spec 57110 1 57111
mp 259 57112 7936
mp 57093 57105 57113
imp 43292 27632
spec 125 70 6628
spec 57115 5 57116
mp 789 57117 6628
mp 57089 57114 57118
intro 57119
= 163 268
subst 57121 1 0 6628 41455
subst 43292 29345 0 29347 57122
subst 3524 70 0 57123 43305
mp 983 6628 57124
intro 57125
mp 207 57120 57126
mp 132 6628 57127
intro 57128
gen 57129
mp 791 6628 57130
intro 57131
dne 57132
intro 57133
intro 57134
gen 57135
gen 57136
mp 992 57087 57137
intro 57138
mp 206 6628 54030
intro 57140
intro 57141
intro 57142
gen 57143
gen 57144
mp 988 57139 57145
intro 57146
spec 49 1 6628
= 1 42403
refl 48
law 57150
subst 57149 48 5 6628 57151
subst 3524 48 0 57148 57152
mp 983 6628 57153
intro 57154
gen 57155
mp 979 6628 57156
intro 57157
dne 57158
intro 57159
gen 57160
mp 982 57147 57161
intro 57162
imp 1043 89
imp 57164 89
imp 846 57165
imp 57166 89
imp 57167 89
imp 446 57168
imp 57169 89
imp 57170 89
all 57171
imp 57172 89
spec 57171 1 6628
mp 964 57055 6628
intro 57175
mp 967 7744 57176
intro 57177
mp 970 57174 57178
intro 57179
mp 57173 6628 57180
intro 57181
dne 57182
intro 57183
intro 57184
gen 57185
mp 850 7158 57186
intro 57187
mp 853 6628 57188
intro 57189
dne 57190
intro 57191
intro 57192
gen 57193
mp 976 57163 57194
intro 57195
imp 1021 453
imp 2405 57197
spec 959 5 6628
spec 57198 1 57199
mp 863 57200 6628
mp 910 57201 6628
intro 57202
gen 57203
intro 57204
gen 57205
mp 963 57196 57206
intro 57207
spec 15023 1 15024
= 1006 17
imp 57210 89
all 57211
imp 57212 89
= 184 1005
imp 57214 89
all 57215
imp 57216 89
= 695 56722
imp 57218 89
all 57219
imp 57220 89
imp 56761 7851
imp 57221 57222
spec 48948 369 48949
spec 57223 5 57224
spec 955 5 6628
mp 863 57226 6628
mp 57217 57225 57227
= 1006 369
imp 57229 89
all 57230
imp 57231 89
= 56723 1005
imp 57233 89
all 57234
imp 57235 89
imp 56541 56761
imp 57236 57237
spec 56775 56557 56776
spec 57238 5 57239
= 56723 69
imp 57241 89
all 57242
imp 57243 89
imp 136 57244
imp 132 57245
spec 26966 1 26967
spec 170 5 57247
spec 57246 1 57248
mp 123 57249 6628
mp 123 57250 6628
mp 57232 57240 57251
mp 903 6628 6628
intro 57253
intro 57254
mp 909 6628 57255
intro 57256
dne 57257
mp 903 57252 57258
mp 57213 57228 57259
mp 48944 48945 57260
intro 57261
mp 215 57209 57262
intro 57263
intro 57264
gen 57265
gen 57266
mp 960 57208 57267
intro 57268
= 50688 369
imp 57270 89
all 57271
imp 57272 89
spec 50708 56557 50710
mp 50696 57274 50726
= 50702 1005
imp 57276 89
all 57277
imp 57278 89
imp 56541 50706
imp 57279 57280
spec 50758 56557 50759
spec 57281 56557 57282
= 50702 69
imp 57284 89
all 57285
imp 57286 89
imp 123 57287
imp 255 57288
imp 863 57289
spec 50785 1 50786
spec 50784 1 57291
spec 57290 1 57292
mp 758 57293 6628
mp 259 57294 56426
mp 107 57295 26972
mp 57273 57283 57296
= 56557 56557
= 369 1
imp 57299 56541
spec 125 56557 6628
spec 57300 56557 57301
refl 56557
law 57303
mp 57298 57302 57304
mp 895 57297 57305
mp 57273 57275 57306
intro 57307
gen 57308
mp 956 57269 57309
intro 57310
= 939 37058
imp 57312 89
all 57313
imp 57314 89
= 1502 18001
imp 57316 89
all 57317
imp 57318 89
+ 18001 1
= 57320 5
imp 57321 89
all 57322
imp 57323 89
imp 57324 26936
imp 57319 57325
spec 27261 4056 27263
spec 57326 70 57327
= 27227 37058
imp 57329 89
all 57330
imp 57331 89
spec 27247 4056 27264
mp 27235 57333 27313
+ 161 17
+ 57335 1
= 57336 37058
imp 57337 89
all 57338
imp 57339 89
= 27227 57335
imp 57341 89
all 57342
imp 57343 89
+ 1500 127
= 27241 57345
imp 57346 89
all 57347
imp 57348 89
+ 57345 1
= 57350 5
imp 57351 89
all 57352
imp 57353 89
imp 57354 27245
imp 57349 57355
+ 163 5
spec 27349 57357 27351
spec 57356 4056 57358
spec 27368 5 27402
mp 27357 57360 27404
mp 255 57361 6628
mp 57344 57359 57362
= 57357 4056
= 57335 1
imp 57365 57354
spec 125 57357 6628
spec 57366 4056 57367
+ 5 5467
= 1 37058
= 37058 1
* 6197 5
* 9910 17
= 57373 1
+ 1120 163
+ 37509 161
= 57376 1
+ 5 163
+ 17 161
= 57379 25
refl 57378
law 57381
subst 57380 163 5467 10893 57382
= 57376 27435
refl 57375
law 57385
subst 57384 1120 5 47970 57386
subst 57377 57378 57369 57383 57387
* 9910 1
+ 55 2363
= 57389 57390
spec 11888 127 11889
spec 57391 5 57392
subst 57374 57375 57369 57388 57393
= 37058 2549
refl 4056
law 57396
subst 57395 313 6197 26151 57397
subst 57371 57372 57369 57394 57398
subst 57370 4056 57369 57399 57397
+ 5467 5
spec 27277 5 27278
= 57335 42
refl 57357
law 57404
subst 57403 163 5467 10893 57405
subst 57365 57401 57369 57402 57406
subst 57365 57369 4056 57400 57407
mp 57364 57368 57408
mp 57340 57363 57409
mp 57332 57334 57410
mp 57315 57328 57411
= 57320 3415
imp 57413 89
all 57414
imp 57415 89
imp 136 57416
imp 2877 57417
= 56575 3383
imp 57419 89
all 57420
imp 57421 89
imp 123 57422
imp 15245 57423
all 57424
+ 34904 1
= 57426 163
imp 57427 89
all 57428
imp 57429 89
imp 123 57430
imp 8583 57431
all 57432
all 57433
spec 172 313 6628
spec 57434 17 57435
spec 57425 5 57436
spec 57418 1 57437
mp 937 57438 6628
mp 123 57439 6628
mp 56986 57412 57440
intro 57441
intro 57442
intro 57443
gen 57444
gen 57445
gen 57446
gen 57447
mp 950 57311 57448
intro 57449
= 891 183
imp 57451 89
all 57452
imp 57453 89
= 9803 885
imp 57455 89
all 57456
imp 57457 89
imp 57458 89
imp 57454 57459
imp 57460 89
imp 57461 89
all 57462
imp 57463 89
imp 932 57464
all 57465
= 891 0
imp 57467 89
all 57468
imp 57469 89
= 246 885
imp 57471 89
all 57472
imp 57473 89
imp 57474 89
imp 57470 57475
imp 57476 89
imp 57477 89
all 57478
imp 57479 89
ind 932
spec 57478 0 6628
mp 882 57482 6628
intro 57483
mp 57480 57481 57484
= 891 591
imp 57486 89
all 57487
imp 57488 89
= 3190 885
imp 57490 89
all 57491
imp 57492 89
imp 57493 89
imp 57489 57494
imp 57495 89
imp 57496 89
all 57497
imp 57498 89
imp 1021 57499
spec 928 5 6628
spec 57500 1 57501
mp 910 57502 6628
mp 926 6628 57503
intro 57504
gen 57505
mp 931 6628 57506
intro 57507
dne 57508
intro 57509
gen 57510
mp 57466 57485 57511
mp 933 57450 57512
intro 57513
= 56918 183
imp 57515 89
all 57516
imp 57517 89
* 9643 9643
= 9803 57519
imp 57520 89
all 57521
imp 57522 89
imp 57523 89
imp 57518 57524
imp 57525 89
spec 924 208 6628
* 1142 1142
= 7 57528
imp 57529 89
all 57530
imp 57531 89
imp 57532 89
imp 56931 57533
imp 57534 89
= 8 56526
imp 57536 89
all 57537
imp 57538 89
= 885 1
imp 57539 57540
imp 56931 57541
spec 229 56934 6628
spec 57542 6 57543
imp 45338 89
imp 57545 45343
spec 804 6 6628
spec 57546 56934 57547
mp 57459 57548 6628
mp 57518 57544 57549
mp 907 6628 6628
intro 57551
intro 57552
mp 909 6628 57553
intro 57554
dne 57555
mp 907 57550 57556
spec 898 208 6628
subst 57535 56934 6 57557 57558
mp 57526 57527 57559
intro 57560
mp 926 6628 57561
intro 57562
spec 924 1 6628
= 25 183
imp 57565 89
all 57566
imp 57567 89
imp 136 56541
imp 1010 57569
= 56723 17
imp 57571 89
all 57572
imp 57573 89
imp 123 56761
imp 57574 57575
all 57576
spec 140 56557 6628
spec 57577 5 57578
spec 57570 6 57579
mp 903 57580 57258
spec 117 5 6628
mp 57568 57581 57582
mp 57454 6628 57583
mp 57458 57584 6628
intro 57585
mp 57461 57564 57586
intro 57587
mp 926 6628 57588
intro 57589
mp 57459 57563 57590
intro 57591
dne 57592
intro 57593
gen 57594
gen 57595
mp 929 57514 57596
intro 57597
spec 107 56557 6628
mp 895 6628 57599
spec 889 1 6628
mp 889 57600 57601
intro 57602
gen 57603
mp 899 57598 57604
intro 57605
s 56557
+ 1 1
+ 57607 57608
= 57609 56934
spec 887 57608 6628
+ 5 5
+ 883 57612
= 57613 1
+ 1 56557
+ 1 57615
+ 51 57616
= 1 885
* 246 246
* 11835 11835
= 57620 1
+ 246 57615
spec 11839 1 11840
spec 11838 57615 57623
* 1 246
+ 11862 57625
* 51 11835
* 5 11835
+ 57627 57628
= 57629 1
+ 246 57625
+ 11835 57628
= 57632 11836
= 57628 1
+ 52 56557
+ 6432 369
+ 1 369
= 57636 57637
refl 57635
law 57639
subst 57638 52 1 37022 57640
* 5 246
+ 6432 59
= 57642 57643
spec 74 1 6628
spec 73 51 57645
spec 57644 1 57646
subst 57634 57635 57615 57641 57647
refl 57631
law 57649
subst 57633 57625 57615 57648 57650
+ 1 57628
= 57629 57652
= 57627 1
+ 875 1120
= 57655 1
+ 51 55
+ 51 1120
= 57658 246
refl 57657
law 57660
subst 57659 55 1 32390 57661
+ 1 1120
= 57655 57663
refl 11863
law 57665
subst 57664 875 51 7683 57666
subst 57656 57657 246 57662 57667
spec 11864 1 11870
subst 57654 11863 246 57668 57669
refl 57626
law 57671
subst 57653 11862 246 57670 57672
subst 57630 57631 57622 57651 57673
spec 11887 246 25678
subst 57621 57626 57622 57674 57675
subst 57621 57622 57617 57624 57676
* 246 208
* 11835 6
= 57679 11885
refl 57678
law 57681
subst 57680 208 246 9882 57682
* 1 6
= 885 57684
refl 56934
law 57686
subst 57685 208 246 9882 57687
subst 57540 57678 57619 57683 57688
subst 57540 57619 57617 57677 57689
subst 57618 56934 57617 57690 57687
+ 51 56557
+ 57692 57608
+ 51 369
+ 57694 57612
= 57695 1
+ 56557 57608
+ 51 57697
+ 369 57612
+ 51 57699
= 57700 246
= 57699 1
+ 56557 1
+ 1 57703
+ 369 5
+ 5 57705
= 57706 8
= 891 57637
spec 15 56557 6628
spec 57708 1 57709
refl 57704
law 57711
subst 57707 57703 57615 57710 57712
+ 369 8
+ 5 891
= 57714 57715
+ 1005 8
+ 5 1006
= 57717 57718
all 57719
spec 34 56557 6628
spec 57720 1 57721
spec 57716 1 57722
subst 57702 57704 57616 57713 57723
refl 57698
law 57725
subst 57701 57697 57616 57724 57726
+ 57694 1
+ 51 891
= 57728 57729
spec 11839 56557 11840
spec 57730 57608 57731
subst 57696 57698 57617 57727 57732
+ 1 57612
= 57613 57734
= 883 1
+ 56557 51
spec 57708 51 57709
+ 369 51
= 1 57739
= 57739 1
+ 56557 0
s 57742
+ 369 0
s 57744
= 57745 208
add0 56557
law 57747
refl 57743
law 57749
subst 57746 57742 56557 57748 57750
addS 56557 0
law 57752
subst 57741 57743 57607 57751 57753
refl 57737
law 57755
subst 57740 57737 57607 57754 57756
subst 57736 57737 57692 57738 57757
refl 57609
law 57759
subst 57735 57607 57692 57758 57760
subst 57614 57693 57617 57733 57761
subst 57614 57617 56934 57691 57762
mp 57610 57611 57763
intro 57764
gen 57765
mp 890 57606 57766
intro 57767
+ 869 0
= 57769 0
spec 872 0 6628
= 57769 1
= 57769 9866
mul0 0
law 57774
refl 57769
law 57776
subst 57773 869 0 57775 57777
subst 57772 23401 0 23404 57778
mp 57770 57771 57779
intro 57780
mp 874 6628 57781
= 7987 875
spec 877 0 6628
= 7987 1
= 1 875
refl 875
law 57787
subst 57786 875 51 7683 57788
subst 57785 51 875 57789 7991
mp 57783 57784 57790
intro 57791
mp 879 57782 57792
intro 57793
mp 882 57768 57794
intro 57795
imp 3525 854
imp 6414 57797
imp 796 57798
spec 858 5 6628
spec 57799 1 57800
mp 792 57801 6628
mp 863 11603 6628
mp 9012 57803 11605
intro 57804
mp 844 57802 57805
spec 14557 1 14558
mp 201 57807 6628
mp 202 57806 57808
intro 57809
intro 57810
intro 57811
gen 57812
gen 57813
mp 868 57796 57814
intro 57815
mp 844 11602 6628
mp 119 6628 57817
intro 57818
intro 57819
intro 57820
intro 57821
gen 57822
gen 57823
mp 859 57816 57824
intro 57825
imp 811 89
= 1 817
imp 57828 89
= 748 127
imp 57830 89
all 57831
imp 57832 89
imp 792 752
imp 827 57834
all 57835
spec 800 747 6628
spec 57836 1 57837
spec 57835 17 57838
* 747 6
= 57840 1
spec 750 6 6628
* 747 183
= 57843 1
s 817
+ 829 1
= 57846 5
imp 57847 89
all 57848
imp 57849 89
= 8 829
imp 57851 89
all 57852
imp 57853 89
spec 228 57845 7113
spec 281 57845 8108
mp 834 57856 6628
mp 57854 57855 57857
= 817 1
imp 57859 89
+ 807 1
= 57861 5
imp 57862 89
all 57863
imp 57864 89
* 747 127
+ 57866 51
+ 57867 1
= 57868 5
imp 57869 89
all 57870
imp 57871 89
= 807 1
imp 57873 89
s 57867
+ 57875 1
= 57876 5
imp 57877 89
all 57878
imp 57879 89
imp 57874 57880
imp 57872 57881
spec 225 817 6628
spec 57882 1 57883
spec 803 817 7134
mp 57827 57885 6628
mp 57865 57884 57886
= 1 807
refl 817
law 57889
subst 57888 817 1 6628 57890
mp 57828 6628 57891
intro 57892
mp 57860 57887 57893
mp 57850 57858 57894
subst 847 1 57845 57895 6731
+ 51 57612
+ 51 57897
= 1 829
= 829 1
+ 57897 51
+ 17 17
+ 51 57902
+ 57903 51
= 57904 1
+ 57612 51
+ 51 57906
+ 57902 51
+ 51 57908
= 57909 246
= 57908 1
+ 5 11835
spec 25878 5 25879
+ 5 9863
+ 17 25881
= 57915 25
refl 57914
law 57917
subst 57916 9863 11835 26511 57918
+ 57902 1
+ 17 25
= 57920 57921
spec 18782 5 18783
spec 57922 51 57923
subst 57911 57914 57912 57919 57924
subst 57911 57912 57897 57913 57925
refl 57907
law 57927
subst 57910 57906 57897 57926 57928
+ 57903 1
+ 51 57920
= 57930 57931
spec 11839 57612 11840
spec 57932 51 57933
subst 57905 57907 57898 57929 57934
s 57897
= 1 57904
+ 57897 0
s 57938
+ 57903 0
s 57940
= 57941 208
add0 57897
law 57943
refl 57939
law 57945
subst 57942 57938 57897 57944 57946
addS 57897 0
law 57948
subst 57905 57939 57936 57947 57949
refl 57901
law 57951
subst 57937 57901 57936 57950 57952
= 829 208
= 807 5095
= 806 1
* 7979 5
* 7979 17
= 57958 1
+ 1120 1120
+ 37509 37509
= 57961 1
+ 5 1120
+ 17 37509
= 57964 25
refl 57963
law 57966
subst 57965 1120 5 47970 57967
+ 1 37509
= 57961 57969
refl 57960
law 57971
subst 57970 1120 5 47970 57972
subst 57962 57963 57612 57968 57973
spec 11884 5 11890
subst 57959 57960 57612 57974 57975
= 806 2549
refl 816
law 57978
subst 57977 747 7979 8000 57979
subst 57956 57957 57612 57976 57980
subst 57955 816 57612 57981 57890
subst 57873 57906 57897 57926 57982
refl 57845
law 57984
subst 57954 817 57897 57983 57985
subst 57900 57936 57901 57953 57986
subst 57900 57901 57898 57935 57987
subst 57899 57845 57898 57988 57985
* 7979 11835
* 7979 25874
= 57991 1
+ 11835 11835
+ 25874 25874
= 57994 1
+ 51 57912
+ 17 25874
+ 51 57997
= 57998 246
refl 57996
law 58000
subst 57999 57912 57897 57913 58001
+ 25874 1
= 58003 25877
spec 11839 5 11840
spec 58004 11835 58005
subst 57995 57996 57898 58002 58006
+ 57627 57627
* 51 25874
+ 58009 58009
= 58010 1
+ 11835 57627
+ 25874 58009
= 58013 58003
= 58009 1
+ 875 37509
= 58016 1
+ 51 37509
= 58018 246
refl 57658
law 58020
subst 58019 1120 5 47970 58021
= 58016 57969
refl 57655
law 58024
subst 58023 875 51 7683 58025
subst 58017 57658 11835 58022 58026
spec 11864 5 11870
subst 58015 57655 11835 58027 58028
refl 58012
law 58030
subst 58014 57627 11835 58029 58031
+ 1 58009
= 58010 58033
refl 58008
law 58035
subst 58034 57627 11835 58029 58036
subst 58011 58012 57993 58032 58037
spec 11884 11835 11890
subst 57992 58008 57993 58038 58039
subst 57992 57993 57898 58007 58040
* 7979 6
* 7979 183
= 58043 11882
refl 58042
law 58045
subst 58044 6 11835 26528 58046
= 57843 4057
refl 57840
law 58049
subst 58048 747 7979 8000 58050
subst 57844 58042 57990 58047 58051
subst 57844 57990 57898 58041 58052
subst 57844 57898 57845 57989 58053
subst 57844 57845 1 57896 58054
mp 57841 57842 58055
intro 58056
mp 752 57839 58057
mp 446 58058 6628
mp 57833 6628 58059
intro 58060
mp 812 6628 58061
intro 58062
subst 847 1 817 6628 6731
subst 6386 817 1 58064 6628
mp 812 6628 58065
intro 58066
mp 57829 58063 58067
intro 58068
dne 58069
mp 812 6628 58070
intro 58071
= 7 57867
imp 58073 89
all 58074
imp 58075 89
imp 58076 6386
imp 758 58077
spec 58078 1 6628
mp 758 58079 6628
mp 811 58080 6628
mp 812 6628 58081
intro 58082
mp 57827 58072 58083
intro 58084
dne 58085
intro 58086
intro 58087
gen 58088
intro 58089
intro 58090
intro 58091
gen 58092
gen 58093
mp 842 57826 58094
intro 58095
mp 201 6628 27754
intro 58097
dne 58098
intro 58099
gen 58100
gen 58101
mp 805 58096 58102
intro 58103
= 36782 17
spec 7196 59 6628
= 51707 1
* 26957 5
= 58108 1
= 58108 64
refl 36781
law 58111
subst 58110 3415 127 6628 58112
subst 58109 268 17 6628 58113
= 1 58108
* 394 70
= 41655 58116
spec 48061 5 48062
spec 58117 1 58118
subst 58115 36781 36782 58119 58112
subst 58107 36781 17 58114 58120
mp 58105 58106 58121
intro 58122
mp 7198 6628 58123
intro 58124
gen 58125
mp 271 6628 58126
intro 58127
dne 58128
mp 11553 6628 58129
intro 58130
gen 58131
mp 271 6628 58132
intro 58133
dne 58134
intro 58135
intro 58136
gen 58137
gen 58138
gen 58139
mp 801 58104 58140
intro 58141
mp 773 6628 7970
mp 752 6628 6628
imp 758 201
imp 8843 58145
spec 8092 747 8093
spec 58146 1 58147
mp 777 58148 6628
mp 758 58149 6628
mp 195 8087 58150
intro 58151
dne 58152
intro 58153
intro 58154
gen 58155
mp 780 58144 58156
intro 58157
mp 783 58143 58158
intro 58159
intro 58160
gen 58161
mp 788 58142 58162
intro 58163
= 8 747
imp 58165 89
all 58166
imp 58167 89
spec 228 747 7113
spec 281 747 8108
mp 763 58170 6628
mp 58168 58169 58171
mp 758 58172 6628
subst 847 1 747 58173 6731
subst 812 747 1 58174 6628
intro 58175
intro 58176
gen 58177
intro 58178
gen 58179
mp 769 58164 58180
intro 58181
imp 393 298
imp 259 58183
all 58184
+ 12432 1
= 58186 5
imp 58187 89
all 58188
imp 58189 89
imp 58190 89
imp 58185 58191
imp 58192 89
imp 58193 89
imp 259 58194
imp 58195 89
imp 58196 89
all 58197
+ 2061 1
= 58199 5
imp 58200 89
all 58201
imp 58202 89
imp 58203 89
imp 301 58204
imp 58205 89
imp 58206 89
imp 259 58207
imp 58208 89
imp 58209 89
all 58210
imp 58211 89
spec 311 128 6628
spec 58212 5 58213
imp 1370 355
imp 1244 58215
all 58216
all 58217
imp 58218 89
imp 1443 58219
imp 58220 89
imp 58221 89
all 58222
imp 58223 89
imp 58224 89
all 58225
imp 58226 89
imp 729 680
imp 713 58228
all 58229
all 58230
imp 58231 89
all 58232
imp 8397 298
imp 259 58234
all 58235
imp 1370 680
imp 1244 58237
all 58238
all 58239
imp 58240 89
all 58241
imp 58242 89
imp 13458 58243
imp 58236 58244
imp 259 58245
imp 53357 680
imp 541 58247
all 58248
all 58249
imp 58250 89
all 58251
imp 58252 89
imp 13515 58253
imp 301 58254
imp 259 58255
all 58256
= 1933 551
imp 58258 89
all 58259
imp 58260 89
imp 58261 89
imp 548 58262
imp 58263 89
imp 58264 680
imp 541 58265
all 58266
all 58267
imp 58268 89
all 58269
imp 58270 89
imp 33138 58271
imp 301 58272
imp 259 58273
all 58274
all 58275
spec 693 142 6628
spec 58276 127 58277
spec 58257 17 58278
spec 58246 1 58279
mp 259 58280 6628
mp 58185 58281 6628
= 2528 12432
imp 58283 89
all 58284
imp 58285 89
= 1791 2061
imp 58287 89
all 58288
imp 58289 89
imp 58203 13458
imp 58290 58291
spec 13518 12421 13519
spec 58292 1 58293
= 12421 12421
spec 58284 5 6628
refl 12421
law 58297
mp 58295 58296 58298
intro 58299
mp 58286 58294 58300
mp 58190 58301 6628
mp 13135 58282 58302
imp 53357 355
imp 1542 58304
all 58305
all 58306
imp 58307 89
imp 4969 58308
imp 58309 89
imp 58310 89
all 58311
imp 58312 89
imp 58313 89
all 58314
imp 58315 89
= 592 52924
imp 58317 89
all 58318
imp 58319 89
* 1 52924
+ 58321 142
= 5 58322
imp 58323 89
all 58324
imp 58325 89
imp 58326 89
imp 58320 58327
imp 58328 89
= 142 53026
imp 58330 89
all 58331
imp 58332 89
imp 58333 89
imp 53024 58334
imp 58335 89
= 127 53026
imp 58337 89
all 58338
imp 58339 89
imp 58340 89
imp 53024 58341
imp 58342 89
imp 58336 58343
imp 1244 58344
all 58345
all 58346
imp 58347 89
imp 58329 58348
imp 58349 89
imp 58350 89
all 58351
imp 8397 446
imp 259 58353
all 58354
imp 10068 527
imp 259 58356
all 58357
s 18002
= 184 58359
imp 58360 89
all 58361
imp 58362 89
* 1 58359
+ 58364 17
= 5 58365
imp 58366 89
all 58367
imp 58368 89
imp 58369 89
imp 58363 58370
imp 58371 89
= 394 551
imp 58373 89
all 58374
imp 58375 89
imp 58376 89
imp 548 58377
imp 58378 89
imp 58379 565
imp 1542 58380
all 58381
all 58382
imp 58383 89
imp 58372 58384
imp 58385 89
imp 58386 89
all 58387
imp 58388 89
imp 294 58389
imp 58358 58390
imp 523 58391
imp 294 398
imp 259 58393
all 58394
= 5 52646
imp 58396 89
all 58397
imp 58398 89
imp 58399 89
imp 52645 58400
imp 58401 89
= 542 722
imp 58403 89
all 58404
imp 58405 89
imp 58406 89
imp 719 58407
imp 58408 89
= 127 722
imp 58410 89
all 58411
imp 58412 89
imp 58413 89
imp 719 58414
imp 58415 89
imp 58409 58416
imp 541 58417
all 58418
all 58419
imp 58420 89
imp 58402 58421
imp 58422 89
imp 58423 89
all 58424
imp 58425 89
imp 393 58426
imp 58395 58427
imp 389 58428
all 58429
spec 581 1 6628
spec 580 5 58431
spec 58430 127 58432
spec 58392 17 58433
mp 255 58434 6628
mp 58355 58435 6628
= 58199 17
imp 58437 89
all 58438
imp 58439 89
= 128 2061
imp 58441 89
all 58442
imp 58443 89
= 143 38295
imp 58445 89
all 58446
imp 58447 89
+ 38295 1
= 58449 5
imp 58450 89
all 58451
imp 58452 89
imp 58453 665
imp 58448 58454
spec 57102 12432 57103
spec 58455 5 58456
= 12435 12432
spec 58442 394 6628
spec 18765 394 18766
mp 58458 58459 58460
intro 58461
mp 58444 58457 58462
mp 58440 58463 6628
mp 132 58436 58464
imp 53380 355
imp 2206 58466
all 58467
all 58468
imp 58469 89
imp 6659 58470
imp 58471 89
imp 58472 89
all 58473
imp 58474 89
imp 58475 89
all 58476
imp 58477 89
spec 58476 1 6628
imp 1370 58343
imp 1244 58480
all 58481
all 58482
imp 58483 89
imp 58329 58484
imp 58485 89
spec 58311 17 6628
mp 58329 6628 6628
= 394 53293
imp 58489 89
all 58490
imp 58491 89
imp 58492 89
imp 53291 58493
imp 58494 89
= 142 53293
imp 58496 89
all 58497
imp 58498 89
imp 58499 89
imp 53291 58500
imp 58501 89
imp 58495 58502
imp 30913 58503
= 394 722
imp 58505 89
all 58506
imp 58507 89
imp 58508 89
imp 719 58509
imp 58510 89
imp 58409 58511
imp 2206 58512
all 58513
spec 58514 5 6628
spec 58504 1 58515
mp 1244 58516 6628
* 313 1361
s 58518
= 7 58519
imp 58520 89
all 58521
imp 58522 89
* 1 58519
+ 58524 5
= 1797 58525
imp 58526 89
all 58527
imp 58528 89
imp 58529 89
imp 58523 58530
imp 58531 89
imp 58532 58495
imp 30913 58533
imp 53380 58409
imp 2206 58535
all 58536
spec 58537 5 6628
spec 58534 1 58538
mp 1244 58539 6628
mp 1370 58540 6628
mp 58336 58517 58541
intro 58542
intro 58543
gen 58544
gen 58545
mp 58483 58488 58546
intro 58547
mp 58486 58487 58548
intro 58549
mp 58313 58479 58550
intro 58551
intro 58552
mp 58347 6628 6628
intro 58554
intro 58555
mp 58349 6628 58556
intro 58557
dne 58558
mp 58347 58553 58559
intro 58560
intro 58488
intro 58562
mp 58349 6628 58563
intro 58564
dne 58565
mp 58329 58561 58566
intro 58567
mp 58350 58568 6628
mp 58478 6628 58569
intro 58570
gen 58571
mp 58352 58465 58572
intro 58573
dne 58574
mp 58316 6628 58575
intro 58576
gen 58577
mp 58233 58303 58578
intro 58579
dne 58580
intro 58581
mp 58190 6628 6628
intro 58583
intro 58584
mp 58192 6628 58585
intro 58586
dne 58587
mp 58190 58582 58588
intro 58589
mp 58185 6628 6628
intro 58591
intro 58592
mp 58192 6628 58593
intro 58594
dne 58595
mp 58185 58590 58596
intro 58597
mp 58193 6628 6628
intro 58599
intro 58600
mp 58195 6628 58601
intro 58602
dne 58603
mp 58193 58598 58604
intro 58605
mp 259 6628 6628
intro 58607
intro 58608
mp 58195 6628 58609
intro 58610
dne 58611
mp 259 58606 58612
intro 58613
mp 58196 58614 6628
mp 58227 6628 58615
intro 58616
gen 58617
mp 58198 58214 58618
intro 58619
dne 58620
gen 58621
gen 58622
gen 58623
gen 58624
mp 746 58182 58625
intro 58626
imp 729 58343
imp 3566 58628
all 58629
all 58630
imp 58631 89
all 58632
imp 58633 89
imp 294 58634
all 58635
spec 58635 5 6628
mp 41854 58637 41872
intro 58638
= 184 591
imp 58640 89
all 58641
imp 58642 89
imp 58643 58628
all 58644
all 58645
imp 58646 89
all 58647
imp 58648 89
imp 453 58649
imp 58635 58650
all 58651
imp 1138 681
all 58653
all 58654
imp 58655 89
all 58656
imp 58657 89
imp 9020 58658
ind 58635
= 0 348
imp 58661 89
all 58662
imp 58663 89
imp 58664 89
imp 337 58665
imp 58666 89
imp 53033 58667
imp 1138 58668
all 58669
all 58670
spec 58656 0 6628
mp 58671 58672 53962
intro 58673
intro 58674
mp 58659 58660 58675
mp 294 6628 6628
imp 1370 565
imp 7619 58678
all 58679
all 58680
imp 58681 89
all 58682
imp 58683 89
imp 53300 89
all 58685
imp 729 89
all 58687
imp 58688 89
= 1361 348
imp 58690 89
all 58691
imp 58692 89
imp 58693 89
imp 337 58694
imp 58695 89
imp 58696 89
all 58697
imp 58698 89
all 58699
spec 365 394 6628
spec 58700 142 58701
spec 58689 5 58702
imp 53357 58416
imp 1193 58704
all 58705
all 58706
imp 58707 89
all 58708
imp 58709 89
* 591 394
s 58711
= 184 58712
imp 58713 89
all 58714
imp 58715 89
* 1 58712
+ 58717 17
= 5 58718
imp 58719 89
all 58720
imp 58721 89
imp 58722 89
imp 58716 58723
imp 58724 89
imp 58511 58416
imp 713 58726
all 58727
all 58728
imp 58729 89
imp 58725 58730
imp 58731 89
imp 58732 89
all 58733
imp 8397 3617
imp 259 58735
all 58736
* 593 542
s 58738
= 184 58739
imp 58740 89
all 58741
imp 58742 89
* 1 58739
+ 58744 17
= 5 58745
imp 58746 89
all 58747
imp 58748 89
imp 58749 89
imp 58743 58750
imp 58751 89
= 542 1363
imp 58753 89
all 58754
imp 58755 89
imp 58756 89
imp 1360 58757
imp 58758 89
= 127 1363
imp 58760 89
all 58761
imp 58762 89
imp 58763 89
imp 1360 58764
imp 58765 89
imp 58759 58766
imp 1244 58767
all 58768
all 58769
imp 58770 89
imp 58752 58771
imp 58772 89
imp 58773 89
all 58774
imp 58775 89
imp 8397 58776
imp 58737 58777
imp 1598 58778
imp 294 3994
imp 259 58780
all 58781
= 5 55758
imp 58783 89
all 58784
imp 58785 89
imp 58786 89
imp 55757 58787
imp 58788 89
= 549 53350
imp 58790 89
all 58791
imp 58792 89
imp 58793 89
imp 53348 58794
imp 58795 89
= 127 53350
imp 58797 89
all 58798
imp 58799 89
imp 58800 89
imp 53348 58801
imp 58802 89
imp 58796 58803
imp 541 58804
all 58805
all 58806
imp 58807 89
imp 58789 58808
imp 58809 89
imp 58810 89
all 58811
imp 58812 89
imp 10068 58813
imp 58782 58814
imp 7274 58815
all 58816
= 720 551
imp 58818 89
all 58819
imp 58820 89
imp 58821 89
imp 548 58822
imp 58823 89
imp 58824 565
imp 541 58825
all 58826
all 58827
imp 58828 89
imp 537 58829
imp 58830 89
imp 58831 89
all 58832
imp 58833 89
imp 294 58834
imp 530 58835
imp 523 58836
all 58837
all 58838
spec 581 5 6628
spec 58839 127 58840
spec 58817 17 58841
spec 58779 1 58842
mp 389 58843 6628
imp 10506 3617
imp 259 58845
spec 58846 1 6628
mp 259 58847 6628
imp 13135 123
imp 6321 58849
spec 140 1 6628
spec 139 127 58851
spec 58850 394 58852
mp 393 58853 6628
mp 12156 58854 6628
mp 10068 58848 58855
intro 58856
intro 58857
gen 58858
mp 401 58844 58859
= 3725 142
imp 58861 89
all 58862
imp 58863 89
imp 33138 123
imp 8622 58865
spec 139 542 58851
spec 58866 127 58867
* 591 549
s 58869
= 7 58870
imp 58871 89
all 58872
imp 58873 89
* 1 58870
+ 58875 5
= 720 58876
imp 58877 89
all 58878
imp 58879 89
imp 58880 89
imp 58874 58881
imp 58882 89
imp 58883 10514
imp 1370 10566
all 58885
imp 13124 89
all 58887
imp 58888 89
imp 55746 58889
all 58890
all 58891
spec 586 542 6628
spec 58892 394 58893
spec 58886 17 58894
spec 58884 1 58895
mp 53300 58896 6628
mp 10506 58868 58897
mp 58864 58898 6628
mp 393 58860 58899
imp 53380 58766
imp 5436 58901
all 58902
all 58903
imp 58904 89
all 58905
imp 58906 89
spec 58905 1 6628
imp 29037 89
= 542 55859
imp 58910 89
all 58911
imp 58912 89
imp 58913 89
imp 55858 58914
imp 58915 89
= 142 55859
imp 58917 89
all 58918
imp 58919 89
imp 58920 89
imp 55858 58921
imp 58922 89
imp 58916 58923
imp 8579 58924
= 394 53350
imp 58926 89
all 58927
imp 58928 89
imp 58929 89
imp 53348 58930
imp 58931 89
imp 58796 58932
imp 1542 58933
all 58934
spec 58935 5 6628
spec 58925 1 58936
mp 713 58937 6628
* 313 1797
s 58939
= 7 58940
imp 58941 89
all 58942
imp 58943 89
* 1 58940
+ 58945 5
= 1933 58946
imp 58947 89
all 58948
imp 58949 89
imp 58950 89
imp 58944 58951
imp 58952 89
imp 58953 58916
imp 8579 58954
imp 53404 58796
imp 1542 58956
all 58957
spec 58958 5 6628
spec 58955 1 58959
mp 713 58960 6628
mp 53357 58961 6628
mp 58511 58938 58962
intro 58963
spec 53495 394 53496
spec 11759 394 11760
mp 1193 58966 6628
mp 6547 58965 58967
mp 58909 58968 6628
mp 713 58964 58969
mp 58416 6628 58970
intro 58971
* 6 720
s 58973
= 184 58974
imp 58975 89
all 58976
imp 58977 89
* 1 58974
+ 58979 17
= 142 58980
imp 58981 89
all 58982
imp 58983 89
imp 58984 89
imp 58978 58985
imp 58986 89
subst 1043 5 394 6628 7589
* 1189 1361
s 58989
= 7 58990
imp 58991 89
all 58992
imp 58993 89
* 1 58990
+ 58995 5
= 1797 58996
imp 58997 89
all 58998
imp 58999 89
imp 59000 89
imp 58994 59001
imp 59002 89
* 1783 720
s 59004
= 7 59005
imp 59006 89
all 59007
imp 59008 89
* 1 59005
+ 59010 5
= 142 59011
imp 59012 89
all 59013
imp 59014 89
imp 59015 89
imp 59009 59016
imp 59017 89
= 592 58990
imp 59019 89
all 59020
imp 59021 89
+ 58995 142
= 1797 59023
imp 59024 89
all 59025
imp 59026 89
imp 59027 89
imp 59022 59028
imp 59029 89
* 1783 1797
s 59031
= 1807 59032
imp 59033 89
all 59034
imp 59035 89
* 1 59032
+ 59037 394
= 1933 59038
imp 59039 89
all 59040
imp 59041 89
imp 59042 89
imp 59036 59043
imp 59044 89
= 7 59032
imp 59046 89
all 59047
imp 59048 89
+ 59037 5
= 1933 59050
imp 59051 89
all 59052
imp 59053 89
imp 59054 89
imp 59049 59055
imp 59056 89
imp 59057 10054
imp 59045 59058
* 1976 1933
s 59060
= 184 59061
imp 59062 89
all 59063
imp 59064 89
* 1 59061
+ 59066 17
= 1845 59067
imp 59068 89
all 59069
imp 59070 89
imp 59071 89
imp 59065 59072
imp 59073 89
= 7 59061
imp 59075 89
all 59076
imp 59077 89
+ 59066 5
= 1845 59079
imp 59080 89
all 59081
imp 59082 89
imp 59083 89
imp 59078 59084
imp 59085 89
imp 59086 119
imp 59074 59087
all 59088
* 313 1845
s 59090
= 184 59091
imp 59092 89
all 59093
imp 59094 89
* 1 59091
+ 59096 17
= 1808 59097
imp 59098 89
all 59099
imp 59100 89
imp 59101 89
imp 59095 59102
imp 59103 89
= 7 59091
imp 59105 89
all 59106
imp 59107 89
+ 59096 5
= 1808 59109
imp 59110 89
all 59111
imp 59112 89
imp 59113 89
imp 59108 59114
imp 59115 89
imp 59116 119
imp 59104 59117
all 59118
all 59119
= 1837 492
imp 59121 89
all 59122
imp 59123 89
imp 59124 89
imp 490 59125
imp 59126 89
= 1837 647
imp 59128 89
all 59129
imp 59130 89
imp 59131 89
imp 646 59132
imp 59133 89
imp 59134 119
imp 59127 59135
all 59136
all 59137
all 59138
spec 660 1361 6628
spec 59139 720 59140
spec 59120 394 59141
spec 59089 127 59142
spec 59059 1 59143
mp 59030 59144 6628
mp 59003 59145 6628
subst 59018 127 1 59146 6628
intro 59147
* 6 1797
s 59149
= 184 59150
imp 59151 89
all 59152
imp 59153 89
* 1 59150
+ 59155 17
= 1933 59156
imp 59157 89
all 59158
imp 59159 89
imp 59160 89
imp 59154 59161
imp 59162 89
subst 3995 394 5 58988 20047
subst 59163 5 394 59164 6628
mp 59003 59148 59165
subst 58987 394 5 58988 59166
mp 58416 6628 59167
intro 59168
mp 58909 58972 59169
intro 59170
dne 59171
intro 59172
intro 59173
gen 59174
gen 59175
mp 58707 58908 59176
intro 59177
intro 59178
mp 58729 6628 6628
intro 59180
intro 59181
mp 58731 6628 59182
intro 59183
dne 59184
mp 58729 59179 59185
intro 59186
mp 58725 6628 6628
intro 59188
intro 59189
mp 58731 6628 59190
intro 59191
dne 59192
mp 58725 59187 59193
intro 59194
mp 58732 59195 6628
mp 58907 6628 59196
intro 59197
gen 59198
mp 58734 58900 59199
intro 59200
dne 59201
mp 58710 6628 59202
intro 59203
gen 59204
mp 58686 58703 59205
intro 59206
dne 59207
mp 58684 6628 59208
intro 59209
gen 59210
mp 58633 58677 59211
intro 59212
dne 59213
intro 59214
imp 201 123
imp 57568 59216
spec 139 208 58851
spec 59217 17 59218
spec 117 1 6628
mp 117 59219 59220
mp 453 59221 6628
mp 294 59215 59222
intro 59223
intro 59224
gen 59225
mp 58652 58676 59226
mp 58636 58639 59227
intro 59228
intro 59229
intro 59230
gen 59231
gen 59232
gen 59233
gen 59234
mp 694 58627 59235
intro 59236
+ 500 5
= 59238 394
imp 59239 89
all 59240
imp 59241 89
imp 59242 89
imp 646 59243
imp 59244 89
+ 500 17
= 59246 394
imp 59247 89
all 59248
imp 59249 89
imp 59250 89
imp 490 59251
imp 59252 89
= 695 58712
imp 59254 89
all 59255
imp 59256 89
* 58712 1
+ 59258 127
= 59259 542
imp 59260 89
all 59261
imp 59262 89
imp 59263 89
imp 59257 59264
imp 59265 89
= 7 58712
imp 59267 89
all 59268
imp 59269 89
+ 59258 5
= 59271 542
imp 59272 89
all 59273
imp 59274 89
imp 59275 89
imp 59270 59276
imp 59277 89
imp 59278 3524
imp 59266 59279
* 58739 1
+ 59281 17
= 59282 549
imp 59283 89
all 59284
imp 59285 89
imp 59286 89
imp 58743 59287
imp 59288 89
= 7 58739
imp 59290 89
all 59291
imp 59292 89
+ 59281 5
= 59294 549
imp 59295 89
all 59296
imp 59297 89
imp 59298 89
imp 59293 59299
imp 59300 89
imp 59301 119
imp 59289 59302
all 59303
= 617 720
imp 59305 89
all 59306
imp 59307 89
imp 59308 89
imp 616 59309
imp 59310 89
= 319 720
imp 59312 89
all 59313
imp 59314 89
imp 59315 89
imp 317 59316
imp 59317 89
imp 59318 119
imp 59311 59319
all 59320
all 59321
spec 636 142 6628
spec 59322 332 59323
spec 59304 5 59324
spec 59280 1 59325
+ 58717 5
= 542 59327
imp 59328 89
all 59329
imp 59330 89
imp 59331 89
imp 59270 59332
imp 59333 89
imp 59334 59278
* 544 1
+ 59336 5
= 59337 549
imp 59338 89
all 59339
imp 59340 89
imp 59341 89
imp 548 59342
imp 59343 89
imp 558 59344
all 59345
= 720 348
imp 59347 89
all 59348
imp 59349 89
imp 59350 89
imp 337 59351
imp 59352 89
= 339 720
imp 59354 89
all 59355
imp 59356 89
imp 59357 89
imp 337 59358
imp 59359 89
imp 59353 59360
all 59361
all 59362
spec 641 142 6628
spec 59363 127 59364
spec 59346 17 59365
spec 59335 5 59366
mp 499 59367 6628
mp 59253 59326 59368
spec 59335 1 59366
mp 654 59370 6628
mp 59245 59369 59371
intro 59372
intro 59373
gen 59374
gen 59375
gen 59376
gen 59377
gen 59378
mp 661 59237 59379
intro 59380
mp 337 6628 6628
intro 59382
intro 59383
mp 354 6628 59384
intro 59385
dne 59386
mp 337 6628 59387
mp 352 6628 6628
intro 59389
intro 59390
mp 354 6628 59391
intro 59392
dne 59393
spec 59248 1 6628
* 458 5
+ 59396 17
= 59397 1
subst 4551 142 348 6628 9201
= 59397 42
= 500 491
spec 66 333 6628
spec 59401 1 59402
refl 339
law 59404
subst 59400 338 347 59403 59405
subst 59398 348 142 59399 59406
mp 340 59395 59407
intro 59408
mp 59250 6628 59409
intro 59410
gen 59411
mp 351 59394 59412
intro 59413
dne 59414
mp 343 59388 59415
intro 59416
intro 59417
gen 59418
gen 59419
gen 59420
gen 59421
mp 642 59381 59422
intro 59423
imp 603 89
all 59425
+ 598 17
= 599 59427
= 23990 5024
imp 59429 35760
spec 42767 17 42768
spec 59430 598 59431
+ 46506 142
= 59433 1
+ 46044 127
+ 46506 127
= 59435 59436
= 695 593
imp 59438 89
all 59439
imp 59440 89
+ 1264 127
= 59442 542
+ 46044 142
= 59444 542
imp 59445 219
imp 59443 59446
imp 45062 59447
+ 1546 142
= 59449 549
+ 46963 394
= 59451 549
imp 59452 219
imp 59450 59453
imp 45156 59454
all 59455
= 5896 1976
imp 59457 89
all 59458
imp 59459 89
+ 2210 394
= 59461 720
+ 46707 17
= 59463 720
imp 59464 219
imp 59462 59465
imp 59460 59466
all 59467
all 59468
+ 1977 127
= 59470 1361
* 1976 1
+ 59472 17
= 59473 1361
imp 59474 219
imp 59471 59475
imp 45724 59476
all 59477
all 59478
all 59479
all 42698
spec 611 394 6628
spec 59481 142 59482
spec 59480 17 59483
spec 59469 127 59484
spec 59456 1 59485
spec 59448 5 59486
mp 59441 59487 6628
mp 603 59488 6628
mp 600 59489 6628
mp 123 7179 59490
= 59433 542
= 59435 542
imp 59493 294
imp 59492 59494
imp 16619 59495
+ 1546 394
= 59497 549
+ 46963 142
= 59499 549
imp 59500 219
imp 59498 59501
imp 18105 59502
all 59503
+ 2210 542
= 59505 720
imp 59506 59465
imp 18204 59507
all 59508
all 59509
spec 59480 127 59483
spec 59510 17 59511
spec 59504 5 59512
spec 59496 1 59513
mp 597 59514 6628
mp 600 59515 6628
mp 603 59516 6628
mp 219 59491 59517
subst 1043 5 1 59518 7589
subst 847 1 5 59519 6731
refl 59427
law 59521
subst 59437 5 1 59520 59522
= 1 59442
refl 602
law 59525
subst 59524 602 394 6628 59526
subst 10494 602 59427 59523 59527
subst 59434 394 59427 59528 6628
mp 59428 59432 59529
mp 33902 6628 59530
intro 59531
gen 59532
mp 59426 6628 59533
intro 59534
dne 59535
mp 37 6628 59536
intro 59537
gen 59538
mp 620 6628 59539
intro 59540
dne 59541
intro 59542
mp 628 6628 6628
intro 59544
intro 59545
mp 630 6628 59546
intro 59547
dne 59548
mp 628 59543 59549
intro 59550
mp 317 6628 6628
intro 59552
intro 59553
mp 630 6628 59554
intro 59555
dne 59556
mp 317 59551 59557
intro 59558
mp 631 59559 6628
intro 59560
mp 621 6628 6628
intro 59562
intro 59563
mp 623 6628 59564
intro 59565
dne 59566
mp 621 59561 59567
intro 59568
intro 44590
intro 59570
mp 623 6628 59571
intro 59572
dne 59573
mp 616 59569 59574
intro 59575
mp 624 59576 6628
intro 59577
intro 59578
gen 59579
gen 59580
gen 59581
gen 59582
mp 637 59424 59583
intro 59584
s 59433
+ 59586 1
= 59587 59433
imp 59588 89
all 59589
imp 59590 89
spec 196 599 6628
+ 59442 1
= 59593 59433
imp 59594 89
all 59595
imp 59596 89
= 59587 59442
imp 59598 89
all 59599
imp 59600 89
+ 46509 394
s 59602
+ 59603 1
+ 46505 142
= 59604 59605
imp 59606 89
all 59607
imp 59608 89
+ 59605 1
= 59610 5
imp 59611 89
all 59612
imp 59613 89
= 59604 5
imp 59615 89
all 59616
imp 59617 89
imp 59614 59618
imp 59609 59619
* 1783 142
+ 59621 542
s 59622
+ 59623 1
= 59624 17
imp 59625 89
all 59626
imp 59627 89
= 59624 5
imp 59629 89
all 59630
imp 59631 89
imp 123 59632
imp 59628 59633
all 59634
s 599
spec 140 59636 6628
spec 59635 602 59637
spec 59620 599 59638
+ 46506 593
+ 59640 1
= 59641 59442
imp 59642 89
all 59643
imp 59644 89
= 59587 59640
imp 59646 89
all 59647
imp 59648 89
+ 46509 1189
= 59604 59650
imp 59651 89
all 59652
imp 59653 89
+ 59650 1
= 59655 5
imp 59656 89
all 59657
imp 59658 89
imp 59659 59618
imp 59654 59660
+ 598 591
spec 59635 59662 59637
spec 59661 602 59663
+ 46506 591
+ 59665 1
= 59666 59640
imp 59667 89
all 59668
imp 59669 89
= 59587 59665
imp 59671 89
all 59672
imp 59673 89
+ 46509 593
= 59604 59675
imp 59676 89
all 59677
imp 59678 89
+ 59675 1
= 59680 5
imp 59681 89
all 59682
imp 59683 89
imp 59684 59618
imp 59679 59685
+ 598 313
spec 59635 59687 59637
spec 59686 59662 59688
= 59636 59687
= 59586 1
imp 59691 59618
spec 125 59636 6628
spec 59692 59687 59693
= 1 59665
addS 598 127
law 59696
refl 59687
law 59698
subst 59695 59687 59636 59697 59699
mp 59690 59694 59700
mp 59674 59689 59701
= 56567 46506
imp 59703 89
all 59704
imp 59705 89
+ 46509 1
= 59707 46509
imp 59708 89
all 59709
imp 59710 89
+ 46509 5
= 59680 59712
imp 59713 89
all 59714
imp 59715 89
imp 12273 59716
imp 59711 59717
+ 59621 1
= 59719 59621
imp 59720 89
all 59721
imp 59722 89
+ 59621 17
+ 59724 1
+ 59621 5
= 59725 59726
imp 59727 89
all 59728
imp 59729 89
imp 123 59730
imp 59723 59731
all 59732
+ 53660 1
= 59734 127
imp 59735 89
all 59736
imp 59737 89
+ 53660 17
+ 59739 1
= 59740 150
imp 59741 89
all 59742
imp 59743 89
imp 123 59744
imp 59738 59745
all 59746
all 59747
spec 159 598 6628
spec 59748 598 59749
spec 59733 313 59750
spec 59718 591 59751
spec 107 598 6628
mp 59706 59752 59753
mp 597 59754 6628
mp 59670 59702 59755
mp 59649 59664 59756
+ 1264 1
= 59758 59442
imp 59759 89
all 59760
imp 59761 89
= 59641 1264
imp 59763 89
all 59764
imp 59765 89
= 59655 46505
imp 59767 89
all 59768
imp 59769 89
= 56575 5
imp 59771 89
all 59772
imp 59773 89
imp 59774 59659
imp 59770 59775
+ 59621 1783
+ 59777 1
= 59778 17
imp 59779 89
all 59780
imp 59781 89
= 59778 5
imp 59783 89
all 59784
imp 59785 89
imp 123 59786
imp 59782 59787
all 59788
spec 140 59662 6628
spec 59789 601 59790
spec 59776 602 59791
* 593 183
+ 59793 1
= 59794 1264
imp 59795 89
all 59796
imp 59797 89
= 59641 59793
imp 59799 89
all 59800
imp 59801 89
* 1189 313
= 59655 59803
imp 59804 89
all 59805
imp 59806 89
+ 59803 1
= 59808 5
imp 59809 89
all 59810
imp 59811 89
imp 59812 59659
imp 59807 59813
* 591 6
spec 59789 59815 59790
spec 59814 601 59816
= 59662 59815
= 59640 1
imp 59819 59659
spec 125 59662 6628
spec 59820 59815 59821
= 1 59793
mulS 591 5
law 59824
refl 59815
law 59826
subst 59823 59815 59662 59825 59827
mp 59818 59822 59828
mp 59802 59817 59829
= 59808 1546
imp 59831 89
all 59832
imp 59833 89
imp 7851 59834
imp 34008 59835
= 1784 1783
imp 59837 89
all 59838
imp 59839 89
= 57426 2210
imp 59841 89
all 59842
imp 59843 89
imp 123 59844
imp 59840 59845
all 59846
* 1976 17
+ 59848 1
= 59849 163
imp 59850 89
all 59851
imp 59852 89
imp 123 59853
imp 12328 59854
all 59855
all 59856
spec 172 591 6628
spec 59857 591 59858
spec 59847 6 59859
spec 59836 1 59860
mp 34004 59861 12409
mp 201 59862 6628
mp 59798 59830 59863
mp 59766 59792 59864
= 602 602
spec 59760 17 6628
mp 59866 59867 59526
intro 59868
mp 59762 59865 59869
mp 59645 59757 59870
mp 59601 59639 59871
= 602 599
= 59442 1
imp 59874 59614
spec 125 602 6628
spec 59875 599 59876
= 1 59433
refl 599
law 59879
subst 59878 599 394 6628 59880
subst 59874 394 599 59881 6628
mp 59873 59877 59882
mp 59597 59872 59883
mp 59591 59592 59884
intro 59885
mp 201 59886 27754
intro 59887
dne 59888
intro 59889
intro 59890
intro 59891
gen 59892
gen 59893
gen 59894
gen 59895
gen 59896
gen 59897
mp 612 59585 59898
intro 59899
mp 219 57036 44318
imp 3524 136
spec 125 5 6628
spec 59902 1 59903
subst 847 1 5 6628 6731
mp 119 59904 59905
mp 123 6628 59906
intro 59907
mp 964 59901 59908
intro 59909
gen 59910
gen 59911
mp 590 59900 59912
intro 59913
+ 5 347
= 59915 142
spec 6319 347 6628
* 5 458
+ 17 59918
= 59919 1
spec 24115 347 24116
subst 59920 348 142 59399 59921
mp 59916 59917 59922
intro 59923
mp 6321 6628 59924
intro 59925
gen 59926
mp 351 59394 59927
intro 59928
dne 59929
intro 59930
gen 59931
gen 59932
gen 59933
gen 59934
mp 587 59914 59935
intro 59936
s 42722
* 59938 1
* 58712 17
s 59940
= 59939 59941
imp 59942 89
all 59943
imp 59944 89
imp 3477 59945
all 59946
imp 59947 89
all 59948
imp 219 398
imp 259 59950
all 59951
* 6 542
s 59953
* 59954 1
* 53287 17
s 59956
= 59955 59957
imp 59958 89
all 59959
imp 59960 89
imp 453 59961
all 59962
imp 59963 89
all 59964
imp 59965 89
imp 59952 59966
imp 389 59967
spec 472 17 6628
spec 59968 5 59969
mp 523 59970 6628
mp 530 59971 6628
+ 58717 127
= 5 59973
imp 59974 89
all 59975
imp 59976 89
imp 59977 89
imp 59257 59978
imp 59979 89
imp 729 58416
imp 713 59981
all 59982
all 59983
imp 59984 89
imp 59980 59985
imp 59986 89
imp 59987 89
all 59988
imp 59989 89
s 59396
* 457 394
+ 59992 17
* 59991 59993
+ 394 59994
= 59995 492
imp 59996 89
all 59997
imp 59998 89
imp 59999 89
imp 490 60000
imp 60001 89
* 58739 127
s 60003
* 58738 549
+ 60005 142
* 60004 60006
+ 549 60007
= 60008 551
imp 60009 89
all 60010
imp 60011 89
imp 60012 89
imp 548 60013
imp 60014 89
imp 558 60015
imp 541 60016
all 60017
all 60018
imp 60019 89
imp 60002 60020
imp 60021 89
s 338
* 332 142
+ 60024 5
* 60023 60025
+ 142 60026
spec 59988 60027 6628
= 25 457
imp 60029 89
all 60030
imp 60031 89
spec 56658 332 56659
= 143 457
imp 60034 89
all 60035
imp 60036 89
imp 13135 136
imp 8267 60038
imp 123 665
imp 2513 60040
all 60041
spec 140 5 6628
spec 60042 127 60043
spec 60039 332 60044
mp 6285 60045 6628
+ 53192 1
= 60047 457
imp 60048 89
all 60049
imp 60050 89
= 143 53192
imp 60052 89
all 60053
imp 60054 89
* 51 394
= 2528 60056
imp 60057 89
all 60058
imp 60059 89
+ 60056 1
= 60061 5
imp 60062 89
all 60063
imp 60064 89
imp 60065 13135
imp 60060 60066
spec 13825 37511 13826
spec 60067 332 60068
= 127 37511
spec 21075 37511 21076
= 1 53192
spec 56 127 6628
refl 37511
law 60074
subst 60072 37511 127 60073 60075
mp 60070 60071 60076
mp 60055 60069 60077
= 60061 598
imp 60079 89
all 60080
imp 60081 89
imp 13135 60082
imp 42624 60083
+ 37509 1
= 60085 1264
imp 60086 89
all 60087
imp 60088 89
imp 123 60089
imp 34074 60090
all 60091
= 60085 163
imp 60093 89
all 60094
imp 60095 89
imp 123 60096
imp 523 60097
all 60098
all 60099
spec 172 51 6628
spec 60100 183 60101
spec 60092 127 60102
spec 60084 127 60103
mp 9981 60104 52308
mp 14891 60105 23373
mp 60051 60078 60106
mp 60037 60046 60107
mp 60032 60033 60108
mp 490 6628 60109
* 1 60025
+ 60111 142
* 60112 333
+ 60113 5
= 60027 60114
spec 59997 60112 6628
s 500
* 60117 59993
+ 394 60118
* 1 59993
+ 60120 394
* 60121 458
+ 60122 17
= 60119 60123
s 59258
* 58711 542
+ 60126 5
* 60125 60127
+ 542 60128
* 1 60127
+ 60130 542
* 60131 58712
+ 60132 5
= 60129 60133
all 60134
s 59281
* 58738 17
+ 60137 5
* 60136 60138
+ 17 60139
* 1 60138
+ 60141 17
* 60142 58739
+ 60143 5
= 60140 60144
all 60145
all 60146
spec 485 332 6628
spec 60147 142 60148
spec 60135 5 60149
spec 60124 1 60150
mp 60115 60116 60151
intro 60152
mp 59999 60110 60153
intro 60154
mp 60002 6628 60155
= 59336 60007
imp 60157 89
all 60158
imp 60159 89
* 55721 1
= 60161 5
imp 60162 89
all 60163
imp 60164 89
= 18730 55758
imp 60166 89
all 60167
imp 60168 89
imp 60169 89
imp 55757 60170
imp 60171 89
imp 60165 60172
imp 55765 60173
+ 60126 127
* 59941 60175
= 184 55767
imp 60177 89
all 60178
imp 60179 89
+ 55772 17
= 1361 60181
imp 60182 89
all 60183
imp 60184 89
imp 60185 89
imp 60180 60186
imp 60187 89
* 55767 1
= 60189 5
imp 60190 89
all 60191
imp 60192 89
+ 1361 5
= 60194 60181
imp 60195 89
all 60196
imp 60197 89
imp 60198 89
imp 60180 60199
imp 60200 89
imp 60193 60201
imp 60188 60202
all 60203
= 184 58519
imp 60205 89
all 60206
imp 60207 89
+ 58524 17
= 1797 60209
imp 60210 89
all 60211
imp 60212 89
imp 60213 89
imp 60208 60214
imp 60215 89
* 58519 1
= 60217 5
imp 60218 89
all 60219
imp 60220 89
= 18658 60209
imp 60222 89
all 60223
imp 60224 89
imp 60225 89
imp 60208 60226
imp 60227 89
imp 60221 60228
imp 60216 60229
all 60230
all 60231
= 1933 492
imp 60233 89
all 60234
imp 60235 89
imp 60236 89
imp 490 60237
imp 60238 89
= 18670 492
imp 60240 89
all 60241
imp 60242 89
imp 60243 89
imp 490 60244
imp 60245 89
imp 504 60246
imp 60239 60247
all 60248
all 60249
all 60250
spec 518 542 6628
spec 60251 394 60252
spec 60232 5 60253
spec 60204 1 60254
spec 60174 60176 60255
mp 558 60256 6628
= 59336 60004
imp 60258 89
all 60259
imp 60260 89
* 1189 549
s 60262
* 60263 142
s 60264
= 60161 60265
imp 60266 89
all 60267
imp 60268 89
* 60265 5
= 60161 60270
imp 60271 89
all 60272
imp 60273 89
imp 60269 60274
= 60189 17
imp 60276 89
all 60277
imp 60278 89
= 60189 69
imp 60280 89
all 60281
imp 60282 89
imp 60279 60283
all 60284
spec 279 59938 6628
spec 60285 59941 60286
spec 60275 60175 60287
* 25615 1
= 60289 60265
imp 60290 89
all 60291
imp 60292 89
imp 27133 60293
spec 60294 5 6628
mp 541 60295 6628
mp 60261 60288 60296
mp 60160 60257 60297
intro 60298
intro 60299
gen 60300
gen 60301
mp 60019 60156 60302
intro 60303
mp 60022 60028 60304
intro 60305
mp 59990 6628 60306
intro 60307
gen 60308
mp 59949 59972 60309
intro 60310
dne 60311
intro 60312
intro 60313
intro 60314
gen 60315
gen 60316
gen 60317
gen 60318
mp 582 59937 60319
intro 60320
mp 490 6628 6628
intro 60322
intro 60323
mp 498 6628 60324
intro 60325
dne 60326
mp 490 6628 60327
mp 496 6628 6628
intro 60329
intro 60330
mp 498 6628 60331
intro 60332
dne 60333
= 23348 59973
imp 60335 89
all 60336
imp 60337 89
= 59258 17
imp 60339 89
all 60340
+ 58744 142
= 2883 60342
imp 60343 89
all 60344
imp 60345 89
* 8 58712
+ 60347 127
= 23348 60348
spec 60344 8 6628
* 18 58739
+ 60351 142
= 5024 60352
* 5 58712
+ 60354 127
subst 3716 542 60355 6628 12407
* 17 58739
+ 60357 142
+ 60358 1
= 60359 60352
* 58739 5
= 1 60361
refl 59258
law 60363
subst 60362 59258 17 6628 60364
subst 2762 17 59258 60365 8838
+ 60358 60361
= 60367 1
* 1 41590
+ 1323 127
+ 47217 60370
+ 5 60371
+ 42825 60372
+ 60369 60373
+ 1 60374
= 1 60352
= 60352 1
+ 47217 1323
+ 5 60378
+ 42825 60379
+ 60369 60380
+ 1 60381
+ 60382 127
+ 47236 25740
+ 17 60384
+ 1139 60385
+ 48365 60386
+ 5 60387
+ 60388 142
= 60389 1
+ 60381 127
+ 1 60391
+ 60387 142
+ 5 60393
= 60394 8
= 60393 1
+ 60380 127
+ 60369 60397
+ 60386 142
+ 48365 60399
+ 48365 1
= 60400 60401
= 60399 1
+ 60379 127
+ 42825 60404
+ 60385 142
+ 1139 60406
+ 1139 1
= 60407 60408
= 60406 1
+ 60378 127
+ 5 60411
+ 60384 142
+ 17 60413
= 60414 25
+ 60384 1
+ 25740 1
+ 47236 60417
= 60416 60418
+ 47365 5
+ 60420 1
+ 47365 8
= 60421 60422
all 60423
spec 23 47217 6628
spec 60424 1323 60425
spec 60419 127 60426
refl 60412
law 60428
subst 60415 60411 60371 60427 60429
+ 60385 1
+ 17 60416
= 60431 60432
spec 18782 60378 18783
spec 60433 127 60434
subst 60410 60412 60372 60430 60435
refl 60405
law 60437
subst 60409 60404 60372 60436 60438
+ 60386 1
+ 1139 60431
= 60440 60441
+ 25756 5
+ 60443 1
+ 25756 8
= 60444 60445
all 60446
spec 23 42825 6628
spec 60447 60379 60448
spec 60442 127 60449
subst 60403 60405 60373 60439 60450
refl 60398
law 60452
subst 60402 60397 60373 60451 60453
+ 60387 1
+ 48365 60440
= 60455 60456
+ 48371 5
+ 60458 1
+ 48371 8
= 60459 60460
all 60461
spec 23 60369 6628
spec 60462 60380 60463
spec 60457 127 60464
subst 60396 60398 60374 60454 60465
refl 60392
law 60467
subst 60395 60391 60374 60466 60468
+ 60388 1
+ 5 60455
= 60470 60471
spec 22 60381 24104
spec 60472 127 60473
subst 60390 60392 60375 60469 60474
= 60352 23990
= 60351 1
+ 41590 394
+ 51 60478
* 13 60479
+ 34609 542
+ 51 60481
* 15809 60482
= 60483 1
+ 60369 42825
+ 1 60485
+ 60486 60379
+ 48365 1139
+ 5 60488
+ 60489 60385
= 60490 1
+ 60485 60379
+ 1 60492
+ 60488 60385
+ 5 60494
= 60495 8
+ 60488 1
+ 48365 60408
= 60497 60498
spec 60462 42825 60463
spec 60499 60379 60500
refl 60493
law 60502
subst 60496 60492 60381 60501 60503
+ 60489 1
+ 5 60497
= 60505 60506
spec 22 60485 24104
spec 60507 60379 60508
subst 60491 60493 60382 60504 60509
* 1 60479
* 5 60479
+ 60511 60512
* 5 60482
* 17 60482
+ 60514 60515
= 60516 1
+ 60486 60512
+ 60489 60515
= 60519 60505
= 60515 1
* 5 60478
+ 6432 60522
* 17 60481
+ 27924 60524
= 60525 1
+ 5 60522
+ 17 60524
= 60528 25
+ 34609 1
* 17 60530
+ 47236 70
= 60531 60532
spec 48315 41590 48316
spec 60533 394 60534
refl 60527
law 60536
subst 60529 60522 60378 60535 60537
+ 1 60524
= 60525 60539
refl 60523
law 60541
subst 60540 6432 5 54763 60542
subst 60526 60527 60379 60538 60543
* 17 246
+ 27924 70
= 60545 60546
spec 48315 51 48316
spec 60547 60478 60548
subst 60521 60523 60379 60544 60549
refl 60518
law 60551
subst 60520 60512 60379 60550 60552
+ 1 60515
= 60516 60554
= 60514 1
* 1 60478
+ 52 60557
* 5 60481
+ 6432 60559
= 60560 1
+ 1 60557
+ 5 60559
= 60563 8
* 5 60530
+ 48365 59
= 60565 60566
spec 73 41590 57645
spec 60567 394 60568
refl 60562
law 60570
subst 60564 60557 60485 60569 60571
+ 1 60559
= 60560 60573
refl 60558
law 60575
subst 60574 52 1 37022 60576
subst 60561 60562 60486 60572 60577
spec 57644 60478 57646
subst 60556 60558 60486 60578 60579
refl 60513
law 60581
subst 60555 60511 60486 60580 60582
subst 60517 60518 60487 60553 60583
* 15809 1
+ 59 70
= 60585 60586
spec 80 1 6628
spec 79 5 60588
spec 60587 60479 60589
subst 60484 60513 60487 60584 60590
subst 60484 60487 60382 60510 60591
* 13 58712
* 15809 58739
= 60594 60585
= 58739 1
+ 60478 51
+ 60481 51
= 60598 1
+ 41590 26102
+ 34609 246
+ 51 60530
= 60601 60602
+ 34615 8
+ 5 34627
= 60604 60605
all 60606
spec 34 41590 6628
spec 60607 51 60608
spec 60603 394 60609
+ 41590 12438
+ 34609 30069
= 60612 60530
refl 60611
law 60614
subst 60613 12438 26102 30068 60615
+ 60481 1
+ 34609 1791
= 60617 60618
+ 34615 5
+ 60620 1
= 60621 60604
all 60622
spec 23 41590 6628
spec 60623 394 60624
spec 60619 51 60625
subst 60599 60611 60600 60616 60626
subst 60599 60600 60479 60610 60627
s 60478
= 1 60598
+ 60478 0
s 60631
+ 60481 0
s 60633
= 60634 208
add0 60478
law 60636
refl 60632
law 60638
subst 60635 60631 60478 60637 60639
addS 60478 0
law 60641
subst 60599 60632 60629 60640 60642
refl 60597
law 60644
subst 60630 60597 60629 60643 60645
= 58739 208
= 58738 1
* 9910 394
* 26102 542
= 60650 1
+ 394 41590
spec 30066 41590 30067
+ 60056 41590
+ 25668 34609
+ 1 34609
= 60655 60656
spec 56 394 6628
refl 60654
law 60659
subst 60657 60056 394 60658 60660
= 48322 48324
spec 11888 142 11889
spec 60662 394 60663
subst 60651 60654 60652 60661 60664
subst 60651 60652 60478 60653 60665
= 58738 25657
refl 58711
law 60668
subst 60667 591 9910 12462 60669
subst 60648 60649 60478 60666 60670
refl 58712
law 60672
subst 60647 58711 60478 60671 60673
subst 60596 60629 60597 60646 60674
subst 60596 60597 60479 60628 60675
refl 60593
law 60677
subst 60595 58712 60479 60676 60678
= 60351 58744
refl 60347
law 60681
subst 60680 8 13 24117 60682
subst 60477 60593 60480 60679 60683
subst 60477 60480 60382 60592 60684
refl 60348
law 60686
subst 60476 60347 60382 60685 60687
subst 60377 60383 60375 60475 60688
subst 60376 60348 60375 60689 60687
+ 60372 60486
+ 25740 142
+ 47236 60692
+ 17 60693
+ 60694 60489
= 60695 1
+ 42825 60371
+ 60369 60697
+ 1 60698
+ 5 60699
+ 1139 60693
+ 48365 60701
+ 5 60702
+ 17 60703
= 60704 1
+ 5 60698
+ 1 60706
+ 17 60702
+ 5 60708
= 60709 8
= 60708 1
+ 5 60697
+ 60369 60712
+ 17 60701
+ 48365 60714
= 60715 60401
+ 17 60408
+ 1139 25
= 60717 60718
spec 24064 42825 24065
spec 60719 60371 60720
refl 60713
law 60722
subst 60716 60712 60373 60721 60723
+ 17 60401
+ 48365 25
= 60725 60726
spec 24064 60369 24065
spec 60727 60697 60728
subst 60711 60713 60374 60724 60729
refl 60707
law 60731
subst 60710 60706 60374 60730 60732
spec 32 60698 24066
subst 60705 60707 60375 60733 60734
+ 60371 60486
+ 5 60736
+ 60693 60489
+ 17 60738
= 60739 25
= 60738 1
+ 42825 60370
+ 60369 60742
+ 1 60743
+ 47217 60744
+ 1139 60692
+ 48365 60746
+ 5 60747
+ 47236 60748
= 60749 1
+ 47217 60743
+ 1 60751
+ 47236 60747
+ 5 60753
= 60754 8
= 60753 1
+ 47217 60742
+ 60369 60757
+ 47236 60746
+ 48365 60759
= 60760 60401
+ 47236 60408
+ 47236 1
+ 1139 60763
= 60762 60764
+ 47365 1
+ 5 60766
= 60422 60767
all 60768
spec 34 47217 6628
spec 60769 42825 60770
spec 60765 60370 60771
refl 60758
law 60773
subst 60761 60757 60697 60772 60774
+ 47236 60401
+ 48365 60763
= 60776 60777
spec 60769 60369 60770
spec 60778 60742 60779
subst 60756 60758 60698 60775 60780
refl 60752
law 60782
subst 60755 60751 60698 60781 60783
+ 47236 8
+ 5 60763
= 60785 60786
spec 60769 1 60770
spec 60787 60743 60788
subst 60750 60752 60699 60784 60789
+ 60370 60486
+ 47217 60791
+ 60692 60489
+ 47236 60793
= 60794 60763
= 60793 1
+ 42825 127
+ 60369 60797
+ 1 60798
+ 1323 60799
+ 1139 142
+ 48365 60801
+ 5 60802
+ 25740 60803
= 60804 1
+ 1323 60798
+ 1 60806
+ 25740 60802
+ 5 60808
= 60809 8
= 60808 1
+ 1323 60797
+ 60369 60812
+ 25740 60801
+ 48365 60814
= 60815 60401
+ 25740 60408
+ 1139 60417
= 60817 60818
+ 25757 8
+ 5 25768
= 60820 60821
all 60822
spec 34 1323 6628
spec 60823 42825 60824
spec 60819 127 60825
refl 60813
law 60827
subst 60816 60812 60742 60826 60828
+ 25740 60401
+ 48365 60417
= 60830 60831
spec 60823 60369 60824
spec 60832 60797 60833
subst 60811 60813 60743 60829 60834
refl 60807
law 60836
subst 60810 60806 60743 60835 60837
+ 25740 8
+ 5 60417
= 60839 60840
spec 60823 1 60824
spec 60841 60798 60842
subst 60805 60807 60744 60838 60843
+ 127 60486
+ 1323 60845
+ 142 60489
+ 25740 60847
= 60848 60417
= 60847 1
+ 127 60485
+ 1 60851
+ 142 60488
+ 5 60853
= 60854 8
= 60853 1
+ 127 42825
+ 60369 60857
+ 142 1139
+ 48365 60859
= 60860 60401
spec 26135 42825 26136
refl 60858
law 60863
subst 60861 60857 60797 60862 60864
+ 142 60401
+ 48365 143
= 60866 60867
spec 26177 60369 26178
spec 60868 42825 60869
subst 60856 60858 60798 60865 60870
refl 60852
law 60872
subst 60855 60851 60798 60871 60873
spec 26177 1 26178
spec 31964 60485 60875
subst 60850 60852 60799 60874 60876
refl 60846
law 60878
subst 60849 60845 60799 60877 60879
+ 60692 1
+ 25740 143
= 60881 60882
+ 25757 5
+ 60884 1
= 60885 60820
all 60886
spec 23 1323 6628
spec 60887 127 60888
spec 60883 60486 60889
subst 60796 60846 60800 60880 60890
subst 60796 60800 60744 60844 60891
refl 60792
law 60893
subst 60795 60791 60744 60892 60894
+ 60693 1
+ 47236 60881
= 60896 60897
spec 60424 60370 60425
spec 60898 60486 60899
subst 60741 60792 60745 60895 60900
subst 60741 60745 60699 60790 60901
refl 60737
law 60903
subst 60740 60736 60699 60902 60904
+ 60694 1
+ 17 60896
= 60906 60907
spec 18782 60371 18783
spec 60908 60486 60909
subst 60696 60737 60700 60905 60910
subst 60696 60700 60375 60735 60911
+ 60372 59258
+ 60694 60361
= 60914 60906
= 60361 1
* 60479 1
* 60482 5
= 60918 1
* 60478 1
+ 55 60920
* 60481 5
+ 1120 60922
= 60923 1
+ 1 60920
+ 5 60922
= 60926 8
= 60922 1
+ 50450 2475
* 34609 5
+ 60930 10671
= 60931 1
+ 60369 2475
+ 48365 10671
= 60934 60401
refl 60933
law 60936
subst 60935 2475 42825 47735 60937
= 60931 44338
= 60930 1
* 142 42825
* 394 1139
= 60942 1
* 4889 394
* 1323 1
* 5 2475
= 60945 60946
spec 85 142 33374
spec 60947 394 60948
* 2363 394
* 3383 542
= 60951 25657
spec 50424 1 50425
refl 60950
law 60954
subst 60952 2363 4889 60953 60955
= 1 60951
spec 48061 1 48062
spec 10902 394 60958
subst 60957 60950 60941 60959 60955
subst 60943 60950 60944 60956 60960
subst 60943 60944 60369 60949 60961
* 394 10671
= 60963 2475
refl 50451
law 60965
subst 60964 2475 42825 47735 60966
spec 48531 1 48532
subst 60940 50451 60941 60967 60968
subst 60940 60941 60369 60962 60969
refl 60929
law 60971
subst 60939 50450 60369 60970 60972
subst 60932 60933 60485 60938 60973
* 60481 1
+ 48529 2676
= 60975 60976
* 60620 1
+ 48555 59
= 60978 60979
all 60980
spec 80 41590 6628
spec 60981 394 60982
spec 60977 1 60983
subst 60928 60929 60485 60974 60984
refl 60925
law 60986
subst 60927 60920 60485 60985 60987
+ 1 60922
= 60923 60989
refl 60921
law 60991
subst 60990 55 1 32390 60992
subst 60924 60925 60486 60988 60993
* 60482 1
+ 55 60975
= 60995 60996
spec 11888 60478 11889
spec 60997 1 60998
subst 60919 60921 60486 60994 60999
= 60361 64
subst 61001 58712 60479 60676 60364
subst 60916 60917 60486 61000 61002
refl 60913
law 61004
subst 60915 59258 60486 61003 61005
+ 1 60361
= 60367 61007
= 60358 1
= 60358 23990
= 60357 1
= 60357 70
refl 60354
law 61013
subst 61012 58712 60479 60676 61014
subst 61011 60512 60379 60550 61015
refl 60355
law 61017
subst 61010 60354 60379 61016 61018
subst 61009 60404 60372 60436 61019
+ 60355 59258
refl 61021
law 61022
subst 61008 60355 60372 61020 61023
subst 60368 60913 60691 61006 61024
subst 60368 60691 60375 60912 61025
subst 60368 60375 60348 60690 61026
subst 60360 59258 17 60366 61027
subst 60353 60355 542 60356 61028
mp 60349 60350 61029
intro 61030
mp 60346 6628 61031
intro 61032
gen 61033
mp 60341 6628 61034
intro 61035
dne 61036
mp 60338 6628 61037
intro 61038
gen 61039
mp 495 60334 61040
intro 61041
dne 61042
mp 509 60328 61043
intro 61044
intro 61045
intro 61046
gen 61047
gen 61048
gen 61049
gen 61050
gen 61051
mp 519 60321 61052
intro 61053
* 696 3510
+ 127 61055
= 61056 1
* 17 56722
* 1 61058
+ 17 3637
+ 5 61060
+ 61059 61061
+ 40924 61062
+ 33368 61063
+ 64 61064
* 5 3510
+ 61066 127
* 61067 591
+ 61068 17
= 1 61069
= 61069 1
+ 61059 61060
+ 40924 61072
+ 33368 61073
+ 64 61074
+ 61075 5
* 127 6358
* 5 61077
+ 127 32391
+ 61078 61079
+ 40926 61080
+ 47244 61081
+ 27814 61082
+ 61083 17
= 61084 1
+ 61074 5
+ 64 61086
+ 61082 17
+ 27814 61088
= 61089 27825
= 61088 1
+ 61073 5
+ 33368 61092
+ 61081 17
+ 47244 61094
= 61095 47272
= 61094 1
+ 61072 5
+ 40924 61098
+ 61080 17
+ 40926 61100
+ 40926 1
= 61101 61102
= 61100 1
+ 61060 5
+ 61059 61105
+ 61079 17
+ 61078 61107
+ 61078 1
= 61108 61109
= 61107 1
+ 5 3637
+ 17 61112
+ 127 25
= 61114 25891
spec 31965 5 31966
spec 61115 3637 61116
+ 17 47904
+ 32391 17
+ 127 61119
= 61120 128
+ 32391 1
+ 1 32391
= 61122 61123
spec 15 3637 6628
spec 61124 5 61125
refl 61118
law 61127
subst 61121 47904 61112 61126 61128
+ 61079 1
+ 127 61122
= 61130 61131
spec 31998 3637 31999
spec 61132 5 61133
subst 61111 61118 61113 61129 61134
subst 61111 61113 61061 61117 61135
refl 61106
law 61137
subst 61110 61105 61061 61136 61138
+ 61080 1
+ 61078 61130
= 61140 61141
* 142 6086
* 17 61143
+ 61144 5
+ 61145 1
+ 61144 8
= 61146 61147
all 61148
spec 23 61059 6628
spec 61149 61060 61150
spec 61142 5 61151
subst 61104 61106 61062 61139 61152
refl 61099
law 61154
subst 61103 61098 61062 61153 61155
+ 61081 1
+ 40926 61140
= 61157 61158
* 17 41590
+ 61160 5
+ 61161 1
+ 61160 8
= 61162 61163
all 61164
spec 23 40924 6628
spec 61165 61072 61166
spec 61159 5 61167
subst 61097 61099 61063 61156 61168
refl 61093
law 61170
subst 61096 61092 61063 61169 61171
+ 61082 1
+ 47244 61157
= 61173 61174
spec 47643 61073 47644
spec 61175 5 61176
subst 61091 61093 61064 61172 61177
refl 61087
law 61179
subst 61090 61086 61064 61178 61180
+ 61083 1
+ 27814 61173
= 61182 61183
spec 48780 61074 48781
spec 61184 5 61185
subst 61085 61087 61065 61181 61186
= 61069 42
= 61068 1
+ 40924 17
+ 64 61190
* 61191 6197
+ 40926 127
+ 27814 61193
* 61194 9910
= 61195 1
+ 64 33368
+ 61197 61073
+ 27814 47244
+ 61199 1
+ 27814 47272
= 61200 61201
spec 48780 33368 48781
spec 61202 61073 61203
* 64 6197
* 61190 6197
+ 61205 61206
* 27814 9910
* 61193 9910
+ 61208 61209
= 61210 1
+ 61197 61206
+ 61199 61209
= 61213 61200
= 61209 1
+ 40924 61059
+ 61216 61060
+ 40926 61078
+ 61218 1
+ 40926 61109
= 61219 61220
spec 61165 61059 61166
spec 61221 61060 61222
* 40924 6197
* 17 6197
+ 61224 61225
* 40926 9910
* 127 9910
+ 61227 61228
= 61229 1
+ 61216 61225
+ 61218 61228
= 61232 61219
= 61228 1
+ 27924 3637
+ 7698 32391
= 61236 61123
refl 61235
law 61238
subst 61237 27924 17 27934 61239
spec 27941 127 27947
subst 61234 61235 61060 61240 61241
refl 61231
law 61243
subst 61233 61225 61060 61242 61244
+ 1 61228
= 61229 61246
= 61227 1
* 40924 51
* 40924 127
+ 61249 61250
* 40926 51
* 40926 142
+ 61252 61253
= 61254 1
+ 40924 61250
+ 40926 61253
= 61257 61102
= 61253 1
* 3637 127
* 1 61260
* 32391 142
* 5 61262
= 61263 59
spec 36799 127 36800
refl 61261
law 61266
subst 61264 61260 61058 61265 61267
* 40926 1
* 5 36797
= 61269 61270
spec 85 3637 33374
spec 61271 127 61272
subst 61259 61261 61059 61268 61273
refl 61256
law 61275
subst 61258 61250 61059 61274 61276
+ 1 61253
= 61254 61278
spec 53 40924 6628
refl 61251
law 61281
subst 61279 61249 40924 61280 61282
subst 61255 61256 61216 61277 61283
* 40926 246
+ 61252 61269
= 61285 61286
* 61160 8
* 61160 5
* 61160 1
+ 61289 61290
= 61288 61291
all 61292
spec 74 40924 6628
spec 61293 51 61294
spec 61287 127 61295
subst 61248 61251 61216 61284 61296
refl 61226
law 61298
subst 61247 61224 61216 61297 61299
subst 61230 61231 61217 61245 61300
* 61193 1
+ 61269 268
= 61302 61303
* 61161 1
+ 61290 59
= 61305 61306
all 61307
spec 80 40924 6628
spec 61308 17 61309
spec 61304 6197 61310
subst 61215 61226 61217 61301 61311
subst 61215 61217 61073 61223 61312
refl 61212
law 61314
subst 61214 61206 61073 61313 61315
+ 1 61209
= 61210 61317
= 61208 1
* 64 51
+ 61320 33220
* 27814 51
+ 61322 33360
= 61323 1
+ 64 33220
+ 27814 33360
= 61326 27825
refl 61325
law 61328
subst 61327 33220 33368 33376 61329
+ 1 33360
= 61323 61331
spec 53 64 6628
refl 61321
law 61334
subst 61332 61320 64 61333 61335
subst 61324 61325 61197 61330 61336
* 27814 246
+ 61322 33371
= 61338 61339
spec 48744 51 48745
spec 61340 127 61341
subst 61319 61321 61197 61337 61342
refl 61207
law 61344
subst 61318 61205 61197 61343 61345
subst 61211 61212 61198 61316 61346
* 61194 1
+ 33371 61302
= 61348 61349
spec 47908 61190 47909
spec 61350 6197 61351
subst 61196 61207 61198 61347 61352
subst 61196 61198 61075 61204 61353
* 61191 313
* 61194 591
= 61356 61348
refl 61355
law 61358
subst 61357 313 6197 26151 61359
* 1 591
= 61068 61361
= 61067 1
+ 64 40924
+ 61364 17
+ 27814 40926
+ 61366 1
+ 27814 61102
= 61367 61368
spec 48780 40924 48781
spec 61369 17 61370
= 61067 5024
= 61066 1
* 1 61112
* 5 25
+ 27814 59
= 61375 61376
spec 73 5 57645
spec 61377 3637 61378
= 61066 59
= 3510 1
= 3510 42
refl 475
law 61383
subst 61382 378 3637 33726 61384
subst 61381 47904 61112 61126 61385
refl 478
law 61387
subst 61380 475 61112 61386 61388
subst 61373 61374 61364 61379 61389
refl 479
law 61391
subst 61372 478 61364 61390 61392
subst 61363 61365 61191 61371 61393
refl 480
law 61395
subst 61362 479 61191 61394 61396
subst 61189 61355 61192 61360 61397
subst 61189 61192 61075 61354 61398
refl 481
law 61400
subst 61188 480 61075 61399 61401
subst 61071 61076 61065 61187 61402
subst 61070 481 61065 61403 61401
+ 61059 61112
+ 40924 61405
+ 33368 61406
+ 64 61407
+ 17 61408
+ 17 32391
+ 61078 61410
+ 40926 61411
+ 47244 61412
+ 27814 61413
+ 127 61414
= 61415 1
+ 17 61407
+ 64 61417
+ 127 61413
+ 27814 61419
= 61420 27825
= 61419 1
+ 17 61406
+ 33368 61423
+ 127 61412
+ 47244 61425
= 61426 47272
= 61425 1
+ 17 61405
+ 40924 61429
+ 127 61411
+ 40926 61431
= 61432 61102
= 61431 1
+ 61059 61113
+ 127 61410
+ 61078 61436
= 61437 61109
refl 61435
law 61439
subst 61438 61113 61061 61117 61440
+ 127 61109
+ 61078 128
= 61442 61443
spec 31965 61059 31966
spec 61444 61112 61445
subst 61434 61435 61062 61441 61446
refl 61430
law 61448
subst 61433 61429 61062 61447 61449
+ 127 61102
+ 40926 128
= 61451 61452
spec 31965 40924 31966
spec 61453 61405 61454
subst 61428 61430 61063 61450 61455
refl 61424
law 61457
subst 61427 61423 61063 61456 61458
+ 127 47272
+ 47244 128
= 61460 61461
spec 31965 33368 31966
spec 61462 61406 61463
subst 61422 61424 61064 61459 61464
refl 61418
law 61466
subst 61421 61417 61064 61465 61467
+ 127 27825
+ 27814 128
= 61469 61470
spec 31965 64 31966
spec 61471 61407 61472
subst 61416 61418 61065 61468 61473
= 61056 128
= 61055 1
+ 1 1291
+ 51 61477
* 61478 61112
+ 5 11346
+ 51 61480
* 61481 61410
= 61482 1
+ 33368 61216
+ 64 61484
+ 61112 61485
+ 47244 61218
+ 27814 61487
+ 61410 61488
= 61489 1
+ 61059 3637
+ 40924 61491
+ 33368 61492
+ 64 61493
+ 5 61494
+ 61078 32391
+ 40926 61496
+ 47244 61497
+ 27814 61498
+ 17 61499
= 61500 1
+ 5 61493
+ 64 61502
+ 17 61498
+ 27814 61504
= 61505 27825
= 61504 1
+ 5 61492
+ 33368 61508
+ 17 61497
+ 47244 61510
= 61511 47272
= 61510 1
+ 5 61491
+ 40924 61514
+ 17 61496
+ 40926 61516
= 61517 61102
+ 17 61109
+ 61078 25
= 61519 61520
spec 24064 61059 24065
spec 61521 3637 61522
refl 61515
law 61524
subst 61518 61514 61405 61523 61525
+ 17 61102
+ 40926 25
= 61527 61528
spec 24064 40924 24065
spec 61529 61491 61530
subst 61513 61515 61406 61526 61531
refl 61509
law 61533
subst 61512 61508 61406 61532 61534
+ 17 47272
+ 47244 25
= 61536 61537
spec 24064 33368 24065
spec 61538 61492 61539
subst 61507 61509 61407 61535 61540
refl 61503
law 61542
subst 61506 61502 61407 61541 61543
+ 17 27825
+ 27814 25
= 61545 61546
spec 24064 64 24065
spec 61547 61493 61548
subst 61501 61503 61408 61544 61549
+ 3637 61485
+ 5 61551
+ 32391 61488
+ 17 61553
= 61554 25
= 61553 1
+ 3637 61484
+ 64 61557
+ 32391 61487
+ 27814 61559
= 61560 27825
= 61559 1
+ 3637 61216
+ 33368 61563
+ 32391 61218
+ 47244 61565
= 61566 47272
= 61565 1
+ 3637 61059
+ 40924 61569
+ 32391 61078
+ 40926 61571
= 61572 61102
spec 61124 61059 61125
refl 61570
law 61575
subst 61573 61569 61491 61574 61576
+ 32391 61102
+ 40926 61122
= 61578 61579
+ 41590 8
+ 41590 1
+ 5 61582
= 61581 61583
all 61584
spec 34 3637 6628
spec 61585 40924 61586
spec 61580 61059 61587
subst 61568 61570 61492 61577 61588
refl 61564
law 61590
subst 61567 61563 61492 61589 61591
+ 32391 47272
+ 47244 61122
= 61593 61594
spec 61585 33368 61586
spec 61595 61216 61596
subst 61562 61564 61493 61592 61597
refl 61558
law 61599
subst 61561 61557 61493 61598 61600
+ 32391 27825
+ 27814 61122
= 61602 61603
spec 61585 64 61586
spec 61604 61484 61605
subst 61556 61558 61494 61601 61606
refl 61552
law 61608
subst 61555 61551 61494 61607 61609
+ 61410 1
+ 17 61122
= 61611 61612
spec 18782 3637 18783
spec 61613 61485 61614
subst 61490 61552 61495 61610 61615
subst 61490 61495 61408 61550 61616
* 51 61112
* 61477 61112
+ 61618 61619
* 51 61410
* 61480 61410
+ 61621 61622
= 61623 1
+ 61112 61619
+ 61410 61622
= 61626 61611
= 61622 1
+ 33368 61059
+ 61364 61629
+ 47244 61078
+ 61366 61631
= 61632 1
+ 40924 61629
+ 64 61634
+ 40926 61631
+ 27814 61636
= 61637 27825
+ 40926 47272
+ 47244 61102
= 61639 61640
+ 61160 1
+ 5 61642
= 61163 61643
all 61644
spec 34 40924 6628
spec 61645 33368 61646
spec 61641 61059 61647
refl 61635
law 61649
subst 61638 61634 61484 61648 61650
spec 61369 61629 61370
subst 61633 61635 61485 61651 61652
* 1291 61112
+ 61374 61654
* 5 61410
* 11346 61410
+ 61656 61657
= 61658 1
+ 61364 61654
+ 61366 61657
= 61661 61367
= 61657 1
* 1291 5
* 1291 3637
+ 61664 61665
* 11346 17
* 11346 32391
+ 61667 61668
= 61669 1
+ 33368 61665
+ 47244 61668
= 61672 47272
= 61668 1
* 127 3637
* 1 61675
* 142 32391
* 5 61677
= 61678 59
= 61677 1
* 378 127
* 3509 142
= 61682 4889
refl 61681
law 61684
subst 61683 378 3637 33726 61685
= 1 61682
* 142 268
= 41781 61688
spec 10903 17 10904
spec 61689 127 61690
subst 61687 61681 61675 61691 61685
subst 61680 61681 61260 61686 61692
subst 61680 61260 61058 61265 61693
refl 61676
law 61695
subst 61679 61675 61058 61694 61696
spec 40957 3637 40958
subst 61674 61676 61059 61697 61698
refl 61671
law 61700
subst 61673 61665 61059 61699 61701
+ 1 61668
= 61669 61703
= 61667 1
* 5 161
= 61706 59
refl 40019
law 61708
subst 61707 163 5467 10893 61709
spec 40957 5 40958
subst 61705 40019 33368 61710 61711
refl 61666
law 61713
subst 61704 61664 33368 61712 61714
subst 61670 61671 61629 61702 61715
* 11346 25
+ 61667 40955
= 61717 61718
* 3627 8
* 3627 5
* 3627 1
+ 61721 61722
= 61720 61723
all 61724
spec 74 1291 6628
spec 61725 5 61726
spec 61719 3637 61727
subst 61663 61666 61629 61716 61728
refl 61660
law 61730
subst 61662 61654 61629 61729 61731
+ 1 61657
= 61658 61733
refl 61655
law 61735
subst 61734 61374 61364 61379 61736
subst 61659 61660 61630 61732 61737
* 61480 1
+ 59 40955
= 61739 61740
spec 79 1291 60588
spec 61741 61112 61742
subst 61628 61655 61630 61738 61743
subst 61628 61630 61485 61653 61744
refl 61625
law 61746
subst 61627 61619 61485 61745 61747
+ 1 61622
= 61623 61749
= 61621 1
* 51 3637
+ 1120 61752
* 51 32391
+ 37509 61754
= 61755 1
+ 5 61752
+ 17 61754
= 61758 25
spec 56 3637 6628
refl 61757
law 61761
subst 61759 61752 3637 61760 61762
+ 1 61754
= 61755 61764
refl 61753
law 61766
subst 61765 1120 5 47970 61767
subst 61756 61757 61112 61763 61768
* 51 25
+ 37509 55
= 61770 61771
spec 11868 5 11869
spec 61772 3637 61773
subst 61751 61753 61112 61769 61774
refl 61620
law 61776
subst 61750 61618 61112 61775 61777
subst 61624 61625 61486 61748 61778
* 61481 1
+ 55 61739
= 61780 61781
spec 11888 61477 11889
spec 61782 61112 61783
subst 61483 61620 61486 61779 61784
subst 61483 61486 61408 61617 61785
* 61478 475
* 61481 3510
= 61788 61780
refl 61787
law 61790
subst 61789 475 61112 61386 61791
* 1 3510
= 61055 61793
= 696 1
+ 61477 51
+ 61480 51
= 61797 1
+ 51 1291
+ 1 61799
spec 30047 1291 30049
+ 1291 51
+ 1 61802
+ 11346 51
+ 5 61804
= 61805 8
+ 11346 1
+ 1 11346
= 61807 61808
spec 15 1291 6628
spec 61809 51 61810
refl 61803
law 61812
subst 61806 61802 61799 61811 61813
+ 61480 1
+ 5 61807
= 61815 61816
spec 22 1291 24104
spec 61817 51 61818
subst 61798 61803 61800 61814 61819
subst 61798 61800 61478 61801 61820
s 61477
= 1 61797
+ 61477 0
s 61824
+ 61480 0
s 61826
= 61827 208
add0 61477
law 61829
refl 61825
law 61831
subst 61828 61824 61477 61830 61832
addS 61477 0
law 61834
subst 61798 61825 61822 61833 61835
refl 61796
law 61837
subst 61823 61796 61822 61836 61838
= 696 208
= 598 1
* 9910 5
= 61842 1
+ 1120 3415
= 61844 1
+ 1 268
+ 5 3415
= 61847 8
refl 61846
law 61849
subst 61848 268 1291 40963 61850
+ 1 3415
= 61844 61852
refl 31915
law 61854
subst 61853 55 1 32390 61855
subst 61845 61846 61477 61851 61856
spec 57391 1 57392
subst 61843 31915 61477 61857 61858
= 598 64
refl 318
law 61861
subst 61860 313 6197 26151 61862
subst 61841 31914 61477 61859 61863
refl 474
law 61865
subst 61840 318 61477 61864 61866
subst 61795 61822 61796 61839 61867
subst 61795 61796 61478 61821 61868
refl 476
law 61870
subst 61794 474 61478 61869 61871
subst 61476 61787 61479 61792 61872
subst 61476 61479 61408 61786 61873
refl 477
law 61875
subst 61475 476 61408 61874 61876
subst 61057 61409 61065 61474 61877
subst 61057 61065 481 61404 61878
gen 61879
gen 61880
gen 61881
gen 61882
mp 486 61054 61883
intro 61884
imp 453 59945
all 61886
imp 61887 89
all 61888
imp 61889 89
imp 219 61890
all 61891
spec 61891 1 6628
mp 107 61893 26972
intro 61894
imp 317 59945
all 61896
imp 61897 89
all 61898
imp 61899 89
imp 409 61900
imp 61891 61901
all 61902
imp 2198 464
all 61904
imp 61905 89
all 61906
imp 61907 89
imp 112 61908
ind 61891
s 42667
* 61911 1
* 333 0
s 61913
= 61912 61914
imp 61915 89
all 61916
imp 61917 89
imp 2198 61918
all 61919
spec 61906 0 6628
mp 61920 61921 11638
intro 61922
intro 61923
mp 61909 61910 61924
spec 59217 5 59218
mp 117 61926 59220
mp 409 61927 6628
mp 219 6628 61928
* 58739 17
s 61930
= 59955 61931
imp 61932 89
all 61933
imp 61934 89
imp 41953 61935
all 61936
imp 61937 89
all 61938
imp 61939 89
* 414 5
= 61941 60125
imp 61942 89
all 61943
imp 61944 89
imp 61945 89
all 61946
* 544 5
= 61948 60136
imp 61949 89
all 61950
imp 61951 89
imp 61952 89
all 61953
imp 61954 89
imp 3477 61955
imp 14891 61956
imp 58737 61957
imp 1598 61958
imp 10068 3994
imp 259 61960
all 61961
* 715 5
s 60161
= 61963 61964
imp 61965 89
all 61966
imp 61967 89
imp 61968 89
all 61969
imp 61970 89
imp 409 61971
imp 6321 61972
imp 61962 61973
imp 7274 61974
all 61975
imp 393 3715
imp 259 61977
all 61978
* 1356 5
* 55841 1
s 61981
= 61980 61982
imp 61983 89
all 61984
imp 61985 89
imp 61986 89
all 61987
imp 61988 89
imp 409 61989
imp 405 61990
imp 61979 61991
imp 5488 61992
all 61993
all 61994
spec 430 127 6628
spec 61995 17 61996
spec 61976 17 61997
spec 61959 5 61998
mp 389 61999 6628
mp 401 62000 6628
mp 14835 62001 27674
mp 1378 62002 6628
* 60263 17
s 62004
= 60289 62005
imp 62006 89
all 62007
imp 62008 89
imp 44574 62009
all 62010
imp 62011 89
all 62012
imp 62013 89
* 58974 1
* 59005 17
s 62016
= 62015 62017
imp 62018 89
all 62019
imp 62020 89
imp 18375 62021
all 62022
imp 62023 89
all 62024
imp 62025 89
* 142 62005
+ 62027 17
* 60263 62028
s 62029
= 60289 62030
imp 62031 89
all 62032
imp 62033 89
imp 44574 62034
all 62035
* 17 60125
+ 62037 1
spec 62024 62038 6628
* 1356 1
= 62040 5
imp 62041 89
all 62042
imp 62043 89
s 60361
* 60004 62045
* 127 62045
+ 62047 5
* 58739 62048
s 62049
= 1 62030
* 60263 1
s 62052
* 142 62053
+ 62054 1
* 60263 62055
s 62056
* 60265 62053
= 62057 62058
* 59005 1
s 62060
* 5 62061
+ 62062 1
* 59005 62063
s 62064
* 59005 5
s 62066
* 62067 62061
= 62065 62068
all 62069
spec 441 58739 6628
spec 62070 127 62071
spec 62059 5 62072
refl 62050
law 62074
subst 62051 62050 62046 62073 62075
imp 4126 89
* 60265 62005
= 60289 62078
imp 62079 89
all 62080
imp 62081 89
* 59005 394
s 62083
= 62040 62084
imp 62085 89
all 62086
imp 62087 89
* 62084 5
= 62040 62089
imp 62090 89
all 62091
imp 62092 89
imp 62088 62093
= 60217 17
imp 62095 89
all 62096
imp 62097 89
= 60217 69
imp 62099 89
all 62100
imp 62101 89
imp 62098 62102
all 62103
s 25654
spec 279 62105 6628
spec 62104 60004 62106
spec 62094 62045 62107
= 62015 62084
imp 62109 89
all 62110
imp 62111 89
imp 27133 62112
spec 62113 1 6628
spec 224 142 57035
spec 281 142 8108
mp 44574 62116 6628
mp 8397 62115 62117
mp 62077 62118 6628
mp 3518 62114 62119
mp 60293 62108 62120
mp 62082 6628 62121
intro 62122
* 59005 127
s 62124
* 62084 62125
= 62015 62126
imp 62127 89
all 62128
imp 62129 89
subst 847 1 142 6628 6731
* 1189 720
s 62132
* 62133 1
= 62134 5
imp 62135 89
all 62136
imp 62137 89
* 62045 60004
= 1 62078
* 60265 1
* 1 60265
= 62141 62142
spec 66 60004 6628
spec 62143 62045 62144
refl 62046
law 62146
subst 62140 62046 62139 62145 62147
* 55811 1
= 62149 62005
imp 62150 89
all 62151
imp 62152 89
= 62134 62125
imp 62154 89
all 62155
imp 62156 89
* 62125 5
= 62134 62158
imp 62159 89
all 62160
imp 62161 89
imp 62157 62162
* 1783 1361
s 62164
* 62165 1
= 62166 17
imp 62167 89
all 62168
imp 62169 89
= 62166 69
imp 62171 89
all 62172
imp 62173 89
imp 62170 62174
all 62175
spec 279 55782 6628
spec 62176 62045 62177
spec 62163 60004 62178
* 55782 17
= 62180 62045
spec 62151 17 6628
mp 62181 62182 6628
intro 62183
mp 62153 62179 62184
subst 62138 62139 62046 62148 62185
subst 62130 142 1 62131 62186
mp 62082 6628 62187
intro 62188
mp 62077 62123 62189
intro 62190
dne 62191
subst 62044 62046 62050 62076 62192
intro 62193
gen 62194
mp 62036 62039 62195
intro 62196
mp 62026 6628 62197
intro 62198
gen 62199
mp 61944 6628 62200
intro 62201
dne 62202
mp 62014 6628 62203
intro 62204
gen 62205
mp 61947 62003 62206
intro 62207
dne 62208
mp 61940 6628 62209
intro 62210
gen 62211
mp 61889 61929 62212
intro 62213
dne 62214
intro 62215
intro 62216
gen 62217
mp 61903 61925 62218
mp 61892 61895 62219
intro 62220
intro 62221
gen 62222
gen 62223
mp 473 61885 62224
intro 62225
* 17 5475
+ 62227 5
* 127 62228
s 62229
= 62230 1
* 5 1005
* 1 62232
+ 2549 27814
+ 62233 62234
+ 51 62235
s 378
* 62237 5475
= 1 62238
= 62238 1
+ 51 27814
+ 51 2549
* 62241 62242
+ 51 3637
* 62244 27271
= 62245 1
+ 62233 27814
+ 62242 62247
* 5 61058
+ 62249 3637
+ 27271 62250
= 62251 1
+ 2549 62247
+ 51 62253
+ 5467 62250
+ 51 62255
= 62256 246
+ 62249 1
+ 5467 62258
+ 5467 1
+ 62249 62260
= 62259 62261
+ 3632 8
+ 5 27275
= 62263 62264
all 62265
spec 34 2549 6628
spec 62266 62233 62267
spec 62262 27814 62268
refl 62254
law 62270
subst 62257 62253 62235 62269 62271
+ 27271 1
+ 51 62260
= 62273 62274
spec 11839 2549 11840
spec 62275 62247 62276
subst 62252 62254 62236 62272 62277
* 51 62242
* 27814 62242
+ 62279 62280
* 51 27271
* 3637 27271
+ 62282 62283
= 62284 1
+ 62242 62280
+ 27271 62283
= 62287 62273
= 62283 1
+ 27814 62233
spec 27828 62233 27829
* 27814 2549
+ 61322 62292
* 3637 51
* 3637 5467
+ 62294 62295
= 62296 1
+ 27814 62292
+ 3637 62295
= 62299 27826
= 62295 1
* 1 1005
* 5 62302
* 5 56722
* 17 62304
= 62305 1
* 64 1005
spec 33373 1005 33375
* 59 1005
* 69 56722
* 1 56722
= 62310 62311
refl 62309
law 62313
subst 62312 59 64 11546 62314
= 1 62310
spec 84 1005 33384
subst 62316 62309 62303 62317 62314
subst 62306 62309 62307 62315 62318
subst 62306 62307 62233 62308 62319
* 17 2549
* 5 62321
* 127 5467
* 17 62323
= 62324 70
= 62323 1
* 2549 17
spec 41807 17 41808
* 70 17
* 163 127
= 62330 1291
refl 62329
law 62332
subst 62331 70 2549 41453 62333
= 1 62330
spec 10883 17 41817
subst 62335 62329 62321 62336 62333
subst 62326 62329 62327 62334 62337
subst 62326 62327 62302 62328 62338
refl 62322
law 62340
subst 62325 62321 62302 62339 62341
spec 36758 2549 36759
subst 62301 62322 62303 62342 62343
subst 62301 62303 62233 62320 62344
refl 62298
law 62346
subst 62300 62292 62233 62345 62347
+ 1 62295
= 62296 62349
spec 53 27814 6628
refl 62293
law 62352
subst 62350 61322 27814 62351 62353
subst 62297 62298 62290 62348 62354
* 3637 246
+ 62294 36756
= 62356 62357
* 32391 8
+ 41799 36797
= 62359 62360
all 62361
spec 74 27814 6628
spec 62362 51 62363
spec 62358 2549 62364
subst 62289 62293 62290 62355 62365
subst 62289 62290 62247 62291 62366
refl 62286
law 62368
subst 62288 62280 62247 62367 62369
+ 1 62283
= 62284 62371
= 62282 1
* 51 2549
+ 875 62374
* 51 5467
+ 875 62376
= 62377 1
+ 51 62374
+ 51 62376
= 62380 246
spec 56 2549 6628
refl 62379
law 62383
subst 62381 62374 2549 62382 62384
+ 1 62376
= 62377 62386
refl 62375
law 62388
subst 62387 875 51 7683 62389
subst 62378 62379 62242 62385 62390
spec 11864 2549 11870
subst 62373 62375 62242 62391 62392
refl 62281
law 62394
subst 62372 62279 62242 62393 62395
subst 62285 62286 62248 62370 62396
* 62244 1
+ 55 36756
= 62398 62399
spec 11888 27814 11889
spec 62400 62242 62401
subst 62246 62281 62248 62397 62402
subst 62246 62248 62236 62278 62403
* 62241 432
* 62244 5475
= 62406 62398
= 5475 1
+ 2549 51
+ 1 5467
= 62260 62410
spec 15 2549 6628
spec 62411 51 62412
s 2549
= 1 27274
= 27274 1
+ 2549 0
s 62417
= 27291 208
add0 2549
law 62420
refl 62418
law 62422
subst 62419 62417 2549 62421 62423
addS 2549 0
law 62425
subst 62416 62418 62414 62424 62426
refl 62409
law 62428
subst 62415 62409 62414 62427 62429
= 5475 208
refl 432
law 62432
subst 62431 70 2549 41453 62433
subst 62408 62414 62409 62430 62434
subst 62408 62409 62242 62413 62435
refl 62405
law 62437
subst 62407 432 62242 62436 62438
* 1 5475
= 62238 62440
= 62237 1
+ 27814 51
spec 27828 51 27829
s 27814
+ 3637 51
= 1 62446
= 62446 1
+ 27814 0
s 62449
s 33730
= 62451 208
add0 27814
law 62453
refl 62450
law 62455
subst 62452 62449 27814 62454 62456
addS 27814 0
law 62458
subst 62448 62450 62445 62457 62459
refl 62443
law 62461
subst 62447 62443 62445 62460 62462
= 62237 208
refl 437
law 62465
subst 62464 69 27814 27820 62466
subst 62442 62445 62443 62463 62467
subst 62442 62443 62241 62444 62468
refl 438
law 62470
subst 62441 437 62241 62469 62471
subst 62240 62405 62243 62439 62472
subst 62240 62243 62236 62404 62473
subst 62239 438 62236 62474 62471
+ 62235 51
+ 5467 3637
+ 62249 62477
+ 62478 51
= 62479 1
+ 51 62234
+ 62233 62481
+ 62249 246
+ 51 62258
= 62483 62484
* 17 61077
+ 62486 8
+ 62486 1
+ 5 62488
= 62487 62489
all 62490
spec 34 62233 6628
spec 62491 51 62492
spec 62485 62234 62493
+ 62234 51
+ 62233 62495
+ 62477 51
+ 62249 62497
= 62498 62258
= 62497 1
+ 2549 62241
+ 5467 246
= 62502 62274
spec 62266 51 62267
spec 62503 27814 62504
+ 2549 62443
+ 5467 62446
= 62507 62260
refl 62506
law 62509
subst 62508 62443 62241 62444 62510
+ 62477 1
+ 5467 27826
= 62512 62513
+ 3632 5
+ 62515 1
= 62516 62263
all 62517
spec 23 2549 6628
spec 62518 27814 62519
spec 62514 51 62520
subst 62500 62506 62501 62511 62521
subst 62500 62501 62481 62505 62522
refl 62496
law 62524
subst 62499 62495 62481 62523 62525
+ 62478 1
+ 62249 62512
= 62527 62528
+ 62486 5
+ 62530 1
= 62531 62487
all 62532
spec 23 62233 6628
spec 62533 62234 62534
spec 62529 51 62535
subst 62480 62496 62482 62526 62536
subst 62480 62482 62236 62494 62537
s 62235
= 1 62479
+ 62235 0
s 62541
+ 62478 0
s 62543
= 62544 208
add0 62235
law 62546
refl 62542
law 62548
subst 62545 62541 62235 62547 62549
addS 62235 0
law 62551
subst 62480 62542 62539 62550 62552
refl 62476
law 62554
subst 62540 62476 62539 62553 62555
= 62230 208
= 62229 1
* 1 27814
+ 62559 5
+ 1 62560
* 17 62561
+ 36753 17
+ 5 62563
* 127 62564
= 62565 1
* 17 62560
+ 70 62567
* 127 62563
+ 163 62569
= 62570 1
+ 2549 62567
+ 5467 62569
= 62573 62260
= 62569 1
* 17 62559
+ 62576 69
* 127 36753
+ 62578 378
= 62579 1
+ 62233 69
+ 62249 378
= 62582 62258
refl 62581
law 62584
subst 62583 69 27814 27820 62585
= 62579 27932
= 62578 1
* 17 27814
* 1 62589
* 5 61675
= 62591 59
= 61675 1
* 27814 17
spec 36758 17 36759
* 69 17
= 61681 1291
refl 62596
law 62598
subst 62597 69 27814 27820 62599
= 1 61681
spec 36780 17 36786
subst 62601 62596 62589 62602 62599
subst 62593 62596 62594 62600 62603
subst 62593 62594 62232 62595 62604
refl 62590
law 62606
subst 62592 62589 62232 62605 62607
* 2549 27814
spec 41807 27814 41808
* 70 27814
* 163 3637
= 62612 40924
refl 62611
law 62614
subst 62613 70 2549 41453 62615
= 1 62612
spec 10883 27814 41817
subst 62617 62611 62576 62618 62615
subst 62588 62611 62609 62616 62619
subst 62588 62609 62590 62610 62620
subst 62588 62590 62233 62608 62621
refl 62577
law 62623
subst 62587 62576 62233 62622 62624
subst 62580 62581 62247 62586 62625
+ 36753 1
* 127 62627
+ 62578 268
= 62628 62629
spec 27945 62559 27946
spec 62630 5 62631
subst 62575 62577 62247 62626 62632
refl 62572
law 62634
subst 62574 62567 62247 62633 62635
+ 1 62569
= 62570 62637
refl 62568
law 62639
subst 62638 70 2549 41453 62640
subst 62571 62572 62253 62636 62641
spec 27945 1 27946
spec 48314 62560 62643
subst 62566 62568 62253 62642 62644
subst 62566 62253 62235 62269 62645
= 62229 268
= 62228 1
+ 62560 1
+ 62563 5
= 62650 1
+ 62559 13
+ 36753 8
+ 5 62627
= 62653 62654
* 17 32391
+ 62656 8
+ 62656 1
+ 5 62658
= 62657 62659
all 62660
spec 34 62559 6628
spec 62661 1 62662
spec 62655 5 62663
+ 62559 8
+ 36753 18
= 62666 62627
refl 62665
law 62668
subst 62667 8 13 24117 62669
+ 62563 1
+ 36753 25
= 62671 62672
+ 62656 5
+ 62674 1
= 62675 62657
all 62676
spec 23 62559 6628
spec 62677 5 62678
spec 62673 1 62679
subst 62651 62665 62652 62670 62680
subst 62651 62652 62561 62664 62681
= 62228 13
= 62227 1
* 5 62242
* 17 27271
= 62686 1
+ 5 62559
spec 24115 62559 24116
* 5 2549
+ 6432 62690
+ 27924 36776
= 62692 1
+ 5 62690
+ 17 36776
= 62695 25
= 36776 1
* 64 17
spec 33373 17 33375
* 59 17
= 36136 1291
refl 62700
law 62702
subst 62701 59 64 11546 62703
= 1 36136
spec 84 17 33384
subst 62705 62700 62690 62706 62703
subst 62697 62700 62698 62704 62707
subst 62697 62698 62559 62699 62708
refl 62694
law 62710
subst 62696 62690 62559 62709 62711
+ 1 36776
= 62692 62713
refl 62691
law 62715
subst 62714 6432 5 54763 62716
subst 62693 62694 62688 62712 62717
spec 60547 2549 60548
subst 62687 62691 62688 62718 62719
subst 62687 62688 62560 62689 62720
= 62227 70
refl 433
law 62723
subst 62722 432 62242 62436 62724
subst 62684 62685 62560 62721 62725
refl 434
law 62727
subst 62683 433 62560 62726 62728
subst 62648 62649 62561 62682 62729
refl 435
law 62731
subst 62647 434 62561 62730 62732
subst 62558 62562 62235 62646 62733
refl 436
law 62735
subst 62557 435 62235 62734 62736
subst 62231 62539 62476 62556 62737
subst 62231 62476 62236 62538 62738
subst 62231 62236 438 62475 62739
gen 62740
gen 62741
gen 62742
mp 442 62226 62743
intro 62744
* 53287 5
* 55782 1
s 62747
= 62746 62748
imp 62749 89
all 62750
imp 62751 89
imp 62752 89
all 62753
imp 62754 89
= 58 394
imp 62756 89
all 62757
spec 58736 208 6628
spec 250 1 6628
mp 250 62759 62760
spec 34789 127 34790
+ 208 5
= 62763 17
spec 451 5 6628
+ 6 17
= 62766 1
+ 51 13
+ 183 5
= 1 62769
= 62769 1
+ 25874 5
= 62772 1
+ 51 18
= 62774 246
refl 11837
law 62776
subst 62775 8 13 24117 62777
spec 58004 1 58005
subst 62773 11837 62768 62778 62779
= 62769 13
refl 7
law 62782
subst 62781 6 11835 26528 62783
subst 62771 11836 62768 62780 62784
subst 62770 7 62768 62785 62783
+ 246 5
spec 11838 5 57623
= 62766 42
refl 62763
law 62790
subst 62789 208 246 9882 62791
subst 62767 62787 62768 62788 62792
subst 62767 62768 7 62786 62793
subst 62767 7 17 6628 62794
mp 62764 62765 62795
intro 62796
mp 453 62762 62797
mp 2060 62798 6628
mp 3477 62761 62799
* 58870 5
s 62149
= 62801 62802
imp 62803 89
all 62804
imp 62805 89
imp 62806 89
all 62807
imp 62808 89
* 53287 1
* 53286 53286
* 53286 62811
s 62812
= 62810 62813
imp 62814 89
all 62815
= 246 53286
imp 62817 89
all 62818
imp 62819 89
spec 376 410 6628
spec 52305 394 52306
mp 9981 62822 52308
mp 7274 62823 6628
mp 62820 62821 62824
* 593 720
s 62826
* 62827 5
s 62134
= 62828 62829
imp 62830 89
all 62831
imp 62832 89
imp 62833 89
all 62834
imp 62835 89
* 591 58869
* 37058 62837
+ 62838 5
* 58870 62839
= 62840 62802
imp 62841 89
all 62842
imp 62843 89
* 313 53286
* 4056 62845
+ 62846 1
spec 62834 62847 6628
* 53287 62847
* 55782 62846
s 62850
= 62849 62851
spec 62842 62846 6628
= 62840 1
* 53287 62846
+ 62855 62810
* 58870 62838
+ 62857 62801
= 62858 1
+ 62855 62813
* 58869 58869
* 58869 62861
s 62862
+ 62857 62863
= 62864 1
* 543 62846
s 62866
+ 62855 62867
* 31822 62838
s 62869
+ 62857 62870
= 62871 1
+ 53287 543
* 62873 62846
s 62874
+ 58870 31822
* 62876 62838
s 62877
* 1 62838
s 62879
= 62878 62880
= 1 55811
= 55811 1
+ 313 183
* 62884 542
s 62885
* 26088 549
s 62887
= 62888 1
+ 53286 543
s 62890
= 1 62876
+ 58870 1
+ 58869 1
s 62894
= 62893 62895
spec 11 53286 6628
spec 62896 543 62897
refl 62873
law 62899
subst 62892 62873 62891 62898 62900
= 62888 208
* 26088 1
+ 601 318
= 62903 62904
+ 593 5
* 62906 1
+ 46044 59
= 62907 62908
all 62909
spec 80 313 6628
spec 62910 183 62911
spec 62905 542 62912
refl 62886
law 62914
subst 62902 62885 62890 62913 62915
subst 62889 62891 62873 62901 62916
s 25682
= 55811 62918
s 2872
= 1 26088
addS 313 17
law 62922
refl 62884
law 62924
subst 62921 62884 62920 62923 62925
= 593 208
+ 591 127
= 1 62928
refl 2872
law 62930
subst 62929 2872 142 6628 62931
refl 591
law 62933
subst 62927 142 2872 62932 62934
subst 12437 62920 62884 62926 62935
refl 55782
law 62937
subst 62919 591 62884 62936 62938
subst 62883 62886 62873 62917 62939
subst 62882 55782 62873 62940 62938
refl 62875
law 62942
subst 62881 62873 55782 62941 62943
+ 62855 62866
s 62945
+ 62857 62869
s 62947
= 62948 208
= 1 62877
* 62876 1
* 58870 1
* 31822 1
+ 62952 62953
= 62951 62954
+ 62827 5
* 62956 1
* 62827 1
+ 62958 59
= 62957 62959
all 62960
spec 80 53287 6628
spec 62961 543 62962
spec 62955 62846 62963
refl 62874
law 62965
subst 62950 62874 62945 62964 62966
refl 62946
law 62968
subst 62949 62945 62874 62967 62969
addS 62855 62866
law 62971
subst 62872 62946 62875 62970 62972
subst 62872 62875 62851 62944 62973
+ 62857 208
= 62864 62975
= 1 62869
= 62869 1
* 183 4056
* 542 62845
* 62979 62980
* 549 62837
* 1 62982
= 62983 62862
* 313 37058
= 1 62985
= 62985 1
* 313 1634
* 591 53059
= 62989 601
refl 62988
law 62991
subst 62990 1634 542 6628 62992
+ 36753 5467
+ 27814 62994
+ 5 62995
= 1 62989
= 62989 1
+ 5 27814
* 6197 62999
* 9910 61060
= 63001 1
+ 62999 62994
+ 61060 1
+ 17 27826
= 63004 63005
spec 18782 27814 18783
spec 63006 62994 63007
* 51 62999
* 127 62999
+ 63009 63010
* 51 61060
* 142 61060
+ 63012 63013
= 63014 1
+ 62999 63010
+ 61060 63013
= 63017 63004
= 63013 1
+ 5467 36753
spec 27277 36753 27278
* 127 27814
+ 163 63022
* 142 3637
+ 161 63024
= 63025 1
+ 5467 63022
+ 3632 63024
= 63028 27275
= 63024 1
* 5 378
* 17 3509
= 63032 70
refl 63031
law 63034
subst 63033 378 3637 33726 63035
* 5467 17
spec 10880 17 10886
* 163 17
* 161 127
= 63040 1291
refl 63039
law 63042
subst 63041 163 5467 10893 63043
= 1 63040
spec 10899 17 10905
subst 63045 63039 63022 63046 63043
subst 63030 63039 63037 63044 63047
subst 63030 63037 63031 63038 63048
subst 63030 63031 36753 63036 63049
refl 63027
law 63051
subst 63029 63022 36753 63050 63052
+ 1 63024
= 63025 63054
refl 63023
law 63056
subst 63055 163 5467 10893 63057
subst 63026 63027 63020 63053 63058
* 142 25
+ 161 2363
= 63060 63061
spec 27448 5 27449
spec 63062 27814 63063
subst 63019 63023 63020 63059 63064
subst 63019 63020 62994 63021 63065
refl 63016
law 63067
subst 63018 63010 62994 63066 63068
+ 1 63013
= 63014 63070
= 63012 1
* 51 27814
+ 1120 63073
+ 37509 61752
= 63075 1
+ 5 63073
+ 17 61752
= 63078 25
spec 56 27814 6628
refl 63077
law 63081
subst 63079 63073 27814 63080 63082
+ 1 61752
= 63075 63084
refl 63074
law 63086
subst 63085 1120 5 47970 63087
subst 63076 63077 62999 63083 63088
spec 61772 27814 61773
subst 63072 63074 62999 63089 63090
refl 63011
law 63092
subst 63071 63009 62999 63091 63093
subst 63015 63016 63003 63069 63094
spec 57391 62999 57392
subst 63002 63011 63003 63095 63096
subst 63002 63003 62996 63008 63097
* 6197 1634
* 9910 53059
= 63100 57389
= 53059 1
* 25874 5
* 6197 17
= 63104 1
+ 1120 69
+ 37509 378
= 63107 1
+ 5 69
+ 17 378
= 63110 25
refl 63109
law 63112
subst 63111 69 27814 27820 63113
= 63107 27932
refl 63106
law 63116
subst 63115 1120 5 47970 63117
subst 63108 63109 62999 63114 63118
spec 31916 5 31917
subst 63105 63106 62999 63119 63120
= 53059 2549
refl 1634
law 63123
subst 63122 183 25874 26575 63124
subst 63102 63103 62999 63121 63125
refl 63099
law 63127
subst 63101 1634 62999 63126 63128
* 1 53059
= 62989 63130
subst 63131 313 6197 26151 62992
subst 62998 63099 63000 63129 63132
subst 62998 63000 62996 63098 63133
subst 62997 62988 62996 63134 62992
* 25874 57369
+ 17 3632
* 6197 63137
= 63138 1
+ 27814 36753
+ 57369 63140
+ 3637 62656
+ 63137 63142
= 63143 1
+ 5467 63140
+ 5 63145
+ 3632 63142
+ 17 63147
= 63148 25
= 63147 1
+ 27814 63020
+ 3632 62656
+ 3637 63152
= 63153 27826
refl 63151
law 63155
subst 63154 63020 62994 63021 63156
+ 3632 27826
+ 3637 27275
= 63158 63159
+ 1396 8
+ 1396 1
+ 5 63162
= 63161 63163
all 63164
spec 34 5467 6628
spec 63165 27814 63166
spec 63160 36753 63167
subst 63150 63151 62995 63157 63168
refl 63146
law 63170
subst 63149 63145 62995 63169 63171
+ 63137 1
+ 17 27275
= 63173 63174
spec 18782 5467 18783
spec 63175 63140 63176
subst 63144 63146 62996 63172 63177
* 51 57369
* 17 57369
+ 63179 63180
* 51 63137
* 127 63137
+ 63182 63183
= 63184 1
+ 57369 63180
+ 63137 63183
= 63187 63173
= 63183 1
+ 69 36776
+ 378 36777
= 63191 1
+ 27814 36776
+ 3637 36777
= 63194 27826
refl 63193
law 63196
subst 63195 36776 36753 36790 63197
+ 1 36777
= 63191 63199
refl 63190
law 63201
subst 63200 69 27814 27820 63202
subst 63192 63193 63140 63198 63203
* 127 25
+ 378 268
= 63205 63206
spec 27945 5 27946
spec 63207 5467 63208
subst 63189 63190 63140 63204 63209
refl 63186
law 63211
subst 63188 63180 63140 63210 63212
+ 1 63183
= 63184 63214
= 63182 1
+ 1120 62376
* 51 3632
+ 37509 63218
= 63219 1
+ 5 62376
+ 17 63218
= 63222 25
spec 56 5467 6628
refl 63221
law 63225
subst 63223 62376 5467 63224 63226
+ 1 63218
= 63219 63228
refl 63217
law 63230
subst 63229 1120 5 47970 63231
subst 63220 63221 57369 63227 63232
spec 61772 5467 61773
subst 63216 63217 57369 63233 63234
refl 63181
law 63236
subst 63215 63179 57369 63235 63237
subst 63185 63186 63141 63213 63238
spec 31916 57369 31917
subst 63139 63181 63141 63239 63240
subst 63139 63141 62996 63178 63241
* 25874 4056
* 6197 37058
= 63244 31914
refl 63243
law 63246
subst 63245 4056 57369 57399 63247
* 1 37058
= 62985 63249
refl 62979
law 63251
subst 63250 183 25874 26575 63252
subst 62987 63243 63136 63248 63253
subst 62987 63136 62996 63242 63254
subst 62987 62996 62988 63135 63255
subst 62987 62988 53286 62993 63256
subst 62986 62979 53286 63257 63252
* 58869 1
= 63259 62862
= 1 62982
= 62982 1
* 542 313
* 63263 53286
* 549 591
* 63265 58869
* 1 58869
= 63266 63267
spec 25700 313 25701
refl 63264
law 63270
subst 63268 63263 53286 63269 63271
= 1 63266
* 63265 1
* 549 601
= 63274 63275
spec 38936 313 38937
spec 63276 53286 63277
subst 63273 63264 62980 63278 63271
subst 63262 63264 62811 63272 63279
refl 62980
law 63281
subst 63261 62980 62811 63280 63282
refl 62812
law 63284
subst 63260 62811 62980 63283 63285
subst 62984 53286 62979 63258 63286
* 37058 1
* 31822 63288
* 62985 3769
= 63289 63290
* 55766 59
* 598 5855
= 63292 63293
all 63294
* 46506 59
* 1264 70
= 63296 63297
all 63298
all 63299
spec 384 183 6628
spec 63300 542 63301
spec 63295 4056 63302
spec 63291 62845 63303
subst 62978 62981 62812 63287 63304
refl 62866
law 63306
subst 62977 62866 62812 63305 63307
refl 62860
law 63309
subst 62976 62812 62866 63308 63310
subst 62865 62868 62851 62974 63311
+ 62857 1
= 62858 63313
refl 62856
law 63315
subst 63314 62810 62813 6628 63316
subst 62859 62860 62851 63312 63317
+ 62838 1
* 58870 63319
+ 62857 62952
= 63320 63321
* 62827 8
+ 62828 62958
= 63323 63324
all 63325
spec 74 53287 6628
spec 63326 62846 63327
spec 63322 1 63328
subst 62854 62856 62851 63318 63329
mp 62852 62853 63330
intro 63331
mp 62844 62848 63332
intro 63333
mp 62836 6628 63334
intro 63335
gen 63336
mp 62816 62825 63337
intro 63338
dne 63339
mp 62809 6628 63340
intro 63341
gen 63342
mp 62758 62800 63343
intro 63344
dne 63345
mp 62755 6628 63346
intro 63347
gen 63348
mp 408 6628 63349
intro 63350
dne 63351
intro 63352
intro 63353
intro 63354
intro 63355
gen 63356
gen 63357
gen 63358
gen 63359
mp 431 62745 63360
intro 63361
* 3509 69
= 63363 1
* 127 83
* 127 69
* 142 63366
= 63367 1
* 127 33372
* 161 163
= 1 63370
spec 10899 70 10905
refl 380
law 63373
subst 63371 380 63369 63372 63374
= 63367 2363
= 63366 1
= 1 36791
= 36791 1
= 36791 70
refl 33372
law 63381
subst 63380 70 2549 41453 63382
subst 63379 62690 62559 62709 63383
subst 63378 33372 62559 63384 63382
* 17 64
= 63022 1
= 63031 59
refl 3865
law 63389
subst 63388 69 27814 27820 63390
* 2549 5
spec 41807 5 41808
* 70 5
= 63039 2549
refl 63394
law 63396
subst 63395 70 2549 41453 63397
= 1 63039
spec 10883 5 41817
subst 63399 63394 63386 63400 63397
subst 63387 63394 63392 63398 63401
subst 63387 63392 3865 63393 63402
subst 63387 3865 62559 63391 63403
= 63366 268
refl 83
law 63406
subst 63405 59 64 11546 63407
subst 63377 63386 62559 63404 63408
subst 63377 62559 33372 63385 63409
refl 63365
law 63411
subst 63376 83 33372 63410 63412
subst 63368 63369 380 63375 63413
spec 61689 59 61690
subst 63364 63365 380 63414 63415
gen 63416
gen 63417
gen 63418
gen 63419
mp 385 63362 63420
intro 63421
* 17 1005
s 63423
= 1753 63424
imp 63425 89
all 63426
imp 63427 89
s 59
* 6 63429
= 63430 371
spec 63426 63429 6628
s 64
* 208 63433
* 1 56557
s 63435
= 63434 63436
* 6 5
s 63438
* 9643 63439
= 63440 1
+ 56557 63435
+ 56557 63442
+ 56557 63443
+ 1 63444
+ 1 63445
+ 1 63446
+ 51 63447
+ 51 63448
* 208 56934
s 63450
* 6 885
s 63452
= 1 63453
= 63453 1
+ 63448 51
+ 369 370
+ 369 63457
+ 369 63458
+ 5 63459
+ 5 63460
+ 5 63461
+ 51 63462
+ 63463 51
= 63464 1
+ 63447 51
+ 51 63466
+ 63462 51
+ 51 63468
= 63469 246
= 63468 1
+ 51 63446
+ 1 63472
spec 30047 63446 30049
+ 63446 51
+ 1 63475
+ 63461 51
+ 5 63477
= 63478 8
= 63477 1
+ 51 63445
+ 1 63481
spec 30047 63445 30049
+ 63445 51
+ 1 63484
+ 63460 51
+ 5 63486
= 63487 8
= 63486 1
+ 51 63444
+ 1 63490
spec 30047 63444 30049
+ 63444 51
+ 1 63493
+ 63459 51
+ 5 63495
= 63496 8
= 63495 1
+ 51 63443
+ 56557 63499
+ 369 246
= 63501 57729
spec 57720 51 57721
spec 63502 63443 63503
+ 63443 51
+ 56557 63505
+ 63458 51
+ 369 63507
= 63508 891
= 63507 1
+ 51 63442
+ 56557 63511
spec 63502 63442 63503
+ 63442 51
+ 56557 63514
+ 63457 51
+ 369 63516
= 63517 891
= 63516 1
+ 51 63435
+ 56557 63520
spec 63502 63435 63503
+ 63435 51
+ 56557 63523
+ 370 51
+ 369 63525
= 63526 891
+ 370 1
+ 1 370
= 63528 63529
spec 15 63435 6628
spec 63530 51 63531
refl 63524
law 63533
subst 63527 63523 63520 63532 63534
+ 63457 1
+ 369 63528
= 63536 63537
+ 1005 5
+ 63539 1
= 63540 57717
all 63541
spec 23 56557 6628
spec 63542 63435 63543
spec 63538 51 63544
subst 63519 63524 63521 63535 63545
subst 63519 63521 63511 63522 63546
refl 63515
law 63548
subst 63518 63514 63511 63547 63549
+ 63458 1
+ 369 63536
= 63551 63552
spec 63542 63442 63543
spec 63553 51 63554
subst 63510 63515 63512 63550 63555
subst 63510 63512 63499 63513 63556
refl 63506
law 63558
subst 63509 63505 63499 63557 63559
+ 63459 1
+ 369 63551
= 63561 63562
spec 63542 63443 63543
spec 63563 51 63564
subst 63498 63506 63500 63560 63565
subst 63498 63500 63490 63504 63566
refl 63494
law 63568
subst 63497 63493 63490 63567 63569
+ 63460 1
+ 5 63561
= 63571 63572
spec 22 63444 24104
spec 63573 51 63574
subst 63489 63494 63491 63570 63575
subst 63489 63491 63481 63492 63576
refl 63485
law 63578
subst 63488 63484 63481 63577 63579
+ 63461 1
+ 5 63571
= 63581 63582
spec 22 63445 24104
spec 63583 51 63584
subst 63480 63485 63482 63580 63585
subst 63480 63482 63472 63483 63586
refl 63476
law 63588
subst 63479 63475 63472 63587 63589
+ 63462 1
+ 5 63581
= 63591 63592
spec 22 63446 24104
spec 63593 51 63594
subst 63471 63476 63473 63590 63595
subst 63471 63473 63448 63474 63596
refl 63467
law 63598
subst 63470 63466 63448 63597 63599
+ 63463 1
+ 51 63591
= 63601 63602
spec 11839 63447 11840
spec 63603 51 63604
subst 63465 63467 63449 63600 63605
s 63448
= 1 63464
+ 63448 0
s 63609
+ 63463 0
s 63611
= 63612 208
add0 63448
law 63614
refl 63610
law 63616
subst 63613 63609 63448 63615 63617
addS 63448 0
law 63619
subst 63465 63610 63607 63618 63620
refl 63456
law 63622
subst 63608 63456 63607 63621 63623
= 63453 208
= 63452 1
* 246 57617
+ 5 369
+ 5 63628
+ 51 63629
* 11835 63630
= 63631 1
+ 1 63443
+ 57617 63633
+ 5 63458
+ 63630 63635
= 63636 1
+ 57616 63633
+ 51 63638
+ 63629 63635
+ 51 63640
= 63641 246
= 63640 1
+ 57615 63633
+ 1 63644
+ 63628 63635
+ 5 63646
= 63647 8
= 63646 1
+ 56557 63633
+ 1 63650
+ 369 63635
+ 5 63652
= 63653 8
spec 57716 63443 57722
refl 63651
law 63656
subst 63654 63650 63445 63655 63657
+ 63628 1
= 63659 57715
spec 22 56557 24104
spec 63660 63633 63661
subst 63649 63651 63446 63658 63662
refl 63645
law 63664
subst 63648 63644 63446 63663 63665
+ 63629 1
+ 5 63659
= 63667 63668
spec 22 57615 24104
spec 63669 63633 63670
subst 63643 63645 63447 63666 63671
refl 63639
law 63673
subst 63642 63638 63447 63672 63674
+ 63630 1
+ 51 63667
= 63676 63677
spec 11839 57616 11840
spec 63678 63633 63679
subst 63637 63639 63448 63675 63680
* 51 57617
* 1 57617
+ 63682 63683
* 51 63630
* 5 63630
+ 63685 63686
= 63687 1
+ 57617 63683
+ 63630 63686
= 63690 63676
= 63686 1
* 1 57616
+ 52 63693
* 5 63629
+ 6432 63695
= 63696 1
+ 1 63693
+ 5 63695
= 63699 8
= 63695 1
* 1 57615
+ 56557 63702
* 5 63628
+ 369 63704
= 63705 891
* 5 8
+ 369 59
= 63707 63708
spec 73 1 57645
spec 63709 56557 63710
refl 63703
law 63712
subst 63706 63702 63442 63711 63713
spec 63709 57615 63710
subst 63701 63703 63443 63714 63715
refl 63698
law 63717
subst 63700 63693 63443 63716 63718
+ 1 63695
= 63696 63720
refl 63694
law 63722
subst 63721 52 1 37022 63723
subst 63697 63698 63633 63719 63724
spec 57644 57616 57646
subst 63692 63694 63633 63725 63726
refl 63689
law 63728
subst 63691 63683 63633 63727 63729
+ 1 63686
= 63687 63731
= 63685 1
* 51 57616
+ 875 63734
* 51 63629
+ 875 63736
= 63737 1
+ 51 63734
+ 51 63736
= 63740 246
= 63736 1
* 51 57615
+ 55 63743
* 51 63628
+ 1120 63745
= 63746 1
+ 1 63743
+ 5 63745
= 63749 8
= 63745 1
* 51 56557
+ 55 63752
* 51 369
+ 1120 63754
= 63755 1
+ 1 63752
+ 5 63754
= 63758 8
spec 56 56557 6628
refl 63757
law 63761
subst 63759 63752 56557 63760 63762
+ 1 63754
= 63755 63764
refl 63753
law 63766
subst 63765 55 1 32390 63767
subst 63756 63757 57615 63763 63768
spec 11868 1 11869
spec 11867 56557 63770
subst 63751 63753 57615 63769 63771
refl 63748
law 63773
subst 63750 63743 57615 63772 63774
+ 1 63745
= 63746 63776
refl 63744
law 63778
subst 63777 55 1 32390 63779
subst 63747 63748 57616 63775 63780
spec 11867 57615 63770
subst 63742 63744 57616 63781 63782
refl 63739
law 63784
subst 63741 63734 57616 63783 63785
+ 1 63736
= 63737 63787
refl 63735
law 63789
subst 63788 875 51 7683 63790
subst 63738 63739 57617 63786 63791
spec 11864 57616 11870
subst 63733 63735 57617 63792 63793
refl 63684
law 63795
subst 63732 63682 57617 63794 63796
subst 63688 63689 63634 63730 63797
spec 11887 57617 25678
subst 63632 63684 63634 63798 63799
subst 63632 63634 63448 63681 63800
* 246 56934
* 11835 885
= 63803 11885
refl 63802
law 63805
subst 63804 56934 57617 57690 63806
* 1 885
= 63452 63808
refl 63450
law 63810
subst 63809 208 246 9882 63811
subst 63626 63802 63627 63807 63812
subst 63626 63627 63448 63801 63813
refl 63451
law 63815
subst 63625 63450 63448 63814 63816
subst 63455 63607 63456 63624 63817
subst 63455 63456 63449 63606 63818
subst 63454 63451 63449 63819 63816
+ 51 57615
* 11833 63821
+ 51 11835
+ 51 63628
* 63823 63824
= 63825 1
+ 1 63633
+ 51 63827
+ 63821 63828
+ 5 63635
+ 51 63830
+ 63824 63831
= 63832 1
+ 57615 63828
+ 51 63834
+ 63628 63831
+ 51 63836
= 63837 246
= 63836 1
+ 56557 63828
+ 1 63840
+ 369 63831
+ 5 63842
= 63843 8
= 63842 1
+ 56557 63827
+ 51 63846
+ 369 63830
+ 51 63848
= 63849 246
= 63848 1
spec 57716 63633 57722
subst 63851 63651 63446 63658 63852
refl 63847
law 63854
subst 63850 63846 63446 63853 63855
spec 63502 63827 63503
subst 63845 63847 63472 63856 63857
refl 63841
law 63859
subst 63844 63840 63472 63858 63860
spec 63660 63828 63661
subst 63839 63841 63473 63861 63862
subst 63839 63473 63448 63474 63863
refl 63835
law 63865
subst 63838 63834 63448 63864 63866
+ 63824 1
+ 51 63659
= 63868 63869
spec 11839 57615 11840
spec 63870 63828 63871
subst 63833 63835 63449 63867 63872
* 51 63821
* 246 63821
+ 63874 63875
* 51 63824
* 11835 63824
+ 63877 63878
= 63879 1
+ 63821 63875
+ 63824 63878
= 63882 63868
= 63878 1
+ 1 63442
+ 63821 63885
+ 5 63457
+ 63824 63887
= 63888 1
+ 57615 63885
+ 51 63890
+ 63628 63887
+ 51 63892
= 63893 246
= 63892 1
+ 56557 63885
+ 1 63896
+ 369 63887
+ 5 63898
= 63899 8
spec 57716 63442 57722
refl 63897
law 63902
subst 63900 63896 63633 63901 63903
spec 63660 63885 63661
subst 63895 63897 63827 63904 63905
refl 63891
law 63907
subst 63894 63890 63827 63906 63908
spec 63870 63885 63871
subst 63889 63891 63828 63909 63910
* 1 63821
+ 63874 63912
* 5 63824
+ 63877 63914
= 63915 1
+ 63821 63912
+ 63824 63914
= 63918 63868
= 63914 1
+ 52 63702
+ 6432 63704
= 63922 1
+ 1 63702
+ 5 63704
= 63925 8
refl 63924
law 63927
subst 63926 63702 63442 63711 63928
+ 1 63704
= 63922 63930
refl 63921
law 63932
subst 63931 52 1 37022 63933
subst 63923 63924 63885 63929 63934
spec 57644 57615 57646
subst 63920 63921 63885 63935 63936
refl 63917
law 63938
subst 63919 63912 63885 63937 63939
+ 1 63914
= 63915 63941
= 63877 1
+ 875 63743
+ 875 63745
= 63945 1
+ 51 63743
+ 51 63745
= 63948 246
refl 63947
law 63950
subst 63949 63743 57615 63772 63951
= 63945 63776
refl 63944
law 63954
subst 63953 875 51 7683 63955
subst 63946 63947 63821 63952 63956
spec 11864 57615 11870
subst 63943 63944 63821 63957 63958
refl 63913
law 63960
subst 63942 63874 63821 63959 63961
subst 63916 63917 63886 63940 63962
spec 11887 63821 25678
subst 63884 63913 63886 63963 63964
subst 63884 63886 63828 63911 63965
refl 63881
law 63967
subst 63883 63875 63828 63966 63968
+ 1 63878
= 63879 63970
refl 63876
law 63972
subst 63971 63874 63821 63959 63973
subst 63880 63881 63829 63969 63974
* 63823 1
+ 55 11885
= 63976 63977
spec 11888 246 11889
spec 63978 63821 63979
subst 63826 63876 63829 63975 63980
subst 63826 63829 63449 63873 63981
* 208 1
s 63983
* 11833 63984
* 63823 63439
= 63986 63976
= 63439 1
+ 57615 51
+ 63628 51
= 63990 1
+ 1 57692
spec 30047 56557 30049
+ 1 57737
+ 5 57739
= 63995 8
refl 63994
law 63997
subst 63996 57737 57692 57738 63998
spec 63660 51 63661
subst 63991 63994 63992 63999 64000
subst 63991 63992 63821 63993 64001
s 57615
= 1 63990
+ 57615 0
s 64005
+ 63628 0
s 64007
= 64008 208
add0 57615
law 64010
refl 64006
law 64012
subst 64009 64005 57615 64011 64013
addS 57615 0
law 64015
subst 63991 64006 64003 64014 64016
refl 63989
law 64018
subst 64004 63989 64003 64017 64019
= 63439 208
= 63438 1
* 246 1
* 11835 5
= 64024 1
+ 55 56557
+ 1120 369
= 64027 57637
refl 64026
law 64029
subst 64028 55 1 32390 64030
spec 11887 1 25678
subst 64025 64026 57615 64031 64032
= 63438 64
refl 63983
law 64035
subst 64034 208 246 9882 64036
subst 64022 64023 57615 64033 64037
refl 63984
law 64039
subst 64021 63983 57615 64038 64040
subst 63988 64003 63989 64020 64041
subst 63988 63989 63821 64002 64042
refl 63985
law 64044
subst 63987 63984 63821 64043 64045
* 1 63439
= 63440 64047
s 208
= 9643 1
+ 246 51
+ 11835 51
= 64052 1
+ 51 5095
+ 51 9863
= 64055 246
refl 64054
law 64057
subst 64056 5095 246 9862 64058
spec 11838 51 57623
subst 64053 64054 11833 64059 64060
s 246
= 1 64052
+ 246 0
s 64064
+ 11835 0
s 64066
= 64067 208
add0 246
law 64069
refl 64065
law 64071
subst 64068 64064 246 64070 64072
addS 246 0
law 64074
subst 64053 64065 64062 64073 64075
refl 64051
law 64077
subst 64063 64051 64062 64076 64078
= 9643 208
refl 64049
law 64081
subst 64080 208 246 9882 64082
subst 64050 64062 64051 64079 64083
subst 64050 64051 11833 64061 64084
* 64049 63984
refl 64086
law 64087
subst 64048 64049 11833 64085 64088
subst 63441 63985 63822 64046 64089
subst 63441 63822 63449 63982 64090
subst 63441 63449 63451 63820 64091
subst 63437 208 5 44547 64092
mp 63431 63432 64093
intro 64094
mp 63428 6628 64095
intro 64096
gen 64097
mp 211 44540 64098
intro 64099
dne 64100
intro 64101
gen 64102
mp 377 63422 64103
intro 64104
mp 207 44833 34834
intro 64106
gen 64107
mp 368 64105 64108
intro 64109
imp 346 89
all 64111
= 59238 17
imp 64113 89
all 64114
imp 64115 89
imp 64116 89
imp 646 64117
imp 64118 89
imp 64119 89
all 64120
imp 64121 89
* 208 5
spec 330 64123 6628
spec 64122 17 64124
imp 654 89
all 64126
imp 64127 89
spec 64126 1 6628
imp 59245 654
* 411 1
+ 64131 5
= 64132 542
imp 64133 89
all 64134
imp 64135 89
imp 64136 89
imp 53024 64137
imp 64138 89
imp 64139 53033
all 64140
= 339 549
imp 64142 89
all 64143
imp 64144 89
imp 64145 89
imp 337 64146
imp 64147 89
= 549 348
imp 64149 89
all 64150
imp 64151 89
imp 64152 89
imp 337 64153
imp 64154 89
imp 64148 64155
all 64156
all 64157
spec 359 127 6628
spec 64158 17 64159
spec 64141 5 64160
spec 64130 1 64161
mp 346 64162 6628
mp 355 64129 64163
intro 64164
mp 64128 6628 64165
intro 64166
gen 64167
mp 64112 64125 64168
intro 64169
dne 64170
gen 64171
gen 64172
gen 64173
mp 366 64110 64174
intro 64175
mp 345 6628 59384
intro 64177
dne 64178
mp 337 6628 64179
mp 343 6628 6628
intro 64181
intro 64182
mp 345 6628 64183
intro 64184
dne 64185
spec 494 1 6628
= 1 59397
subst 64188 339 142 6628 59405
subst 10474 339 348 59406 64189
mp 349 64187 64190
intro 64191
mp 496 6628 64192
intro 64193
gen 64194
mp 342 64186 64195
intro 64196
dne 64197
mp 352 64180 64198
intro 64199
intro 64200
gen 64201
gen 64202
gen 64203
gen 64204
mp 360 64176 64205
intro 64206
= 319 183
imp 64208 89
all 64209
imp 64210 89
imp 64211 89
imp 317 64212
imp 64213 89
imp 64214 89
all 64215
imp 64216 89
imp 329 64217
all 64218
= 44548 0
imp 64220 89
all 64221
imp 64222 89
imp 64223 89
imp 8060 64224
imp 64225 89
imp 64226 89
all 64227
imp 64228 89
ind 329
+ 58 0
= 64231 0
imp 64232 89
all 64233
imp 64234 89
imp 64235 89
imp 250 64236
imp 64237 89
spec 64227 0 6628
mp 250 6628 62760
* 208 0
+ 64241 0
= 64242 0
spec 64233 0 6628
* 6 0
+ 64245 0
= 64246 1
mul0 208
law 64248
add0 64241
law 64250
subst 64247 64241 0 64249 64251
mp 64243 64244 64252
intro 64253
mp 64235 64240 64254
intro 64255
mp 64238 64239 64256
intro 64257
mp 64229 64230 64258
+ 601 5
= 64260 313
imp 64261 89
all 64262
imp 64263 89
imp 64264 89
imp 41953 64265
imp 64266 89
imp 64267 89
all 64268
imp 64269 89
mp 323 6628 6628
intro 64271
intro 64272
mp 325 6628 64273
intro 64274
dne 64275
+ 46044 5
= 64277 591
imp 64278 89
all 64279
imp 64280 89
imp 64281 89
imp 44574 64282
imp 64283 89
imp 64284 89
all 64285
imp 64286 89
= 6 313
imp 64288 89
= 9803 591
imp 64290 89
all 64291
imp 64292 89
+ 601 183
= 64294 313
imp 64295 89
all 64296
imp 64297 89
imp 64298 89
imp 64293 64299
imp 64300 89
spec 64285 6 6628
imp 26510 89
imp 64303 45338
imp 7851 64304
spec 225 6 6628
spec 64305 313 64306
mp 58643 64307 6628
mp 64289 64308 6628
mp 64293 6628 64309
+ 318 6
= 64311 183
spec 64296 1 6628
+ 598 183
= 64314 1
s 319
s 59427
= 64317 208
refl 64316
law 64319
subst 64318 319 17 6628 64320
addS 318 5
law 64322
subst 64315 64316 183 64321 64323
mp 64312 64313 64324
intro 64325
mp 64298 64310 64326
intro 64327
mp 64301 64302 64328
intro 64329
mp 64287 6628 64330
intro 64331
+ 601 0
= 64333 313
imp 64334 89
all 64335
imp 64336 89
imp 64337 89
imp 42624 64338
imp 64339 89
spec 64285 0 6628
spec 250 127 6628
mp 42624 6628 64342
* 313 208
+ 64344 0
= 64345 183
spec 64335 208 6628
+ 59815 0
= 64348 1
+ 318 313
= 59662 1
+ 64 1
+ 64 183
= 64352 64353
= 1 591
= 1 183
refl 6
law 64357
subst 64356 6 313 6628 64358
subst 64355 313 6 64359 27841
+ 58 6
refl 64361
law 64362
subst 64354 6 313 64360 64363
subst 64351 64311 183 64324 64364
mulS 313 1
law 64366
add0 64344
law 64368
subst 64349 64344 64350 64367 64369
subst 64349 64350 183 64365 64370
mp 64346 64347 64371
intro 64372
mp 64337 64343 64373
intro 64374
mp 64340 64341 64375
intro 64376
mp 64287 6628 64377
intro 64378
mp 64289 64332 64379
intro 64380
dne 64381
mp 64287 6628 64382
intro 64383
gen 64384
mp 322 64276 64385
intro 64386
dne 64387
intro 64388
mp 325 6628 59554
intro 64390
dne 64391
mp 317 64389 64392
mp 64270 6628 64393
intro 64394
gen 64395
mp 328 6628 64396
intro 64397
dne 64398
intro 64399
gen 64400
mp 64219 64259 64401
gen 64402
mp 331 64207 64403
intro 64404
imp 45343 298
imp 259 64406
all 64407
imp 64408 302
imp 64409 89
imp 64410 89
imp 259 64411
imp 64412 89
imp 64413 89
all 64414
imp 64415 89
imp 310 64416
all 64417
imp 3272 298
imp 259 64419
all 64420
imp 64421 215
imp 64422 89
imp 64423 89
imp 259 64424
imp 64425 89
imp 64426 89
all 64427
imp 64428 89
ind 310
= 59 183
imp 64431 89
all 64432
imp 64433 89
imp 3272 64434
imp 259 64435
all 64436
imp 117 89
imp 64437 64438
imp 64439 89
imp 64440 89
imp 250 64441
imp 64442 89
spec 64427 208 6628
spec 196 0 6628
spec 7901 1 7902
spec 7900 0 64446
mp 259 64447 6628
mp 3272 64448 6628
mp 9723 64445 64449
intro 64450
dne 64451
intro 64452
intro 64453
gen 64454
mp 64437 6628 64455
mp 117 64456 59220
intro 64457
mp 64440 64240 64458
intro 64459
mp 64443 64444 64460
intro 64461
mp 64429 64430 64462
imp 10248 298
imp 259 64464
all 64465
imp 64466 56788
imp 64467 89
imp 64468 89
imp 259 64469
imp 64470 89
imp 64471 89
all 64472
imp 64473 89
* 5 183
= 246 64475
imp 64476 89
all 64477
imp 64478 89
* 17 313
= 59 64480
imp 64481 89
all 64482
imp 64483 89
imp 45343 64484
imp 259 64485
all 64486
= 128 64475
imp 64488 89
all 64489
imp 64490 89
imp 64491 89
imp 64487 64492
imp 64493 89
imp 64494 89
imp 64479 64495
imp 64496 89
spec 64472 57684 6628
spec 265 6 56020
mp 259 64499 6628
spec 250 5 6628
mp 9812 64500 64501
mp 64479 6628 64502
imp 64356 89
spec 41354 183 41356
imp 393 446
imp 259 64506
spec 64507 1 6628
mp 259 64508 6628
spec 281 17 8108
spec 224 183 57035
mp 45343 64511 6628
mp 64504 64512 6628
mp 317 64510 64513
mp 294 64509 64514
mp 298 64505 64515
mp 64484 6628 64516
intro 64517
= 64 64475
spec 64482 5 6628
= 2549 64480
subst 847 1 183 6628 6731
= 318 39156
spec 66 183 6628
spec 64523 5 64524
subst 64521 183 1 64522 64525
mp 64519 64520 64526
intro 64527
mp 64484 6628 64528
intro 64529
mp 64504 64518 64530
intro 64531
dne 64532
intro 64533
intro 64534
gen 64535
mp 64487 6628 64536
= 8 64475
imp 64538 89
all 64539
imp 64540 89
spec 57102 1 57103
spec 60041 57684 64542
mp 136 64543 6628
spec 289 1 6628
spec 288 6 64545
mp 9812 64546 64501
mp 64541 64544 64547
mp 64491 64537 64548
intro 64549
mp 64494 64503 64550
intro 64551
mp 64497 64498 64552
intro 64553
intro 64554
mp 136 6628 6628
intro 64556
intro 64557
mp 303 6628 64558
intro 64559
dne 64560
mp 136 64555 64561
intro 64562
mp 301 6628 6628
intro 64564
intro 64565
mp 303 6628 64566
intro 64567
dne 64568
mp 301 64563 64569
intro 64570
mp 304 6628 6628
intro 64572
intro 64573
mp 306 6628 64574
intro 64575
dne 64576
mp 304 64571 64577
intro 64578
mp 306 6628 58609
intro 64580
dne 64581
mp 259 64579 64582
intro 64583
mp 307 64584 6628
mp 64474 6628 64585
intro 64586
gen 64587
mp 309 6628 64588
intro 64589
dne 64590
intro 64591
gen 64592
mp 64418 64463 64593
gen 64594
mp 312 64405 64595
intro 64596
+ 27924 1
= 64598 69
imp 64599 89
all 64600
imp 64601 89
= 25 27924
imp 64603 89
all 64604
imp 64605 89
= 128 7698
imp 64607 89
all 64608
imp 64609 89
+ 7698 1
= 64611 5
imp 64612 89
all 64613
imp 64614 89
imp 64615 136
imp 64610 64616
spec 60042 6432 60043
spec 64617 59 64618
= 5 6432
spec 59902 6432 59903
= 1 27924
refl 6432
law 64623
subst 64622 6432 5 54763 64624
mp 64620 64621 64625
mp 64606 64619 64626
= 64611 163
imp 64628 89
all 64629
imp 64630 89
imp 259 64631
imp 14835 64632
all 27650
spec 26966 5 26967
spec 64634 51 64635
spec 64633 1 64636
mp 41854 64637 41872
mp 259 64638 6628
mp 64602 64627 64639
intro 64640
gen 64641
gen 64642
mp 290 64597 64643
intro 64644
+ 25881 1
= 64646 9863
imp 64647 89
all 64648
imp 64649 89
= 31996 18
imp 64651 89
all 64652
imp 64653 89
imp 64654 2513
all 64655
spec 181 5 6628
spec 64656 1 64657
spec 179 51 64658
= 184 9863
imp 64660 89
all 64661
imp 64662 89
= 64646 183
imp 64664 89
all 64665
imp 64666 89
+ 25883 1
= 64668 313
imp 64669 89
all 64670
imp 64671 89
= 64668 5
imp 64673 89
all 64674
imp 64675 89
imp 7851 64676
imp 64672 64677
+ 12422 1
= 64679 17
imp 64680 89
all 64681
imp 64682 89
= 64679 5
imp 64684 89
all 64685
imp 64686 89
imp 123 64687
imp 64683 64688
all 64689
spec 140 9863 6628
spec 64690 6 64691
spec 64678 5095 64692
= 9863 6
imp 26513 64676
spec 125 9863 6628
spec 64695 6 64696
subst 64356 6 11835 26528 64358
subst 26513 11835 6 64698 26511
mp 64694 64697 64699
mp 64667 64693 64700
= 7 9863
imp 64702 89
all 64703
imp 64704 89
spec 56655 5095 56656
mp 188 64706 6628
= 208 5095
spec 50713 5095 50714
subst 9864 5095 246 9862 9880
subst 9860 246 5095 64710 9882
mp 64708 64709 64711
mp 64705 64707 64712
mp 64663 64701 64713
mp 64650 64659 64714
intro 64715
gen 64716
gen 64717
mp 283 64645 64718
intro 64719
= 2363 378
imp 64721 89
all 64722
imp 64723 89
* 127 64
= 64725 69
spec 64722 64 6628
* 142 27814
= 64728 1
* 268 5
* 3415 17
= 64731 2549
refl 64730
law 64733
subst 64732 268 17 6628 64734
= 1 64731
spec 36783 5 40968
subst 64736 64730 64725 64737 64734
subst 64729 64730 69 64735 64738
mp 64726 64727 64739
intro 64740
mp 64724 6628 64741
intro 64742
gen 64743
mp 271 6628 64744
intro 64745
dne 64746
intro 64747
gen 64748
gen 64749
gen 64750
mp 280 64720 64751
intro 64752
+ 875 1
= 64754 69
imp 64755 89
all 64756
imp 64757 89
= 64754 5
imp 64759 89
all 64760
imp 64761 89
imp 64762 259
imp 879 64763
spec 7901 875 7902
spec 64764 59 64765
= 51 875
imp 7924 259
spec 125 51 6628
spec 64768 875 64769
mp 64767 64770 57789
mp 879 64766 64771
= 64754 163
imp 64773 89
all 64774
imp 64775 89
imp 259 64776
imp 523 64777
= 60085 3415
imp 64779 89
all 64780
imp 64781 89
imp 123 64782
imp 389 64783
all 64784
spec 60100 5 60101
spec 64785 51 64786
spec 64778 1 64787
mp 255 64788 6628
mp 259 64789 6628
mp 64758 64772 64790
intro 64791
intro 64792
gen 64793
gen 64794
mp 267 64753 64795
intro 64796
gen 42932
mp 251 64797 64798
intro 64799
= 236 235
= 235 10649
imp 64802 14491
imp 2060 64803
= 10649 236
imp 64805 2732
imp 2513 64806
all 64807
spec 241 5 6628
spec 64808 17 64809
spec 64804 1 64810
mp 405 64811 56792
= 1 5425
refl 235
law 64814
subst 64813 235 236 6628 64815
mp 64801 64812 64816
subst 1043 5 17 64817 7589
mp 37 6628 64818
intro 64819
= 10649 235
imp 64821 33902
imp 147 64822
* 142 208
= 64824 236
imp 64825 42466
imp 44147 64826
all 64827
spec 241 17 6628
spec 64828 5 64829
spec 64823 1 64830
mp 132 64831 6628
mp 237 64832 6628
mp 37 6628 64833
intro 64834
mp 56787 64820 64835
intro 64836
dne 64837
intro 64838
gen 64839
gen 64840
gen 64841
mp 245 64800 64842
intro 64843
= 57684 0
= 142 143
subst 64846 0 1 7972 23319
subst 10054 128 17 6628 64847
intro 64848
= 64352 0
= 27825 0
imp 64851 206
spec 233 64 6628
spec 64852 1 64853
+ 27814 5
= 64855 1
= 1 64475
mulS 1 5
law 64858
refl 57684
law 64860
subst 64857 57684 64352 64859 64861
subst 64856 57684 0 6628 64862
mp 64850 64854 64863
mp 206 64849 64864
intro 64865
+ 5425 57684
+ 5425 0
= 64867 64868
+ 1 64475
= 64870 9866
= 64475 0
imp 64871 64872
+ 1 64480
= 64874 13
= 64480 5
imp 64875 64876
all 64877
spec 46 57684 6628
spec 64878 0 64879
spec 64873 5425 64880
+ 5400 64475
= 64882 1
* 128 6
* 12421 183
= 64885 1
+ 5400 0
= 1 64887
add0 5425
law 64889
refl 64868
law 64891
subst 64888 64868 5425 64890 64892
subst 27418 5425 5371 6628 27456
subst 27918 5425 64868 64893 64894
= 64885 4057
refl 64884
law 64897
subst 64896 128 17 6628 64898
subst 64886 5371 64868 64895 64899
+ 64 27417
+ 1 64901
= 1 64885
* 5024 11835
* 12434 25874
= 64905 1
+ 1 64
+ 64907 27417
+ 62999 1
+ 5 27825
= 64909 64910
spec 22 64 24104
spec 64911 27417 64912
* 1 11835
+ 64914 27420
* 5 25874
+ 64916 27421
= 64917 1
+ 64907 27420
+ 62999 27421
= 64920 64909
refl 64919
law 64922
subst 64921 27420 27417 27453 64923
+ 1 27421
= 64917 64925
= 64916 1
+ 52 64
+ 6432 27814
= 64929 27815
refl 64928
law 64931
subst 64930 52 1 37022 64932
spec 57644 5 57646
subst 64927 64928 64907 64933 64934
refl 64915
law 64936
subst 64926 64914 64907 64935 64937
subst 64918 64919 64908 64924 64938
* 12434 1
+ 59 2363
= 64940 64941
spec 79 127 60588
spec 64942 11835 64943
subst 64906 64915 64908 64939 64944
subst 64906 64908 64902 64913 64945
* 5024 6
* 12434 183
= 64948 64940
refl 64947
law 64950
subst 64949 6 11835 26528 64951
spec 26135 1 26136
subst 64896 128 5024 64953 64898
subst 64886 64947 64904 64952 64954
subst 64886 64904 64902 64946 64955
subst 64903 64884 64902 64956 64898
+ 27417 64907
+ 3632 142
+ 64959 62999
= 64960 1
+ 64 127
+ 1 64962
+ 5467 64963
+ 27814 142
+ 5 64965
+ 3632 64966
= 64967 1
+ 5467 64962
+ 1 64969
+ 3632 64965
+ 5 64971
= 64972 8
+ 3632 27825
+ 27814 27275
= 64974 64975
spec 63165 64 63166
spec 64976 127 64977
refl 64970
law 64979
subst 64973 64969 64901 64978 64980
spec 63165 1 63166
spec 62265 64962 64982
subst 64968 64970 64902 64981 64983
+ 127 64907
+ 5467 64985
+ 142 62999
+ 3632 64987
= 64988 27275
= 64987 1
+ 127 64
+ 1 64991
+ 142 27814
+ 5 64993
= 64994 8
spec 26135 64 26136
refl 64992
law 64997
subst 64995 64991 64962 64996 64998
spec 31964 64 60875
subst 64990 64992 64963 64999 65000
refl 64986
law 65002
subst 64989 64985 64963 65001 65003
+ 64959 1
+ 3632 143
= 65005 65006
+ 1396 5
+ 65008 1
= 65009 63161
all 65010
spec 23 5467 6628
spec 65011 127 65012
spec 65007 64907 65013
subst 64961 64986 64964 65004 65014
subst 64961 64964 64902 64984 65015
+ 27417 57684
+ 64959 64475
= 65018 65005
= 64475 1
= 64475 59
subst 65021 6 11835 26528 64861
subst 65020 64914 64907 64935 65022
refl 65017
law 65024
subst 65019 57684 64907 65023 65025
= 64882 64870
refl 64867
law 65028
subst 65027 5425 27417 27458 65029
subst 64883 65017 64958 65026 65030
subst 64883 64958 64902 65016 65031
subst 64883 64902 64884 64957 65032
subst 64883 64884 64868 64900 65033
mp 64869 64881 65034
mp 64845 64866 65035
mp 33902 6628 65036
intro 65037
gen 65038
mp 131 6628 65039
intro 65040
dne 65041
intro 65042
intro 65043
gen 65044
gen 65045
gen 65046
mp 242 64844 65047
intro 65048
+ 5 208
= 65050 0
imp 65051 9649
imp 232 65052
all 65053
= 9866 0
imp 65055 2598
ind 232
mp 65056 65057 42910
= 9 0
nz 8
law 65060
= 25611 1
+ 17 6
= 1 65063
addS 5 1
law 65065
refl 65050
law 65067
subst 65064 65050 9 65066 65068
subst 65062 65050 0 6628 65069
mp 65059 65061 65070
intro 65071
dne 65072
intro 65073
intro 65074
gen 65075
mp 65054 65058 65076
gen 65077
mp 234 65049 65078
intro 65079
spec 53495 1 53496
mp 123 65081 6628
mp 202 65082 6628
mp 201 48951 65083
mp 219 65084 6628
mp 48944 48945 65085
intro 65086
dne 65087
intro 65088
intro 65089
gen 65090
gen 65091
mp 230 65080 65092
intro 65093
spec 935 1 6628
= 45441 1
= 1 148
refl 150
law 65098
subst 65097 150 17 6628 65099
subst 2762 17 150 65100 8838
= 45441 143
+ 51 5024
+ 127 208
+ 142 6
= 1 65105
= 65105 1
+ 142 11835
= 65108 1
+ 51 12421
= 65110 246
refl 31960
law 65112
subst 65111 128 5024 64953 65113
spec 26176 1 26179
subst 65109 31960 65103 65114 65115
= 65105 143
refl 65104
law 65118
subst 65117 208 246 9882 65119
subst 65107 31959 65103 65116 65120
subst 65106 65104 65103 65121 65119
+ 6197 1
+ 9910 5
= 65124 1
+ 9910 1
= 65126 26175
spec 11839 127 11840
spec 65127 1 65128
subst 65125 31960 65103 65114 65129
= 45441 13
refl 695
law 65132
subst 65131 313 6197 26151 65133
subst 65096 65123 65103 65130 65134
subst 65096 65103 65104 65122 65135
subst 65102 208 5 44547 65136
subst 65096 150 17 65101 65137
mp 2018 65095 65138
intro 65139
mp 937 6628 65140
intro 65141
gen 65142
mp 211 44834 65143
intro 65144
dne 65145
mp 2021 6628 65146
intro 65147
= 127 128
subst 65149 0 1 7972 54793
subst 6157 25 5 6628 65150
mp 37 6628 65151
intro 65152
dne 65153
mp 2021 6628 65154
intro 65155
mp 207 65148 65156
intro 65157
dne 65158
mp 2021 6628 65159
intro 65160
gen 65161
mp 122 6628 65162
intro 65163
dne 65164
intro 65165
intro 65166
gen 65167
gen 65168
mp 226 65094 65169
intro 65170
imp 802 45311
all 65172
imp 221 65173
all 65174
imp 112 89
imp 65176 3272
all 65177
ind 221
mp 112 6628 7931
intro 65180
dne 65181
intro 65182
gen 65183
mp 65178 65179 65184
spec 189 17 10989
spec 56789 1 6628
imp 665 42646
spec 190 17 6628
spec 65188 1 65189
mp 136 65190 6628
subst 14792 208 5 44547 65191
mp 2021 6628 65192
intro 65193
mp 302 65187 65194
mp 294 65186 65195
subst 10248 208 5 44547 65196
mp 41881 6628 65197
intro 65198
gen 65199
mp 211 44834 65200
intro 65201
dne 65202
mp 45311 6628 65203
intro 65204
spec 112 6 6628
subst 45343 0 1 7972 65206
mp 45311 6628 65207
intro 65208
mp 207 65205 65209
intro 65210
dne 65211
intro 65212
gen 65213
intro 65214
gen 65215
mp 65175 65185 65216
mp 222 65171 65217
intro 65218
imp 9649 89
= 6 208
imp 65221 89
all 65222
imp 65223 89
imp 65220 65224
imp 213 65225
all 65226
= 0 208
imp 65228 89
all 65229
imp 65230 89
imp 2607 65231
ind 213
dne 49749
intro 65234
mp 65232 65233 65235
= 208 208
spec 65222 1 6628
mp 65237 65238 9884
intro 65239
intro 65240
intro 65241
gen 65242
mp 65227 65236 65243
mp 214 65219 65244
intro 65245
spec 124 5 36088
subst 1043 5 1 6628 7589
mp 847 65247 65248
mp 219 48952 65249
mp 48944 48945 65250
intro 65251
intro 65252
gen 65253
gen 65254
mp 205 65246 65255
intro 65256
nz 1
law 65258
= 65050 9868
+ 1 6
= 65261 9866
= 6 0
imp 65262 65263
= 29237 13
= 183 5
imp 65265 65266
all 65267
spec 46 208 6628
spec 65268 0 65269
spec 65264 5 65270
= 65063 1
= 1 26514
refl 9868
law 65274
subst 65273 9868 5 26518 65275
subst 62771 5 9868 65276 6628
+ 17 11835
= 65278 1
spec 25878 1 25879
subst 65279 11837 62768 62778 65280
= 65063 25
subst 65282 208 246 9882 65068
subst 65272 30046 62768 65281 65283
subst 65272 62768 7 62786 65284
subst 65272 7 9868 65277 65285
mp 65260 65271 65286
mp 9649 65259 65287
mp 89 6628 65288
intro 65289
gen 65290
mp 194 6628 65291
intro 65292
dne 65293
intro 65294
gen 65295
mp 197 65257 65296
intro 65297
spec 42664 1 6628
= 28033 208
= 1 150
refl 25
law 65302
subst 65301 25 5 6628 65303
subst 1043 5 25 65304 7589
= 28033 1
+ 51 42
s 25
= 1 28034
= 28034 1
+ 42 51
+ 18728 51
= 65312 1
+ 1 25874
spec 30047 17 30049
+ 1 25881
+ 5 25883
= 65317 8
refl 65316
law 65319
subst 65318 25881 25874 25886 65320
+ 18728 1
= 65322 24062
spec 22 17 24104
spec 65323 51 65324
subst 65313 65316 65314 65321 65325
subst 65313 65314 65307 65315 65326
s 42
= 1 65312
+ 42 0
s 65330
+ 18728 0
s 65332
= 65333 208
add0 42
law 65335
refl 65331
law 65337
subst 65334 65330 42 65336 65338
addS 42 0
law 65340
subst 65313 65331 65328 65339 65341
refl 65311
law 65343
subst 65329 65311 65328 65342 65344
= 28034 208
refl 65308
law 65347
subst 65346 25 42 43706 65348
subst 65310 65328 65311 65345 65349
subst 65310 65311 65307 65327 65350
subst 65309 65308 65307 65351 65348
+ 6197 5
= 65353 1
+ 51 150
= 65355 246
refl 25877
law 65357
subst 65356 25 42 43706 65358
= 65123 31960
spec 11839 17 11840
spec 65360 1 65361
subst 65354 25877 65307 65359 65362
= 28033 13
refl 184
law 65365
subst 65364 183 25874 26575 65366
subst 65306 58003 65307 65363 65367
subst 65306 65307 65308 65352 65368
subst 65300 25 5 65305 65369
mp 185 65299 65370
intro 65371
mp 42666 6628 65372
intro 65373
gen 65374
mp 122 6628 65375
intro 65376
dne 65377
intro 65378
gen 65379
gen 65380
mp 191 65298 65381
intro 65382
spec 145 1 6628
+ 128 5
= 65385 18
= 31996 128
= 12421 127
imp 65387 65388
= 58186 8
= 12432 5
imp 65390 65391
all 65392
spec 40 128 6628
spec 65393 17 65394
spec 65389 5 65395
+ 12421 17
= 65397 1
+ 1 18728
+ 148 5
= 1 65400
= 65400 1
+ 28358 5
= 65403 1
+ 5 5024
spec 32 127 24066
+ 17 12421
= 65407 25
refl 24062
law 65409
subst 65408 128 5024 64953 65410
+ 28358 1
+ 17 143
= 65412 65413
spec 18782 127 18783
spec 65414 1 65415
subst 65404 24062 65405 65411 65416
subst 65404 65405 65399 65406 65417
= 65400 13
refl 174
law 65420
subst 65419 150 18728 43974 65421
subst 65402 65322 65399 65418 65422
subst 65401 174 65399 65423 65421
+ 5024 5
+ 12434 17
= 65426 1
+ 1 150
+ 5 148
= 65429 8
refl 65428
law 65431
subst 65430 150 18728 43974 65432
+ 12434 1
= 65434 31963
spec 22 127 24104
spec 65435 5 65436
subst 65427 65428 65399 65433 65437
= 65397 42
refl 65385
law 65440
subst 65439 128 5024 64953 65441
subst 65398 65425 65399 65438 65442
subst 65398 65399 174 65424 65443
subst 65398 174 18 6628 65444
mp 65386 65396 65445
mp 129 65384 65446
intro 65447
mp 147 6628 65448
intro 65449
gen 65450
mp 177 6628 65451
intro 65452
dne 65453
intro 65454
gen 65455
gen 65456
gen 65457
mp 182 65383 65458
intro 65459
= 27119 161
imp 65461 89
all 65462
imp 65463 89
= 27369 1500
imp 65465 89
all 65466
imp 65467 89
+ 5467 2363
+ 1500 65469
= 65470 161
spec 65466 65469 6628
+ 3632 64
+ 27248 65473
= 65474 1291
= 1 23348
refl 505
law 65477
subst 65476 505 142 6628 65478
subst 4551 142 505 65479 9201
* 23348 5
+ 3632 65481
+ 27248 65482
* 23348 1
= 65483 65484
= 1 12421
refl 128
law 65487
subst 65486 128 17 6628 65488
subst 2762 17 128 65489 8838
= 65483 1
+ 5467 1396
+ 42825 65492
+ 64 65493
* 505 128
* 23348 12421
= 1 65496
= 65496 1
* 29516 5024
* 29723 12434
= 65500 1
+ 64 5467
+ 42825 1396
+ 65502 65503
+ 27814 3632
+ 1139 4984
+ 65505 65506
= 65507 1
+ 5467 65503
+ 64 65509
+ 3632 65506
+ 27814 65511
= 65512 27825
+ 3632 60408
+ 1139 27275
= 65514 65515
spec 63165 42825 63166
spec 65516 1396 65517
refl 65510
law 65519
subst 65513 65509 65493 65518 65520
+ 65505 1
= 65522 64975
spec 48780 5467 48781
spec 65523 65503 65524
subst 65508 65510 65494 65521 65525
* 5 5024
* 394 5024
+ 65527 65528
* 17 12434
* 542 12434
+ 65530 65531
= 65532 1
+ 65502 65528
+ 65505 65531
= 65535 65522
= 65531 1
+ 2475 1500
+ 10671 27248
= 65539 1
+ 42825 1500
+ 1139 27248
= 65542 60408
refl 65541
law 65544
subst 65543 1500 1396 47691 65545
+ 1 27248
= 65539 65547
refl 65538
law 65549
subst 65548 2475 42825 47735 65550
subst 65540 65541 65503 65546 65551
* 542 8
+ 10671 2676
= 65553 65554
spec 37338 1 37339
spec 65555 127 65556
subst 65537 65538 65503 65552 65557
refl 65534
law 65559
subst 65536 65528 65503 65558 65560
+ 1 65531
= 65532 65562
= 65530 1
+ 59 5467
+ 69 3632
= 65566 27276
refl 65565
law 65568
subst 65567 59 64 11546 65569
spec 72 127 48317
subst 65564 65565 65502 65570 65571
refl 65529
law 65573
subst 65563 65527 65502 65572 65574
subst 65533 65534 65504 65561 65575
* 29723 1
+ 70 2676
= 65577 65578
spec 25827 394 25828
spec 65579 5024 65580
subst 65501 65529 65504 65576 65581
subst 65501 65504 65494 65526 65582
* 29516 128
* 29723 12421
= 65585 65577
refl 65584
law 65587
subst 65586 128 5024 64953 65588
* 1 12421
= 65496 65590
spec 30066 5 30067
refl 65495
law 65593
subst 65591 505 29516 65592 65594
subst 65498 65584 65499 65589 65595
subst 65498 65499 65494 65583 65596
subst 65497 65495 65494 65597 65594
+ 42825 5467
+ 64 65599
+ 1396 65600
+ 1139 3632
+ 27814 65602
+ 4984 65603
= 65604 1
+ 1396 65599
+ 64 65606
+ 4984 65602
+ 27814 65608
= 65609 27825
= 65608 1
+ 1396 5467
+ 42825 65612
+ 4984 3632
+ 1139 65614
= 65615 60408
+ 4984 1
+ 1 4984
= 65617 65618
spec 15 1396 6628
spec 65619 5467 65620
refl 65613
law 65622
subst 65616 65612 65492 65621 65623
+ 4984 60408
+ 1139 65617
= 65625 65626
+ 32443 8
+ 32443 1
+ 5 65629
= 65628 65630
all 65631
spec 34 1396 6628
spec 65632 42825 65633
spec 65627 5467 65634
subst 65611 65613 65493 65624 65635
refl 65607
law 65637
subst 65610 65606 65493 65636 65638
+ 4984 27825
+ 27814 65617
= 65640 65641
spec 65632 64 65633
spec 65642 65599 65643
subst 65605 65607 65494 65639 65644
* 505 1
+ 5467 65646
+ 1396 65647
+ 4984 65482
= 65649 65617
= 65482 1
+ 64 42825
+ 5467 65652
+ 27814 1139
+ 3632 65654
= 65655 1
+ 5467 42825
+ 64 65657
+ 3632 1139
+ 27814 65659
= 65660 27825
spec 27277 42825 27278
refl 65658
law 65663
subst 65661 65657 65599 65662 65664
spec 64976 42825 64977
subst 65656 65658 65600 65665 65666
= 65482 27275
= 65481 1
* 29516 1
* 29723 5
= 65671 1
+ 59 2475
+ 69 10671
= 65674 1
+ 64 2475
+ 27814 10671
= 65677 27825
refl 65676
law 65679
subst 65678 2475 42825 47735 65680
= 65674 44338
refl 65673
law 65683
subst 65682 59 64 11546 65684
subst 65675 65676 65652 65681 65685
spec 65579 1 65580
subst 65672 65673 65652 65686 65687
= 65481 64
refl 65646
law 65690
subst 65689 505 29516 65592 65691
subst 65669 65670 65652 65688 65692
refl 65647
law 65694
subst 65668 65646 65652 65693 65695
subst 65651 65653 65600 65667 65696
refl 65648
law 65698
subst 65650 65647 65600 65697 65699
+ 1 65482
= 65483 65701
+ 1500 65647
refl 65703
law 65704
subst 65702 1500 1396 47691 65705
subst 65491 65648 65601 65700 65706
subst 65491 65601 65494 65645 65707
subst 65491 65494 65495 65598 65708
subst 65485 128 17 65490 65709
subst 65475 505 142 65480 65710
mp 65471 65472 65711
intro 65712
mp 65468 6628 65713
intro 65714
gen 65715
mp 131 6628 65716
intro 65717
dne 65718
mp 65464 6628 65719
intro 65720
gen 65721
mp 146 6628 65722
intro 65723
dne 65724
intro 65725
intro 65726
gen 65727
gen 65728
gen 65729
gen 65730
mp 173 65460 65731
intro 65732
+ 1931 1
= 65734 148
imp 65735 89
all 65736
imp 65737 89
+ 1503 1
= 65739 1931
imp 65740 89
all 65741
imp 65742 89
+ 1931 8
= 65744 148
spec 65741 8 6628
+ 1503 18
= 65747 5024
= 65747 23349
= 65747 1
+ 5 55003
+ 1 65751
+ 505 128
+ 23348 12421
= 1 65754
= 65754 1
+ 29516 5024
+ 29723 12434
= 65758 1
+ 1 55003
+ 5 65760
spec 32 55003 24066
+ 394 5024
+ 5 65763
+ 542 12434
+ 17 65765
= 65766 25
= 65765 1
+ 1 1931
+ 5 1503
= 65770 8
spec 30066 127 30067
refl 65769
law 65773
subst 65771 1931 55003 65772 65774
spec 46350 1 46351
spec 24085 127 65776
subst 65768 65769 65760 65775 65777
refl 65764
law 65779
subst 65767 65763 65760 65778 65780
spec 30114 5024 30115
subst 65759 65764 65761 65781 65782
subst 65759 65761 65752 65762 65783
+ 29516 128
+ 29723 12421
= 65786 30112
refl 65785
law 65788
subst 65787 128 5024 64953 65789
+ 1 12421
= 65754 65791
refl 65753
law 65793
subst 65792 505 29516 65592 65794
subst 65756 65785 65757 65790 65795
subst 65756 65757 65752 65784 65796
subst 65755 65753 65752 65797 65794
+ 55003 13
+ 142 542
+ 65800 15809
= 65801 1
+ 127 30034
+ 142 30097
= 65804 1
+ 127 29516
+ 1 65806
+ 142 29723
+ 5 65808
= 65809 8
+ 142 25
= 65811 65413
spec 26177 5 26178
spec 65812 394 65813
refl 65807
law 65815
subst 65810 65806 65751 65814 65816
spec 31964 29516 60875
subst 65805 65807 65752 65817 65818
+ 394 13
+ 127 65820
+ 542 15809
+ 142 65822
= 65823 143
= 65822 1
+ 1 505
+ 5 23348
= 65827 8
refl 65826
law 65829
subst 65828 505 29516 65592 65830
spec 24085 5 65776
subst 65825 65826 30034 65831 65832
refl 65821
law 65834
subst 65824 65820 30034 65833 65835
+ 65800 1
+ 142 1791
= 65837 65838
spec 26191 394 26192
spec 65839 13 65840
subst 65802 65821 65803 65836 65841
subst 65802 65803 65752 65819 65842
+ 55003 8
+ 65800 18
= 65845 65837
refl 65844
law 65847
subst 65846 8 13 24117 65848
+ 1 18
= 65747 65850
refl 65744
law 65852
subst 65851 1931 55003 65772 65853
subst 65750 65844 65799 65849 65854
subst 65750 65799 65752 65843 65855
subst 65750 65752 65753 65798 65856
subst 65749 128 17 65490 65857
subst 65748 505 142 65480 65858
mp 65745 65746 65859
intro 65860
mp 65743 6628 65861
intro 65862
gen 65863
mp 131 6628 65864
intro 65865
dne 65866
mp 65738 6628 65867
intro 65868
gen 65869
mp 146 6628 65870
intro 65871
dne 65872
intro 65873
intro 65874
gen 65875
gen 65876
gen 65877
gen 65878
mp 160 65733 65879
intro 65880
= 31962 17
spec 10178 8 6628
+ 394 18
= 65884 1
= 65884 13
= 1 12432
subst 65887 12421 127 6628 58298
subst 4126 127 12421 65888 10128
+ 1 12434
+ 12432 5
= 1 65891
= 65891 1
+ 12435 5
= 65894 1
+ 5 23990
spec 32 142 24066
+ 17 505
= 65898 25
spec 12441 1 12442
refl 31963
law 65901
subst 65899 143 23990 65900 65902
spec 24095 1 24096
subst 65895 31963 65896 65903 65904
subst 65895 65896 65890 65897 65905
= 65891 13
refl 31996
law 65908
subst 65907 12421 12434 13709 65909
subst 65893 65434 65890 65906 65910
subst 65892 31996 65890 65911 65909
+ 142 13
+ 394 15809
= 65914 1
+ 5 12432
= 65916 8
refl 65791
law 65918
subst 65917 12421 12434 13709 65919
spec 24082 5 24088
subst 65915 65791 65890 65920 65921
= 65884 2528
refl 31962
law 65924
subst 65923 8 13 24117 65925
subst 65885 65913 65890 65922 65926
subst 65885 65890 31996 65912 65927
subst 65886 12421 127 65889 65928
subst 65885 128 17 65490 65929
mp 65882 65883 65930
intro 65931
mp 10180 6628 65932
intro 65933
gen 65934
mp 131 6628 65935
intro 65936
dne 65937
mp 2513 6628 65938
intro 65939
gen 65940
mp 131 6628 65941
intro 65942
dne 65943
intro 65944
intro 65945
gen 65946
gen 65947
gen 65948
mp 141 65881 65949
intro 65950
= 9868 1
spec 121 0 6628
= 26514 1
subst 65954 5 1 6628 26518
mp 65952 65953 65955
intro 65956
intro 65957
gen 65958
gen 65959
mp 126 65951 65960
intro 65961
= 5095 208
spec 115 51 6628
subst 9865 246 208 9885 9862
mp 65963 65964 65965
intro 65966
gen 65967
mp 118 65962 65968
intro 65969
spec 110 1 6628
mp 3 65971 15214
intro 65972
gen 65973
mp 113 65970 65974
intro 65975
= 9866 1
spec 105 0 6628
mp 65977 65978 9872
intro 65979
gen 65980
mp 108 65976 65981
intro 65982
= 7983 0
spec 100 0 6628
mul0 1
law 65986
mp 65984 65985 65987
intro 65988
gen 65989
mp 103 65983 65990
intro 65991
spec 95 1 6628
mp 56 65993 32390
intro 65994
gen 65995
mp 98 65992 65996
intro 65997
spec 90 51 6628
mp 53 65999 37022
intro 66000
gen 66001
mp 93 65998 66002
intro 66003
* 69 208
* 17 236
= 66005 66006
imp 84 66007
all 66008
* 5 7983
= 2839 66010
ind 84
= 29345 70
= 1 42896
refl 7983
law 66015
subst 66014 7983 0 65987 66016
refl 42896
law 66018
subst 66013 0 7983 66017 66019
= 1 29345
mul0 5
law 66022
subst 66021 42896 0 66023 66019
subst 7340 42896 66010 66020 66024
mul0 59
law 66026
subst 39281 0 66010 66025 66027
mp 66011 66012 66028
* 378 6
= 66030 1
+ 82 69
+ 4288 378
= 66033 1
+ 83 69
+ 63366 378
= 66036 1
+ 59 5
* 17 66038
+ 69 17
* 127 66040
= 66041 268
= 1 5371
mulS 5 1
law 66044
refl 236
law 66046
subst 66043 236 66038 66045 66047
refl 66039
law 66049
subst 66042 66038 236 66048 66050
= 1 66041
* 127 3285
+ 63366 268
= 66053 66054
spec 27945 59 27946
spec 66055 5 66056
subst 66052 66039 66035 66057 66050
subst 66037 66039 66006 66051 66058
= 66033 27932
refl 66032
law 66061
subst 66060 82 83 6628 66062
subst 66034 66035 66006 66059 66063
mulS 69 1
law 66065
subst 66031 66032 66006 66064 66066
intro 66067
gen 66068
mp 66009 66029 66069
gen 66070
gen 66071
mp 87 66004 66072
intro 66073
* 3822 5
= 66075 1
* 1 18
* 5 3822
= 66078 1
+ 2549 64
+ 5467 27814
= 66081 1
+ 70 64
+ 163 27814
= 66084 5322
spec 66 1 6628
spec 65 5 66086
refl 66083
law 66088
subst 66085 64 59 66087 66089
= 66081 27815
spec 65 17 66086
refl 66080
law 66093
subst 66091 2549 70 66092 66094
subst 66082 66083 77 66090 66095
* 5 128
+ 5467 59
= 66097 66098
spec 73 17 57645
spec 66099 5 66100
subst 66079 66080 77 66096 66101
* 3822 1
* 1 3822
= 66103 66104
spec 66 18 6628
spec 66105 1 66106
subst 66076 66077 77 66102 66107
gen 66108
gen 66109
gen 66110
mp 81 66074 66111
intro 66112
* 17 65050
+ 69 235
= 66114 66115
imp 72 66116
all 66117
* 5 9866
+ 59 42896
= 66119 66120
ind 72
* 17 9868
= 66123 1
= 69 1
+ 59 0
+ 69 0
= 66127 3285
refl 66126
law 66129
subst 66128 0 42896 66024 66130
= 1 66127
add0 59
law 66133
subst 66132 66126 59 66134 66130
subst 66125 66126 66120 66131 66135
= 66123 70
refl 66119
law 66138
subst 66137 9866 1 9872 66139
subst 66124 59 66120 66136 66140
mp 66121 66122 66141
* 127 65063
= 66143 1
* 17 9
* 127 25611
= 66146 1
+ 68 17
* 127 18
+ 66149 127
= 66150 1
+ 71 17
+ 378 163
+ 66153 127
= 66154 1
+ 70 17
+ 69 66156
+ 378 27350
= 66158 3478
mulS 17 1
law 66160
subst 64813 235 66156 66161 64815
refl 66157
law 66163
subst 66159 66156 235 66162 66164
+ 66153 1
+ 378 5322
= 66166 66167
+ 34805 1
+ 3509 8
= 66169 66170
all 66171
spec 23 69 6628
spec 66172 70 66173
spec 66168 17 66174
subst 66155 66157 66115 66165 66175
= 66150 5024
refl 66148
law 66178
subst 66177 68 71 6628 66179
subst 66151 66152 66115 66176 66180
mulS 17 8
law 66182
subst 66147 66148 66115 66181 66183
= 66143 268
refl 66114
law 66186
subst 66185 65050 9 65066 66187
subst 66144 66145 66115 66184 66188
intro 66189
gen 66190
mp 66118 66142 66191
gen 66192
gen 66193
mp 75 66113 66194
intro 66195
= 236 64123
imp 65 66197
all 66198
= 7983 48
ind 65
= 42896 1
subst 57149 48 0 57148 57151
subst 66202 0 48 66203 65987
mp 66200 66201 66204
= 5371 1
= 66040 1
+ 64 5
= 1 53505
spec 62 1 6628
spec 61 5 66210
refl 64123
law 66212
subst 66209 64123 66208 66211 66213
= 66040 42
refl 66038
law 66216
subst 66215 59 64 6628 66217
subst 66207 66208 64123 66214 66218
subst 66206 66038 64123 66219 66045
intro 66220
gen 66221
mp 66199 66205 66222
gen 66223
mp 67 66196 66224
intro 66225
* 6 208
+ 236 208
= 66227 66228
imp 61 66229
all 66230
+ 7983 0
= 64241 66232
ind 61
= 64245 1
+ 42896 0
= 1 66236
add0 7983
law 66238
refl 66232
law 66240
subst 66237 66232 7983 66239 66241
subst 7340 7983 66232 66242 66017
subst 66235 0 66232 66243 64249
mp 66233 66234 66244
* 183 6
= 66246 1
+ 1634 183
= 66248 1
+ 60 6
+ 69 5
+ 66251 183
= 66252 1
+ 60 5
s 66254
+ 66251 17
s 66256
= 66257 1
+ 66038 1
s 66259
+ 66040 5
s 66261
= 66262 1
+ 66038 208
+ 66040 6
= 66265 65261
refl 66264
law 66267
subst 66266 66038 236 66048 66268
= 1 66265
addS 66038 1
law 66271
subst 66270 66264 66260 66272 66268
subst 66263 66264 66228 66269 66273
= 66257 208
+ 66251 1
+ 3285 5
= 66276 66277
+ 475 1
+ 3478 5
= 66279 66280
all 66281
spec 29 59 6628
spec 66282 1 66283
spec 66278 5 66284
refl 66255
law 66286
subst 66275 66254 66259 66285 66287
subst 66258 66260 66228 66274 66288
addS 60 5
law 66290
subst 66253 66255 66228 66289 66291
= 66248 29237
subst 66293 58 60 6628 64363
subst 66249 66250 66228 66292 66294
mulS 6 1
law 66296
subst 66247 64361 66228 66295 66297
intro 66298
gen 66299
mp 66231 66245 66300
gen 66301
mp 63 66226 66302
intro 66303
* 51 208
= 66305 208
imp 56 66306
all 66307
* 51 0
= 66309 0
ind 56
mul0 51
law 66312
mp 66310 66311 66313
* 51 6
= 66315 1
+ 55 51
+ 1120 51
= 66318 1
+ 55 0
s 66320
+ 1120 0
s 66322
= 66323 1
subst 50718 55 1 6628 50720
= 66323 208
add0 55
law 66327
refl 66321
law 66329
subst 66326 66320 55 66328 66330
subst 66324 50709 208 66325 66331
addS 55 0
law 66333
subst 66319 66321 208 66332 66334
mulS 51 1
law 66336
subst 66316 66317 208 66335 66337
intro 66338
gen 66339
mp 66308 66314 66340
mp 57 66304 66341
intro 66342
= 6432 1
+ 7983 1
+ 42896 5
= 66346 1
= 66346 13
refl 66345
law 66349
subst 66348 7983 0 65987 66350
subst 66347 2 1 15214 66351
mulS 1 0
law 66353
subst 66344 66345 1 66352 66354
gen 66355
mp 54 66343 66356
intro 66357
* 0 208
= 66359 0
imp 49 66360
all 66361
= 869 0
ind 49
mp 66363 66364 57775
* 0 6
= 66366 1
+ 48 0
+ 42403 0
= 66369 1
add0 48
law 66371
subst 66370 48 0 6628 66372
mulS 0 1
law 66374
subst 66367 66368 0 66373 66375
intro 66376
gen 66377
mp 66362 66365 66378
mp 50 66358 66379
intro 66380
= 128 25
imp 66382 33902
= 143 8
imp 66384 42466
all 66385
spec 40 17 6628
spec 66386 5 66387
spec 66383 1 66388
= 150 1
spec 14 5 9861
subst 18729 13 8 66391 6628
subst 66390 42 8 66392 43706
mp 36 66389 66393
intro 66394
gen 66395
gen 66396
gen 66397
mp 47 66381 66398
intro 66399
+ 17 208
= 66401 65050
imp 66402 37
imp 38 66403
all 66404
= 9868 9866
imp 66406 119
ind 38
subst 65954 9866 1 9872 6628
subst 3524 9868 1 66409 65276
intro 66410
mp 66407 66408 66411
= 65308 9
inj 25 8
law 66414
+ 127 6
= 66416 1
subst 66417 65050 9 65066 6628
= 1 66416
addS 17 1
law 66420
refl 66401
law 66422
subst 66419 66401 65308 66421 66423
subst 65310 66401 9 66418 66424
mp 66413 66415 66425
mp 36 6628 66426
intro 66427
intro 66428
gen 66429
mp 66405 66412 66430
gen 66431
gen 66432
mp 41 66400 66433
intro 66434
+ 127 18
= 66436 1
+ 3822 5
= 66438 1
spec 25892 1 25893
= 66438 13
refl 19
law 66442
subst 66441 18 15809 18767 66443
subst 66439 24102 31 66440 66444
= 1 66438
= 21052 61114
spec 31998 5 31999
spec 66447 1 66448
subst 66446 19 20 66449 66443
subst 66437 19 31 66445 66450
gen 66451
gen 66452
gen 66453
mp 35 66435 66454
intro 66455
+ 17 13
+ 150 17
= 1 66458
spec 31998 1 31999
spec 18781 5 66460
refl 26
law 66462
subst 66459 26 66457 66461 66463
= 66436 128
refl 20
law 66466
subst 66465 8 13 24117 66467
subst 66437 66457 26 66464 66468
subst 66439 20 26 66469 66449
gen 66470
gen 66471
gen 66472
mp 30 66456 66473
intro 66474
+ 18 208
+ 17 65050
= 66476 66477
imp 21 66478
all 66479
+ 8 0
+ 5 9866
= 66481 66482
ind 21
+ 18 0
= 66485 1
= 18 25
subst 66487 1 9866 29301 15217
add0 8
law 66489
subst 66486 8 66482 66488 66490
mp 66483 66484 66491
+ 3822 6
= 66493 1
s 19
s 66438
= 66496 1
s 20
s 66436
= 66499 1
+ 17 9
+ 127 25611
= 66502 128
refl 66501
law 66504
subst 66503 9 65050 65069 66505
= 1 66502
addS 17 8
law 66508
subst 66507 66501 66498 66509 66505
subst 66500 66501 66477 66506 66510
= 66496 208
refl 66495
law 66513
subst 66512 19 20 6628 66514
subst 66497 66498 66477 66511 66515
addS 18 1
law 66517
subst 66494 66495 66477 66516 66518
intro 66519
gen 66520
mp 66480 66492 66521
gen 66522
gen 66523
mp 24 66475 66524
intro 66525
= 65050 62763
imp 14 66527
all 66528
= 9866 2
ind 14
= 1 18660
refl 2
law 66533
subst 66532 2 1 15214 66534
subst 65952 1 2 66535 9872
mp 66530 66531 66536
s 13
= 1 62766
spec 11 1 6628
spec 10 5 66540
subst 66539 62763 66538 66541 62791
= 25611 208
refl 9
law 66544
subst 66543 8 13 6628 66545
subst 65062 66538 62763 66542 66546
subst 65272 9 62763 66547 65066
intro 66548
gen 66549
mp 66529 66537 66550
gen 66551
mp 16 66526 66552
intro 66553
+ 6 208
s 65050
= 66555 66556
imp 10 66557
all 66558
+ 208 0
= 66560 9867
ind 10
+ 6 0
= 66563 1
subst 65221 1 9866 29301 9884
add0 208
law 66566
subst 66564 208 9867 66565 66567
mp 66561 66562 66568
+ 183 6
= 66570 1
s 7
s 62769
= 66573 1
s 9
= 25645 208
refl 66575
law 66577
subst 66576 9 65050 65069 66578
= 66573 208
refl 66572
law 66581
subst 66580 7 9 6628 66582
subst 66574 66575 66556 66579 66583
addS 6 1
law 66585
subst 66571 66572 66556 66584 66586
intro 66587
gen 66588
mp 66559 66569 66589
gen 66590
mp 12 66554 66591
intro 66592
+ 0 208
= 66594 208
imp 3 66595
all 66596
= 23401 0
ind 3
mp 66598 66599 23404
+ 0 6
= 66601 1
s 2
s 18660
= 66604 208
refl 66603
law 66606
subst 66605 2 1 6628 66607
addS 0 1
law 66609
subst 66602 66603 208 66608 66610
intro 66611
gen 66612
mp 66597 66600 66613
mp 4 66593 66614"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 9
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 13
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 9
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 5
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 11
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 7
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 9
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 7
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 3
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 1
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 14
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 6
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 2
theorem result26 : part26.passed := by decide +kernel
noncomputable def part27 := take Peanis.Theory.pa part26.rest 9
theorem result27 : part27.passed := by decide +kernel
noncomputable def part28 := take Peanis.Theory.pa part27.rest 1
theorem result28 : part28.passed := by decide +kernel
noncomputable def part29 := take Peanis.Theory.pa part28.rest 1
theorem result29 : part29.passed := by decide +kernel
noncomputable def part30 := take Peanis.Theory.pa part29.rest 2
theorem result30 : part30.passed := by decide +kernel
noncomputable def part31 := take Peanis.Theory.pa part30.rest 4
theorem result31 : part31.passed := by decide +kernel
noncomputable def part32 := take Peanis.Theory.pa part31.rest 3
theorem result32 : part32.passed := by decide +kernel
noncomputable def part33 := take Peanis.Theory.pa part32.rest 8
theorem result33 : part33.passed := by decide +kernel
noncomputable def part34 := take Peanis.Theory.pa part33.rest 4
theorem result34 : part34.passed := by decide +kernel
noncomputable def part35 := take Peanis.Theory.pa part34.rest 9
theorem result35 : part35.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part35.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 9 result7
    (link Peanis.Theory.pa target part7.rest 13 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 4 result14
    (link Peanis.Theory.pa target part14.rest 9 result15
    (link Peanis.Theory.pa target part15.rest 5 result16
    (link Peanis.Theory.pa target part16.rest 1 result17
    (link Peanis.Theory.pa target part17.rest 11 result18
    (link Peanis.Theory.pa target part18.rest 7 result19
    (link Peanis.Theory.pa target part19.rest 9 result20
    (link Peanis.Theory.pa target part20.rest 7 result21
    (link Peanis.Theory.pa target part21.rest 3 result22
    (link Peanis.Theory.pa target part22.rest 1 result23
    (link Peanis.Theory.pa target part23.rest 14 result24
    (link Peanis.Theory.pa target part24.rest 6 result25
    (link Peanis.Theory.pa target part25.rest 2 result26
    (link Peanis.Theory.pa target part26.rest 9 result27
    (link Peanis.Theory.pa target part27.rest 1 result28
    (link Peanis.Theory.pa target part28.rest 1 result29
    (link Peanis.Theory.pa target part29.rest 2 result30
    (link Peanis.Theory.pa target part30.rest 4 result31
    (link Peanis.Theory.pa target part31.rest 3 result32
    (link Peanis.Theory.pa target part32.rest 8 result33
    (link Peanis.Theory.pa target part33.rest 4 result34
    (link Peanis.Theory.pa target part34.rest 9 result35 bodyOk))))))))))))))))))))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((n1 = 0) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n5) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n5) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n5 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n5 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n5) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n5) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n7 : Nat, (((n3 * n7) = n6) → False)) → False)))))) → ((∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = n6) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n6 + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n6 + n8) = n2) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n6) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n8 : Nat, (((n5 * n8) = n7) → False)) → False)))))) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False))) → False)) → False) → (((((n2 = (Nat.succ 0)) → (n4 = (Nat.succ 0))) → ((((n2 = (Nat.succ 0)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → ((((((∀ n5 : Nat, ((((n4 * n4) * n5) = n3) → False)) → False) → False) → ((n3 = n4) → False)) → False) → False)) → False))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → (((n1 = 0) → False) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)))))))) → (((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n5)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = n5)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n5 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n5 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n5)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n5) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) → (∃ n7 : Nat, ((n3 * n7) = n6))))))) ∧ (∀ n5 : Nat, ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → ((((∃ n8 : Nat, (((Nat.succ n2) + n8) = n6)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n6 + n8) = n2)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n6 + n8) = n2) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n6) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) → (∃ n8 : Nat, ((n5 * n8) = n7))))))) → (∃ n6 : Nat, ((n5 * n6) = n3))))) → ((((n2 = (Nat.succ 0)) → (n4 = (Nat.succ 0))) ∧ (((n2 = (Nat.succ 0)) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) → ((∃ n6 : Nat, ((n5 * n6) = n2)) → False)))))))) → ((∃ n5 : Nat, ((n4 * n5) = n3)) ∧ (((∃ n5 : Nat, (((n4 * n4) * n5) = n3)) → False) ∧ (n3 = n4))))))))))))))) :=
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
