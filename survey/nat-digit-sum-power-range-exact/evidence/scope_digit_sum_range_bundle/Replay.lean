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
= 85 33
imp 86 10
all 87
imp 88 10
+ 83 2
* 83 4
s 91
= 90 92
imp 93 10
all 94
imp 95 10
v n5
* 2 92
+ 98 82
= 97 99
imp 100 10
all 101
imp 102 10
imp 103 10
imp 96 104
imp 105 10
* 83 14
s 107
= 90 108
imp 109 10
all 110
imp 111 10
* 2 108
+ 113 82
= 0 114
imp 115 10
all 116
imp 117 10
imp 118 10
imp 112 119
imp 120 10
v n11
= 3 122
imp 123 10
all 124
imp 125 10
* 122 4
+ 127 0
s 128
+ 129 2
v n10
= 130 131
imp 132 10
all 133
imp 134 10
* 5 40
s 136
= 25 137
imp 138 10
all 139
imp 140 10
v n9
* 2 137
+ 143 14
= 142 144
imp 145 10
all 146
imp 147 10
imp 148 10
imp 141 149
imp 150 10
* 129 40
s 152
= 32 153
imp 154 10
all 155
imp 156 10
* 2 153
+ 158 6
= 142 159
imp 160 10
all 161
imp 162 10
imp 163 10
imp 157 164
imp 165 10
+ 6 14
= 2 167
imp 166 168
imp 151 169
imp 135 170
imp 126 171
all 172
all 173
all 174
all 175
+ 5 2
= 177 131
imp 178 10
all 179
imp 180 10
= 3 137
imp 182 10
all 183
imp 184 10
+ 143 0
= 142 186
imp 187 10
all 188
imp 189 10
imp 190 10
imp 185 191
imp 192 10
* 5 26
s 194
= 25 195
imp 196 10
all 197
imp 198 10
* 2 195
+ 200 14
= 33 201
imp 202 10
all 203
imp 204 10
imp 205 10
imp 199 206
imp 207 10
s 5
* 209 26
s 210
= 32 211
imp 212 10
all 213
imp 214 10
* 2 211
+ 216 6
= 33 217
imp 218 10
all 219
imp 220 10
imp 221 10
imp 215 222
imp 223 10
imp 224 168
imp 208 225
imp 193 226
imp 181 227
all 228
all 229
all 230
all 231
= 90 26
imp 233 10
all 234
imp 235 10
* 84 14
s 237
= 32 238
imp 239 10
all 240
imp 241 10
* 2 238
+ 243 6
= 0 244
imp 245 10
all 246
imp 247 10
imp 248 10
imp 242 249
imp 250 10
= 2 82
imp 251 252
imp 236 253
imp 232 254
imp 176 255
imp 121 256
imp 106 257
imp 89 258
all 259
all 260
all 261
all 262
all 263
all 264
all 265
= 85 131
imp 267 10
all 268
imp 269 10
* 83 33
s 271
= 90 272
imp 273 10
all 274
imp 275 10
* 2 272
+ 277 82
= 40 278
imp 279 10
all 280
imp 281 10
imp 282 10
imp 276 283
imp 284 10
* 83 97
s 286
= 90 287
imp 288 10
all 289
imp 290 10
* 2 287
+ 292 82
= 26 293
imp 294 10
all 295
imp 296 10
imp 297 10
imp 291 298
imp 299 10
v n14
= 3 301
imp 302 10
all 303
imp 304 10
* 301 4
+ 306 0
s 307
+ 308 2
v n13
= 309 310
imp 311 10
all 312
imp 313 10
* 5 122
s 315
= 25 316
imp 317 10
all 318
imp 319 10
v n12
* 2 316
+ 322 14
= 321 323
imp 324 10
all 325
imp 326 10
imp 327 10
imp 320 328
imp 329 10
* 308 122
s 331
= 32 332
imp 333 10
all 334
imp 335 10
* 2 332
+ 337 6
= 321 338
imp 339 10
all 340
imp 341 10
imp 342 10
imp 336 343
imp 344 10
imp 345 168
imp 330 346
imp 314 347
imp 305 348
all 349
all 350
all 351
all 352
= 177 310
imp 354 10
all 355
imp 356 10
= 3 316
imp 358 10
all 359
imp 360 10
+ 322 0
= 321 362
imp 363 10
all 364
imp 365 10
imp 366 10
imp 361 367
imp 368 10
* 5 142
s 370
= 25 371
imp 372 10
all 373
imp 374 10
* 2 371
+ 376 14
= 131 377
imp 378 10
all 379
imp 380 10
imp 381 10
imp 375 382
imp 383 10
* 209 142
s 385
= 32 386
imp 387 10
all 388
imp 389 10
* 2 386
+ 391 6
= 131 392
imp 393 10
all 394
imp 395 10
imp 396 10
imp 390 397
imp 398 10
imp 399 168
imp 384 400
imp 369 401
imp 357 402
all 403
all 404
all 405
all 406
* 83 6
s 408
= 85 409
imp 410 10
all 411
imp 412 10
* 2 409
+ 414 83
= 14 415
imp 416 10
all 417
imp 418 10
imp 419 10
imp 413 420
imp 421 10
= 25 40
imp 423 10
all 424
imp 425 10
* 6 301
s 427
+ 428 2
s 24
* 430 0
s 431
= 429 432
imp 433 10
all 434
imp 435 10
* 2 432
+ 437 427
= 4 438
imp 439 10
all 440
imp 441 10
imp 442 10
imp 436 443
imp 444 10
imp 64 445
imp 426 446
all 447
all 448
s 97
+ 450 2
s 26
* 452 6
s 453
= 451 454
imp 455 10
all 456
imp 457 10
* 2 454
+ 459 97
= 14 460
imp 461 10
all 462
imp 463 10
imp 464 10
imp 458 465
imp 466 10
imp 467 10
imp 449 468
imp 469 10
imp 470 10
imp 422 471
imp 472 10
imp 473 10
all 474
imp 475 10
imp 476 10
all 477
imp 478 10
* 0 131
+ 480 2
= 481 142
imp 482 10
all 483
imp 484 10
s 480
* 486 97
s 487
= 25 488
imp 489 10
all 490
imp 491 10
* 2 488
+ 493 14
= 26 494
imp 495 10
all 496
imp 497 10
imp 498 10
imp 492 499
imp 500 10
s 131
+ 502 2
= 503 84
imp 504 10
all 505
imp 506 10
imp 507 252
+ 84 0
= 509 310
v n18
= 25 511
imp 512 10
all 513
imp 514 10
* 24 6
s 516
+ 517 2
= 518 432
imp 519 10
all 520
imp 521 10
+ 437 516
= 4 523
imp 524 10
all 525
imp 526 10
imp 527 10
imp 522 528
imp 529 10
imp 64 530
imp 515 531
all 532
all 533
v n16
s 535
* 536 6
s 537
= 451 538
imp 539 10
all 540
imp 541 10
* 2 538
+ 543 97
= 14 544
imp 545 10
all 546
imp 547 10
imp 548 10
imp 542 549
imp 550 10
imp 551 10
imp 534 552
imp 553 10
imp 554 10
imp 422 555
imp 556 10
imp 557 10
all 558
imp 559 10
imp 560 10
all 561
imp 562 10
= 25 84
imp 564 10
all 565
imp 566 10
imp 567 531
all 568
all 569
s 84
* 571 6
s 572
= 177 573
imp 574 10
all 575
imp 576 10
* 2 573
+ 578 4
= 14 579
imp 580 10
all 581
imp 582 10
imp 583 10
imp 577 584
imp 585 10
imp 586 10
imp 570 587
imp 588 10
imp 589 10
imp 422 590
imp 591 10
imp 592 10
all 593
imp 594 10
imp 595 10
all 596
imp 597 10
imp 426 531
all 599
all 600
= 3 454
imp 602 10
all 603
imp 604 10
+ 459 0
= 14 606
imp 607 10
all 608
imp 609 10
imp 610 10
imp 605 611
imp 612 10
imp 613 10
imp 601 614
imp 615 10
imp 616 10
imp 422 617
imp 618 10
imp 619 10
all 620
imp 621 10
imp 622 10
all 623
imp 624 10
* 6 2
* 626 4
= 627 14
imp 628 10
imp 625 629
imp 630 10
imp 631 10
imp 598 632
imp 633 10
imp 634 10
imp 563 635
imp 636 10
imp 637 10
imp 510 638
imp 639 10
imp 640 10
all 641
imp 642 10
imp 643 10
all 644
imp 645 10
imp 646 10
all 647
imp 648 10
imp 649 10
all 650
imp 651 10
imp 270 652
imp 653 10
imp 508 654
imp 655 10
* 1 14
* 657 2
= 6 658
imp 656 659
imp 501 660
imp 485 661
imp 479 662
imp 407 663
imp 353 664
imp 300 665
imp 285 666
imp 270 667
all 668
all 669
all 670
all 671
all 672
all 673
all 674
all 675
all 676
all 677
imp 678 10
imp 266 679
imp 680 10
imp 681 10
imp 81 682
imp 683 10"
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
= 231 6
imp 232 89
all 233
imp 234 89
all 235
= 231 17
imp 237 89
all 238
imp 239 89
= 231 5
imp 241 89
all 242
imp 243 89
= 231 69
imp 245 89
all 246
imp 247 89
imp 244 248
imp 240 249
all 250
all 251
* 112 1
= 253 17
imp 254 89
all 255
imp 256 89
= 253 69
imp 258 89
all 259
imp 260 89
imp 257 261
all 262
all 263
all 264
imp 173 108
all 266
all 267
= 25 69
imp 269 89
all 270
imp 271 89
imp 244 272
all 273
all 274
= 8 112
imp 276 89
all 277
imp 278 89
= 59 17
imp 280 89
all 281
imp 282 89
imp 279 283
imp 244 284
all 285
imp 121 89
imp 286 287
imp 288 89
imp 289 89
imp 244 290
imp 291 89
imp 292 89
all 293
imp 294 89
all 295
all 296
s 112
= 7 298
imp 299 89
all 300
imp 301 89
* 298 1
+ 303 5
= 304 17
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 311 89
all 312
imp 313 89
all 314
all 315
* 168 112
s 317
= 7 318
imp 319 89
all 320
imp 321 89
* 318 1
+ 323 5
= 324 127
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
* 1 318
+ 332 5
= 127 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 322 338
imp 339 89
imp 331 340
all 341
all 342
all 343
all 344
imp 340 89
all 346
imp 347 89
all 348
all 349
all 350
imp 244 197
all 352
* 5 5
* 5 354
s 355
= 58 356
imp 357 89
all 358
imp 359 89
imp 244 360
all 361
* 112 17
* 363 59
* 148 70
= 364 365
all 366
all 367
all 368
all 369
= 231 127
imp 371 89
all 372
imp 373 89
= 8 127
imp 375 89
all 376
imp 377 89
v n5
= 59 379
imp 380 89
all 381
imp 382 89
imp 378 383
imp 244 384
all 385
= 25 112
imp 387 89
all 388
imp 389 89
= 7 17
imp 391 89
all 392
imp 393 89
* 168 379
s 395
* 396 5
* 298 379
s 398
* 399 1
s 400
= 397 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 394 408
imp 390 409
imp 386 410
imp 374 411
all 412
all 413
all 414
all 415
s 70
* 5 417
+ 418 1
* 17 419
s 420
s 69
* 422 417
= 421 423
all 424
all 425
all 426
= 59 112
imp 428 89
all 429
imp 430 89
imp 204 431
imp 244 432
all 433
= 7 112
imp 435 89
all 436
imp 437 89
* 6 127
s 439
* 440 1
* 298 127
s 442
* 443 17
s 444
= 441 445
imp 446 89
all 447
imp 448 89
imp 438 449
all 450
imp 451 89
all 452
imp 453 89
imp 434 454
imp 240 455
all 456
all 457
s 303
+ 363 5
* 459 460
+ 17 461
* 1 460
+ 463 17
* 464 298
+ 465 5
= 462 466
all 467
all 468
all 469
all 470
= 169 443
imp 472 89
all 473
imp 474 89
* 1 443
+ 476 17
= 379 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
* 443 1
= 485 5
imp 486 89
all 487
imp 488 89
+ 379 5
= 490 477
imp 491 89
all 492
imp 493 89
imp 494 89
imp 475 495
imp 496 89
imp 489 497
imp 484 498
all 499
all 500
all 501
all 502
all 503
= 231 112
imp 505 89
all 506
imp 507 89
= 59 127
imp 509 89
all 510
imp 511 89
imp 279 512
imp 244 513
all 514
= 5 477
imp 516 89
all 517
imp 518 89
imp 519 89
imp 475 520
imp 521 89
= 169 379
imp 523 89
all 524
imp 525 89
v n6
* 168 527
s 528
= 7 529
imp 530 89
all 531
imp 532 89
v n7
* 1 529
+ 535 5
= 534 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 533 541
imp 542 89
= 112 536
imp 544 89
all 545
imp 546 89
imp 547 89
imp 533 548
imp 549 89
imp 543 550
imp 526 551
all 552
all 553
imp 554 89
imp 522 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 279 560
imp 515 561
imp 508 562
all 563
all 564
all 565
all 566
imp 340 378
all 568
all 569
all 570
all 571
imp 200 394
all 573
all 574
s 127
+ 576 1
s 379
= 577 578
imp 579 89
all 580
imp 581 89
* 576 5
+ 583 112
= 584 379
* 576 1
+ 586 17
= 587 379
imp 588 204
imp 585 589
imp 582 590
all 591
all 592
all 593
all 594
all 595
all 596
= 169 298
imp 598 89
all 599
imp 600 89
+ 303 17
= 602 127
imp 603 89
all 604
imp 605 89
imp 606 89
imp 601 607
imp 608 89
= 304 127
imp 610 89
all 611
imp 612 89
imp 613 89
imp 302 614
imp 615 89
imp 616 104
imp 609 617
all 618
all 619
all 620
all 621
imp 340 331
all 623
all 624
all 625
all 626
= 7 443
imp 628 89
all 629
imp 630 89
+ 476 5
= 379 632
imp 633 89
all 634
imp 635 89
imp 636 89
imp 631 637
imp 638 89
imp 639 104
imp 484 640
all 641
all 642
all 643
all 644
all 645
= 128 5
imp 647 89
all 648
imp 649 89
* 168 127
s 651
= 7 652
imp 653 89
all 654
imp 655 89
* 1 652
+ 657 5
= 112 658
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
imp 543 665
imp 526 666
all 667
all 668
imp 669 89
all 670
imp 671 89
imp 650 672
imp 286 673
imp 244 674
all 675
all 676
all 677
all 678
+ 298 1
s 583
= 680 681
imp 682 89
all 683
imp 684 89
* 1 681
+ 686 112
= 17 687
imp 688 89
all 689
imp 690 89
imp 691 89
imp 685 692
imp 693 89
= 169 527
imp 695 89
all 696
imp 697 89
* 168 534
s 699
= 7 700
imp 701 89
all 702
imp 703 89
v n8
* 1 700
+ 706 5
= 705 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 704 712
imp 713 89
imp 714 340
imp 698 715
all 716
all 717
imp 718 89
imp 694 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
all 727
all 728
all 729
all 730
s 51
+ 732 1
* 51 5
s 734
= 733 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 51
= 17 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
= 169 0
imp 749 89
all 750
imp 751 89
* 5 527
s 753
+ 754 1
s 168
* 756 112
s 757
= 755 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 753
= 127 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 340 771
imp 752 772
all 773
all 774
= 680 735
imp 776 89
all 777
imp 778 89
+ 740 112
= 17 780
imp 781 89
all 782
imp 783 89
imp 784 89
imp 779 785
imp 786 89
imp 787 89
imp 775 788
imp 789 89
imp 790 89
imp 748 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
= 1 51
imp 799 800
all 801
all 802
s 527
= 169 804
imp 805 89
all 806
imp 807 89
* 5 534
s 809
+ 810 1
= 811 758
imp 812 89
all 813
imp 814 89
+ 763 809
= 127 816
imp 817 89
all 818
imp 819 89
imp 820 89
imp 815 821
imp 822 89
imp 340 823
imp 808 824
all 825
all 826
s 576
* 828 5
s 829
= 680 830
imp 831 89
all 832
imp 833 89
* 1 830
+ 835 112
= 17 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 834 841
imp 842 89
imp 843 89
imp 827 844
imp 845 89
imp 846 89
imp 748 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 852 89
all 853
imp 854 89
= 169 534
imp 856 89
all 857
imp 858 89
* 5 705
s 860
+ 861 1
= 862 758
imp 863 89
all 864
imp 865 89
+ 763 860
= 127 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 866 872
imp 873 89
imp 340 874
imp 859 875
all 876
all 877
* 578 5
s 879
= 680 880
imp 881 89
all 882
imp 883 89
* 1 880
+ 885 112
= 17 886
imp 887 89
all 888
imp 889 89
imp 890 89
imp 884 891
imp 892 89
imp 893 89
imp 878 894
imp 895 89
imp 896 89
imp 748 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 902 89
all 903
imp 904 89
* 1 112
= 5 906
imp 907 89
imp 905 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 855 913
all 914
all 915
all 916
= 733 534
imp 918 89
all 919
imp 920 89
* 51 127
s 922
= 231 923
imp 924 89
all 925
imp 926 89
* 1 923
+ 928 0
= 379 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
* 51 17
s 937
= 231 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 0
= 112 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
v n11
= 680 952
imp 953 89
all 954
imp 955 89
* 952 127
+ 957 112
s 958
+ 959 1
v n10
= 960 961
imp 962 89
all 963
imp 964 89
* 576 705
s 966
= 169 967
imp 968 89
all 969
imp 970 89
v n9
* 1 967
+ 973 17
= 972 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 971 979
imp 980 89
* 959 705
s 982
= 7 983
imp 984 89
all 985
imp 986 89
* 1 983
+ 988 5
= 972 989
imp 990 89
all 991
imp 992 89
imp 993 89
imp 987 994
imp 995 89
+ 5 17
= 1 997
imp 996 998
imp 981 999
imp 965 1000
imp 956 1001
all 1002
all 1003
all 1004
all 1005
= 577 961
imp 1007 89
all 1008
imp 1009 89
= 680 967
imp 1011 89
all 1012
imp 1013 89
+ 973 112
= 972 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1014 1020
imp 1021 89
* 576 527
s 1023
= 169 1024
imp 1025 89
all 1026
imp 1027 89
* 1 1024
+ 1029 17
= 534 1030
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 1028 1035
imp 1036 89
* 828 527
s 1038
= 7 1039
imp 1040 89
all 1041
imp 1042 89
* 1 1039
+ 1044 5
= 534 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1043 1050
imp 1051 89
imp 1052 998
imp 1037 1053
imp 1022 1054
imp 1010 1055
all 1056
all 1057
all 1058
all 1059
= 8 705
imp 1061 89
all 1062
imp 1063 89
* 705 17
+ 1065 5
+ 1066 1
= 1067 534
imp 1068 89
all 1069
imp 1070 89
* 578 705
s 1072
= 680 1073
imp 1074 89
all 1075
imp 1076 89
* 1 1073
+ 1078 112
= 972 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1077 1084
imp 1085 89
* 952 379
s 1087
* 1088 527
s 1089
= 169 1090
imp 1091 89
all 1092
imp 1093 89
* 1 1090
+ 1095 17
= 534 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1094 1101
imp 1102 89
+ 1087 127
s 1104
* 1105 527
s 1106
= 7 1107
imp 1108 89
all 1109
imp 1110 89
* 1 1107
+ 1112 5
= 534 1113
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
imp 1111 1118
imp 1119 89
* 732 1
+ 1121 112
* 732 5
* 732 112
* 1124 17
+ 1123 1125
* 112 112
+ 1126 1127
= 1122 1128
imp 1120 1129
imp 1103 1130
imp 1086 1131
all 1132
all 1133
all 1134
imp 1071 1135
imp 1064 1136
all 1137
imp 1060 1138
imp 1006 1139
imp 951 1140
imp 936 1141
imp 921 1142
all 1143
all 1144
all 1145
all 1146
all 1147
all 1148
all 1149
= 733 527
imp 1151 89
all 1152
imp 1153 89
* 51 112
s 1155
= 231 1156
imp 1157 89
all 1158
imp 1159 89
* 1 1156
+ 1161 0
= 127 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1160 1167
imp 1168 89
= 231 735
imp 1170 89
all 1171
imp 1172 89
+ 740 0
= 17 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 1173 1179
imp 1180 89
= 680 961
imp 1182 89
all 1183
imp 1184 89
* 961 127
+ 1186 112
s 1187
+ 1188 1
= 1189 972
imp 1190 89
all 1191
imp 1192 89
* 576 534
s 1194
= 169 1195
imp 1196 89
all 1197
imp 1198 89
* 1 1195
+ 1200 17
= 705 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1199 1206
imp 1207 89
* 1188 534
s 1209
= 7 1210
imp 1211 89
all 1212
imp 1213 89
* 1 1210
+ 1215 5
= 705 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
imp 1223 998
imp 1208 1224
imp 1193 1225
imp 1185 1226
all 1227
all 1228
all 1229
all 1230
= 577 972
imp 1232 89
all 1233
imp 1234 89
= 680 1195
imp 1236 89
all 1237
imp 1238 89
+ 1200 112
= 705 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1239 1245
imp 1246 89
* 576 379
s 1248
= 169 1249
imp 1250 89
all 1251
imp 1252 89
* 1 1249
+ 1254 17
= 527 1255
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
imp 1253 1260
imp 1261 89
* 828 379
s 1263
= 7 1264
imp 1265 89
all 1266
imp 1267 89
* 1 1264
+ 1269 5
= 527 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
imp 1268 1275
imp 1276 89
imp 1277 998
imp 1262 1278
imp 1247 1279
imp 1235 1280
all 1281
all 1282
all 1283
all 1284
* 534 5
+ 1286 1
= 1287 527
imp 1288 89
all 1289
imp 1290 89
* 972 112
s 1292
* 1293 127
s 1294
= 7 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 5
= 379 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
+ 1121 1065
* 732 705
* 1310 5
* 1065 705
+ 1311 1312
= 1309 1313
imp 1308 1314
imp 484 1315
all 1316
all 1317
imp 1291 1318
all 1319
imp 1285 1320
imp 1231 1321
imp 1181 1322
imp 1169 1323
imp 1154 1324
all 1325
all 1326
all 1327
all 1328
all 1329
all 1330
v n13
* 5 1332
s 1333
+ 1334 1
= 1335 758
imp 1336 89
all 1337
imp 1338 89
+ 763 1333
= 127 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1339 1345
imp 1346 89
imp 340 1347
imp 859 1348
all 1349
all 1350
= 577 880
imp 1352 89
all 1353
imp 1354 89
+ 885 127
= 17 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1355 1361
imp 1362 89
imp 1363 89
imp 1351 1364
imp 1365 89
imp 1366 89
imp 748 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
= 25 705
imp 1376 89
all 1377
imp 1378 89
= 379 658
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 656 1384
imp 1385 89
+ 1121 69
* 69 705
= 1387 1388
imp 1386 1389
imp 1379 1390
imp 1375 1391
all 1392
all 1393
all 1394
imp 1285 1395
imp 1231 1396
imp 1181 1397
imp 1169 1398
imp 1154 1399
all 1400
all 1401
all 1402
all 1403
all 1404
all 1405
* 5 379
s 1407
+ 1408 1
= 1409 758
imp 1410 89
all 1411
imp 1412 89
+ 763 1407
= 127 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 1413 1419
imp 1420 89
imp 340 1421
imp 752 1422
all 1423
all 1424
imp 748 89
imp 1425 1426
imp 1427 89
imp 1428 89
imp 748 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
all 1437
= 231 527
imp 1439 89
all 1440
imp 1441 89
* 732 17
s 1443
= 7 1444
imp 1445 89
all 1446
imp 1447 89
* 1 1444
+ 1449 5
= 112 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1448 1455
imp 1456 89
imp 1457 191
imp 1442 1458
imp 1060 1459
imp 1006 1460
imp 951 1461
imp 936 1462
imp 921 1463
all 1464
all 1465
all 1466
all 1467
all 1468
all 1469
all 1470
* 168 705
s 1472
= 7 1473
imp 1474 89
all 1475
imp 1476 89
* 1 1473
+ 1478 5
= 972 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1477 1484
imp 1485 89
imp 1486 543
imp 526 1487
all 1488
all 1489
= 169 112
imp 1491 89
all 1492
imp 1493 89
imp 1386 543
imp 1494 1495
imp 1490 1496
all 1497
all 1498
all 1499
all 1500
all 1501
all 1502
all 1503
imp 698 824
all 1505
all 1506
imp 694 89
imp 1507 1508
imp 1509 89
imp 1510 89
imp 748 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
* 112 379
s 1520
+ 1521 1
= 1522 830
imp 1523 89
all 1524
imp 1525 89
+ 835 1520
= 17 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 1526 1532
imp 1533 89
imp 1534 89
imp 827 1535
imp 1536 89
imp 1537 89
imp 748 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1519 1546
all 1547
all 1548
all 1549
imp 186 89
imp 1551 204
all 1552
all 1553
* 168 5
s 1555
+ 1556 1
= 1557 758
imp 1558 89
all 1559
imp 1560 89
+ 763 1555
= 127 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1561 1567
imp 1568 89
imp 340 1569
imp 752 1570
all 1571
all 1572
imp 1573 1426
imp 1574 89
imp 1575 89
imp 748 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 698 1570
all 1585
all 1586
imp 1587 1508
imp 1588 89
imp 1589 89
imp 748 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 808 1570
all 1599
all 1600
* 576 112
s 1602
+ 1603 1
= 1604 830
imp 1605 89
all 1606
imp 1607 89
+ 835 1602
= 17 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1608 1614
imp 1615 89
imp 1616 89
imp 1601 1617
imp 1618 89
imp 1619 89
imp 748 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1598 1628
all 1629
all 1630
imp 1598 89
all 1632
imp 1633 89
all 1634
imp 1573 788
imp 1636 89
imp 1637 89
imp 748 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 800
all 1647
imp 1601 844
imp 1649 89
imp 1650 89
imp 748 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 859 1570
all 1660
all 1661
imp 1662 894
imp 1663 89
imp 1664 89
imp 748 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
* 168 1
= 5 1674
imp 1675 89
imp 1673 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1659 1681
all 1682
all 1683
imp 1598 244
all 1685
all 1686
imp 1662 1364
imp 1688 89
imp 1689 89
imp 748 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1673 104
imp 1698 1699
all 1700
all 1701
all 1702
s 534
+ 1704 1
= 1705 527
imp 1706 89
all 1707
imp 1708 89
= 127 0
imp 1709 1710
+ 527 1
= 1712 534
imp 1713 89
all 1714
imp 1715 89
+ 972 112
= 1717 961
v n15
= 169 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 1570
all 1724
all 1725
+ 578 1
s 1332
* 1728 5
s 1729
= 1727 1730
imp 1731 89
all 1732
imp 1733 89
* 1 1730
+ 1735 379
= 17 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1734 1741
imp 1742 89
imp 1743 89
imp 1726 1744
imp 1745 89
imp 1746 89
imp 748 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
v n14
= 169 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 1570
all 1761
all 1762
v n12
s 1764
* 1765 5
s 1766
= 577 1767
imp 1768 89
all 1769
imp 1770 89
* 1 1767
+ 1772 127
= 17 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1771 1778
imp 1779 89
imp 1780 89
imp 1763 1781
imp 1782 89
imp 1783 89
imp 748 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
= 169 705
imp 1793 89
all 1794
imp 1795 89
imp 1796 1570
all 1797
all 1798
* 804 5
s 1800
= 680 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 112
= 17 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
imp 1814 89
imp 1799 1815
imp 1816 89
imp 1817 89
imp 748 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
* 59 705
= 1827 17
imp 1828 89
imp 1826 1829
imp 1830 89
imp 1831 89
imp 1792 1832
imp 1833 89
imp 1834 89
imp 1755 1835
imp 1836 89
imp 1837 89
imp 1718 1838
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
imp 1716 1852
imp 1853 89
imp 1711 1854
imp 1855 89
+ 379 112
= 1857 527
= 169 952
imp 1859 89
all 1860
imp 1861 89
imp 1862 1570
all 1863
all 1864
s 972
* 1866 5
s 1867
= 1727 1868
imp 1869 89
all 1870
imp 1871 89
* 1 1868
+ 1873 379
= 17 1874
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
imp 1872 1879
imp 1880 89
imp 1881 89
imp 1865 1882
imp 1883 89
imp 1884 89
imp 748 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
= 169 961
imp 1894 89
all 1895
imp 1896 89
imp 1897 1570
all 1898
all 1899
s 705
* 1901 5
s 1902
= 577 1903
imp 1904 89
all 1905
imp 1906 89
* 1 1903
+ 1908 127
= 17 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 1907 1914
imp 1915 89
imp 1916 89
imp 1900 1917
imp 1918 89
imp 1919 89
imp 748 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
* 59 127
= 1929 17
imp 1826 1930
imp 1928 1931
imp 1893 1932
imp 1858 1933
imp 1856 1934
all 1935
all 1936
all 1937
all 1938
all 1939
all 1940
all 1941
= 680 17
imp 1943 89
all 1944
imp 1945 89
imp 1946 191
imp 1930 89
imp 1826 1948
imp 1949 89
imp 1950 89
imp 1928 1951
imp 1952 89
imp 1953 89
imp 1893 1954
imp 1955 89
imp 1956 89
imp 1858 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 390 1971
imp 1972 89
imp 1947 1973
imp 1974 89
imp 1975 191
imp 1946 1976
all 1977
all 1978
all 1979
= 577 112
imp 1981 89
all 1982
imp 1983 89
= 5 0
imp 1984 1985
= 113 127
imp 1987 89
all 1988
imp 1989 89
+ 527 112
= 1991 534
= 169 1764
imp 1993 89
all 1994
imp 1995 89
imp 1996 1570
all 1997
all 1998
s 961
* 2000 5
s 2001
= 1727 2002
imp 2003 89
all 2004
imp 2005 89
* 1 2002
+ 2007 379
= 17 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2006 2013
imp 2014 89
imp 2015 89
imp 1999 2016
imp 2017 89
imp 2018 89
imp 748 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
= 577 1868
imp 2028 89
all 2029
imp 2030 89
+ 1873 127
= 17 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2031 2037
imp 2038 89
imp 2039 89
imp 1865 2040
imp 2041 89
imp 2042 89
imp 748 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
* 59 379
= 2052 17
imp 2053 89
imp 1826 2054
imp 2055 89
imp 2056 89
imp 2051 2057
imp 2058 89
imp 2059 89
imp 2027 2060
imp 2061 89
imp 2062 89
imp 1992 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 1990 2077
imp 2078 89
imp 1986 2079
imp 2080 89
+ 828 1
= 2082 298
imp 2083 89
all 2084
imp 2085 89
imp 2086 191
= 680 576
imp 2088 89
all 2089
imp 2090 89
+ 804 112
= 2092 1704
= 169 1765
imp 2094 89
all 2095
imp 2096 89
imp 2097 1570
all 2098
all 2099
s 2000
* 2101 5
s 2102
= 1727 2103
imp 2104 89
all 2105
imp 2106 89
* 1 2103
+ 2108 379
= 17 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2107 2114
imp 2115 89
imp 2116 89
imp 2100 2117
imp 2118 89
imp 2119 89
imp 748 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
s 952
= 169 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 1570
all 2134
all 2135
s 1866
* 2137 5
s 2138
= 577 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 127
= 17 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
imp 2152 89
imp 2136 2153
imp 2154 89
imp 2155 89
imp 748 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 1951
imp 2165 89
imp 2166 89
imp 2128 2167
imp 2168 89
imp 2169 89
imp 2093 2170
imp 2171 89
imp 2172 89
all 2173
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
imp 2091 2184
imp 2185 89
imp 2087 2186
imp 2187 89
* 298 5
* 1 168
= 2189 2190
imp 2188 2191
imp 2081 2192
all 2193
all 2194
all 2195
all 2196
imp 1930 1856
imp 1826 2198
imp 1928 2199
imp 1893 2200
imp 1858 2201
all 2202
all 2203
all 2204
all 2205
all 2206
all 2207
all 2208
+ 298 17
= 2210 127
= 1727 127
imp 2212 89
all 2213
imp 2214 89
imp 2215 1985
= 128 379
imp 2217 89
all 2218
imp 2219 89
+ 534 112
= 2221 705
= 169 1332
imp 2223 89
all 2224
imp 2225 89
imp 2226 1570
all 2227
all 2228
* 2129 5
s 2230
= 1727 2231
imp 2232 89
all 2233
imp 2234 89
* 1 2231
+ 2236 379
= 17 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2235 2242
imp 2243 89
imp 2244 89
imp 2229 2245
imp 2246 89
imp 2247 89
imp 748 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
= 577 2002
imp 2257 89
all 2258
imp 2259 89
+ 2007 127
= 17 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2260 2266
imp 2267 89
imp 2268 89
imp 1999 2269
imp 2270 89
imp 2271 89
imp 748 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 2057
imp 2281 89
imp 2282 89
imp 2256 2283
imp 2284 89
imp 2285 89
imp 2222 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2220 2300
imp 2301 89
imp 2216 2302
imp 2303 89
= 1727 576
imp 2305 89
all 2306
imp 2307 89
imp 2308 191
= 577 379
imp 2310 89
all 2311
imp 2312 89
+ 1704 112
= 2314 705
= 577 2103
imp 2316 89
all 2317
imp 2318 89
+ 2108 127
= 17 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2319 2325
imp 2326 89
imp 2327 89
imp 2100 2328
imp 2329 89
imp 2330 89
imp 748 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 1951
imp 2340 89
imp 2341 89
imp 2256 2342
imp 2343 89
imp 2344 89
imp 2315 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2313 2359
imp 2360 89
imp 2309 2361
imp 2362 89
s 578
+ 2364 1
= 2365 576
imp 2366 89
all 2367
imp 2368 89
imp 2369 216
= 2314 1901
= 169 1728
imp 2372 89
all 2373
imp 2374 89
imp 2375 1570
all 2376
all 2377
s 2129
* 2379 5
s 2380
= 1727 2381
imp 2382 89
all 2383
imp 2384 89
* 1 2381
+ 2386 379
= 17 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2385 2392
imp 2393 89
imp 2394 89
imp 2378 2395
imp 2396 89
imp 2397 89
imp 748 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
+ 379 127
* 59 2407
= 2408 17
imp 2409 89
imp 1826 2410
imp 2411 89
imp 2412 89
imp 2339 2413
imp 2414 89
imp 2415 89
imp 2406 2416
imp 2417 89
imp 2418 89
imp 2371 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 582 2433
imp 2434 89
imp 2370 2435
imp 2436 89
imp 2363 2437
imp 2304 2438
imp 2211 2439
all 2440
all 2441
all 2442
all 2443
all 2444
imp 1984 191
imp 2051 1951
imp 2447 89
imp 2448 89
imp 2027 2449
imp 2450 89
imp 2451 89
imp 1992 2452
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
imp 1990 2466
imp 2467 89
imp 2446 2468
imp 2469 89
imp 2470 104
imp 2081 2471
all 2472
all 2473
all 2474
all 2475
= 51 0
imp 180 2477
+ 127 112
= 2479 127
= 169 972
imp 2481 89
all 2482
imp 2483 89
imp 2484 1570
all 2485
all 2486
* 1704 5
s 2488
= 1727 2489
imp 2490 89
all 2491
imp 2492 89
* 1 2489
+ 2494 379
= 17 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2493 2500
imp 2501 89
imp 2502 89
imp 2487 2503
imp 2504 89
imp 2505 89
imp 748 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
= 577 2489
imp 2515 89
all 2516
imp 2517 89
+ 2494 127
= 17 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2518 2524
imp 2525 89
imp 2526 89
imp 2487 2527
imp 2528 89
imp 2529 89
imp 748 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
* 59 51
= 2539 17
imp 2540 89
imp 1826 2541
imp 2542 89
imp 2543 89
imp 2538 2544
imp 2545 89
imp 2546 89
imp 2514 2547
imp 2548 89
imp 2549 89
imp 2480 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 92 2564
imp 2565 89
imp 2478 2566
imp 2567 89
all 2568
= 0 0
imp 186 2570
= 2479 379
= 1727 1903
imp 2573 89
all 2574
imp 2575 89
+ 1908 379
= 17 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2576 2582
imp 2583 89
imp 2584 89
imp 1900 2585
imp 2586 89
imp 2587 89
imp 748 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
* 59 0
= 2597 17
imp 2598 89
imp 1826 2599
imp 2600 89
imp 2601 89
imp 2538 2602
imp 2603 89
imp 2604 89
imp 2596 2605
imp 2606 89
imp 2607 89
imp 2572 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 204 2622
imp 2623 89
imp 2571 2624
imp 2625 89
imp 186 2626
all 2627
all 2628
= 577 298
imp 2630 89
all 2631
imp 2632 89
imp 2633 191
= 680 127
imp 2635 89
all 2636
imp 2637 89
= 2092 534
imp 2027 2167
imp 2640 89
imp 2641 89
imp 2639 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2638 2656
imp 2657 89
imp 2634 2658
imp 2659 89
imp 2086 216
imp 2164 2413
imp 2662 89
imp 2663 89
imp 2128 2664
imp 2665 89
imp 2666 89
imp 2093 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2091 2681
imp 2682 89
imp 2661 2683
imp 2684 89
imp 2660 2685
imp 2081 2686
all 2687
all 2688
all 2689
all 2690
= 17 0
imp 2215 2692
* 59 527
= 2694 17
imp 2695 89
imp 1826 2696
imp 2697 89
imp 2698 89
imp 2280 2699
imp 2700 89
imp 2701 89
imp 2256 2702
imp 2703 89
imp 2704 89
imp 2222 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2220 2719
imp 2720 89
imp 2693 2721
imp 2722 89
imp 2308 1985
imp 2339 2057
imp 2725 89
imp 2726 89
imp 2256 2727
imp 2728 89
imp 2729 89
imp 2315 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2313 2744
imp 2745 89
imp 2724 2746
imp 2747 89
imp 2220 1987
+ 379 1
= 2750 127
imp 2751 89
all 2752
imp 2753 89
imp 2754 191
imp 2755 89
imp 2749 2756
imp 2757 89
* 5 298
= 2759 70
imp 2758 2760
imp 2748 2761
imp 2723 2762
all 2763
all 2764
all 2765
all 2766
all 2767
= 7 0
imp 2769 89
all 2770
imp 2771 89
imp 2772 2477
+ 0 112
= 2774 127
= 577 735
imp 2776 89
all 2777
imp 2778 89
+ 740 127
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2779 2785
imp 2786 89
imp 2787 89
imp 1573 2788
imp 2789 89
imp 2790 89
imp 748 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 2544
imp 2800 89
imp 2801 89
imp 2514 2802
imp 2803 89
imp 2804 89
imp 2775 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 97 2819
imp 2820 89
imp 2773 2821
imp 2822 89
all 2823
= 7 51
imp 2825 89
all 2826
imp 2827 89
imp 2828 191
+ 51 112
= 2830 127
= 169 51
imp 2832 89
all 2833
imp 2834 89
imp 2835 1570
all 2836
all 2837
s 1123
= 577 2839
imp 2840 89
all 2841
imp 2842 89
* 1 2839
+ 2844 127
= 17 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 2843 2850
imp 2851 89
imp 2852 89
imp 2838 2853
imp 2854 89
imp 2855 89
imp 748 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 1951
imp 2865 89
imp 2866 89
imp 2514 2867
imp 2868 89
imp 2869 89
imp 2831 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 244 2884
imp 2885 89
imp 2829 2886
imp 2887 89
all 2888
imp 390 201
imp 117 191
imp 2891 89
imp 2890 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
all 2897
all 2898
imp 201 2894
all 2900
all 2901
all 2902
= 733 17
imp 2904 89
all 2905
imp 2906 89
= 169 732
imp 2908 89
all 2909
imp 2910 89
imp 2911 191
+ 732 112
= 2913 379
imp 2911 1570
all 2915
all 2916
s 732
* 2918 5
s 2919
= 577 2920
imp 2921 89
all 2922
imp 2923 89
* 1 2920
+ 2925 127
= 17 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2924 2931
imp 2932 89
imp 2933 89
imp 2917 2934
imp 2935 89
imp 2936 89
imp 748 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 1951
imp 2946 89
imp 2947 89
imp 2596 2948
imp 2949 89
imp 2950 89
imp 2914 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2907 2965
imp 2966 89
imp 2912 2967
imp 2968 89
+ 1121 5
= 2970 354
imp 2969 2971
imp 2907 2972
all 2973
all 2974
= 733 961
imp 2976 89
all 2977
imp 2978 89
* 51 534
s 2980
= 231 2981
imp 2982 89
all 2983
imp 2984 89
* 1 2981
+ 2986 0
= 705 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2985 2992
imp 2993 89
* 51 379
s 2995
= 231 2996
imp 2997 89
all 2998
imp 2999 89
* 1 2996
+ 3001 0
= 527 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3000 3007
imp 3008 89
= 680 1756
imp 3010 89
all 3011
imp 3012 89
* 1756 127
+ 3014 112
s 3015
+ 3016 1
= 3017 1332
imp 3018 89
all 3019
imp 3020 89
* 576 952
s 3022
= 169 3023
imp 3024 89
all 3025
imp 3026 89
* 1 3023
+ 3028 17
= 1764 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3027 3034
imp 3035 89
* 3016 952
s 3037
= 7 3038
imp 3039 89
all 3040
imp 3041 89
* 1 3038
+ 3043 5
= 1764 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3042 3049
imp 3050 89
imp 3051 998
imp 3036 3052
imp 3021 3053
imp 3013 3054
all 3055
all 3056
all 3057
all 3058
= 577 1332
imp 3060 89
all 3061
imp 3062 89
= 680 3023
imp 3064 89
all 3065
imp 3066 89
+ 3028 112
= 1764 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3067 3073
imp 3074 89
* 576 972
s 3076
= 169 3077
imp 3078 89
all 3079
imp 3080 89
* 1 3077
+ 3082 17
= 961 3083
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
imp 3081 3088
imp 3089 89
* 828 972
s 3091
= 7 3092
imp 3093 89
all 3094
imp 3095 89
* 1 3092
+ 3097 5
= 961 3098
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
imp 3096 3103
imp 3104 89
imp 3105 998
imp 3090 3106
imp 3075 3107
imp 3063 3108
all 3109
all 3110
all 3111
all 3112
* 5 1756
s 3114
+ 3115 1
= 3116 758
imp 3117 89
all 3118
imp 3119 89
+ 763 3114
= 127 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3120 3126
imp 3127 89
imp 340 3128
imp 1796 3129
all 3130
all 3131
= 1727 1801
imp 3133 89
all 3134
imp 3135 89
+ 1806 379
= 17 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3136 3142
imp 3143 89
imp 3144 89
imp 3132 3145
imp 3146 89
imp 3147 89
imp 748 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
* 112 961
+ 3157 1
= 3158 972
imp 3159 89
all 3160
imp 3161 89
s 3157
* 3163 379
s 3164
= 169 3165
imp 3166 89
all 3167
imp 3168 89
* 1 3165
+ 3170 17
= 527 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3169 3176
imp 3177 89
+ 2000 1
= 3179 732
imp 3180 89
all 3181
imp 3182 89
imp 3183 191
= 2913 1332
v n18
= 169 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 1570
all 3191
all 3192
v n16
s 3194
* 3195 5
s 3196
= 1727 3197
imp 3198 89
all 3199
imp 3200 89
* 1 3197
+ 3202 379
= 17 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3201 3208
imp 3209 89
imp 3210 89
imp 3193 3211
imp 3212 89
imp 3213 89
imp 748 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 2948
imp 3223 89
imp 3224 89
imp 3185 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 2979 3239
imp 3240 89
imp 3184 3241
imp 3242 89
* 298 17
* 3244 1
= 5 3245
imp 3243 3246
imp 3178 3247
imp 3162 3248
imp 3156 3249
imp 3113 3250
imp 3059 3251
imp 3009 3252
imp 2994 3253
imp 2979 3254
all 3255
all 3256
all 3257
all 3258
all 3259
all 3260
all 3261
all 3262
all 3263
all 3264
imp 3265 89
imp 1471 3266
imp 3267 89
hyp
mp 731 3269 3269
mp 1471 3269 3269
mp 3265 3271 3269
intro 3272
mp 3268 3270 3273
intro 3274
intro 3275
= 732 193
imp 3277 89
all 3278
= 732 0
imp 3280 89
spec 198 732 3269
= 0 732
= 231 732
imp 3284 89
all 3285
imp 3286 89
= 0 1
imp 3288 89
imp 244 3289
spec 189 0 3269
spec 3290 732 3291
spec 235 51 3269
mp 3287 3292 3293
= 1 732
refl 732
law 3296
subst 3295 732 0 3269 3297
mp 3283 3294 3298
intro 3299
mp 3281 3282 3300
* 1602 5
= 17 3302
* 3302 193
= 220 3304
* 112 193
* 578 127
* 3307 17
* 3308 193
= 3306 3309
= 112 3308
imp 3310 3311
* 127 193
= 3313 221
= 127 5
imp 3314 3315
all 3316
spec 229 17 3269
spec 3317 3302 3318
spec 3312 1 3319
* 3308 1
= 253 3321
* 112 732
= 3323 1
* 3302 732
= 1124 1
* 732 3302
* 732 3308
= 3328 1
* 5 112
* 112 127
* 5 3331
+ 3332 3332
+ 3330 3333
+ 3330 3334
* 3308 732
= 1 3336
= 3336 1
+ 3330 3332
+ 51 51
* 3339 3340
* 17 127
* 127 379
* 17 3343
+ 3342 3344
* 3345 3340
= 3346 1
+ 3330 3330
+ 3348 3333
+ 3342 3342
+ 3350 1
+ 3342 1
+ 3342 3352
= 3351 3353
+ 1520 5
+ 3355 1
+ 1520 8
= 3356 3357
all 3358
spec 23 3330 3269
spec 3359 3330 3360
spec 3354 3333 3361
* 3330 3340
* 3332 3340
+ 3363 3364
* 3342 3340
* 3344 3340
+ 3366 3367
= 3368 1
+ 3348 3364
+ 3350 3367
= 3371 3351
= 3367 1
* 3332 51
+ 3374 3374
* 3344 51
+ 3376 3376
= 3377 1
+ 3332 3374
+ 3344 3376
+ 3344 1
= 3380 3381
spec 53 3332 3269
refl 3379
law 3384
subst 3382 3374 3332 3383 3385
+ 1 3376
= 3377 3387
refl 3375
law 3389
subst 3388 3374 3332 3383 3390
subst 3378 3379 3333 3386 3391
* 3344 231
* 3344 1
+ 3376 3394
= 3393 3395
* 379 527
* 112 3397
* 3398 8
* 3398 5
* 3398 1
+ 3400 3401
= 3399 3402
all 3403
spec 74 3332 3269
spec 3404 51 3405
spec 3396 51 3406
subst 3373 3375 3333 3392 3407
refl 3370
law 3409
subst 3372 3364 3333 3408 3410
+ 1 3367
= 3368 3412
= 3366 1
* 3330 51
+ 3415 3415
* 3342 51
+ 3417 3417
= 3418 1
+ 3330 3415
+ 3342 3417
= 3421 3352
spec 53 3330 3269
refl 3420
law 3424
subst 3422 3415 3330 3423 3425
+ 1 3417
= 3418 3427
refl 3416
law 3429
subst 3428 3415 3330 3423 3430
subst 3419 3420 3348 3426 3431
* 3342 231
* 3342 1
+ 3417 3434
= 3433 3435
* 1520 8
* 1520 5
* 1520 1
+ 3438 3439
= 3437 3440
all 3441
spec 74 3330 3269
spec 3442 51 3443
spec 3436 51 3444
subst 3414 3416 3348 3432 3445
refl 3365
law 3447
subst 3413 3363 3348 3446 3448
subst 3369 3370 3349 3411 3449
* 3345 1
+ 3434 3394
= 3451 3452
* 3355 1
+ 3439 59
= 3454 3455
all 3456
spec 80 3330 3269
spec 3457 3332 3458
spec 3453 3340 3459
subst 3347 3365 3349 3450 3460
subst 3347 3349 3335 3362 3461
* 3339 732
* 3345 732
= 3464 3451
= 1 3340
= 3340 1
+ 51 0
s 3468
= 3469 193
add0 51
law 3471
refl 3469
law 3473
subst 3470 3468 51 3472 3474
addS 51 0
law 3476
subst 3467 3469 732 3475 3477
refl 3340
law 3479
subst 3466 3340 732 3478 3480
refl 3463
law 3482
subst 3465 732 3340 3481 3483
* 1 732
= 3336 3485
= 3308 1
+ 112 3331
* 3488 5
+ 127 3343
* 3490 17
= 3491 1
* 3331 5
+ 148 3493
* 3343 17
+ 146 3495
= 3496 1
+ 3330 3493
+ 3342 3495
= 3499 3352
= 3495 1
* 5 127
* 112 3502
* 17 379
* 127 3504
= 3505 1
* 3330 127
* 127 1
* 17 3508
= 3434 3509
* 148 1
* 112 59
= 3511 3512
all 3513
spec 86 5 3269
spec 3514 112 3515
spec 3510 127 3516
* 148 127
* 146 379
* 1 379
= 3519 3520
* 1 127
= 3508 3522
spec 66 112 3269
spec 3523 5 3524
refl 3518
law 3526
subst 3521 148 3330 3525 3527
= 1 3519
* 146 1
* 127 70
= 3530 3531
* 379 5
* 3533 1
* 379 59
= 3534 3535
all 3536
spec 86 112 3269
spec 3537 5 3538
spec 3532 127 3539
subst 3529 3518 3503 3540 3527
subst 3506 3518 3507 3528 3541
subst 3506 3507 3332 3517 3542
* 127 5
* 112 3544
* 379 17
* 127 3546
= 3547 3508
* 379 1
= 3549 3520
spec 66 127 3269
spec 3550 5 3551
refl 3545
law 3553
subst 3548 3544 3502 3552 3554
* 3343 1
* 127 3549
= 3556 3557
spec 3537 127 3538
spec 3558 5 3559
subst 3501 3545 3503 3555 3560
subst 3501 3503 3332 3543 3561
refl 3498
law 3563
subst 3500 3493 3332 3562 3564
+ 1 3495
= 3496 3566
refl 3494
law 3568
subst 3567 148 3330 3525 3569
subst 3497 3498 3339 3565 3570
* 3490 1
+ 3508 3556
= 3572 3573
* 490 1
+ 3549 59
= 3575 3576
all 3577
spec 80 112 3269
spec 3578 3331 3579
spec 3574 5 3580
subst 3492 3494 3339 3571 3581
* 1 17
= 3308 3583
= 3307 1
+ 51 127
* 3586 112
+ 51 379
* 3588 127
= 3589 1
* 127 112
+ 1155 3591
* 379 127
+ 922 3593
= 3594 1
+ 112 3591
+ 127 3593
= 3597 128
spec 3550 112 3551
refl 3596
law 3600
subst 3598 3591 3331 3599 3601
+ 1 3593
= 3594 3603
spec 56 112 3269
refl 3592
law 3606
subst 3604 1155 112 3605 3607
subst 3595 3596 3488 3602 3608
* 3588 1
+ 55 3549
= 3610 3611
+ 51 5
* 3613 1
+ 55 59
= 3614 3615
all 3616
spec 80 51 3269
spec 3617 127 3618
spec 3612 112 3619
subst 3590 3592 3488 3609 3620
= 3307 3522
= 578 1
+ 127 51
+ 1 379
= 2750 3625
spec 15 127 3269
spec 3626 51 3627
+ 379 51
= 1 3629
= 3629 1
+ 127 0
s 3632
+ 379 0
s 3634
= 3635 193
add0 127
law 3637
refl 3633
law 3639
subst 3636 3632 127 3638 3640
addS 127 0
law 3642
subst 3631 3633 576 3641 3643
refl 3624
law 3645
subst 3630 3624 576 3644 3646
subst 3623 3624 3586 3628 3647
refl 1602
law 3649
subst 3622 576 3586 3648 3650
subst 3585 3587 3488 3621 3651
refl 3302
law 3653
subst 3584 1602 3488 3652 3654
subst 3487 3489 3339 3582 3655
refl 3325
law 3657
subst 3486 3302 3339 3656 3658
subst 3338 3463 3341 3484 3659
subst 3338 3341 3335 3462 3660
subst 3337 3325 3335 3661 3658
* 3340 3339
* 3340 3345
= 3664 1
+ 3339 3339
+ 3345 3345
= 3667 1
+ 3332 3339
+ 3330 3669
+ 3344 3345
+ 3342 3671
= 3672 3352
+ 3344 3352
+ 3342 3381
= 3674 3675
+ 3398 8
+ 3398 1
+ 5 3678
= 3677 3679
all 3680
spec 34 3332 3269
spec 3681 3330 3682
spec 3676 3332 3683
refl 3670
law 3685
subst 3673 3669 3334 3684 3686
+ 3345 1
= 3688 3675
spec 3359 3332 3360
spec 3689 3339 3690
subst 3668 3670 3335 3687 3691
* 51 3339
+ 3693 3693
* 51 3345
+ 3695 3695
= 3696 1
+ 3339 3693
+ 3345 3695
= 3699 3688
= 3695 1
* 51 3330
* 51 3332
+ 3702 3703
* 51 3342
* 51 3344
+ 3705 3706
= 3707 1
+ 3330 3703
+ 3342 3706
= 3710 3352
spec 56 3332 3269
refl 3709
law 3713
subst 3711 3703 3332 3712 3714
+ 1 3706
= 3707 3716
spec 56 3330 3269
refl 3704
law 3719
subst 3717 3702 3330 3718 3720
subst 3708 3709 3339 3715 3721
* 51 3352
+ 3705 55
= 3723 3724
* 51 8
+ 734 55
= 3726 3727
all 3728
spec 74 51 3269
spec 3729 3330 3730
spec 3725 3332 3731
subst 3701 3704 3339 3722 3732
refl 3698
law 3734
subst 3700 3693 3339 3733 3735
+ 1 3695
= 3696 3737
refl 3694
law 3739
subst 3738 3693 3339 3733 3740
subst 3697 3698 3666 3736 3741
* 3340 1
+ 55 55
= 3743 3744
spec 3617 51 3618
spec 3745 3339 3746
subst 3665 3694 3666 3742 3747
subst 3665 3666 3335 3692 3748
* 3340 3302
* 3340 3308
= 3751 3743
refl 3750
law 3753
subst 3752 3302 3339 3656 3754
* 1 3308
= 3328 3756
refl 3327
law 3758
subst 3757 732 3340 3481 3759
subst 3329 3750 3663 3755 3760
subst 3329 3663 3335 3749 3761
subst 3329 3335 3325 3662 3762
* 1602 961
+ 1443 3764
+ 3327 3764
= 3765 3766
+ 1124 1
+ 3328 1
= 3768 3769
= 1124 3328
imp 3770 3771
* 732 127
+ 3773 1
= 3774 8
= 3773 5
imp 3775 3776
all 3777
spec 40 1443 3269
spec 3778 3327 3779
spec 3772 3764 3780
* 3307 952
+ 1124 3782
= 3783 1
* 576 3157
+ 1443 3785
* 127 952
* 578 3787
+ 1124 3788
= 3789 1
* 3785 961
* 3788 952
= 3792 1
* 961 961
* 1602 3794
* 952 952
* 3307 3796
= 3797 1
+ 1123 961
* 1602 3799
+ 1443 952
* 3307 3801
= 3802 1
* 127 961
* 112 3804
+ 3805 3157
+ 3332 3806
+ 3332 3807
+ 3330 3808
+ 3330 3809
+ 3328 3782
= 1 3811
= 3811 1
+ 3335 3806
+ 3344 3344
+ 3342 3815
+ 3342 3816
* 379 952
* 127 3818
+ 3819 3787
+ 3817 3820
= 3821 1
+ 3334 3806
+ 3330 3823
+ 3816 3820
+ 3342 3825
= 3826 3352
= 3825 1
+ 3333 3806
+ 3330 3829
+ 3815 3820
+ 3342 3831
= 3832 3352
+ 3815 1
+ 3344 3381
= 3834 3835
+ 3398 5
+ 3837 1
= 3838 3677
all 3839
spec 23 3332 3269
spec 3840 3332 3841
spec 3836 3806 3842
refl 3830
law 3844
subst 3833 3829 3808 3843 3845
+ 3816 1
+ 3342 3834
= 3847 3848
spec 3359 3333 3360
spec 3849 3806 3850
subst 3828 3830 3809 3846 3851
refl 3824
law 3853
subst 3827 3823 3809 3852 3854
+ 3817 1
+ 3342 3847
= 3856 3857
spec 3359 3334 3360
spec 3858 3806 3859
subst 3822 3824 3810 3855 3860
+ 3335 3764
+ 3817 3782
= 3863 3856
= 3782 1
* 3488 961
* 3490 952
= 3867 1
+ 3157 3805
+ 3787 1
+ 1 3787
= 3870 3871
spec 15 3157 3269
spec 3872 3805 3873
* 3331 961
+ 3157 3875
* 3343 952
+ 3787 3877
= 3878 3870
spec 3558 961 3559
refl 3876
law 3881
subst 3879 3875 3805 3880 3882
spec 3574 961 3580
subst 3868 3876 3869 3883 3884
subst 3868 3869 3806 3874 3885
* 1 952
= 3782 3887
refl 3764
law 3889
subst 3888 1602 3488 3652 3890
subst 3865 3866 3806 3886 3891
refl 3862
law 3893
subst 3864 3764 3806 3892 3894
+ 1 3782
= 3811 3896
refl 3766
law 3898
subst 3897 3327 3335 3762 3899
subst 3813 3862 3814 3895 3900
subst 3813 3814 3810 3861 3901
subst 3812 3766 3810 3902 3899
+ 5 961
+ 5 3904
* 3488 3905
+ 17 952
+ 17 3907
* 3490 3908
= 3909 1
+ 3330 3157
+ 3330 3911
+ 3332 3805
+ 3332 3913
+ 3912 3914
+ 3342 3787
+ 3342 3916
+ 3344 3819
+ 3344 3918
+ 3917 3919
= 3920 1
+ 3911 3914
+ 3330 3922
+ 3916 3919
+ 3342 3924
= 3925 3352
= 3924 1
+ 3157 3914
+ 3330 3928
+ 3787 3919
+ 3342 3930
= 3931 3352
= 3930 1
+ 3157 3913
+ 3332 3934
+ 3787 3918
+ 3344 3936
= 3937 3381
= 3936 1
+ 3332 3869
+ 3787 3819
+ 3344 3941
= 3942 3381
refl 3940
law 3944
subst 3943 3869 3806 3874 3945
+ 3787 3381
+ 3344 3870
= 3947 3948
* 379 1764
+ 3950 8
+ 3950 1
+ 5 3952
= 3951 3953
all 3954
spec 34 3157 3269
spec 3955 3332 3956
spec 3949 3805 3957
subst 3939 3940 3807 3946 3958
refl 3935
law 3960
subst 3938 3934 3807 3959 3961
spec 3949 3913 3957
subst 3933 3935 3808 3962 3963
refl 3929
law 3965
subst 3932 3928 3808 3964 3966
+ 3916 1
+ 3342 3870
= 3968 3969
spec 3359 3157 3360
spec 3970 3914 3971
subst 3927 3929 3809 3967 3972
refl 3923
law 3974
subst 3926 3922 3809 3973 3975
+ 3917 1
+ 3342 3968
= 3977 3978
spec 3359 3911 3360
spec 3979 3914 3980
subst 3921 3923 3810 3976 3981
* 112 3905
* 3331 3905
+ 3983 3984
* 127 3908
* 3343 3908
+ 3986 3987
= 3988 1
+ 3912 3984
+ 3917 3987
= 3991 3977
= 3987 1
* 3331 3904
+ 3493 3994
* 3343 3907
+ 3495 3996
= 3997 1
+ 3332 3994
+ 3344 3996
= 4000 3381
= 3996 1
+ 3493 3875
+ 3495 3877
= 4004 1
+ 3332 3875
+ 3344 3877
= 4007 3381
refl 4006
law 4009
subst 4008 3875 3805 3880 4010
+ 1 3877
= 4004 4012
refl 4003
law 4014
subst 4013 3493 3332 3562 4015
subst 4005 4006 3913 4011 4016
* 3343 25
+ 3495 3556
= 4018 4019
* 3397 8
* 3397 5
* 3397 1
+ 4022 4023
= 4021 4024
all 4025
spec 74 3331 3269
spec 4026 5 4027
spec 4020 961 4028
subst 4002 4003 3913 4017 4029
refl 3999
law 4031
subst 4001 3994 3913 4030 4032
+ 1 3996
= 3997 4034
refl 3995
law 4036
subst 4035 3493 3332 3562 4037
subst 3998 3999 3914 4033 4038
spec 4020 3904 4028
subst 3993 3995 3914 4039 4040
refl 3990
law 4042
subst 3992 3984 3914 4041 4043
+ 1 3987
= 3988 4045
= 3986 1
* 112 3904
+ 148 4048
* 127 3907
+ 146 4050
= 4051 1
+ 3330 4048
+ 3342 4050
= 4054 3352
= 4050 1
+ 148 3157
+ 146 3787
= 4058 3871
refl 4057
law 4060
subst 4059 148 3330 3525 4061
* 127 25
+ 146 3508
= 4063 4064
* 379 8
+ 3533 3549
= 4066 4067
all 4068
spec 74 112 3269
spec 4069 5 4070
spec 4065 961 4071
subst 4056 4057 3911 4062 4072
refl 4053
law 4074
subst 4055 4048 3911 4073 4075
+ 1 4050
= 4051 4077
refl 4049
law 4079
subst 4078 148 3330 3525 4080
subst 4052 4053 3912 4076 4081
spec 4065 3904 4071
subst 4047 4049 3912 4082 4083
refl 3985
law 4085
subst 4046 3983 3912 4084 4086
subst 3989 3990 3915 4044 4087
spec 3574 3905 3580
subst 3910 3985 3915 4088 4089
subst 3910 3915 3810 3982 4090
* 3488 3799
* 3490 3801
= 4093 3572
= 3801 1
+ 5 5
+ 4096 961
+ 17 17
+ 4098 1
+ 17 25
= 4099 4100
+ 112 8
= 159 4102
all 4103
spec 23 5 3269
spec 4104 5 4105
spec 4101 961 4106
+ 1 952
= 3801 4108
= 1443 1
* 3340 5
* 3340 17
= 4112 1
+ 734 734
+ 937 937
= 4115 1
+ 5 734
+ 17 937
= 4118 25
spec 56 5 3269
refl 4117
law 4121
subst 4119 734 5 4120 4122
+ 1 937
= 4115 4124
refl 4114
law 4126
subst 4125 734 5 4120 4127
subst 4116 4117 4096 4123 4128
spec 3745 5 3746
subst 4113 4114 4096 4129 4130
= 1443 3583
refl 1123
law 4133
subst 4132 732 3340 3481 4134
subst 4110 4111 4096 4131 4135
refl 3799
law 4137
subst 4109 1123 4096 4136 4138
subst 4095 4097 3905 4107 4139
refl 4092
law 4141
subst 4094 3799 3905 4140 4142
* 1 3801
= 3802 4144
refl 3800
law 4146
subst 4145 1602 3488 3652 4147
subst 3803 4092 3906 4143 4148
subst 3803 3906 3810 4091 4149
subst 3803 3810 3766 3903 4150
* 3307 1
= 4152 3802
= 1 3796
= 1 3801
+ 2129 1
= 4156 732
imp 4157 89
all 4158
imp 4159 89
imp 4160 1985
= 733 952
imp 4162 89
all 4163
imp 4164 89
= 2913 1756
v n19
= 169 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 1570
all 4172
all 4173
v n17
s 4175
* 4176 5
s 4177
= 1727 4178
imp 4179 89
all 4180
imp 4181 89
* 1 4178
+ 4183 379
= 17 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4182 4189
imp 4190 89
imp 4191 89
imp 4174 4192
imp 4193 89
imp 4194 89
imp 748 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 2945 2057
imp 4204 89
imp 4205 89
imp 4203 4206
imp 4207 89
imp 4208 89
imp 4166 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4165 4223
imp 4224 89
imp 4161 4225
imp 4226 89
= 733 1764
imp 4228 89
all 4229
imp 4230 89
+ 1765 1
= 4232 732
imp 4233 89
all 4234
imp 4235 89
imp 4236 191
= 2913 1719
v n20
= 169 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 1570
all 4244
all 4245
s 3186
* 4247 5
s 4248
= 1727 4249
imp 4250 89
all 4251
imp 4252 89
* 1 4249
+ 4254 379
= 17 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4253 4260
imp 4261 89
imp 4262 89
imp 4246 4263
imp 4264 89
imp 4265 89
imp 748 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 2948
imp 4275 89
imp 4276 89
imp 4238 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4231 4291
imp 4292 89
imp 4237 4293
imp 4294 89
+ 1121 952
= 4296 3796
imp 4295 4297
imp 4231 4298
spec 2974 961 3269
spec 4299 5 4300
mp 4165 4301 3269
mp 4227 4302 3269
subst 4155 3799 3794 4303 4138
refl 3794
law 4305
subst 4154 3794 3799 4304 4306
subst 4153 3799 3794 4307 4147
subst 3798 3800 3766 4151 4308
* 127 3794
* 112 4310
* 112 3794
+ 4311 4312
= 1 3797
* 3488 3794
* 3490 3796
= 4316 1
+ 4312 4311
* 127 3796
+ 4319 1
+ 1 4319
= 4320 4321
spec 15 4312 3269
spec 4322 4311 4323
* 3331 3794
+ 4312 4325
* 3343 3796
+ 4319 4327
= 4328 4320
spec 3558 3794 3559
refl 4326
law 4331
subst 4329 4325 4311 4330 4332
spec 3574 3794 3580
subst 4317 4326 4318 4333 4334
subst 4317 4318 4313 4324 4335
* 1 3796
= 3797 4337
refl 3795
law 4339
subst 4338 1602 3488 3652 4340
subst 3798 4315 4313 4336 4341
subst 4314 3795 4313 4342 4340
* 3806 961
* 3820 952
= 4345 1
* 3805 961
* 3157 961
+ 4347 4348
* 3819 952
* 3787 952
+ 4350 4351
= 4352 1
+ 4311 4348
* 379 3796
* 127 4355
+ 4356 4351
+ 4356 1
= 4357 4358
* 3787 1
* 952 1
* 127 4361
= 4360 4362
spec 3537 961 3538
spec 4363 961 4364
refl 4354
law 4366
subst 4359 4348 4312 4365 4367
+ 1 4351
= 4352 4369
= 4350 1
* 3804 961
* 112 4372
* 3818 952
* 127 4374
= 4375 3508
* 3818 1
* 379 4361
= 4377 4378
* 527 5
* 4380 1
* 527 59
= 4381 4382
all 4383
spec 86 127 3269
spec 4384 961 4385
spec 4379 961 4386
refl 4373
law 4388
subst 4376 4372 4310 4387 4389
* 3819 1
* 127 4377
= 4391 4392
spec 3537 3804 3538
spec 4393 961 4394
subst 4371 4373 4311 4390 4395
refl 4349
law 4397
subst 4370 4347 4311 4396 4398
subst 4353 4354 4313 4368 4399
* 3820 1
+ 4391 4360
= 4401 4402
* 527 1764
* 379 4404
+ 4405 5
* 4406 1
* 4405 1
+ 4408 59
= 4407 4409
all 4410
spec 80 3805 3269
spec 4411 3157 4412
spec 4403 961 4413
subst 4346 4349 4313 4400 4414
= 3792 3887
= 3788 1
* 3586 3157
* 3588 3787
= 4419 1
* 51 3157
* 127 3157
+ 4421 4422
* 51 3787
* 379 3787
+ 4424 4425
= 4426 1
+ 3157 4422
+ 3787 4425
= 4429 3870
= 4425 1
* 3591 961
* 3593 952
= 4433 3887
refl 4432
law 4435
subst 4434 3591 3331 3599 4436
= 1 4433
* 3593 1
* 379 3508
= 4439 4440
spec 4384 112 4385
spec 4441 961 4442
subst 4438 4432 4422 4443 4436
subst 4431 4432 3875 4437 4444
subst 4431 3875 3805 3880 4445
refl 4428
law 4447
subst 4430 4422 3805 4446 4448
+ 1 4425
= 4426 4450
spec 56 3157 3269
refl 4423
law 4453
subst 4451 4421 3157 4452 4454
subst 4427 4428 3869 4449 4455
spec 3612 3157 3619
subst 4420 4423 3869 4456 4457
subst 4420 3869 3806 3874 4458
* 1 3787
= 3788 4460
refl 3785
law 4462
subst 4461 576 3586 3648 4463
subst 4417 4418 3806 4459 4464
refl 3791
law 4466
subst 4416 3785 3806 4465 4467
subst 3793 4344 4313 4415 4468
subst 3793 4313 3795 4343 4469
subst 3793 3795 3766 4309 4470
s 3787
* 4472 527
s 4473
= 680 4474
imp 4475 89
all 4476
imp 4477 89
* 1 4474
+ 4479 112
= 534 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 4478 4485
imp 4486 89
= 3870 961
imp 4488 89
all 4489
imp 4490 89
= 169 1866
imp 4492 89
all 4493
imp 4494 89
* 5 1719
s 4496
+ 4497 1
= 4498 758
imp 4499 89
all 4500
imp 4501 89
+ 763 4496
= 127 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 4502 4508
imp 4509 89
imp 340 4510
imp 4495 4511
all 4512
all 4513
* 527 1332
s 4515
+ 4516 1
s 1704
* 4518 5
s 4519
= 4517 4520
imp 4521 89
all 4522
imp 4523 89
* 1 4520
+ 4525 4515
= 17 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 4524 4531
imp 4532 89
imp 4533 89
imp 4514 4534
imp 4535 89
imp 4536 89
imp 748 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
= 169 2000
imp 4546 89
all 4547
imp 4548 89
* 5 3194
s 4550
+ 4551 1
= 4552 758
imp 4553 89
all 4554
imp 4555 89
+ 763 4550
= 127 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4556 4562
imp 4563 89
imp 340 4564
imp 4549 4565
all 4566
all 4567
* 534 1756
s 4569
+ 4570 1
s 1901
* 4572 5
s 4573
= 4571 4574
imp 4575 89
all 4576
imp 4577 89
* 1 4574
+ 4579 4569
= 17 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
imp 4578 4585
imp 4586 89
imp 4587 89
imp 4568 4588
imp 4589 89
imp 4590 89
imp 748 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
= 3952 952
imp 4600 89
all 4601
imp 4602 89
s 3950
* 4604 534
s 4605
= 7 4606
imp 4607 89
all 4608
imp 4609 89
* 1 4606
+ 4611 5
= 705 4612
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 4610 4617
imp 4618 89
+ 1121 3788
= 4620 3792
imp 4619 4621
imp 4603 4622
imp 4599 4623
* 5 4175
s 4625
+ 4626 1
= 4627 758
imp 4628 89
all 4629
imp 4630 89
+ 763 4625
= 127 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 4631 4637
imp 4638 89
imp 340 4639
imp 2133 4640
all 4641
all 4642
imp 4643 2153
imp 4644 89
imp 4645 89
imp 748 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
= 25 1764
imp 4655 89
all 4656
imp 4657 89
+ 1121 1800
* 1800 1764
= 4659 4660
imp 1486 4661
imp 4658 4662
imp 4654 4663
all 4664
* 5 3186
s 4666
+ 4667 1
= 4668 758
imp 4669 89
all 4670
imp 4671 89
+ 763 4666
= 127 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 4672 4678
imp 4679 89
imp 340 4680
imp 859 4681
all 4682
all 4683
imp 4684 1364
imp 4685 89
imp 4686 89
imp 748 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
= 25 1332
imp 4696 89
all 4697
imp 4698 89
* 168 972
s 4700
= 7 4701
imp 4702 89
all 4703
imp 4704 89
* 1 4701
+ 4706 5
= 961 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4705 4712
imp 4713 89
* 69 1332
= 1387 4715
imp 4714 4716
imp 4699 4717
imp 4695 4718
all 4719
all 4720
= 577 1756
imp 4722 89
all 4723
imp 4724 89
* 576 1764
s 4726
= 680 4727
imp 4728 89
all 4729
imp 4730 89
* 1 4727
+ 4732 112
= 1332 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4731 4738
imp 4739 89
* 576 961
s 4741
= 169 4742
imp 4743 89
all 4744
imp 4745 89
* 1 4742
+ 4747 17
= 952 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4746 4753
imp 4754 89
* 828 961
s 4756
= 7 4757
imp 4758 89
all 4759
imp 4760 89
* 1 4757
+ 4762 5
= 952 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4761 4768
imp 4769 89
imp 4770 998
imp 4755 4771
imp 4740 4772
imp 4725 4773
all 4774
all 4775
all 4776
all 4777
= 680 1719
imp 4779 89
all 4780
imp 4781 89
* 1719 127
+ 4783 112
s 4784
+ 4785 1
= 4786 1756
imp 4787 89
all 4788
imp 4789 89
= 169 4727
imp 4791 89
all 4792
imp 4793 89
+ 4732 17
= 1332 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4794 4800
imp 4801 89
* 4785 1764
s 4803
= 7 4804
imp 4805 89
all 4806
imp 4807 89
* 1 4804
+ 4809 5
= 1332 4810
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 4808 4815
imp 4816 89
imp 4817 998
imp 4802 4818
imp 4790 4819
imp 4782 4820
all 4821
all 4822
all 4823
all 4824
* 51 527
s 4826
= 231 4827
imp 4828 89
all 4829
imp 4830 89
* 1 4827
+ 4832 0
= 534 4833
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 4831 4838
imp 4839 89
* 51 705
s 4841
= 231 4842
imp 4843 89
all 4844
imp 4845 89
* 1 4842
+ 4847 0
= 972 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4846 4853
imp 4854 89
* 51 972
s 4856
= 231 4857
imp 4858 89
all 4859
imp 4860 89
* 1 4857
+ 4862 0
= 961 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 4861 4868
imp 4869 89
= 705 1174
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 1173 4875
imp 4876 89
= 680 3194
imp 4878 89
all 4879
imp 4880 89
* 3194 127
+ 4882 112
s 4883
+ 4884 1
= 4885 1719
imp 4886 89
all 4887
imp 4888 89
* 576 1332
s 4890
= 169 4891
imp 4892 89
all 4893
imp 4894 89
* 1 4891
+ 4896 17
= 1756 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4895 4902
imp 4903 89
* 4884 1332
s 4905
= 7 4906
imp 4907 89
all 4908
imp 4909 89
* 1 4906
+ 4911 5
= 1756 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4910 4917
imp 4918 89
imp 4919 998
imp 4904 4920
imp 4889 4921
imp 4881 4922
all 4923
all 4924
all 4925
all 4926
= 577 1719
imp 4928 89
all 4929
imp 4930 89
= 680 4891
imp 4932 89
all 4933
imp 4934 89
+ 4896 112
= 1756 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4935 4941
imp 4942 89
= 1764 1255
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 1253 4948
imp 4949 89
= 1764 1270
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 1268 4955
imp 4956 89
imp 4957 998
imp 4950 4958
imp 4943 4959
imp 4931 4960
all 4961
all 4962
all 4963
all 4964
* 5 4167
s 4966
+ 4967 1
= 4968 758
imp 4969 89
all 4970
imp 4971 89
+ 763 4966
= 127 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4972 4978
imp 4979 89
imp 340 4980
imp 859 4981
all 4982
all 4983
imp 4984 1364
imp 4985 89
imp 4986 89
imp 748 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
= 25 1756
imp 4996 89
all 4997
imp 4998 89
= 952 658
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 656 5004
imp 5005 89
* 69 1756
= 1387 5007
imp 5006 5008
imp 4999 5009
imp 4995 5010
all 5011
all 5012
all 5013
imp 4965 5014
imp 4927 5015
imp 4877 5016
imp 4870 5017
imp 4231 5018
= 733 1332
imp 5020 89
all 5021
imp 5022 89
* 51 961
s 5024
= 231 5025
imp 5026 89
all 5027
imp 5028 89
* 1 5025
+ 5030 0
= 952 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5029 5036
imp 5037 89
= 680 4175
imp 5039 89
all 5040
imp 5041 89
* 4175 127
+ 5043 112
s 5044
+ 5045 1
= 5046 3194
imp 5047 89
all 5048
imp 5049 89
* 576 1756
s 5051
= 169 5052
imp 5053 89
all 5054
imp 5055 89
* 1 5052
+ 5057 17
= 1719 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5056 5063
imp 5064 89
* 5045 1756
s 5066
= 7 5067
imp 5068 89
all 5069
imp 5070 89
* 1 5067
+ 5072 5
= 1719 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5071 5078
imp 5079 89
imp 5080 998
imp 5065 5081
imp 5050 5082
imp 5042 5083
all 5084
all 5085
all 5086
all 5087
= 577 3194
imp 5089 89
all 5090
imp 5091 89
= 680 5052
imp 5093 89
all 5094
imp 5095 89
+ 5057 112
= 1719 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 5096 5102
imp 5103 89
imp 5104 1279
imp 5092 5105
all 5106
all 5107
all 5108
all 5109
* 5 4239
s 5111
+ 5112 1
= 5113 758
imp 5114 89
all 5115
imp 5116 89
+ 763 5111
= 127 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5117 5123
imp 5124 89
imp 340 5125
imp 859 5126
all 5127
all 5128
imp 5129 1364
imp 5130 89
imp 5131 89
imp 748 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
= 25 1719
imp 5141 89
all 5142
imp 5143 89
* 69 1719
= 1387 5145
imp 1386 5146
imp 5144 5147
imp 5140 5148
all 5149
all 5150
all 5151
imp 5110 5152
imp 5088 5153
imp 1181 5154
imp 5038 5155
imp 5023 5156
all 5157
= 733 1756
imp 5159 89
all 5160
imp 5161 89
= 1764 1162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 1160 5167
imp 5168 89
= 680 3186
imp 5170 89
all 5171
imp 5172 89
* 3186 127
+ 5174 112
s 5175
+ 5176 1
= 5177 4175
imp 5178 89
all 5179
imp 5180 89
= 3194 1201
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 1199 5186
imp 5187 89
* 5176 534
s 5189
= 7 5190
imp 5191 89
all 5192
imp 5193 89
* 1 5190
+ 5195 5
= 3194 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5194 5201
imp 5202 89
imp 5203 998
imp 5188 5204
imp 5181 5205
imp 5173 5206
all 5207
all 5208
all 5209
all 5210
= 577 4175
imp 5212 89
all 5213
imp 5214 89
= 3194 1240
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 1239 5220
imp 5221 89
imp 5222 1279
imp 5215 5223
all 5224
all 5225
all 5226
all 5227
v n21
* 5 5229
s 5230
+ 5231 1
= 5232 758
imp 5233 89
all 5234
imp 5235 89
+ 763 5230
= 127 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5236 5242
imp 5243 89
imp 340 5244
imp 859 5245
all 5246
all 5247
imp 5248 1364
imp 5249 89
imp 5250 89
imp 748 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
= 25 3194
imp 5260 89
all 5261
imp 5262 89
* 69 3194
= 1387 5264
imp 1386 5265
imp 5263 5266
imp 5259 5267
all 5268
all 5269
all 5270
imp 5228 5271
imp 5211 5272
imp 1181 5273
imp 5169 5274
imp 5162 5275
all 5276
all 5277
= 733 1719
imp 5279 89
all 5280
imp 5281 89
= 680 4167
imp 5283 89
all 5284
imp 5285 89
* 4167 127
+ 5287 112
s 5288
+ 5289 1
= 5290 3186
imp 5291 89
all 5292
imp 5293 89
* 5289 534
s 5295
= 7 5296
imp 5297 89
all 5298
imp 5299 89
* 1 5296
+ 5301 5
= 705 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5300 5307
imp 5308 89
imp 5309 998
imp 1208 5310
imp 5294 5311
imp 5286 5312
all 5313
all 5314
all 5315
all 5316
= 577 3186
imp 5318 89
all 5319
imp 5320 89
imp 5321 1280
all 5322
all 5323
all 5324
all 5325
v n22
* 5 5327
s 5328
+ 5329 1
= 5330 758
imp 5331 89
all 5332
imp 5333 89
+ 763 5328
= 127 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5334 5340
imp 5341 89
imp 340 5342
imp 859 5343
all 5344
all 5345
imp 5346 1364
imp 5347 89
imp 5348 89
imp 748 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
= 25 4175
imp 5358 89
all 5359
imp 5360 89
* 69 4175
= 1387 5362
imp 1386 5363
imp 5361 5364
imp 5357 5365
all 5366
all 5367
all 5368
imp 5326 5369
imp 5317 5370
imp 1181 5371
imp 1169 5372
imp 5282 5373
all 5374
all 5375
all 5376
= 733 3194
imp 5378 89
all 5379
imp 5380 89
= 680 4239
imp 5382 89
all 5383
imp 5384 89
* 4239 127
+ 5386 112
s 5387
+ 5388 1
= 5389 972
imp 5390 89
all 5391
imp 5392 89
* 5388 534
s 5394
= 7 5395
imp 5396 89
all 5397
imp 5398 89
* 1 5395
+ 5400 5
= 705 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 5399 5406
imp 5407 89
imp 5408 998
imp 1208 5409
imp 5393 5410
imp 5385 5411
all 5412
all 5413
all 5414
all 5415
v n23
* 5 5417
s 5418
+ 5419 1
= 5420 758
imp 5421 89
all 5422
imp 5423 89
+ 763 5418
= 127 5425
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
imp 5424 5430
imp 5431 89
imp 340 5432
imp 859 5433
all 5434
all 5435
imp 5436 1364
imp 5437 89
imp 5438 89
imp 748 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
* 69 3186
= 1387 5448
imp 1386 5449
imp 1379 5450
imp 5447 5451
all 5452
all 5453
all 5454
imp 1285 5455
imp 5416 5456
imp 1181 5457
imp 1169 5458
imp 5381 5459
all 5460
all 5461
all 5462
all 5463
spec 1405 961 3269
spec 5464 972 5465
spec 5377 705 5466
spec 5278 534 5467
spec 5158 527 5468
spec 5019 379 5469
mp 4165 5470 3269
mp 4855 5471 3269
mp 4840 5472 3269
mp 4825 5473 3269
mp 4778 5474 3269
spec 4721 576 5475
spec 4665 3157 5476
spec 4624 17 5477
imp 2484 4511
all 5479
all 5480
+ 804 1
= 5482 2489
imp 5483 89
all 5484
imp 5485 89
+ 2494 527
= 17 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5486 5492
imp 5493 89
imp 5494 89
imp 5481 5495
imp 5496 89
imp 5497 89
imp 748 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 1897 4565
all 5507
all 5508
= 680 1903
imp 5510 89
all 5511
imp 5512 89
+ 1908 112
= 17 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5513 5519
imp 5520 89
imp 5521 89
imp 5509 5522
imp 5523 89
imp 5524 89
imp 748 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
* 112 1756
s 5534
+ 5535 1
= 5536 4574
imp 5537 89
all 5538
imp 5539 89
+ 4579 5534
= 17 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5540 5546
imp 5547 89
imp 5548 89
imp 4568 5549
imp 5550 89
imp 5551 89
imp 748 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5533 5560
imp 698 4640
all 5562
all 5563
imp 5564 1508
imp 5565 89
imp 5566 89
imp 748 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 808 4640
all 5576
all 5577
* 112 1719
s 5579
+ 5580 1
= 5581 830
imp 5582 89
all 5583
imp 5584 89
+ 835 5579
= 17 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 5585 5591
imp 5592 89
imp 5593 89
imp 5578 5594
imp 5595 89
imp 5596 89
imp 748 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5575 5605
all 5606
spec 1549 961 3269
spec 5607 127 5608
spec 5561 112 5609
mp 5506 5610 3269
mp 4545 5478 5611
mp 4491 5612 3269
mp 4487 5613 3269
subst 3790 3791 3766 4471 5614
+ 17 3806
+ 17 5616
= 1 3789
+ 4098 3806
+ 112 112
+ 5620 1
+ 112 113
= 5621 5622
+ 127 5
+ 5624 1
+ 127 8
= 5625 5626
all 5627
spec 23 17 3269
spec 5628 17 5629
spec 5623 3806 5630
+ 4098 3785
+ 5620 3788
= 5633 5621
refl 5632
law 5635
subst 5634 3785 3806 4465 5636
+ 1 3788
= 3789 5638
* 3340 112
= 5640 1
+ 1155 1155
= 5642 1
+ 112 1155
= 5644 113
spec 56 17 3269
refl 4118
law 5647
subst 5645 937 17 5646 5648
+ 1 1155
= 5642 5650
refl 4115
law 5652
subst 5651 937 17 5646 5653
subst 5643 4118 4098 5649 5654
spec 3745 17 3746
subst 5641 4115 4098 5655 5656
= 1124 906
refl 1443
law 5659
subst 5658 732 3340 3481 5660
subst 3326 4112 4098 5657 5661
refl 3786
law 5663
subst 5639 1443 4098 5662 5664
subst 3790 5632 5619 5637 5665
subst 3790 5619 5617 5631 5666
subst 5618 3786 5617 5667 5664
+ 4098 3764
+ 5620 3782
= 5670 5621
refl 5669
law 5672
subst 5671 3764 3806 3892 5673
= 3783 3896
refl 3765
law 5676
subst 5675 1443 4098 5662 5677
subst 3784 5669 5619 5674 5678
subst 3784 5619 5617 5631 5679
subst 3784 5617 3786 5668 5680
subst 3784 3786 3766 5615 5681
mp 3767 3781 5682
subst 3326 3327 3325 3763 5683
= 1 1124
subst 5685 1443 4098 5662 5660
* 17 3340
* 112 3340
= 5688 1
* 17 51
+ 5690 5690
* 112 51
+ 5692 5692
= 5693 1
+ 17 5690
+ 112 5692
= 5696 113
spec 53 17 3269
refl 5695
law 5699
subst 5697 5690 17 5698 5700
+ 1 5692
= 5693 5702
refl 5691
law 5704
subst 5703 5690 17 5698 5705
subst 5694 5695 4098 5701 5706
* 112 231
+ 5692 253
= 5708 5709
* 127 8
+ 3544 3508
= 5711 5712
all 5713
spec 74 17 3269
spec 5714 51 5715
spec 5710 51 5716
subst 5689 5691 4098 5707 5717
= 3323 253
* 17 732
refl 5720
law 5721
subst 5719 732 3340 3481 5722
subst 3324 5687 4098 5718 5723
subst 3324 4098 1443 5686 5724
subst 3324 1443 3325 5684 5725
subst 3322 732 193 3269 5726
mp 3305 3320 5727
mp 3303 3269 5728
intro 5729
gen 5730
mp 3279 3301 5731
intro 5732
dne 5733
intro 5734
intro 5735
intro 5736
intro 5737
intro 5738
intro 5739
intro 5740
intro 5741
intro 5742
gen 5743
gen 5744
gen 5745
gen 5746
gen 5747
gen 5748
gen 5749
gen 5750
gen 5751
gen 5752
mp 3265 3276 5753
intro 5754
= 17 193
imp 5756 89
all 5757
spec 352 5 3269
= 733 5
imp 5760 89
all 5761
imp 5762 89
imp 5763 244
imp 3287 5764
imp 108 244
imp 240 5766
all 5767
spec 125 51 3269
spec 5768 732 5769
spec 5765 5 5770
spec 102 51 3269
mp 3287 5771 5772
mp 2907 5773 3269
mp 240 5759 5774
+ 1123 17
* 17 17
= 5776 5777
+ 1443 112
= 5779 1
* 70 51
+ 5781 17
* 148 51
+ 5783 112
= 5784 1
+ 1 51
* 17 5786
= 253 1127
+ 5 51
= 1 5789
= 5789 1
= 1 112
refl 17
law 5793
subst 5792 17 193 3269 5794
= 1 6
= 6 1
spec 15 1 3269
spec 14 51 5798
+ 1 0
s 5800
+ 5 0
s 5802
= 5803 193
add0 1
law 5805
refl 5801
law 5807
subst 5804 5800 1 5806 5808
addS 1 0
law 5810
subst 5791 5801 193 5809 5811
refl 5786
law 5813
subst 5790 5786 193 5812 5814
subst 5797 5786 231 5799 5815
refl 193
law 5817
subst 5796 193 231 5816 5818
subst 5791 231 193 5819 5799
subst 5791 193 17 5795 5820
subst 5790 5786 17 5821 5814
refl 5777
law 5823
subst 5788 17 5786 5822 5824
+ 3583 17
* 112 5789
= 1 5827
= 5827 1
* 17 231
* 112 3613
= 5831 1
+ 17 3583
+ 1 112
= 113 5834
spec 15 17 3269
spec 5835 3583 5836
+ 5690 70
+ 5692 148
= 5839 1
+ 17 70
+ 112 148
= 5842 113
= 253 906
spec 66 17 3269
spec 5844 1 5845
refl 5841
law 5847
subst 5843 70 3583 5846 5848
+ 1 148
= 5839 5850
refl 5838
law 5852
subst 5851 5690 17 5698 5853
subst 5840 5841 5833 5849 5854
spec 5710 1 5716
subst 5832 5838 5833 5855 5856
subst 5832 5833 5826 5837 5857
= 5827 253
refl 5787
law 5860
subst 5859 5786 231 5799 5861
subst 5829 5830 5826 5858 5862
subst 5828 5787 5826 5863 5861
= 5784 5834
= 5783 1
* 3583 51
spec 53 3583 3269
= 5783 52
refl 5781
law 5870
subst 5869 70 3583 5846 5871
subst 5866 5867 3583 5868 5872
refl 5782
law 5874
subst 5865 5781 3583 5873 5875
subst 5785 5826 5787 5864 5876
subst 5785 5787 5777 5825 5877
= 5834 5784
= 1 1443
* 5 732
= 5720 1
= 148 1
= 1 5783
subst 5884 5781 3583 5873 5871
subst 5883 3583 5781 5885 5846
imp 508 237
= 113 51
imp 5888 89
all 5889
imp 5890 89
imp 5891 191
imp 5892 89
imp 5887 5893
imp 5894 89
= 680 732
imp 5896 89
all 5897
imp 5898 89
imp 5899 1985
= 733 112
imp 5901 89
all 5902
imp 5903 89
= 2913 527
imp 1893 4206
imp 5906 89
imp 5907 89
imp 5905 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5904 5922
imp 5923 89
imp 5900 5924
imp 5925 89
= 680 51
imp 5927 89
all 5928
imp 5929 89
imp 5930 2692
= 2830 527
imp 2864 2699
imp 5933 89
imp 5934 89
imp 1893 5935
imp 5936 89
imp 5937 89
imp 5932 5938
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
imp 508 5952
imp 5953 89
imp 5931 5954
imp 5955 89
= 577 51
imp 5957 89
all 5958
imp 5959 89
= 112 0
imp 5960 5961
= 2830 534
* 59 534
= 5964 17
imp 5965 89
imp 1826 5966
imp 5967 89
imp 5968 89
imp 2864 5969
imp 5970 89
imp 5971 89
imp 2027 5972
imp 5973 89
imp 5974 89
imp 5963 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 374 5989
imp 5990 89
imp 5962 5991
imp 5992 89
= 577 732
imp 5994 89
all 5995
imp 5996 89
imp 5997 2692
= 733 127
imp 5999 89
all 6000
imp 6001 89
= 2913 534
imp 2945 2699
imp 6004 89
imp 6005 89
imp 2027 6006
imp 6007 89
imp 6008 89
imp 6003 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6002 6023
imp 6024 89
imp 5998 6025
imp 6026 89
imp 374 505
= 128 51
imp 6029 89
all 6030
imp 6031 89
imp 6032 191
imp 6033 89
imp 6028 6034
imp 6035 89
= 5720 253
imp 6036 6037
imp 6027 6038
imp 5993 6039
= 1727 51
imp 6041 89
all 6042
imp 6043 89
imp 6044 1710
= 231 379
imp 6046 89
all 6047
imp 6048 89
= 2830 705
imp 2864 1832
imp 6051 89
imp 6052 89
imp 2256 6053
imp 6054 89
imp 6055 89
imp 6050 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6049 6070
imp 6071 89
imp 6045 6072
imp 6073 89
= 1727 732
imp 6075 89
all 6076
imp 6077 89
imp 6078 1985
= 733 379
imp 6080 89
all 6081
imp 6082 89
= 2913 705
imp 2256 4206
imp 6085 89
imp 6086 89
imp 6084 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6083 6101
imp 6102 89
imp 6079 6103
imp 6104 89
imp 6049 371
= 2750 51
imp 6107 89
all 6108
imp 6109 89
imp 6110 191
imp 6111 89
imp 6106 6112
imp 6113 89
= 5881 3508
imp 6114 6115
imp 6105 6116
imp 6074 6117
all 6118
= 5482 51
imp 6120 89
all 6121
imp 6122 89
imp 6123 2692
= 2830 972
= 1727 1767
imp 6126 89
all 6127
imp 6128 89
+ 1772 379
= 17 6130
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
imp 6129 6135
imp 6136 89
imp 6137 89
imp 1763 6138
imp 6139 89
imp 6140 89
imp 748 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 5935
imp 6150 89
imp 6151 89
imp 6125 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 1442 6166
imp 6167 89
imp 6124 6168
imp 6169 89
= 5482 732
imp 6171 89
all 6172
imp 6173 89
imp 6174 1985
= 2913 972
imp 6149 4206
imp 6177 89
imp 6178 89
imp 6176 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 1154 6193
imp 6194 89
imp 6175 6195
imp 6196 89
imp 1442 6046
= 1712 51
imp 6199 89
all 6200
imp 6201 89
imp 6202 191
imp 6203 89
imp 6198 6204
imp 6205 89
= 5881 70
imp 6206 6207
imp 6197 6208
imp 6170 6209
all 6210
all 6211
= 1705 127
imp 6213 89
all 6214
imp 6215 89
imp 6216 2692
= 128 534
imp 6218 89
all 6219
imp 6220 89
= 2221 961
imp 1755 2702
imp 6223 89
imp 6224 89
imp 6222 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6221 6239
imp 6240 89
imp 6217 6241
imp 6242 89
= 1705 576
imp 6244 89
all 6245
imp 6246 89
imp 6247 1985
= 577 534
imp 6249 89
all 6250
imp 6251 89
= 2314 961
imp 1755 2727
imp 6254 89
imp 6255 89
imp 6253 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6252 6270
imp 6271 89
imp 6248 6272
imp 6273 89
= 113 527
imp 6221 6275
+ 534 1
= 6277 127
imp 6278 89
all 6279
imp 6280 89
imp 6281 191
imp 6282 89
imp 6276 6283
imp 6284 89
imp 6285 2760
imp 6274 6286
imp 6243 6287
all 6288
all 6289
all 6290
spec 2767 17 3269
spec 6291 51 6292
spec 6212 17 6293
spec 6119 5 6294
spec 6040 1 6295
spec 2888 17 3269
mp 5956 6296 6297
mp 5926 6298 3269
imp 505 6036
= 25 379
imp 6301 89
all 6302
imp 6303 89
imp 6304 375
= 2750 17
imp 6306 89
all 6307
imp 6308 89
imp 6309 191
imp 6310 89
imp 6305 6311
imp 6312 89
imp 375 6313
all 6314
spec 2902 17 3269
spec 6315 51 6316
spec 6300 1 6317
= 3613 1
subst 6319 193 17 5795 5819
mp 237 6318 6320
mp 5895 6299 6321
subst 5882 70 5781 5886 6322
= 1 5720
* 5 3340
= 5687 1
* 5 51
+ 6327 6327
= 5691 1
+ 5 6327
= 5695 25
spec 53 5 3269
refl 6330
law 6333
subst 6331 6327 5 6332 6334
+ 1 5690
= 5691 6336
refl 6328
law 6338
subst 6337 6327 5 6332 6339
subst 6329 6330 4096 6335 6340
= 5830 5838
* 112 8
+ 148 253
= 6343 6344
all 6345
spec 74 5 3269
spec 6346 51 6347
spec 6342 51 6348
subst 6326 6328 4096 6341 6349
= 5720 70
refl 5881
law 6352
subst 6351 732 3340 3481 6353
subst 5882 6325 4096 6350 6354
subst 6324 5881 4096 6355 6353
subst 4110 4096 5881 6356 4136
subst 4110 5881 5781 6323 6357
subst 5880 1123 5781 6358 4134
subst 5879 5781 1123 6359 5875
subst 5780 5782 5777 5878 6360
mp 5778 3269 6361
intro 6362
gen 6363
mp 5758 5775 6364
intro 6365
dne 6366
intro 6367
intro 6368
gen 6369
gen 6370
mp 2975 5755 6371
intro 6372
imp 1990 387
imp 132 191
imp 6375 89
imp 6374 6376
imp 6377 89
imp 6378 89
all 6379
imp 6313 89
all 6381
imp 6382 89
spec 2898 17 3269
spec 6383 5 6384
= 18 112
imp 1990 6386
imp 132 1985
imp 6388 89
imp 6387 6389
imp 6390 89
= 25 18
= 13 42
= 5 17
imp 6393 6394
spec 46 1 3269
spec 45 5 6396
spec 6395 17 6397
= 135 1
+ 112 17
= 1 6400
refl 18
law 6402
subst 6401 18 112 3269 6403
mp 6374 3269 3269
intro 6405
intro 6406
mp 6377 3269 6407
intro 6408
dne 6409
spec 1988 5 3269
mp 6386 6411 3269
intro 6412
mp 1990 6410 6413
subst 6399 112 18 6404 6414
mp 6392 6398 6415
subst 2758 1 5 6416 3269
mp 6391 3269 6417
intro 6418
gen 6419
mp 6380 6385 6420
intro 6421
dne 6422
intro 6423
gen 6424
gen 6425
gen 6426
mp 2903 6373 6427
intro 6428
imp 287 279
spec 206 5 3269
spec 6430 1 6431
mp 200 6432 3269
imp 6380 89
spec 6379 1 3269
intro 3269
mp 2890 3269 6436
mp 117 3269 3269
intro 6438
dne 6439
intro 6440
mp 2891 6437 6441
intro 6442
mp 2894 6435 6443
intro 6444
mp 6434 3269 6445
intro 6446
gen 6447
mp 203 6433 6448
intro 6449
dne 6450
mp 2897 3269 6451
intro 6452
= 5800 5
imp 204 6454
imp 108 2570
imp 6456 89
imp 6455 6457
imp 6458 89
spec 2895 0 3269
= 5802 1
spec 214 1 3269
spec 213 5 6462
mp 204 6463 3269
mp 108 6464 3269
subst 6461 1 5 6465 5806
intro 6466
mp 6455 3269 6467
refl 0
law 6469
intro 6470
mp 6456 6468 6471
intro 6472
mp 6459 6460 6473
intro 6474
mp 2897 3269 6475
intro 6476
mp 200 6453 6477
intro 6478
dne 6479
gen 6480
gen 6481
mp 2899 6429 6482
intro 6483
s 6
+ 6485 1
= 6486 51
imp 6487 89
all 6488
imp 6489 89
= 193 0
imp 6490 6491
= 2830 576
imp 4495 1570
all 6494
all 6495
= 1727 4520
imp 6497 89
all 6498
imp 6499 89
+ 4525 379
= 17 6501
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 6500 6506
imp 6507 89
imp 6508 89
imp 6496 6509
imp 6510 89
imp 6511 89
imp 748 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
* 59 576
= 6521 17
imp 6522 89
imp 1826 6523
imp 6524 89
imp 6525 89
imp 2864 6526
imp 6527 89
imp 6528 89
imp 6520 6529
imp 6530 89
imp 6531 89
imp 6493 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 235 6546
imp 6547 89
imp 6492 6548
imp 6549 89
imp 2888 6550
all 6551
= 231 51
imp 6553 89
all 6554
imp 6555 89
imp 6556 2570
= 231 0
imp 6558 89
all 6559
imp 6560 89
= 2830 0
= 1727 735
imp 6563 89
all 6564
imp 6565 89
+ 740 379
= 17 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6566 6572
imp 6573 89
imp 6574 89
imp 1573 6575
imp 6576 89
imp 6577 89
imp 748 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 2864 2602
imp 6587 89
imp 6588 89
imp 6586 6589
imp 6590 89
imp 6591 89
imp 6562 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6561 6606
imp 6607 89
imp 6557 6608
imp 6609 89
ind 2888
imp 244 2570
imp 216 89
all 6613
imp 6614 89
= 2479 0
imp 6586 2605
imp 6617 89
imp 6618 89
imp 6616 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6615 6633
imp 6634 89
imp 6612 6635
imp 6636 89
imp 244 6637
spec 2628 0 3269
spec 6638 51 6639
spec 92 51 3269
mp 6556 6640 6641
mp 6610 6611 6642
+ 756 1
= 6644 51
imp 6645 89
all 6646
imp 6647 89
imp 6648 191
= 231 168
imp 6650 89
all 6651
imp 6652 89
= 2830 578
imp 4549 1570
all 6655
all 6656
= 1727 4574
imp 6658 89
all 6659
imp 6660 89
+ 4579 379
= 17 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6661 6667
imp 6668 89
imp 6669 89
imp 6657 6670
imp 6671 89
imp 6672 89
imp 748 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 2867
imp 6682 89
imp 6683 89
imp 6654 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6653 6698
imp 6699 89
imp 6649 6700
imp 6701 89
imp 752 2477
= 2 17
imp 6704 89
all 6705
imp 6706 89
= 2774 379
imp 2596 2802
imp 6709 89
imp 6710 89
imp 6708 6711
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
imp 6722 89
all 6723
imp 6724 89
imp 6707 6725
imp 6726 89
imp 6703 6727
imp 6728 89
imp 2835 191
= 2830 379
imp 2596 2867
imp 6732 89
imp 6733 89
imp 6731 6734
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
imp 240 6748
imp 6749 89
imp 6730 6750
imp 6751 89
imp 6648 6558
* 59 3586
= 6754 17
imp 6755 89
imp 1826 6756
imp 6757 89
imp 6758 89
imp 2864 6759
imp 6760 89
imp 6761 89
imp 6681 6762
imp 6763 89
imp 6764 89
imp 6654 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6653 6779
imp 6780 89
imp 6753 6781
imp 6782 89
imp 6752 6783
imp 6729 6784
= 680 0
imp 6786 89
all 6787
imp 6788 89
imp 6789 1985
= 2 112
imp 6791 89
all 6792
imp 6793 89
= 2774 527
imp 2799 2057
imp 6796 89
imp 6797 89
imp 1893 6798
imp 6799 89
imp 6800 89
imp 6795 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6794 6815
imp 6816 89
imp 6790 6817
imp 6818 89
imp 5930 191
imp 1893 2867
imp 6821 89
imp 6822 89
imp 5932 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 508 6837
imp 6838 89
imp 6820 6839
imp 6840 89
s 298
+ 6842 1
= 6843 51
imp 6844 89
all 6845
imp 6846 89
imp 6847 216
= 231 298
imp 6849 89
all 6850
imp 6851 89
= 2830 804
= 1727 2139
imp 6854 89
all 6855
imp 6856 89
+ 2144 379
= 17 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6857 6863
imp 6864 89
imp 6865 89
imp 2136 6866
imp 6867 89
imp 6868 89
imp 748 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 2864 2413
imp 6878 89
imp 6879 89
imp 6877 6880
imp 6881 89
imp 6882 89
imp 6853 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6852 6897
imp 6898 89
imp 6848 6899
imp 6900 89
imp 6841 6901
imp 6819 6902
all 6903
spec 2690 1 3269
spec 2689 0 6905
spec 6904 51 6906
spec 6785 1 6907
spec 2823 1 3269
mp 2823 6908 6909
mp 2888 6910 3269
subst 6702 231 193 5819 6911
intro 6912
gen 6913
mp 6552 6643 6914
mp 2889 6484 6915
intro 6916
spec 1634 1 3269
* 55 51
= 6919 1
+ 0 5
= 6921 5
+ 0 17
= 6923 17
= 6919 5
imp 6789 2477
imp 1893 2802
imp 6927 89
imp 6928 89
imp 6795 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6794 6943
imp 6944 89
imp 6926 6945
imp 6946 89
imp 6925 6947
imp 1673 6948
imp 1584 6949
imp 1698 6950
imp 6924 6951
= 2774 112
imp 1799 3145
imp 6954 89
imp 6955 89
imp 748 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
= 577 0
imp 6965 89
all 6966
imp 6967 89
imp 6968 2477
= 2 127
imp 6970 89
all 6971
imp 6972 89
= 2774 534
imp 2027 2802
imp 6975 89
imp 6976 89
imp 6974 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6973 6991
imp 6992 89
imp 6969 6993
imp 6994 89
imp 2540 6995
imp 1826 6996
imp 2799 6997
imp 6964 6998
imp 6953 6999
all 7000
+ 0 127
= 7002 127
= 680 2489
imp 7004 89
all 7005
imp 7006 89
+ 2494 112
= 17 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7007 7013
imp 7014 89
imp 7015 89
imp 2487 7016
imp 7017 89
imp 7018 89
imp 748 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
= 1727 0
imp 7028 89
all 7029
imp 7030 89
imp 7031 2477
= 2 379
imp 7033 89
all 7034
imp 7035 89
= 2774 705
imp 2256 2802
imp 7038 89
imp 7039 89
imp 7037 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7036 7054
imp 7055 89
imp 7032 7056
imp 7057 89
imp 2540 7058
imp 7027 7059
imp 2799 7060
imp 2514 7061
imp 7003 7062
all 7063
all 7064
= 5482 0
imp 7066 89
all 7067
imp 7068 89
imp 7069 2477
= 2 527
imp 7071 89
all 7072
imp 7073 89
= 2774 972
imp 6149 2802
imp 7076 89
imp 7077 89
imp 7075 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7074 7092
imp 7093 89
imp 7070 7094
imp 7095 89
imp 2540 7096
imp 1826 7097
imp 2799 7098
imp 2596 7099
imp 6708 7100
all 7101
all 7102
all 7103
= 1705 0
imp 7105 89
all 7106
imp 7107 89
imp 7108 1710
= 2 534
imp 7110 89
all 7111
imp 7112 89
= 2774 961
imp 2799 1832
imp 7115 89
imp 7116 89
imp 1755 7117
imp 7118 89
imp 7119 89
imp 7114 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7113 7134
imp 7135 89
imp 7109 7136
imp 7137 89
imp 1930 7138
imp 1826 7139
imp 2799 7140
imp 1893 7141
imp 6795 7142
all 7143
all 7144
all 7145
all 7146
= 1857 534
+ 1901 1
= 7149 527
imp 7150 89
all 7151
imp 7152 89
imp 7153 1710
= 1712 705
imp 7155 89
all 7156
imp 7157 89
= 1717 952
= 169 3194
imp 7160 89
all 7161
imp 7162 89
imp 7163 1570
all 7164
all 7165
s 1756
* 7167 5
s 7168
= 1727 7169
imp 7170 89
all 7171
imp 7172 89
* 1 7169
+ 7174 379
= 17 7175
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
imp 7173 7180
imp 7181 89
imp 7182 89
imp 7166 7183
imp 7184 89
imp 7185 89
imp 748 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 1835
imp 7195 89
imp 7196 89
imp 7159 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7158 7211
imp 7212 89
imp 7154 7213
imp 7214 89
imp 1930 7215
imp 1826 7216
imp 1928 7217
imp 2027 7218
imp 7148 7219
all 7220
all 7221
all 7222
all 7223
all 7224
spec 2208 5 3269
spec 7225 0 7226
spec 7147 51 7227
spec 7104 5 7228
spec 7065 1 7229
spec 7001 51 7230
spec 6952 1 7231
spec 3 5 3269
mp 6922 7232 7233
mp 1598 7234 3269
mp 1584 7235 3269
mp 1598 7236 3269
* 734 51
= 7238 1
spec 53 1 3269
= 7238 52
spec 56 1 3269
refl 6919
law 7243
subst 7241 55 1 7242 7244
subst 7239 52 1 7240 7245
mp 6920 7237 7246
mp 6729 3269 7247
intro 7248
gen 7249
mp 1633 6918 7250
intro 7251
dne 7252
gen 7253
mp 2824 6917 7254
intro 7255
imp 2215 89
* 17 298
+ 2759 7258
+ 70 7258
= 7259 7260
* 17 576
+ 7262 1
+ 148 1
= 7263 7264
= 7262 148
imp 7265 7266
* 112 578
+ 7268 1
= 7269 8
= 7268 5
imp 7270 7271
all 7272
spec 40 2759 3269
spec 7273 70 7274
spec 7267 7258 7275
* 112 576
+ 7262 7277
= 7278 1
* 18 298
* 6400 576
= 7281 1
* 576 17
* 193 112
+ 148 7277
= 7284 7285
= 1 379
= 1 5624
mp 2749 3269 3269
intro 7289
intro 7290
mp 2757 3269 7291
intro 7292
dne 7293
= 5482 5
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
= 8 527
imp 7300 89
all 7301
imp 7302 89
imp 7299 7303
spec 1553 127 3269
spec 7304 112 7305
mp 7257 7306 3269
mp 2220 7294 7307
refl 113
law 7309
subst 7288 113 127 7308 7310
refl 127
law 7312
subst 7287 127 113 7311 7313
s 5624
* 7315 112
= 7316 1
* 17 112
+ 17 7318
+ 3583 7319
= 1 7285
= 7285 1
+ 3583 7258
+ 3330 7277
+ 3330 1
= 7324 7325
= 7277 1
* 17 2830
* 112 3586
= 7329 1
+ 5690 7318
+ 5692 3331
+ 1 3331
= 7332 7333
refl 7331
law 7335
subst 7334 5690 17 5698 7336
spec 5710 112 5716
subst 7330 7331 7319 7337 7338
= 7277 253
= 576 1
+ 112 51
+ 1 127
= 128 7343
spec 15 112 3269
spec 7344 51 7345
= 1 3624
= 3624 1
+ 112 0
s 7349
= 3633 193
add0 112
law 7352
refl 7350
law 7354
subst 7351 7349 112 7353 7355
addS 112 0
law 7357
subst 7348 7350 298 7356 7358
refl 7342
law 7360
subst 7347 7342 298 7359 7361
subst 7341 7342 2830 7346 7362
refl 7258
law 7364
subst 7340 298 2830 7363 7365
subst 7327 7328 7319 7339 7366
refl 7323
law 7368
subst 7326 7258 7319 7367 7369
+ 1 7277
= 7285 7371
refl 7260
law 7373
subst 7372 70 3583 5846 7374
subst 7322 7323 7320 7370 7375
subst 7321 7260 7320 7376 7374
+ 51 5834
* 7378 17
+ 5 127
+ 51 7380
* 7381 112
= 7382 1
+ 3583 7318
+ 17 7384
+ 112 7325
+ 3330 113
= 7386 7387
+ 5 128
= 5626 7389
all 7390
spec 34 17 3269
spec 7391 3583 7392
spec 7388 7318 7393
* 5834 17
+ 937 7395
* 7380 112
+ 1155 7397
= 7398 1
+ 17 7395
+ 112 7397
= 7401 113
= 7397 1
+ 3583 363
+ 3330 3591
= 7405 7325
spec 3523 17 3524
refl 7404
law 7408
subst 7406 363 7318 7407 7409
* 7380 1
+ 59 3508
= 7411 7412
spec 80 1 3269
spec 79 112 7414
spec 7413 17 7415
subst 7403 7404 7384 7410 7416
refl 7400
law 7418
subst 7402 7395 7384 7417 7419
+ 1 7397
= 7398 7421
refl 7396
law 7423
subst 7422 937 17 5646 7424
subst 7399 7400 7385 7420 7425
* 7381 1
+ 55 7411
= 7427 7428
spec 3617 5834 3618
spec 7429 17 7430
subst 7383 7396 7385 7426 7431
subst 7383 7385 7320 7394 7432
= 7316 906
s 113
= 7315 1
+ 5834 51
+ 7380 51
= 7438 1
+ 1 2830
+ 5 231
+ 51 8
= 7441 7442
spec 34 1 3269
spec 33 51 7444
spec 7443 112 7445
+ 1 7342
+ 5 3624
= 7448 8
refl 7447
law 7450
subst 7449 7342 2830 7346 7451
+ 7380 1
= 7453 7389
spec 23 1 3269
spec 22 112 7455
spec 7454 51 7456
subst 7439 7447 7440 7452 7457
subst 7439 7440 7378 7446 7458
s 5834
= 1 7438
+ 5834 0
s 7462
+ 7380 0
s 7464
= 7465 193
add0 5834
law 7467
refl 7463
law 7469
subst 7466 7462 5834 7468 7470
addS 5834 0
law 7472
subst 7439 7463 7460 7471 7473
refl 7437
law 7475
subst 7461 7437 7460 7474 7476
= 7315 193
spec 7344 1 7345
refl 7435
law 7480
subst 7478 113 5834 7479 7481
subst 7436 7460 7437 7477 7482
subst 7436 7437 7378 7459 7483
* 7435 17
refl 7485
law 7486
subst 7434 7435 7378 7484 7487
subst 7317 7379 7320 7433 7488
subst 7317 7320 7260 7377 7489
subst 7286 113 127 7314 7490
* 578 112
= 1 7492
= 18 0
imp 2369 7494
+ 527 379
* 59 7496
= 7497 17
imp 7498 89
imp 1826 7499
imp 7500 89
imp 7501 89
imp 2339 7502
imp 7503 89
imp 7504 89
imp 2406 7505
imp 7506 89
imp 7507 89
imp 2371 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 582 7522
imp 7523 89
imp 7495 7524
imp 7525 89
= 5482 379
imp 7527 89
all 7528
imp 7529 89
imp 7530 5961
= 2750 527
imp 7532 89
all 7533
imp 7534 89
+ 705 112
= 7536 972
= 577 2231
imp 7538 89
all 7539
imp 7540 89
+ 2236 127
= 17 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7541 7547
imp 7548 89
imp 7549 89
imp 2229 7550
imp 7551 89
imp 7552 89
imp 748 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7561 5969
imp 7562 89
imp 7563 89
imp 6149 7564
imp 7565 89
imp 7566 89
imp 7537 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
imp 7535 7581
imp 7582 89
imp 7531 7583
imp 7584 89
s 804
+ 7586 1
= 7587 578
imp 7588 89
all 7589
imp 7590 89
imp 7591 191
= 1727 804
imp 7593 89
all 7594
imp 7595 89
+ 1901 112
= 7597 1866
= 169 7167
imp 7599 89
all 7600
imp 7601 89
imp 7602 1570
all 7603
all 7604
s 1765
* 7606 5
s 7607
= 1727 7608
imp 7609 89
all 7610
imp 7611 89
* 1 7608
+ 7613 379
= 17 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7612 7619
imp 7620 89
imp 7621 89
imp 7605 7622
imp 7623 89
imp 7624 89
imp 748 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
= 577 2381
imp 7634 89
all 7635
imp 7636 89
+ 2386 127
= 17 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7637 7643
imp 7644 89
imp 7645 89
imp 2378 7646
imp 7647 89
imp 7648 89
imp 748 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 1951
imp 7658 89
imp 7659 89
imp 7633 7660
imp 7661 89
imp 7662 89
imp 7598 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7596 7677
imp 7678 89
imp 7592 7679
imp 7680 89
* 1 576
= 7492 7682
imp 7681 7683
imp 7585 7684
imp 1709 1985
imp 1792 2057
imp 7687 89
imp 7688 89
imp 1755 7689
imp 7690 89
imp 7691 89
imp 1718 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 1716 7706
imp 7707 89
imp 7686 7708
imp 7709 89
+ 4518 1
= 7711 804
imp 7712 89
all 7713
imp 7714 89
imp 7715 191
= 5482 1704
imp 7717 89
all 7718
imp 7719 89
+ 1866 112
= 7721 2000
s 1719
= 169 7723
imp 7724 89
all 7725
imp 7726 89
imp 7727 1570
all 7728
all 7729
s 1728
* 7731 5
s 7732
= 1727 7733
imp 7734 89
all 7735
imp 7736 89
* 1 7733
+ 7738 379
= 17 7739
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 7737 7744
imp 7745 89
imp 7746 89
imp 7730 7747
imp 7748 89
imp 7749 89
imp 748 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
= 577 7608
imp 7759 89
all 7760
imp 7761 89
+ 7613 127
= 17 7763
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
imp 7762 7768
imp 7769 89
imp 7770 89
imp 7605 7771
imp 7772 89
imp 7773 89
imp 748 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7782 1951
imp 7783 89
imp 7784 89
imp 7758 7785
imp 7786 89
imp 7787 89
imp 7722 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7720 7802
imp 7803 89
imp 7716 7804
imp 7805 89
* 1 578
= 1800 7807
imp 7806 7808
imp 7710 7809
all 7810
= 7149 112
imp 7812 89
all 7813
imp 7814 89
imp 7815 1985
= 113 705
imp 7817 89
all 7818
imp 7819 89
= 1991 952
imp 7194 2060
imp 7822 89
imp 7823 89
imp 7821 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7820 7838
imp 7839 89
imp 7816 7840
imp 7841 89
+ 4572 1
= 7843 298
imp 7844 89
all 7845
imp 7846 89
imp 7847 191
= 680 1901
imp 7849 89
all 7850
imp 7851 89
= 2092 2129
= 169 3195
imp 7854 89
all 7855
imp 7856 89
imp 7857 1570
all 7858
all 7859
s 7167
* 7861 5
s 7862
= 1727 7863
imp 7864 89
all 7865
imp 7866 89
* 1 7863
+ 7868 379
= 17 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7867 7874
imp 7875 89
imp 7876 89
imp 7860 7877
imp 7878 89
imp 7879 89
imp 748 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 2167
imp 7889 89
imp 7890 89
imp 7853 7891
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
imp 7902 89
all 7903
imp 7904 89
imp 7852 7905
imp 7906 89
imp 7848 7907
imp 7908 89
= 2488 2190
imp 7909 7910
imp 7842 7911
all 7912
all 7913
spec 2196 127 3269
spec 7914 112 7915
spec 7811 17 7916
spec 7685 18 7917
mp 2723 7918 3269
= 5482 578
imp 7920 89
all 7921
imp 7922 89
imp 7923 191
= 1727 527
imp 7925 89
all 7926
imp 7927 89
= 7597 972
imp 6149 7660
imp 7930 89
imp 7931 89
imp 7929 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7928 7946
imp 7947 89
imp 7924 7948
imp 7949 89
= 113 0
imp 7591 7951
+ 534 127
* 59 7953
= 7954 17
imp 7955 89
imp 1826 7956
imp 7957 89
imp 7958 89
imp 7657 7959
imp 7960 89
imp 7961 89
imp 7633 7962
imp 7963 89
imp 7964 89
imp 7598 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
all 7977
imp 7978 89
imp 7596 7979
imp 7980 89
imp 7952 7981
imp 7982 89
imp 7950 7983
imp 7585 7984
= 1705 804
imp 7986 89
all 7987
imp 7988 89
imp 7989 191
= 5482 534
imp 7991 89
all 7992
imp 7993 89
= 7721 961
imp 1755 7785
imp 7996 89
imp 7997 89
imp 7995 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 7994 8012
imp 8013 89
imp 7990 8014
imp 8015 89
imp 7715 216
imp 7782 2413
imp 8018 89
imp 8019 89
imp 7758 8020
imp 8021 89
imp 8022 89
imp 7722 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 7720 8037
imp 8038 89
imp 8017 8039
imp 8040 89
imp 8016 8041
imp 7710 8042
all 8043
= 7149 298
imp 8045 89
all 8046
imp 8047 89
imp 8048 191
= 680 705
imp 8050 89
all 8051
imp 8052 89
= 2092 952
imp 7194 2167
imp 8055 89
imp 8056 89
imp 8054 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8053 8071
imp 8072 89
imp 8049 8073
imp 8074 89
imp 7847 216
imp 7888 2664
imp 8077 89
imp 8078 89
imp 7853 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 7852 8093
imp 8094 89
imp 8076 8095
imp 8096 89
imp 8075 8097
imp 7842 8098
all 8099
all 8100
spec 2690 127 3269
spec 8101 112 8102
spec 8044 17 8103
spec 7985 5 8104
mp 2723 8105 3269
mp 2748 8106 3269
mp 7526 7919 8107
refl 7283
law 8109
subst 7493 7283 7280 8108 8110
subst 7282 7283 7260 7491 8111
+ 3330 7319
+ 5 8113
= 1 7281
* 997 2830
+ 17 112
* 8117 3586
= 8118 1
+ 5 3330
+ 8120 7319
+ 17 3342
+ 8122 1
+ 17 3352
= 8123 8124
spec 4104 3330 4105
spec 8125 7319 8126
* 5 2830
+ 8128 7328
* 17 3586
+ 8130 7329
= 8131 1
+ 8120 7328
+ 8122 7329
= 8134 8123
refl 8133
law 8136
subst 8135 7328 7319 7339 8137
+ 1 7329
= 8131 8139
= 8130 1
+ 6327 3330
+ 5690 3342
+ 1 3342
= 8143 8144
refl 8142
law 8146
subst 8145 6327 5 6332 8147
spec 6342 112 6348
subst 8141 8142 8120 8148 8149
refl 8129
law 8151
subst 8140 8128 8120 8150 8152
subst 8132 8133 8121 8138 8153
* 8117 1
+ 70 253
= 8155 8156
* 135 1
+ 253 59
= 8158 8159
all 8160
spec 80 5 3269
spec 8161 17 8162
spec 8157 2830 8163
subst 8119 8129 8121 8154 8164
subst 8119 8121 8114 8127 8165
* 997 298
* 8117 576
= 8168 8155
refl 8167
law 8170
subst 8169 298 2830 7363 8171
= 7281 7682
spec 5835 5 5836
refl 7280
law 8175
subst 8173 18 997 8174 8176
subst 7282 8167 8116 8172 8177
subst 7282 8116 8114 8166 8178
subst 8115 7280 8114 8179 8176
+ 8120 7258
+ 8122 7277
= 8182 8123
refl 8181
law 8184
subst 8183 7258 7319 7367 8185
= 7278 7371
= 7262 1
= 7262 70
refl 2759
law 8190
subst 8189 298 2830 7363 8191
subst 8188 8128 8120 8150 8192
refl 7259
law 8194
subst 8187 2759 8120 8193 8195
subst 7279 8181 8121 8186 8196
subst 7279 8121 8114 8127 8197
subst 7279 8114 7280 8180 8198
subst 7279 7280 7260 8112 8199
mp 7261 7276 8200
mp 2760 3269 8201
intro 8202
= 7262 64
imp 7530 191
imp 7561 1951
imp 8206 89
imp 8207 89
imp 6149 8208
imp 8209 89
imp 8210 89
imp 7537 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 7535 8225
imp 8226 89
imp 8205 8227
imp 8228 89
imp 8229 191
imp 7530 8230
= 1705 17
imp 8232 89
all 8233
imp 8234 89
imp 8235 191
= 25 534
imp 8237 89
all 8238
imp 8239 89
= 1857 961
imp 1755 1954
imp 8242 89
imp 8243 89
imp 8241 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8240 8258
imp 8259 89
imp 8236 8260
imp 8261 89
imp 8262 191
imp 8235 8263
all 8264
spec 1979 127 3269
spec 8265 112 8266
spec 8231 17 8267
mp 2215 8268 3269
mp 2723 8269 3269
subst 5792 17 0 8270 5794
* 0 5
= 7682 8272
= 1 17
imp 7950 191
imp 7923 8275
spec 8265 298 8266
spec 8276 5 8277
= 128 576
imp 8279 89
all 8280
imp 8281 89
= 2750 5
imp 8283 89
all 8284
imp 8285 89
imp 8286 7298
imp 7530 8287
= 1705 5
imp 8289 89
all 8290
imp 8291 89
imp 108 8292
imp 8235 8293
all 8294
spec 125 576 3269
spec 8295 112 8296
spec 8288 298 8297
mp 2215 8298 3269
spec 102 112 3269
mp 8282 8299 8300
mp 2308 8278 8301
mp 2748 8302 3269
refl 5
law 8304
subst 8274 5 0 8303 8305
* 0 576
= 8307 1
= 1 8272
spec 49 1 3269
refl 48
law 8311
subst 8309 48 0 8310 8312
* 0 2830
spec 49 2830 3269
= 8307 48
* 0 298
refl 8317
law 8318
subst 8316 298 2830 7363 8319
subst 8308 8314 0 8315 8320
subst 8308 0 48 8313 8321
subst 8273 0 5 8306 8322
subst 8204 0 17 8271 8323
mp 2760 3269 8324
intro 8325
mp 7257 8203 8326
intro 8327
dne 8328
intro 8329
intro 8330
intro 8331
gen 8332
gen 8333
gen 8334
gen 8335
gen 8336
mp 2768 7256 8337
intro 8338
imp 1984 89
= 112 17
imp 8341 89
= 17 112
imp 8343 89
= 112 1
imp 8345 89
= 577 5
imp 8347 89
all 8348
imp 8349 89
imp 8346 8350
imp 650 8351
spec 210 17 3269
spec 8352 112 8353
= 1727 5
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
= 8 379
imp 8360 89
all 8361
imp 8362 89
imp 8359 8363
spec 1553 112 3269
spec 8364 17 8365
mp 8340 8366 3269
mp 1990 8354 8367
subst 5792 17 112 3269 5794
mp 8341 3269 8369
intro 8370
mp 8344 8368 8371
+ 576 5
= 8373 379
imp 8374 7985
+ 578 17
= 8376 527
imp 8377 8043
all 8378
+ 804 17
= 8380 534
= 7149 534
imp 8382 89
all 8383
imp 8384 89
imp 8385 1985
= 6277 705
imp 8387 89
all 8388
imp 8389 89
+ 961 112
= 8391 952
= 577 1730
imp 8393 89
all 8394
imp 8395 89
+ 1735 127
= 17 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8396 8402
imp 8403 89
imp 8404 89
imp 1726 8405
imp 8406 89
imp 8407 89
imp 748 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 2057
imp 8417 89
imp 8418 89
imp 7194 8419
imp 8420 89
imp 8421 89
imp 8392 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8390 8436
imp 8437 89
imp 8386 8438
imp 8439 89
= 7149 1704
imp 8441 89
all 8442
imp 8443 89
imp 8444 191
= 1705 705
imp 8446 89
all 8447
imp 8448 89
+ 2000 112
= 8450 952
= 577 7733
imp 8452 89
all 8453
imp 8454 89
+ 7738 127
= 17 8456
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 8455 8461
imp 8462 89
imp 8463 89
imp 7730 8464
imp 8465 89
imp 8466 89
imp 748 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 8475 1951
imp 8476 89
imp 8477 89
imp 7194 8478
imp 8479 89
imp 8480 89
imp 8451 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8449 8495
imp 8496 89
imp 8445 8497
imp 8498 89
= 7843 1704
imp 8500 89
all 8501
imp 8502 89
imp 8503 216
= 1705 1901
imp 8505 89
all 8506
imp 8507 89
= 8450 2129
imp 8475 2413
imp 8510 89
imp 8511 89
imp 7888 8512
imp 8513 89
imp 8514 89
imp 8509 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8508 8529
imp 8530 89
imp 8504 8531
imp 8532 89
imp 8499 8533
imp 8440 8534
imp 8381 8535
all 8536
all 8537
= 2210 705
+ 1866 1
= 8540 127
imp 8541 89
all 8542
imp 8543 89
imp 8544 1985
= 128 972
imp 8546 89
all 8547
imp 8548 89
= 2221 1764
= 169 4175
imp 8551 89
all 8552
imp 8553 89
imp 8554 1570
all 8555
all 8556
* 7723 5
s 8558
= 1727 8559
imp 8560 89
all 8561
imp 8562 89
* 1 8559
+ 8564 379
= 17 8565
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 8563 8570
imp 8571 89
imp 8572 89
imp 8557 8573
imp 8574 89
imp 8575 89
imp 748 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8584 2283
imp 8585 89
imp 8586 89
imp 8550 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 8549 8601
imp 8602 89
imp 8545 8603
imp 8604 89
= 8540 576
imp 8606 89
all 8607
imp 8608 89
imp 8609 191
= 2314 1764
imp 8584 2342
imp 8612 89
imp 8613 89
imp 8611 8614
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
imp 1235 8628
imp 8629 89
imp 8610 8630
imp 8631 89
+ 2137 1
= 8633 576
imp 8634 89
all 8635
imp 8636 89
imp 8637 216
= 577 1866
imp 8639 89
all 8640
imp 8641 89
= 2314 1765
= 169 4176
imp 8644 89
all 8645
imp 8646 89
imp 8647 1570
all 8648
all 8649
s 7723
* 8651 5
s 8652
= 1727 8653
imp 8654 89
all 8655
imp 8656 89
* 1 8653
+ 8658 379
= 17 8659
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
imp 8657 8664
imp 8665 89
imp 8666 89
imp 8650 8667
imp 8668 89
imp 8669 89
imp 748 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8678 2416
imp 8679 89
imp 8680 89
imp 8643 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8642 8695
imp 8696 89
imp 8638 8697
imp 8698 89
imp 8632 8699
imp 8605 8700
imp 8539 8701
all 8702
all 8703
all 8704
spec 2444 127 3269
spec 8705 112 8706
spec 8538 1 8707
spec 8379 17 8708
spec 8375 5 8709
mp 2635 8710 3269
mp 2723 8711 3269
mp 2748 8712 3269
mp 7526 3269 8713
intro 8714
gen 8715
mp 2637 8372 8716
intro 8717
dne 8718
mp 2685 3269 8719
intro 8720
imp 2369 191
imp 2406 2342
imp 8723 89
imp 8724 89
imp 2371 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 582 8739
imp 8740 89
imp 8722 8741
imp 8742 89
= 1 18
= 13 51
= 680 112
imp 8746 89
all 8747
imp 8748 89
imp 8749 2477
= 113 112
imp 8751 89
all 8752
imp 8753 89
= 1991 527
imp 2051 2544
imp 8756 89
imp 8757 89
imp 1893 8758
imp 8759 89
imp 8760 89
imp 8755 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
all 8773
imp 8774 89
imp 8754 8775
imp 8776 89
imp 8750 8777
imp 8778 89
imp 8749 1985
imp 1893 2060
imp 8781 89
imp 8782 89
imp 8755 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 8754 8797
imp 8798 89
imp 8780 8799
imp 8800 89
= 577 127
imp 8802 89
all 8803
imp 8804 89
imp 8805 2692
= 128 127
imp 8807 89
all 8808
imp 8809 89
= 2221 534
imp 2027 2702
imp 8812 89
imp 8813 89
imp 8811 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8810 8828
imp 8829 89
imp 8806 8830
imp 8831 89
imp 8805 191
imp 2280 1951
imp 8834 89
imp 8835 89
imp 2027 8836
imp 8837 89
imp 8838 89
imp 8811 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 8810 8853
imp 8854 89
imp 8833 8855
imp 8856 89
= 17 1
imp 8857 8858
imp 8832 8859
= 1727 379
imp 8861 89
all 8862
imp 8863 89
imp 8864 1985
= 2750 379
imp 8866 89
all 8867
imp 8868 89
= 7536 705
imp 7561 2057
imp 8871 89
imp 8872 89
imp 2256 8873
imp 8874 89
imp 8875 89
imp 8870 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8869 8890
imp 8891 89
imp 8865 8892
imp 8893 89
imp 8864 191
imp 2256 8208
imp 8896 89
imp 8897 89
imp 8870 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8869 8912
imp 8913 89
imp 8895 8914
imp 8915 89
imp 8916 104
imp 8894 8917
all 8918
= 5482 112
imp 8920 89
all 8921
imp 8922 89
imp 8923 1985
imp 6275 89
all 8925
imp 8926 89
= 1991 972
imp 6149 2060
imp 8929 89
imp 8930 89
imp 8928 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8927 8945
imp 8946 89
imp 8924 8947
imp 8948 89
imp 8923 191
imp 6149 2449
imp 8951 89
imp 8952 89
imp 8928 8953
imp 8954 89
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8927 8967
imp 8968 89
imp 8950 8969
imp 8970 89
imp 8971 104
imp 8949 8972
all 8973
all 8974
spec 2475 17 3269
spec 8975 17 8976
spec 8919 5 8977
spec 8860 51 8978
= 7 127
imp 8980 89
all 8981
imp 8982 89
imp 8983 2692
= 2221 127
imp 2514 2702
imp 8986 89
imp 8987 89
imp 8985 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 650 9002
imp 9003 89
imp 8984 9004
imp 9005 89
subst 9006 112 17 3269 3269
mp 8801 8979 9007
spec 2568 17 3269
mp 8779 9008 9009
subst 8274 5 51 9010 8305
= 1 5
imp 2363 191
imp 2308 9013
= 5482 17
imp 9015 89
all 9016
imp 9017 89
imp 9018 191
= 25 527
imp 9020 89
all 9021
imp 9022 89
= 1857 972
imp 6149 1954
imp 9025 89
imp 9026 89
imp 9024 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9023 9041
imp 9042 89
imp 9019 9043
imp 9044 89
imp 9045 191
imp 9018 9046
all 9047
spec 1979 112 3269
spec 9048 168 9049
spec 9014 1 9050
= 7 576
imp 9052 89
all 9053
imp 9054 89
= 1 127
refl 112
law 9057
subst 9056 112 17 3269 9058
spec 92 168 3269
subst 9055 17 112 9059 9060
mp 2633 9051 9061
mp 2660 9062 3269
refl 1
law 9064
subst 9012 1 0 9063 9065
subst 6553 0 1 9066 3472
subst 8745 51 5 9011 9067
refl 8
law 9069
subst 8744 8 51 9068 9070
imp 9055 2477
= 2314 127
imp 2339 2544
imp 9074 89
imp 9075 89
imp 2514 9076
imp 9077 89
imp 9078 89
imp 9073 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 8350 9093
imp 9094 89
imp 9072 9095
imp 9096 89
= 298 193
refl 168
law 9099
subst 9098 17 112 9059 9100
spec 2568 168 3269
subst 9097 168 298 9101 9102
subst 8743 51 8 9071 9103
mp 2685 3269 9104
intro 9105
mp 8342 8721 9106
intro 9107
dne 9108
mp 2685 3269 9109
intro 9110
= 13 0
imp 2215 191
imp 2256 8836
imp 9114 89
imp 9115 89
imp 2222 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 2220 9130
imp 9131 89
imp 9113 9132
imp 9133 89
imp 9134 191
imp 2215 9135
spec 9048 17 9049
spec 9136 5 9137
mp 1984 9138 3269
mp 2081 9139 3269
subst 8274 5 0 9140 8305
= 2 0
= 113 298
imp 9143 89
all 9144
imp 9145 89
imp 650 8358
imp 2215 9147
imp 108 7298
imp 9018 9149
all 9150
spec 125 298 3269
spec 9151 17 9152
spec 9148 168 9153
mp 1984 9154 3269
spec 102 17 3269
mp 9146 9155 9156
mp 2633 9051 9157
mp 2660 9158 3269
subst 9012 1 0 9159 9065
add0 0
law 9161
subst 9142 0 1 9160 9162
subst 9112 0 5 9141 9163
subst 8744 8 0 9164 9070
= 2365 5
imp 9166 89
all 9167
imp 9168 89
imp 9169 2570
= 8 578
imp 9171 89
all 9172
imp 9173 89
= 2479 1901
imp 2406 2605
imp 9176 89
imp 9177 89
imp 9175 9178
imp 9179 89
imp 9180 89
all 9181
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
imp 9174 9192
imp 9193 89
imp 9170 9194
imp 9195 89
imp 9169 9196
spec 2628 298 3269
spec 9197 168 9198
= 2365 6
imp 9200 89
all 9201
imp 9202 89
imp 8358 9203
spec 175 298 3269
spec 9204 17 9205
mp 1984 9206 3269
mp 2086 9199 9207
subst 8743 0 8 9165 9208
mp 2685 3269 9209
intro 9210
mp 8340 9111 9211
intro 9212
dne 9213
intro 9214
intro 9215
gen 9216
gen 9217
gen 9218
gen 9219
mp 2691 8339 9220
intro 9221
mp 2571 3269 6471
= 169 17
imp 9224 89
all 9225
imp 9226 89
spec 181 5 3269
= 680 5
imp 9229 89
all 9230
imp 9231 89
imp 108 9232
imp 1946 9233
= 577 17
imp 9235 89
all 9236
imp 9237 89
imp 108 8350
imp 9238 9239
all 9240
spec 125 6 3269
spec 9241 1 9242
spec 9234 5 9243
mp 186 9244 3269
mp 204 9245 3269
mp 9227 9228 9246
intro 9247
dne 9248
intro 9249
mp 2623 9223 9250
intro 9251
intro 9252
gen 9253
gen 9254
mp 2629 9222 9255
intro 9256
imp 9227 2477
= 25 17
imp 9259 89
all 9260
imp 9261 89
= 1857 379
imp 1928 2544
imp 9264 89
imp 9265 89
imp 2596 9266
imp 9267 89
imp 9268 89
imp 9263 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 9262 9283
imp 9284 89
imp 9258 9285
imp 9286 89
* 52 51
= 9288 1
= 5802 5
+ 17 0
= 9291 17
= 2539 5
imp 9293 8779
imp 1646 9294
imp 1698 9295
imp 1698 9296
imp 9292 9297
= 7349 112
= 577 1801
imp 9300 89
all 9301
imp 9302 89
+ 1806 127
= 17 9304
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
imp 9303 9309
imp 9310 89
imp 9311 89
imp 1799 9312
imp 9313 89
imp 9314 89
imp 748 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 8805 2477
imp 2280 2544
imp 9325 89
imp 9326 89
imp 2027 9327
imp 9328 89
imp 9329 89
imp 8811 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 8810 9344
imp 9345 89
imp 9324 9346
imp 9347 89
imp 2540 9348
imp 1646 9349
imp 9323 9350
imp 6964 9351
imp 9299 9352
all 9353
= 3632 127
imp 8864 2477
imp 7561 2544
imp 9357 89
imp 9358 89
imp 2256 9359
imp 9360 89
imp 9361 89
imp 8870 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 8869 9376
imp 9377 89
imp 9356 9378
imp 9379 89
imp 2540 9380
imp 1646 9381
imp 2538 9382
imp 2514 9383
imp 9355 9384
all 9385
all 9386
= 5482 527
imp 9388 89
all 9389
imp 9390 89
imp 9391 2477
= 1712 527
imp 9393 89
all 9394
imp 9395 89
= 1717 972
imp 1792 2544
imp 9398 89
imp 9399 89
imp 6149 9400
imp 9401 89
imp 9402 89
imp 9397 9403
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
imp 9414 89
all 9415
imp 9416 89
imp 9396 9417
imp 9418 89
imp 9392 9419
imp 9420 89
imp 2540 9421
imp 1826 9422
imp 1928 9423
imp 2596 9424
imp 9263 9425
all 9426
all 9427
all 9428
= 1705 534
imp 9430 89
all 9431
imp 9432 89
imp 9433 1710
= 6277 534
imp 9435 89
all 9436
imp 9437 89
= 8391 961
imp 8416 1832
imp 9440 89
imp 9441 89
imp 1755 9442
imp 9443 89
imp 9444 89
imp 9439 9445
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
imp 9456 89
all 9457
imp 9458 89
imp 9438 9459
imp 9460 89
imp 9434 9461
imp 9462 89
imp 1930 9463
imp 1826 9464
imp 2051 9465
imp 1893 9466
imp 8755 9467
all 9468
all 9469
all 9470
all 9471
spec 7225 5 7226
spec 9472 51 9473
spec 9429 0 9474
spec 9387 1 9475
spec 9354 1 9476
spec 9298 51 9477
add0 5
law 9479
mp 9290 9478 9480
mp 1598 9481 3269
mp 1598 9482 3269
mp 1584 9483 3269
* 6327 51
= 9485 1
= 9485 52
refl 9288
law 9488
subst 9487 52 1 7240 9489
subst 9486 52 1 7240 9490
mp 9289 9484 9491
mp 9287 3269 9492
intro 9493
gen 9494
mp 1633 6918 9495
intro 9496
dne 9497
gen 9498
mp 2569 9257 9499
intro 9500
imp 1900 5522
imp 9502 89
imp 9503 89
imp 748 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
spec 1634 127 3269
= 127 112
imp 1826 89
all 9517
spec 1634 17 3269
= 379 127
= 69 193
imp 9521 89
all 9522
= 59 0
imp 9524 89
spec 198 59 3269
= 0 59
spec 3290 59 3291
= 231 148
imp 9529 89
all 9530
imp 9531 89
imp 244 9532
imp 508 9533
spec 251 5 3269
spec 9534 1 9535
= 680 2002
imp 9537 89
all 9538
imp 9539 89
+ 2007 112
= 17 9541
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
imp 9540 9546
imp 9547 89
imp 9548 89
imp 1999 9549
imp 9550 89
imp 9551 89
imp 748 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 244
spec 1686 527 3269
spec 9561 5 9562
mp 2051 9563 3269
mp 240 9536 9564
imp 7027 244
spec 1686 112 3269
spec 9566 1 9567
mp 1826 9568 3269
mp 244 9565 9569
mp 248 9528 9570
= 1 69
refl 59
law 9573
subst 9572 59 0 3269 9574
mp 9527 9571 9575
intro 9576
mp 9525 9526 9577
= 527 379
* 527 193
* 379 193
= 9580 9581
* 534 193
= 9583 9580
= 534 527
imp 9584 9585
* 705 193
= 9587 221
= 705 5
imp 9588 9589
all 9590
spec 229 527 3269
spec 9591 379 9592
spec 9586 1 9593
* 534 1
* 527 1
= 9595 9596
* 534 363
= 9598 1
* 69 527
* 379 69
* 363 534
= 9602 1
= 127 1
* 69 379
* 363 527
= 9606 1
* 5 3504
* 527 363
= 1 9609
= 9609 1
* 5 17
* 379 9612
* 527 7318
= 9614 1
* 5 3546
* 527 112
* 17 9617
= 9618 70
* 1 527
= 9596 9620
spec 66 379 3269
spec 9621 17 9622
refl 9616
law 9624
subst 9619 3546 3504 9623 9625
* 1407 17
* 17 527
* 9628 1
* 17 9596
= 9629 9630
spec 3514 379 3515
spec 9631 17 9632
* 3533 17
* 527 17
* 9635 112
= 9636 906
spec 9621 5 9622
refl 9634
law 9639
subst 9637 3533 1407 9638 9640
= 1 9636
* 9635 1
* 527 70
= 9643 9644
* 1286 1
* 534 59
= 9646 9647
all 9648
spec 86 379 3269
spec 9649 5 9650
spec 9645 17 9651
subst 9642 9634 9613 9652 9640
subst 9615 9634 9627 9641 9653
subst 9615 9627 9616 9633 9654
subst 9615 9616 9608 9626 9655
= 9609 9596
spec 5844 5 5845
refl 9601
law 9659
subst 9657 69 9612 9658 9660
subst 9611 9613 9608 9656 9661
subst 9610 9601 9608 9662 9660
* 9612 379
* 7318 1
* 17 253
= 9665 9666
spec 3514 17 3515
spec 9667 379 9668
= 9606 9620
refl 9605
law 9671
subst 9670 69 9612 9658 9672
subst 9607 9664 9608 9669 9673
subst 9607 9608 9601 9663 9674
= 1 9606
= 5482 2231
imp 9677 89
all 9678
imp 9679 89
+ 2236 527
= 17 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 9680 9686
imp 9687 89
imp 9688 89
imp 2229 9689
imp 9690 89
imp 9691 89
imp 748 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
= 7953 705
= 8540 705
imp 9702 89
all 9703
imp 9704 89
= 379 0
imp 9705 9706
+ 705 1
= 9708 972
imp 9709 89
all 9710
imp 9711 89
+ 952 112
= 9713 1764
= 577 7169
imp 9715 89
all 9716
imp 9717 89
+ 7174 127
= 17 9719
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
imp 9718 9724
imp 9725 89
imp 9726 89
imp 7166 9727
imp 9728 89
imp 9729 89
imp 748 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
* 59 972
= 9739 17
imp 9740 89
imp 1826 9741
imp 9742 89
imp 9743 89
imp 9738 9744
imp 9745 89
imp 9746 89
imp 8584 9747
imp 9748 89
imp 9749 89
imp 9714 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9712 9764
imp 9765 89
imp 9707 9766
imp 9767 89
= 3179 972
imp 9769 89
all 9770
imp 9771 89
= 527 0
imp 9772 9773
+ 972 1
= 9775 961
imp 9776 89
all 9777
imp 9778 89
+ 1764 112
= 9780 1332
= 577 8559
imp 9782 89
all 9783
imp 9784 89
+ 8564 127
= 17 9786
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 9785 9791
imp 9792 89
imp 9793 89
imp 8557 9794
imp 9795 89
imp 9796 89
imp 748 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
* 59 961
= 9806 17
imp 9807 89
imp 1826 9808
imp 9809 89
imp 9810 89
imp 9805 9811
imp 9812 89
imp 9813 89
imp 3222 9814
imp 9815 89
imp 9816 89
imp 9781 9817
imp 9818 89
imp 9819 89
all 9820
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
imp 9779 9831
imp 9832 89
imp 9774 9833
imp 9834 89
+ 705 379
= 9836 972
= 1705 1767
imp 9838 89
all 9839
imp 9840 89
+ 1772 534
= 17 9842
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
imp 9841 9847
imp 9848 89
imp 9849 89
imp 1763 9850
imp 9851 89
imp 9852 89
imp 748 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
* 253 527
= 9862 127
imp 9512 9863
imp 9700 9864
imp 9861 9865
imp 9837 9866
imp 9835 9867
= 4156 961
imp 9869 89
all 9870
imp 9871 89
= 534 0
imp 9872 9873
+ 961 1
= 9875 952
imp 9876 89
all 9877
imp 9878 89
+ 1332 112
= 9880 1756
= 577 3197
imp 9882 89
all 9883
imp 9884 89
+ 3202 127
= 17 9886
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
imp 9885 9891
imp 9892 89
imp 9893 89
imp 3193 9894
imp 9895 89
imp 9896 89
imp 748 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
* 59 952
= 9906 17
imp 9907 89
imp 1826 9908
imp 9909 89
imp 9910 89
imp 9905 9911
imp 9912 89
imp 9913 89
imp 4203 9914
imp 9915 89
imp 9916 89
imp 9881 9917
imp 9918 89
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
imp 9879 9931
imp 9932 89
imp 9874 9933
imp 9934 89
+ 972 527
= 9936 961
= 7149 1730
imp 9938 89
all 9939
imp 9940 89
+ 1735 705
= 17 9942
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 9941 9947
imp 9948 89
imp 9949 89
imp 1726 9950
imp 9951 89
imp 9952 89
imp 748 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
= 680 1868
imp 9962 89
all 9963
imp 9964 89
+ 1873 112
= 17 9966
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
imp 9965 9971
imp 9972 89
imp 9973 89
imp 1865 9974
imp 9975 89
imp 9976 89
imp 748 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
= 5964 379
imp 9985 9986
imp 1792 9987
imp 9961 9988
imp 9937 9989
imp 9935 9990
all 9991
= 4232 952
imp 9993 89
all 9994
imp 9995 89
= 705 0
imp 9996 9997
+ 952 1
= 9999 1764
imp 10000 89
all 10001
imp 10002 89
+ 1756 112
= 10004 1719
= 577 4178
imp 10006 89
all 10007
imp 10008 89
+ 4183 127
= 17 10010
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
imp 10009 10015
imp 10016 89
imp 10017 89
imp 4174 10018
imp 10019 89
imp 10020 89
imp 748 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
* 59 1764
= 10030 17
imp 10031 89
imp 1826 10032
imp 10033 89
imp 10034 89
imp 10029 10035
imp 10036 89
imp 10037 89
imp 4274 10038
imp 10039 89
imp 10040 89
imp 10005 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 10003 10055
imp 10056 89
imp 9998 10057
imp 10058 89
+ 961 534
= 10060 952
imp 9560 1828
imp 8416 10062
imp 7194 10063
imp 10061 10064
imp 10059 10065
all 10066
all 10067
+ 1728 1
= 10069 1764
imp 10070 89
all 10071
imp 10072 89
= 972 0
imp 10073 10074
+ 1764 1
= 10076 1332
imp 10077 89
all 10078
imp 10079 89
+ 1719 112
= 10081 3194
= 169 5229
imp 10083 89
all 10084
imp 10085 89
imp 10086 1570
all 10087
all 10088
s 4167
* 10090 5
s 10091
= 1727 10092
imp 10093 89
all 10094
imp 10095 89
* 1 10092
+ 10097 379
= 17 10098
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
imp 10096 10103
imp 10104 89
imp 10105 89
imp 10089 10106
imp 10107 89
imp 10108 89
imp 748 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
= 577 4249
imp 10118 89
all 10119
imp 10120 89
+ 4254 127
= 17 10122
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
imp 10121 10127
imp 10128 89
imp 10129 89
imp 4246 10130
imp 10131 89
imp 10132 89
imp 748 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
* 59 1332
= 10142 17
imp 10143 89
imp 1826 10144
imp 10145 89
imp 10146 89
imp 10141 10147
imp 10148 89
imp 10149 89
imp 10117 10150
imp 10151 89
imp 10152 89
imp 10082 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10080 10167
imp 10168 89
imp 10075 10169
imp 10170 89
imp 1826 9740
imp 9738 10172
imp 8584 10173
imp 9714 10174
imp 10171 10175
all 10176
all 10177
all 10178
+ 7167 1
= 10180 1332
imp 10181 89
all 10182
imp 10183 89
imp 10184 1710
+ 1332 1
= 10186 1756
imp 10187 89
all 10188
imp 10189 89
+ 3194 112
= 10191 4175
= 169 5327
imp 10193 89
all 10194
imp 10195 89
imp 10196 1570
all 10197
all 10198
s 4239
* 10200 5
s 10201
= 1727 10202
imp 10203 89
all 10204
imp 10205 89
* 1 10202
+ 10207 379
= 17 10208
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 10206 10213
imp 10214 89
imp 10215 89
imp 10199 10216
imp 10217 89
imp 10218 89
imp 748 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
= 577 10092
imp 10228 89
all 10229
imp 10230 89
+ 10097 127
= 17 10232
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
imp 10231 10237
imp 10238 89
imp 10239 89
imp 10089 10240
imp 10241 89
imp 10242 89
imp 748 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 10251 1832
imp 10252 89
imp 10253 89
imp 10227 10254
imp 10255 89
imp 10256 89
imp 10192 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 10190 10271
imp 10272 89
imp 10185 10273
imp 10274 89
imp 9805 1931
imp 3222 10276
imp 9781 10277
imp 10275 10278
all 10279
all 10280
all 10281
all 10282
+ 7723 1
= 10284 527
imp 10285 89
all 10286
imp 10287 89
imp 10288 1710
= 1712 1719
imp 10290 89
all 10291
imp 10292 89
= 1717 3186
= 169 5417
imp 10295 89
all 10296
imp 10297 89
imp 10298 1570
all 10299
all 10300
s 5229
* 10302 5
s 10303
= 1727 10304
imp 10305 89
all 10306
imp 10307 89
* 1 10304
+ 10309 379
= 17 10310
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
imp 10308 10315
imp 10316 89
imp 10317 89
imp 10301 10318
imp 10319 89
imp 10320 89
imp 748 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10329 1835
imp 10330 89
imp 10331 89
imp 10294 10332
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
imp 10293 10346
imp 10347 89
imp 10289 10348
imp 10349 89
= 1857 1756
imp 4203 1932
imp 10351 10352
imp 10350 10353
all 10354
all 10355
all 10356
all 10357
all 10358
spec 1941 705 3269
spec 10359 534 10360
spec 10283 379 10361
spec 10179 127 10362
spec 10068 112 10363
spec 9992 17 10364
spec 9868 5 10365
mp 9768 10366 3269
mp 9701 10367 3269
mp 9700 10368 3269
mp 2027 10369 3269
mp 2538 10370 3269
subst 9676 9605 112 10371 9672
subst 9604 9605 9601 9675 10372
imp 9705 9773
imp 9738 9811
imp 10375 89
imp 10376 89
imp 8584 10377
imp 10378 89
imp 10379 89
imp 9714 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 9712 10394
imp 10395 89
imp 10374 10396
imp 10397 89
imp 9772 9873
imp 9805 9911
imp 10400 89
imp 10401 89
imp 3222 10402
imp 10403 89
imp 10404 89
imp 9781 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 9779 10419
imp 10420 89
imp 10399 10421
imp 10422 89
* 253 534
= 10424 127
imp 9512 10425
imp 9700 10426
imp 9861 10427
imp 9837 10428
imp 10423 10429
imp 9872 9997
imp 9905 10035
imp 10432 89
imp 10433 89
imp 4203 10434
imp 10435 89
imp 10436 89
imp 9881 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 9879 10451
imp 10452 89
imp 10431 10453
imp 10454 89
= 1827 379
imp 9985 10456
imp 1792 10457
imp 9961 10458
imp 9937 10459
imp 10455 10460
all 10461
imp 9996 10074
imp 10029 10147
imp 10464 89
imp 10465 89
imp 4274 10466
imp 10467 89
imp 10468 89
imp 10005 10469
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
imp 10003 10483
imp 10484 89
imp 10463 10485
imp 10486 89
imp 9560 9740
imp 8416 10488
imp 7194 10489
imp 10061 10490
imp 10487 10491
all 10492
all 10493
= 961 0
imp 10073 10495
* 59 1756
= 10497 17
imp 10498 89
imp 1826 10499
imp 10500 89
imp 10501 89
imp 10141 10502
imp 10503 89
imp 10504 89
imp 10117 10505
imp 10506 89
imp 10507 89
imp 10082 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10080 10522
imp 10523 89
imp 10496 10524
imp 10525 89
imp 1826 9807
imp 9738 10527
imp 8584 10528
imp 9714 10529
imp 10526 10530
all 10531
all 10532
all 10533
spec 10283 527 10361
spec 10534 127 10535
spec 10494 112 10536
spec 10462 17 10537
spec 10430 5 10538
mp 10398 10539 3269
mp 9701 10540 3269
mp 9700 10541 3269
mp 2027 10542 3269
mp 2538 10543 3269
subst 9603 112 9601 10373 10544
* 5 9628
= 1 9602
* 9612 527
spec 9667 527 9668
* 1 534
= 9602 10550
refl 9600
law 10552
subst 10551 69 9612 9658 10553
subst 9603 10548 10546 10549 10554
subst 10547 9600 10546 10555 10553
* 527 9612
* 534 7318
= 10558 1
* 5 9635
* 534 112
* 17 10561
= 10562 70
= 9595 10550
spec 66 527 3269
spec 10564 17 10565
refl 10560
law 10567
subst 10563 9635 9628 10566 10568
* 753 17
* 17 534
* 10571 1
* 17 9595
= 10572 10573
spec 3514 527 3515
spec 10574 17 10575
* 4380 17
* 534 17
* 10578 112
= 10579 906
spec 10564 5 10565
refl 10577
law 10582
subst 10580 4380 753 10581 10583
= 1 10579
* 10578 1
* 534 70
= 10586 10587
* 705 5
* 10589 1
* 705 59
= 10590 10591
all 10592
spec 86 527 3269
spec 10593 5 10594
spec 10588 17 10595
subst 10585 10577 10557 10596 10583
subst 10559 10577 10570 10584 10597
subst 10559 10570 10560 10576 10598
subst 10559 10560 10546 10569 10599
= 9598 9595
* 527 69
refl 10602
law 10603
subst 10601 69 9612 9658 10604
subst 9599 10557 10546 10600 10605
subst 9599 10546 9600 10556 10606
subst 9599 9600 9601 10545 10607
subst 9597 69 193 3269 10608
mp 9582 9594 10609
mp 9579 3269 10610
intro 10611
gen 10612
mp 9523 9578 10613
intro 10614
dne 10615
mp 9520 3269 10616
intro 10617
gen 10618
mp 9518 9519 10619
intro 10620
dne 10621
mp 9516 3269 10622
intro 10623
gen 10624
mp 9514 9515 10625
intro 10626
dne 10627
mp 8341 3269 10628
intro 10629
gen 10630
mp 9514 9515 10631
intro 10632
dne 10633
mp 37 3269 10634
intro 10635
gen 10636
mp 1989 8367 10637
intro 10638
dne 10639
mp 104 3269 10640
intro 10641
spec 9136 1 9137
mp 1984 10643 3269
mp 2470 10644 3269
subst 9012 1 0 10645 9065
subst 8858 0 1 10646 9140
mp 104 3269 10647
intro 10648
mp 8340 10642 10649
intro 10650
dne 10651
intro 10652
intro 10653
gen 10654
gen 10655
gen 10656
gen 10657
mp 2476 9501 10658
intro 10659
imp 7591 7494
imp 7657 7502
imp 10662 89
imp 10663 89
imp 7633 10664
imp 10665 89
imp 10666 89
imp 7598 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 7596 10681
imp 10682 89
imp 10661 10683
imp 10684 89
= 6400 0
imp 7715 10686
+ 534 527
* 59 10688
= 10689 17
imp 10690 89
imp 1826 10691
imp 10692 89
imp 10693 89
imp 7782 10694
imp 10695 89
imp 10696 89
imp 7758 10697
imp 10698 89
imp 10699 89
imp 7722 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 7720 10714
imp 10715 89
imp 10687 10716
imp 10717 89
imp 8503 6616
+ 705 534
* 59 10720
= 10721 17
imp 10722 89
imp 1826 10723
imp 10724 89
imp 10725 89
imp 8475 10726
imp 10727 89
imp 10728 89
imp 7888 10729
imp 10730 89
imp 10731 89
imp 8509 10732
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
imp 8508 10746
imp 10747 89
imp 10719 10748
imp 10749 89
* 578 1
* 1800 10751
* 10752 2479
* 1704 17
= 10753 10754
* 1901 112
s 10756
+ 10757 1
= 10758 4574
imp 10759 89
all 10760
imp 10761 89
+ 4579 10756
= 17 10763
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
imp 10762 10768
imp 10769 89
imp 10770 89
imp 6657 10771
imp 10772 89
imp 10773 89
imp 748 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
* 1866 127
s 10783
+ 10784 1
= 10785 2139
imp 10786 89
all 10787
imp 10788 89
+ 2144 10783
= 17 10790
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 10789 10795
imp 10796 89
imp 10797 89
imp 2136 10798
imp 10799 89
imp 10800 89
imp 748 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
* 2000 379
s 10810
+ 10811 1
= 10812 2103
imp 10813 89
all 10814
imp 10815 89
+ 2108 10810
= 17 10817
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
imp 10816 10822
imp 10823 89
imp 10824 89
imp 2100 10825
imp 10826 89
imp 10827 89
imp 748 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
+ 804 578
= 10837 1704
+ 1704 804
= 10839 1901
* 2129 527
s 10841
+ 10842 1
= 10843 2381
imp 10844 89
all 10845
imp 10846 89
+ 2386 10841
= 17 10848
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
imp 10847 10853
imp 10854 89
imp 10855 89
imp 2378 10856
imp 10857 89
imp 10858 89
imp 748 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
= 680 2139
imp 10868 89
all 10869
imp 10870 89
+ 2144 112
= 17 10872
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
imp 10871 10877
imp 10878 89
imp 10879 89
imp 2136 10880
imp 10881 89
imp 10882 89
imp 748 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
* 10754 1
* 10892 2407
= 10893 10756
= 8633 1901
imp 10895 89
all 10896
imp 10897 89
= 2407 0
imp 10898 10899
= 7149 1866
imp 10901 89
all 10902
imp 10903 89
+ 2129 112
= 10905 1765
= 577 7863
imp 10907 89
all 10908
imp 10909 89
+ 7868 127
= 17 10911
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
imp 10910 10916
imp 10917 89
imp 10918 89
imp 7860 10919
imp 10920 89
imp 10921 89
imp 748 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
+ 972 705
* 59 10931
= 10932 17
imp 10933 89
imp 1826 10934
imp 10935 89
imp 10936 89
imp 10930 10937
imp 10938 89
imp 10939 89
imp 8678 10940
imp 10941 89
imp 10942 89
imp 10906 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 10904 10957
imp 10958 89
imp 10900 10959
imp 10960 89
imp 10894 10961
imp 10891 10962
imp 10836 10963
imp 10867 10964
imp 10840 10965
+ 1901 1704
= 10967 1866
* 1765 534
s 10969
+ 10970 1
= 10971 7608
imp 10972 89
all 10973
imp 10974 89
+ 7613 10969
= 17 10976
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
imp 10975 10981
imp 10982 89
imp 10983 89
imp 7605 10984
imp 10985 89
imp 10986 89
imp 748 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
= 680 2103
imp 10996 89
all 10997
imp 10998 89
+ 2108 112
= 17 11000
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
imp 10999 11005
imp 11006 89
imp 11007 89
imp 2100 11008
imp 11009 89
imp 11010 89
imp 748 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
= 7497 10783
+ 2101 1
= 11021 1866
imp 11022 89
all 11023
imp 11024 89
= 7496 0
imp 11025 11026
= 8540 2000
imp 11028 89
all 11029
imp 11030 89
+ 1765 112
= 11032 1728
= 169 4247
imp 11034 89
all 11035
imp 11036 89
imp 11037 1570
all 11038
all 11039
s 3195
* 11041 5
s 11042
= 1727 11043
imp 11044 89
all 11045
imp 11046 89
* 1 11043
+ 11048 379
= 17 11049
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
imp 11047 11054
imp 11055 89
imp 11056 89
imp 11040 11057
imp 11058 89
imp 11059 89
imp 748 11060
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
= 577 8653
imp 11069 89
all 11070
imp 11071 89
+ 8658 127
= 17 11073
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 11072 11078
imp 11079 89
imp 11080 89
imp 8650 11081
imp 11082 89
imp 11083 89
imp 748 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
+ 961 972
* 59 11093
= 11094 17
imp 11095 89
imp 1826 11096
imp 11097 89
imp 11098 89
imp 11092 11099
imp 11100 89
imp 11101 89
imp 11068 11102
imp 11103 89
imp 11104 89
imp 11033 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 11031 11119
imp 11120 89
imp 11027 11121
imp 11122 89
imp 11020 11123
imp 11019 11124
imp 7657 11125
imp 10995 11126
imp 10968 11127
all 11128
+ 1866 1901
= 11130 2000
= 680 2381
imp 11132 89
all 11133
imp 11134 89
+ 2386 112
= 17 11136
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
imp 11135 11141
imp 11142 89
imp 11143 89
imp 2378 11144
imp 11145 89
imp 11146 89
imp 748 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
+ 2379 1
= 11156 2000
imp 11157 89
all 11158
imp 11159 89
= 10688 0
imp 11160 11161
= 3179 2129
imp 11163 89
all 11164
imp 11165 89
+ 1728 112
= 11167 7167
= 169 10090
imp 11169 89
all 11170
imp 11171 89
imp 11172 1570
all 11173
all 11174
s 4176
* 11176 5
s 11177
= 1727 11178
imp 11179 89
all 11180
imp 11181 89
* 1 11178
+ 11183 379
= 17 11184
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 11182 11189
imp 11190 89
imp 11191 89
imp 11175 11192
imp 11193 89
imp 11194 89
imp 748 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
= 577 11043
imp 11204 89
all 11205
imp 11206 89
+ 11048 127
= 17 11208
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 11207 11213
imp 11214 89
imp 11215 89
imp 11040 11216
imp 11217 89
imp 11218 89
imp 748 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
+ 952 961
* 59 11228
= 11229 17
imp 11230 89
imp 1826 11231
imp 11232 89
imp 11233 89
imp 11227 11234
imp 11235 89
imp 11236 89
imp 11203 11237
imp 11238 89
imp 11239 89
imp 11168 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 11166 11254
imp 11255 89
imp 11162 11256
imp 11257 89
imp 10690 11258
imp 11155 11259
imp 7782 11260
imp 7758 11261
imp 11131 11262
all 11263
all 11264
+ 7606 1
= 11266 2129
imp 11267 89
all 11268
imp 11269 89
= 10720 0
imp 11270 11271
= 4156 1765
imp 11273 89
all 11274
imp 11275 89
+ 7167 112
= 11277 7723
= 169 10200
imp 11279 89
all 11280
imp 11281 89
imp 11282 1570
all 11283
all 11284
s 4247
* 11286 5
s 11287
= 1727 11288
imp 11289 89
all 11290
imp 11291 89
* 1 11288
+ 11293 379
= 17 11294
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
imp 11292 11299
imp 11300 89
imp 11301 89
imp 11285 11302
imp 11303 89
imp 11304 89
imp 748 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
= 577 11178
imp 11314 89
all 11315
imp 11316 89
+ 11183 127
= 17 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11317 11323
imp 11324 89
imp 11325 89
imp 11175 11326
imp 11327 89
imp 11328 89
imp 748 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
+ 1764 952
* 59 11338
= 11339 17
imp 11340 89
imp 1826 11341
imp 11342 89
imp 11343 89
imp 11337 11344
imp 11345 89
imp 11346 89
imp 11313 11347
imp 11348 89
imp 11349 89
imp 11278 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
imp 11276 11364
imp 11365 89
imp 11272 11366
imp 11367 89
imp 10722 11368
imp 1826 11369
imp 8475 11370
imp 7888 11371
imp 8509 11372
all 11373
all 11374
all 11375
+ 7731 1
= 11377 1765
imp 11378 89
all 11379
imp 11380 89
imp 11381 1710
= 4232 1728
imp 11383 89
all 11384
imp 11385 89
+ 7723 112
= 11387 3195
= 169 10302
imp 11389 89
all 11390
imp 11391 89
imp 11392 1570
all 11393
all 11394
s 10090
* 11396 5
s 11397
= 1727 11398
imp 11399 89
all 11400
imp 11401 89
* 1 11398
+ 11403 379
= 17 11404
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
imp 11402 11409
imp 11410 89
imp 11411 89
imp 11395 11412
imp 11413 89
imp 11414 89
imp 748 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
= 577 11288
imp 11424 89
all 11425
imp 11426 89
+ 11293 127
= 17 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11427 11433
imp 11434 89
imp 11435 89
imp 11285 11436
imp 11437 89
imp 11438 89
imp 748 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 1832
imp 11448 89
imp 11449 89
imp 11423 11450
imp 11451 89
imp 11452 89
imp 11388 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 11386 11467
imp 11468 89
imp 11382 11469
imp 11470 89
imp 1930 11471
imp 1826 11472
imp 10930 11473
imp 8678 11474
imp 10906 11475
all 11476
all 11477
all 11478
all 11479
= 1857 1728
+ 7861 1
= 11482 527
imp 11483 89
all 11484
imp 11485 89
imp 11486 1710
= 1712 7167
imp 11488 89
all 11489
imp 11490 89
= 1717 4176
s 5327
= 169 11493
imp 11494 89
all 11495
imp 11496 89
imp 11497 1570
all 11498
all 11499
s 10200
* 11501 5
s 11502
= 1727 11503
imp 11504 89
all 11505
imp 11506 89
* 1 11503
+ 11508 379
= 17 11509
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 11507 11514
imp 11515 89
imp 11516 89
imp 11500 11517
imp 11518 89
imp 11519 89
imp 748 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 1835
imp 11529 89
imp 11530 89
imp 11492 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
imp 11491 11545
imp 11546 89
imp 11487 11547
imp 11548 89
imp 1930 11549
imp 1826 11550
imp 1928 11551
imp 11068 11552
imp 11481 11553
all 11554
all 11555
all 11556
all 11557
all 11558
spec 2208 1704 3269
spec 11559 804 11560
spec 11480 2479 11561
spec 11376 578 11562
spec 11265 10754 11563
spec 11129 1800 11564
spec 10966 10751 11565
= 10839 1
+ 804 379
s 11568
+ 1704 527
s 11570
= 11571 193
refl 11569
law 11573
subst 11572 11568 534 3269 11574
+ 379 527
+ 51 11576
+ 51 11577
= 1 11571
= 11571 1
+ 11577 51
+ 527 534
+ 51 11582
+ 11583 51
= 11584 1
+ 11576 51
+ 51 11586
+ 11582 51
+ 51 11588
= 11589 231
= 11588 1
+ 51 527
+ 379 11592
+ 527 231
+ 51 1712
= 11594 11595
+ 534 8
+ 5 6277
= 11597 11598
all 11599
spec 34 379 3269
spec 11600 51 11601
spec 11596 527 11602
+ 527 51
+ 379 11604
+ 534 51
+ 527 11606
= 11607 1712
+ 1 534
= 6277 11609
spec 15 527 3269
spec 11610 51 11611
refl 11605
law 11613
subst 11608 11604 11592 11612 11614
+ 11582 1
+ 527 6277
= 11616 11617
+ 534 5
+ 11619 1
= 11620 11597
all 11621
spec 23 379 3269
spec 11622 527 11623
spec 11618 51 11624
subst 11591 11605 11593 11615 11625
subst 11591 11593 11577 11603 11626
refl 11587
law 11628
subst 11590 11586 11577 11627 11629
+ 11583 1
+ 51 11616
= 11631 11632
+ 3613 1
= 11634 7442
all 11635
spec 23 51 3269
spec 11636 11576 11637
spec 11633 51 11638
subst 11585 11587 11578 11630 11639
s 11577
= 1 11584
+ 11577 0
s 11643
+ 11583 0
s 11645
= 11646 193
add0 11577
law 11648
refl 11644
law 11650
subst 11647 11643 11577 11649 11651
addS 11577 0
law 11653
subst 11585 11644 11641 11652 11654
refl 11581
law 11656
subst 11642 11581 11641 11655 11657
= 11570 1
+ 11592 379
+ 51 534
+ 11661 527
= 11662 1
+ 51 7496
+ 51 10688
= 11665 231
spec 11610 379 11611
refl 11664
law 11668
subst 11666 7496 11576 11667 11669
+ 11661 1
+ 51 6277
= 11671 11672
spec 11636 527 11637
spec 11673 379 11674
subst 11663 11664 11577 11670 11675
+ 1 527
= 11570 11677
= 1704 1
= 1 11606
= 11606 1
+ 527 0
s 11682
+ 534 0
s 11684
= 11685 193
add0 527
law 11687
refl 11683
law 11689
subst 11686 11682 527 11688 11690
addS 527 0
law 11692
subst 11681 11683 804 11691 11693
refl 11604
law 11695
subst 11680 11604 804 11694 11696
subst 11679 11604 11592 11612 11697
refl 11568
law 11699
subst 11678 804 11592 11698 11700
subst 11659 11660 11577 11676 11701
subst 11572 11568 11577 11702 11574
subst 11580 11641 11581 11658 11703
subst 11580 11581 11578 11640 11704
subst 11579 11569 11578 11705 11574
+ 11592 3588
+ 11661 11592
= 11708 1
+ 527 3588
+ 51 11710
+ 534 11592
+ 51 11712
= 11713 231
= 11712 1
+ 534 231
= 11716 11672
+ 705 8
+ 5 9708
= 11718 11719
all 11720
spec 34 527 3269
spec 11721 51 11722
spec 11717 379 11723
subst 11715 11664 11577 11670 11724
refl 11711
law 11726
subst 11714 11710 11577 11725 11727
spec 11673 3588 11674
subst 11709 11711 11578 11728 11729
+ 11592 578
+ 11661 804
= 11732 11671
= 804 1
= 1712 11677
spec 15 379 3269
spec 11735 51 11736
= 1 11604
= 11604 1
= 11683 193
add0 379
law 11741
refl 3635
law 11743
subst 11740 3634 379 11742 11744
addS 379 0
law 11746
subst 11739 3635 578 11745 11747
refl 3629
law 11749
subst 11738 3629 578 11748 11750
subst 11734 3629 3588 11737 11751
refl 11731
law 11753
subst 11733 578 3588 11752 11754
+ 1 804
= 10839 11756
refl 10837
law 11758
subst 11757 804 11592 11698 11759
subst 11567 11731 11707 11755 11760
subst 11567 11707 11578 11730 11761
subst 11567 11578 11569 11706 11762
subst 11567 11569 1704 11575 11763
mp 10838 11566 11764
= 680 2231
imp 11766 89
all 11767
imp 11768 89
+ 2236 112
= 17 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
imp 11769 11775
imp 11776 89
imp 11777 89
imp 2229 11778
imp 11779 89
imp 11780 89
imp 748 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
* 2129 112
s 11790
+ 11791 1
= 11792 2381
imp 11793 89
all 11794
imp 11795 89
+ 2386 11790
= 17 11797
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
imp 11796 11802
imp 11803 89
imp 11804 89
imp 2378 11805
imp 11806 89
imp 11807 89
imp 748 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
imp 11789 11816
spec 1630 534 3269
spec 11817 17 11818
mp 2027 11819 3269
mp 10836 11765 11820
* 2000 112
s 11822
+ 11823 1
= 11824 2103
imp 11825 89
all 11826
imp 11827 89
+ 2108 11822
= 17 11829
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
imp 11828 11834
imp 11835 89
imp 11836 89
imp 2100 11837
imp 11838 89
imp 11839 89
imp 748 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 9560 11848
spec 1630 527 3269
spec 11849 5 11850
mp 2051 11851 3269
mp 10809 11821 11852
* 1866 112
s 11854
+ 11855 1
= 11856 2139
imp 11857 89
all 11858
imp 11859 89
+ 2144 11854
= 17 11861
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
imp 11860 11866
imp 11867 89
imp 11868 89
imp 2136 11869
imp 11870 89
imp 11871 89
imp 748 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 9985 11880
spec 1630 379 3269
spec 11881 1 11882
mp 9512 11883 3269
mp 10782 11853 11884
* 10754 1800
* 11886 2407
= 11887 1
* 5 10751
* 11889 127
* 804 11890
* 1800 1
* 11892 112
* 578 11893
+ 11891 11894
* 17 1800
* 11896 379
* 1704 11897
* 10754 5
* 11899 127
* 804 11900
+ 11898 11901
= 11902 1
* 804 17
* 578 17
+ 11904 11905
* 1704 112
* 804 112
+ 11907 11908
= 11909 7284
= 1 705
= 1 11570
subst 11912 11568 534 3269 11700
refl 534
law 11914
subst 11911 534 11568 11913 11915
= 11909 1
+ 3504 9628
+ 17 11918
+ 17 11919
* 11569 17
* 11571 112
= 1 11922
= 11922 1
* 11578 17
+ 51 11583
* 11926 112
= 11927 1
* 11577 17
+ 937 11929
* 11583 112
+ 1155 11931
= 11932 1
+ 17 11929
+ 112 11931
= 11935 113
= 11931 1
* 11576 17
+ 937 11938
* 11582 112
+ 1155 11940
= 11941 1
+ 17 11938
+ 112 11940
= 11944 113
= 11940 1
+ 3546 9635
+ 9617 10561
= 11948 1
+ 3504 9635
* 112 527
+ 11951 10561
+ 11951 1
= 11952 11953
refl 11950
law 11955
subst 11954 9635 9628 10566 11956
+ 1 10561
= 11948 11958
refl 11947
law 11960
subst 11959 3546 3504 9623 11961
subst 11949 11950 11918 11957 11962
* 11582 1
+ 9596 9595
= 11964 11965
* 11619 1
+ 9595 59
= 11967 11968
all 11969
spec 80 379 3269
spec 11970 527 11971
spec 11966 17 11972
subst 11946 11947 11918 11963 11973
refl 11943
law 11975
subst 11945 11938 11918 11974 11976
+ 1 11940
= 11941 11978
refl 11939
law 11980
subst 11979 937 17 5646 11981
subst 11942 11943 11919 11977 11982
* 11583 1
+ 55 11964
= 11984 11985
spec 3617 11576 3618
spec 11986 17 11987
subst 11937 11939 11919 11983 11988
refl 11934
law 11990
subst 11936 11929 11919 11989 11991
+ 1 11931
= 11932 11993
refl 11930
law 11995
subst 11994 937 17 5646 11996
subst 11933 11934 11920 11992 11997
* 11926 1
+ 55 11984
= 11999 12000
spec 3617 11577 3618
spec 12001 17 12002
subst 11928 11930 11920 11998 12003
= 11922 906
refl 11921
law 12006
subst 12005 11569 11578 11705 12007
subst 11924 11925 11920 12004 12008
subst 11923 11921 11920 12009 12007
+ 17 9628
+ 17 3504
+ 12011 12012
* 112 534
+ 112 12014
+ 112 11951
+ 12015 12016
= 12017 1
+ 9628 12012
+ 17 12019
+ 12014 12016
+ 112 12021
= 12022 113
= 12021 1
+ 9628 3504
+ 17 12025
+ 12014 11951
+ 112 12027
= 12028 113
+ 12014 1
+ 1 12014
= 12030 12031
spec 15 9628 3269
spec 12032 3504 12033
refl 12026
law 12035
subst 12029 12025 11918 12034 12036
+ 12014 113
+ 112 12030
= 12038 12039
* 127 705
+ 12041 8
+ 12041 1
+ 5 12043
= 12042 12044
all 12045
spec 34 9628 3269
spec 12046 17 12047
spec 12040 3504 12048
subst 12024 12026 11919 12037 12049
refl 12020
law 12051
subst 12023 12019 11919 12050 12052
+ 12015 1
= 12054 12039
spec 5628 9628 5629
spec 12055 12012 12056
subst 12018 12020 11920 12053 12057
+ 12011 11905
+ 12015 11908
= 12060 12054
= 11908 1
* 3588 17
* 11592 112
= 12064 1
+ 937 3546
+ 1155 9617
= 12067 1
+ 17 3546
+ 112 9617
= 12070 113
refl 12069
law 12072
subst 12071 3546 3504 9623 12073
+ 1 9617
= 12067 12075
refl 12066
law 12077
subst 12076 937 17 5646 12078
subst 12068 12069 12012 12074 12079
* 11592 1
+ 55 9596
= 12081 12082
spec 3617 379 3618
spec 12083 17 12084
subst 12065 12066 12012 12080 12085
= 11908 906
refl 11905
law 12088
subst 12087 578 3588 11752 12089
subst 12062 12063 12012 12086 12090
refl 12059
law 12092
subst 12061 11905 12012 12091 12093
+ 1 11908
= 11909 12095
= 11907 1
* 11592 17
* 11661 112
= 12099 1
+ 937 9635
+ 1155 10561
= 12102 1
+ 17 9635
+ 112 10561
= 12105 113
refl 12104
law 12107
subst 12106 9635 9628 10566 12108
= 12102 11958
refl 12101
law 12111
subst 12110 937 17 5646 12112
subst 12103 12104 12011 12109 12113
* 11661 1
+ 55 9595
= 12115 12116
spec 3617 527 3618
spec 12117 17 12118
subst 12100 12101 12011 12114 12119
= 11907 906
refl 11904
law 12122
subst 12121 804 11592 11698 12123
subst 12097 12098 12011 12120 12124
refl 11906
law 12126
subst 12096 11904 12011 12125 12127
subst 11917 12059 12013 12094 12128
subst 11917 12013 11920 12058 12129
subst 11917 11920 11921 12010 12130
subst 11910 11568 534 11916 12131
* 1704 1
+ 12133 11901
= 12134 11909
= 1 11897
+ 527 578
= 12137 534
imp 8385 1710
imp 7194 9442
imp 12140 89
imp 12141 89
imp 8392 12142
imp 12143 89
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
all 12154
imp 12155 89
imp 8390 12156
imp 12157 89
imp 12139 12158
imp 12159 89
+ 534 804
= 12161 705
* 70 379
= 12163 112
imp 10891 12164
imp 2027 12165
imp 9700 12166
imp 12162 12167
imp 9768 12168
+ 705 1704
= 12170 972
= 2694 127
imp 11019 12172
imp 7561 12173
imp 9861 12174
imp 12171 12175
imp 9835 12176
all 12177
+ 972 1901
= 12179 961
imp 11155 5965
imp 1792 12181
imp 1755 12182
imp 12180 12183
imp 9935 12184
all 12185
all 12186
imp 1826 1828
imp 8416 12188
imp 7194 12189
imp 8392 12190
imp 10059 12191
all 12192
all 12193
all 12194
imp 10073 1710
imp 10141 1832
imp 12197 89
imp 12198 89
imp 10117 12199
imp 12200 89
imp 12201 89
imp 10082 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 10080 12216
imp 12217 89
imp 12196 12218
imp 12219 89
imp 9738 1931
imp 8584 12221
imp 9714 12222
imp 12220 12223
all 12224
all 12225
all 12226
all 12227
= 10180 527
imp 12229 89
all 12230
imp 12231 89
imp 12232 1710
= 1712 1756
imp 12234 89
all 12235
imp 12236 89
= 1717 4175
imp 10227 1835
imp 12239 89
imp 12240 89
imp 12238 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
imp 12237 12255
imp 12256 89
imp 12233 12257
imp 12258 89
= 1857 1332
imp 3222 1932
imp 12260 12261
imp 12259 12262
all 12263
all 12264
all 12265
all 12266
all 12267
spec 1941 534 3269
spec 12268 527 12269
spec 12228 127 12270
spec 12195 578 12271
spec 12187 17 12272
spec 12178 5 12273
spec 12169 10751 12274
mp 12160 12275 3269
= 12161 1
subst 11912 11568 11577 11702 11700
= 12161 6277
refl 12137
law 12280
subst 12279 578 3588 11752 12281
subst 12277 11710 11577 11725 12282
subst 12277 11577 11568 12278 12283
subst 12277 11568 534 3269 12284
mp 12138 12276 12285
mp 2027 12286 3269
mp 2051 12287 3269
mp 10782 12288 11884
refl 11890
law 12290
subst 12136 11890 17 12289 12291
* 804 1
+ 11907 12293
= 12294 11909
= 1 11900
= 11568 534
imp 8444 5961
imp 8475 5969
imp 12299 89
imp 12300 89
imp 7194 12301
imp 12302 89
imp 12303 89
imp 8451 12304
imp 12305 89
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 8449 12318
imp 12319 89
imp 12298 12320
imp 12321 89
= 8540 1901
imp 12323 89
all 12324
imp 12325 89
imp 12326 1710
= 7149 972
imp 12328 89
all 12329
imp 12330 89
= 10905 1764
imp 10930 1832
imp 12333 89
imp 12334 89
imp 8584 12335
imp 12336 89
imp 12337 89
imp 12332 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
imp 12331 12352
imp 12353 89
imp 12327 12354
imp 12355 89
= 11570 705
* 10892 127
= 12358 112
imp 9985 12359
imp 10836 12360
imp 9700 12361
imp 12357 12362
imp 12356 12363
= 3179 1866
imp 12365 89
all 12366
imp 12367 89
imp 12368 9706
= 8540 961
imp 12370 89
all 12371
imp 12372 89
= 11032 1332
imp 11092 9744
imp 12375 89
imp 12376 89
imp 3222 12377
imp 12378 89
imp 12379 89
imp 12374 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 12373 12394
imp 12395 89
imp 12369 12396
imp 12397 89
+ 1901 534
= 12399 972
= 2052 127
imp 9560 12401
imp 7657 12402
imp 9861 12403
imp 12400 12404
imp 12398 12405
all 12406
= 4156 2000
imp 12408 89
all 12409
imp 12410 89
imp 12411 9773
= 3179 952
imp 12413 89
all 12414
imp 12415 89
= 11167 1756
imp 11227 9811
imp 12418 89
imp 12419 89
imp 4203 12420
imp 12421 89
imp 12422 89
imp 12417 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
imp 12416 12437
imp 12438 89
imp 12412 12439
imp 12440 89
+ 1866 705
= 12442 961
imp 11789 2695
imp 7782 12444
imp 1755 12445
imp 12443 12446
imp 12441 12447
all 12448
all 12449
= 4232 2129
imp 12451 89
all 12452
imp 12453 89
imp 12454 9873
= 4156 1764
imp 12456 89
all 12457
imp 12458 89
= 11277 1719
imp 11337 9911
imp 12461 89
imp 12462 89
imp 4274 12463
imp 12464 89
imp 12465 89
imp 12460 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
all 12478
imp 12479 89
imp 12459 12480
imp 12481 89
imp 12455 12482
imp 12483 89
imp 1826 5965
imp 8475 12485
imp 7194 12486
imp 8451 12487
imp 12484 12488
all 12489
all 12490
all 12491
= 10069 1765
imp 12493 89
all 12494
imp 12495 89
imp 12496 1710
= 4232 1332
imp 12498 89
all 12499
imp 12500 89
= 11387 3194
imp 10117 11450
imp 12503 89
imp 12504 89
imp 12502 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
imp 12501 12519
imp 12520 89
imp 12497 12521
imp 12522 89
imp 10930 1931
imp 8584 12524
imp 12332 12525
imp 12523 12526
all 12527
all 12528
all 12529
all 12530
spec 12268 804 12269
spec 12531 112 12532
spec 12492 379 12533
spec 12450 17 12534
spec 12407 1800 12535
spec 12364 1 12536
mp 12322 12537 3269
mp 12297 12538 3269
mp 2027 12539 3269
mp 10809 12540 11852
mp 9512 12541 3269
refl 11893
law 12543
subst 12296 11893 17 12542 12544
subst 12295 17 11893 12545 12127
subst 12135 17 11890 12292 12546
subst 11903 11906 10754 12132 12547
* 1 3330
* 5 1520
* 1 12550
* 5 3398
* 1 12552
* 5 11951
* 1 12554
* 1 3502
* 5 3343
* 1 12557
* 127 3397
* 5 12559
* 1 12560
* 127 527
* 5 12562
* 1 12563
+ 12561 12564
+ 12558 12565
+ 12556 12566
+ 12555 12567
+ 12553 12568
+ 12551 12569
+ 12549 12570
= 1 11902
+ 12553 12555
+ 12551 12573
+ 12549 12574
+ 12567 12575
* 17 3397
* 5 12577
* 527 534
* 379 12579
* 17 12580
* 5 12581
* 379 534
* 17 12583
* 5 12584
+ 12582 12585
+ 12578 12586
+ 9608 12587
* 5 3342
* 17 12562
* 5 12590
* 127 12579
* 17 12592
* 5 12593
* 127 534
* 17 12595
* 5 12596
+ 12594 12597
+ 12591 12598
+ 12589 12599
+ 12588 12600
= 12601 1
+ 12555 12566
+ 12553 12603
+ 12551 12604
+ 12549 12605
+ 12556 12606
+ 12597 12587
+ 12594 12608
+ 12591 12609
+ 12589 12610
+ 9608 12611
= 12612 1
+ 12556 12605
+ 12549 12614
+ 9608 12610
+ 12589 12616
+ 12589 1
= 12617 12618
= 12616 1
+ 12556 12604
+ 12551 12621
+ 9608 12609
+ 12591 12623
+ 12591 1
= 12624 12625
= 12623 1
+ 12556 12603
+ 12553 12628
+ 9608 12608
+ 12594 12630
+ 12594 1
= 12631 12632
+ 12597 1
+ 9608 12634
+ 9608 1
+ 12597 12636
= 12635 12637
* 17 11951
+ 12639 8
+ 12639 1
+ 5 12641
= 12640 12642
all 12643
spec 34 12556 3269
spec 12644 12555 12645
spec 12638 12566 12646
refl 12629
law 12648
subst 12633 12628 12568 12647 12649
+ 9608 12632
+ 12594 12636
= 12651 12652
spec 12644 12553 12645
spec 12653 12603 12654
subst 12627 12629 12569 12650 12655
refl 12622
law 12657
subst 12626 12621 12569 12656 12658
+ 9608 12625
+ 12591 12636
= 12660 12661
spec 12644 12551 12645
spec 12662 12604 12663
subst 12620 12622 12570 12659 12664
refl 12615
law 12666
subst 12619 12614 12570 12665 12667
+ 9608 12618
+ 12589 12636
= 12669 12670
spec 12644 12549 12645
spec 12671 12605 12672
subst 12613 12615 12571 12668 12673
+ 12566 12575
+ 12556 12675
+ 12587 12600
+ 9608 12677
= 12678 12636
= 12677 1
+ 12555 12565
+ 12553 12681
+ 12551 12682
+ 12549 12683
+ 12558 12684
+ 12597 12586
+ 12594 12686
+ 12591 12687
+ 12589 12688
+ 12578 12689
= 12690 1
+ 12558 12683
+ 12549 12692
+ 12578 12688
+ 12589 12694
= 12695 12618
= 12694 1
+ 12558 12682
+ 12551 12698
+ 12578 12687
+ 12591 12700
= 12701 12625
= 12700 1
+ 12558 12681
+ 12553 12704
+ 12578 12686
+ 12594 12706
= 12707 12632
+ 12578 12634
+ 12578 1
+ 12597 12710
= 12709 12711
* 112 12579
* 17 12713
+ 12714 8
+ 12714 1
+ 5 12716
= 12715 12717
all 12718
spec 34 12558 3269
spec 12719 12555 12720
spec 12712 12565 12721
refl 12705
law 12723
subst 12708 12704 12603 12722 12724
+ 12578 12632
+ 12594 12710
= 12726 12727
spec 12719 12553 12720
spec 12728 12681 12729
subst 12703 12705 12604 12725 12730
refl 12699
law 12732
subst 12702 12698 12604 12731 12733
+ 12578 12625
+ 12591 12710
= 12735 12736
spec 12719 12551 12720
spec 12737 12682 12738
subst 12697 12699 12605 12734 12739
refl 12693
law 12741
subst 12696 12692 12605 12740 12742
+ 12578 12618
+ 12589 12710
= 12744 12745
spec 12719 12549 12720
spec 12746 12683 12747
subst 12691 12693 12606 12743 12748
+ 12565 12575
+ 12558 12750
+ 12586 12600
+ 12578 12752
= 12753 12710
= 12752 1
+ 12555 12564
+ 12553 12756
+ 12551 12757
+ 12549 12758
+ 12561 12759
+ 12597 12585
+ 12594 12761
+ 12591 12762
+ 12589 12763
+ 12582 12764
= 12765 1
+ 12561 12758
+ 12549 12767
+ 12582 12763
+ 12589 12769
= 12770 12618
= 12769 1
+ 12561 12757
+ 12551 12773
+ 12582 12762
+ 12591 12775
= 12776 12625
= 12775 1
+ 12561 12756
+ 12553 12779
+ 12582 12761
+ 12594 12781
= 12782 12632
+ 12582 12634
+ 12582 1
+ 12597 12785
= 12784 12786
* 534 705
* 527 12788
* 112 12789
* 17 12790
+ 12791 8
+ 12791 1
+ 5 12793
= 12792 12794
all 12795
spec 34 12561 3269
spec 12796 12555 12797
spec 12787 12564 12798
refl 12780
law 12800
subst 12783 12779 12681 12799 12801
+ 12582 12632
+ 12594 12785
= 12803 12804
spec 12796 12553 12797
spec 12805 12756 12806
subst 12778 12780 12682 12802 12807
refl 12774
law 12809
subst 12777 12773 12682 12808 12810
+ 12582 12625
+ 12591 12785
= 12812 12813
spec 12796 12551 12797
spec 12814 12757 12815
subst 12772 12774 12683 12811 12816
refl 12768
law 12818
subst 12771 12767 12683 12817 12819
+ 12582 12618
+ 12589 12785
= 12821 12822
spec 12796 12549 12797
spec 12823 12758 12824
subst 12766 12768 12684 12820 12825
+ 12564 12575
+ 12561 12827
+ 12585 12600
+ 12582 12829
= 12830 12785
= 12829 1
+ 12564 12574
+ 12549 12833
+ 12585 12599
+ 12589 12835
= 12836 12618
= 12835 1
+ 12564 12573
+ 12551 12839
+ 12585 12598
+ 12591 12841
= 12842 12625
= 12841 1
+ 12564 12555
+ 12553 12845
+ 12585 12597
+ 12594 12847
= 12848 12632
+ 12585 1
+ 1 12585
= 12850 12851
spec 15 12564 3269
spec 12852 12555 12853
refl 12846
law 12855
subst 12849 12845 12756 12854 12856
+ 12585 12632
+ 12594 12850
= 12858 12859
* 527 705
* 112 12861
* 17 12862
+ 12863 8
+ 12863 1
+ 5 12865
= 12864 12866
all 12867
spec 34 12564 3269
spec 12868 12553 12869
spec 12860 12555 12870
subst 12844 12846 12757 12857 12871
refl 12840
law 12873
subst 12843 12839 12757 12872 12874
+ 12585 12625
+ 12591 12850
= 12876 12877
spec 12868 12551 12869
spec 12878 12573 12879
subst 12838 12840 12758 12875 12880
refl 12834
law 12882
subst 12837 12833 12758 12881 12883
+ 12585 12618
+ 12589 12850
= 12885 12886
spec 12868 12549 12869
spec 12887 12574 12888
subst 12832 12834 12759 12884 12889
refl 12828
law 12891
subst 12831 12827 12759 12890 12892
+ 12586 1
+ 12582 12850
= 12894 12895
+ 12791 5
+ 12897 1
= 12898 12792
all 12899
spec 23 12561 3269
spec 12900 12564 12901
spec 12896 12575 12902
subst 12755 12828 12760 12893 12903
subst 12755 12760 12684 12826 12904
refl 12751
law 12906
subst 12754 12750 12684 12905 12907
+ 12587 1
+ 12578 12894
= 12909 12910
+ 12714 5
+ 12912 1
= 12913 12715
all 12914
spec 23 12558 3269
spec 12915 12565 12916
spec 12911 12575 12917
subst 12680 12751 12685 12908 12918
subst 12680 12685 12606 12749 12919
refl 12676
law 12921
subst 12679 12675 12606 12920 12922
+ 12588 1
+ 9608 12909
= 12924 12925
+ 12639 5
+ 12927 1
= 12928 12640
all 12929
spec 23 12556 3269
spec 12930 12566 12931
spec 12926 12575 12932
subst 12602 12676 12607 12923 12933
subst 12602 12607 12571 12674 12934
+ 12567 11894
+ 12588 11901
= 12937 12924
= 11901 1
+ 12549 12555
* 3588 12940
+ 12589 12597
* 11592 12942
= 12943 1
+ 12551 12553
+ 12940 12945
+ 12591 12594
+ 12942 12947
= 12948 1
+ 12555 12945
+ 12549 12950
+ 12597 12947
+ 12589 12952
= 12953 12618
= 12952 1
+ 12555 12553
+ 12551 12956
+ 12597 12594
+ 12591 12958
= 12959 12625
+ 1 12597
= 12634 12961
spec 15 12555 3269
spec 12962 12553 12963
refl 12957
law 12965
subst 12960 12956 12573 12964 12966
+ 12597 12625
+ 12591 12634
= 12968 12969
* 379 705
* 112 12971
* 17 12972
+ 12973 8
+ 12973 1
+ 5 12975
= 12974 12976
all 12977
spec 34 12555 3269
spec 12978 12551 12979
spec 12970 12553 12980
subst 12955 12957 12574 12967 12981
refl 12951
law 12983
subst 12954 12950 12574 12982 12984
+ 12942 1
+ 12589 12634
= 12986 12987
* 17 1520
+ 12989 5
+ 12990 1
+ 12989 8
= 12991 12992
all 12993
spec 23 12549 3269
spec 12994 12555 12995
spec 12988 12945 12996
subst 12949 12951 12575 12985 12997
* 51 12940
* 379 12940
+ 12999 13000
* 51 12942
* 527 12942
+ 13002 13003
= 13004 1
+ 12940 13000
+ 12942 13003
= 13007 12986
= 13003 1
* 379 12549
* 379 12555
+ 13010 13011
* 527 12589
* 527 12597
+ 13013 13014
= 13015 1
+ 12551 13011
+ 12591 13014
= 13018 12625
= 13014 1
* 379 12554
* 1 13021
* 527 12596
* 5 13023
= 13024 59
= 13023 1
* 379 11951
* 5 13027
* 527 12595
* 17 13029
= 13030 70
= 13029 1
* 1520 527
* 12562 1
* 127 9596
= 13034 13035
spec 3537 379 3538
spec 13036 527 13037
* 379 112
* 13039 527
* 527 127
* 13041 534
= 13042 10550
spec 9621 112 9622
refl 13040
law 13045
subst 13043 13039 1520 13044 13046
= 1 13042
* 13041 1
* 527 3508
= 13049 13050
spec 9649 112 9650
spec 13051 527 13052
subst 13048 13040 13027 13053 13046
subst 13032 13040 13033 13047 13054
subst 13032 13033 3398 13038 13055
refl 13028
law 13057
subst 13031 13027 3398 13056 13058
* 1407 11951
spec 9631 11951 9632
* 3533 11951
* 9635 12595
* 1 12595
= 13063 13064
refl 13062
law 13066
subst 13065 3533 1407 9638 13067
= 1 13063
spec 9645 11951 9651
subst 13069 13062 13021 13070 13067
subst 13026 13062 13060 13068 13071
subst 13026 13060 13028 13061 13072
subst 13026 13028 12552 13059 13073
refl 13022
law 13075
subst 13025 13021 12552 13074 13076
* 3520 12554
* 753 1
* 5 9596
= 13079 13080
spec 86 1 3269
spec 85 379 13082
spec 13081 12554 13083
* 3549 12554
* 4380 12596
* 1 12596
= 13086 13087
spec 9621 1 9622
refl 13085
law 13090
subst 13088 3549 3520 13089 13091
= 1 13086
spec 9649 1 9650
spec 4383 12554 13094
subst 13093 13085 13011 13095 13091
subst 13020 13085 13078 13092 13096
subst 13020 13078 13022 13084 13097
subst 13020 13022 12553 13077 13098
refl 13017
law 13100
subst 13019 13011 12553 13099 13101
+ 1 13014
= 13015 13103
= 13013 1
* 379 3330
* 1 13106
* 527 3342
* 5 13108
= 13109 59
= 13108 1
* 5 13039
* 17 13041
= 13113 70
refl 13112
law 13115
subst 13114 13039 1520 13044 13116
* 1407 112
spec 9631 112 9632
* 3533 112
* 9635 127
= 13121 3522
refl 13120
law 13123
subst 13122 3533 1407 9638 13124
= 1 13121
spec 9645 112 9651
subst 13126 13120 13106 13127 13124
subst 13111 13120 13118 13125 13128
subst 13111 13118 13112 13119 13129
subst 13111 13112 12550 13117 13130
refl 13107
law 13132
subst 13110 13106 12550 13131 13133
* 3520 3330
spec 13081 3330 13083
* 3549 3330
* 4380 3342
* 1 3342
= 13138 13139
refl 13137
law 13141
subst 13140 3549 3520 13089 13142
= 1 13138
spec 4383 3330 13094
subst 13144 13137 13010 13145 13142
subst 13105 13137 13135 13143 13146
subst 13105 13135 13107 13136 13147
subst 13105 13107 12551 13134 13148
refl 13012
law 13150
subst 13104 13010 12551 13149 13151
subst 13016 13017 12945 13102 13152
* 527 12618
+ 13013 9596
= 13154 13155
* 534 8
+ 1286 9595
= 13157 13158
all 13159
spec 74 379 3269
spec 13160 12549 13161
spec 13156 12555 13162
subst 13009 13012 12945 13153 13163
refl 13006
law 13165
subst 13008 13000 12945 13164 13166
+ 1 13003
= 13004 13168
= 13002 1
* 51 12549
* 51 12555
+ 13171 13172
* 51 12589
* 51 12597
+ 13174 13175
= 13176 1
+ 12549 13172
+ 12589 13175
= 13179 12618
spec 56 12555 3269
refl 13178
law 13182
subst 13180 13172 12555 13181 13183
+ 1 13175
= 13176 13185
spec 56 12549 3269
refl 13173
law 13188
subst 13186 13171 12549 13187 13189
subst 13177 13178 12940 13184 13190
* 51 12618
+ 13174 55
= 13192 13193
spec 3729 12549 3730
spec 13194 12555 13195
subst 13170 13173 12940 13191 13196
refl 13001
law 13198
subst 13169 12999 12940 13197 13199
subst 13005 13006 12946 13167 13200
spec 12083 12940 12084
subst 12944 13001 12946 13201 13202
subst 12944 12946 12575 12998 13203
* 3588 11893
* 11592 11900
= 13206 12081
= 11900 1
* 1 753
+ 64 13209
* 13210 112
* 5 10571
+ 9612 13212
* 13213 127
= 13214 1
* 64 112
* 13209 112
+ 13216 13217
* 9612 127
* 13212 127
+ 13219 13220
= 13221 1
+ 12549 13217
+ 12589 13220
= 13224 12618
= 13220 1
* 753 112
* 1 13227
* 10571 127
* 5 13229
= 13230 59
= 13229 1
* 5 9617
* 534 127
* 17 13234
= 13235 70
spec 10564 112 10565
refl 13233
law 13238
subst 13236 9617 11951 13237 13239
spec 10574 112 10575
subst 13232 13233 12554 13240 13241
refl 13228
law 13243
subst 13231 13227 12554 13242 13244
* 13212 1
* 5 10572
= 13246 13247
spec 85 753 13082
spec 13248 112 13249
subst 13226 13228 12555 13245 13250
refl 13223
law 13252
subst 13225 13217 12555 13251 13253
+ 1 13220
= 13221 13255
* 9612 1
* 5 70
= 13257 13258
spec 85 5 13082
spec 13259 112 13260
refl 13218
law 13262
subst 13256 13216 12549 13261 13263
subst 13222 13223 12940 13254 13264
* 13213 1
+ 13257 13246
= 13266 13267
+ 7318 5
* 13269 1
+ 9665 59
= 13270 13271
all 13272
spec 80 64 3269
spec 13273 13209 13274
spec 13268 112 13275
subst 13215 13218 12940 13265 13276
= 11900 3522
= 11899 1
+ 5 753
* 13280 1
+ 17 10571
* 13282 5
= 13283 1
+ 59 13079
* 10571 5
+ 69 13286
= 13287 1
+ 64 13079
+ 9612 13286
+ 9612 1
= 13290 13291
= 13286 1
* 5 9620
* 17 809
= 13295 1
* 64 527
spec 13259 527 13260
* 69 534
= 13299 10550
= 70 3583
spec 66 5 3269
spec 13301 1 13302
refl 2694
law 13304
subst 13300 59 64 13303 13305
= 1 13299
spec 3514 1 3515
spec 84 527 13308
subst 13307 2694 13294 13309 13305
subst 13296 2694 13297 13306 13310
subst 13296 13297 13209 13298 13311
* 17 1286
= 13313 70
spec 10564 1 10565
refl 13080
law 13316
subst 13314 9596 9620 13315 13317
spec 10574 1 10575
subst 13293 13080 13294 13318 13319
subst 13293 13294 13209 13312 13320
refl 13289
law 13322
subst 13292 13079 13209 13321 13323
+ 1 13286
= 13287 13325
refl 13285
law 13327
subst 13326 59 64 13303 13328
subst 13288 13289 13210 13324 13329
* 13282 1
+ 70 10572
= 13331 13332
spec 8161 753 8162
spec 13333 1 13334
subst 13284 13285 13210 13330 13335
= 11899 64
= 10754 1
* 11592 5
* 11661 17
= 13340 1
+ 734 4380
+ 937 10578
= 13343 1
+ 5 4380
+ 17 10578
= 13346 25
refl 13345
law 13348
subst 13347 4380 753 10581 13349
+ 1 10578
= 13343 13351
refl 13342
law 13353
subst 13352 734 5 4120 13354
subst 13344 13345 13280 13350 13355
spec 12117 5 12118
subst 13341 13342 13280 13356 13357
= 10754 3583
refl 1800
law 13360
subst 13359 804 11592 11698 13361
subst 13338 13339 13280 13358 13362
refl 11892
law 13364
subst 13337 1800 13280 13363 13365
subst 13279 13281 13210 13336 13366
subst 13278 11892 13210 13367 12544
subst 13208 13211 12940 13277 13368
refl 13205
law 13370
subst 13207 11893 12940 13369 13371
* 1 11900
= 11901 13373
refl 11894
law 13375
subst 13374 578 3588 11752 13376
subst 12939 13205 12941 13372 13377
subst 12939 12941 12575 13204 13378
refl 12936
law 13380
subst 12938 11894 12575 13379 13381
+ 1 11901
= 11902 13383
= 11898 1
+ 12556 12558
* 11592 13386
+ 9608 12578
* 11661 13388
= 13389 1
+ 13386 12565
+ 13388 1
+ 9608 12710
= 13392 13393
spec 12930 12558 12931
spec 13394 12565 13395
* 51 13386
* 527 13386
+ 13397 13398
* 51 13388
* 534 13388
+ 13400 13401
= 13402 1
+ 13386 13398
+ 13388 13401
= 13405 13392
= 13401 1
+ 12564 12561
spec 12852 12561 12853
* 527 12556
* 527 12558
+ 13410 13411
* 534 9608
* 534 12578
+ 13413 13414
= 13415 1
+ 12564 13411
+ 12585 13414
= 13418 12850
= 13414 1
* 527 12557
* 1 13421
* 534 12577
* 5 13423
= 13424 59
= 13423 1
* 527 3343
* 5 13427
* 534 3397
* 17 13429
= 13430 70
= 13429 1
* 527 379
* 127 13433
* 534 527
* 379 13435
= 13436 3549
spec 10564 379 10565
refl 13434
law 13439
subst 13437 13433 3397 13438 13440
* 12562 379
* 12583 1
* 379 9595
= 13443 13444
spec 4384 527 4385
spec 13445 379 13446
* 13041 379
* 534 379
* 13449 527
= 13450 9620
spec 10564 127 10565
refl 13448
law 13453
subst 13451 13041 12562 13452 13454
= 1 13450
* 13449 1
* 534 3549
= 13457 13458
spec 10593 127 10594
spec 13459 379 13460
subst 13456 13448 13427 13461 13454
subst 13432 13448 13442 13455 13462
subst 13432 13442 13434 13447 13463
subst 13432 13434 12559 13441 13464
refl 13428
law 13466
subst 13431 13427 12559 13465 13467
* 753 3343
spec 10574 3343 10575
* 4380 3343
* 10578 3397
* 1 3397
= 13472 13473
refl 13471
law 13475
subst 13474 4380 753 10581 13476
= 1 13472
spec 10588 3343 10595
subst 13478 13471 13421 13479 13476
subst 13426 13471 13469 13477 13480
subst 13426 13469 13428 13470 13481
subst 13426 13428 12560 13468 13482
refl 13422
law 13484
subst 13425 13421 12560 13483 13485
* 9620 12557
* 809 1
* 5 9595
= 13488 13489
spec 85 527 13082
spec 13490 12557 13491
* 9596 12557
* 1286 12577
* 1 12577
= 13494 13495
refl 13493
law 13497
subst 13496 9596 9620 13315 13498
= 1 13494
spec 10593 1 10594
spec 9648 12557 13501
subst 13500 13493 13411 13502 13498
subst 13420 13493 13487 13499 13503
subst 13420 13487 13422 13492 13504
subst 13420 13422 12561 13486 13505
refl 13417
law 13507
subst 13419 13411 12561 13506 13508
+ 1 13414
= 13415 13510
= 13413 1
* 527 3502
* 1 13513
* 534 3504
* 5 13515
= 13516 59
= 13515 1
* 5 13041
* 17 13449
= 13520 70
refl 13519
law 13522
subst 13521 13041 12562 13452 13523
* 753 127
spec 10574 127 10575
* 4380 127
* 10578 379
= 13528 3520
refl 13527
law 13530
subst 13529 4380 753 10581 13531
= 1 13528
spec 10588 127 10595
subst 13533 13527 13513 13534 13531
subst 13518 13527 13525 13532 13535
subst 13518 13525 13519 13526 13536
subst 13518 13519 12563 13524 13537
refl 13514
law 13539
subst 13517 13513 12563 13538 13540
* 9620 3502
spec 13490 3502 13491
* 9596 3502
* 1286 3504
* 1 3504
= 13545 13546
refl 13544
law 13548
subst 13547 9596 9620 13315 13549
= 1 13545
spec 9648 3502 13501
subst 13551 13544 13410 13552 13549
subst 13512 13544 13542 13550 13553
subst 13512 13542 13514 13543 13554
subst 13512 13514 12564 13541 13555
refl 13412
law 13557
subst 13511 13410 12564 13556 13558
subst 13416 13417 13408 13509 13559
* 534 12636
+ 13413 9595
= 13561 13562
* 705 8
* 705 1
+ 10589 13565
= 13564 13566
all 13567
spec 74 527 3269
spec 13568 12556 13569
spec 13563 12558 13570
subst 13407 13412 13408 13560 13571
subst 13407 13408 12565 13409 13572
refl 13404
law 13574
subst 13406 13398 12565 13573 13575
+ 1 13401
= 13402 13577
= 13400 1
* 51 12556
* 51 12558
+ 13580 13581
* 51 9608
* 51 12578
+ 13583 13584
= 13585 1
+ 12556 13581
+ 9608 13584
= 13588 12636
spec 56 12558 3269
refl 13587
law 13591
subst 13589 13581 12558 13590 13592
+ 1 13584
= 13585 13594
spec 56 12556 3269
refl 13582
law 13597
subst 13595 13580 12556 13596 13598
subst 13586 13587 13386 13593 13599
* 51 12636
+ 13583 55
= 13601 13602
spec 3729 12556 3730
spec 13603 12558 13604
subst 13579 13582 13386 13600 13605
refl 13399
law 13607
subst 13578 13397 13386 13606 13608
subst 13403 13404 13391 13576 13609
spec 12117 13386 12118
subst 13390 13399 13391 13610 13611
subst 13390 13391 12567 13396 13612
* 11592 11890
* 11661 11897
= 13615 12115
= 11897 1
* 1 1407
+ 64 13618
* 13619 127
+ 9612 10546
* 13621 379
= 13622 1
* 64 127
* 13618 127
+ 13624 13625
* 10546 379
+ 9664 13627
= 13628 1
+ 12556 13625
+ 9608 13627
= 13631 12636
= 13627 1
* 1407 127
* 1 13634
* 9628 379
* 5 13636
= 13637 59
= 13636 1
* 5 3593
* 17 13433
= 13641 70
spec 9621 127 9622
refl 13640
law 13644
subst 13642 3593 3343 13643 13645
spec 9631 127 9632
subst 13639 13640 12557 13646 13647
refl 13635
law 13649
subst 13638 13634 12557 13648 13650
* 10546 1
* 5 9629
= 13652 13653
spec 85 1407 13082
spec 13654 127 13655
subst 13633 13635 12558 13651 13656
refl 13630
law 13658
subst 13632 13625 12558 13657 13659
+ 1 13627
= 13628 13661
spec 13259 127 13260
refl 13626
law 13664
subst 13662 13624 12556 13663 13665
subst 13629 13630 13386 13660 13666
* 13621 1
+ 13257 13652
= 13668 13669
spec 13273 13618 13274
spec 13670 127 13671
subst 13623 13626 13386 13667 13672
= 11897 3520
= 11896 1
+ 1 3520
* 5 13676
* 17 13280
= 13678 1
* 5 3520
+ 59 13680
* 17 753
+ 69 13682
= 13683 1
+ 64 13680
+ 9612 13682
= 13686 13291
= 13682 1
* 64 379
spec 13259 379 13260
= 9600 9620
refl 2052
law 13692
subst 13691 59 64 13303 13693
= 1 9600
spec 84 379 13308
subst 13695 2052 13680 13696 13693
subst 13688 2052 13689 13694 13697
subst 13688 13689 13618 13690 13698
refl 13685
law 13700
subst 13687 13680 13618 13699 13701
+ 1 13682
= 13683 13703
refl 13681
law 13705
subst 13704 59 64 13303 13706
subst 13684 13685 13619 13702 13707
spec 6346 1 6347
spec 72 3520 13709
subst 13679 13681 13619 13708 13710
= 11896 70
= 1800 1
= 13339 1
= 13342 1
+ 1 3549
= 13345 8
refl 13716
law 13718
subst 13717 3549 3520 13089 13719
+ 1 4380
= 13342 13721
refl 3611
law 13723
subst 13722 55 1 7242 13724
subst 13715 13716 13676 13720 13725
spec 12083 1 12084
subst 13714 3611 13676 13726 13727
= 1800 64
refl 10751
law 13730
subst 13729 578 3588 11752 13731
subst 13713 3610 13676 13728 13732
refl 11889
law 13734
subst 13712 10751 13676 13733 13735
subst 13675 13677 13619 13711 13736
subst 13674 11889 13619 13737 12291
subst 13617 13620 13386 13673 13738
refl 13614
law 13740
subst 13616 11890 13386 13739 13741
* 1 11897
= 11898 13743
refl 11891
law 13745
subst 13744 804 11592 11698 13746
subst 13385 13614 13387 13742 13747
subst 13385 13387 12567 13613 13748
refl 11895
law 13750
subst 13384 11891 12567 13749 13751
subst 11903 12936 12576 13382 13752
subst 11903 12576 12571 12935 13753
subst 12572 11895 12571 13754 13751
* 5 3397
* 1 13756
+ 13757 13209
+ 13618 13758
+ 64 13759
+ 112 127
* 13760 13761
* 17 12579
* 5 13763
+ 13764 13212
+ 10546 13765
+ 9612 13766
+ 127 379
* 13767 13768
= 13769 1
+ 12549 12556
+ 13771 12605
+ 12589 9608
+ 13773 12610
= 13774 1
+ 13773 1
= 13776 12670
spec 12994 12556 12995
spec 13777 12605 13778
subst 13775 12615 12571 12668 13779
* 64 13761
* 13759 13761
+ 13781 13782
* 9612 13768
* 13766 13768
+ 13784 13785
= 13786 1
+ 13771 13782
+ 13773 13785
= 13789 13776
= 13785 1
+ 12551 12558
+ 13792 12682
+ 12591 12578
+ 13794 12687
= 13795 1
+ 13794 1
= 13797 12736
* 112 12583
* 17 13799
+ 13800 5
+ 13801 1
+ 13800 8
= 13802 13803
all 13804
spec 23 12551 3269
spec 13805 12558 13806
spec 13798 12682 13807
subst 13796 12699 12605 12734 13808
* 13618 13761
* 13758 13761
+ 13810 13811
* 10546 13768
* 13765 13768
+ 13813 13814
= 13815 1
+ 13792 13811
+ 13794 13814
= 13818 13797
= 13814 1
+ 12553 12561
+ 13821 12756
+ 12594 12582
+ 13823 12761
= 13824 1
+ 13823 1
= 13826 12804
* 379 12788
* 112 13828
* 17 13829
+ 13830 5
+ 13831 1
+ 13830 8
= 13832 13833
all 13834
spec 23 12553 3269
spec 13835 12561 13836
spec 13827 12756 13837
subst 13825 12780 12682 12802 13838
* 13757 13761
* 13209 13761
+ 13840 13841
* 13764 13768
* 13212 13768
+ 13843 13844
= 13845 1
+ 13821 13841
+ 13823 13844
= 13848 13826
= 13844 1
* 13209 127
+ 13217 13851
* 13212 379
+ 13220 13853
= 13854 1
+ 12555 13851
+ 12597 13853
= 13857 12634
= 13853 1
* 1 13525
* 10571 379
* 5 13861
= 13862 59
= 13861 1
subst 13864 13519 12563 13524 13526
refl 13860
law 13866
subst 13863 13525 12563 13865 13867
spec 13248 127 13249
subst 13859 13860 12564 13868 13869
refl 13856
law 13871
subst 13858 13851 12564 13870 13872
+ 1 13853
= 13854 13874
refl 13852
law 13876
subst 13875 13217 12555 13251 13877
subst 13855 13856 12756 13873 13878
* 13212 128
+ 13220 13246
= 13880 13881
* 112 705
* 17 13883
* 13884 8
* 13884 5
* 13884 1
+ 13886 13887
= 13885 13888
all 13889
spec 74 13209 3269
spec 13890 112 13891
spec 13882 127 13892
subst 13850 13852 12756 13879 13893
refl 13847
law 13895
subst 13849 13841 12756 13894 13896
+ 1 13844
= 13845 13898
= 13843 1
* 13757 112
* 13757 127
+ 13901 13902
* 13764 127
* 13764 379
+ 13904 13905
= 13906 1
+ 12553 13902
+ 12594 13905
= 13909 12632
= 13905 1
* 13756 127
* 1 13912
* 13763 379
* 5 13914
= 13915 59
= 13914 1
* 3397 127
* 5 13918
* 12579 379
* 17 13920
= 13921 70
= 13920 1
* 379 12562
* 527 12583
= 13925 1
* 3343 527
* 379 9596
= 4023 13928
spec 4384 379 4385
spec 13929 527 13930
* 3593 527
* 13433 534
= 13933 10550
refl 13932
law 13935
subst 13934 3593 3343 13643 13936
= 1 13933
* 13433 1
* 527 3549
= 13939 13940
spec 9649 127 9650
spec 13941 527 13942
subst 13938 13932 13924 13943 13936
subst 13926 13932 13927 13937 13944
subst 13926 13927 12559 13931 13945
* 379 13041
* 527 13449
= 13948 9596
refl 13947
law 13950
subst 13949 13041 12562 13452 13951
* 12579 1
* 527 9595
= 13953 13954
spec 9649 527 9650
spec 13955 127 13956
subst 13923 13947 13924 13952 13957
subst 13923 13924 12559 13946 13958
refl 13919
law 13960
subst 13922 13918 12559 13959 13961
* 13763 1
* 17 13953
= 13963 13964
spec 3514 3397 3515
spec 13965 127 13966
subst 13917 13919 12560 13962 13967
refl 13913
law 13969
subst 13916 13912 12560 13968 13970
* 13764 1
* 5 13963
= 13972 13973
spec 85 13756 13082
spec 13974 127 13975
subst 13911 13913 12561 13971 13976
refl 13908
law 13978
subst 13910 13902 12561 13977 13979
+ 1 13905
= 13906 13981
= 13904 1
* 13756 112
* 1 13984
* 13763 127
* 5 13986
= 13987 59
= 13986 1
* 3397 112
* 5 13990
* 12579 127
* 17 13992
= 13993 70
= 13992 1
* 379 9617
* 527 13234
= 13997 9596
refl 13996
law 13999
subst 13998 9617 11951 13237 14000
spec 13955 112 13956
subst 13995 13996 13027 14001 14002
subst 13995 13027 3398 13056 14003
refl 13991
law 14005
subst 13994 13990 3398 14004 14006
spec 13965 112 13966
subst 13989 13991 12552 14007 14008
refl 13985
law 14010
subst 13988 13984 12552 14009 14011
spec 13974 112 13975
subst 13983 13985 12553 14012 14013
refl 13903
law 14015
subst 13982 13901 12553 14014 14016
subst 13907 13908 13821 13980 14017
* 13764 128
+ 13904 13972
= 14019 14020
* 112 12788
* 17 14022
* 14023 8
* 14023 5
* 14023 1
+ 14025 14026
= 14024 14027
all 14028
spec 74 13757 3269
spec 14029 112 14030
spec 14021 127 14031
subst 13900 13903 13821 14018 14032
refl 13842
law 14034
subst 13899 13840 13821 14033 14035
subst 13846 13847 13822 13897 14036
* 13765 1
+ 13972 13246
= 14038 14039
+ 14023 5
* 14041 1
+ 14026 59
= 14042 14043
all 14044
spec 80 13757 3269
spec 14045 13209 14046
spec 14040 13761 14047
subst 13820 13842 13822 14037 14048
subst 13820 13822 12682 13839 14049
refl 13817
law 14051
subst 13819 13811 12682 14050 14052
+ 1 13814
= 13815 14054
= 13813 1
* 13618 112
+ 14057 13625
* 10546 127
+ 14059 13627
= 14060 1
+ 12551 13625
+ 12591 13627
= 14063 12625
refl 14062
law 14065
subst 14064 13625 12558 13657 14066
= 14060 13661
= 14059 1
* 1 13118
* 9628 127
* 5 14071
= 14072 59
= 14071 1
subst 14074 13112 12550 13117 13119
refl 14070
law 14076
subst 14073 13118 12550 14075 14077
spec 13654 112 13655
subst 14069 14070 12551 14078 14079
refl 14058
law 14081
subst 14068 14057 12551 14080 14082
subst 14061 14062 13792 14067 14083
* 10546 128
+ 14059 13652
= 14085 14086
* 17 12014
* 14088 8
* 14088 5
* 14088 1
+ 14090 14091
= 14089 14092
all 14093
spec 74 13618 3269
spec 14094 112 14095
spec 14087 127 14096
subst 14056 14058 13792 14084 14097
refl 13812
law 14099
subst 14055 13810 13792 14098 14100
subst 13816 13817 13793 14053 14101
* 13766 1
+ 13652 14038
= 14103 14104
+ 14088 5
* 14106 1
+ 14091 59
= 14107 14108
all 14109
spec 80 13618 3269
spec 14110 13758 14111
spec 14105 13761 14112
subst 13791 13812 13793 14102 14113
subst 13791 13793 12605 13809 14114
refl 13788
law 14116
subst 13790 13782 12605 14115 14117
+ 1 13785
= 13786 14119
= 13784 1
+ 13216 13624
+ 13219 9664
= 14123 1
+ 12549 13624
+ 12589 9664
= 14126 12618
refl 14125
law 14128
subst 14127 13624 12556 13663 14129
+ 1 9664
= 14123 14131
refl 14122
law 14133
subst 14132 13216 12549 13261 14134
subst 14124 14125 13771 14130 14135
* 9612 128
+ 13219 13257
= 14137 14138
* 7318 8
* 7318 5
+ 14141 9665
= 14140 14142
all 14143
spec 74 64 3269
spec 14144 112 14145
spec 14139 127 14146
subst 14121 14122 13771 14136 14147
refl 13783
law 14149
subst 14120 13781 13771 14148 14150
subst 13787 13788 13772 14118 14151
* 13767 1
+ 13257 14103
= 14153 14154
spec 13273 13759 13274
spec 14155 13761 14156
subst 13770 13783 13772 14152 14157
subst 13770 13772 12571 13780 14158
* 13760 2479
* 13767 2407
= 14161 14153
spec 3626 112 3627
refl 14160
law 14164
subst 14162 2479 13761 14163 14165
* 1 2407
= 11887 14167
= 11886 1
* 13280 13676
* 13282 13280
= 14171 1
+ 13619 13758
+ 13621 1
+ 10546 1
+ 9612 14175
= 14174 14176
+ 13269 1
+ 7318 8
= 14178 14179
all 14180
spec 23 64 3269
spec 14181 13618 14182
spec 14177 13758 14183
* 753 13676
+ 13677 14185
* 10571 13280
+ 13678 14187
= 14188 1
+ 13619 14185
+ 13621 14187
= 14191 14174
= 14187 1
+ 13209 13757
+ 13212 1
+ 1 13212
= 14195 14196
spec 15 13209 3269
spec 14197 13757 14198
* 753 3520
+ 13079 14200
* 10571 753
+ 13286 14202
= 14203 1
+ 13209 14200
+ 13212 14202
= 14206 14195
= 14202 1
* 5 13473
* 5 12579
* 17 14210
= 14211 1
* 64 3397
spec 13259 3397 13260
* 59 3397
* 69 12579
* 1 12579
= 14216 14217
refl 14215
law 14219
subst 14218 59 64 13303 14220
= 1 14216
spec 84 3397 13308
subst 14222 14215 14209 14223 14220
subst 14212 14215 14213 14221 14224
subst 14212 14213 13757 14214 14225
* 527 3520
* 5 14227
* 534 753
* 17 14229
= 14230 70
= 14229 1
* 1 13433
* 5 13435
= 14234 59
refl 14233
law 14236
subst 14235 13433 3397 13438 14237
* 9620 379
spec 13490 379 13491
* 9596 379
* 1286 527
= 14242 9620
refl 14241
law 14244
subst 14243 9596 9620 13315 14245
= 1 14242
spec 9648 379 13501
subst 14247 14241 14227 14248 14245
subst 14232 14241 14239 14246 14249
subst 14232 14239 14233 14240 14250
subst 14232 14233 13473 14238 14251
refl 14228
law 14253
subst 14231 14227 13473 14252 14254
spec 10574 3520 10575
subst 14208 14228 14209 14255 14256
subst 14208 14209 13757 14226 14257
refl 14205
law 14259
subst 14207 14200 13757 14258 14260
+ 1 14202
= 14203 14262
refl 14201
law 14264
subst 14263 13079 13209 13321 14265
subst 14204 14205 14194 14261 14266
* 10571 8
+ 13286 10572
= 14268 14269
* 13883 8
* 13883 5
* 13883 1
+ 14272 14273
= 14271 14274
all 14275
spec 74 753 3269
spec 14276 1 14277
spec 14270 3520 14278
subst 14193 14201 14194 14267 14279
subst 14193 14194 13758 14199 14280
refl 14190
law 14282
subst 14192 14185 13758 14281 14283
+ 1 14187
= 14188 14285
refl 14186
law 14287
subst 14286 13677 13619 13711 14288
subst 14189 14190 14173 14284 14289
spec 13333 13676 13334
subst 14172 14186 14173 14290 14291
subst 14172 14173 13760 14184 14292
* 13280 10751
* 13282 1800
= 14295 13331
refl 14294
law 14297
subst 14296 10751 13676 13733 14298
* 1 1800
= 11886 14300
refl 10752
law 14302
subst 14301 1800 13280 13363 14303
subst 14169 14294 14170 14299 14304
subst 14169 14170 13760 14293 14305
refl 10753
law 14307
subst 14168 10752 13760 14306 14308
subst 11888 14160 13762 14166 14309
subst 11888 13762 12571 14159 14310
subst 11888 12571 11895 13755 14311
subst 11888 11895 10754 12548 14312
mp 10755 11885 14313
mp 10750 3269 14314
intro 14315
gen 14316
mp 9514 9515 14317
intro 14318
dne 14319
mp 10718 3269 14320
intro 14321
gen 14322
mp 9514 9515 14323
intro 14324
dne 14325
mp 10685 3269 14326
intro 14327
gen 14328
mp 9514 9515 14329
intro 14330
dne 14331
intro 14332
intro 14333
intro 14334
gen 14335
gen 14336
gen 14337
gen 14338
gen 14339
mp 2445 10660 14340
intro 14341
spec 181 527 3269
= 6277 5
imp 14344 89
all 14345
imp 14346 89
= 7149 5
imp 14348 89
all 14349
imp 14350 89
imp 14347 14351
imp 8385 14352
= 8540 17
imp 14354 89
all 14355
imp 14356 89
= 8540 5
imp 14358 89
all 14359
imp 14360 89
imp 108 14361
imp 14357 14362
all 14363
spec 125 804 3269
spec 14364 379 14365
spec 14353 527 14366
mp 1709 14367 3269
spec 1714 112 3269
mp 1858 14369 3269
intro 14370
mp 1716 14368 14371
mp 9433 14343 14372
intro 14373
dne 14374
intro 14375
mp 1711 3269 14376
+ 705 527
= 14378 972
imp 9985 5966
imp 14380 89
imp 14381 89
imp 7561 14382
imp 14383 89
imp 14384 89
imp 6149 14385
imp 14386 89
imp 14387 89
imp 14379 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
spec 1850 112 3269
+ 534 379
= 14401 705
= 1705 2231
imp 14403 89
all 14404
imp 14405 89
+ 2236 534
= 17 14407
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
imp 14406 14412
imp 14413 89
imp 14414 89
imp 2229 14415
imp 14416 89
imp 14417 89
imp 748 14418
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
imp 12172 89
imp 9512 14427
imp 14428 89
imp 14429 89
imp 2280 14430
imp 14431 89
imp 14432 89
imp 14426 14433
imp 14434 89
imp 14435 89
imp 14402 14436
imp 14437 89
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
spec 14397 17 3269
+ 527 127
= 14446 534
= 5482 2002
imp 14448 89
all 14449
imp 14450 89
+ 2007 527
= 17 14452
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
imp 14451 14457
imp 14458 89
imp 14459 89
imp 1999 14460
imp 14461 89
imp 14462 89
imp 748 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 12164 89
imp 7027 14472
imp 14473 89
imp 14474 89
imp 1893 14475
imp 14476 89
imp 14477 89
imp 14471 14478
imp 14479 89
imp 14480 89
imp 14447 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
spec 14442 5 3269
spec 14484 1 3269
mp 1858 3269 3269
mp 1893 3269 3269
mp 1928 3269 3269
mp 1826 3269 3269
mp 1930 14492 3269
intro 14493
mp 1950 14491 14494
intro 14495
mp 1953 14490 14496
intro 14497
mp 1956 14489 14498
intro 14499
mp 1959 14488 14500
intro 14501
mp 14486 14487 14502
intro 14503
mp 14444 14445 14504
intro 14505
mp 14399 14400 14506
intro 14507
intro 14508
mp 1853 14377 14509
intro 14510
intro 14511
intro 14512
intro 14513
intro 14514
intro 14515
gen 14516
gen 14517
gen 14518
gen 14519
gen 14520
gen 14521
gen 14522
mp 2209 14342 14523
intro 14524
= 7283 2759
= 7492 7262
* 804 127
= 14528 7268
* 1704 379
* 127 804
= 14530 14531
* 1901 527
* 379 1704
= 14533 14534
* 14533 193
* 14534 193
= 14536 14537
* 1866 534
* 14539 193
* 527 1901
* 14541 193
= 14540 14542
= 14539 14541
imp 14543 14544
* 2000 705
* 14546 193
= 14547 221
= 14546 5
imp 14548 14549
all 14550
spec 229 14533 3269
spec 14551 14534 14552
spec 14545 1 14553
* 14539 1
* 14541 1
= 14555 14556
* 14539 363
= 14558 1
* 1901 9600
* 14534 69
* 1866 9602
= 14562 1
= 10783 1
* 11899 379
* 10756 17
* 14566 527
= 14567 1
+ 9608 12585
* 14541 363
= 1 14570
= 14570 1
+ 379 12583
* 14573 9612
+ 527 12861
* 14575 7318
= 14576 1
* 12583 9612
+ 9613 14578
* 12861 7318
+ 9614 14580
= 14581 1
+ 9608 14578
+ 12639 14580
= 14584 12641
= 14580 1
* 379 13212
* 527 13884
= 14588 1
* 379 10571
* 5 14590
* 527 13883
* 17 14592
= 14593 70
= 14592 1
* 3504 534
* 11951 1
* 112 9596
= 14597 14598
* 3544 1
* 127 59
= 14600 14601
all 14602
spec 86 17 3269
spec 14603 379 14604
spec 14599 534 14605
* 3546 534
* 9617 705
* 1 705
= 14608 14609
refl 14607
law 14611
subst 14610 3546 3504 9623 14612
= 1 14608
* 9617 1
* 527 253
= 14615 14616
spec 9649 17 9650
spec 14617 534 14618
subst 14614 14607 14590 14619 14612
subst 14595 14607 14596 14613 14620
subst 14595 14596 12584 14606 14621
refl 14591
law 14623
subst 14594 14590 12584 14622 14624
* 1407 10571
spec 9631 10571 9632
* 3533 10571
* 9635 13883
* 1 13883
= 14629 14630
refl 14628
law 14632
subst 14631 3533 1407 9638 14633
= 1 14629
spec 9645 10571 9651
subst 14635 14628 14587 14636 14633
subst 14589 14628 14626 14634 14637
subst 14589 14626 14591 14627 14638
subst 14589 14591 12585 14625 14639
* 534 9612
* 379 14641
* 705 7318
* 527 14643
= 14644 9596
= 14643 1
* 5 10578
* 705 112
* 17 14648
= 14649 70
= 13565 14609
spec 66 534 3269
spec 14651 17 14652
refl 14647
law 14654
subst 14650 10578 10571 14653 14655
* 809 17
* 17 705
* 14658 1
* 17 13565
= 14659 14660
spec 3514 534 3515
spec 14661 17 14662
* 1286 17
* 1065 112
= 14665 906
spec 14651 5 14652
refl 14664
law 14668
subst 14666 1286 809 14667 14669
= 1 14665
* 1065 1
* 705 70
= 14672 14673
* 972 5
* 14675 1
* 972 59
= 14676 14677
all 14678
spec 86 534 3269
spec 14679 5 14680
spec 14674 17 14681
subst 14671 14664 14641 14682 14669
subst 14646 14664 14657 14670 14683
subst 14646 14657 14647 14663 14684
subst 14646 14647 13212 14656 14685
refl 14642
law 14687
subst 14645 14641 13212 14686 14688
* 12861 1
* 527 13565
= 14690 14691
spec 9649 534 9650
spec 14692 9612 14693
subst 14586 14642 14587 14689 14694
subst 14586 14587 12585 14640 14695
refl 14583
law 14697
subst 14585 14578 12585 14696 14698
+ 1 14580
= 14581 14700
refl 14579
law 14702
subst 14701 9613 9608 9656 14703
subst 14582 14583 14569 14699 14704
* 14575 1
+ 9596 14690
= 14706 14707
spec 11970 12583 11971
spec 14708 9612 14709
subst 14577 14579 14569 14705 14710
* 14573 69
* 14575 363
= 14713 14706
refl 14712
law 14715
subst 14714 69 9612 9658 14716
* 1 363
= 14570 14718
= 14541 1
* 379 11661
+ 51 705
* 527 14722
= 14723 1
* 379 51
+ 14725 12583
* 527 51
+ 14727 12861
+ 1 12861
= 14728 14729
spec 53 379 3269
refl 14726
law 14732
subst 14730 14725 379 14731 14733
* 527 231
+ 14727 9596
= 14735 14736
spec 13160 51 13161
spec 14737 534 14738
subst 14724 14726 14573 14734 14739
= 14541 9596
= 1901 1
+ 1 705
= 9708 14743
spec 15 534 3269
spec 14744 51 14745
+ 705 51
= 1 14747
= 14747 1
+ 705 0
s 14750
= 14751 193
add0 534
law 14753
refl 11685
law 14755
subst 14752 11684 534 14754 14756
addS 534 0
law 14758
subst 14749 11685 1704 14757 14759
refl 11606
law 14761
subst 14748 11606 1704 14760 14762
subst 14742 11606 11661 14746 14763
refl 14534
law 14765
subst 14741 1704 11661 14764 14766
subst 14720 14721 14573 14740 14767
refl 14561
law 14769
subst 14719 14534 14573 14768 14770
subst 14572 14712 14574 14717 14771
subst 14572 14574 14569 14711 14772
subst 14571 14561 14569 14773 14770
* 13213 379
+ 7318 13884
* 14776 527
= 14777 1
+ 9664 13853
* 7318 527
* 13884 527
+ 14780 14781
= 14782 1
+ 9608 13853
+ 12639 14781
= 14785 12641
= 14781 1
* 13883 527
* 17 14788
= 14789 70
= 14788 1
* 705 527
* 112 14792
= 14793 253
spec 14651 379 14652
refl 13520
law 14796
subst 14794 13449 12583 14795 14797
* 112 13565
= 14273 14799
spec 14603 534 14604
spec 14800 379 14801
subst 14791 13520 12584 14798 14802
refl 13862
law 14804
subst 14790 13861 12584 14803 14805
* 17 14273
= 13887 14807
spec 3514 10571 3515
spec 14808 379 14809
subst 14787 13862 12585 14806 14810
refl 14784
law 14812
subst 14786 13853 12585 14811 14813
+ 1 14781
= 14782 14815
refl 14779
law 14817
subst 14816 9664 9608 9669 14818
subst 14783 14784 14569 14814 14819
* 14776 1
+ 9665 13887
= 14821 14822
+ 3331 5
* 14824 1
* 3331 1
+ 14826 59
= 14825 14827
all 14828
spec 80 9612 3269
spec 14829 13212 14830
spec 14823 379 14831
subst 14778 14779 14569 14820 14832
= 14567 9620
= 14566 1
+ 112 13883
* 14836 17
= 14837 1
* 13883 17
+ 363 14839
= 14840 1
+ 7318 14839
+ 7318 1
= 14842 14843
= 14839 1
* 112 14658
= 14846 1
* 9612 534
spec 9667 534 9668
* 363 705
= 14850 14609
refl 13299
law 14852
subst 14851 69 9612 9658 14853
= 1 14850
* 363 1
* 112 70
= 14856 14857
spec 14603 5 14604
spec 14858 534 14859
subst 14855 13299 13295 14860 14853
subst 14847 13299 14848 14854 14861
subst 14847 14848 13212 14849 14862
* 112 1065
= 14864 253
refl 13313
law 14866
subst 14865 1286 809 14667 14867
spec 14800 5 14801
subst 14845 13313 13295 14868 14869
subst 14845 13295 13212 14863 14870
refl 13290
law 14872
subst 14844 13286 13212 14871 14873
+ 1 14839
= 14840 14875
refl 13287
law 14877
subst 14876 69 9612 9658 14878
subst 14841 13290 13213 14874 14879
* 14836 1
+ 253 14273
= 14881 14882
* 5624 1
+ 3508 59
= 14884 14885
all 14886
spec 80 17 3269
spec 14887 10571 14888
spec 14883 5 14889
subst 14838 13287 13213 14880 14890
= 14566 3583
= 10756 1
* 14722 112
= 14894 1
+ 1155 14648
= 14896 1
+ 112 14648
= 14898 113
refl 13346
law 14900
subst 14899 10578 10571 14653 14901
+ 1 14648
= 14896 14903
refl 13343
law 14905
subst 14904 937 17 5646 14906
subst 14897 13346 13282 14902 14907
* 14722 1
+ 55 13565
= 14909 14910
spec 3617 534 3618
spec 14911 17 14912
subst 14895 13343 13282 14908 14913
= 10756 906
refl 10754
law 14916
subst 14915 1704 11661 14764 14917
subst 14893 13340 13282 14914 14918
refl 11899
law 14920
subst 14892 10754 13282 14919 14921
subst 14835 13283 13213 14891 14922
refl 14565
law 14924
subst 14834 11899 13213 14923 14925
subst 14568 14775 14569 14833 14926
subst 14568 14569 14561 14774 14927
= 1 14567
+ 1704 127
= 14930 1901
imp 10898 9706
imp 10930 9744
imp 14933 89
imp 14934 89
imp 8678 14935
imp 14936 89
imp 14937 89
imp 10906 14938
imp 14939 89
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 10904 14952
imp 14953 89
imp 14932 14954
imp 14955 89
imp 11025 9773
imp 11092 9811
imp 14958 89
imp 14959 89
imp 11068 14960
imp 14961 89
imp 14962 89
imp 11033 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
imp 11031 14977
imp 14978 89
imp 14957 14979
imp 14980 89
+ 1901 379
= 14982 1866
* 10756 1
* 14984 527
= 14985 10783
imp 9512 14986
imp 10867 14987
imp 10995 14988
imp 14983 14989
imp 14981 14990
imp 11160 9873
imp 11227 9911
imp 14993 89
imp 14994 89
imp 11203 14995
imp 14996 89
imp 14997 89
imp 11168 14998
imp 14999 89
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
all 15010
imp 15011 89
imp 11166 15012
imp 15013 89
imp 14992 15014
imp 15015 89
+ 1866 527
= 15017 2000
* 1728 705
s 15019
+ 15020 1
= 15021 7733
imp 15022 89
all 15023
imp 15024 89
+ 7738 15019
= 17 15026
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 15025 15031
imp 15032 89
imp 15033 89
imp 7730 15034
imp 15035 89
imp 15036 89
imp 748 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
= 5964 10810
imp 9985 15046
imp 7782 15047
imp 15045 15048
imp 15018 15049
imp 15016 15050
all 15051
imp 11270 9997
imp 11337 10035
imp 15054 89
imp 15055 89
imp 11313 15056
imp 15057 89
imp 15058 89
imp 11278 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
all 15068
imp 15069 89
imp 15070 89
all 15071
imp 15072 89
imp 11276 15073
imp 15074 89
imp 15053 15075
imp 15076 89
+ 2000 534
= 15078 2129
imp 8475 10062
imp 7888 15080
imp 15079 15081
imp 15077 15082
all 15083
all 15084
imp 11381 10074
imp 11447 10147
imp 15087 89
imp 15088 89
imp 11423 15089
imp 15090 89
imp 15091 89
imp 11388 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
all 15104
imp 15105 89
imp 11386 15106
imp 15107 89
imp 15086 15108
imp 15109 89
imp 10930 10172
imp 8678 15111
imp 10906 15112
imp 15110 15113
all 15114
all 15115
all 15116
= 11482 1728
imp 15118 89
all 15119
imp 15120 89
imp 15121 1710
= 10069 7167
imp 15123 89
all 15124
imp 15125 89
+ 3195 112
= 15127 4176
= 577 11398
imp 15129 89
all 15130
imp 15131 89
+ 11403 127
= 17 15133
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
imp 15132 15138
imp 15139 89
imp 15140 89
imp 11395 15141
imp 15142 89
imp 15143 89
imp 748 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
imp 15152 1832
imp 15153 89
imp 15154 89
imp 11528 15155
imp 15156 89
imp 15157 89
imp 15128 15158
imp 15159 89
imp 15160 89
all 15161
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
imp 15126 15172
imp 15173 89
imp 15122 15174
imp 15175 89
imp 11092 1931
imp 11068 15177
imp 11033 15178
imp 15176 15179
all 15180
all 15181
all 15182
all 15183
+ 8651 1
= 15185 527
imp 15186 89
all 15187
imp 15188 89
imp 15189 1710
= 1712 7723
imp 15191 89
all 15192
imp 15193 89
= 1717 4247
s 5417
= 169 15196
imp 15197 89
all 15198
imp 15199 89
imp 15200 1570
all 15201
all 15202
s 10302
* 15204 5
s 15205
= 1727 15206
imp 15207 89
all 15208
imp 15209 89
* 1 15206
+ 15211 379
= 17 15212
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
imp 15210 15217
imp 15218 89
imp 15219 89
imp 15203 15220
imp 15221 89
imp 15222 89
imp 748 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
all 15229
imp 15230 89
imp 15231 1835
imp 15232 89
imp 15233 89
imp 15195 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
imp 15194 15248
imp 15249 89
imp 15190 15250
imp 15251 89
= 1857 7167
imp 11203 1932
imp 15253 15254
imp 15252 15255
all 15256
all 15257
all 15258
all 15259
all 15260
spec 1941 1901 3269
spec 15261 1704 15262
spec 15184 379 15263
spec 15117 127 15264
spec 15085 10756 15265
spec 15052 10754 15266
spec 14991 5 15267
mp 14956 15268 3269
= 14982 1
s 7953
s 9836
= 15272 193
refl 15271
law 15274
subst 15273 7953 705 3269 15275
+ 127 534
+ 51 15277
= 1 15272
= 15272 1
+ 15277 51
+ 379 705
+ 15282 51
= 15283 1
+ 127 11661
+ 379 231
+ 51 2750
= 15286 15287
+ 527 8
+ 5 1712
= 15289 15290
all 15291
spec 34 127 3269
spec 15292 51 15293
spec 15288 534 15294
+ 127 11606
+ 379 14747
= 15297 2750
refl 15296
law 15299
subst 15298 11606 11661 14746 15300
+ 15282 1
+ 379 9708
= 15302 15303
+ 527 5
+ 15305 1
= 15306 15289
all 15307
spec 23 127 3269
spec 15308 534 15309
spec 15304 51 15310
subst 15284 15296 15285 15301 15311
subst 15284 15285 15278 15295 15312
s 15277
= 1 15283
+ 15277 0
s 15316
+ 15282 0
s 15318
= 15319 193
add0 15277
law 15321
refl 15317
law 15323
subst 15320 15316 15277 15322 15324
addS 15277 0
law 15326
subst 15284 15317 15314 15325 15327
refl 15281
law 15329
subst 15315 15281 15314 15328 15330
spec 14744 127 14745
subst 15273 7953 15277 15332 15275
subst 15280 15314 15281 15331 15333
subst 15280 15281 15278 15313 15334
subst 15279 15271 15278 15335 15275
+ 11661 127
+ 14722 379
= 15338 1
+ 51 7953
+ 51 9836
= 15341 231
refl 15340
law 15343
subst 15342 7953 15277 15332 15344
+ 14722 1
+ 51 9708
= 15346 15347
spec 11636 534 11637
spec 15348 127 15349
subst 15339 15340 15278 15345 15350
= 14982 3625
refl 14930
law 15353
subst 15352 1704 11661 14764 15354
subst 15270 15337 15278 15351 15355
subst 15270 15278 15271 15336 15356
subst 15270 15271 1901 15276 15357
mp 14931 15269 15358
= 680 1767
imp 15360 89
all 15361
imp 15362 89
+ 1772 112
= 17 15364
imp 15365 89
all 15366
imp 15367 89
imp 15368 89
imp 15363 15369
imp 15370 89
imp 15371 89
imp 1763 15372
imp 15373 89
imp 15374 89
imp 748 15375
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
all 15381
imp 15382 89
* 1765 112
s 15384
+ 15385 1
= 15386 7608
imp 15387 89
all 15388
imp 15389 89
+ 7613 15384
= 17 15391
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
imp 15390 15396
imp 15397 89
imp 15398 89
imp 7605 15399
imp 15400 89
imp 15401 89
imp 748 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
all 15408
imp 15409 89
imp 15383 15410
spec 1630 705 3269
spec 15411 112 15412
mp 9700 15413 3269
mp 10867 15359 15414
mp 10836 15415 11820
mp 2538 15416 3269
subst 14929 14565 10756 15417 14925
subst 14564 14565 14561 14928 15418
* 1866 1
= 14562 15420
refl 14560
law 15422
subst 15421 9600 112 10544 15423
subst 14563 10756 14561 15419 15424
* 17 12861
* 5 15426
+ 10546 15427
= 1 14562
* 14722 10546
+ 51 972
* 15431 14088
= 15432 1
* 51 10546
* 705 10546
+ 15434 15435
* 51 14088
* 972 14088
+ 15437 15438
= 15439 1
+ 10546 15435
+ 14088 15438
+ 14088 1
= 15442 15443
= 15438 1
* 705 9628
* 5 15446
* 972 12014
* 17 15448
= 15449 70
= 15448 1
* 17 14792
* 972 534
* 112 15453
= 15454 253
* 972 1
* 1 972
= 15456 15457
spec 66 705 3269
spec 15458 527 15459
refl 15452
law 15461
subst 15455 14792 12861 15460 15462
* 14658 527
* 112 972
* 15465 1
* 112 15456
= 15466 15467
spec 14603 705 14604
spec 15468 527 15469
* 1065 527
* 1292 534
= 15472 10550
spec 15458 17 15459
refl 15471
law 15475
subst 15473 1065 14658 15474 15476
= 1 15472
* 1292 1
* 972 253
= 15479 15480
* 961 5
* 15482 1
* 961 59
= 15483 15484
all 15485
spec 86 705 3269
spec 15486 17 15487
spec 15481 527 15488
subst 15478 15471 15446 15489 15476
subst 15451 15471 15464 15477 15490
subst 15451 15464 15452 15470 15491
subst 15451 15452 15426 15463 15492
refl 15447
law 15494
subst 15450 15446 15426 15493 15495
* 860 9628
* 17 972
* 15498 1
* 17 15456
= 15499 15500
spec 3514 705 3515
spec 15501 9628 15502
* 10589 9628
* 972 17
* 15505 12014
* 1 12014
= 15506 15507
spec 15458 5 15459
refl 15504
law 15510
subst 15508 10589 860 15509 15511
= 1 15506
* 15505 1
* 972 70
= 15514 15515
spec 15486 5 15487
spec 15516 9628 15517
subst 15513 15504 15435 15518 15511
subst 15445 15504 15497 15512 15519
subst 15445 15497 15447 15503 15520
subst 15445 15447 15427 15496 15521
refl 15441
law 15523
subst 15444 15435 15427 15522 15524
+ 1 15438
= 15439 15526
spec 56 10546 3269
refl 15436
law 15529
subst 15527 15434 10546 15528 15530
subst 15440 15441 15428 15525 15531
* 15431 1
+ 55 15456
= 15533 15534
spec 3617 705 3618
spec 15535 10546 15536
subst 15433 15436 15428 15532 15537
* 14722 9600
* 15431 9602
= 15540 15533
refl 15539
law 15542
subst 15541 9600 10546 10555 15543
* 1 9602
= 14562 15545
= 1866 1
+ 1 972
= 9775 15548
spec 15 705 3269
spec 15549 51 15550
+ 972 51
= 1 15552
= 15552 1
+ 972 0
s 15555
= 15556 193
add0 705
law 15558
refl 14751
law 15560
subst 15557 14750 705 15559 15561
addS 705 0
law 15563
subst 15554 14751 1901 15562 15564
refl 14747
law 15566
subst 15553 14747 1901 15565 15567
subst 15547 14747 14722 15551 15568
subst 15546 1901 14722 15569 15423
subst 14563 15539 15430 15544 15570
subst 14563 15430 15428 15538 15571
subst 15429 14560 15428 15572 15423
* 14575 9612
* 534 972
+ 534 15575
* 15576 7318
= 15577 1
* 12861 9612
+ 10557 15579
* 15575 7318
+ 10558 15581
= 15582 1
+ 10546 15579
+ 14088 15581
= 15585 15443
= 15581 1
* 5 14658
* 527 15588
* 17 15465
* 534 15590
= 15591 1
* 527 14658
* 5 15593
* 534 15465
* 17 15595
= 15596 70
= 15595 1
* 9628 705
* 12014 1
* 112 9595
= 15600 15601
spec 14603 527 14604
spec 15602 705 15603
* 9635 705
* 10561 972
= 15606 15457
refl 15605
law 15608
subst 15607 9635 9628 10566 15609
= 1 15606
* 10561 1
* 534 253
= 15612 15613
spec 10593 17 10594
spec 15614 705 15615
subst 15611 15605 15593 15616 15609
subst 15598 15605 15599 15610 15617
subst 15598 15599 15426 15604 15618
refl 15594
law 15620
subst 15597 15593 15426 15619 15621
* 753 14658
spec 10574 14658 10575
* 4380 14658
* 10578 15465
* 1 15465
= 15626 15627
refl 15625
law 15629
subst 15628 4380 753 10581 15630
= 1 15626
spec 10588 14658 10595
subst 15632 15625 15589 15633 15630
subst 15592 15625 15623 15631 15634
subst 15592 15623 15594 15624 15635
subst 15592 15594 15427 15622 15636
* 705 9612
* 527 15638
* 972 7318
* 534 15640
= 15641 9595
= 15640 1
* 5 1065
* 17 1292
= 15645 70
refl 15644
law 15647
subst 15646 1065 14658 15474 15648
* 860 17
spec 15501 17 15502
* 10589 17
* 15505 112
= 15653 906
refl 15652
law 15655
subst 15654 10589 860 15509 15656
= 1 15653
spec 15516 17 15517
subst 15658 15652 15638 15659 15656
subst 15643 15652 15650 15657 15660
subst 15643 15650 15644 15651 15661
subst 15643 15644 15588 15649 15662
refl 15639
law 15664
subst 15642 15638 15588 15663 15665
* 15575 1
* 534 15456
= 15667 15668
spec 10593 705 10594
spec 15669 9612 15670
subst 15587 15639 15589 15666 15671
subst 15587 15589 15427 15637 15672
refl 15584
law 15674
subst 15586 15579 15427 15673 15675
+ 1 15581
= 15582 15677
refl 15580
law 15679
subst 15678 10557 10546 10600 15680
subst 15583 15584 15428 15676 15681
* 15576 1
+ 9595 15667
= 15683 15684
+ 705 5
* 15686 1
+ 13565 59
= 15687 15688
all 15689
spec 80 527 3269
spec 15690 12861 15691
spec 15685 9612 15692
subst 15578 15580 15428 15682 15693
* 14575 69
* 15576 363
= 15696 15683
refl 15695
law 15698
subst 15697 69 9612 9658 15699
= 14558 14718
= 14539 1
* 14722 527
* 15431 534
= 15704 1
+ 4826 14792
+ 2980 15453
= 15707 1
+ 527 14792
+ 534 15453
= 15710 6277
refl 15709
law 15712
subst 15711 14792 12861 15460 15713
+ 1 15453
= 15707 15715
spec 56 527 3269
refl 15706
law 15718
subst 15716 4826 527 15717 15719
subst 15708 15709 14575 15714 15720
spec 15535 527 15536
subst 15705 15706 14575 15721 15722
= 14539 10550
refl 14533
law 15725
subst 15724 1901 14722 15569 15726
subst 15702 15703 14575 15723 15727
* 14533 69
refl 15729
law 15730
subst 15701 14533 14575 15728 15731
subst 14559 15695 15574 15700 15732
subst 14559 15574 15428 15694 15733
subst 14559 15428 14560 15573 15734
subst 14559 14560 14561 15425 15735
subst 14557 69 193 3269 15736
mp 14538 14554 15737
mp 14535 3269 15738
intro 15739
gen 15740
mp 9523 9578 15741
intro 15742
dne 15743
mp 14532 3269 15744
intro 15745
gen 15746
mp 9518 9519 15747
intro 15748
dne 15749
mp 14529 3269 15750
intro 15751
gen 15752
mp 9514 9515 15753
intro 15754
dne 15755
mp 14527 3269 15756
intro 15757
gen 15758
mp 9514 9515 15759
intro 15760
dne 15761
mp 14526 3269 15762
intro 15763
gen 15764
mp 1989 8367 15765
intro 15766
dne 15767
mp 2191 3269 15768
intro 15769
= 586 2759
* 576 0
* 1 298
= 15772 15773
imp 8743 191
imp 2369 15775
= 7587 17
imp 15777 89
all 15778
imp 15779 89
imp 15780 191
= 25 804
imp 15782 89
all 15783
imp 15784 89
= 1857 1866
imp 7633 1954
imp 15787 89
imp 15788 89
imp 15786 15789
imp 15790 89
imp 15791 89
all 15792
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
imp 15785 15803
imp 15804 89
imp 15781 15805
imp 15806 89
imp 15807 191
imp 15780 15808
all 15809
spec 1979 298 3269
spec 15810 168 15811
spec 15776 1 15812
mp 2086 15813 9207
mp 2188 15814 3269
subst 9012 1 0 15815 9065
= 15772 1
* 0 168
= 1 8317
= 8317 1
+ 51 17
* 0 15821
spec 49 15821 3269
= 8317 48
= 298 1
+ 17 51
spec 5835 51 5836
= 1 7342
= 7342 1
s 9291
= 7350 193
add0 17
law 15832
refl 15830
law 15834
subst 15831 9291 17 15833 15835
addS 17 0
law 15837
subst 15829 15830 168 15836 15838
refl 15826
law 15840
subst 15828 15826 168 15839 15841
subst 15825 15826 15821 15827 15842
refl 15818
law 15844
subst 15824 168 15821 15843 15845
subst 15820 15822 0 15823 15846
subst 15819 15818 0 15847 15845
* 2830 0
mul0 2830
law 15850
* 1 0
= 15772 15852
* 298 0
refl 15854
law 15855
subst 15853 298 2830 7363 15856
subst 15817 15849 0 15851 15857
subst 15817 0 15818 15848 15858
subst 15774 0 1 15816 15859
subst 15771 0 5 9141 15860
mp 2191 3269 15861
intro 15862
mp 8340 15770 15863
intro 15864
dne 15865
intro 15866
intro 15867
gen 15868
gen 15869
gen 15870
gen 15871
mp 2197 14525 15872
intro 15873
mp 1947 3269 3269
intro 15875
intro 15876
mp 1974 3269 15877
intro 15878
dne 15879
mp 1946 15880 3269
intro 15881
intro 15882
gen 15883
gen 15884
gen 15885
mp 1980 15874 15886
intro 15887
mp 1853 3269 3269
intro 15889
intro 15890
mp 1855 3269 15891
intro 15892
dne 15893
mp 1716 15894 14371
= 9605 112
= 9606 127
* 3591 534
= 15898 379
* 3593 705
= 15900 527
* 13433 972
= 15902 1
= 1 534
= 8540 1730
imp 15905 89
all 15906
imp 15907 89
+ 1735 972
= 17 15909
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
imp 15908 15914
imp 15915 89
imp 15916 89
imp 1726 15917
imp 15918 89
imp 15919 89
imp 748 15920
imp 15921 89
imp 15922 89
all 15923
imp 15924 89
imp 15925 89
all 15926
imp 15927 89
= 3179 7169
imp 15929 89
all 15930
imp 15931 89
+ 7174 961
= 17 15933
imp 15934 89
all 15935
imp 15936 89
imp 15937 89
imp 15932 15938
imp 15939 89
imp 15940 89
imp 7166 15941
imp 15942 89
imp 15943 89
imp 748 15944
imp 15945 89
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
all 15950
imp 15951 89
= 680 7169
imp 15953 89
all 15954
imp 15955 89
+ 7174 112
= 17 15957
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
imp 15956 15962
imp 15963 89
imp 15964 89
imp 7166 15965
imp 15966 89
imp 15967 89
imp 748 15968
imp 15969 89
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
= 534 1
imp 15976 15977
imp 15952 15978
= 680 8559
imp 15980 89
all 15981
imp 15982 89
+ 8564 112
= 17 15984
imp 15985 89
all 15986
imp 15987 89
imp 15988 89
imp 15983 15989
imp 15990 89
imp 15991 89
imp 8557 15992
imp 15993 89
imp 15994 89
imp 748 15995
imp 15996 89
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
all 16001
imp 16002 89
imp 16003 104
imp 9805 16004
all 16005
spec 1702 961 3269
spec 16006 527 16007
spec 15979 17 16008
mp 15928 16009 3269
mp 1755 16010 3269
refl 527
law 16012
subst 15904 527 17 16011 16013
* 3520 972
= 16015 112
= 1 527
= 7149 1767
imp 16018 89
all 16019
imp 16020 89
+ 1772 705
= 17 16022
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
imp 16021 16027
imp 16028 89
imp 16029 89
imp 1763 16030
imp 16031 89
imp 16032 89
imp 748 16033
imp 16034 89
imp 16035 89
all 16036
imp 16037 89
imp 16038 89
all 16039
imp 16040 89
= 680 1730
imp 16042 89
all 16043
imp 16044 89
+ 1735 112
= 17 16046
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
imp 16045 16051
imp 16052 89
imp 16053 89
imp 1726 16054
imp 16055 89
imp 16056 89
imp 748 16057
imp 16058 89
imp 16059 89
all 16060
imp 16061 89
imp 16062 89
all 16063
imp 16064 89
= 527 1
imp 16065 16066
imp 15928 16067
imp 15976 104
imp 9738 16069
all 16070
spec 1702 972 3269
spec 16071 379 16072
spec 16068 5 16073
mp 16041 16074 3269
mp 1792 16075 3269
refl 379
law 16077
subst 16017 379 5 16076 16078
* 70 972
= 16080 112
= 1705 2002
imp 16082 89
all 16083
imp 16084 89
+ 2007 534
= 17 16086
imp 16087 89
all 16088
imp 16089 89
imp 16090 89
imp 16085 16091
imp 16092 89
imp 16093 89
imp 1999 16094
imp 16095 89
imp 16096 89
imp 748 16097
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
= 7149 2231
imp 16106 89
all 16107
imp 16108 89
+ 2236 705
= 17 16110
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
imp 16109 16115
imp 16116 89
imp 16117 89
imp 2229 16118
imp 16119 89
imp 16120 89
imp 748 16121
imp 16122 89
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
all 16127
imp 16128 89
= 379 1
imp 11789 16130
imp 16129 16131
imp 15383 104
imp 1792 16133
all 16134
spec 1702 534 3269
spec 16135 127 16136
spec 16132 1 16137
mp 16105 16138 3269
imp 526 1570
all 16140
all 16141
s 2189
= 577 16143
imp 16144 89
all 16145
imp 16146 89
* 1 16143
+ 16148 127
= 17 16149
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
imp 16147 16154
imp 16155 89
imp 16156 89
imp 16142 16157
imp 16158 89
imp 16159 89
imp 748 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
all 16166
imp 16167 89
+ 972 534
= 1717 16169
= 7343 14743
= 127 705
imp 16171 16172
= 3625 13
= 379 5
imp 16174 16175
all 16176
spec 46 112 3269
spec 16177 534 16178
spec 16173 972 16179
+ 961 127
= 16181 1
+ 961 705
= 1 16183
refl 16169
law 16185
subst 16184 16169 961 3269 16186
subst 16182 961 16169 16187 3269
mp 16170 16180 16188
subst 16168 112 534 16189 3269
mp 9560 16139 16190
subst 7287 127 1 16191 7313
subst 16081 1 127 16192 3269
subst 16016 5 379 16079 16193
subst 15903 17 527 16014 16194
intro 16195
mp 1828 3269 3269
intro 16197
intro 16198
mp 1830 3269 16199
intro 16200
dne 16201
mp 1828 16196 16202
intro 16203
intro 14492
intro 16205
mp 1830 3269 16206
intro 16207
dne 16208
mp 1826 16204 16209
intro 16210
mp 1831 3269 3269
intro 16212
intro 16213
mp 1833 3269 16214
intro 16215
dne 16216
mp 1831 16211 16217
intro 16218
mp 1792 3269 3269
intro 16220
intro 16221
mp 1833 3269 16222
intro 16223
dne 16224
mp 1792 16219 16225
intro 16226
mp 1834 3269 3269
intro 16228
intro 16229
mp 1836 3269 16230
intro 16231
dne 16232
mp 1834 16227 16233
intro 16234
mp 1755 3269 3269
intro 16236
intro 16237
mp 1836 3269 16238
intro 16239
dne 16240
mp 1755 16235 16241
intro 16242
mp 1837 3269 3269
intro 16244
intro 16245
mp 1839 3269 16246
intro 16247
dne 16248
mp 1837 16243 16249
intro 16250
mp 1718 3269 3269
intro 16252
intro 16253
mp 1839 3269 16254
intro 16255
dne 16256
mp 1718 16251 16257
intro 16258
mp 1840 16259 3269
mp 15901 3269 16260
intro 16261
gen 16262
mp 1842 3269 16263
intro 16264
dne 16265
mp 15899 3269 16266
intro 16267
gen 16268
mp 1845 3269 16269
intro 16270
dne 16271
mp 15897 3269 16272
intro 16273
gen 16274
mp 1848 3269 16275
intro 16276
dne 16277
mp 15896 3269 16278
intro 16279
gen 16280
mp 1851 15895 16281
intro 16282
dne 16283
intro 16284
intro 16285
intro 16286
intro 16287
intro 16288
gen 16289
gen 16290
gen 16291
gen 16292
gen 16293
gen 16294
gen 16295
mp 1942 15888 16296
intro 16297
= 169 1704
imp 16299 89
all 16300
imp 16301 89
imp 16302 1570
all 16303
all 16304
* 2364 5
s 16306
= 577 16307
imp 16308 89
all 16309
imp 16310 89
* 1 16307
+ 16312 127
= 17 16313
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
imp 16311 16318
imp 16319 89
imp 16320 89
imp 16305 16321
imp 16322 89
imp 16323 89
imp 748 16324
imp 16325 89
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
all 16330
imp 16331 89
= 680 16307
imp 16333 89
all 16334
imp 16335 89
+ 16312 112
= 17 16337
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
imp 16336 16342
imp 16343 89
imp 16344 89
imp 16305 16345
imp 16346 89
imp 16347 89
imp 748 16348
imp 16349 89
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
imp 16356 104
imp 16332 16357
all 16358
all 16359
imp 1702 16360
all 16361
imp 1646 104
imp 2799 16363
all 16364
all 16365
ind 1702
spec 1647 1 3269
mp 1646 16368 3269
subst 9012 1 51 16369 9065
spec 1647 5 3269
mp 2799 16371 3269
subst 8858 51 1 16370 16372
intro 16373
intro 16374
gen 16375
gen 16376
mp 16366 16367 16377
= 17 303
imp 16379 89
imp 1826 16380
imp 16381 89
imp 16382 89
all 16383
= 169 1901
imp 16385 89
all 16386
imp 16387 89
imp 16388 1570
all 16389
all 16390
* 7586 5
s 16392
= 680 16393
imp 16394 89
all 16395
imp 16396 89
* 1 16393
+ 16398 112
= 17 16399
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
imp 16397 16404
imp 16405 89
imp 16406 89
imp 16391 16407
imp 16408 89
imp 16409 89
imp 748 16410
imp 16411 89
imp 16412 89
all 16413
imp 16414 89
imp 16415 89
all 16416
imp 16417 89
= 5 586
imp 16419 89
imp 7027 16420
imp 16421 89
imp 16422 89
all 16423
imp 16424 89
imp 16418 16425
spec 1683 17 3269
spec 16426 5 16427
mp 16332 16428 3269
= 17 586
imp 16430 89
imp 7027 16431
imp 16432 89
imp 16433 89
all 16434
= 577 16393
imp 16436 89
all 16437
imp 16438 89
+ 16398 127
= 17 16440
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
imp 16439 16445
imp 16446 89
imp 16447 89
imp 16391 16448
imp 16449 89
imp 16450 89
imp 748 16451
imp 16452 89
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
all 16457
imp 16458 89
= 680 4520
imp 16460 89
all 16461
imp 16462 89
+ 4525 112
= 17 16464
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
imp 16463 16469
imp 16470 89
imp 16471 89
imp 6496 16472
imp 16473 89
imp 16474 89
imp 748 16475
imp 16476 89
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
all 16481
imp 16482 89
= 5 10751
imp 16484 89
imp 9512 16485
imp 16486 89
imp 16487 89
all 16488
imp 16489 89
imp 16483 16490
spec 1683 112 3269
spec 16491 5 16492
mp 16459 16493 3269
= 11905 1
mp 16430 3269 3269
intro 16496
intro 16497
mp 16432 3269 16498
intro 16499
dne 16500
subst 5792 17 586 16501 5794
= 11905 10751
imp 9512 8858
imp 2596 16504
imp 9985 104
imp 2051 16506
all 16507
spec 16508 5 3269
spec 16505 1 16509
= 112 583
imp 16511 89
imp 2538 16512
mp 2538 3269 3269
intro 16514
intro 16515
mp 16513 3269 16516
intro 16517
dne 16518
mp 2538 16510 16519
mp 7027 3269 3269
intro 16521
intro 16522
mp 16432 3269 16523
intro 16524
dne 16525
mp 7027 16520 16526
refl 583
law 16528
subst 16503 5 1 16527 16529
subst 16495 586 17 16502 16530
mp 16511 3269 3269
intro 16532
intro 16533
mp 16513 3269 16534
intro 16535
dne 16536
subst 9604 583 17 16531 16537
mp 8341 3269 16538
intro 16539
gen 16540
mp 16435 16494 16541
intro 16542
dne 16543
mp 37 3269 16544
intro 16545
gen 16546
mp 16384 16429 16547
intro 16548
dne 16549
intro 16550
intro 16551
gen 16552
gen 16553
intro 16554
gen 16555
mp 16362 16378 16556
mp 1703 16298 16557
intro 16558
imp 1659 244
all 16560
imp 1686 16561
all 16562
imp 1646 244
all 16564
ind 1686
spec 235 0 3269
subst 244 51 1 16370 16567
intro 16568
gen 16569
mp 16565 16566 16570
= 5 303
imp 16572 89
imp 1826 16573
imp 16574 89
imp 16575 89
all 16576
imp 16577 89
imp 16356 16578
spec 1683 5 3269
spec 16579 1 16580
mp 1659 16581 3269
subst 8274 5 1674 3269 8305
= 231 576
imp 16584 89
all 16585
imp 16586 89
= 231 583
imp 16588 89
all 16589
imp 16590 89
imp 244 16591
imp 16587 16592
spec 251 168 3269
spec 16593 1 16594
spec 235 17 3269
mp 6852 16595 16596
imp 1826 244
spec 16598 1 3269
mp 1673 16599 3269
mp 244 16597 16600
subst 244 1674 5 16583 16601
intro 16602
mp 1675 3269 3269
intro 16604
intro 16605
mp 1677 3269 16606
intro 16607
dne 16608
mp 1675 16603 16609
intro 16610
mp 1673 3269 3269
intro 16612
intro 16613
mp 1677 3269 16614
intro 16615
dne 16616
mp 1673 16611 16617
intro 16618
mp 1678 16619 3269
mp 240 3269 16620
intro 16621
gen 16622
mp 1680 16582 16623
intro 16624
dne 16625
intro 16626
gen 16627
intro 16628
gen 16629
mp 16563 16571 16630
mp 1687 16559 16631
intro 16632
imp 16384 89
= 112 586
imp 16635 89
imp 7027 16636
imp 16637 89
imp 16638 89
all 16639
imp 16640 89
s 11905
= 7 16642
imp 16643 89
all 16644
imp 16645 89
* 1 16642
+ 16647 5
= 112 16648
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
imp 16646 16653
imp 16654 89
imp 16655 89
all 16656
= 379 333
imp 16658 89
all 16659
imp 16660 89
imp 16661 89
imp 322 16662
imp 16663 89
imp 16664 89
all 16665
imp 16666 89
all 16667
spec 350 5 3269
spec 16668 1 16669
spec 348 112 16670
= 127 10751
imp 16672 89
imp 9512 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
spec 16676 1 3269
= 127 741
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
imp 739 16684
imp 16685 89
= 527 333
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
imp 322 16691
imp 16692 89
= 527 1562
imp 16694 89
all 16695
imp 16696 89
imp 16697 89
imp 1561 16698
imp 16699 89
imp 16693 16700
imp 1796 16701
all 16702
all 16703
= 169 1801
imp 16705 89
all 16706
imp 16707 89
+ 1806 17
= 127 16709
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
imp 16708 16714
imp 16715 89
imp 16716 89
imp 16704 16717
imp 16718 89
imp 16719 89
imp 16686 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
spec 7025 17 3269
= 733 938
imp 16727 89
all 16728
imp 16729 89
+ 943 51
= 112 16731
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
imp 16730 16736
imp 16737 89
* 756 127
s 16739
= 1557 16740
imp 16741 89
all 16742
imp 16743 89
* 1 16740
+ 16745 1555
= 379 16746
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
imp 16744 16751
imp 16752 89
imp 1386 16753
imp 859 16754
all 16755
all 16756
imp 16757 16656
imp 16758 89
imp 16759 89
imp 16738 16760
imp 16761 89
spec 16723 5 3269
mp 16738 3269 3269
= 7 399
imp 16765 89
all 16766
imp 16767 89
* 1 399
+ 16769 5
= 527 16770
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 16768 16775
imp 16776 89
+ 16143 1
* 6842 379
s 16779
= 16778 16780
imp 16781 89
all 16782
imp 16783 89
* 1 16780
+ 16785 2189
= 527 16786
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
imp 16784 16791
imp 16792 89
imp 16777 16793
imp 7852 16794
* 756 527
s 16796
= 1557 16797
imp 16798 89
all 16799
imp 16800 89
* 1 16797
+ 16802 1555
= 534 16803
imp 16804 89
all 16805
imp 16806 89
imp 16807 89
imp 16801 16808
imp 16809 89
imp 543 16810
imp 4495 16811
all 16812
spec 16813 5 3269
spec 16795 1 16814
= 6277 1704
imp 16816 89
all 16817
imp 16818 89
= 9708 5
imp 16820 89
all 16821
imp 16822 89
imp 16823 9232
imp 8053 16824
spec 9241 527 9242
spec 16825 804 16826
mp 859 16827 3269
spec 102 527 3269
mp 16819 16828 16829
mp 16302 16815 16830
mp 1386 16831 3269
intro 16832
intro 16833
gen 16834
gen 16835
mp 16757 3269 16836
mp 16655 16837 3269
intro 16838
mp 16759 16764 16839
intro 16840
mp 16762 16763 16841
intro 16842
mp 16725 16726 16843
intro 16844
mp 7027 3269 16845
+ 880 1
* 2364 17
s 16848
= 16847 16849
imp 16850 89
all 16851
imp 16852 89
* 1 16849
+ 16854 879
= 112 16855
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
imp 16853 16860
imp 16861 89
= 577 16849
imp 16863 89
all 16864
imp 16865 89
+ 16854 127
= 112 16867
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
imp 16866 16872
imp 16873 89
* 7586 112
s 16875
= 1727 16876
imp 16877 89
all 16878
imp 16879 89
* 1 16876
+ 16881 379
= 127 16882
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
imp 16880 16887
imp 16888 89
= 7 16876
imp 16890 89
all 16891
imp 16892 89
+ 16881 5
= 127 16894
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
imp 16893 16899
imp 16900 89
imp 16901 9604
imp 16889 16902
* 4518 127
s 16904
= 169 16905
imp 16906 89
all 16907
imp 16908 89
* 1 16905
+ 16910 17
= 379 16911
imp 16912 89
all 16913
imp 16914 89
imp 16915 89
imp 16909 16916
imp 16917 89
= 7 16905
imp 16919 89
all 16920
imp 16921 89
+ 16910 5
= 379 16923
imp 16924 89
all 16925
imp 16926 89
imp 16927 89
imp 16922 16928
imp 16929 89
imp 16930 104
imp 16918 16931
all 16932
= 169 399
imp 16934 89
all 16935
imp 16936 89
+ 16769 17
= 527 16938
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
imp 16937 16943
imp 16944 89
imp 16777 104
imp 16945 16946
all 16947
all 16948
= 534 477
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
imp 475 16954
imp 16955 89
= 534 632
imp 16957 89
all 16958
imp 16959 89
imp 16960 89
imp 631 16961
imp 16962 89
imp 16963 104
imp 16956 16964
all 16965
all 16966
all 16967
spec 645 17 3269
spec 16968 5 16969
spec 16949 576 16970
spec 16933 112 16971
spec 16903 586 16972
mp 16874 16973 3269
= 1727 578
imp 16975 89
all 16976
imp 16977 89
= 5482 804
imp 16979 89
all 16980
imp 16981 89
s 11908
= 7 16983
imp 16984 89
all 16985
imp 16986 89
* 1 16983
+ 16988 5
= 127 16989
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
imp 16987 16994
imp 16995 89
+ 1801 1
= 16997 16876
imp 16998 89
all 16999
imp 17000 89
+ 16881 1800
= 127 17002
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
imp 17001 17007
imp 17008 89
imp 16996 17009
imp 16982 17010
imp 16302 16754
all 17012
spec 17013 127 3269
spec 17011 1 17014
spec 92 576 3269
mp 16978 17015 17016
mp 16655 17017 3269
mp 16862 16974 17018
mp 16635 16846 17019
intro 17020
mp 16638 16679 17021
intro 17022
mp 16678 3269 17023
intro 17024
gen 17025
mp 16657 16671 17026
intro 17027
dne 17028
intro 17029
mp 843 3269 3269
intro 17031
intro 17032
mp 1649 3269 17033
intro 17034
dne 17035
mp 843 17030 17036
intro 17037
mp 1601 3269 3269
intro 17039
intro 17040
mp 1649 3269 17041
intro 17042
dne 17043
mp 1601 17038 17044
intro 17045
mp 1650 3269 3269
intro 17047
intro 17048
mp 1652 3269 17049
intro 17050
dne 17051
mp 1650 17046 17052
intro 17053
mp 748 3269 3269
intro 17055
intro 17056
mp 1652 3269 17057
intro 17058
dne 17059
mp 748 17054 17060
intro 17061
mp 1653 17062 3269
mp 16641 3269 17063
intro 17064
gen 17065
mp 1655 3269 17066
intro 17067
dne 17068
mp 16634 3269 17069
intro 17070
gen 17071
mp 1658 3269 17072
intro 17073
dne 17074
intro 17075
gen 17076
gen 17077
mp 1684 16633 17078
intro 17079
= 5 51
= 17 51
= 577 938
imp 17083 89
all 17084
imp 17085 89
+ 943 127
= 112 17087
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
imp 17086 17092
imp 17093 89
= 7 938
imp 17095 89
all 17096
imp 17097 89
+ 943 5
= 112 17099
imp 17100 89
all 17101
imp 17102 89
imp 17103 89
imp 17098 17104
imp 17105 89
imp 17106 8345
imp 17094 17107
= 169 1156
imp 17109 89
all 17110
imp 17111 89
+ 1161 17
= 127 17113
imp 17114 89
all 17115
imp 17116 89
imp 17117 89
imp 17112 17118
imp 17119 89
= 7 1156
imp 17121 89
all 17122
imp 17123 89
+ 1161 5
= 127 17125
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
imp 17124 17130
imp 17131 89
imp 17132 104
imp 17120 17133
all 17134
= 527 477
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
imp 475 17140
imp 17141 89
= 527 632
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
imp 631 17147
imp 17148 89
imp 17149 104
imp 17142 17150
all 17151
all 17152
all 17153
spec 645 5 3269
spec 17154 1 17155
spec 643 0 17156
spec 17135 17 17157
spec 17108 51 17158
mp 787 17159 3269
mp 748 17160 3269
intro 17161
mp 787 3269 3269
intro 17163
intro 17164
mp 1636 3269 17165
intro 17166
dne 17167
mp 787 17162 17168
intro 17169
mp 1573 3269 3269
intro 17171
intro 17172
mp 1636 3269 17173
intro 17174
dne 17175
mp 1573 17170 17176
intro 17177
mp 1637 3269 3269
intro 17179
intro 17180
mp 1639 3269 17181
intro 17182
dne 17183
mp 1637 17178 17184
intro 17185
mp 1639 3269 17057
intro 17187
dne 17188
mp 748 17186 17189
intro 17190
mp 1640 17191 3269
mp 17082 3269 17192
intro 17193
gen 17194
mp 1642 3269 17195
intro 17196
dne 17197
mp 17081 3269 17198
intro 17199
gen 17200
mp 1645 3269 17201
intro 17202
dne 17203
intro 17204
gen 17205
mp 1648 17080 17206
intro 17207
imp 1659 89
all 17209
imp 17210 89
imp 1634 17211
all 17212
imp 1646 89
all 17214
imp 17215 89
ind 1634
spec 17214 51 3269
mp 1584 17218 3269
intro 17219
mp 17216 17217 17220
imp 16356 89
all 17222
imp 17223 89
spec 17222 58 3269
s 7492
+ 17226 1
= 17227 16307
imp 17228 89
all 17229
imp 17230 89
+ 16312 7492
= 17 17232
imp 17233 89
all 17234
imp 17235 89
imp 17236 89
imp 17231 17237
imp 17238 89
imp 17239 89
imp 16305 17240
imp 17241 89
imp 17242 89
imp 748 17243
imp 17244 89
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
all 17249
imp 17250 89
imp 1673 17251
spec 1630 5 3269
spec 17252 1 17253
mp 1598 17254 3269
mp 1628 17225 17255
intro 17256
mp 17224 3269 17257
intro 17258
gen 17259
mp 1633 3269 17260
intro 17261
dne 17262
intro 17263
gen 17264
mp 17213 17221 17265
mp 1635 17208 17266
intro 17267
s 3307
+ 17269 1
= 17270 16307
imp 17271 89
all 17272
imp 17273 89
+ 16312 3307
= 17 17275
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
imp 17274 17280
imp 17281 89
imp 17282 89
imp 16305 17283
imp 17284 89
imp 17285 89
imp 748 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
* 804 379
s 17295
+ 17296 1
= 17297 16393
imp 17298 89
all 17299
imp 17300 89
+ 16398 17295
= 17 17302
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
imp 17301 17307
imp 17308 89
imp 17309 89
imp 16391 17310
imp 17311 89
imp 17312 89
imp 748 17313
imp 17314 89
imp 17315 89
all 17316
imp 17317 89
imp 17318 89
all 17319
imp 17320 89
= 7 396
imp 17322 89
all 17323
imp 17324 89
* 1 396
+ 17326 5
= 527 17327
imp 17328 89
all 17329
imp 17330 89
imp 17331 89
imp 17325 17332
imp 17333 89
imp 17334 340
imp 16388 17335
all 17336
all 17337
imp 17338 89
imp 17309 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
all 17345
imp 543 340
imp 4495 17347
all 17348
all 17349
imp 17350 89
imp 16471 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
all 17357
imp 17358 89
= 972 707
imp 17360 89
all 17361
imp 17362 89
imp 17363 89
imp 704 17364
imp 17365 89
imp 17366 340
imp 698 17367
all 17368
all 17369
imp 17370 89
imp 694 17371
imp 17372 89
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
all 17379
all 17380
spec 730 5 3269
spec 17381 1 17382
spec 728 298 17383
spec 17359 3244 17384
* 1704 527
s 17386
+ 17387 1
= 17388 4520
imp 17389 89
all 17390
imp 17391 89
+ 4525 17386
= 17 17393
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
imp 17392 17398
imp 17399 89
imp 17400 89
imp 6496 17401
imp 17402 89
imp 17403 89
imp 748 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
imp 17409 89
all 17410
imp 17411 89
* 1901 534
s 17413
+ 17414 1
= 17415 4574
imp 17416 89
all 17417
imp 17418 89
+ 4579 17413
= 17 17420
imp 17421 89
all 17422
imp 17423 89
imp 17424 89
imp 17419 17425
imp 17426 89
imp 17427 89
imp 6657 17428
imp 17429 89
imp 17430 89
imp 748 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
= 112 741
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
imp 739 17444
imp 17445 89
= 379 1562
imp 17447 89
all 17448
imp 17449 89
imp 17450 89
imp 1561 17451
imp 17452 89
imp 16664 17453
imp 4495 17454
all 17455
all 17456
= 112 17393
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
imp 17392 17462
imp 17463 89
imp 17464 89
imp 17457 17465
imp 17466 89
imp 17467 89
imp 17446 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
spec 17437 5 3269
spec 17471 1 3269
= 733 1156
imp 17476 89
all 17477
imp 17478 89
+ 1161 51
= 127 17480
imp 17481 89
all 17482
imp 17483 89
imp 17484 89
imp 17479 17485
imp 17486 89
= 231 804
imp 17488 89
all 17489
imp 17490 89
= 231 1704
imp 17492 89
all 17493
imp 17494 89
= 7 923
imp 17496 89
all 17497
imp 17498 89
+ 928 5
= 379 17500
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
imp 17499 17505
imp 17506 89
imp 17507 17106
imp 17495 17508
spec 17337 0 3269
spec 17509 51 17510
spec 235 379 3269
mp 17491 17511 17512
mp 17487 17513 3269
mp 748 3269 17514
= 5 534
imp 17516 89
* 756 379
s 17518
= 1557 17519
imp 17520 89
all 17521
imp 17522 89
* 1 17519
+ 17524 1555
= 527 17525
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
imp 17523 17530
imp 17531 89
= 6644 1901
imp 17533 89
all 17534
imp 17535 89
= 6843 1866
imp 17537 89
all 17538
imp 17539 89
* 6842 527
s 17541
= 7 17542
imp 17543 89
all 17544
imp 17545 89
* 1 17542
+ 17547 5
= 534 17548
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
imp 17546 17553
imp 17554 89
* 6842 127
s 17556
= 7 17557
imp 17558 89
all 17559
imp 17560 89
* 1 17557
+ 17562 5
= 379 17563
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
imp 17561 17568
imp 17569 89
imp 17555 17570
imp 17540 17571
imp 714 17334
imp 4549 17573
all 17574
spec 17575 6 3269
spec 17572 58 17576
= 6843 6
imp 17578 89
all 17579
imp 17580 89
imp 9232 17581
spec 175 6 3269
spec 17582 534 17583
mp 1796 17584 3269
mp 17536 17577 17585
= 680 972
imp 17587 89
all 17588
imp 17589 89
* 298 527
s 17591
= 7 17592
imp 17593 89
all 17594
imp 17595 89
* 1 17592
+ 17597 5
= 534 17598
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
imp 17596 17603
imp 17604 89
= 16778 17542
imp 17606 89
all 17607
imp 17608 89
+ 17547 2189
= 534 17610
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
imp 17609 17615
imp 17616 89
imp 17605 17617
imp 17590 17618
* 756 534
s 17620
= 1557 17621
imp 17622 89
all 17623
imp 17624 89
* 1 17621
+ 17626 1555
= 705 17627
imp 17628 89
all 17629
imp 17630 89
imp 17631 89
imp 17625 17632
imp 17633 89
imp 714 17634
imp 1897 17635
all 17636
spec 17637 5 3269
spec 17619 1 17638
mp 1796 17639 3269
all 17575
imp 2133 1487
all 17642
all 17643
= 680 1866
imp 17645 89
all 17646
imp 17647 89
imp 639 17605
imp 17648 17649
imp 17644 17650
imp 4714 714
imp 2097 17652
all 17653
all 17654
imp 17334 714
imp 4549 17656
imp 17655 17657
all 17658
* 168 961
s 17660
= 7 17661
imp 17662 89
all 17663
imp 17664 89
* 1 17661
+ 17666 5
= 952 17667
imp 17668 89
all 17669
imp 17670 89
imp 17671 89
imp 17665 17672
imp 17673 89
imp 17674 1486
imp 526 17675
all 17676
all 17677
imp 543 1486
imp 1494 17679
imp 17678 17680
all 17681
all 17682
* 168 952
s 17684
= 7 17685
imp 17686 89
all 17687
imp 17688 89
* 1 17685
+ 17690 5
= 1764 17691
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
imp 17689 17696
imp 17697 89
= 961 536
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
imp 533 17703
imp 17704 89
imp 17698 17705
imp 526 17706
all 17707
all 17708
= 705 658
imp 17710 89
all 17711
imp 17712 89
imp 17713 89
imp 656 17714
imp 17715 89
imp 17716 4714
imp 1494 17717
imp 17709 17718
all 17719
all 17720
all 17721
* 168 1764
s 17723
= 7 17724
imp 17725 89
all 17726
imp 17727 89
* 1 17724
+ 17729 5
= 1332 17730
imp 17731 89
all 17732
imp 17733 89
imp 17734 89
imp 17728 17735
imp 17736 89
imp 17737 543
imp 526 17738
all 17739
all 17740
imp 1386 17674
imp 1494 17742
imp 17741 17743
all 17744
all 17745
all 17746
all 17747
= 1756 1479
imp 17749 89
all 17750
imp 17751 89
imp 17752 89
imp 1477 17753
imp 17754 89
imp 17755 543
imp 526 17756
all 17757
all 17758
= 1764 536
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
imp 533 17764
imp 17765 89
imp 1386 17766
imp 1494 17767
imp 17759 17768
all 17769
all 17770
all 17771
all 17772
all 17773
spec 1503 379 3269
spec 17774 127 17775
spec 17748 112 17776
spec 17722 17 17777
spec 17683 1704 17778
spec 17659 5 17779
spec 17651 1 17780
mp 17641 17781 3269
mp 16388 17782 3269
mp 340 17783 3269
mp 17334 17640 17784
mp 17532 17586 17785
intro 17786
imp 8858 89
imp 17788 9232
imp 121 17789
spec 210 5 3269
spec 17790 534 17791
= 680 6
imp 17793 89
all 17794
imp 17795 89
imp 17796 121
spec 267 5 3269
spec 17797 534 17798
mp 16388 17799 3269
mp 1379 17792 17800
mp 17517 17801 3269
mp 1796 17787 17802
mp 1569 3269 17803
intro 17804
* 6 17
s 17806
+ 17807 1
* 6485 127
s 17809
= 17808 17810
imp 17811 89
all 17812
imp 17813 89
* 1 17810
+ 17815 17806
= 379 17816
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
imp 17814 17821
imp 17822 89
subst 8274 5 534 3269 8305
+ 1868 1
* 2137 127
s 17826
= 17825 17827
imp 17828 89
all 17829
imp 17830 89
* 1 17827
+ 17832 1867
= 379 17833
imp 17834 89
all 17835
imp 17836 89
imp 17837 89
imp 17831 17838
imp 17839 89
= 7 10757
imp 17841 89
all 17842
imp 17843 89
* 1 10757
+ 17845 5
= 127 17846
imp 17847 89
all 17848
imp 17849 89
imp 17850 89
imp 17844 17851
imp 17852 89
= 1705 10757
imp 17854 89
all 17855
imp 17856 89
+ 17845 534
= 127 17858
imp 17859 89
all 17860
imp 17861 89
imp 17862 89
imp 17857 17863
imp 17864 89
= 7149 10784
imp 17866 89
all 17867
imp 17868 89
* 1 10784
+ 17870 705
= 379 17871
imp 17872 89
all 17873
imp 17874 89
imp 17875 89
imp 17869 17876
imp 17877 89
= 7 10784
imp 17879 89
all 17880
imp 17881 89
+ 17870 5
= 379 17883
imp 17884 89
all 17885
imp 17886 89
imp 17887 89
imp 17882 17888
imp 17889 89
imp 17890 15977
imp 17878 17891
= 169 10811
imp 17893 89
all 17894
imp 17895 89
* 1 10811
+ 17897 17
= 527 17898
imp 17899 89
all 17900
imp 17901 89
imp 17902 89
imp 17896 17903
imp 17904 89
= 7 10811
imp 17906 89
all 17907
imp 17908 89
+ 17897 5
= 527 17910
imp 17911 89
all 17912
imp 17913 89
imp 17914 89
imp 17909 17915
imp 17916 89
imp 17917 104
imp 17905 17918
all 17919
= 169 17592
imp 17921 89
all 17922
imp 17923 89
+ 17597 17
= 534 17925
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
imp 17924 17930
imp 17931 89
imp 17605 104
imp 17932 17933
all 17934
all 17935
= 705 477
imp 17937 89
all 17938
imp 17939 89
imp 17940 89
imp 475 17941
imp 17942 89
= 705 632
imp 17944 89
all 17945
imp 17946 89
imp 17947 89
imp 631 17948
imp 17949 89
imp 17950 104
imp 17943 17951
all 17952
all 17953
all 17954
spec 645 112 3269
spec 17955 17 17956
spec 17936 534 17957
spec 17920 527 17958
spec 17892 1 17959
* 1901 379
s 17961
= 1705 17962
imp 17963 89
all 17964
imp 17965 89
* 1 17962
+ 17967 534
= 527 17968
imp 17969 89
all 17970
imp 17971 89
imp 17972 89
imp 17966 17973
imp 17974 89
= 7149 1901
imp 17976 89
all 17977
imp 17978 89
= 8540 1866
imp 17980 89
all 17981
imp 17982 89
* 1866 527
s 17984
= 7 17985
imp 17986 89
all 17987
imp 17988 89
* 1 17985
+ 17990 5
= 534 17991
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
imp 17989 17996
imp 17997 89
imp 17998 17890
imp 17983 17999
spec 17575 534 3269
spec 18000 527 18001
spec 92 1704 3269
mp 17979 18002 18003
mp 17975 18004 3269
mp 17865 17960 18005
= 169 440
imp 18007 89
all 18008
imp 18009 89
* 1 440
+ 18011 17
= 379 18012
imp 18013 89
all 18014
imp 18015 89
imp 18016 89
imp 18010 18017
imp 18018 89
subst 18019 5 534 3269 3269
mp 17853 18006 18020
subst 17840 527 1 18021 3269
subst 17823 534 5 17824 18022
mp 1569 3269 18023
intro 18024
mp 17517 17805 18025
intro 18026
dne 18027
intro 18028
intro 18029
gen 18030
gen 18031
mp 16391 3269 18032
mp 17309 18033 3269
intro 18034
mp 17312 17515 18035
intro 18036
mp 17315 17475 18037
intro 18038
mp 17473 17474 18039
intro 18040
intro 18041
mp 17338 3269 3269
intro 18043
intro 18044
mp 17340 3269 18045
intro 18046
dne 18047
mp 17338 18042 18048
intro 18049
mp 17309 3269 3269
intro 18051
intro 18052
mp 17340 3269 18053
intro 18054
dne 18055
mp 17309 18050 18056
intro 18057
mp 17341 18058 3269
mp 17439 3269 18059
intro 18060
gen 18061
mp 17343 3269 18062
intro 18063
dne 18064
mp 17412 3269 18065
intro 18066
gen 18067
mp 17346 17385 18068
intro 18069
dne 18070
intro 18071
mp 694 3269 3269
intro 18073
intro 18074
mp 1588 3269 18075
intro 18076
dne 18077
mp 694 18072 18078
intro 18079
mp 1587 3269 3269
intro 18081
intro 18082
mp 1588 3269 18083
intro 18084
dne 18085
mp 1587 18080 18086
intro 18087
mp 1589 3269 3269
intro 18089
intro 18090
mp 1591 3269 18091
intro 18092
dne 18093
mp 1589 18088 18094
intro 18095
mp 1591 3269 17057
intro 18097
dne 18098
mp 748 18096 18099
intro 18100
mp 1592 18101 3269
mp 17321 3269 18102
intro 18103
gen 18104
mp 1594 3269 18105
intro 18106
dne 18107
mp 17294 3269 18108
intro 18109
gen 18110
mp 1597 3269 18111
intro 18112
dne 18113
intro 18114
gen 18115
gen 18116
mp 1631 17268 18117
intro 18118
= 51 741
imp 18120 89
all 18121
imp 18122 89
imp 18123 89
imp 739 18124
imp 18125 89
= 51 333
imp 18127 89
all 18128
imp 18129 89
imp 18130 89
imp 322 18131
imp 18132 89
= 51 1562
imp 18134 89
all 18135
imp 18136 89
imp 18137 89
imp 1561 18138
imp 18139 89
imp 18133 18140
imp 752 18141
all 18142
all 18143
imp 18126 89
imp 18144 18145
imp 18146 89
imp 18147 89
imp 18126 18148
imp 18149 89
imp 18150 89
all 18151
imp 18152 89
spec 1582 51 3269
* 51 51
s 18155
= 733 18156
imp 18157 89
all 18158
imp 18159 89
* 1 18156
+ 18161 51
= 51 18162
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
imp 18160 18167
imp 18168 89
* 168 51
s 18170
= 7 18171
imp 18172 89
all 18173
imp 18174 89
* 1 18171
+ 18176 5
= 51 18177
imp 18178 89
all 18179
imp 18180 89
imp 18181 89
imp 18175 18182
imp 18183 89
* 756 51
s 18185
= 1557 18186
imp 18187 89
all 18188
imp 18189 89
* 1 18186
+ 18191 1555
= 51 18192
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
imp 18190 18197
imp 18198 89
imp 18184 18199
imp 752 18200
all 18201
all 18202
imp 18169 89
imp 18203 18204
imp 18205 89
imp 18206 89
imp 18169 18207
imp 18208 89
spec 18151 51 3269
+ 732 0
= 18211 18156
spec 18158 0 3269
= 18211 1
= 1 18156
= 18156 1
= 18156 193
spec 56 51 3269
refl 18156
law 18219
subst 18217 18155 51 18218 18220
subst 18216 732 3340 3481 18221
subst 18215 18156 3340 18222 18220
+ 3340 0
add0 3340
law 18225
= 18211 5800
refl 18211
law 18228
subst 18227 732 3340 3481 18229
subst 18214 18224 3340 18226 18230
subst 18214 3340 18156 18223 18231
mp 18212 18213 18232
intro 18233
mp 18160 3269 18234
* 0 18156
+ 18236 51
= 51 18237
spec 18164 0 3269
= 1 18237
= 18237 1
+ 0 51
spec 3 51 3269
= 18237 5786
= 18236 1
* 0 3340
spec 49 3340 3269
= 18236 48
refl 18236
law 18249
subst 18248 18156 3340 18222 18250
subst 18245 18246 0 18247 18251
refl 18237
law 18253
subst 18244 18236 0 18252 18254
subst 18241 18242 51 18243 18255
subst 18240 18237 51 18256 18254
mp 18238 18239 18257
intro 18258
mp 18166 18235 18259
intro 18260
mp 18169 3269 18261
imp 97 9232
imp 6789 18263
spec 9241 0 9242
spec 18264 5 18265
mp 752 18266 3269
spec 97 5 3269
mp 6707 18267 18268
mp 9227 9228 18269
intro 18270
dne 18271
intro 18272
intro 18273
gen 18274
gen 18275
mp 18203 3269 18276
mp 18169 18277 18261
intro 18278
mp 18206 18262 18279
intro 18280
mp 18209 18210 18281
intro 18282
mp 18153 18154 18283
intro 18284
mp 1584 18119 18285
intro 18286
imp 204 89
spec 574 1 3269
spec 573 5 18289
mp 18288 18290 3269
mp 186 3269 18291
intro 18292
dne 18293
intro 18294
gen 18295
gen 18296
mp 1554 18287 18297
intro 18298
imp 16302 875
all 18300
all 18301
s 12562
+ 18303 1
= 18304 16307
imp 18305 89
all 18306
imp 18307 89
+ 16312 12562
= 17 18309
imp 18310 89
all 18311
imp 18312 89
imp 18313 89
imp 18308 18314
imp 18315 89
imp 18316 89
imp 18302 18317
imp 18318 89
imp 18319 89
imp 748 18320
imp 18321 89
imp 18322 89
all 18323
imp 18324 89
imp 18325 89
all 18326
imp 18327 89
* 5 972
s 18329
+ 18330 1
= 18331 758
imp 18332 89
all 18333
imp 18334 89
+ 763 18329
= 127 18336
imp 18337 89
all 18338
imp 18339 89
imp 18340 89
imp 18335 18341
imp 18342 89
imp 340 18343
imp 16388 18344
all 18345
all 18346
s 12583
+ 18348 1
= 18349 16393
imp 18350 89
all 18351
imp 18352 89
+ 16398 12583
= 17 18354
imp 18355 89
all 18356
imp 18357 89
imp 18358 89
imp 18353 18359
imp 18360 89
imp 18361 89
imp 18347 18362
imp 18363 89
imp 18364 89
imp 748 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 18370 89
all 18371
imp 18372 89
imp 18361 17339
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
imp 18378 89
all 18379
spec 17359 3342 17384
* 5 961
s 18382
+ 18383 1
= 18384 758
imp 18385 89
all 18386
imp 18387 89
+ 763 18382
= 127 18389
imp 18390 89
all 18391
imp 18392 89
imp 18393 89
imp 18388 18394
imp 18395 89
imp 340 18396
imp 4495 18397
all 18398
all 18399
s 12861
+ 18401 1
= 18402 4520
imp 18403 89
all 18404
imp 18405 89
+ 4525 12861
= 17 18407
imp 18408 89
all 18409
imp 18410 89
imp 18411 89
imp 18406 18412
imp 18413 89
imp 18414 89
imp 18400 18415
imp 18416 89
imp 18417 89
imp 748 18418
imp 18419 89
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
* 5 952
s 18427
+ 18428 1
= 18429 758
imp 18430 89
all 18431
imp 18432 89
+ 763 18427
= 127 18434
imp 18435 89
all 18436
imp 18437 89
imp 18438 89
imp 18433 18439
imp 18440 89
imp 340 18441
imp 4549 18442
all 18443
all 18444
s 15575
+ 18446 1
= 18447 4574
imp 18448 89
all 18449
imp 18450 89
+ 4579 15575
= 17 18452
imp 18453 89
all 18454
imp 18455 89
imp 18456 89
imp 18451 18457
imp 18458 89
imp 18459 89
imp 18445 18460
imp 18461 89
imp 18462 89
imp 748 18463
imp 18464 89
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
= 379 18389
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
imp 18388 18476
imp 18477 89
imp 16664 18478
imp 4495 18479
all 18480
all 18481
= 112 18407
imp 18483 89
all 18484
imp 18485 89
imp 18486 89
imp 18406 18487
imp 18488 89
imp 18489 89
imp 18482 18490
imp 18491 89
imp 18492 89
imp 17446 18493
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
spec 18469 5 3269
spec 18496 1 3269
= 18331 17519
imp 18501 89
all 18502
imp 18503 89
+ 17524 18329
= 527 18505
imp 18506 89
all 18507
imp 18508 89
imp 18509 89
imp 18504 18510
imp 18511 89
spec 17572 14609 17576
mp 17536 18513 17585
= 18384 17542
imp 18515 89
all 18516
imp 18517 89
+ 17547 18382
= 534 18519
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
imp 18518 18524
imp 18525 89
imp 17605 18526
imp 17590 18527
= 18429 17621
imp 18529 89
all 18530
imp 18531 89
+ 17626 18427
= 705 18533
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
imp 18532 18538
imp 18539 89
imp 714 18540
imp 1897 18541
all 18542
spec 18543 5 3269
spec 18528 1 18544
mp 1796 18545 3269
mp 17334 18546 17784
mp 18512 18514 18547
intro 18548
mp 1796 18549 17802
mp 18343 3269 18550
intro 18551
* 17 961
s 18553
+ 18554 1
= 18555 17810
imp 18556 89
all 18557
imp 18558 89
+ 17815 18553
= 379 18560
imp 18561 89
all 18562
imp 18563 89
imp 18564 89
imp 18559 18565
imp 18566 89
= 18384 17827
imp 18568 89
all 18569
imp 18570 89
+ 17832 18382
= 379 18572
imp 18573 89
all 18574
imp 18575 89
imp 18576 89
imp 18571 18577
imp 18578 89
subst 18579 527 1 18021 3269
subst 18567 534 5 17824 18580
mp 18343 3269 18581
intro 18582
mp 17517 18552 18583
intro 18584
dne 18585
intro 18586
intro 18587
gen 18588
gen 18589
mp 18347 3269 18590
mp 18361 18591 3269
intro 18592
mp 18364 17515 18593
intro 18594
mp 18367 18500 18595
intro 18596
mp 18498 18499 18597
intro 18598
intro 18599
mp 18374 3269 18045
intro 18601
dne 18602
mp 17338 18600 18603
intro 18604
mp 18361 3269 3269
intro 18606
intro 18607
mp 18374 3269 18608
intro 18609
dne 18610
mp 18361 18605 18611
intro 18612
mp 18375 18613 3269
mp 18471 3269 18614
intro 18615
gen 18616
mp 18377 3269 18617
intro 18618
dne 18619
mp 18426 3269 18620
intro 18621
gen 18622
mp 18380 18381 18623
intro 18624
dne 18625
intro 18626
mp 1509 3269 18075
intro 18628
dne 18629
mp 694 18627 18630
intro 18631
mp 1507 3269 3269
intro 18633
intro 18634
mp 1509 3269 18635
intro 18636
dne 18637
mp 1507 18632 18638
intro 18639
mp 1510 3269 3269
intro 18641
intro 18642
mp 1512 3269 18643
intro 18644
dne 18645
mp 1510 18640 18646
intro 18647
mp 1512 3269 17057
intro 18649
dne 18650
mp 748 18648 18651
intro 18652
mp 1513 18653 3269
mp 18373 3269 18654
intro 18655
gen 18656
mp 1515 3269 18657
intro 18658
dne 18659
mp 18328 3269 18660
intro 18661
gen 18662
mp 1518 3269 18663
intro 18664
dne 18665
intro 18666
gen 18667
gen 18668
gen 18669
mp 1550 18299 18670
intro 18671
* 298 534
s 18673
= 7 18674
imp 18675 89
all 18676
imp 18677 89
* 1 18674
+ 18679 5
= 705 18680
imp 18681 89
all 18682
imp 18683 89
imp 18684 89
imp 18678 18685
imp 18686 89
imp 18687 89
all 18688
imp 1486 89
all 18690
imp 18691 89
= 961 333
imp 18693 89
all 18694
imp 18695 89
imp 18696 89
imp 322 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
all 18702
spec 350 527 3269
spec 18703 379 18704
spec 18692 5 18705
= 169 18674
imp 18707 89
all 18708
imp 18709 89
+ 18679 17
= 705 18711
imp 18712 89
all 18713
imp 18714 89
imp 18715 89
imp 18710 18716
imp 18717 89
= 7 967
imp 18719 89
all 18720
imp 18721 89
+ 973 5
= 972 18723
imp 18724 89
all 18725
imp 18726 89
imp 18727 89
imp 18722 18728
imp 18729 89
= 7 1024
imp 18731 89
all 18732
imp 18733 89
+ 1029 5
= 534 18735
imp 18736 89
all 18737
imp 18738 89
imp 18739 89
imp 18734 18740
imp 18741 89
imp 18742 104
imp 1037 18743
* 578 534
s 18745
= 169 18746
imp 18747 89
all 18748
imp 18749 89
* 1 18746
+ 18751 17
= 705 18752
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
imp 18750 18757
imp 18758 89
= 7 18746
imp 18760 89
all 18761
imp 18762 89
+ 18751 5
= 705 18764
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
imp 18763 18769
imp 18770 89
imp 18771 104
imp 18759 18772
all 18773
* 298 705
s 18775
= 169 18776
imp 18777 89
all 18778
imp 18779 89
* 1 18776
+ 18781 17
= 972 18782
imp 18783 89
all 18784
imp 18785 89
imp 18786 89
imp 18780 18787
imp 18788 89
= 7 18776
imp 18790 89
all 18791
imp 18792 89
+ 18781 5
= 972 18794
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
imp 18793 18799
imp 18800 89
imp 18801 104
imp 18789 18802
all 18803
all 18804
= 961 477
imp 18806 89
all 18807
imp 18808 89
imp 18809 89
imp 475 18810
imp 18811 89
= 961 632
imp 18813 89
all 18814
imp 18815 89
imp 18816 89
imp 631 18817
imp 18818 89
imp 18819 104
imp 18812 18820
all 18821
all 18822
all 18823
spec 645 379 3269
spec 18824 127 18825
spec 18805 17 18826
spec 18774 1 18827
spec 18744 5 18828
imp 18730 18742
imp 2313 18830
imp 698 17652
all 18832
spec 18833 17 3269
spec 18831 1 18834
mp 2638 18835 3269
mp 18687 18836 3269
mp 16777 18829 18837
mp 16945 18838 3269
subst 18730 1 5 18839 3269
mp 18718 3269 18840
intro 18841
gen 18842
mp 18689 18706 18843
intro 18844
dne 18845
intro 18846
intro 18847
intro 18848
gen 18849
gen 18850
gen 18851
gen 18852
gen 18853
gen 18854
gen 18855
mp 1504 18672 18856
intro 18857
* 0 193
= 221 18859
= 220 18859
imp 18861 2692
= 3306 221
= 112 5
imp 18863 18864
all 18865
spec 229 5 3269
spec 18866 0 18867
spec 18862 1 18868
= 70 48
* 0 732
* 0 51
+ 1123 18872
+ 1443 18872
= 18874 1
* 18872 534
* 18872 705
= 18877 1
= 1 18871
= 18871 1
= 18871 48
refl 18871
law 18882
subst 18881 732 3340 3481 18883
subst 18880 18246 0 18247 18884
subst 18879 18871 0 18885 18883
* 0 534
spec 49 534 3269
= 18877 14609
spec 49 51 3269
refl 18876
law 18891
subst 18889 18872 0 18890 18892
subst 18878 18887 0 18888 18893
subst 18878 0 18871 18886 18894
s 1124
= 169 18896
imp 18897 89
all 18898
imp 18899 89
* 1 18896
+ 18901 17
= 127 18902
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
imp 18900 18907
imp 18908 89
= 231 534
imp 18910 89
all 18911
imp 18912 89
* 5 1764
s 18914
+ 18915 1
= 18916 758
imp 18917 89
all 18918
imp 18919 89
+ 763 18914
= 127 18921
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
imp 18920 18926
imp 18927 89
imp 340 18928
imp 752 18929
all 18930
all 18931
imp 18932 1426
imp 18933 89
imp 18934 89
imp 748 18935
imp 18936 89
imp 18937 89
all 18938
imp 18939 89
imp 18940 89
all 18941
imp 18942 89
imp 752 1348
all 18944
all 18945
imp 18946 1426
imp 18947 89
imp 18948 89
imp 748 18949
imp 18950 89
imp 18951 89
all 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
= 231 705
imp 18958 89
all 18959
imp 18960 89
s 3773
= 7 18962
imp 18963 89
all 18964
imp 18965 89
* 1 18962
+ 18967 5
= 379 18968
imp 18969 89
all 18970
imp 18971 89
imp 18972 89
imp 18966 18973
imp 18974 89
+ 1121 18872
= 18976 18877
imp 18975 18977
imp 18961 18978
imp 18957 18979
imp 752 3129
all 18981
all 18982
imp 18983 2788
imp 18984 89
imp 18985 89
imp 748 18986
imp 18987 89
imp 18988 89
all 18989
imp 18990 89
imp 18991 89
all 18992
imp 18993 89
= 25 972
imp 18995 89
all 18996
imp 18997 89
+ 1121 8272
* 8272 972
= 18999 19000
imp 17334 19001
imp 18998 19002
imp 18994 19003
all 19004
imp 859 4511
all 19006
all 19007
imp 19008 1364
imp 19009 89
imp 19010 89
imp 748 19011
imp 19012 89
imp 19013 89
all 19014
imp 19015 89
imp 19016 89
all 19017
imp 19018 89
= 25 961
imp 19020 89
all 19021
imp 19022 89
* 69 961
= 1387 19024
imp 543 19025
imp 19023 19026
imp 19019 19027
all 19028
all 19029
= 577 952
imp 19031 89
all 19032
imp 19033 89
= 680 3077
imp 19035 89
all 19036
imp 19037 89
+ 3082 112
= 961 19039
imp 19040 89
all 19041
imp 19042 89
imp 19043 89
imp 19038 19044
imp 19045 89
* 828 534
s 19047
= 7 19048
imp 19049 89
all 19050
imp 19051 89
* 1 19048
+ 19053 5
= 705 19054
imp 19055 89
all 19056
imp 19057 89
imp 19058 89
imp 19052 19059
imp 19060 89
imp 19061 998
imp 1208 19062
imp 19046 19063
imp 19034 19064
all 19065
all 19066
all 19067
all 19068
= 680 1764
imp 19070 89
all 19071
imp 19072 89
* 1764 127
+ 19074 112
s 19075
+ 19076 1
= 19077 952
imp 19078 89
all 19079
imp 19080 89
* 19076 972
s 19082
= 7 19083
imp 19084 89
all 19085
imp 19086 89
* 1 19083
+ 19088 5
= 961 19089
imp 19090 89
all 19091
imp 19092 89
imp 19093 89
imp 19087 19094
imp 19095 89
imp 19096 998
imp 3090 19097
imp 19081 19098
imp 19073 19099
all 19100
all 19101
all 19102
all 19103
= 733 705
imp 19105 89
all 19106
imp 19107 89
= 733 972
imp 19109 89
all 19110
imp 19111 89
= 379 1174
imp 19113 89
all 19114
imp 19115 89
imp 19116 89
imp 1173 19117
imp 19118 89
= 680 1332
imp 19120 89
all 19121
imp 19122 89
* 1332 127
+ 19124 112
s 19125
+ 19126 1
= 19127 1764
imp 19128 89
all 19129
imp 19130 89
* 19126 961
s 19132
= 7 19133
imp 19134 89
all 19135
imp 19136 89
* 1 19133
+ 19138 5
= 952 19139
imp 19140 89
all 19141
imp 19142 89
imp 19143 89
imp 19137 19144
imp 19145 89
imp 19146 998
imp 4755 19147
imp 19131 19148
imp 19123 19149
all 19150
all 19151
all 19152
all 19153
= 577 1764
imp 19155 89
all 19156
imp 19157 89
= 680 4742
imp 19159 89
all 19160
imp 19161 89
+ 4747 112
= 952 19163
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
imp 19162 19168
imp 19169 89
= 972 1255
imp 19171 89
all 19172
imp 19173 89
imp 19174 89
imp 1253 19175
imp 19176 89
= 972 1270
imp 19178 89
all 19179
imp 19180 89
imp 19181 89
imp 1268 19182
imp 19183 89
imp 19184 998
imp 19177 19185
imp 19170 19186
imp 19158 19187
all 19188
all 19189
all 19190
all 19191
imp 859 4565
all 19193
all 19194
imp 19195 1364
imp 19196 89
imp 19197 89
imp 748 19198
imp 19199 89
imp 19200 89
all 19201
imp 19202 89
imp 19203 89
all 19204
imp 19205 89
= 25 952
imp 19207 89
all 19208
imp 19209 89
* 69 952
= 1387 19211
imp 17716 19212
imp 19210 19213
imp 19206 19214
all 19215
all 19216
all 19217
imp 19192 19218
imp 19154 19219
imp 19119 19220
imp 4840 19221
imp 19112 19222
imp 3075 1279
imp 3063 19224
all 19225
all 19226
all 19227
all 19228
imp 859 4640
all 19230
all 19231
imp 19232 1364
imp 19233 89
imp 19234 89
imp 748 19235
imp 19236 89
imp 19237 89
all 19238
imp 19239 89
imp 19240 89
all 19241
imp 19242 89
* 69 1764
= 1387 19244
imp 1386 19245
imp 4658 19246
imp 19243 19247
all 19248
all 19249
all 19250
imp 19229 19251
imp 3059 19252
imp 1181 19253
imp 2994 19254
imp 2979 19255
all 19256
= 972 1162
imp 19258 89
all 19259
imp 19260 89
imp 19261 89
imp 1160 19262
imp 19263 89
= 1332 1201
imp 19265 89
all 19266
imp 19267 89
imp 19268 89
imp 1199 19269
imp 19270 89
* 4785 534
s 19272
= 7 19273
imp 19274 89
all 19275
imp 19276 89
* 1 19273
+ 19278 5
= 1332 19279
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
imp 19277 19284
imp 19285 89
imp 19286 998
imp 19271 19287
imp 4790 19288
imp 4782 19289
all 19290
all 19291
all 19292
all 19293
= 1332 1240
imp 19295 89
all 19296
imp 19297 89
imp 19298 89
imp 1239 19299
imp 19300 89
imp 19301 1279
imp 4725 19302
all 19303
all 19304
all 19305
all 19306
imp 1386 4716
imp 4699 19308
imp 4695 19309
all 19310
all 19311
all 19312
imp 19307 19313
imp 19294 19314
imp 1181 19315
imp 19264 19316
imp 4165 19317
all 19318
all 19319
* 4884 534
s 19321
= 7 19322
imp 19323 89
all 19324
imp 19325 89
* 1 19322
+ 19327 5
= 705 19328
imp 19329 89
all 19330
imp 19331 89
imp 19332 89
imp 19326 19333
imp 19334 89
imp 19335 998
imp 1208 19336
imp 4889 19337
imp 4881 19338
all 19339
all 19340
all 19341
all 19342
imp 4931 1280
all 19344
all 19345
all 19346
all 19347
imp 1386 5008
imp 4999 19349
imp 4995 19350
all 19351
all 19352
all 19353
imp 19348 19354
imp 19343 19355
imp 1181 19356
imp 1169 19357
imp 4231 19358
all 19359
all 19360
all 19361
= 5046 972
imp 19363 89
all 19364
imp 19365 89
* 5045 534
s 19367
= 7 19368
imp 19369 89
all 19370
imp 19371 89
* 1 19368
+ 19373 5
= 705 19374
imp 19375 89
all 19376
imp 19377 89
imp 19378 89
imp 19372 19379
imp 19380 89
imp 19381 998
imp 1208 19382
imp 19366 19383
imp 5042 19384
all 19385
all 19386
all 19387
all 19388
imp 1379 5147
imp 5140 19390
all 19391
all 19392
all 19393
imp 1285 19394
imp 19389 19395
imp 1181 19396
imp 1169 19397
imp 5023 19398
all 19399
all 19400
all 19401
all 19402
spec 1405 534 3269
spec 19403 527 19404
spec 19362 379 19405
spec 19320 127 19406
spec 19257 112 19407
spec 19223 17 19408
mp 19108 19409 3269
mp 3009 19410 3269
mp 1169 19411 3269
mp 19104 19412 3269
mp 19069 19413 3269
spec 19030 0 19414
spec 19005 51 19415
spec 18980 5 19416
spec 1437 534 3269
mp 18943 19417 19418
mp 18913 19419 3269
mp 18909 19420 3269
subst 18875 18876 18871 18895 19421
= 1 18874
+ 4096 0
add0 4096
law 19425
+ 4096 18872
+ 4098 18872
= 19428 4099
refl 19427
law 19430
subst 19429 18872 0 18890 19431
+ 1 18872
= 18874 19433
refl 18873
law 19435
subst 19434 1123 4096 4136 19436
subst 18875 19427 19424 19432 19437
subst 18875 19424 4096 19426 19438
subst 19423 18873 4096 19439 19436
subst 4110 4096 18873 19440 4136
subst 4110 18873 18871 19422 19441
subst 5880 1123 4096 4136 4134
subst 5882 4096 1123 19443 6355
subst 5882 1123 18871 19442 19444
subst 18870 732 193 3269 19445
mp 18860 18869 19446
mp 1985 3269 19447
intro 19448
gen 19449
mp 3279 3301 19450
intro 19451
dne 19452
intro 19453
intro 19454
intro 19455
intro 19456
intro 19457
intro 19458
intro 19459
gen 19460
gen 19461
gen 19462
gen 19463
gen 19464
gen 19465
gen 19466
mp 1471 18858 19467
intro 19468
s 3502
+ 19470 1
= 19471 758
imp 19472 89
all 19473
imp 19474 89
+ 763 3502
= 51 19476
imp 19477 89
all 19478
imp 19479 89
imp 19480 89
imp 19475 19481
imp 19482 89
imp 18133 19483
imp 752 19484
all 19485
all 19486
imp 19487 18145
imp 19488 89
imp 19489 89
imp 18126 19490
imp 19491 89
imp 19492 89
all 19493
imp 19494 89
spec 1435 51 3269
s 3330
+ 19497 1
= 19498 18186
imp 19499 89
all 19500
imp 19501 89
+ 18191 3330
= 51 19503
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
imp 19502 19508
imp 19509 89
imp 18184 19510
imp 752 19511
all 19512
all 19513
imp 19514 18204
imp 19515 89
imp 19516 89
imp 18169 19517
imp 19518 89
spec 19493 51 3269
mp 19514 3269 18276
mp 18169 19521 18261
intro 19522
mp 19516 18262 19523
intro 19524
mp 19519 19520 19525
intro 19526
mp 19495 19496 19527
intro 19528
gen 19529
mp 1438 19469 19530
intro 19531
imp 16302 1348
all 19533
all 19534
imp 19535 16321
imp 19536 89
imp 19537 89
imp 748 19538
imp 19539 89
imp 19540 89
all 19541
imp 19542 89
imp 19543 89
all 19544
imp 19545 89
+ 1121 1555
* 1555 705
= 19547 19548
imp 1386 19549
imp 1379 19550
imp 19546 19551
all 19552
all 19553
imp 1394 19554
all 19555
imp 18932 2788
imp 19557 89
imp 19558 89
imp 748 19559
imp 19560 89
imp 19561 89
all 19562
imp 19563 89
imp 19564 89
all 19565
imp 19566 89
* 8272 534
= 18999 19568
imp 340 19569
imp 8240 19570
imp 19567 19571
all 19572
all 19573
ind 1394
* 0 17
+ 1121 19576
* 19576 705
= 19577 19578
+ 0 0
= 7 18896
imp 19581 89
all 19582
imp 19583 89
+ 18901 5
= 127 19585
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
imp 19584 19590
imp 19591 89
= 1 19580
imp 18975 19593
imp 936 19594
imp 4840 19595
imp 18961 19596
= 231 972
imp 19598 89
all 19599
imp 19600 89
= 169 2996
imp 19602 89
all 19603
imp 19604 89
+ 3001 17
= 527 19606
imp 19607 89
all 19608
imp 19609 89
imp 19610 89
imp 19605 19611
imp 19612 89
* 732 379
s 19614
= 7 19615
imp 19616 89
all 19617
imp 19618 89
* 1 19615
+ 19620 5
= 527 19621
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
imp 19619 19626
imp 19627 89
= 1 5802
imp 19628 19629
imp 19613 19630
imp 2994 19631
imp 19601 19632
all 19633
= 231 961
imp 19635 89
all 19636
imp 19637 89
= 680 4842
imp 19639 89
all 19640
imp 19641 89
+ 4847 112
= 972 19643
imp 19644 89
all 19645
imp 19646 89
imp 19647 89
imp 19642 19648
imp 19649 89
= 169 4827
imp 19651 89
all 19652
imp 19653 89
+ 4832 17
= 534 19655
imp 19656 89
all 19657
imp 19658 89
imp 19659 89
imp 19654 19660
imp 19661 89
* 732 527
s 19663
= 7 19664
imp 19665 89
all 19666
imp 19667 89
* 1 19664
+ 19669 5
= 534 19670
imp 19671 89
all 19672
imp 19673 89
imp 19674 89
imp 19668 19675
imp 19676 89
imp 19677 998
imp 19662 19678
imp 19650 19679
imp 19638 19680
all 19681
all 19682
spec 19068 0 3269
spec 19683 0 19684
spec 19634 0 19685
spec 19597 1 19686
imp 18946 788
imp 19688 89
imp 19689 89
imp 748 19690
imp 19691 89
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
all 19696
imp 19697 89
imp 19698 800
spec 802 534 3269
spec 19699 5 19700
mp 19567 19701 3269
subst 1064 5 51 19702 3269
mp 18913 19687 19703
mp 3009 19704 3269
mp 1169 19705 3269
subst 18019 5 51 19702 3269
mp 19592 19706 19707
subst 104 19580 0 9162 19708
subst 9012 1 0 19709 9065
* 732 0
+ 19711 19576
= 19712 1
= 1 19578
= 19578 1
= 19578 14609
spec 49 5 3269
refl 19568
law 19718
subst 19716 8272 0 19717 19719
subst 19715 18887 0 18888 19720
subst 19714 19568 0 19721 19719
+ 0 8272
+ 0 19576
= 19724 2
refl 19723
law 19726
subst 19725 8272 0 19717 19727
+ 1 19576
= 19712 19729
= 19711 1
* 3340 0
mul0 3340
law 19733
= 19711 15852
refl 19711
law 19736
subst 19735 732 3340 3481 19737
subst 19731 19732 0 19734 19738
+ 19711 8272
refl 19740
law 19741
subst 19730 19711 0 19739 19742
subst 19713 19723 19580 19728 19743
subst 19713 19580 0 9162 19744
subst 19713 0 19568 19722 19745
subst 19579 0 1 19710 19746
intro 19747
intro 19748
intro 19749
gen 19750
gen 19751
mp 19574 19575 19752
imp 3132 1815
imp 19754 89
imp 19755 89
imp 748 19756
imp 19757 89
imp 19758 89
all 19759
imp 19760 89
imp 19761 89
all 19762
imp 19763 89
= 17 15457
imp 19765 89
imp 19764 19766
imp 19767 89
imp 19768 89
all 19769
imp 16388 3129
all 19771
all 19772
imp 19773 16407
imp 19774 89
imp 19775 89
imp 748 19776
imp 19777 89
imp 19778 89
all 19779
imp 19780 89
imp 19781 89
all 19782
imp 19783 89
imp 5481 7016
imp 19785 89
imp 19786 89
imp 748 19787
imp 19788 89
imp 19789 89
all 19790
imp 19791 89
imp 19792 89
all 19793
imp 19794 89
* 1 961
= 5 19796
imp 19797 89
imp 19795 19798
imp 19799 89
imp 19800 89
all 19801
imp 19802 89
imp 19784 19803
imp 808 4511
all 19805
all 19806
imp 19807 844
imp 19808 89
imp 19809 89
imp 748 19810
imp 19811 89
imp 19812 89
all 19813
imp 19814 89
imp 19815 89
all 19816
imp 19817 89
imp 19195 894
imp 19819 89
imp 19820 89
imp 748 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
all 19827
imp 19828 89
= 5 3887
imp 19830 89
imp 19829 19831
imp 19832 89
imp 19833 89
all 19834
imp 19835 89
imp 19818 19836
all 19837
spec 916 705 3269
spec 19838 17 19839
spec 19804 5 19840
mp 19546 19841 3269
+ 1123 3244
* 3244 972
= 19843 19844
imp 543 89
all 19846
imp 714 89
all 19848
imp 19849 89
= 972 333
imp 19851 89
all 19852
imp 19853 89
imp 19854 89
imp 322 19855
imp 19856 89
imp 19857 89
all 19858
imp 19859 89
all 19860
spec 350 379 3269
spec 19861 127 19862
spec 19850 1 19863
+ 1443 1602
= 19865 3764
+ 1124 10751
* 10751 952
= 19867 19868
* 952 17
= 1 19870
= 4361 3887
spec 66 961 3269
spec 19872 5 19873
refl 15482
law 19875
subst 19871 15482 18382 19874 19876
subst 9604 18382 15482 19877 3269
subst 9056 112 15482 19878 9058
* 578 19870
+ 1124 19880
= 19881 1
+ 1443 15482
* 127 15482
+ 19883 19884
* 576 15482
* 19886 961
+ 1124 19870
* 379 19870
+ 19888 19889
= 19890 1
* 732 961
* 19892 1
* 15482 961
+ 19893 19894
+ 19895 19884
* 732 952
* 19897 5
* 19870 952
+ 19898 19899
+ 19900 19889
= 19901 1
+ 1121 3544
* 961 19903
+ 19904 19894
+ 1123 3546
* 952 19906
+ 19907 19899
= 19908 1
* 3544 961
* 961 19910
+ 19911 19894
* 3546 952
* 952 19913
+ 19914 19899
= 19915 1
* 5 4310
* 5 3794
+ 19917 19918
* 19880 952
= 1 19920
= 19920 1
* 5 3804
+ 19923 18382
* 19924 961
* 17 3818
* 17 952
+ 19926 19927
* 19928 952
= 19929 1
* 19923 961
* 18382 961
+ 19931 19932
* 19926 952
* 19927 952
+ 19934 19935
= 19936 1
+ 19917 19932
* 17 4355
+ 19939 19935
+ 19939 1
= 19940 19941
* 19927 1
* 17 4361
= 19943 19944
spec 3514 961 3515
spec 19945 961 19946
refl 19938
law 19948
subst 19942 19932 19918 19947 19949
+ 1 19935
= 19936 19951
= 19934 1
* 5 4372
* 17 4374
= 19955 70
refl 19954
law 19957
subst 19956 4372 4310 4387 19958
* 19926 1
* 17 4377
= 19960 19961
spec 3514 3804 3515
spec 19962 961 19963
subst 19953 19954 19917 19959 19964
refl 19933
law 19966
subst 19952 19931 19917 19965 19967
subst 19937 19938 19919 19950 19968
* 19928 1
+ 19960 19943
= 19970 19971
* 112 4404
+ 19973 5
* 19974 1
* 19973 1
+ 19976 59
= 19975 19977
all 19978
spec 80 19923 3269
spec 19979 18382 19980
spec 19972 961 19981
subst 19930 19933 19919 19969 19982
= 19920 3887
= 19880 1
* 3586 18382
* 3588 19927
= 19987 1
+ 18382 19923
+ 19927 1
+ 1 19927
= 19990 19991
spec 15 18382 3269
spec 19992 19923 19993
* 51 18382
* 127 18382
+ 19995 19996
* 51 19927
* 379 19927
+ 19998 19999
= 20000 1
+ 18382 19996
+ 19927 19999
= 20003 19990
= 19999 1
* 3502 961
* 3504 1
* 17 3549
= 20007 20008
spec 3514 127 3515
spec 20009 961 20010
= 19913 3887
refl 19910
law 20013
subst 20012 3544 3502 3552 20014
= 1 19913
* 3546 1
* 379 70
= 20017 20018
spec 4384 5 4385
spec 20019 961 20020
subst 20016 19910 19996 20021 20014
subst 20005 19910 20006 20015 20022
subst 20005 20006 19923 20011 20023
refl 20002
law 20025
subst 20004 19996 19923 20024 20026
+ 1 19999
= 20000 20028
spec 56 18382 3269
refl 19997
law 20031
subst 20029 19995 18382 20030 20032
subst 20001 20002 19989 20027 20033
spec 3612 18382 3619
subst 19988 19997 19989 20034 20035
subst 19988 19989 19924 19994 20036
* 3586 15482
* 3588 19870
= 20039 3610
refl 20038
law 20041
subst 20040 15482 18382 19874 20042
* 1 19870
= 19880 20044
refl 19886
law 20046
subst 20045 576 3586 3648 20047
subst 19985 20038 19986 20043 20048
subst 19985 19986 19924 20037 20049
refl 19887
law 20051
subst 19984 19886 19924 20050 20052
subst 19922 19925 19919 19983 20053
subst 19921 19887 19919 20054 20052
+ 19917 19894
+ 19939 19899
= 20057 19941
= 19899 1
= 19899 3887
refl 19894
law 20061
subst 20060 15482 18382 19874 20062
subst 20059 19932 19918 19947 20063
refl 20056
law 20065
subst 20058 19894 19918 20064 20066
+ 1 19899
= 19915 20068
= 19914 1
* 961 19923
* 952 19926
= 20072 1
* 961 3804
* 5 20074
* 952 3818
* 17 20076
= 20077 70
= 20076 1
* 1186 961
* 1087 952
= 20081 3887
spec 19872 127 19873
refl 20080
law 20084
subst 20082 1186 3804 20083 20085
= 1 20081
* 1087 1
* 952 3549
= 20088 20089
* 1764 5
* 20091 1
* 1764 59
= 20092 20093
all 20094
spec 86 961 3269
spec 20095 127 20096
spec 20090 961 20097
subst 20087 20080 20074 20098 20085
subst 20079 20080 4372 20086 20099
subst 20079 4372 4310 4387 20100
refl 20075
law 20102
subst 20078 20074 4310 20101 20103
* 18382 3804
spec 19945 3804 19946
* 15482 3804
* 19870 3818
* 1 3818
= 20108 20109
refl 20107
law 20111
subst 20110 15482 18382 19874 20112
= 1 20108
* 19870 1
* 952 70
= 20115 20116
spec 20095 5 20096
spec 20117 3804 20118
subst 20114 20107 20071 20119 20112
subst 20073 20107 20105 20113 20120
subst 20073 20105 20075 20106 20121
subst 20073 20075 19917 20104 20122
= 19914 4361
= 19913 1
subst 20125 20006 19923 20011 20015
refl 19911
law 20127
subst 20124 19910 19923 20126 20128
subst 20070 20071 19917 20123 20129
refl 19912
law 20131
subst 20069 19911 19917 20130 20132
subst 19916 20056 19919 20067 20133
subst 19916 19919 19887 20055 20134
+ 4361 19899
= 20136 19915
= 1 19906
imp 5481 2527
imp 20139 89
imp 20140 89
imp 748 20141
imp 20142 89
imp 20143 89
all 20144
imp 20145 89
imp 20146 89
all 20147
imp 20148 89
imp 5509 2585
imp 20150 89
imp 20151 89
imp 748 20152
imp 20153 89
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
all 20158
imp 20159 89
= 113 952
imp 20161 89
all 20162
imp 20163 89
+ 1121 3546
= 20165 19913
imp 18687 20166
imp 20164 20167
imp 20160 20168
imp 1862 4640
all 20170
all 20171
imp 20172 2040
imp 20173 89
imp 20174 89
imp 748 20175
imp 20176 89
imp 20177 89
all 20178
imp 20179 89
imp 20180 89
all 20181
imp 20182 89
+ 1121 4380
* 4380 1764
= 20184 20185
imp 1486 20186
imp 4658 20187
imp 20183 20188
all 20189
spec 20190 5 3269
spec 20169 1 20191
mp 20149 20192 3269
= 128 961
imp 20194 89
all 20195
imp 20196 89
= 25 127
imp 20198 89
all 20199
imp 20200 89
= 113 379
imp 20202 89
all 20203
imp 20204 89
imp 8286 121
imp 20205 20206
= 128 17
imp 20208 89
all 20209
imp 20210 89
imp 108 650
imp 20211 20212
all 20213
spec 125 5 3269
spec 20214 112 20215
spec 20207 972 20216
+ 937 1
= 20218 127
imp 20219 89
all 20220
imp 20221 89
= 25 937
imp 20223 89
all 20224
imp 20225 89
= 113 1155
imp 20227 89
all 20228
imp 20229 89
+ 1155 1
= 20231 5
imp 20232 89
all 20233
imp 20234 89
imp 20235 121
imp 20230 20236
spec 20214 734 20215
spec 20237 112 20238
= 5 734
imp 8858 121
spec 110 5 3269
spec 20241 734 20242
= 1 937
refl 734
law 20245
subst 20244 734 5 4120 20246
mp 20240 20243 20247
mp 20226 20239 20248
+ 19870 1
= 20250 127
imp 20251 89
all 20252
imp 20253 89
= 20218 19870
imp 20255 89
all 20256
imp 20257 89
* 1764 112
= 20231 20259
imp 20260 89
all 20261
imp 20262 89
+ 20259 1
= 20264 5
imp 20265 89
all 20266
imp 20267 89
imp 20268 20235
imp 20263 20269
+ 922 1
= 20271 17
imp 20272 89
all 20273
imp 20274 89
= 20271 5
imp 20276 89
all 20277
imp 20278 89
imp 108 20279
imp 20275 20280
all 20281
spec 125 734 3269
spec 20282 15482 20283
spec 20270 112 20284
= 231 952
imp 20286 89
all 20287
imp 20288 89
= 231 1764
imp 20290 89
all 20291
imp 20292 89
= 20231 20091
imp 20294 89
all 20295
imp 20296 89
imp 121 20297
imp 20293 20298
= 231 1332
imp 20300 89
all 20301
imp 20302 89
* 1332 5
= 20218 20304
imp 20305 89
all 20306
imp 20307 89
imp 108 20308
imp 20303 20309
all 20310
= 20218 148
imp 20312 89
all 20313
imp 20314 89
imp 108 20315
imp 508 20316
all 20317
all 20318
spec 157 51 3269
spec 20319 961 20320
spec 20311 5 20321
spec 20299 5 20322
spec 5765 961 5770
mp 3287 20324 5772
mp 4165 20325 3269
mp 20289 20323 20326
spec 92 5 3269
mp 9262 20327 20328
mp 20258 20285 20329
= 15482 112
= 19870 1
imp 20332 20268
spec 110 15482 3269
spec 20333 112 20334
subst 9056 112 18382 3269 9058
subst 20332 18382 112 20336 19874
mp 20331 20335 20337
mp 20254 20330 20338
mp 20222 20249 20339
mp 20201 20217 20340
mp 20197 20341 3269
mp 19023 20193 20342
mp 543 20343 3269
refl 19903
law 20345
subst 20138 19903 19910 20344 20346
subst 20137 19910 19903 20347 20132
subst 19909 19912 19887 20135 20348
+ 19923 19918
+ 19796 20350
+ 19796 20351
= 1 19908
+ 19796 19923
+ 19796 20354
+ 20355 19918
+ 18427 19926
+ 18427 20357
* 17 3796
+ 20358 20359
= 20360 1
+ 20354 19918
+ 19796 20362
+ 20357 20359
+ 18427 20364
+ 18427 1
= 20365 20366
+ 20357 1
+ 19926 1
+ 18427 20369
= 20368 20370
* 17 1764
+ 20372 5
+ 20373 1
+ 20372 8
= 20374 20375
all 20376
spec 23 19796 3269
spec 20377 19923 20378
spec 20371 19918 20379
refl 20363
law 20381
subst 20367 20362 20351 20380 20382
+ 20358 1
+ 18427 20368
= 20384 20385
spec 20377 20354 20378
spec 20386 19918 20387
subst 20361 20363 20352 20383 20388
+ 20355 19894
+ 20358 19899
= 20391 20384
refl 20390
law 20393
subst 20392 19894 19918 20064 20394
= 19908 20068
= 19907 1
+ 1 3502
+ 1 20398
* 961 20399
+ 5 3504
+ 5 20401
* 952 20402
= 20403 1
* 961 1
* 961 20398
+ 20405 20406
* 952 5
* 952 20401
+ 20408 20409
= 20410 1
+ 19796 20406
+ 18427 20409
= 20413 20366
= 20409 1
* 961 3502
+ 20405 20416
* 952 3504
+ 20408 20418
= 20419 1
+ 19796 20416
+ 18427 20418
= 20422 20366
= 20418 1
* 5 1186
* 17 1087
= 20426 70
refl 20425
law 20428
subst 20427 1186 3804 20083 20429
* 18382 127
spec 19945 127 19946
* 15482 127
* 19870 379
= 20434 3520
refl 20433
law 20436
subst 20435 15482 18382 19874 20437
= 1 20434
spec 20117 127 20118
subst 20439 20433 20416 20440 20437
subst 20424 20433 20431 20438 20441
subst 20424 20431 20425 20432 20442
subst 20424 20425 19923 20430 20443
refl 20421
law 20445
subst 20423 20416 19923 20444 20446
+ 1 20418
= 20419 20448
spec 19872 1 19873
refl 20417
law 20451
subst 20449 20405 19796 20450 20452
subst 20420 20421 20354 20447 20453
* 952 8
+ 20408 4361
= 20455 20456
* 1764 8
* 1764 1
+ 20091 20459
= 20458 20460
all 20461
spec 74 961 3269
spec 20462 1 20463
spec 20457 3502 20464
subst 20415 20417 20354 20454 20465
refl 20412
law 20467
subst 20414 20406 20354 20466 20468
+ 1 20409
= 20410 20470
refl 20407
law 20472
subst 20471 20405 19796 20450 20473
subst 20411 20412 20355 20469 20474
spec 20457 20398 20464
subst 20404 20407 20355 20475 20476
= 19907 4361
= 19906 1
+ 1 1
+ 20480 3502
+ 4096 1
+ 5 8
= 20482 20483
spec 22 1 7455
spec 20484 3502 20485
+ 20480 3544
+ 4096 3546
= 20488 20482
refl 20487
law 20490
subst 20489 3544 3502 3552 20491
+ 1 3546
= 19906 20493
= 1123 1
= 4111 1
= 4114 1
+ 1 55
= 4117 8
refl 20498
law 20500
subst 20499 55 1 7242 20501
+ 1 734
= 4114 20503
refl 3744
law 20505
subst 20504 55 1 7242 20506
subst 20497 20498 20480 20502 20507
spec 3745 1 3746
subst 20496 3744 20480 20508 20509
= 1123 64
refl 1121
law 20512
subst 20511 732 3340 3481 20513
subst 20495 3743 20480 20510 20514
subst 20494 1121 20480 20515 20346
subst 20479 20487 20481 20492 20516
subst 20479 20481 20399 20486 20517
refl 19904
law 20519
subst 20478 19903 20399 20518 20520
subst 20397 20400 20355 20477 20521
refl 19905
law 20523
subst 20396 19904 20355 20522 20524
subst 19909 20390 20356 20395 20525
subst 19909 20356 20352 20389 20526
subst 20353 19905 20352 20527 20524
+ 19796 19918
+ 19796 20529
+ 20530 19923
+ 18427 20359
+ 18427 20532
+ 20533 19926
= 20534 1
+ 20529 19923
+ 19796 20536
+ 20532 19926
+ 18427 20538
= 20539 20366
= 20538 1
+ 19918 19923
+ 19796 20542
+ 20359 19926
+ 18427 20544
= 20545 20366
+ 20359 1
+ 1 20359
= 20547 20548
spec 15 19918 3269
spec 20549 19923 20550
refl 20543
law 20552
subst 20546 20542 20350 20551 20553
+ 20532 1
+ 18427 20547
= 20555 20556
spec 20377 19918 20378
spec 20557 19923 20558
subst 20541 20543 20351 20554 20559
refl 20537
law 20561
subst 20540 20536 20351 20560 20562
+ 20533 1
+ 18427 20555
= 20564 20565
spec 20377 20529 20378
spec 20566 19923 20567
subst 20535 20537 20352 20563 20568
+ 20530 19884
+ 20533 19889
= 20571 20564
= 19889 1
= 19889 3549
refl 19884
law 20575
subst 20574 15482 18382 19874 20576
subst 20573 19996 19923 20024 20577
refl 20570
law 20579
subst 20572 19884 19923 20578 20580
+ 1 19889
= 19901 20582
= 19900 1
+ 19796 19796
+ 20585 19918
+ 18427 18427
+ 20587 1
+ 18427 20366
= 20588 20589
spec 20377 19796 20378
spec 20590 19918 20591
+ 20585 19894
+ 20587 19899
= 20594 20588
refl 20593
law 20596
subst 20595 19894 19918 20064 20597
= 19900 20068
= 19898 1
+ 961 961
* 20601 1
+ 952 952
* 20603 5
= 20604 1
+ 20405 20405
+ 20408 20408
= 20607 1
+ 19796 20405
+ 18427 20408
= 20610 20366
refl 20609
law 20612
subst 20611 20405 19796 20450 20613
+ 1 20408
= 20607 20615
refl 20606
law 20617
subst 20616 20405 19796 20450 20618
subst 20608 20609 20585 20614 20619
* 20603 1
+ 4361 4361
= 20621 20622
+ 1764 5
* 20624 1
+ 20459 59
= 20625 20626
all 20627
spec 80 961 3269
spec 20628 961 20629
spec 20623 1 20630
subst 20605 20606 20585 20620 20631
= 19898 64
= 19897 1
* 3340 961
* 3340 952
= 20636 1
+ 5024 5024
* 51 952
+ 20639 20639
= 20640 1
+ 961 5024
+ 952 20639
= 20643 9999
spec 56 961 3269
refl 20642
law 20646
subst 20644 5024 961 20645 20647
+ 1 20639
= 20640 20649
refl 20638
law 20651
subst 20650 5024 961 20645 20652
subst 20641 20642 20601 20648 20653
spec 3745 961 3746
subst 20637 20638 20601 20654 20655
= 19897 3887
refl 19892
law 20658
subst 20657 732 3340 3481 20659
subst 20634 20635 20601 20656 20660
refl 19893
law 20662
subst 20633 19892 20601 20661 20663
subst 20600 20602 20585 20632 20664
refl 19895
law 20666
subst 20599 19893 20585 20665 20667
subst 20584 20593 20586 20598 20668
subst 20584 20586 20530 20592 20669
refl 19896
law 20671
subst 20583 19895 20530 20670 20672
subst 19902 20570 20531 20581 20673
subst 19902 20531 20352 20569 20674
subst 19902 20352 19905 20528 20675
subst 19902 19905 19887 20349 20676
= 20582 19901
= 1 19888
s 19870
* 20680 527
s 20681
= 680 20682
imp 20683 89
all 20684
imp 20685 89
* 1 20682
+ 20687 112
= 534 20688
imp 20689 89
all 20690
imp 20691 89
imp 20692 89
imp 20686 20693
imp 20694 89
s 20259
* 20696 534
s 20697
= 7 20698
imp 20699 89
all 20700
imp 20701 89
* 1 20698
+ 20703 5
= 705 20704
imp 20705 89
all 20706
imp 20707 89
imp 20708 89
imp 20702 20709
imp 20710 89
+ 1121 19870
= 20712 19900
imp 20711 20713
imp 18718 20714
s 19124
* 20716 705
s 20717
= 7 20718
imp 20719 89
all 20720
imp 20721 89
* 1 20718
+ 20723 5
= 972 20724
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
imp 20722 20729
imp 20730 89
+ 1121 20259
* 732 1764
* 20733 5
* 20259 1764
+ 20734 20735
= 20732 20736
imp 20731 20737
imp 981 20738
all 20739
= 20250 961
imp 20741 89
all 20742
imp 20743 89
+ 20091 1
= 20745 952
imp 20746 89
all 20747
imp 20748 89
* 298 972
s 20750
= 169 20751
imp 20752 89
all 20753
imp 20754 89
* 1 20751
+ 20756 17
= 961 20757
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
imp 20755 20762
imp 20763 89
* 1756 112
s 20765
* 20766 972
s 20767
= 7 20768
imp 20769 89
all 20770
imp 20771 89
* 1 20768
+ 20773 5
= 961 20774
imp 20775 89
all 20776
imp 20777 89
imp 20778 89
imp 20772 20779
imp 20780 89
* 1332 17
+ 1121 20782
* 732 1332
* 20784 5
* 20782 1332
+ 20785 20786
= 20783 20787
imp 20781 20788
imp 20764 20789
all 20790
all 20791
imp 20749 20792
+ 20304 1
= 20794 1764
imp 20795 89
all 20796
imp 20797 89
= 952 477
imp 20799 89
all 20800
imp 20801 89
imp 20802 89
imp 475 20803
imp 20804 89
* 1719 112
s 20806
* 20807 127
s 20808
= 7 20809
imp 20810 89
all 20811
imp 20812 89
* 1 20809
+ 20814 5
= 952 20815
imp 20816 89
all 20817
imp 20818 89
imp 20819 89
imp 20813 20820
imp 20821 89
* 1756 17
+ 1121 20823
* 732 1756
* 20825 5
* 20823 1756
+ 20826 20827
= 20824 20828
imp 20822 20829
imp 20805 20830
all 20831
all 20832
imp 20798 20833
all 20834
imp 4965 20835
imp 4927 20836
imp 4877 20837
imp 4870 20838
imp 4231 20839
* 1756 5
+ 20841 1
= 20842 1332
imp 20843 89
all 20844
imp 20845 89
* 3194 112
s 20847
* 20848 127
s 20849
= 7 20850
imp 20851 89
all 20852
imp 20853 89
* 1 20850
+ 20855 5
= 379 20856
imp 20857 89
all 20858
imp 20859 89
imp 20860 89
imp 20854 20861
imp 20862 89
* 1719 17
+ 1121 20864
* 732 1719
* 20866 5
* 20864 1719
+ 20867 20868
= 20865 20869
imp 20863 20870
imp 484 20871
all 20872
all 20873
imp 20846 20874
all 20875
imp 5110 20876
imp 5088 20877
imp 1181 20878
imp 5038 20879
imp 5023 20880
all 20881
* 1719 5
+ 20883 1
= 20884 1756
imp 20885 89
all 20886
imp 20887 89
* 4175 112
s 20889
* 20890 127
s 20891
= 7 20892
imp 20893 89
all 20894
imp 20895 89
* 1 20892
+ 20897 5
= 379 20898
imp 20899 89
all 20900
imp 20901 89
imp 20902 89
imp 20896 20903
imp 20904 89
* 3194 17
+ 1121 20906
* 732 3194
* 20908 5
* 20906 3194
+ 20909 20910
= 20907 20911
imp 20905 20912
imp 484 20913
all 20914
all 20915
imp 20888 20916
all 20917
imp 5228 20918
imp 5211 20919
imp 1181 20920
imp 5169 20921
imp 5162 20922
all 20923
all 20924
* 3194 5
+ 20926 1
= 20927 1719
imp 20928 89
all 20929
imp 20930 89
* 3186 112
s 20932
* 20933 127
s 20934
= 7 20935
imp 20936 89
all 20937
imp 20938 89
* 1 20935
+ 20940 5
= 379 20941
imp 20942 89
all 20943
imp 20944 89
imp 20945 89
imp 20939 20946
imp 20947 89
* 4175 17
+ 1121 20949
* 732 4175
* 20951 5
* 20949 4175
+ 20952 20953
= 20950 20954
imp 20948 20955
imp 484 20956
all 20957
all 20958
imp 20931 20959
all 20960
imp 5326 20961
imp 5317 20962
imp 1181 20963
imp 1169 20964
imp 5282 20965
all 20966
all 20967
all 20968
* 4175 5
+ 20970 1
= 20971 527
imp 20972 89
all 20973
imp 20974 89
* 4167 112
s 20976
* 20977 127
s 20978
= 7 20979
imp 20980 89
all 20981
imp 20982 89
* 1 20979
+ 20984 5
= 379 20985
imp 20986 89
all 20987
imp 20988 89
imp 20989 89
imp 20983 20990
imp 20991 89
* 3186 17
+ 1121 20993
* 732 3186
* 20995 5
* 20993 3186
+ 20996 20997
= 20994 20998
imp 20992 20999
imp 484 21000
all 21001
all 21002
imp 20975 21003
all 21004
imp 1285 21005
imp 5416 21006
imp 1181 21007
imp 1169 21008
imp 5381 21009
all 21010
all 21011
all 21012
all 21013
spec 1330 961 3269
spec 21014 972 21015
spec 20969 705 21016
spec 20925 534 21017
spec 20882 527 21018
spec 20840 379 21019
mp 4165 21020 3269
mp 4855 21021 3269
mp 4840 21022 3269
mp 4825 21023 3269
mp 4778 21024 3269
spec 20793 5 21025
= 8 952
imp 21027 89
all 21028
imp 21029 89
subst 21030 112 15482 19878 3269
mp 20744 21026 21031
spec 20740 1 21032
spec 20715 17 21033
mp 543 21034 3269
* 6 534
s 21036
= 577 21037
imp 21038 89
all 21039
imp 21040 89
* 1 21037
+ 21042 127
= 705 21043
imp 21044 89
all 21045
imp 21046 89
imp 21047 89
imp 21041 21048
imp 21049 89
subst 21050 112 15482 19878 3269
mp 20695 21035 21051
refl 19883
law 21053
subst 20679 19883 19895 21052 21054
subst 20678 19895 19883 21055 20672
subst 19891 19896 19887 20677 21056
+ 18382 4098
+ 19923 21058
= 1 19890
+ 21058 19923
+ 19927 5620
+ 21062 19926
= 21063 1
+ 19923 4098
+ 18382 21065
+ 19927 20369
+ 19926 19990
= 21067 21068
* 112 1764
+ 21070 8
+ 21070 1
+ 5 21072
= 21071 21073
all 21074
spec 34 18382 3269
spec 21075 19923 21076
spec 21069 4098 21077
+ 4098 19923
+ 18382 21079
+ 5620 19926
+ 19927 21081
= 21082 19990
= 21081 1
+ 19923 17
+ 17 21085
+ 112 20369
+ 19926 113
= 21087 21088
spec 7391 19923 7392
spec 21089 17 21090
+ 17 19923
+ 17 21092
+ 112 19926
+ 112 21094
= 21095 113
spec 5835 19923 5836
refl 21093
law 21098
subst 21096 21092 21085 21097 21099
spec 5623 19923 5630
subst 21084 21093 21086 21100 21101
subst 21084 21086 21065 21091 21102
refl 21080
law 21104
subst 21083 21079 21065 21103 21105
+ 21062 1
+ 19927 5621
= 21107 21108
+ 21070 5
+ 21110 1
= 21111 21071
all 21112
spec 23 18382 3269
spec 21113 4098 21114
spec 21109 19923 21115
subst 21064 21080 21066 21106 21116
subst 21064 21066 21059 21078 21117
+ 21058 19884
+ 21062 19889
= 21120 21107
refl 21119
law 21122
subst 21121 19884 19923 20578 21123
= 19890 20582
= 19888 1
+ 4098 18382
+ 5620 19927
= 21128 1
+ 18382 17
+ 17 21130
+ 112 19990
+ 19927 113
= 21132 21133
spec 7391 18382 7392
spec 21134 17 21135
+ 17 18382
+ 17 21137
+ 112 19927
+ 112 21139
= 21140 113
spec 5835 18382 5836
refl 21138
law 21143
subst 21141 21137 21130 21142 21144
spec 5623 18382 5630
subst 21129 21138 21131 21145 21146
subst 21129 21131 21058 21136 21147
+ 4098 15482
+ 5620 19870
= 21150 5621
refl 21149
law 21152
subst 21151 15482 18382 19874 21153
+ 1 19870
= 19888 21155
subst 21156 1443 4098 5662 21054
subst 21126 21149 21127 21154 21157
subst 21126 21127 21058 21148 21158
refl 19885
law 21160
subst 21125 19883 21058 21159 21161
subst 19891 21119 21061 21124 21162
subst 19891 21061 21059 21118 21163
subst 21060 19885 21059 21164 21161
+ 4098 19924
+ 5620 19928
= 21167 1
+ 19923 21130
+ 17 21169
+ 19927 112
+ 19926 21171
+ 112 21172
= 21173 1
+ 19923 21131
+ 112 21171
+ 19926 21176
= 21177 20369
refl 21175
law 21179
subst 21178 21131 21058 21136 21180
spec 21089 21130 21090
subst 21174 21175 21059 21181 21182
+ 17 19924
+ 17 21184
+ 112 19928
+ 112 21186
= 21187 113
= 21186 1
+ 19923 21137
+ 19926 21139
= 21191 20369
refl 21190
law 21193
subst 21192 21137 21130 21142 21194
spec 21089 18382 21090
subst 21189 21190 21169 21195 21196
refl 21185
law 21198
subst 21188 21184 21169 21197 21199
spec 5623 19924 5630
subst 21168 21185 21170 21200 21201
subst 21168 21170 21059 21183 21202
+ 4098 19886
+ 5620 19880
= 21205 5621
refl 21204
law 21207
subst 21206 19886 19924 20050 21208
+ 1 19880
= 19881 21210
+ 1443 19886
refl 21212
law 21213
subst 21211 1443 4098 5662 21214
subst 19882 21204 21166 21209 21215
subst 19882 21166 21059 21203 21216
subst 19882 21059 19885 21165 21217
subst 19882 19885 19887 21057 21218
subst 19869 15482 112 19879 21219
mp 19866 3269 21220
intro 21221
gen 21222
mp 19847 19864 21223
intro 21224
dne 21225
intro 21226
mp 19765 3269 3269
intro 21228
intro 21229
mp 19767 3269 21230
intro 21231
dne 21232
mp 19765 21227 21233
intro 21234
mp 19764 3269 3269
intro 21236
intro 21237
mp 19767 3269 21238
intro 21239
dne 21240
mp 19764 21235 21241
intro 21242
mp 19768 21243 3269
mp 19845 3269 21244
intro 21245
gen 21246
mp 19770 19842 21247
intro 21248
dne 21249
intro 21250
intro 21251
intro 21252
gen 21253
gen 21254
intro 21255
gen 21256
mp 19556 19753 21257
intro 21258
intro 21259
intro 21260
intro 21261
intro 21262
gen 21263
gen 21264
gen 21265
gen 21266
gen 21267
gen 21268
mp 1406 19532 21269
intro 21270
* 534 6
+ 21272 1
= 21273 527
imp 21274 89
all 21275
imp 21276 89
= 169 17557
imp 21278 89
all 21279
imp 21280 89
+ 17562 17
= 379 21282
imp 21283 89
all 21284
imp 21285 89
imp 21286 89
imp 21281 21287
imp 21288 89
* 972 298
s 21290
* 21291 127
s 21292
= 7 21293
imp 21294 89
all 21295
imp 21296 89
* 1 21293
+ 21298 5
= 379 21299
imp 21300 89
all 21301
imp 21302 89
imp 21303 89
imp 21297 21304
imp 21305 89
* 705 168
+ 1121 21307
* 21307 705
+ 1311 21309
= 21308 21310
imp 21306 21311
imp 21289 21312
all 21313
all 21314
imp 21277 21315
imp 1319 21316
all 21317
* 527 0
+ 21319 1
= 21320 379
imp 21321 89
all 21322
imp 21323 89
* 705 0
s 21325
* 21326 112
s 21327
= 7 21328
imp 21329 89
all 21330
imp 21331 89
* 1 21328
+ 21333 5
= 127 21334
imp 21335 89
all 21336
imp 21337 89
imp 21338 89
imp 21332 21339
imp 21340 89
* 534 0
+ 1121 21342
* 732 534
* 21344 5
* 21342 534
+ 21345 21346
= 21343 21347
imp 21341 21348
imp 17120 21349
all 21350
all 21351
imp 21324 21352
ind 1319
+ 1123 21325
* 1310 1
* 21325 705
+ 21356 21357
= 21355 21358
= 680 923
imp 21360 89
all 21361
imp 21362 89
+ 928 112
= 379 21364
imp 21365 89
all 21366
imp 21367 89
imp 21368 89
imp 21363 21369
imp 21370 89
imp 17507 8858
imp 21371 21372
= 7 2996
imp 21374 89
all 21375
imp 21376 89
+ 3001 5
= 527 21378
imp 21379 89
all 21380
imp 21381 89
imp 21382 89
imp 21377 21383
imp 21384 89
imp 21385 104
imp 19613 21386
all 21387
spec 17936 0 17957
spec 21388 5 21389
spec 21373 0 21390
mp 17120 21391 3269
mp 1169 21392 3269
subst 8274 5 0 21393 8305
+ 1121 21325
* 1310 0
+ 21396 21357
= 21395 21397
= 169 923
imp 21399 89
all 21400
imp 21401 89
+ 928 17
= 379 21403
imp 21404 89
all 21405
imp 21406 89
imp 21407 89
imp 21402 21408
imp 21409 89
imp 17507 104
imp 21410 21411
spec 21388 1 21389
spec 21412 0 21413
mul0 534
law 21415
subst 18019 21342 0 21416 3269
mp 17132 21414 21417
mp 1169 21418 3269
subst 9012 1 0 21419 9065
+ 19711 21325
= 21421 1
* 21344 0
+ 21423 21346
= 1 21397
= 21397 1
+ 0 21346
+ 0 21357
= 21428 2
= 21357 1
= 21357 14609
refl 21346
law 21432
subst 21431 21342 0 21416 21433
subst 21430 18887 0 18888 21434
refl 21427
law 21436
subst 21429 21346 0 21435 21437
+ 1 21357
= 21397 21439
= 21396 1
+ 534 534
* 21442 0
mul0 21442
law 21444
= 21396 15852
= 1310 1
* 3340 534
* 3340 705
= 21449 1
+ 2980 2980
+ 4841 4841
= 21452 1
+ 534 2980
+ 705 4841
= 21455 9708
spec 56 534 3269
refl 21454
law 21458
subst 21456 2980 534 21457 21459
+ 1 4841
= 21452 21461
refl 21451
law 21463
subst 21462 2980 534 21457 21464
subst 21453 21454 21442 21460 21465
spec 3745 534 3746
subst 21450 21451 21442 21466 21467
= 1310 14609
refl 21344
law 21470
subst 21469 732 3340 3481 21471
subst 21447 21448 21442 21468 21472
refl 21423
law 21474
subst 21446 21344 21442 21473 21475
subst 21441 21443 0 21445 21476
refl 21424
law 21478
subst 21440 21423 0 21477 21479
subst 21426 21427 19580 21438 21480
subst 21426 19580 0 9162 21481
subst 21425 21424 0 21482 21479
+ 0 21342
+ 0 21325
= 21485 2
refl 21484
law 21487
subst 21486 21342 0 21416 21488
+ 1 21325
= 21421 21490
+ 19711 21342
refl 21492
law 21493
subst 21491 19711 0 19739 21494
subst 21422 21484 19580 21489 21495
subst 21422 19580 0 9162 21496
subst 21422 0 21424 21483 21497
subst 21398 0 1 21420 21498
subst 21359 0 5 21394 21499
intro 21500
intro 21501
gen 21502
gen 21503
intro 21504
mp 21353 21354 21505
= 7 1249
imp 21507 89
all 21508
imp 21509 89
+ 1254 5
= 527 21511
imp 21512 89
all 21513
imp 21514 89
imp 21515 89
imp 21510 21516
imp 21517 89
imp 21518 89
all 21519
imp 19847 89
= 705 333
imp 21522 89
all 21523
imp 21524 89
imp 21525 89
imp 322 21526
imp 21527 89
imp 21528 89
all 21529
imp 21530 89
all 21531
spec 350 127 3269
spec 21532 112 21533
spec 21521 17 21534
+ 1123 21290
* 732 972
* 21537 17
* 21290 972
+ 21538 21539
= 21536 21540
= 7 1090
imp 21542 89
all 21543
imp 21544 89
+ 1095 5
= 534 21546
imp 21547 89
all 21548
imp 21549 89
imp 21550 89
imp 21545 21551
imp 21552 89
imp 21553 89
all 21554
spec 19850 1292 19863
* 961 576
+ 1443 21557
* 19892 112
* 21557 961
+ 21559 21560
= 21558 21561
* 804 972
s 21563
= 7 21564
imp 21565 89
all 21566
imp 21567 89
* 1 21564
+ 21569 5
= 961 21570
imp 21571 89
all 21572
imp 21573 89
imp 21574 89
imp 21568 21575
imp 21576 89
imp 21577 89
all 21578
imp 17674 89
all 21580
imp 21581 89
= 1764 333
imp 21583 89
all 21584
imp 21585 89
imp 21586 89
imp 322 21587
imp 21588 89
imp 21589 89
all 21590
imp 21591 89
all 21592
spec 350 705 3269
spec 21593 534 21594
spec 21582 127 21595
* 952 578
+ 1124 21597
* 19897 127
* 21597 952
+ 21599 21600
= 21598 21601
* 1764 804
+ 3773 21603
= 21604 1
+ 1124 952
+ 21606 1087
+ 3773 1764
* 1764 527
+ 21608 21609
= 21610 1
* 19897 1
+ 1123 21612
+ 21613 3796
+ 21614 1087
+ 1443 20734
* 1764 1764
+ 21616 21617
+ 21618 21609
= 21619 1
+ 1123 1087
+ 21612 3796
+ 21621 21622
+ 1443 21609
+ 20734 21617
+ 21624 21625
= 21626 1
* 19897 17
+ 21628 20081
+ 21629 21622
* 20733 112
* 21609 1764
+ 21631 21632
+ 21633 21625
= 21634 1
* 19897 25
+ 21636 21600
* 20733 135
* 21603 1764
+ 21638 21639
* 20733 1
+ 21641 21639
= 21640 21642
* 7586 534
s 21644
= 1727 21645
imp 21646 89
all 21647
imp 21648 89
* 1 21645
+ 21650 379
= 705 21651
imp 21652 89
all 21653
imp 21654 89
imp 21655 89
imp 21649 21656
imp 21657 89
* 804 534
s 21659
= 680 21660
imp 21661 89
all 21662
imp 21663 89
* 1 21660
+ 21665 112
= 705 21666
imp 21667 89
all 21668
imp 21669 89
imp 21670 89
imp 21664 21671
imp 21672 89
= 5482 952
imp 21674 89
all 21675
imp 21676 89
= 1705 1764
imp 21678 89
all 21679
imp 21680 89
* 1704 961
s 21682
= 169 21683
imp 21684 89
all 21685
imp 21686 89
* 1 21683
+ 21688 17
= 952 21689
imp 21690 89
all 21691
imp 21692 89
imp 21693 89
imp 21687 21694
imp 21695 89
* 1704 705
s 21697
= 577 21698
imp 21699 89
all 21700
imp 21701 89
* 1 21698
+ 21703 127
= 972 21704
imp 21705 89
all 21706
imp 21707 89
imp 21708 89
imp 21702 21709
imp 21710 89
* 4518 705
s 21712
= 7 21713
imp 21714 89
all 21715
imp 21716 89
* 1 21713
+ 21718 5
= 972 21719
imp 21720 89
all 21721
imp 21722 89
imp 21723 89
imp 21717 21724
imp 21725 89
= 1 135
imp 21726 21727
imp 21711 21728
imp 21696 21729
imp 21681 21730
= 7149 1332
imp 21732 89
all 21733
imp 21734 89
* 1901 952
s 21736
= 680 21737
imp 21738 89
all 21739
imp 21740 89
* 1 21737
+ 21742 112
= 1764 21743
imp 21744 89
all 21745
imp 21746 89
imp 21747 89
imp 21741 21748
imp 21749 89
* 1901 972
s 21751
= 169 21752
imp 21753 89
all 21754
imp 21755 89
* 1 21752
+ 21757 17
= 961 21758
imp 21759 89
all 21760
imp 21761 89
imp 21762 89
imp 21756 21763
imp 21764 89
* 4572 972
s 21766
= 7 21767
imp 21768 89
all 21769
imp 21770 89
* 1 21767
+ 21772 5
= 961 21773
imp 21774 89
all 21775
imp 21776 89
imp 21777 89
imp 21771 21778
imp 21779 89
imp 21780 998
imp 21765 21781
imp 21750 21782
imp 21735 21783
all 21784
= 8540 1756
imp 21786 89
all 21787
imp 21788 89
* 1866 1764
s 21790
= 680 21791
imp 21792 89
all 21793
imp 21794 89
* 1 21791
+ 21796 112
= 1332 21797
imp 21798 89
all 21799
imp 21800 89
imp 21801 89
imp 21795 21802
imp 21803 89
* 1866 961
s 21805
= 169 21806
imp 21807 89
all 21808
imp 21809 89
* 1 21806
+ 21811 17
= 952 21812
imp 21813 89
all 21814
imp 21815 89
imp 21816 89
imp 21810 21817
imp 21818 89
* 2137 961
s 21820
= 7 21821
imp 21822 89
all 21823
imp 21824 89
* 1 21821
+ 21826 5
= 952 21827
imp 21828 89
all 21829
imp 21830 89
imp 21831 89
imp 21825 21832
imp 21833 89
imp 21834 998
imp 21819 21835
imp 21804 21836
imp 21789 21837
all 21838
all 21839
* 828 952
s 21841
= 7 21842
imp 21843 89
all 21844
imp 21845 89
* 1 21842
+ 21847 5
= 1764 21848
imp 21849 89
all 21850
imp 21851 89
imp 21852 89
imp 21846 21853
imp 21854 89
imp 21855 998
imp 3036 21856
imp 4943 21857
imp 4931 21858
all 21859
all 21860
all 21861
spec 21862 379 3269
spec 21840 1 21863
spec 21785 17 21864
spec 21731 127 21865
+ 21603 1
= 21867 952
imp 21868 89
all 21869
imp 21870 89
= 5482 21603
imp 21872 89
all 21873
imp 21874 89
* 1332 1704
= 1705 21876
imp 21877 89
all 21878
imp 21879 89
+ 21876 1
= 21881 5
imp 21882 89
all 21883
imp 21884 89
imp 21885 8292
imp 21880 21886
= 7149 17
imp 21888 89
all 21889
imp 21890 89
imp 108 14351
imp 21891 21892
all 21893
spec 125 578 3269
spec 21894 21597 21895
spec 21887 961 21896
* 51 804
+ 21898 1
= 21899 21603
imp 21900 89
all 21901
imp 21902 89
= 5482 21898
imp 21904 89
all 21905
imp 21906 89
* 51 1704
= 1705 21908
imp 21909 89
all 21910
imp 21911 89
+ 21908 1
= 21913 5
imp 21914 89
all 21915
imp 21916 89
imp 21917 8292
imp 21912 21918
* 51 578
spec 21894 21920 21895
spec 21919 21597 21921
= 578 21920
imp 11734 8292
spec 110 578 3269
spec 21924 21920 21925
= 1 21898
= 21898 1
* 51 3588
* 51 11592
= 21930 1
+ 18155 2995
+ 18155 4826
= 21933 1
+ 51 2995
+ 51 4826
= 21936 231
spec 56 379 3269
refl 21935
law 21939
subst 21937 2995 379 21938 21940
+ 1 4826
= 21933 21942
refl 21932
law 21944
subst 21943 18155 51 18218 21945
subst 21934 21935 3588 21941 21946
* 51 231
+ 18155 55
= 21948 21949
spec 3729 51 3730
spec 21950 379 21951
subst 21931 21932 3588 21947 21952
= 21898 55
refl 21920
law 21955
subst 21954 578 3588 11752 21956
subst 21928 21929 3588 21953 21957
subst 21927 21920 3588 21958 21956
subst 11734 3588 21920 21959 11752
mp 21923 21926 21960
mp 21907 21922 21961
= 21867 21603
imp 21963 89
all 21964
imp 21965 89
= 21913 21876
imp 21967 89
all 21968
imp 21969 89
imp 21885 21917
imp 21970 21971
* 51 1901
+ 21973 1
= 21974 17
imp 21975 89
all 21976
imp 21977 89
= 21974 5
imp 21979 89
all 21980
imp 21981 89
imp 108 21982
imp 21978 21983
all 21984
spec 125 21920 3269
spec 21985 21597 21986
spec 21972 21597 21987
= 21913 20304
imp 21989 89
all 21990
imp 21991 89
imp 8292 21992
imp 20303 21993
= 231 1756
imp 21995 89
all 21996
imp 21997 89
= 20218 20841
imp 21999 89
all 22000
imp 22001 89
imp 108 22002
imp 21998 22003
all 22004
spec 20319 952 20320
spec 22005 578 22006
spec 21994 578 22007
spec 5765 952 5770
mp 3287 22009 5772
mp 4231 22010 3269
mp 20293 22008 22011
spec 92 578 3269
mp 16982 22012 22013
mp 21903 21988 22014
= 21597 21597
= 21603 1
imp 22017 21885
spec 110 21597 3269
spec 22018 21597 22019
refl 21597
law 22021
mp 22016 22020 22022
mp 21966 22015 22023
mp 21903 21962 22024
mp 21875 21897 22025
mp 21871 22026 3269
mp 21677 21866 22027
mp 21577 22028 3269
mp 21673 22029 3269
mp 21658 22030 3269
subst 7287 127 25 22031 7313
refl 21637
law 22033
subst 21643 25 127 22032 22034
+ 4355 3796
+ 19927 22036
+ 19927 22037
+ 3887 22038
+ 3887 22039
= 1 21640
= 21640 1
+ 19927 19927
+ 3887 22043
+ 3887 22044
+ 22045 22036
+ 21070 21070
+ 18914 22047
+ 18914 22048
* 527 21617
+ 22050 21617
+ 22049 22051
= 22052 1
+ 22044 22036
+ 3887 22054
+ 22048 22051
+ 18914 22056
+ 18914 1
= 22057 22058
= 22056 1
+ 22043 22036
+ 3887 22061
+ 22047 22051
+ 18914 22063
= 22064 22058
+ 22047 1
+ 21070 21072
= 22066 22067
* 127 1332
+ 22069 5
+ 22070 1
+ 22069 8
= 22071 22072
all 22073
spec 23 19927 3269
spec 22074 19927 22075
spec 22068 22036 22076
refl 22062
law 22078
subst 22065 22061 22038 22077 22079
+ 22048 1
+ 18914 22066
= 22081 22082
* 17 1332
+ 22084 5
+ 22085 1
+ 22084 8
= 22086 22087
all 22088
spec 23 3887 3269
spec 22089 22043 22090
spec 22083 22036 22091
subst 22060 22062 22039 22080 22092
refl 22055
law 22094
subst 22059 22054 22039 22093 22095
+ 22049 1
+ 18914 22081
= 22097 22098
spec 22089 22044 22090
spec 22099 22036 22100
subst 22053 22055 22040 22096 22101
+ 22045 21600
+ 22049 21639
= 22104 22097
= 21639 1
+ 3818 952
* 22107 952
+ 4404 1764
* 22109 1764
= 22110 1
+ 4374 3796
* 4404 1764
+ 22113 21617
+ 1 21617
= 22114 22115
* 4404 1
* 527 20459
= 22117 22118
spec 9649 952 9650
spec 22119 952 22120
refl 22112
law 22122
subst 22116 4374 4355 22121 22123
* 22109 1
+ 22117 20459
= 22125 22126
* 534 1332
+ 22128 5
* 22129 1
* 22128 1
+ 22131 59
= 22130 22132
all 22133
spec 80 3818 3269
spec 22134 952 22135
spec 22127 952 22136
subst 22111 22112 22036 22124 22137
* 1 1764
= 21639 22139
* 952 3588
* 1764 11592
= 22142 1
+ 952 3818
+ 1 1764
= 10076 22145
spec 15 952 3269
spec 22146 3818 22147
* 952 51
+ 22149 1087
* 1764 51
+ 22151 21609
= 22152 1
+ 952 1087
+ 1764 21609
= 22155 10076
= 20459 22139
spec 66 952 3269
spec 22157 379 22158
refl 22154
law 22160
subst 22156 1087 3818 22159 22161
+ 1 21609
= 22152 22163
spec 53 952 3269
refl 22150
law 22166
subst 22164 22149 952 22165 22167
subst 22153 22154 22144 22162 22168
* 1764 231
+ 22151 20459
= 22170 22171
* 1332 8
* 1332 1
+ 20304 22174
= 22173 22175
all 22176
spec 74 952 3269
spec 22177 51 22178
spec 22172 379 22179
subst 22143 22150 22144 22169 22180
subst 22143 22144 22107 22148 22181
= 21603 20459
subst 22183 578 3588 11752 22022
subst 22017 22141 22107 22182 22184
refl 21600
law 22186
subst 22140 21597 22107 22185 22187
subst 22106 22108 22036 22138 22188
refl 22103
law 22190
subst 22105 21600 22036 22189 22191
+ 1 21639
= 21640 22193
= 21638 1
* 20603 42
+ 1764 1764
+ 5 112
* 22197 22198
= 22199 1
+ 3887 19927
+ 22201 22201
+ 18914 21070
+ 22203 22203
= 22204 1
+ 19927 22201
+ 3887 22206
+ 21070 22203
+ 18914 22208
= 22209 22058
+ 21070 22058
+ 18914 21072
= 22211 22212
+ 22069 1
+ 5 22214
= 22072 22215
all 22216
spec 34 19927 3269
spec 22217 3887 22218
spec 22213 19927 22219
refl 22207
law 22221
subst 22210 22206 22044 22220 22222
+ 22203 1
= 22224 22212
spec 22089 19927 22090
spec 22225 22201 22226
subst 22205 22207 22045 22223 22227
* 952 42
+ 22229 22229
* 1764 22198
+ 22231 22231
= 22232 1
+ 22201 22229
+ 22203 22231
= 22235 22224
= 22231 1
+ 4361 19870
+ 20091 20259
= 22239 1
+ 3887 19870
+ 18914 20259
= 22242 22058
spec 22157 17 22158
refl 22241
law 22245
subst 22243 19870 19927 22244 22246
+ 1 20259
= 22239 22248
spec 22157 1 22158
refl 22238
law 22251
subst 22249 4361 3887 22250 22252
subst 22240 22241 22201 22247 22253
spec 22177 1 22178
spec 20461 17 22255
subst 22237 22238 22201 22254 22256
refl 22234
law 22258
subst 22236 22229 22201 22257 22259
+ 1 22231
= 22232 22261
refl 22230
law 22263
subst 22262 22229 22201 22257 22264
subst 22233 22234 22202 22260 22265
* 22197 1
+ 20459 20459
= 22267 22268
+ 1332 5
* 22270 1
+ 22174 59
= 22271 22272
all 22273
spec 80 952 3269
spec 22274 952 22275
spec 22269 42 22276
subst 22200 22230 22202 22266 22277
subst 22200 22202 22045 22228 22278
* 20603 25
* 22197 135
= 22281 22267
spec 5835 1 5836
refl 22280
law 22284
subst 22282 25 42 22283 22285
* 1 135
= 21638 22287
= 20733 1
* 3340 1764
= 22290 1
* 51 1764
+ 22292 22292
= 22293 1
+ 1764 22292
= 22295 10076
spec 56 952 3269
refl 20643
law 22298
subst 22296 20639 952 22297 22299
+ 1 22292
= 22293 22301
refl 20640
law 22303
subst 22302 20639 952 22297 22304
subst 22294 20643 20603 22300 22305
spec 3745 952 3746
subst 22291 20640 20603 22306 22307
= 20733 22139
refl 19897
law 22310
subst 22309 732 3340 3481 22311
subst 22289 20636 20603 22308 22312
refl 21636
law 22314
subst 22288 19897 20603 22313 22315
subst 22195 22280 22196 22286 22316
subst 22195 22196 22045 22279 22317
subst 22194 21636 22045 22318 22034
subst 22042 22103 22046 22192 22319
subst 22042 22046 22040 22102 22320
subst 22041 21637 22040 22321 22034
+ 19927 4355
+ 19927 22323
+ 3887 3796
+ 3887 22325
+ 22324 22326
+ 21070 22050
+ 21070 22328
+ 18914 21617
+ 18914 22330
+ 22329 22331
= 22332 1
+ 3887 22037
+ 3887 22334
+ 19927 22335
+ 21070 22051
+ 18914 22337
+ 18914 22338
+ 21070 22339
= 22340 1
+ 19927 22334
+ 3887 22342
+ 21070 22338
+ 18914 22344
= 22345 22058
spec 22213 22037 22219
refl 22343
law 22348
subst 22346 22342 22039 22347 22349
spec 22213 22334 22219
subst 22341 22343 22040 22350 22351
+ 22323 22326
+ 19927 22353
+ 22328 22331
+ 21070 22355
= 22356 21072
= 22355 1
+ 3887 22036
+ 3887 22359
+ 19927 22360
+ 18914 22051
+ 18914 22362
+ 21070 22363
= 22364 1
+ 19927 22359
+ 3887 22366
+ 21070 22362
+ 18914 22368
= 22369 22058
spec 22213 22036 22219
refl 22367
law 22372
subst 22370 22366 22334 22371 22373
spec 22213 22359 22219
subst 22365 22367 22335 22374 22375
+ 4355 22326
+ 19927 22377
+ 22050 22331
+ 21070 22379
= 22380 21072
= 22379 1
+ 4355 22325
+ 3887 22383
+ 22050 22330
+ 18914 22385
= 22386 22058
+ 22050 22058
+ 22050 1
+ 18914 22389
= 22388 22390
* 1332 1332
* 534 22392
+ 22393 8
+ 22393 1
+ 5 22395
= 22394 22396
all 22397
spec 34 4355 3269
spec 22398 3887 22399
spec 22391 3796 22400
refl 22384
law 22402
subst 22387 22383 22359 22401 22403
spec 22391 22325 22400
subst 22382 22384 22360 22404 22405
refl 22378
law 22407
subst 22381 22377 22360 22406 22408
+ 22328 1
+ 21070 22389
= 22410 22411
spec 22074 4355 22075
spec 22412 22326 22413
subst 22358 22378 22361 22409 22414
subst 22358 22361 22335 22376 22415
refl 22354
law 22417
subst 22357 22353 22335 22416 22418
+ 22329 1
+ 21070 22410
= 22420 22421
spec 22074 22323 22075
spec 22422 22326 22423
subst 22333 22354 22336 22419 22424
subst 22333 22336 22040 22352 22425
+ 22324 21622
+ 22329 21625
= 22428 22420
= 21625 1
+ 3887 3887
+ 22431 3796
+ 18914 18914
+ 22433 1
+ 18914 22058
= 22434 22435
spec 22089 3887 22090
spec 22436 3796 22437
= 21625 22115
= 20734 1
* 22197 5
= 22441 1
+ 20091 20091
= 22443 1
+ 3887 4361
+ 18914 20091
= 22446 22058
refl 22445
law 22448
subst 22447 4361 3887 22250 22449
+ 1 20091
= 22443 22451
refl 20622
law 22453
subst 22452 4361 3887 22250 22454
subst 22444 22445 22431 22450 22455
spec 22269 1 22276
subst 22442 20622 22431 22456 22457
= 20734 64
refl 21612
law 22460
subst 22459 19897 20603 22313 22461
subst 22440 20621 22431 22458 22462
refl 21622
law 22464
subst 22439 21612 22431 22463 22465
subst 22430 22432 22326 22438 22466
refl 22427
law 22468
subst 22429 21622 22326 22467 22469
+ 1 21625
= 21634 22471
= 21633 1
+ 22043 4355
spec 22068 4355 22076
+ 22043 20081
+ 22047 21632
= 22477 22066
= 21632 1
= 21632 22139
refl 20081
law 22481
subst 22480 1087 3818 22159 22482
subst 22479 4374 4355 22121 22483
refl 22476
law 22485
subst 22478 20081 4355 22484 22486
+ 1 21632
= 21633 22488
= 21631 1
* 20603 17
* 22197 112
= 22492 1
+ 19870 19870
+ 20259 20259
= 22495 1
+ 19927 19870
+ 21070 20259
= 22498 21072
refl 22497
law 22500
subst 22499 19870 19927 22244 22501
= 22495 22248
refl 22494
law 22504
subst 22503 19870 19927 22244 22505
subst 22496 22497 22043 22502 22506
spec 22269 17 22276
subst 22493 22494 22043 22507 22508
= 21631 906
refl 21628
law 22511
subst 22510 19897 20603 22313 22512
subst 22490 22491 22043 22509 22513
refl 21629
law 22515
subst 22489 21628 22043 22514 22516
subst 22473 22476 22474 22487 22517
subst 22473 22474 22324 22475 22518
refl 21630
law 22520
subst 22472 21629 22324 22519 22521
subst 21635 22427 22327 22470 22522
subst 21635 22327 22040 22426 22523
subst 21635 22040 21637 22322 22524
subst 21635 21637 21601 22035 22525
= 22471 21634
= 1 21624
s 21609
* 22529 534
s 22530
= 169 22531
imp 22532 89
all 22533
imp 22534 89
* 1 22531
+ 22536 17
= 705 22537
imp 22538 89
all 22539
imp 22540 89
imp 22541 89
imp 22535 22542
imp 22543 89
* 1332 534
s 22545
* 22546 705
s 22547
= 7 22548
imp 22549 89
all 22550
imp 22551 89
* 1 22548
+ 22553 5
= 972 22554
imp 22555 89
all 22556
imp 22557 89
imp 22558 89
imp 22552 22559
imp 22560 89
+ 1121 21609
= 22562 21633
imp 22561 22563
imp 21711 22564
* 1756 705
s 22566
* 22567 972
s 22568
= 7 22569
imp 22570 89
all 22571
imp 22572 89
* 1 22569
+ 22574 5
= 961 22575
imp 22576 89
all 22577
imp 22578 89
imp 22579 89
imp 22573 22580
imp 22581 89
+ 1121 22545
* 22545 1332
+ 20785 22584
= 22583 22585
imp 22582 22586
imp 21765 22587
all 22588
+ 21609 1
= 22590 952
imp 22591 89
all 22592
imp 22593 89
= 22590 21603
imp 22595 89
all 22596
imp 22597 89
+ 22545 1
= 22599 21876
imp 22600 89
all 22601
imp 22602 89
= 22599 5
imp 22604 89
all 22605
imp 22606 89
imp 21885 22607
imp 22603 22608
+ 22566 1
= 22610 17
imp 22611 89
all 22612
imp 22613 89
= 22610 5
imp 22615 89
all 22616
imp 22617 89
imp 108 22618
imp 22614 22619
all 22620
spec 125 1087 3269
spec 22621 21597 22622
spec 22609 961 22623
= 1712 804
imp 22625 89
all 22626
imp 22627 89
= 10076 1764
imp 22629 89
all 22630
imp 22631 89
= 10186 1332
imp 22633 89
all 22634
imp 22635 89
= 22599 20304
imp 22637 89
all 22638
imp 22639 89
imp 14347 22640
imp 22636 22641
+ 1756 1
= 22643 1756
imp 22644 89
all 22645
imp 22646 89
+ 20823 1
= 22648 20841
imp 22649 89
all 22650
imp 22651 89
imp 108 22652
imp 22647 22653
all 22654
+ 1719 1
= 22656 112
imp 22657 89
all 22658
imp 22659 89
+ 20864 1
= 22661 148
imp 22662 89
all 22663
imp 22664 89
imp 108 22665
imp 22660 22666
all 22667
all 22668
spec 157 952 3269
spec 22669 952 22670
spec 22655 379 22671
spec 22642 578 22672
spec 92 952 3269
mp 22632 22673 22674
spec 102 379 3269
mp 22628 22675 22676
mp 22598 22624 22677
mp 21871 22678 3269
mp 22594 3269 22679
spec 22589 17 22680
spec 22565 5 22681
mp 21673 22682 3269
mp 22544 22683 3269
refl 21621
law 22685
subst 22528 21621 21629 22684 22686
subst 22527 21629 21621 22687 22521
subst 21627 21630 21601 22526 22688
+ 3818 3796
+ 5 22690
+ 5 22691
+ 3887 22692
+ 3887 22693
= 1 21626
+ 5 3818
+ 5 22696
+ 22697 22326
+ 17 4404
+ 17 22699
+ 22700 22331
= 22701 1
+ 3887 22691
+ 3887 22703
+ 5 22704
+ 4404 21617
+ 17 22706
+ 18914 22707
+ 18914 22708
+ 17 22709
= 22710 1
+ 5 22703
+ 3887 22712
+ 17 22708
+ 18914 22714
= 22715 22058
+ 17 22058
+ 18914 25
= 22717 22718
+ 5 113
= 4102 22720
all 22721
spec 34 5 3269
spec 22722 3887 22723
spec 22719 22691 22724
refl 22713
law 22726
subst 22716 22712 22693 22725 22727
spec 22719 22703 22724
subst 22711 22713 22694 22728 22729
+ 22696 22326
+ 5 22731
+ 22699 22331
+ 17 22733
= 22734 25
= 22733 1
+ 3887 22690
+ 3887 22737
+ 5 22738
+ 18914 22706
+ 18914 22740
+ 17 22741
= 22742 1
+ 5 22737
+ 3887 22744
+ 17 22740
+ 18914 22746
= 22747 22058
spec 22719 22690 22724
refl 22745
law 22750
subst 22748 22744 22703 22749 22751
spec 22719 22737 22724
subst 22743 22745 22704 22752 22753
+ 3818 22326
+ 5 22755
+ 4404 22331
+ 17 22757
= 22758 25
= 22757 1
+ 3818 22325
+ 3887 22761
+ 4404 22330
+ 18914 22763
= 22764 22058
+ 4404 22058
+ 4404 1
+ 18914 22767
= 22766 22768
+ 22128 8
+ 22128 1
+ 5 22771
= 22770 22772
all 22773
spec 34 3818 3269
spec 22774 3887 22775
spec 22769 3796 22776
refl 22762
law 22778
subst 22765 22761 22737 22777 22779
spec 22769 22325 22776
subst 22760 22762 22738 22780 22781
refl 22756
law 22783
subst 22759 22755 22738 22782 22784
+ 22699 1
+ 17 22767
= 22786 22787
spec 4104 3818 4105
spec 22788 22326 22789
subst 22736 22756 22739 22785 22790
subst 22736 22739 22704 22754 22791
refl 22732
law 22793
subst 22735 22731 22704 22792 22794
+ 22700 1
+ 17 22786
= 22796 22797
spec 4104 22696 4105
spec 22798 22326 22799
subst 22702 22732 22705 22795 22800
subst 22702 22705 22694 22730 22801
+ 22697 21622
+ 22700 21625
= 22804 22796
refl 22803
law 22806
subst 22805 21622 22326 22467 22807
= 21626 22471
= 21624 1
+ 4096 3818
spec 4101 3818 4106
+ 4096 1087
+ 4098 21609
= 22814 4099
refl 22813
law 22816
subst 22815 1087 3818 22159 22817
= 21624 22163
subst 22819 1123 4096 4136 22686
subst 22810 22813 22811 22818 22820
subst 22810 22811 22697 22812 22821
refl 21623
law 22823
subst 22809 21621 22697 22822 22824
subst 21627 22803 22698 22808 22825
subst 21627 22698 22694 22802 22826
subst 22695 21623 22694 22827 22824
+ 5 3796
+ 5 22829
+ 3887 22830
+ 3887 22831
+ 22832 3818
+ 17 21617
+ 17 22834
+ 18914 22835
+ 18914 22836
+ 22837 4404
= 22838 1
+ 22831 3818
+ 3887 22840
+ 22836 4404
+ 18914 22842
= 22843 22058
= 22842 1
+ 22830 3818
+ 3887 22846
+ 22835 4404
+ 18914 22848
= 22849 22058
= 22848 1
+ 22829 3818
+ 5 22852
+ 22834 4404
+ 17 22854
= 22855 25
= 22854 1
+ 3796 3818
+ 5 22858
+ 21617 4404
+ 17 22860
= 22861 25
+ 21617 1
= 22863 22115
spec 15 3796 3269
spec 22864 3818 22865
refl 22859
law 22867
subst 22862 22858 22690 22866 22868
+ 22834 1
+ 17 22863
= 22870 22871
spec 4104 3796 4105
spec 22872 3818 22873
subst 22857 22859 22691 22869 22874
refl 22853
law 22876
subst 22856 22852 22691 22875 22877
+ 22835 1
+ 17 22870
= 22879 22880
spec 4104 22829 4105
spec 22881 3818 22882
subst 22851 22853 22692 22878 22883
refl 22847
law 22885
subst 22850 22846 22692 22884 22886
+ 22836 1
+ 18914 22879
= 22888 22889
spec 22089 22830 22090
spec 22890 3818 22891
subst 22845 22847 22693 22887 22892
refl 22841
law 22894
subst 22844 22840 22693 22893 22895
+ 22837 1
+ 18914 22888
= 22897 22898
spec 22089 22831 22090
spec 22899 3818 22900
subst 22839 22841 22694 22896 22901
+ 22832 1087
+ 22837 21609
= 22904 22897
refl 22903
law 22906
subst 22905 1087 3818 22159 22907
= 21619 22163
= 21618 1
+ 3887 4096
+ 3887 22911
+ 22912 3796
+ 18914 4098
+ 18914 22914
+ 22915 21617
= 22916 1
+ 22911 3796
+ 3887 22918
+ 22914 21617
+ 18914 22920
= 22921 22058
= 22920 1
+ 4096 3796
+ 3887 22924
+ 4098 21617
+ 18914 22926
= 22927 22058
spec 4101 3796 4106
refl 22925
law 22930
subst 22928 22924 22830 22929 22931
+ 22914 1
+ 18914 4099
= 22933 22934
spec 22089 4096 22090
spec 22935 3796 22936
subst 22923 22925 22831 22932 22937
refl 22919
law 22939
subst 22922 22918 22831 22938 22940
+ 22915 1
+ 18914 22933
= 22942 22943
spec 22089 22911 22090
spec 22944 3796 22945
subst 22917 22919 22832 22941 22946
= 21618 22115
= 21616 1
+ 4096 22431
+ 4098 22433
= 22951 1
+ 3887 5
+ 3887 22953
+ 5 22954
+ 18914 17
+ 18914 22956
+ 17 22957
= 22958 1
+ 5 22953
+ 3887 22960
+ 17 22956
+ 18914 22962
= 22963 22058
spec 22719 5 22724
refl 22961
law 22966
subst 22964 22960 22911 22965 22967
spec 22719 22953 22724
subst 22959 22961 22912 22968 22969
+ 5 22431
+ 5 22971
+ 17 22433
+ 17 22973
= 22974 25
= 22973 1
+ 5 3887
+ 3887 22977
+ 17 18914
+ 18914 22979
= 22980 22058
= 25 42
spec 15 5 3269
spec 22982 3887 22983
refl 22978
law 22985
subst 22981 22977 22953 22984 22986
spec 22719 3887 22724
subst 22976 22978 22954 22987 22988
refl 22972
law 22990
subst 22975 22971 22954 22989 22991
spec 4101 22431 4106
subst 22952 22972 22955 22992 22993
subst 22952 22955 22912 22970 22994
+ 4096 21612
+ 4098 20734
= 22997 4099
refl 22996
law 22999
subst 22998 21612 22431 22463 23000
+ 1 20734
= 21616 23002
refl 21613
law 23004
subst 23003 1123 4096 4136 23005
subst 22949 22996 22950 23001 23006
subst 22949 22950 22912 22995 23007
refl 21614
law 23009
subst 22948 21613 22912 23008 23010
subst 22910 22913 22832 22947 23011
refl 21615
law 23013
subst 22909 21614 22832 23012 23014
subst 21620 22903 22833 22908 23015
subst 21620 22833 22694 22902 23016
subst 21620 22694 21623 22828 23017
subst 21620 21623 21601 22689 23018
= 22163 21619
= 1 21608
+ 21609 1764
s 23022
* 23023 534
s 23024
= 577 23025
imp 23026 89
all 23027
imp 23028 89
* 1 23025
+ 23030 127
= 705 23031
imp 23032 89
all 23033
imp 23034 89
imp 23035 89
imp 23029 23036
imp 23037 89
= 680 22548
imp 23039 89
all 23040
imp 23041 89
+ 22553 112
= 972 23043
imp 23044 89
all 23045
imp 23046 89
imp 23047 89
imp 23042 23048
imp 23049 89
+ 22545 1332
s 23051
* 23052 705
s 23053
= 7 23054
imp 23055 89
all 23056
imp 23057 89
* 1 23054
+ 23059 5
= 972 23060
imp 23061 89
all 23062
imp 23063 89
imp 23064 89
imp 23058 23065
imp 23066 89
+ 1121 1764
= 23068 21618
imp 23067 23069
imp 23050 23070
imp 21696 23071
= 169 22569
imp 23073 89
all 23074
imp 23075 89
+ 22574 17
= 961 23077
imp 23078 89
all 23079
imp 23080 89
imp 23081 89
imp 23076 23082
imp 23083 89
+ 22566 1756
s 23085
* 23086 972
s 23087
= 7 23088
imp 23089 89
all 23090
imp 23091 89
* 1 23088
+ 23093 5
= 961 23094
imp 23095 89
all 23096
imp 23097 89
imp 23098 89
imp 23092 23099
imp 23100 89
+ 1121 1332
* 20784 17
+ 1123 23103
+ 23104 22392
= 23102 23105
imp 23101 23106
imp 23084 23107
imp 21750 23108
all 23109
* 1719 972
s 23111
* 23112 961
s 23113
= 169 23114
imp 23115 89
all 23116
imp 23117 89
* 1 23114
+ 23119 17
= 952 23120
imp 23121 89
all 23122
imp 23123 89
imp 23124 89
imp 23118 23125
imp 23126 89
+ 23111 1719
s 23128
* 23129 961
s 23130
= 7 23131
imp 23132 89
all 23133
imp 23134 89
* 1 23131
+ 23136 5
= 952 23137
imp 23138 89
all 23139
imp 23140 89
imp 23141 89
imp 23135 23142
imp 23143 89
+ 1121 1756
* 20825 17
+ 1123 23146
* 1756 1756
+ 23147 23148
= 23145 23149
imp 23144 23150
imp 23127 23151
imp 21804 23152
all 23153
all 23154
+ 23022 1
= 23156 952
imp 23157 89
all 23158
imp 23159 89
= 8 1332
imp 23161 89
all 23162
imp 23163 89
+ 22545 5
+ 23165 1
= 23166 1764
imp 23167 89
all 23168
imp 23169 89
* 2000 1332
s 23171
= 680 23172
imp 23173 89
all 23174
imp 23175 89
* 1 23172
+ 23177 112
= 1756 23178
imp 23179 89
all 23180
imp 23181 89
imp 23182 89
imp 23176 23183
imp 23184 89
* 3194 961
s 23186
* 23187 952
s 23188
= 169 23189
imp 23190 89
all 23191
imp 23192 89
* 1 23189
+ 23194 17
= 1764 23195
imp 23196 89
all 23197
imp 23198 89
imp 23199 89
imp 23193 23200
imp 23201 89
+ 23186 127
s 23203
* 23204 952
s 23205
= 7 23206
imp 23207 89
all 23208
imp 23209 89
* 1 23206
+ 23211 5
= 1764 23212
imp 23213 89
all 23214
imp 23215 89
imp 23216 89
imp 23210 23217
imp 23218 89
imp 23219 1129
imp 23202 23220
imp 23185 23221
all 23222
all 23223
all 23224
imp 23170 23225
imp 23164 23226
all 21862
* 828 1764
s 23229
= 7 23230
imp 23231 89
all 23232
imp 23233 89
* 1 23230
+ 23235 5
= 1332 23236
imp 23237 89
all 23238
imp 23239 89
imp 23240 89
imp 23234 23241
imp 23242 89
imp 23243 998
imp 4802 23244
imp 5104 23245
imp 5092 23246
all 23247
all 23248
all 23249
all 23250
= 8 1756
imp 23252 89
all 23253
imp 23254 89
+ 20823 5
+ 23256 1
= 23257 1332
imp 23258 89
all 23259
imp 23260 89
* 578 1756
s 23262
= 680 23263
imp 23264 89
all 23265
imp 23266 89
* 1 23263
+ 23268 112
= 1719 23269
imp 23270 89
all 23271
imp 23272 89
imp 23273 89
imp 23267 23274
imp 23275 89
* 4175 379
s 23277
* 23278 1764
s 23279
= 169 23280
imp 23281 89
all 23282
imp 23283 89
* 1 23280
+ 23285 17
= 1332 23286
imp 23287 89
all 23288
imp 23289 89
imp 23290 89
imp 23284 23291
imp 23292 89
+ 23277 127
s 23294
* 23295 1764
s 23296
= 7 23297
imp 23298 89
all 23299
imp 23300 89
* 1 23297
+ 23302 5
= 1332 23303
imp 23304 89
all 23305
imp 23306 89
imp 23307 89
imp 23301 23308
imp 23309 89
imp 23310 1129
imp 23293 23311
imp 23276 23312
all 23313
all 23314
all 23315
imp 23261 23316
imp 23255 23317
all 23318
imp 23251 23319
imp 5088 23320
imp 4855 23321
imp 5038 23322
imp 5023 23323
s 20639
= 231 23325
imp 23326 89
all 23327
imp 23328 89
* 1 23325
+ 23330 0
= 1764 23331
imp 23332 89
all 23333
imp 23334 89
imp 23335 89
imp 23329 23336
imp 23337 89
= 961 944
imp 23339 89
all 23340
imp 23341 89
imp 23342 89
imp 942 23343
imp 23344 89
* 576 1719
s 23346
= 169 23347
imp 23348 89
all 23349
imp 23350 89
* 1 23347
+ 23352 17
= 3194 23353
imp 23354 89
all 23355
imp 23356 89
imp 23357 89
imp 23351 23358
imp 23359 89
* 5176 1719
s 23361
= 7 23362
imp 23363 89
all 23364
imp 23365 89
* 1 23362
+ 23367 5
= 3194 23368
imp 23369 89
all 23370
imp 23371 89
imp 23372 89
imp 23366 23373
imp 23374 89
imp 23375 998
imp 23360 23376
imp 5181 23377
imp 5173 23378
all 23379
all 23380
all 23381
all 23382
= 680 23347
imp 23384 89
all 23385
imp 23386 89
+ 23352 112
= 3194 23388
imp 23389 89
all 23390
imp 23391 89
imp 23392 89
imp 23387 23393
imp 23394 89
= 1756 1030
imp 23396 89
all 23397
imp 23398 89
imp 23399 89
imp 1028 23400
imp 23401 89
= 1756 1045
imp 23403 89
all 23404
imp 23405 89
imp 23406 89
imp 1043 23407
imp 23408 89
imp 23409 998
imp 23402 23410
imp 23395 23411
imp 5215 23412
all 23413
all 23414
all 23415
all 23416
= 8 1719
imp 23418 89
all 23419
imp 23420 89
+ 20864 5
+ 23422 1
= 23423 1756
imp 23424 89
all 23425
imp 23426 89
* 578 1719
s 23428
= 680 23429
imp 23430 89
all 23431
imp 23432 89
* 1 23429
+ 23434 112
= 3194 23435
imp 23436 89
all 23437
imp 23438 89
imp 23439 89
imp 23433 23440
imp 23441 89
* 3186 379
s 23443
* 23444 527
s 23445
= 169 23446
imp 23447 89
all 23448
imp 23449 89
* 1 23446
+ 23451 17
= 1756 23452
imp 23453 89
all 23454
imp 23455 89
imp 23456 89
imp 23450 23457
imp 23458 89
+ 23443 127
s 23460
* 23461 527
s 23462
= 7 23463
imp 23464 89
all 23465
imp 23466 89
* 1 23463
+ 23468 5
= 1756 23469
imp 23470 89
all 23471
imp 23472 89
imp 23473 89
imp 23467 23474
imp 23475 89
imp 23476 1129
imp 23459 23477
imp 23442 23478
all 23479
all 23480
all 23481
imp 23427 23482
imp 23421 23483
all 23484
imp 23417 23485
imp 23383 23486
imp 23345 23487
imp 23338 23488
imp 5162 23489
all 23490
s 22292
= 231 23492
imp 23493 89
all 23494
imp 23495 89
* 1 23492
+ 23497 0
= 1332 23498
imp 23499 89
all 23500
imp 23501 89
imp 23502 89
imp 23496 23503
imp 23504 89
* 576 3194
s 23506
= 169 23507
imp 23508 89
all 23509
imp 23510 89
* 1 23507
+ 23512 17
= 4175 23513
imp 23514 89
all 23515
imp 23516 89
imp 23517 89
imp 23511 23518
imp 23519 89
* 5289 3194
s 23521
= 7 23522
imp 23523 89
all 23524
imp 23525 89
* 1 23522
+ 23527 5
= 4175 23528
imp 23529 89
all 23530
imp 23531 89
imp 23532 89
imp 23526 23533
imp 23534 89
imp 23535 998
imp 23520 23536
imp 5294 23537
imp 5286 23538
all 23539
all 23540
all 23541
all 23542
= 680 23507
imp 23544 89
all 23545
imp 23546 89
+ 23512 112
= 4175 23548
imp 23549 89
all 23550
imp 23551 89
imp 23552 89
imp 23547 23553
imp 23554 89
imp 23555 1054
imp 5321 23556
all 23557
all 23558
all 23559
all 23560
= 8 3194
imp 23562 89
all 23563
imp 23564 89
+ 20906 5
+ 23566 1
= 23567 1719
imp 23568 89
all 23569
imp 23570 89
* 578 3194
s 23572
= 680 23573
imp 23574 89
all 23575
imp 23576 89
* 1 23573
+ 23578 112
= 4175 23579
imp 23580 89
all 23581
imp 23582 89
imp 23583 89
imp 23577 23584
imp 23585 89
* 4167 379
s 23587
* 23588 527
s 23589
= 169 23590
imp 23591 89
all 23592
imp 23593 89
* 1 23590
+ 23595 17
= 534 23596
imp 23597 89
all 23598
imp 23599 89
imp 23600 89
imp 23594 23601
imp 23602 89
+ 23587 127
s 23604
* 23605 527
s 23606
= 7 23607
imp 23608 89
all 23609
imp 23610 89
* 1 23607
+ 23612 5
= 534 23613
imp 23614 89
all 23615
imp 23616 89
imp 23617 89
imp 23611 23618
imp 23619 89
imp 23620 1129
imp 23603 23621
imp 23586 23622
all 23623
all 23624
all 23625
imp 23571 23626
imp 23565 23627
all 23628
imp 23561 23629
imp 23543 23630
imp 951 23631
imp 23505 23632
imp 5282 23633
all 23634
all 23635
= 1756 929
imp 23637 89
all 23638
imp 23639 89
imp 23640 89
imp 927 23641
imp 23642 89
= 5389 4167
imp 23644 89
all 23645
imp 23646 89
= 3186 974
imp 23648 89
all 23649
imp 23650 89
imp 23651 89
imp 971 23652
imp 23653 89
* 5388 705
s 23655
= 7 23656
imp 23657 89
all 23658
imp 23659 89
* 1 23656
+ 23661 5
= 3186 23662
imp 23663 89
all 23664
imp 23665 89
imp 23666 89
imp 23660 23667
imp 23668 89
imp 23669 998
imp 23654 23670
imp 23647 23671
imp 5385 23672
all 23673
all 23674
all 23675
all 23676
= 577 4167
imp 23678 89
all 23679
imp 23680 89
= 3186 1015
imp 23682 89
all 23683
imp 23684 89
imp 23685 89
imp 1014 23686
imp 23687 89
imp 23688 1054
imp 23681 23689
all 23690
all 23691
all 23692
all 23693
= 8 4175
imp 23695 89
all 23696
imp 23697 89
+ 20949 5
+ 23699 1
= 23700 3194
imp 23701 89
all 23702
imp 23703 89
= 3186 1079
imp 23705 89
all 23706
imp 23707 89
imp 23708 89
imp 1077 23709
imp 23710 89
* 4239 379
s 23712
* 23713 527
s 23714
= 169 23715
imp 23716 89
all 23717
imp 23718 89
* 1 23715
+ 23720 17
= 534 23721
imp 23722 89
all 23723
imp 23724 89
imp 23725 89
imp 23719 23726
imp 23727 89
+ 23712 127
s 23729
* 23730 527
s 23731
= 7 23732
imp 23733 89
all 23734
imp 23735 89
* 1 23732
+ 23737 5
= 534 23738
imp 23739 89
all 23740
imp 23741 89
imp 23742 89
imp 23736 23743
imp 23744 89
imp 23745 1129
imp 23728 23746
imp 23711 23747
all 23748
all 23749
all 23750
imp 23704 23751
imp 23698 23752
all 23753
imp 23694 23754
imp 23677 23755
imp 951 23756
imp 23643 23757
imp 5381 23758
all 23759
all 23760
all 23761
= 733 4175
imp 23763 89
all 23764
imp 23765 89
= 680 5229
imp 23767 89
all 23768
imp 23769 89
* 5229 127
+ 23771 112
s 23772
+ 23773 1
= 23774 4239
imp 23775 89
all 23776
imp 23777 89
* 23773 705
s 23779
= 7 23780
imp 23781 89
all 23782
imp 23783 89
* 1 23780
+ 23785 5
= 972 23786
imp 23787 89
all 23788
imp 23789 89
imp 23790 89
imp 23784 23791
imp 23792 89
imp 23793 998
imp 981 23794
imp 23778 23795
imp 23770 23796
all 23797
all 23798
all 23799
all 23800
= 577 4239
imp 23802 89
all 23803
imp 23804 89
imp 23805 1055
all 23806
all 23807
all 23808
all 23809
= 8 3186
imp 23811 89
all 23812
imp 23813 89
+ 20993 5
+ 23815 1
= 23816 4175
imp 23817 89
all 23818
imp 23819 89
* 5229 379
s 23821
* 23822 527
s 23823
= 169 23824
imp 23825 89
all 23826
imp 23827 89
* 1 23824
+ 23829 17
= 534 23830
imp 23831 89
all 23832
imp 23833 89
imp 23834 89
imp 23828 23835
imp 23836 89
+ 23821 127
s 23838
* 23839 527
s 23840
= 7 23841
imp 23842 89
all 23843
imp 23844 89
* 1 23841
+ 23846 5
= 534 23847
imp 23848 89
all 23849
imp 23850 89
imp 23851 89
imp 23845 23852
imp 23853 89
imp 23854 1129
imp 23837 23855
imp 1086 23856
all 23857
all 23858
all 23859
imp 23820 23860
imp 23814 23861
all 23862
imp 23810 23863
imp 23801 23864
imp 951 23865
imp 936 23866
imp 23766 23867
all 23868
all 23869
all 23870
all 23871
= 733 3186
imp 23873 89
all 23874
imp 23875 89
= 680 5327
imp 23877 89
all 23878
imp 23879 89
* 5327 127
+ 23881 112
s 23882
+ 23883 1
= 23884 961
imp 23885 89
all 23886
imp 23887 89
* 23883 705
s 23889
= 7 23890
imp 23891 89
all 23892
imp 23893 89
* 1 23890
+ 23895 5
= 972 23896
imp 23897 89
all 23898
imp 23899 89
imp 23900 89
imp 23894 23901
imp 23902 89
imp 23903 998
imp 981 23904
imp 23888 23905
imp 23880 23906
all 23907
all 23908
all 23909
all 23910
= 8 4167
imp 23912 89
all 23913
imp 23914 89
* 4167 17
+ 23916 5
+ 23917 1
= 23918 534
imp 23919 89
all 23920
imp 23921 89
* 5327 379
s 23923
* 23924 527
s 23925
= 169 23926
imp 23927 89
all 23928
imp 23929 89
* 1 23926
+ 23931 17
= 534 23932
imp 23933 89
all 23934
imp 23935 89
imp 23936 89
imp 23930 23937
imp 23938 89
+ 23923 127
s 23940
* 23941 527
s 23942
= 7 23943
imp 23944 89
all 23945
imp 23946 89
* 1 23943
+ 23948 5
= 534 23949
imp 23950 89
all 23951
imp 23952 89
imp 23953 89
imp 23947 23954
imp 23955 89
imp 23956 1129
imp 23939 23957
imp 1086 23958
all 23959
all 23960
all 23961
imp 23922 23962
imp 23915 23963
all 23964
imp 1060 23965
imp 23911 23966
imp 951 23967
imp 936 23968
imp 23876 23969
all 23970
all 23971
all 23972
all 23973
all 23974
spec 1149 952 3269
spec 23975 961 23976
spec 23872 972 23977
spec 23762 705 23978
spec 23636 534 23979
spec 23491 527 23980
spec 23324 379 23981
mp 4231 23982 3269
mp 4870 23983 3269
mp 2994 23984 3269
mp 4927 23985 3269
mp 23228 23986 3269
spec 23227 952 23987
mp 22632 23988 22674
= 8 1764
imp 23990 89
all 23991
imp 23992 89
+ 1087 952
= 1 23022
= 23022 22145
refl 23994
law 23997
subst 23996 1087 3818 22159 23998
subst 23995 23994 22107 23999 23998
subst 22017 22107 23994 24000 22185
subst 23993 21597 23994 24001 3269
mp 23160 23989 24002
spec 23155 1 24003
spec 23110 5 24004
spec 23072 112 24005
mp 21577 24006 3269
mp 22544 24007 3269
* 6 705
s 24009
= 1727 24010
imp 24011 89
all 24012
imp 24013 89
* 1 24010
+ 24015 379
= 972 24016
imp 24017 89
all 24018
imp 24019 89
imp 24020 89
imp 24014 24021
imp 24022 89
subst 24023 21597 23994 24001 3269
mp 23038 24008 24024
refl 21606
law 24026
subst 23021 21606 21614 24025 24027
subst 23020 21614 21606 24028 23014
subst 21611 21615 21601 23019 24029
+ 112 22107
+ 112 24031
= 1 21610
+ 112 952
+ 112 24034
+ 24035 3818
+ 127 1764
+ 127 24037
+ 24038 4404
= 24039 1
+ 24034 3818
+ 112 24041
+ 24037 4404
+ 127 24043
= 24044 128
= 24043 1
+ 112 22144
+ 1764 4404
+ 127 24048
= 24049 128
refl 24047
law 24051
subst 24050 22144 22107 22148 24052
+ 24037 1
+ 127 10076
= 24054 24055
+ 490 1
+ 379 8
= 24057 24058
all 24059
spec 23 112 3269
spec 24060 952 24061
spec 24056 3818 24062
subst 24046 24047 24031 24053 24063
refl 24042
law 24065
subst 24045 24041 24031 24064 24066
+ 24038 1
+ 127 24054
= 24068 24069
spec 24060 24034 24061
spec 24070 3818 24071
subst 24040 24042 24032 24067 24072
+ 24035 1087
+ 24038 21609
= 24075 24068
refl 24074
law 24077
subst 24076 1087 3818 22159 24078
= 21610 22163
= 21608 1
+ 5620 952
+ 127 127
+ 24083 1
+ 127 128
= 24084 24085
spec 24060 112 24061
spec 24086 952 24087
= 21608 22145
= 3773 1
* 3340 127
= 24091 1
+ 922 922
= 24093 1
+ 127 922
= 24095 128
refl 5644
law 24097
subst 24096 1155 112 3605 24098
+ 1 922
= 24093 24100
refl 5642
law 24102
subst 24101 1155 112 3605 24103
subst 24094 5644 5620 24099 24104
spec 3745 112 3746
subst 24092 5642 5620 24105 24106
= 3773 3522
refl 1124
law 24109
subst 24108 732 3340 3481 24110
subst 24090 5640 5620 24107 24111
subst 24089 1124 5620 24112 24027
subst 24081 24082 24035 24088 24113
refl 21607
law 24115
subst 24080 21606 24035 24114 24116
subst 21611 24074 24036 24079 24117
subst 21611 24036 24032 24073 24118
subst 24033 21607 24032 24119 24116
+ 5620 22107
spec 24086 22107 24087
+ 5620 21597
+ 24083 21603
= 24124 24084
refl 24123
law 24126
subst 24125 21597 22107 22185 24127
+ 1 21603
= 21604 24129
refl 21598
law 24131
subst 24130 1124 5620 24112 24132
subst 21605 24123 24121 24128 24133
subst 21605 24121 24032 24122 24134
subst 21605 24032 21607 24120 24135
subst 21605 21607 21601 24030 24136
mp 21602 3269 24137
intro 24138
gen 24139
mp 21579 21596 24140
intro 24141
dne 24142
mp 21562 3269 24143
intro 24144
gen 24145
mp 21555 21556 24146
intro 24147
dne 24148
mp 21541 3269 24149
intro 24150
gen 24151
mp 21520 21535 24152
intro 24153
dne 24154
intro 24155
intro 24156
gen 24157
gen 24158
intro 24159
intro 24160
gen 24161
mp 21318 21506 24162
intro 24163
intro 24164
intro 24165
intro 24166
intro 24167
gen 24168
gen 24169
gen 24170
gen 24171
gen 24172
gen 24173
mp 1331 21271 24174
intro 24175
= 7 705
imp 24177 89
all 24178
imp 24179 89
+ 1065 6
+ 24181 1
= 24182 534
imp 24183 89
all 24184
imp 24185 89
+ 1087 576
s 24187
* 24188 527
s 24189
= 7 24190
imp 24191 89
all 24192
imp 24193 89
* 1 24190
+ 24195 5
= 534 24196
imp 24197 89
all 24198
imp 24199 89
imp 24200 89
imp 24194 24201
imp 24202 89
+ 1121 298
* 732 298
* 24205 17
+ 1123 24206
* 298 298
+ 24207 24208
= 24204 24209
imp 24203 24210
imp 1103 24211
imp 1086 24212
all 24213
all 24214
all 24215
imp 24186 24216
imp 24180 24217
imp 1137 24218
all 24219
+ 1286 0
+ 24221 1
= 24222 527
imp 24223 89
all 24224
imp 24225 89
s 1186
* 24227 379
s 24228
= 169 24229
imp 24230 89
all 24231
imp 24232 89
* 1 24229
+ 24234 17
= 527 24235
imp 24236 89
all 24237
imp 24238 89
imp 24239 89
imp 24233 24240
imp 24241 89
+ 1186 0
s 24243
* 24244 379
s 24245
= 7 24246
imp 24247 89
all 24248
imp 24249 89
* 1 24246
+ 24251 5
= 527 24252
imp 24253 89
all 24254
imp 24255 89
imp 24256 89
imp 24250 24257
imp 24258 89
+ 1121 0
* 19711 17
+ 1123 24261
* 0 0
+ 24262 24263
= 24260 24264
imp 24259 24265
imp 24242 24266
imp 1247 24267
all 24268
all 24269
all 24270
imp 24226 24271
imp 7113 24272
ind 1137
* 19711 112
+ 1443 24275
+ 24276 24263
= 24260 24277
= 7 24229
imp 24279 89
all 24280
imp 24281 89
+ 24234 5
= 527 24283
imp 24284 89
all 24285
imp 24286 89
imp 24287 89
imp 24282 24288
imp 24289 89
imp 21553 104
imp 1103 24291
= 7 22531
imp 24293 89
all 24294
imp 24295 89
+ 22536 5
= 705 24297
imp 24298 89
all 24299
imp 24300 89
imp 24301 89
imp 24296 24302
imp 24303 89
imp 24304 104
imp 22544 24305
all 24306
spec 18805 1292 18826
spec 24307 1 24308
spec 24292 5 24309
* 6 527
s 24311
= 169 24312
imp 24313 89
all 24314
imp 24315 89
* 1 24312
+ 24317 17
= 534 24318
imp 24319 89
all 24320
imp 24321 89
imp 24322 89
imp 24316 24323
imp 24324 89
+ 1292 0
= 24243 1
= 1 1186
= 20405 19796
spec 66 972 3269
spec 24329 112 24330
refl 1292
law 24332
subst 24328 1292 15465 24331 24333
+ 15465 0
add0 15465
law 24336
= 24243 5800
refl 24326
law 24339
subst 24338 1292 15465 24331 24340
subst 24327 24335 15465 24337 24341
subst 24327 15465 1292 24334 24342
subst 24325 24326 1292 24343 3269
mp 24290 24310 24344
mp 24242 24345 3269
subst 9012 1 5 24346 9065
+ 1443 0
= 24348 1
= 1 24277
= 24277 1
+ 4096 24263
+ 4098 24263
= 24353 4099
mul0 0
law 24355
refl 24352
law 24357
subst 24354 24263 0 24356 24358
+ 1 24263
= 24277 24360
= 24276 1
+ 4096 24261
+ 4098 24275
= 24364 4099
= 24275 1
spec 49 17 3269
= 24275 906
refl 24261
law 24369
subst 24368 19711 0 19739 24370
subst 24366 19576 0 24367 24371
refl 24363
law 24373
subst 24365 24261 0 24372 24374
+ 1 24275
= 24276 24376
refl 24262
law 24378
subst 24377 1123 4096 4136 24379
subst 24362 24363 19424 24375 24380
subst 24362 19424 4096 19426 24381
refl 24264
law 24383
subst 24361 24262 4096 24382 24384
subst 24351 24352 19424 24359 24385
subst 24351 19424 4096 19426 24386
subst 24350 24264 4096 24387 24384
= 24348 5800
+ 1123 0
refl 24390
law 24391
subst 24389 1123 4096 4136 24392
subst 24349 19424 4096 19426 24393
subst 24349 4096 24264 24388 24394
subst 24278 5 1 24347 24395
intro 24396
intro 24397
intro 24398
gen 24399
gen 24400
gen 24401
intro 24402
intro 24403
mp 24273 24274 24404
+ 21609 379
s 24406
* 24407 534
s 24408
= 7 24409
imp 24410 89
all 24411
imp 24412 89
* 1 24409
+ 24414 5
= 705 24415
imp 24416 89
all 24417
imp 24418 89
imp 24419 89
imp 24413 24420
imp 24421 89
imp 24422 89
all 24423
spec 18692 1187 18705
+ 1123 576
* 732 576
* 24427 112
+ 1443 24428
* 576 576
+ 24429 24430
= 24426 24431
+ 22545 527
s 24433
* 24434 961
s 24435
= 7 24436
imp 24437 89
all 24438
imp 24439 89
* 1 24436
+ 24441 5
= 952 24442
imp 24443 89
all 24444
imp 24445 89
imp 24446 89
imp 24440 24447
imp 24448 89
imp 24449 89
all 24450
imp 17698 89
all 24452
imp 24453 89
= 1332 333
imp 24455 89
all 24456
imp 24457 89
imp 24458 89
imp 322 24459
imp 24460 89
imp 24461 89
all 24462
imp 24463 89
all 24464
spec 350 972 3269
spec 24465 705 24466
spec 24454 1104 24467
+ 1443 578
* 732 578
* 24470 127
+ 1124 24471
* 578 578
+ 24472 24473
= 24469 24474
+ 1124 804
= 24476 1
* 732 8
+ 24478 578
* 732 18
+ 24480 804
= 24481 1
+ 5 13768
* 732 24483
+ 24484 578
+ 17 11576
* 732 24486
+ 24487 804
= 24488 1
+ 1123 379
+ 3773 19615
+ 24490 24491
+ 1443 527
+ 19614 19664
+ 24493 24494
= 24495 1
* 19614 127
+ 1124 24497
* 379 379
+ 24498 24499
+ 24500 24491
* 19663 379
+ 3773 24502
* 527 527
+ 24503 24504
+ 24505 24494
= 24506 1
+ 379 24499
+ 379 24508
+ 3343 24509
+ 3343 24510
+ 127 24511
+ 127 24512
+ 112 24513
+ 112 24514
+ 51 24515
* 732 804
* 24517 379
+ 3773 24518
* 804 804
+ 24519 24520
= 1 24521
= 24521 1
+ 3343 3343
+ 127 24524
+ 127 24525
+ 112 24526
+ 112 24527
+ 51 24509
+ 24528 24529
+ 3397 3397
+ 379 24531
+ 379 24532
+ 127 24533
+ 127 24534
+ 527 24504
+ 527 24536
+ 51 24537
+ 24535 24538
= 24539 1
+ 51 24514
+ 112 24541
+ 127 231
+ 51 128
= 24543 24544
+ 5 2750
= 24058 24546
all 24547
spec 34 112 3269
spec 24548 51 24549
spec 24545 24514 24550
+ 24527 24529
+ 112 24552
+ 24534 24538
+ 127 24554
= 24555 128
= 24554 1
+ 51 24513
+ 112 24558
spec 24545 24513 24550
+ 24526 24529
+ 112 24561
+ 24533 24538
+ 127 24563
= 24564 128
= 24563 1
+ 51 24512
+ 127 24567
spec 15288 24512 15294
+ 24525 24529
+ 127 24570
+ 24532 24538
+ 379 24572
= 24573 2750
= 24572 1
+ 51 24511
+ 127 24576
spec 15288 24511 15294
+ 24524 24529
+ 127 24579
+ 24531 24538
+ 379 24581
= 24582 2750
= 24581 1
+ 51 24510
+ 3343 24585
+ 3397 231
+ 3397 1
+ 51 24588
= 24587 24589
+ 12579 8
+ 12579 1
+ 5 24592
= 24591 24593
all 24594
spec 34 3343 3269
spec 24595 51 24596
spec 24590 24510 24597
+ 3343 24529
+ 3343 24599
+ 3397 24538
+ 3397 24601
= 24602 24588
spec 24590 24509 24597
refl 24600
law 24605
subst 24603 24599 24585 24604 24606
+ 24531 1
+ 3397 24588
= 24608 24609
+ 12579 5
+ 24611 1
= 24612 24591
all 24613
spec 23 3343 3269
spec 24614 3343 24615
spec 24610 24529 24616
subst 24584 24600 24586 24607 24617
subst 24584 24586 24576 24598 24618
refl 24580
law 24620
subst 24583 24579 24576 24619 24621
+ 24532 1
+ 379 24608
= 24623 24624
spec 15308 24524 15309
spec 24625 24529 24626
subst 24575 24580 24577 24622 24627
subst 24575 24577 24567 24578 24628
refl 24571
law 24630
subst 24574 24570 24567 24629 24631
+ 24533 1
+ 379 24623
= 24633 24634
spec 15308 24525 15309
spec 24635 24529 24636
subst 24566 24571 24568 24632 24637
subst 24566 24568 24558 24569 24638
refl 24562
law 24640
subst 24565 24561 24558 24639 24641
+ 24534 1
+ 127 24633
= 24643 24644
spec 24060 24526 24061
spec 24645 24529 24646
subst 24557 24562 24559 24642 24647
subst 24557 24559 24541 24560 24648
refl 24553
law 24650
subst 24556 24552 24541 24649 24651
+ 24535 1
+ 127 24643
= 24653 24654
spec 24060 24527 24061
spec 24655 24529 24656
subst 24540 24553 24542 24652 24657
subst 24540 24542 24516 24551 24658
+ 24528 24473
+ 24535 24520
= 24661 24653
= 24520 1
* 3588 3588
* 11592 11592
= 24665 1
+ 3588 24508
+ 11592 1
= 24668 11595
spec 11636 379 11637
spec 24669 24508 24670
* 379 3588
+ 21929 24672
* 527 11592
+ 21930 24674
= 24675 1
+ 3588 24672
+ 11592 24674
= 24678 24668
= 24674 1
+ 14725 24499
+ 14727 24504
+ 1 24504
= 24682 24683
refl 24681
law 24685
subst 24684 14725 379 14731 24686
spec 14737 379 14738
subst 24680 24681 24508 24687 24688
refl 24677
law 24690
subst 24679 24672 24508 24689 24691
+ 1 24674
= 24675 24693
refl 24673
law 24695
subst 24694 21929 3588 21953 24696
subst 24676 24677 24667 24692 24697
spec 12083 3588 12084
subst 24666 24673 24667 24698 24699
subst 24666 24667 24529 24671 24700
* 3588 578
* 11592 804
= 24703 12081
refl 24702
law 24705
subst 24704 578 3588 11752 24706
* 1 804
= 24520 24708
refl 24473
law 24710
subst 24709 578 3588 11752 24711
subst 24663 24702 24664 24707 24712
subst 24663 24664 24529 24701 24713
refl 24660
law 24715
subst 24662 24473 24529 24714 24716
+ 1 24520
= 24521 24718
= 24519 1
+ 5620 24526
spec 24086 24526 24087
+ 5620 24471
+ 24083 24518
= 24724 24084
= 24518 1
+ 379 379
+ 51 24727
+ 51 24728
* 24729 127
+ 527 527
+ 51 24731
+ 51 24732
* 24733 379
= 24734 1
* 24728 127
+ 922 24736
* 24732 379
+ 2995 24738
= 24739 1
+ 127 24736
+ 379 24738
= 24742 2750
= 24738 1
* 24727 127
+ 922 24745
* 24731 379
+ 2995 24747
= 24748 1
+ 127 24745
+ 379 24747
= 24751 2750
= 24747 1
+ 3593 3593
+ 13433 13433
= 24755 1
+ 3343 3593
+ 3397 13433
= 24758 24588
refl 24757
law 24760
subst 24759 3593 3343 13643 24761
+ 1 13433
= 24755 24763
refl 24754
law 24765
subst 24764 3593 3343 13643 24766
subst 24756 24757 24524 24762 24767
* 24731 1
+ 9596 9596
= 24769 24770
spec 11970 379 11971
spec 24771 127 24772
subst 24753 24754 24524 24768 24773
refl 24750
law 24775
subst 24752 24745 24524 24774 24776
+ 1 24747
= 24748 24778
spec 56 127 3269
refl 24746
law 24781
subst 24779 922 127 24780 24782
subst 24749 24750 24525 24777 24783
* 24732 1
+ 55 24769
= 24785 24786
spec 3617 24727 3618
spec 24787 127 24788
subst 24744 24746 24525 24784 24789
refl 24741
law 24791
subst 24743 24736 24525 24790 24792
+ 1 24738
= 24739 24794
refl 24737
law 24796
subst 24795 922 127 24780 24797
subst 24740 24741 24526 24793 24798
* 24733 1
+ 55 24785
= 24800 24801
spec 3617 24728 3618
spec 24802 127 24803
subst 24735 24737 24526 24799 24804
= 24518 3520
= 24517 1
* 3340 3588
* 3340 11592
= 24809 1
+ 3588 3588
+ 11592 11592
= 24812 1
+ 379 3588
+ 51 24814
+ 527 11592
+ 51 24816
= 24817 231
spec 11596 379 11602
refl 24815
law 24820
subst 24818 24814 24728 24819 24821
spec 24669 3588 24670
subst 24813 24815 24729 24822 24823
+ 21929 21929
+ 21930 21930
= 24826 1
+ 3588 21929
+ 11592 21930
= 24829 24668
refl 24828
law 24831
subst 24830 21929 3588 21953 24832
+ 1 21930
= 24826 24834
refl 24825
law 24836
subst 24835 21929 3588 21953 24837
subst 24827 24828 24811 24833 24838
spec 3745 3588 3746
subst 24810 24825 24811 24839 24840
subst 24810 24811 24729 24824 24841
* 3340 578
* 3340 804
= 24844 3743
refl 24843
law 24846
subst 24845 578 3588 11752 24847
= 24517 24708
refl 24470
law 24850
subst 24849 732 3340 3481 24851
subst 24807 24843 24808 24848 24852
subst 24807 24808 24729 24842 24853
refl 24471
law 24855
subst 24806 24470 24729 24854 24856
subst 24726 24730 24526 24805 24857
refl 24723
law 24859
subst 24725 24471 24526 24858 24860
+ 1 24518
= 24519 24862
refl 24472
law 24864
subst 24863 1124 5620 24112 24865
subst 24720 24723 24721 24861 24866
subst 24720 24721 24528 24722 24867
refl 24474
law 24869
subst 24719 24472 24528 24868 24870
subst 24523 24660 24530 24717 24871
subst 24523 24530 24516 24659 24872
subst 24522 24474 24516 24873 24870
+ 3343 24499
+ 3343 24875
+ 112 24876
+ 112 24877
+ 127 24727
+ 127 24879
+ 51 24880
+ 24878 24881
+ 3397 24504
+ 3397 24883
+ 127 24884
+ 127 24885
+ 379 24731
+ 379 24887
+ 51 24888
+ 24886 24889
= 24890 1
+ 24877 24881
+ 112 24892
+ 24885 24889
+ 127 24894
= 24895 128
= 24894 1
+ 24876 24881
+ 112 24898
+ 24884 24889
+ 127 24900
= 24901 128
= 24900 1
+ 127 24510
+ 127 24904
+ 51 24905
+ 3343 24906
+ 3397 24537
+ 379 24908
+ 379 24909
+ 51 24910
+ 3397 24911
= 24912 1
+ 3343 24905
+ 51 24914
+ 3397 24910
+ 51 24916
= 24917 231
= 24916 1
+ 3343 24904
+ 127 24920
+ 3397 24909
+ 379 24922
= 24923 2750
+ 3397 2750
+ 379 24588
= 24925 24926
spec 24595 127 24596
spec 24927 24510 24928
refl 24921
law 24930
subst 24924 24920 24512 24929 24931
spec 24927 24904 24928
subst 24919 24921 24513 24932 24933
refl 24915
law 24935
subst 24918 24914 24513 24934 24936
spec 24590 24905 24597
subst 24913 24915 24558 24937 24938
+ 24875 24881
+ 3343 24940
+ 24883 24889
+ 3397 24942
= 24943 24588
= 24942 1
+ 127 24509
+ 127 24946
+ 51 24947
+ 3343 24948
+ 379 24537
+ 379 24950
+ 51 24951
+ 3397 24952
= 24953 1
+ 3343 24947
+ 51 24955
+ 3397 24951
+ 51 24957
= 24958 231
= 24957 1
+ 3343 24946
+ 127 24961
+ 3397 24950
+ 379 24963
= 24964 2750
spec 24927 24509 24928
refl 24962
law 24967
subst 24965 24961 24904 24966 24968
spec 24927 24946 24928
subst 24960 24962 24905 24969 24970
refl 24956
law 24972
subst 24959 24955 24905 24971 24973
spec 24590 24947 24597
subst 24954 24956 24906 24974 24975
+ 24499 24881
+ 3343 24977
+ 24504 24889
+ 3397 24979
= 24980 24588
= 24979 1
+ 24499 24880
+ 51 24983
+ 24504 24888
+ 51 24985
= 24986 231
= 24985 1
+ 24499 24879
+ 127 24989
+ 24504 24887
+ 379 24991
= 24992 2750
= 24991 1
+ 24499 24727
+ 127 24995
+ 24504 24731
+ 379 24997
= 24998 2750
= 24997 1
+ 24499 379
+ 379 25001
+ 24504 527
+ 527 25003
= 25004 1712
+ 24504 1
= 25006 24683
spec 15 24499 3269
spec 25007 379 25008
refl 25002
law 25010
subst 25005 25001 24508 25009 25011
+ 24504 1712
+ 527 25006
= 25013 25014
* 534 534
+ 25016 8
+ 25016 1
+ 5 25018
= 25017 25019
all 25020
spec 34 24499 3269
spec 25021 379 25022
spec 25015 379 25023
subst 25000 25002 24509 25012 25024
refl 24996
law 25026
subst 24999 24995 24509 25025 25027
+ 24504 2750
+ 379 25006
= 25029 25030
spec 25021 127 25022
spec 25031 24727 25032
subst 24994 24996 24946 25028 25033
refl 24990
law 25035
subst 24993 24989 24946 25034 25036
spec 25031 24879 25032
subst 24988 24990 24947 25037 25038
refl 24984
law 25040
subst 24987 24983 24947 25039 25041
+ 24504 231
+ 51 25006
= 25043 25044
spec 25021 51 25022
spec 25045 24880 25046
subst 24982 24984 24948 25042 25047
refl 24978
law 25049
subst 24981 24977 24948 25048 25050
+ 24883 1
+ 3397 25006
= 25052 25053
spec 24614 24499 24615
spec 25054 24881 25055
subst 24945 24978 24949 25051 25056
subst 24945 24949 24906 24976 25057
refl 24941
law 25059
subst 24944 24940 24906 25058 25060
+ 24884 1
+ 3397 25052
= 25062 25063
spec 24614 24875 24615
spec 25064 24881 25065
subst 24903 24941 24907 25061 25066
subst 24903 24907 24558 24939 25067
refl 24899
law 25069
subst 24902 24898 24558 25068 25070
+ 24885 1
+ 127 25062
= 25072 25073
spec 24060 24876 24061
spec 25074 24881 25075
subst 24897 24899 24559 25071 25076
subst 24897 24559 24541 24560 25077
refl 24893
law 25079
subst 24896 24892 24541 25078 25080
+ 24886 1
+ 127 25072
= 25082 25083
spec 24060 24877 24061
spec 25084 24881 25085
subst 24891 24893 24542 25081 25086
subst 24891 24542 24516 24551 25087
+ 24878 24491
+ 24886 24494
= 25090 25082
= 24494 1
+ 24083 24728
+ 24727 24732
= 25094 1
+ 51 24879
+ 127 25096
spec 15288 24879 15294
+ 127 24728
+ 127 25099
+ 379 24732
+ 379 25101
= 25102 2750
spec 15288 24727 15294
refl 25100
law 25105
subst 25103 25099 25096 25104 25106
+ 24727 1
+ 379 2750
= 25108 25109
spec 15308 127 15309
spec 25110 24728 25111
subst 25095 25100 25097 25107 25112
subst 25095 25097 24881 25098 25113
+ 24083 19615
+ 24727 19664
= 25116 25108
= 19664 1
+ 24727 51
+ 24731 51
= 25120 1
+ 379 3629
+ 527 11604
= 25123 1712
refl 25122
law 25125
subst 25124 3629 3588 11737 25126
+ 24731 1
+ 527 1712
= 25128 25129
spec 11622 379 11623
spec 25130 51 25131
subst 25121 25122 24814 25127 25132
subst 25121 24814 24728 24819 25133
s 24727
= 1 25120
+ 24727 0
s 25137
+ 24731 0
s 25139
= 25140 193
add0 24727
law 25142
refl 25138
law 25144
subst 25141 25137 24727 25143 25145
addS 24727 0
law 25147
subst 25121 25138 25135 25146 25148
refl 25119
law 25150
subst 25136 25119 25135 25149 25151
= 19664 193
= 19663 1
* 3340 379
* 3340 527
= 25156 1
+ 2995 2995
+ 4826 4826
= 25159 1
+ 379 2995
+ 527 4826
= 25162 1712
refl 25161
law 25164
subst 25163 2995 379 21938 25165
= 25159 21942
refl 25158
law 25168
subst 25167 2995 379 21938 25169
subst 25160 25161 24727 25166 25170
spec 3745 379 3746
subst 25157 25158 24727 25171 25172
= 19663 9620
refl 19614
law 25175
subst 25174 732 3340 3481 25176
subst 25154 25155 24727 25173 25177
refl 19615
law 25179
subst 25153 19614 24727 25178 25180
subst 25118 25135 25119 25152 25181
subst 25118 25119 24728 25134 25182
refl 25115
law 25184
subst 25117 19615 24728 25183 25185
+ 1 19664
= 24494 25187
= 19614 1
= 25155 1
= 25158 1
= 25161 2750
refl 24095
law 25193
subst 25192 922 127 24780 25194
+ 1 2995
= 25158 25196
refl 24093
law 25198
subst 25197 922 127 24780 25199
subst 25191 24095 24083 25195 25200
spec 3745 127 3746
subst 25190 24093 24083 25201 25202
= 19614 3520
refl 3773
law 25205
subst 25204 732 3340 3481 25206
subst 25189 24091 24083 25203 25207
refl 24491
law 25209
subst 25188 3773 24083 25208 25210
subst 25092 25115 25093 25186 25211
subst 25092 25093 24881 25114 25212
refl 25089
law 25214
subst 25091 24491 24881 25213 25215
+ 1 24494
= 24506 25217
= 24505 1
+ 112 24524
+ 112 25220
+ 25221 24499
+ 127 24531
+ 127 25223
+ 25224 24504
= 25225 1
+ 25220 24499
+ 112 25227
+ 25223 24504
+ 127 25229
= 25230 128
= 25229 1
+ 24524 24499
+ 112 25233
+ 24531 24504
+ 127 25235
= 25236 128
spec 24610 24499 24616
refl 25234
law 25239
subst 25237 25233 24876 25238 25240
+ 25223 1
+ 127 24608
= 25242 25243
spec 24060 24524 24061
spec 25244 24499 25245
subst 25232 25234 24877 25241 25246
refl 25228
law 25248
subst 25231 25227 24877 25247 25249
+ 25224 1
+ 127 25242
= 25251 25252
spec 24060 25220 24061
spec 25253 24499 25254
subst 25226 25228 24878 25250 25255
= 24505 24683
= 24503 1
+ 5620 24524
spec 24086 24524 24087
+ 5620 24497
+ 24083 24502
= 25262 24084
= 24502 1
= 24502 3520
refl 24497
law 25266
subst 25265 19614 24727 25178 25267
subst 25264 24745 24524 24774 25268
refl 25261
law 25270
subst 25263 24497 24524 25269 25271
+ 1 24502
= 24503 25273
refl 24498
law 25275
subst 25274 1124 5620 24112 25276
subst 25258 25261 25259 25272 25277
subst 25258 25259 25221 25260 25278
refl 24500
law 25280
subst 25257 24498 25221 25279 25281
subst 25219 25222 24878 25256 25282
refl 24501
law 25284
subst 25218 24500 24878 25283 25285
subst 24507 25089 24882 25216 25286
subst 24507 24882 24516 25088 25287
subst 24507 24516 24474 24874 25288
= 25217 24506
= 1 24493
* 24434 705
s 25292
= 169 25293
imp 25294 89
all 25295
imp 25296 89
* 1 25293
+ 25298 17
= 972 25299
imp 25300 89
all 25301
imp 25302 89
imp 25303 89
imp 25297 25304
imp 25305 89
= 577 22548
imp 25307 89
all 25308
imp 25309 89
+ 22553 127
= 972 25311
imp 25312 89
all 25313
imp 25314 89
imp 25315 89
imp 25310 25316
imp 25317 89
= 1727 21683
imp 25319 89
all 25320
imp 25321 89
+ 21688 379
= 952 25323
imp 25324 89
all 25325
imp 25326 89
imp 25327 89
imp 25322 25328
imp 25329 89
= 5482 21737
imp 25331 89
all 25332
imp 25333 89
+ 21742 527
= 1764 25335
imp 25336 89
all 25337
imp 25338 89
imp 25339 89
imp 25334 25340
imp 25341 89
= 1727 22569
imp 25343 89
all 25344
imp 25345 89
+ 22574 379
= 961 25347
imp 25348 89
all 25349
imp 25350 89
imp 25351 89
imp 25346 25352
imp 25353 89
+ 22566 534
s 25355
* 25356 972
s 25357
= 7 25358
imp 25359 89
all 25360
imp 25361 89
* 1 25358
+ 25363 5
= 961 25364
imp 25365 89
all 25366
imp 25367 89
imp 25368 89
imp 25362 25369
imp 25370 89
+ 1121 527
= 25372 24505
imp 25371 25373
imp 25354 25374
imp 25342 25375
= 1705 21791
imp 25377 89
all 25378
imp 25379 89
+ 21796 534
= 1332 25381
imp 25382 89
all 25383
imp 25384 89
imp 25385 89
imp 25380 25386
imp 25387 89
+ 23111 705
s 25389
* 25390 961
s 25391
= 7 25392
imp 25393 89
all 25394
imp 25395 89
* 1 25392
+ 25397 5
= 952 25398
imp 25399 89
all 25400
imp 25401 89
imp 25402 89
imp 25396 25403
imp 25404 89
+ 1121 534
* 21344 527
+ 1123 25407
+ 25408 25016
= 25406 25409
imp 25405 25410
imp 23127 25411
imp 25388 25412
all 25413
+ 23186 972
s 25415
* 25416 952
s 25417
= 7 25418
imp 25419 89
all 25420
imp 25421 89
* 1 25418
+ 25423 5
= 1764 25424
imp 25425 89
all 25426
imp 25427 89
imp 25428 89
imp 25422 25429
imp 25430 89
+ 1121 705
* 1310 17
+ 1123 25433
* 705 705
+ 25434 25435
= 25432 25436
imp 25431 25437
imp 23202 25438
imp 23185 25439
all 25440
all 25441
+ 24433 1
= 25443 1764
imp 25444 89
all 25445
imp 25446 89
= 1712 1332
imp 25448 89
all 25449
imp 25450 89
= 5482 1332
imp 25452 89
all 25453
imp 25454 89
imp 8292 14347
imp 16819 25456
= 9708 17
imp 25458 89
all 25459
imp 25460 89
imp 108 16823
imp 25461 25462
all 25463
spec 125 379 3269
spec 25464 578 25465
spec 25457 1764 25466
mp 22628 25467 22676
mp 25455 25468 3269
mp 25451 3269 25469
+ 24434 1
= 25471 1764
imp 25472 89
all 25473
imp 25474 89
= 25443 24434
imp 25476 89
all 25477
imp 25478 89
+ 25355 1
= 25480 25356
imp 25481 89
all 25482
imp 25483 89
+ 25356 1
= 25485 5
imp 25486 89
all 25487
imp 25488 89
= 25480 5
imp 25490 89
all 25491
imp 25492 89
imp 25489 25493
imp 25484 25494
+ 25389 1
= 25496 17
imp 25497 89
all 25498
imp 25499 89
= 25496 5
imp 25501 89
all 25502
imp 25503 89
imp 108 25504
imp 25500 25505
all 25506
spec 125 24406 3269
spec 25507 24407 25508
spec 25495 952 25509
spec 102 24406 3269
mp 25479 25510 25511
+ 22545 804
+ 25513 1
= 25514 1764
imp 25515 89
all 25516
imp 25517 89
= 25471 25513
imp 25519 89
all 25520
imp 25521 89
+ 22566 1704
= 25485 25523
imp 25524 89
all 25525
imp 25526 89
+ 25523 1
= 25528 5
imp 25529 89
all 25530
imp 25531 89
imp 25532 25489
imp 25527 25533
+ 25390 1
= 25535 17
imp 25536 89
all 25537
imp 25538 89
= 25535 5
imp 25540 89
all 25541
imp 25542 89
imp 108 25543
imp 25539 25544
all 25545
+ 21609 578
spec 125 24407 3269
spec 25546 25547 25548
spec 25534 952 25549
= 24407 25547
= 24434 1
imp 25552 25489
spec 110 24407 3269
spec 25553 25547 25554
+ 379 4404
+ 51 25556
= 1 25513
= 25513 1
+ 4404 3588
+ 22128 11592
= 25561 1
+ 4404 379
+ 51 25563
+ 22128 527
+ 51 25565
= 25566 231
+ 1 22128
= 22771 25568
spec 15 4404 3269
spec 25569 379 25570
refl 25564
law 25572
subst 25567 25563 25556 25571 25573
+ 22128 231
+ 51 22771
= 25575 25576
* 705 1756
+ 25578 8
+ 25578 1
+ 5 25580
= 25579 25581
all 25582
spec 34 4404 3269
spec 25583 51 25584
spec 25577 379 25585
subst 25562 25564 25557 25574 25586
+ 4404 578
+ 22128 804
= 25589 22771
refl 25588
law 25591
subst 25590 578 3588 11752 25592
= 25513 11756
* 1 1332
= 22174 25595
spec 66 1764 3269
spec 25596 527 25597
refl 25547
law 25599
subst 25594 21609 4404 25598 25600
subst 25559 25588 25560 25593 25601
subst 25559 25560 25557 25587 25602
subst 25558 25547 25557 25603 25600
+ 25556 51
+ 527 22128
+ 25606 51
= 25607 1
+ 51 4404
+ 379 25609
spec 11596 4404 11602
+ 4404 51
+ 379 25612
+ 22128 51
+ 527 25614
= 25615 1712
spec 25569 51 25570
refl 25613
law 25618
subst 25616 25612 25609 25617 25619
+ 25606 1
+ 527 22771
= 25621 25622
spec 11622 4404 11623
spec 25623 51 25624
subst 25608 25613 25610 25620 25625
subst 25608 25610 25557 25611 25626
s 25556
= 1 25607
+ 25556 0
s 25630
+ 25606 0
s 25632
= 25633 193
add0 25556
law 25635
refl 25631
law 25637
subst 25634 25630 25556 25636 25638
addS 25556 0
law 25640
subst 25608 25631 25628 25639 25641
refl 25605
law 25643
subst 25629 25605 25628 25642 25644
= 24434 193
= 24433 1
= 24433 11677
refl 24406
law 25649
subst 25648 21609 4404 25598 25650
subst 25647 25563 25556 25571 25651
refl 24407
law 25653
subst 25646 24406 25556 25652 25654
subst 25552 25628 25605 25645 25655
subst 25552 25605 25557 25627 25656
subst 25552 25557 25547 25604 25657
mp 25551 25555 25658
mp 25522 25550 25659
mp 25518 25660 3269
mp 25475 25512 25661
mp 25447 25470 25662
spec 25442 127 25663
spec 25414 112 25664
spec 25376 5 25665
mp 25330 25666 3269
mp 25318 25667 3269
mp 25306 25668 3269
refl 24490
law 25670
subst 25291 24490 24500 25669 25671
subst 25290 24500 24490 25672 25285
subst 24496 24501 24474 25289 25673
+ 379 24727
+ 127 25675
+ 127 25676
+ 5 25677
+ 5 25678
+ 51 25679
= 1 24495
+ 5 379
+ 5 25682
+ 25683 24881
+ 17 527
+ 17 25685
+ 25686 24889
= 25687 1
+ 51 25678
+ 5 25689
+ 17 231
+ 51 25
= 25691 25692
spec 22722 51 22723
spec 25693 25678 25694
+ 25682 24881
+ 5 25696
+ 25685 24889
+ 17 25698
= 25699 25
= 25698 1
+ 51 25677
+ 5 25702
spec 25693 25677 25694
+ 379 24881
+ 5 25705
+ 527 24889
+ 17 25707
= 25708 25
= 25707 1
+ 379 24880
+ 51 25711
+ 527 24888
+ 51 25713
= 25714 231
= 25713 1
+ 379 24879
+ 127 25717
+ 527 24887
+ 379 25719
= 25720 2750
+ 527 2750
+ 379 1712
= 25722 25723
spec 11600 127 11601
spec 25724 24727 25725
refl 25718
law 25727
subst 25721 25717 25676 25726 25728
spec 25724 24879 25725
subst 25716 25718 25677 25729 25730
refl 25712
law 25732
subst 25715 25711 25677 25731 25733
spec 11596 24880 11602
subst 25710 25712 25702 25734 25735
refl 25706
law 25737
subst 25709 25705 25702 25736 25738
+ 25685 1
+ 17 1712
= 25740 25741
spec 4104 379 4105
spec 25742 24881 25743
subst 25701 25706 25703 25739 25744
subst 25701 25703 25689 25704 25745
refl 25697
law 25747
subst 25700 25696 25689 25746 25748
+ 25686 1
+ 17 25740
= 25750 25751
spec 4104 25682 4105
spec 25752 24881 25753
subst 25688 25697 25690 25749 25754
subst 25688 25690 25680 25695 25755
+ 25683 24491
+ 25686 24494
= 25758 25750
refl 25757
law 25760
subst 25759 24491 24881 25213 25761
= 24495 25217
= 24493 1
+ 4096 379
spec 4101 379 4106
= 24493 11677
subst 25767 1123 4096 4136 25671
subst 25764 25765 25683 25766 25768
refl 24492
law 25770
subst 25763 24490 25683 25769 25771
subst 24496 25757 25684 25762 25772
subst 24496 25684 25680 25756 25773
subst 25681 24492 25680 25774 25771
+ 5 24880
+ 5 25776
+ 25777 3588
+ 17 24888
+ 17 25779
+ 25780 11592
= 25781 1
+ 25776 3588
+ 5 25783
+ 25779 11592
+ 17 25785
= 25786 25
= 25785 1
+ 24880 3588
+ 5 25789
+ 24888 11592
+ 17 25791
= 25792 25
= 25791 1
+ 51 25676
+ 127 25795
spec 15288 25676 15294
+ 24879 3588
+ 127 25798
+ 24887 11592
+ 379 25800
= 25801 2750
= 25800 1
+ 51 25675
+ 127 25804
spec 15288 25675 15294
+ 24727 3588
+ 127 25807
+ 24731 11592
+ 379 25809
= 25810 2750
= 25809 1
+ 379 24728
spec 11596 24727 11602
+ 379 24814
+ 527 24816
= 25816 1712
refl 25815
law 25818
subst 25817 24814 24728 24819 25819
spec 25130 3588 25131
subst 25812 25815 25813 25820 25821
subst 25812 25813 25804 25814 25822
refl 25808
law 25824
subst 25811 25807 25804 25823 25825
+ 24887 1
+ 379 25128
= 25827 25828
spec 15308 24727 15309
spec 25829 3588 25830
subst 25803 25808 25805 25826 25831
subst 25803 25805 25795 25806 25832
refl 25799
law 25834
subst 25802 25798 25795 25833 25835
+ 24888 1
+ 379 25827
= 25837 25838
spec 15308 24879 15309
spec 25839 3588 25840
subst 25794 25799 25796 25836 25841
subst 25794 25796 25702 25797 25842
refl 25790
law 25844
subst 25793 25789 25702 25843 25845
+ 25779 1
+ 17 25837
= 25847 25848
spec 4104 24880 4105
spec 25849 3588 25850
subst 25788 25790 25703 25846 25851
subst 25788 25703 25689 25704 25852
refl 25784
law 25854
subst 25787 25783 25689 25853 25855
+ 25780 1
+ 17 25847
= 25857 25858
spec 4104 25776 4105
spec 25859 3588 25860
subst 25782 25784 25690 25856 25861
subst 25782 25690 25680 25695 25862
+ 25777 578
+ 25780 804
= 25865 25857
refl 25864
law 25867
subst 25866 578 3588 11752 25868
= 24488 11756
= 24487 1
* 3340 24483
* 3340 24486
= 25873 1
+ 24483 24483
+ 24486 24486
= 25876 1
+ 13768 24483
+ 5 25878
+ 11576 24486
+ 17 25880
= 25881 25
= 25880 1
+ 5 24879
+ 127 25884
+ 379 25
+ 17 2750
= 25886 25887
spec 15292 5 15293
spec 25888 24879 25889
+ 379 24483
+ 127 25891
+ 527 24486
+ 379 25893
= 25894 2750
= 25893 1
+ 379 13768
+ 5 25897
+ 527 11576
+ 17 25899
= 25900 25
spec 25724 379 25725
refl 25898
law 25903
subst 25901 25897 24879 25902 25904
+ 527 25
= 25906 25741
spec 11600 5 11601
spec 25907 13768 25908
subst 25896 25898 25884 25905 25909
refl 25892
law 25911
subst 25895 25891 25884 25910 25912
+ 11576 1
= 25914 25723
spec 15308 379 15309
spec 25915 24483 25916
subst 25883 25892 25885 25913 25917
subst 25883 25885 25776 25890 25918
refl 25879
law 25920
subst 25882 25878 25776 25919 25921
+ 24486 1
+ 17 25914
= 25923 25924
spec 4104 13768 4105
spec 25925 24483 25926
subst 25877 25879 25777 25922 25927
* 51 24483
+ 25929 25929
* 51 24486
+ 25931 25931
= 25932 1
+ 24483 25929
+ 24486 25931
= 25935 25923
= 25931 1
* 51 13768
+ 734 25938
* 51 11576
+ 937 25940
= 25941 1
+ 5 25938
+ 17 25940
= 25944 25
= 25940 1
+ 922 2995
+ 2995 4826
= 25948 1
+ 127 2995
+ 379 4826
= 25951 2750
refl 25950
law 25953
subst 25952 2995 379 21938 25954
= 25948 21942
refl 25947
law 25957
subst 25956 922 127 24780 25958
subst 25949 25950 13768 25955 25959
* 51 2750
+ 2995 55
= 25961 25962
spec 3729 127 3730
spec 25963 379 25964
subst 25946 25947 13768 25960 25965
refl 25943
law 25967
subst 25945 25938 13768 25966 25968
+ 1 25940
= 25941 25970
refl 25939
law 25972
subst 25971 734 5 4120 25973
subst 25942 25943 24483 25969 25974
* 51 25
+ 937 55
= 25976 25977
spec 3729 5 3730
spec 25978 13768 25979
subst 25937 25939 24483 25975 25980
refl 25934
law 25982
subst 25936 25929 24483 25981 25983
+ 1 25931
= 25932 25985
refl 25930
law 25987
subst 25986 25929 24483 25981 25988
subst 25933 25934 25875 25984 25989
spec 3745 24483 3746
subst 25874 25930 25875 25990 25991
subst 25874 25875 25777 25928 25992
* 1 24486
= 24487 25994
refl 24484
law 25996
subst 25995 732 3340 3481 25997
subst 25871 25872 25777 25993 25998
refl 24485
law 26000
subst 25870 24484 25777 25999 26001
subst 24489 25864 25778 25869 26002
subst 24489 25778 25680 25863 26003
subst 24489 25680 24492 25775 26004
subst 24489 24492 24474 25674 26005
* 732 25
+ 26007 804
= 26008 24488
= 1705 1756
imp 26010 89
all 26011
imp 26012 89
= 25485 1332
imp 26014 89
all 26015
imp 26016 89
* 25356 952
s 26018
= 7 26019
imp 26020 89
all 26021
imp 26022 89
* 1 26019
+ 26024 5
= 1764 26025
imp 26026 89
all 26027
imp 26028 89
imp 26029 89
imp 26023 26030
imp 26031 89
= 1 11576
imp 26032 26033
imp 25342 26034
imp 26017 26035
imp 26013 26036
= 7149 1719
imp 26038 89
all 26039
imp 26040 89
= 25535 1756
imp 26042 89
all 26043
imp 26044 89
= 169 21791
imp 26046 89
all 26047
imp 26048 89
+ 21796 17
= 1332 26050
imp 26051 89
all 26052
imp 26053 89
imp 26054 89
imp 26049 26055
imp 26056 89
* 25390 1764
s 26058
= 7 26059
imp 26060 89
all 26061
imp 26062 89
* 1 26059
+ 26064 5
= 1332 26065
imp 26066 89
all 26067
imp 26068 89
imp 26069 89
imp 26063 26070
imp 26071 89
+ 5 534
= 1 26073
imp 26072 26074
imp 26057 26075
imp 26045 26076
imp 26041 26077
all 26078
+ 23186 112
s 26080
+ 26081 1
= 26082 1719
imp 26083 89
all 26084
imp 26085 89
= 169 23172
imp 26087 89
all 26088
imp 26089 89
+ 23177 17
= 1756 26091
imp 26092 89
all 26093
imp 26094 89
imp 26095 89
imp 26090 26096
imp 26097 89
* 26081 1332
s 26099
= 7 26100
imp 26101 89
all 26102
imp 26103 89
* 1 26100
+ 26105 5
= 1756 26106
imp 26107 89
all 26108
imp 26109 89
imp 26110 89
imp 26104 26111
imp 26112 89
imp 26113 998
imp 26098 26114
imp 26086 26115
imp 4881 26116
all 26117
all 26118
spec 5087 527 3269
spec 26119 379 26120
spec 26079 127 26121
spec 26037 1 26122
mp 25455 26123 3269
mp 25475 26124 25661
mp 25330 26125 3269
mp 24449 26126 3269
subst 9012 1 13768 26127 9065
subst 26009 13768 1 26128 26001
subst 24482 24485 24474 26006 26129
+ 1121 804
= 26131 24481
s 24434
* 26133 705
s 26134
= 680 26135
imp 26136 89
all 26137
imp 26138 89
* 1 26135
+ 26140 112
= 972 26141
imp 26142 89
all 26143
imp 26144 89
imp 26145 89
imp 26139 26146
imp 26147 89
= 169 26019
imp 26149 89
all 26150
imp 26151 89
+ 26024 17
= 1764 26153
imp 26154 89
all 26155
imp 26156 89
imp 26157 89
imp 26152 26158
imp 26159 89
= 680 25358
imp 26161 89
all 26162
imp 26163 89
+ 25363 112
= 961 26165
imp 26166 89
all 26167
imp 26168 89
imp 26169 89
imp 26164 26170
imp 26171 89
s 25356
* 26173 972
s 26174
= 7 26175
imp 26176 89
all 26177
imp 26178 89
* 1 26175
+ 26180 5
= 961 26181
imp 26182 89
all 26183
imp 26184 89
imp 26185 89
imp 26179 26186
imp 26187 89
imp 26188 8744
imp 26172 26189
imp 26160 26190
imp 26017 26191
= 680 26059
imp 26193 89
all 26194
imp 26195 89
+ 26064 112
= 1332 26197
imp 26198 89
all 26199
imp 26200 89
imp 26201 89
imp 26196 26202
imp 26203 89
= 169 25392
imp 26205 89
all 26206
imp 26207 89
+ 25397 17
= 952 26209
imp 26210 89
all 26211
imp 26212 89
imp 26213 89
imp 26208 26214
imp 26215 89
s 25390
* 26217 961
s 26218
= 7 26219
imp 26220 89
all 26221
imp 26222 89
* 1 26219
+ 26224 5
= 952 26225
imp 26226 89
all 26227
imp 26228 89
imp 26229 89
imp 26223 26230
imp 26231 89
imp 26232 998
imp 26216 26233
imp 26204 26234
imp 26045 26235
all 26236
+ 25416 1
= 26238 1719
imp 26239 89
all 26240
imp 26241 89
* 25416 1332
s 26243
= 680 26244
imp 26245 89
all 26246
imp 26247 89
* 1 26244
+ 26249 112
= 1756 26250
imp 26251 89
all 26252
imp 26253 89
imp 26254 89
imp 26248 26255
imp 26256 89
= 169 25418
imp 26258 89
all 26259
imp 26260 89
+ 25423 17
= 1764 26262
imp 26263 89
all 26264
imp 26265 89
imp 26266 89
imp 26261 26267
imp 26268 89
s 25416
* 26270 952
s 26271
= 7 26272
imp 26273 89
all 26274
imp 26275 89
* 1 26272
+ 26277 5
= 1764 26278
imp 26279 89
all 26280
imp 26281 89
imp 26282 89
imp 26276 26283
imp 26284 89
imp 26285 998
imp 26269 26286
imp 26257 26287
imp 26242 26288
all 26289
all 26290
spec 23250 24406 3269
spec 26291 1 26292
spec 26237 5 26293
spec 26192 17 26294
mp 25475 26295 25661
mp 24449 26296 3269
mp 25306 26297 3269
* 6 972
s 26299
= 577 26300
imp 26301 89
all 26302
imp 26303 89
* 1 26300
+ 26305 127
= 961 26306
imp 26307 89
all 26308
imp 26309 89
imp 26310 89
imp 26304 26311
imp 26312 89
= 1 24434
subst 26314 24407 25557 25657 25654
subst 25559 25557 24407 26315 25603
subst 26313 25547 24407 26316 3269
mp 26148 26298 26317
subst 5792 17 8 26318 5794
refl 24479
law 26320
subst 26132 8 17 26319 26321
subst 24477 24479 24474 26130 26322
mp 24475 3269 26323
intro 26324
gen 26325
mp 24451 24468 26326
intro 26327
dne 26328
mp 24432 3269 26329
intro 26330
gen 26331
mp 24424 24425 26332
intro 26333
dne 26334
intro 26335
intro 26336
intro 26337
gen 26338
gen 26339
gen 26340
intro 26341
intro 26342
intro 26343
gen 26344
mp 24220 24405 26345
intro 26346
intro 26347
intro 26348
intro 26349
intro 26350
gen 26351
gen 26352
gen 26353
gen 26354
gen 26355
gen 26356
gen 26357
mp 1150 24176 26358
intro 26359
imp 1796 18344
all 26361
all 26362
imp 26363 1815
imp 26364 89
imp 26365 89
imp 748 26366
imp 26367 89
imp 26368 89
all 26369
imp 26370 89
imp 26371 89
all 26372
imp 26373 89
= 17 3522
imp 26375 89
imp 26374 26376
imp 26377 89
imp 26378 89
all 26379
imp 26380 89
imp 2484 18397
all 26382
all 26383
imp 26384 7016
imp 26385 89
imp 26386 89
imp 748 26387
imp 26388 89
imp 26389 89
all 26390
imp 26391 89
imp 26392 89
all 26393
imp 26394 89
= 112 3520
imp 26396 89
imp 26395 26397
imp 26398 89
imp 26399 89
all 26400
imp 26401 89
imp 1897 18442
all 26403
all 26404
imp 26405 5522
imp 26406 89
imp 26407 89
imp 748 26408
imp 26409 89
imp 26410 89
all 26411
imp 26412 89
imp 26413 89
all 26414
imp 26415 89
= 127 9620
imp 26417 89
imp 26416 26418
imp 26419 89
imp 26420 89
all 26421
imp 26422 89
spec 26421 1 3269
= 527 18336
imp 26425 89
all 26426
imp 26427 89
imp 26428 89
imp 18335 26429
imp 26430 89
imp 16693 26431
imp 1796 26432
all 26433
all 26434
imp 26435 16717
imp 26436 89
imp 26437 89
imp 16686 26438
imp 26439 89
imp 26440 89
all 26441
imp 26442 89
spec 26393 17 3269
= 862 16740
imp 26445 89
all 26446
imp 26447 89
+ 16745 860
= 379 26449
imp 26450 89
all 26451
imp 26452 89
imp 26453 89
imp 26448 26454
imp 26455 89
imp 1386 26456
imp 859 26457
all 26458
all 26459
imp 26460 16656
imp 26461 89
imp 26462 89
imp 16738 26463
imp 26464 89
spec 26441 5 3269
= 18331 16780
imp 26467 89
all 26468
imp 26469 89
+ 16785 18329
= 527 26471
imp 26472 89
all 26473
imp 26474 89
imp 26475 89
imp 26470 26476
imp 26477 89
imp 16777 26478
imp 7852 26479
= 18384 16797
imp 26481 89
all 26482
imp 26483 89
+ 16802 18382
= 534 26485
imp 26486 89
all 26487
imp 26488 89
imp 26489 89
imp 26484 26490
imp 26491 89
imp 543 26492
imp 4495 26493
all 26494
spec 26495 5 3269
spec 26480 1 26496
mp 16302 26497 16830
mp 1386 26498 3269
intro 26499
intro 26500
gen 26501
gen 26502
mp 26460 3269 26503
mp 16655 26504 3269
intro 26505
mp 26462 16764 26506
intro 26507
mp 26465 26466 26508
intro 26509
mp 26443 26444 26510
intro 26511
mp 26395 3269 26512
= 755 16849
imp 26514 89
all 26515
imp 26516 89
+ 16854 753
= 112 26518
imp 26519 89
all 26520
imp 26521 89
imp 26522 89
imp 26517 26523
imp 26524 89
spec 16903 3520 16972
mp 16874 26526 3269
= 811 16876
imp 26528 89
all 26529
imp 26530 89
+ 16881 809
= 127 26532
imp 26533 89
all 26534
imp 26535 89
imp 26536 89
imp 26531 26537
imp 26538 89
imp 16996 26539
imp 16982 26540
imp 16302 26457
all 26542
spec 26543 127 3269
spec 26541 1 26544
mp 16978 26545 17016
mp 16655 26546 3269
mp 26525 26527 26547
mp 26396 26513 26548
intro 26549
mp 26399 26424 26550
intro 26551
mp 26423 3269 26552
intro 26553
gen 26554
mp 16657 16671 26555
intro 26556
dne 26557
intro 26558
mp 845 3269 17033
intro 26560
dne 26561
mp 843 26559 26562
intro 26563
mp 827 3269 3269
intro 26565
intro 26566
mp 845 3269 26567
intro 26568
dne 26569
mp 827 26564 26570
intro 26571
mp 846 3269 3269
intro 26573
intro 26574
mp 848 3269 26575
intro 26576
dne 26577
mp 846 26572 26578
intro 26579
mp 848 3269 17057
intro 26581
dne 26582
mp 748 26580 26583
intro 26584
mp 849 26585 3269
mp 26402 3269 26586
intro 26587
gen 26588
mp 851 3269 26589
intro 26590
dne 26591
mp 26381 3269 26592
intro 26593
gen 26594
mp 854 3269 26595
intro 26596
dne 26597
intro 26598
gen 26599
gen 26600
gen 26601
mp 917 26360 26602
intro 26603
mp 789 3269 17165
intro 26605
dne 26606
mp 787 17162 26607
intro 26608
mp 775 3269 3269
intro 26610
intro 26611
mp 789 3269 26612
intro 26613
dne 26614
mp 775 26609 26615
intro 26616
mp 790 3269 3269
intro 26618
intro 26619
mp 792 3269 26620
intro 26621
dne 26622
mp 790 26617 26623
intro 26624
mp 792 3269 17057
intro 26626
dne 26627
mp 748 26625 26628
intro 26629
mp 793 26630 3269
mp 17082 3269 26631
intro 26632
gen 26633
mp 795 3269 26634
intro 26635
dne 26636
mp 17081 3269 26637
intro 26638
gen 26639
mp 798 3269 26640
intro 26641
dne 26642
intro 26643
gen 26644
gen 26645
mp 803 26604 26646
intro 26647
imp 378 283
imp 244 26649
all 26650
+ 379 17
+ 26652 1
= 26653 5
imp 26654 89
all 26655
imp 26656 89
imp 26657 89
imp 26651 26658
imp 26659 89
imp 26660 89
imp 244 26661
imp 26662 89
imp 26663 89
all 26664
+ 1991 1
= 26666 5
imp 26667 89
all 26668
imp 26669 89
imp 26670 89
imp 286 26671
imp 26672 89
imp 26673 89
imp 244 26674
imp 26675 89
imp 26676 89
all 26677
imp 26678 89
spec 296 113 3269
spec 26679 5 26680
imp 1486 340
imp 859 26682
all 26683
all 26684
imp 26685 89
imp 1363 26686
imp 26687 89
imp 26688 89
all 26689
imp 26690 89
imp 26691 89
all 26692
imp 26693 89
imp 714 665
imp 698 26695
all 26696
all 26697
imp 26698 89
all 26699
imp 8363 283
imp 244 26701
all 26702
= 1712 5
imp 26704 89
all 26705
imp 26706 89
imp 1486 665
imp 859 26708
all 26709
all 26710
imp 26711 89
all 26712
imp 26713 89
imp 26707 26714
imp 26703 26715
imp 244 26716
imp 4714 665
imp 526 26718
all 26719
all 26720
imp 26721 89
all 26722
imp 26723 89
imp 14347 26724
imp 286 26725
imp 244 26726
all 26727
= 952 536
imp 26729 89
all 26730
imp 26731 89
imp 26732 89
imp 533 26733
imp 26734 89
imp 26735 665
imp 526 26736
all 26737
all 26738
imp 26739 89
all 26740
imp 26741 89
imp 16823 26742
imp 286 26743
imp 244 26744
all 26745
all 26746
spec 678 127 3269
spec 26747 112 26748
spec 26728 17 26749
spec 26717 1 26750
mp 244 26751 3269
mp 26651 26752 3269
= 2750 26652
imp 26754 89
all 26755
imp 26756 89
= 1712 1991
imp 26758 89
all 26759
imp 26760 89
imp 26670 26707
imp 26761 26762
= 6277 17
imp 26764 89
all 26765
imp 26766 89
imp 108 14347
imp 26767 26768
all 26769
spec 125 127 3269
spec 26770 5624 26771
spec 26763 1 26772
= 5624 5624
spec 26755 5 3269
refl 5624
law 26776
mp 26774 26775 26777
intro 26778
mp 26757 26773 26779
mp 26657 26780 3269
mp 8286 26753 26781
imp 4714 340
imp 1796 26783
all 26784
all 26785
imp 26786 89
imp 3144 26787
imp 26788 89
imp 26789 89
all 26790
imp 26791 89
imp 26792 89
all 26793
imp 26794 89
= 577 17226
imp 26796 89
all 26797
imp 26798 89
* 1 17226
+ 26800 127
= 5 26801
imp 26802 89
all 26803
imp 26804 89
imp 26805 89
imp 26799 26806
imp 26807 89
= 127 17327
imp 26809 89
all 26810
imp 26811 89
imp 26812 89
imp 17325 26813
imp 26814 89
= 112 17327
imp 26816 89
all 26817
imp 26818 89
imp 26819 89
imp 17325 26820
imp 26821 89
imp 26815 26822
imp 859 26823
all 26824
all 26825
imp 26826 89
imp 26808 26827
imp 26828 89
imp 26829 89
all 26830
imp 8363 431
imp 244 26832
all 26833
imp 7303 512
imp 244 26835
all 26836
s 14528
= 169 26838
imp 26839 89
all 26840
imp 26841 89
* 1 26838
+ 26843 17
= 5 26844
imp 26845 89
all 26846
imp 26847 89
imp 26848 89
imp 26842 26849
imp 26850 89
= 379 536
imp 26852 89
all 26853
imp 26854 89
imp 26855 89
imp 533 26856
imp 26857 89
imp 26858 550
imp 1796 26859
all 26860
all 26861
imp 26862 89
imp 26851 26863
imp 26864 89
imp 26865 89
all 26866
imp 26867 89
imp 279 26868
imp 26837 26869
imp 508 26870
imp 279 383
imp 244 26872
all 26873
= 5 16938
imp 26875 89
all 26876
imp 26877 89
imp 26878 89
imp 16937 26879
imp 26880 89
= 527 707
imp 26882 89
all 26883
imp 26884 89
imp 26885 89
imp 704 26886
imp 26887 89
= 112 707
imp 26889 89
all 26890
imp 26891 89
imp 26892 89
imp 704 26893
imp 26894 89
imp 26888 26895
imp 526 26896
all 26897
all 26898
imp 26899 89
imp 26881 26900
imp 26901 89
imp 26902 89
all 26903
imp 26904 89
imp 378 26905
imp 26874 26906
imp 374 26907
all 26908
spec 566 1 3269
spec 565 5 26910
spec 26909 112 26911
spec 26871 17 26912
mp 240 26913 3269
mp 26834 26914 3269
= 26666 17
imp 26916 89
all 26917
imp 26918 89
= 113 1991
imp 26920 89
all 26921
imp 26922 89
= 128 7953
imp 26924 89
all 26925
imp 26926 89
+ 7953 1
= 26928 5
imp 26929 89
all 26930
imp 26931 89
imp 26932 650
imp 26927 26933
imp 108 8286
imp 6309 26935
all 26936
spec 125 17 3269
spec 26937 26652 26938
spec 26934 5 26939
+ 17 379
= 26941 26652
spec 26921 379 3269
spec 5835 379 5836
mp 26942 26943 26944
intro 26945
mp 26923 26940 26946
mp 26919 26947 3269
mp 117 26915 26948
imp 17674 340
imp 2484 26950
all 26951
all 26952
imp 26953 89
imp 5494 26954
imp 26955 89
imp 26956 89
all 26957
imp 26958 89
imp 26959 89
all 26960
imp 26961 89
spec 26960 1 3269
imp 1486 26822
imp 859 26964
all 26965
all 26966
imp 26967 89
imp 26808 26968
imp 26969 89
spec 26790 17 3269
mp 26808 3269 3269
= 379 17598
imp 26973 89
all 26974
imp 26975 89
imp 26976 89
imp 17596 26977
imp 26978 89
= 127 17598
imp 26980 89
all 26981
imp 26982 89
imp 26983 89
imp 17596 26984
imp 26985 89
imp 26979 26986
imp 8053 26987
= 379 707
imp 26989 89
all 26990
imp 26991 89
imp 26992 89
imp 704 26993
imp 26994 89
imp 26888 26995
imp 2484 26996
all 26997
spec 26998 5 3269
spec 26988 1 26999
mp 859 27000 3269
= 7 20751
imp 27002 89
all 27003
imp 27004 89
+ 20756 5
= 961 27006
imp 27007 89
all 27008
imp 27009 89
imp 27010 89
imp 27005 27011
imp 27012 89
imp 27013 26979
imp 8053 27014
imp 17674 26888
imp 2484 27016
all 27017
spec 27018 5 3269
spec 27015 1 27019
mp 859 27020 3269
mp 1486 27021 3269
mp 26815 27001 27022
intro 27023
intro 27024
gen 27025
gen 27026
mp 26967 26972 27027
intro 27028
mp 26970 26971 27029
intro 27030
mp 26792 26963 27031
intro 27032
intro 27033
mp 26826 3269 3269
intro 27035
intro 27036
mp 26828 3269 27037
intro 27038
dne 27039
mp 26826 27034 27040
intro 27041
intro 26972
intro 27043
mp 26828 3269 27044
intro 27045
dne 27046
mp 26808 27042 27047
intro 27048
mp 26829 27049 3269
mp 26962 3269 27050
intro 27051
gen 27052
mp 26831 26949 27053
intro 27054
dne 27055
mp 26795 3269 27056
intro 27057
gen 27058
mp 26700 26782 27059
intro 27060
dne 27061
intro 27062
mp 26657 3269 3269
intro 27064
intro 27065
mp 26659 3269 27066
intro 27067
dne 27068
mp 26657 27063 27069
intro 27070
mp 26651 3269 3269
intro 27072
intro 27073
mp 26659 3269 27074
intro 27075
dne 27076
mp 26651 27071 27077
intro 27078
mp 26660 3269 3269
intro 27080
intro 27081
mp 26662 3269 27082
intro 27083
dne 27084
mp 26660 27079 27085
intro 27086
mp 244 3269 3269
intro 27088
intro 27089
mp 26662 3269 27090
intro 27091
dne 27092
mp 244 27087 27093
intro 27094
mp 26663 27095 3269
mp 26694 3269 27096
intro 27097
gen 27098
mp 26665 26681 27099
intro 27100
dne 27101
gen 27102
gen 27103
gen 27104
gen 27105
mp 731 26648 27106
intro 27107
= 169 127
imp 27109 89
all 27110
imp 27111 89
imp 714 26822
imp 27112 27113
all 27114
all 27115
imp 27116 89
all 27117
imp 27118 89
imp 279 27119
all 27120
spec 27120 5 3269
mp 9262 27122 20328
intro 27123
= 169 576
imp 27125 89
all 27126
imp 27127 89
imp 27128 27113
all 27129
all 27130
imp 27131 89
all 27132
imp 27133 89
imp 438 27134
imp 27120 27135
all 27136
imp 752 666
all 27138
all 27139
imp 27140 89
all 27141
imp 27142 89
imp 6707 27143
ind 27120
= 0 333
imp 27146 89
all 27147
imp 27148 89
imp 27149 89
imp 322 27150
imp 27151 89
imp 17334 27152
imp 752 27153
all 27154
all 27155
spec 27141 0 3269
mp 27156 27157 18276
intro 27158
intro 27159
mp 27144 27145 27160
mp 279 3269 3269
= 169 578
imp 27163 89
all 27164
imp 27165 89
imp 1486 550
imp 27166 27167
all 27168
all 27169
imp 27170 89
all 27171
imp 27172 89
imp 17605 89
all 27174
spec 19850 5 19863
imp 4714 26895
imp 808 27177
all 27178
all 27179
imp 27180 89
all 27181
imp 27182 89
= 5 1255
imp 27184 89
all 27185
imp 27186 89
imp 27187 89
imp 1253 27188
imp 27189 89
imp 26995 26895
imp 698 27191
all 27192
all 27193
imp 27194 89
imp 27190 27195
imp 27196 89
imp 27197 89
all 27198
= 59 527
imp 27200 89
all 27201
imp 27202 89
imp 8363 27203
imp 244 27204
all 27205
* 578 527
s 27207
= 169 27208
imp 27209 89
all 27210
imp 27211 89
* 1 27208
+ 27213 17
= 5 27214
imp 27215 89
all 27216
imp 27217 89
imp 27218 89
imp 27212 27219
imp 27220 89
= 527 1479
imp 27222 89
all 27223
imp 27224 89
imp 27225 89
imp 1477 27226
imp 27227 89
= 112 1479
imp 27229 89
all 27230
imp 27231 89
imp 27232 89
imp 1477 27233
imp 27234 89
imp 27228 27235
imp 859 27236
all 27237
all 27238
imp 27239 89
imp 27221 27240
imp 27241 89
imp 27242 89
all 27243
imp 27244 89
imp 8363 27245
imp 27206 27246
imp 6049 27247
= 59 534
imp 27249 89
all 27250
imp 27251 89
imp 279 27252
imp 244 27253
all 27254
= 5 18711
imp 27256 89
all 27257
imp 27258 89
imp 27259 89
imp 18710 27260
imp 27261 89
= 534 4707
imp 27263 89
all 27264
imp 27265 89
imp 27266 89
imp 4705 27267
imp 27268 89
= 112 4707
imp 27270 89
all 27271
imp 27272 89
imp 27273 89
imp 4705 27274
imp 27275 89
imp 27269 27276
imp 526 27277
all 27278
all 27279
imp 27280 89
imp 27262 27281
imp 27282 89
imp 27283 89
all 27284
imp 27285 89
imp 7303 27286
imp 27255 27287
imp 1442 27288
all 27289
= 705 536
imp 27291 89
all 27292
imp 27293 89
imp 27294 89
imp 533 27295
imp 27296 89
imp 27297 550
imp 526 27298
all 27299
all 27300
imp 27301 89
imp 522 27302
imp 27303 89
imp 27304 89
all 27305
imp 27306 89
imp 279 27307
imp 515 27308
imp 508 27309
all 27310
all 27311
spec 566 5 3269
spec 27312 112 27313
spec 27290 17 27314
spec 27248 1 27315
mp 374 27316 3269
= 8 534
imp 27318 89
all 27319
imp 27320 89
imp 27321 27203
imp 244 27322
spec 27323 1 3269
mp 244 27324 3269
= 128 527
imp 27326 89
all 27327
imp 27328 89
imp 8286 108
imp 6304 27330
spec 125 1 3269
spec 124 112 27332
spec 27331 379 27333
mp 378 27334 3269
mp 27329 27335 3269
mp 7303 27325 27336
intro 27337
intro 27338
gen 27339
mp 386 27317 27340
imp 16823 108
imp 1379 27342
spec 124 527 27332
spec 27343 112 27344
= 7 1195
imp 27346 89
all 27347
imp 27348 89
+ 1200 5
= 705 27350
imp 27351 89
all 27352
imp 27353 89
imp 27354 89
imp 27349 27355
imp 27356 89
imp 27357 1064
= 8 972
imp 27359 89
all 27360
imp 27361 89
imp 1486 27362
all 27363
= 8 961
imp 27365 89
all 27366
imp 27367 89
imp 18699 27368
all 27369
all 27370
spec 571 527 3269
spec 27371 379 27372
spec 27364 17 27373
spec 27358 1 27374
mp 17605 27375 3269
mp 27321 27345 27376
mp 6281 27377 3269
mp 378 27341 27378
imp 17674 27235
imp 16302 27380
all 27381
all 27382
imp 27383 89
all 27384
imp 27385 89
spec 27384 1 3269
= 5 379
imp 27388 89
= 680 534
imp 27390 89
all 27391
imp 27392 89
= 527 18794
imp 27394 89
all 27395
imp 27396 89
imp 27397 89
imp 18793 27398
imp 27399 89
= 127 18794
imp 27401 89
all 27402
imp 27403 89
imp 27404 89
imp 18793 27405
imp 27406 89
imp 27400 27407
imp 27393 27408
= 379 4707
imp 27410 89
all 27411
imp 27412 89
imp 27413 89
imp 4705 27414
imp 27415 89
imp 27269 27416
imp 1796 27417
all 27418
spec 27419 5 3269
spec 27409 1 27420
mp 698 27421 3269
* 298 961
s 27423
= 7 27424
imp 27425 89
all 27426
imp 27427 89
* 1 27424
+ 27429 5
= 952 27430
imp 27431 89
all 27432
imp 27433 89
imp 27434 89
imp 27428 27435
imp 27436 89
imp 27437 27400
imp 27393 27438
imp 17698 27269
imp 1796 27440
all 27441
spec 27442 5 3269
spec 27439 1 27443
mp 698 27444 3269
mp 4714 27445 3269
mp 26995 27422 27446
intro 27447
spec 17790 379 17791
spec 17797 379 17798
mp 808 27450 3269
mp 9023 27449 27451
mp 27389 27452 3269
mp 698 27448 27453
mp 26895 3269 27454
intro 27455
= 169 24010
imp 27457 89
all 27458
imp 27459 89
+ 24015 17
= 127 27461
imp 27462 89
all 27463
imp 27464 89
imp 27465 89
imp 27460 27466
imp 27467 89
subst 8274 5 379 3269 8305
= 7 21698
imp 27470 89
all 27471
imp 27472 89
+ 21703 5
= 127 27474
imp 27475 89
all 27476
imp 27477 89
imp 27478 89
imp 27473 27479
imp 27480 89
= 577 21564
imp 27482 89
all 27483
imp 27484 89
+ 21569 127
= 961 27486
imp 27487 89
all 27488
imp 27489 89
imp 27490 89
imp 27485 27491
imp 27492 89
= 7 21683
imp 27494 89
all 27495
imp 27496 89
+ 21688 5
= 952 27498
imp 27499 89
all 27500
imp 27501 89
imp 27502 89
imp 27497 27503
imp 27504 89
imp 27505 9604
imp 25330 27506
= 169 21737
imp 27508 89
all 27509
imp 27510 89
+ 21742 17
= 1764 27512
imp 27513 89
all 27514
imp 27515 89
imp 27516 89
imp 27511 27517
imp 27518 89
= 7 21737
imp 27520 89
all 27521
imp 27522 89
+ 21742 5
= 1764 27524
imp 27525 89
all 27526
imp 27527 89
imp 27528 89
imp 27523 27529
imp 27530 89
imp 27531 104
imp 27519 27532
all 27533
* 298 1764
s 27535
= 169 27536
imp 27537 89
all 27538
imp 27539 89
* 1 27536
+ 27541 17
= 1332 27542
imp 27543 89
all 27544
imp 27545 89
imp 27546 89
imp 27540 27547
imp 27548 89
= 7 27536
imp 27550 89
all 27551
imp 27552 89
+ 27541 5
= 1332 27554
imp 27555 89
all 27556
imp 27557 89
imp 27558 89
imp 27553 27559
imp 27560 89
imp 27561 104
imp 27549 27562
all 27563
all 27564
= 1756 477
imp 27566 89
all 27567
imp 27568 89
imp 27569 89
imp 475 27570
imp 27571 89
= 1756 632
imp 27573 89
all 27574
imp 27575 89
imp 27576 89
imp 631 27577
imp 27578 89
imp 27579 104
imp 27572 27580
all 27581
all 27582
all 27583
spec 645 972 3269
spec 27584 705 27585
spec 27565 379 27586
spec 27534 112 27587
spec 27507 1 27588
mp 27493 27589 3269
mp 21577 27590 3269
subst 27481 112 1 27591 3269
intro 27592
* 6 961
s 27594
= 169 27595
imp 27596 89
all 27597
imp 27598 89
* 1 27595
+ 27600 17
= 952 27601
imp 27602 89
all 27603
imp 27604 89
imp 27605 89
imp 27599 27606
imp 27607 89
subst 16017 379 5 27469 16078
subst 27608 5 379 27609 3269
mp 21577 27593 27610
subst 27468 379 5 27469 27611
mp 26895 3269 27612
intro 27613
mp 27389 27456 27614
intro 27615
dne 27616
intro 27617
intro 27618
gen 27619
gen 27620
mp 27180 27387 27621
intro 27622
intro 27623
mp 27194 3269 3269
intro 27625
intro 27626
mp 27196 3269 27627
intro 27628
dne 27629
mp 27194 27624 27630
intro 27631
mp 27190 3269 3269
intro 27633
intro 27634
mp 27196 3269 27635
intro 27636
dne 27637
mp 27190 27632 27638
intro 27639
mp 27197 27640 3269
mp 27386 3269 27641
intro 27642
gen 27643
mp 27199 27379 27644
intro 27645
dne 27646
mp 27183 3269 27647
intro 27648
gen 27649
mp 27175 27176 27650
intro 27651
dne 27652
mp 27173 3269 27653
intro 27654
gen 27655
mp 27118 27162 27656
intro 27657
dne 27658
intro 27659
= 25 168
imp 27661 89
all 27662
imp 27663 89
imp 186 108
imp 27664 27665
spec 124 193 27332
spec 27666 17 27667
spec 102 1 3269
mp 102 27668 27669
mp 438 27670 3269
mp 279 27660 27671
intro 27672
intro 27673
gen 27674
mp 27137 27161 27675
mp 27121 27124 27676
intro 27677
intro 27678
intro 27679
gen 27680
gen 27681
gen 27682
gen 27683
mp 679 27108 27684
intro 27685
+ 485 5
= 27687 379
imp 27688 89
all 27689
imp 27690 89
imp 27691 89
imp 631 27692
imp 27693 89
+ 485 17
= 27695 379
imp 27696 89
all 27697
imp 27698 89
imp 27699 89
imp 475 27700
imp 27701 89
= 680 1249
imp 27703 89
all 27704
imp 27705 89
* 1249 1
+ 27707 112
= 27708 527
imp 27709 89
all 27710
imp 27711 89
imp 27712 89
imp 27706 27713
imp 27714 89
+ 27707 5
= 27716 527
imp 27717 89
all 27718
imp 27719 89
imp 27720 89
imp 21510 27721
imp 27722 89
imp 27723 8858
imp 27715 27724
* 27208 1
+ 27726 17
= 27727 534
imp 27728 89
all 27729
imp 27730 89
imp 27731 89
imp 27212 27732
imp 27733 89
= 7 27208
imp 27735 89
all 27736
imp 27737 89
+ 27726 5
= 27739 534
imp 27740 89
all 27741
imp 27742 89
imp 27743 89
imp 27738 27744
imp 27745 89
imp 27746 104
imp 27734 27747
all 27748
= 602 705
imp 27750 89
all 27751
imp 27752 89
imp 27753 89
imp 601 27754
imp 27755 89
= 304 705
imp 27757 89
all 27758
imp 27759 89
imp 27760 89
imp 302 27761
imp 27762 89
imp 27763 104
imp 27756 27764
all 27765
all 27766
spec 621 127 3269
spec 27767 317 27768
spec 27749 5 27769
spec 27725 1 27770
imp 21518 27723
* 529 1
+ 27773 5
= 27774 534
imp 27775 89
all 27776
imp 27777 89
imp 27778 89
imp 533 27779
imp 27780 89
imp 543 27781
all 27782
= 324 705
imp 27784 89
all 27785
imp 27786 89
imp 27787 89
imp 322 27788
imp 27789 89
imp 21528 27790
all 27791
all 27792
spec 626 127 3269
spec 27793 112 27794
spec 27783 17 27795
spec 27772 5 27796
mp 484 27797 3269
mp 27702 27771 27798
spec 27772 1 27796
mp 639 27800 3269
mp 27694 27799 27801
intro 27802
intro 27803
gen 27804
gen 27805
gen 27806
gen 27807
gen 27808
mp 646 27686 27809
intro 27810
mp 322 3269 3269
intro 27812
intro 27813
mp 339 3269 27814
intro 27815
dne 27816
mp 322 3269 27817
mp 337 3269 3269
intro 27819
intro 27820
mp 339 3269 27821
intro 27822
dne 27823
spec 27697 1 3269
* 443 5
+ 27826 17
= 27827 1
subst 7287 127 333 3269 7313
= 27827 42
= 485 476
spec 66 318 3269
spec 27831 1 27832
refl 324
law 27834
subst 27830 323 332 27833 27835
subst 27828 333 127 27829 27836
mp 325 27825 27837
intro 27838
mp 27699 3269 27839
intro 27840
gen 27841
mp 336 27824 27842
intro 27843
dne 27844
mp 328 27818 27845
intro 27846
intro 27847
gen 27848
gen 27849
gen 27850
gen 27851
mp 627 27811 27852
intro 27853
imp 588 89
all 27855
+ 583 17
= 584 27857
= 7343 5834
imp 27859 9516
spec 16177 17 16178
spec 27860 583 27861
+ 11905 127
= 27863 1
+ 10751 112
+ 11905 112
= 27865 27866
imp 279 8858
imp 121 27868
spec 214 5 3269
spec 27869 1 27870
= 680 578
imp 27872 89
all 27873
imp 27874 89
= 577 804
imp 27876 89
all 27877
imp 27878 89
+ 879 112
= 27880 527
+ 10751 127
= 27882 527
imp 27883 204
imp 27881 27884
imp 27879 27885
= 1727 1704
imp 27887 89
all 27888
imp 27889 89
+ 1800 127
= 27891 534
+ 12293 379
= 27893 534
imp 27894 204
imp 27892 27895
imp 27890 27896
all 27897
= 5482 1901
imp 27899 89
all 27900
imp 27901 89
+ 2488 379
= 27903 705
+ 12133 17
= 27905 705
imp 27906 204
imp 27904 27907
imp 27902 27908
all 27909
all 27910
+ 1902 112
= 27912 972
* 1901 1
+ 27914 17
= 27915 972
imp 27916 204
imp 27913 27917
imp 8642 27918
all 27919
all 27920
all 27921
= 584 961
= 587 961
imp 27924 204
imp 27923 27925
imp 582 27926
all 27927
all 27928
all 27929
all 27930
spec 596 379 3269
spec 27931 127 27932
spec 27922 17 27933
spec 27911 112 27934
spec 27898 1 27935
spec 27886 5 27936
mp 27875 27937 3269
mp 588 27938 3269
mp 585 27939 3269
mp 108 27871 27940
= 27863 527
= 27865 527
imp 27943 279
imp 27942 27944
imp 7596 27945
+ 1800 379
= 27947 534
+ 12293 127
= 27949 534
imp 27950 204
imp 27948 27951
imp 7720 27952
all 27953
+ 2488 527
= 27955 705
imp 27956 27907
imp 8508 27957
all 27958
all 27959
spec 27922 112 27933
spec 27960 17 27961
spec 27954 5 27962
spec 27946 1 27963
mp 582 27964 3269
mp 585 27965 3269
mp 588 27966 3269
mp 204 27941 27967
subst 8274 5 1 27968 8305
subst 9012 1 5 27969 9065
refl 27857
law 27971
subst 27867 5 1 27970 27972
= 1 27880
refl 587
law 27975
subst 27974 587 379 3269 27976
subst 16066 587 27857 27973 27977
subst 27864 379 27857 27978 3269
mp 27858 27862 27979
mp 8341 3269 27980
intro 27981
gen 27982
mp 27856 3269 27983
intro 27984
dne 27985
mp 37 3269 27986
intro 27987
gen 27988
mp 605 3269 27989
intro 27990
dne 27991
intro 27992
mp 613 3269 3269
intro 27994
intro 27995
mp 615 3269 27996
intro 27997
dne 27998
mp 613 27993 27999
intro 28000
mp 302 3269 3269
intro 28002
intro 28003
mp 615 3269 28004
intro 28005
dne 28006
mp 302 28001 28007
intro 28008
mp 616 28009 3269
intro 28010
mp 606 3269 3269
intro 28012
intro 28013
mp 608 3269 28014
intro 28015
dne 28016
mp 606 28011 28017
intro 28018
mp 601 3269 3269
intro 28020
intro 28021
mp 608 3269 28022
intro 28023
dne 28024
mp 601 28019 28025
intro 28026
mp 609 28027 3269
intro 28028
intro 28029
gen 28030
gen 28031
gen 28032
gen 28033
mp 622 27854 28034
intro 28035
s 27863
+ 28037 1
= 28038 27863
imp 28039 89
all 28040
imp 28041 89
spec 181 584 3269
+ 27880 1
= 28044 27863
imp 28045 89
all 28046
imp 28047 89
= 28038 27880
imp 28049 89
all 28050
imp 28051 89
+ 11908 379
s 28053
+ 28054 1
+ 11904 127
= 28055 28056
imp 28057 89
all 28058
imp 28059 89
+ 28056 1
= 28061 5
imp 28062 89
all 28063
imp 28064 89
= 28055 5
imp 28066 89
all 28067
imp 28068 89
imp 28065 28069
imp 28060 28070
* 1704 127
+ 28072 527
s 28073
+ 28074 1
= 28075 17
imp 28076 89
all 28077
imp 28078 89
= 28075 5
imp 28080 89
all 28081
imp 28082 89
imp 108 28083
imp 28079 28084
all 28085
s 584
spec 125 28087 3269
spec 28086 587 28088
spec 28071 584 28089
+ 11905 578
+ 28091 1
= 28092 27880
imp 28093 89
all 28094
imp 28095 89
= 28038 28091
imp 28097 89
all 28098
imp 28099 89
+ 11908 804
= 28055 28101
imp 28102 89
all 28103
imp 28104 89
+ 28101 1
= 28106 5
imp 28107 89
all 28108
imp 28109 89
imp 28110 28069
imp 28105 28111
+ 583 576
spec 28086 28113 28088
spec 28112 587 28114
+ 11905 576
+ 28116 1
= 28117 28091
imp 28118 89
all 28119
imp 28120 89
= 28038 28116
imp 28122 89
all 28123
imp 28124 89
+ 11908 578
= 28055 28126
imp 28127 89
all 28128
imp 28129 89
+ 28126 1
= 28131 5
imp 28132 89
all 28133
imp 28134 89
imp 28135 28069
imp 28130 28136
+ 583 298
spec 28086 28138 28088
spec 28137 28113 28139
= 28087 28138
= 28037 1
imp 28142 28069
spec 110 28087 3269
spec 28143 28138 28144
= 1 28116
addS 583 112
law 28147
refl 28138
law 28149
subst 28146 28138 28087 28148 28150
mp 28141 28145 28151
mp 28125 28140 28152
+ 11905 1
= 28154 11905
imp 28155 89
all 28156
imp 28157 89
+ 11908 1
= 28159 11908
imp 28160 89
all 28161
imp 28162 89
+ 11908 5
= 28131 28164
imp 28165 89
all 28166
imp 28167 89
imp 8358 28168
imp 28163 28169
+ 28072 1
= 28171 28072
imp 28172 89
all 28173
imp 28174 89
+ 28072 17
+ 28176 1
+ 28072 5
= 28177 28178
imp 28179 89
all 28180
imp 28181 89
imp 108 28182
imp 28175 28183
all 28184
+ 17961 1
= 28186 112
imp 28187 89
all 28188
imp 28189 89
+ 17961 17
+ 28191 1
= 28192 135
imp 28193 89
all 28194
imp 28195 89
imp 108 28196
imp 28190 28197
all 28198
all 28199
spec 144 583 3269
spec 28200 583 28201
spec 28185 298 28202
spec 28170 576 28203
spec 92 583 3269
mp 28158 28204 28205
mp 582 28206 3269
mp 28121 28153 28207
mp 28100 28115 28208
+ 879 1
= 28210 27880
imp 28211 89
all 28212
imp 28213 89
= 28092 879
imp 28215 89
all 28216
imp 28217 89
= 28106 11904
imp 28219 89
all 28220
imp 28221 89
+ 11904 1
= 28223 5
imp 28224 89
all 28225
imp 28226 89
imp 28227 28110
imp 28222 28228
+ 28072 1704
+ 28230 1
= 28231 17
imp 28232 89
all 28233
imp 28234 89
= 28231 5
imp 28236 89
all 28237
imp 28238 89
imp 108 28239
imp 28235 28240
all 28241
spec 125 28113 3269
spec 28242 586 28243
spec 28229 587 28244
* 578 168
+ 28246 1
= 28247 879
imp 28248 89
all 28249
imp 28250 89
= 28092 28246
imp 28252 89
all 28253
imp 28254 89
* 804 298
= 28106 28256
imp 28257 89
all 28258
imp 28259 89
+ 28256 1
= 28261 5
imp 28262 89
all 28263
imp 28264 89
imp 28265 28110
imp 28260 28266
* 576 6
spec 28242 28268 28243
spec 28267 586 28269
= 28113 28268
= 28091 1
imp 28272 28110
spec 110 28113 3269
spec 28273 28268 28274
= 1 28246
mulS 576 5
law 28277
refl 28268
law 28279
subst 28276 28268 28113 28278 28280
mp 28271 28275 28281
mp 28255 28270 28282
= 28261 1800
imp 28284 89
all 28285
imp 28286 89
imp 9232 28287
imp 16982 28288
= 1705 1704
imp 28290 89
all 28291
imp 28292 89
+ 10754 1
= 28294 2488
imp 28295 89
all 28296
imp 28297 89
imp 108 28298
imp 28293 28299
all 28300
* 1901 17
+ 28302 1
= 28303 148
imp 28304 89
all 28305
imp 28306 89
imp 108 28307
imp 7815 28308
all 28309
all 28310
spec 157 576 3269
spec 28311 576 28312
spec 28301 6 28313
spec 28289 1 28314
mp 16978 28315 17016
mp 186 28316 3269
mp 28251 28283 28317
mp 28218 28245 28318
= 587 587
spec 28212 17 3269
mp 28320 28321 27976
intro 28322
mp 28214 28319 28323
mp 28096 28209 28324
mp 28052 28090 28325
= 587 584
= 27880 1
imp 28328 28065
spec 110 587 3269
spec 28329 584 28330
= 1 27863
refl 584
law 28333
subst 28332 584 379 3269 28334
subst 28328 379 584 28335 3269
mp 28327 28331 28336
mp 28048 28326 28337
mp 28042 28043 28338
intro 28339
mp 186 28340 18291
intro 28341
dne 28342
intro 28343
intro 28344
intro 28345
gen 28346
gen 28347
gen 28348
gen 28349
gen 28350
gen 28351
mp 597 28036 28352
intro 28353
imp 9012 89
spec 210 1 3269
spec 209 5 28356
mp 204 28357 6433
spec 20241 1 20242
subst 9012 1 5 3269 9065
mp 104 28359 28360
mp 108 3269 28361
intro 28362
mp 28355 28358 28363
intro 28364
gen 28365
gen 28366
mp 575 28354 28367
intro 28368
+ 5 332
= 28370 127
spec 6302 332 3269
* 5 443
+ 17 28373
= 28374 1
spec 22982 332 22983
subst 28375 333 127 27829 28376
mp 28371 28372 28377
intro 28378
mp 6304 3269 28379
intro 28380
gen 28381
mp 336 27824 28382
intro 28383
dne 28384
intro 28385
gen 28386
gen 28387
gen 28388
gen 28389
mp 572 28369 28390
intro 28391
* 6 379
s 28393
* 28394 1
* 1249 17
s 28396
= 28395 28397
imp 28398 89
all 28399
imp 28400 89
imp 8983 28401
all 28402
imp 28403 89
all 28404
imp 204 383
imp 244 28406
all 28407
* 24312 1
* 17592 17
s 28410
= 28409 28411
imp 28412 89
all 28413
imp 28414 89
imp 438 28415
all 28416
imp 28417 89
all 28418
imp 28419 89
imp 28408 28420
imp 374 28421
spec 457 17 3269
spec 28422 5 28423
mp 508 28424 3269
mp 515 28425 3269
+ 1254 112
= 5 28427
imp 28428 89
all 28429
imp 28430 89
imp 28431 89
imp 27706 28432
imp 28433 89
imp 714 26895
imp 698 28435
all 28436
all 28437
imp 28438 89
imp 28434 28439
imp 28440 89
imp 28441 89
all 28442
imp 28443 89
s 27826
* 442 379
+ 28446 17
* 28445 28447
+ 379 28448
= 28449 477
imp 28450 89
all 28451
imp 28452 89
imp 28453 89
imp 475 28454
imp 28455 89
* 27208 112
s 28457
* 27207 534
+ 28459 127
* 28458 28460
+ 534 28461
= 28462 536
imp 28463 89
all 28464
imp 28465 89
imp 28466 89
imp 533 28467
imp 28468 89
imp 543 28469
imp 526 28470
all 28471
all 28472
imp 28473 89
imp 28456 28474
imp 28475 89
s 323
* 317 127
+ 28478 5
* 28477 28479
+ 127 28480
spec 28442 28481 3269
= 25 442
imp 28483 89
all 28484
imp 28485 89
imp 121 17796
spec 175 5 3269
spec 28487 317 28488
= 128 442
imp 28490 89
all 28491
imp 28492 89
spec 20207 317 20216
mp 20201 28494 3269
= 20271 442
imp 28496 89
all 28497
imp 28498 89
= 128 922
imp 28500 89
all 28501
imp 28502 89
= 2750 2995
imp 28504 89
all 28505
imp 28506 89
+ 2995 1
= 28508 5
imp 28509 89
all 28510
imp 28511 89
imp 28512 8286
imp 28507 28513
= 1712 17
imp 28515 89
all 28516
imp 28517 89
imp 108 26707
imp 28518 28519
all 28520
spec 125 112 3269
spec 28521 1155 28522
spec 28514 317 28523
= 112 1155
imp 9604 8286
spec 110 112 3269
spec 28526 1155 28527
= 1 922
refl 1155
law 28530
subst 28529 1155 112 3605 28531
mp 28525 28528 28532
mp 28503 28524 28533
= 28508 583
imp 28535 89
all 28536
imp 28537 89
imp 8286 28538
imp 16587 28539
= 231 578
imp 28541 89
all 28542
imp 28543 89
= 20218 879
imp 28545 89
all 28546
imp 28547 89
imp 108 28548
imp 28544 28549
all 28550
spec 20319 168 20320
spec 28551 112 28552
spec 28540 112 28553
mp 6852 28554 16596
spec 92 112 3269
mp 8810 28555 28556
mp 28499 28534 28557
mp 28493 28495 28558
mp 28486 28489 28559
mp 475 3269 28560
* 1 28479
+ 28562 127
* 28563 318
+ 28564 5
= 28481 28565
spec 28451 28563 3269
s 485
* 28568 28447
+ 379 28569
* 1 28447
+ 28571 379
* 28572 443
+ 28573 17
= 28570 28574
s 27707
* 1248 527
+ 28577 5
* 28576 28578
+ 527 28579
* 1 28578
+ 28581 527
* 28582 1249
+ 28583 5
= 28580 28584
all 28585
s 27726
* 27207 17
+ 28588 5
* 28587 28589
+ 17 28590
* 1 28589
+ 28592 17
* 28593 27208
+ 28594 5
= 28591 28595
all 28596
all 28597
spec 470 317 3269
spec 28598 127 28599
spec 28586 5 28600
spec 28575 1 28601
mp 28566 28567 28602
intro 28603
mp 28453 28561 28604
intro 28605
mp 28456 3269 28606
= 27773 28461
imp 28608 89
all 28609
imp 28610 89
* 18674 1
= 28612 5
imp 28613 89
all 28614
imp 28615 89
= 15686 18711
imp 28617 89
all 28618
imp 28619 89
imp 28620 89
imp 18710 28621
imp 28622 89
imp 28616 28623
imp 18718 28624
+ 28577 112
* 28397 28626
* 967 1
= 28628 5
imp 28629 89
all 28630
imp 28631 89
+ 972 5
= 28633 974
imp 28634 89
all 28635
imp 28636 89
imp 28637 89
imp 971 28638
imp 28639 89
imp 28632 28640
imp 981 28641
all 28642
* 20751 1
= 28644 5
imp 28645 89
all 28646
imp 28647 89
+ 961 5
= 28649 20757
imp 28650 89
all 28651
imp 28652 89
imp 28653 89
imp 20755 28654
imp 28655 89
imp 28648 28656
imp 20764 28657
all 28658
all 28659
+ 952 5
= 28661 477
imp 28662 89
all 28663
imp 28664 89
imp 28665 89
imp 475 28666
imp 28667 89
imp 489 28668
imp 20805 28669
all 28670
all 28671
all 28672
spec 503 527 3269
spec 28673 379 28674
spec 28660 5 28675
spec 28643 1 28676
spec 28625 28627 28677
mp 543 28678 3269
= 27773 28458
imp 28680 89
all 28681
imp 28682 89
* 21660 127
s 28684
= 28612 28685
imp 28686 89
all 28687
imp 28688 89
* 28685 5
= 28612 28690
imp 28691 89
all 28692
imp 28693 89
imp 28689 28694
= 28628 17
imp 28696 89
all 28697
imp 28698 89
= 28628 69
imp 28700 89
all 28701
imp 28702 89
imp 28699 28703
all 28704
spec 264 28394 3269
spec 28705 28397 28706
spec 28695 28626 28707
= 7 527
imp 28709 89
all 28710
imp 28711 89
* 21037 1
= 28713 28685
imp 28714 89
all 28715
imp 28716 89
imp 28712 28717
spec 28718 5 3269
mp 526 28719 3269
mp 28683 28708 28720
mp 28611 28679 28721
intro 28722
intro 28723
gen 28724
gen 28725
mp 28473 28607 28726
intro 28727
mp 28476 28482 28728
intro 28729
mp 28444 3269 28730
intro 28731
gen 28732
mp 28405 28426 28733
intro 28734
dne 28735
intro 28736
intro 28737
intro 28738
gen 28739
gen 28740
gen 28741
gen 28742
mp 567 28392 28743
intro 28744
mp 475 3269 3269
intro 28746
intro 28747
mp 483 3269 28748
intro 28749
dne 28750
mp 475 3269 28751
mp 481 3269 3269
intro 28753
intro 28754
mp 483 3269 28755
intro 28756
dne 28757
+ 527 17
= 28759 28427
imp 28760 89
all 28761
imp 28762 89
= 27707 17
imp 28764 89
all 28765
+ 27213 127
= 2221 28767
imp 28768 89
all 28769
imp 28770 89
* 8 1249
+ 28772 112
= 28759 28773
spec 28769 8 3269
* 18 27208
+ 28776 127
= 5834 28777
* 5 1249
+ 28779 112
subst 15904 527 28780 3269 16013
* 17 27208
+ 28782 127
+ 28783 1
= 28784 28777
* 27208 5
= 1 28786
refl 27707
law 28788
subst 28787 27707 17 3269 28789
subst 5792 17 27707 28790 5794
+ 28783 28786
= 28792 1
* 1 3343
+ 1407 112
+ 12557 28795
+ 5 28796
+ 3520 28797
+ 28794 28798
+ 1 28799
= 1 28777
= 28777 1
+ 12557 1407
+ 5 28803
+ 3520 28804
+ 28794 28805
+ 1 28806
+ 28807 112
+ 12577 9628
+ 17 28809
+ 753 28810
+ 13756 28811
+ 5 28812
+ 28813 127
= 28814 1
+ 28806 112
+ 1 28816
+ 28812 127
+ 5 28818
= 28819 8
= 28818 1
+ 28805 112
+ 28794 28822
+ 28811 127
+ 13756 28824
+ 13756 1
= 28825 28826
= 28824 1
+ 28804 112
+ 3520 28829
+ 28810 127
+ 753 28831
+ 753 1
= 28832 28833
= 28831 1
+ 28803 112
+ 5 28836
+ 28809 127
+ 17 28838
= 28839 25
+ 28809 1
+ 9628 1
+ 12577 28842
= 28841 28843
+ 12713 5
+ 28845 1
+ 12713 8
= 28846 28847
all 28848
spec 23 12557 3269
spec 28849 1407 28850
spec 28844 112 28851
refl 28837
law 28853
subst 28840 28836 28796 28852 28854
+ 28810 1
+ 17 28841
= 28856 28857
spec 4104 28803 4105
spec 28858 112 28859
subst 28835 28837 28797 28855 28860
refl 28830
law 28862
subst 28834 28829 28797 28861 28863
+ 28811 1
+ 753 28856
= 28865 28866
+ 10571 5
+ 28868 1
+ 10571 8
= 28869 28870
all 28871
spec 23 3520 3269
spec 28872 28804 28873
spec 28867 112 28874
subst 28828 28830 28798 28864 28875
refl 28823
law 28877
subst 28827 28822 28798 28876 28878
+ 28812 1
+ 13756 28865
= 28880 28881
+ 13763 5
+ 28883 1
+ 13763 8
= 28884 28885
all 28886
spec 23 28794 3269
spec 28887 28805 28888
spec 28882 112 28889
subst 28821 28823 28799 28879 28890
refl 28817
law 28892
subst 28820 28816 28799 28891 28893
+ 28813 1
+ 5 28880
= 28895 28896
spec 22 28806 7455
spec 28897 112 28898
subst 28815 28817 28800 28894 28899
= 28777 7343
= 28776 1
+ 3343 379
+ 51 28903
* 13 28904
+ 3397 527
+ 51 28906
* 997 28907
= 28908 1
+ 28794 3520
+ 1 28910
+ 28911 28804
+ 13756 753
+ 5 28913
+ 28914 28810
= 28915 1
+ 28910 28804
+ 1 28917
+ 28913 28810
+ 5 28919
= 28920 8
+ 28913 1
+ 13756 28833
= 28922 28923
spec 28887 3520 28888
spec 28924 28804 28925
refl 28918
law 28927
subst 28921 28917 28806 28926 28928
+ 28914 1
+ 5 28922
= 28930 28931
spec 22 28910 7455
spec 28932 28804 28933
subst 28916 28918 28807 28929 28934
* 1 28904
* 5 28904
+ 28936 28937
* 5 28907
* 17 28907
+ 28939 28940
= 28941 1
+ 28911 28937
+ 28914 28940
= 28944 28930
= 28940 1
* 5 28903
+ 6327 28947
* 17 28906
+ 5690 28949
= 28950 1
+ 5 28947
+ 17 28949
= 28953 25
* 17 24588
+ 12577 70
= 28955 28956
spec 6346 3343 6347
spec 28957 379 28958
refl 28952
law 28960
subst 28954 28947 28803 28959 28961
+ 1 28949
= 28950 28963
refl 28948
law 28965
subst 28964 6327 5 6332 28966
subst 28951 28952 28804 28962 28967
spec 6342 28903 6348
subst 28946 28948 28804 28968 28969
refl 28943
law 28971
subst 28945 28937 28804 28970 28972
+ 1 28940
= 28941 28974
= 28939 1
* 1 28903
+ 52 28977
* 5 28906
+ 6327 28979
= 28980 1
+ 1 28977
+ 5 28979
= 28983 8
* 5 24588
+ 13756 59
= 28985 28986
spec 74 1 3269
spec 73 3343 28988
spec 28987 379 28989
refl 28982
law 28991
subst 28984 28977 28910 28990 28992
+ 1 28979
= 28980 28994
refl 28978
law 28996
subst 28995 52 1 7240 28997
subst 28981 28982 28911 28993 28998
* 5 231
+ 6327 59
= 29000 29001
spec 73 51 28988
spec 29002 28903 29003
subst 28976 28978 28911 28999 29004
refl 28938
law 29006
subst 28975 28936 28911 29005 29007
subst 28942 28943 28912 28973 29008
* 997 1
+ 59 70
= 29010 29011
spec 79 5 7414
spec 29012 28904 29013
subst 28909 28938 28912 29009 29014
subst 28909 28912 28807 28935 29015
* 13 1249
* 997 27208
= 29018 29010
= 27208 1
+ 28903 51
+ 28906 51
= 29022 1
+ 3343 3588
spec 24590 379 24597
+ 3343 3629
+ 3397 11604
= 29027 24588
refl 29026
law 29029
subst 29028 3629 3588 11737 29030
+ 28906 1
+ 3397 1712
= 29032 29033
spec 24614 379 24615
spec 29034 51 29035
subst 29023 29026 29024 29031 29036
subst 29023 29024 28904 29025 29037
s 28903
= 1 29022
+ 28903 0
s 29041
+ 28906 0
s 29043
= 29044 193
add0 28903
law 29046
refl 29042
law 29048
subst 29045 29041 28903 29047 29049
addS 28903 0
law 29051
subst 29023 29042 29039 29050 29052
refl 29021
law 29054
subst 29040 29021 29039 29053 29055
= 27208 193
= 27207 1
* 3586 379
* 3588 527
= 29060 1
+ 379 3343
spec 11735 3343 11736
+ 2995 3343
+ 4826 3397
+ 1 3397
= 29065 29066
refl 29064
law 29068
subst 29067 2995 379 21938 29069
spec 3612 379 3619
subst 29061 29064 29062 29070 29071
subst 29061 29062 28903 29063 29072
= 27207 9620
refl 1248
law 29075
subst 29074 576 3586 3648 29076
subst 29058 29059 28903 29073 29077
refl 1249
law 29079
subst 29057 1248 28903 29078 29080
subst 29020 29039 29021 29056 29081
subst 29020 29021 28904 29038 29082
refl 29017
law 29084
subst 29019 1249 28904 29083 29085
= 28776 27213
spec 22982 1 22983
refl 28772
law 29089
subst 29087 8 13 29088 29090
subst 28902 29017 28905 29086 29091
subst 28902 28905 28807 29016 29092
refl 28773
law 29094
subst 28901 28772 28807 29093 29095
subst 28802 28808 28800 28900 29096
subst 28801 28773 28800 29097 29095
+ 28797 28911
+ 9628 127
+ 12577 29100
+ 17 29101
+ 29102 28914
= 29103 1
+ 3520 28796
+ 28794 29105
+ 1 29106
+ 5 29107
+ 753 29101
+ 13756 29109
+ 5 29110
+ 17 29111
= 29112 1
+ 5 29106
+ 1 29114
+ 17 29110
+ 5 29116
= 29117 8
= 29116 1
+ 5 29105
+ 28794 29120
+ 17 29109
+ 13756 29122
= 29123 28826
+ 17 28833
+ 753 25
= 29125 29126
spec 22722 3520 22723
spec 29127 28796 29128
refl 29121
law 29130
subst 29124 29120 28798 29129 29131
+ 17 28826
+ 13756 25
= 29133 29134
spec 22722 28794 22723
spec 29135 29105 29136
subst 29119 29121 28799 29132 29137
refl 29115
law 29139
subst 29118 29114 28799 29138 29140
spec 22722 1 22723
spec 32 29106 29142
subst 29113 29115 28800 29141 29143
+ 28796 28911
+ 5 29145
+ 29101 28914
+ 17 29147
= 29148 25
= 29147 1
+ 3520 28795
+ 28794 29151
+ 1 29152
+ 12557 29153
+ 753 29100
+ 13756 29155
+ 5 29156
+ 12577 29157
= 29158 1
+ 12557 29152
+ 1 29160
+ 12577 29156
+ 5 29162
= 29163 8
= 29162 1
+ 12557 29151
+ 28794 29166
+ 12577 29155
+ 13756 29168
= 29169 28826
+ 12577 28833
+ 12577 1
+ 753 29172
= 29171 29173
+ 12713 1
+ 5 29175
= 28847 29176
all 29177
spec 34 12557 3269
spec 29178 3520 29179
spec 29174 28795 29180
refl 29167
law 29182
subst 29170 29166 29105 29181 29183
+ 12577 28826
+ 13756 29172
= 29185 29186
spec 29178 28794 29179
spec 29187 29151 29188
subst 29165 29167 29106 29184 29189
refl 29161
law 29191
subst 29164 29160 29106 29190 29192
+ 12577 8
+ 5 29172
= 29194 29195
spec 29178 1 29179
spec 29196 29152 29197
subst 29159 29161 29107 29193 29198
+ 28795 28911
+ 12557 29200
+ 29100 28914
+ 12577 29202
= 29203 29172
= 29202 1
+ 3520 112
+ 28794 29206
+ 1 29207
+ 1407 29208
+ 753 127
+ 13756 29210
+ 5 29211
+ 9628 29212
= 29213 1
+ 1407 29207
+ 1 29215
+ 9628 29211
+ 5 29217
= 29218 8
= 29217 1
+ 1407 29206
+ 28794 29221
+ 9628 29210
+ 13756 29223
= 29224 28826
+ 9628 28833
+ 753 28842
= 29226 29227
+ 12014 8
+ 5 12030
= 29229 29230
all 29231
spec 34 1407 3269
spec 29232 3520 29233
spec 29228 112 29234
refl 29222
law 29236
subst 29225 29221 29151 29235 29237
+ 9628 28826
+ 13756 28842
= 29239 29240
spec 29232 28794 29233
spec 29241 29206 29242
subst 29220 29222 29152 29238 29243
refl 29216
law 29245
subst 29219 29215 29152 29244 29246
+ 9628 8
+ 5 28842
= 29248 29249
spec 29232 1 29233
spec 29250 29207 29251
subst 29214 29216 29153 29247 29252
+ 112 28911
+ 1407 29254
+ 127 28914
+ 9628 29256
= 29257 28842
= 29256 1
+ 112 28910
+ 1 29260
+ 127 28913
+ 5 29262
= 29263 8
= 29262 1
+ 112 3520
+ 28794 29266
+ 127 753
+ 13756 29268
= 29269 28826
spec 7344 3520 7345
refl 29267
law 29272
subst 29270 29266 29206 29271 29273
+ 127 28826
+ 13756 128
= 29275 29276
spec 24548 28794 24549
spec 29277 3520 29278
subst 29265 29267 29207 29274 29279
refl 29261
law 29281
subst 29264 29260 29207 29280 29282
spec 24548 1 24549
spec 7390 28910 29284
subst 29259 29261 29208 29283 29285
refl 29255
law 29287
subst 29258 29254 29208 29286 29288
+ 29100 1
+ 9628 128
= 29290 29291
+ 12014 5
+ 29293 1
= 29294 29229
all 29295
spec 23 1407 3269
spec 29296 112 29297
spec 29292 28911 29298
subst 29205 29255 29209 29289 29299
subst 29205 29209 29153 29253 29300
refl 29201
law 29302
subst 29204 29200 29153 29301 29303
+ 29101 1
+ 12577 29290
= 29305 29306
spec 28849 28795 28850
spec 29307 28911 29308
subst 29150 29201 29154 29304 29309
subst 29150 29154 29107 29199 29310
refl 29146
law 29312
subst 29149 29145 29107 29311 29313
+ 29102 1
+ 17 29305
= 29315 29316
spec 4104 28796 4105
spec 29317 28911 29318
subst 29104 29146 29108 29314 29319
subst 29104 29108 28800 29144 29320
+ 28797 27707
+ 29102 28786
= 29323 29315
= 28786 1
* 28904 1
* 28907 5
= 29327 1
* 28903 1
+ 55 29329
* 28906 5
+ 734 29331
= 29332 1
+ 1 29329
+ 5 29331
= 29335 8
= 29331 1
+ 3556 3549
+ 4022 4380
= 29339 1
+ 28794 3549
+ 13756 4380
= 29342 28826
refl 29341
law 29344
subst 29343 3549 3520 13089 29345
= 29339 13721
= 4022 1
* 127 3520
* 379 753
= 29350 1
* 3522 379
* 1407 1
* 5 3549
= 29353 29354
spec 85 127 13082
spec 29355 379 29356
* 3508 379
* 3533 527
= 29359 9620
spec 3550 1 3551
refl 29358
law 29362
subst 29360 3508 3522 29361 29363
= 1 29359
spec 4384 1 4385
spec 3536 379 29366
subst 29365 29358 29349 29367 29363
subst 29351 29358 29352 29364 29368
subst 29351 29352 28794 29357 29369
* 379 4380
= 29371 3549
refl 3557
law 29373
subst 29372 3549 3520 13089 29374
spec 13929 1 13930
subst 29348 3557 29349 29375 29376
subst 29348 29349 28794 29370 29377
refl 29338
law 29379
subst 29347 3556 28794 29378 29380
subst 29340 29341 28910 29346 29381
* 28906 1
+ 4023 9596
= 29383 29384
* 24611 1
+ 13953 59
= 29386 29387
all 29388
spec 80 3343 3269
spec 29389 379 29390
spec 29385 1 29391
subst 29337 29338 28910 29382 29392
refl 29334
law 29394
subst 29336 29329 28910 29393 29395
+ 1 29331
= 29332 29397
refl 29330
law 29399
subst 29398 55 1 7242 29400
subst 29333 29334 28911 29396 29401
* 28907 1
+ 55 29383
= 29403 29404
spec 3617 28903 3618
spec 29405 1 29406
subst 29328 29330 28911 29402 29407
= 28786 64
subst 29409 1249 28904 29083 28789
subst 29325 29326 28911 29408 29410
refl 29322
law 29412
subst 29324 27707 28911 29411 29413
+ 1 28786
= 28792 29415
= 28783 1
= 28783 7343
= 28782 1
= 28782 70
refl 28779
law 29421
subst 29420 1249 28904 29083 29422
subst 29419 28937 28804 28970 29423
refl 28780
law 29425
subst 29418 28779 28804 29424 29426
subst 29417 28829 28797 28861 29427
+ 28780 27707
refl 29429
law 29430
subst 29416 28780 28797 29428 29431
subst 28793 29322 29099 29414 29432
subst 28793 29099 28800 29321 29433
subst 28793 28800 28773 29098 29434
subst 28785 27707 17 28791 29435
subst 28778 28780 527 28781 29436
mp 28774 28775 29437
intro 29438
mp 28771 3269 29439
intro 29440
gen 29441
mp 28766 3269 29442
intro 29443
dne 29444
mp 28763 3269 29445
intro 29446
gen 29447
mp 480 28758 29448
intro 29449
dne 29450
mp 494 28752 29451
intro 29452
intro 29453
intro 29454
gen 29455
gen 29456
gen 29457
gen 29458
gen 29459
mp 504 28745 29460
intro 29461
+ 3591 17
* 681 29463
+ 112 29464
= 29465 1
* 1 7318
* 17 1127
* 1 29468
+ 5 7319
+ 29469 29470
+ 29467 29471
+ 12549 29472
+ 64 29473
* 5 29463
+ 29475 112
* 29476 576
+ 29477 17
= 1 29478
= 29478 1
+ 29469 7319
+ 29467 29481
+ 12549 29482
+ 64 29483
+ 29484 5
* 127 127
* 112 29486
* 5 29487
+ 29488 3488
+ 3332 29489
+ 12589 29490
+ 9612 29491
+ 29492 17
= 29493 1
+ 29483 5
+ 64 29495
+ 29491 17
+ 9612 29497
= 29498 13291
= 29497 1
+ 29482 5
+ 12549 29501
+ 29490 17
+ 12589 29503
= 29504 12618
= 29503 1
+ 29481 5
+ 29467 29507
+ 29489 17
+ 3332 29509
+ 3332 1
= 29510 29511
= 29509 1
+ 7319 5
+ 29469 29514
+ 3488 17
+ 29488 29516
+ 29488 1
= 29517 29518
= 29516 1
+ 5 7318
+ 17 29521
+ 112 25
+ 17 113
= 29523 29524
spec 7391 5 7392
spec 29525 7318 29526
+ 17 13269
+ 3331 17
+ 112 29529
= 29530 113
+ 3331 1
= 29532 7333
spec 15 7318 3269
spec 29533 5 29534
refl 29528
law 29536
subst 29531 13269 29521 29535 29537
+ 3488 1
+ 112 29532
= 29539 29540
spec 5628 7318 5629
spec 29541 5 29542
subst 29520 29528 29522 29538 29543
subst 29520 29522 29470 29527 29544
refl 29515
law 29546
subst 29519 29514 29470 29545 29547
+ 29489 1
+ 29488 29539
= 29549 29550
* 127 24499
* 17 29552
+ 29553 5
+ 29554 1
+ 29553 8
= 29555 29556
all 29557
spec 23 29469 3269
spec 29558 7319 29559
spec 29551 5 29560
subst 29513 29515 29471 29548 29561
refl 29508
law 29563
subst 29512 29507 29471 29562 29564
+ 29490 1
+ 3332 29549
= 29566 29567
+ 3344 5
+ 29569 1
+ 3344 8
= 29570 29571
all 29572
spec 23 29467 3269
spec 29573 29481 29574
spec 29568 5 29575
subst 29506 29508 29472 29565 29576
refl 29502
law 29578
subst 29505 29501 29472 29577 29579
+ 29491 1
+ 12589 29566
= 29581 29582
spec 12994 29482 12995
spec 29583 5 29584
subst 29500 29502 29473 29580 29585
refl 29496
law 29587
subst 29499 29495 29473 29586 29588
+ 29492 1
+ 9612 29581
= 29590 29591
spec 14181 29483 14182
spec 29592 5 29593
subst 29494 29496 29474 29589 29594
= 29478 42
= 29477 1
+ 29467 17
+ 64 29598
* 29599 2830
+ 3332 112
+ 9612 29601
* 29602 3586
= 29603 1
+ 64 12549
+ 29605 29482
+ 9612 12589
+ 29607 1
+ 9612 12618
= 29608 29609
spec 14181 12549 14182
spec 29610 29482 29611
* 64 2830
* 29598 2830
+ 29613 29614
* 9612 3586
* 29601 3586
+ 29616 29617
= 29618 1
+ 29605 29614
+ 29607 29617
= 29621 29608
= 29617 1
+ 29467 29469
+ 29624 7319
+ 3332 29488
+ 29626 1
+ 3332 29518
= 29627 29628
spec 29573 29469 29574
spec 29629 7319 29630
* 29467 2830
+ 29632 7328
* 3332 3586
+ 29634 7329
= 29635 1
+ 29624 7328
+ 29626 7329
= 29638 29627
refl 29637
law 29640
subst 29639 7328 7319 7339 29641
= 29635 8139
= 29634 1
* 29467 51
* 29467 112
+ 29645 29646
* 3332 127
+ 3374 29648
= 29649 1
+ 29467 29646
+ 3332 29648
= 29652 29511
= 29648 1
* 7318 112
* 1 29655
* 3331 127
* 5 29657
= 29658 59
* 112 3508
= 14826 29660
spec 14603 112 14604
spec 29661 112 29662
refl 29656
law 29664
subst 29659 29655 29468 29663 29665
* 3332 1
* 5 14826
= 29667 29668
spec 85 7318 13082
spec 29669 112 29670
subst 29654 29656 29469 29666 29671
refl 29651
law 29673
subst 29653 29646 29469 29672 29674
+ 1 29648
= 29649 29676
spec 53 29467 3269
refl 29647
law 29679
subst 29677 29645 29467 29678 29680
subst 29650 29651 29624 29675 29681
* 3332 231
+ 3374 29667
= 29683 29684
* 3344 8
* 3344 5
+ 29687 3394
= 29686 29688
all 29689
spec 74 29467 3269
spec 29690 51 29691
spec 29685 112 29692
subst 29644 29647 29624 29682 29693
refl 29633
law 29695
subst 29643 29632 29624 29694 29696
subst 29636 29637 29625 29642 29697
* 29601 1
+ 29667 253
= 29699 29700
* 29569 1
+ 3394 59
= 29702 29703
all 29704
spec 80 29467 3269
spec 29705 17 29706
spec 29701 2830 29707
subst 29623 29633 29625 29698 29708
subst 29623 29625 29482 29631 29709
refl 29620
law 29711
subst 29622 29614 29482 29710 29712
+ 1 29617
= 29618 29714
= 29616 1
* 64 51
+ 29717 13216
* 9612 51
+ 29719 13219
= 29720 1
+ 64 13216
+ 9612 13219
= 29723 13291
refl 29722
law 29725
subst 29724 13216 12549 13261 29726
+ 1 13219
= 29720 29728
spec 53 64 3269
refl 29718
law 29731
subst 29729 29717 64 29730 29732
subst 29721 29722 29605 29727 29733
* 9612 231
+ 29719 13257
= 29735 29736
spec 14144 51 14145
spec 29737 112 29738
subst 29716 29718 29605 29734 29739
refl 29615
law 29741
subst 29715 29613 29605 29740 29742
subst 29619 29620 29606 29713 29743
* 29602 1
+ 13257 29699
= 29745 29746
spec 13273 29598 13274
spec 29747 2830 29748
subst 29604 29615 29606 29744 29749
subst 29604 29606 29484 29612 29750
* 29599 298
* 29602 576
= 29753 29745
refl 29752
law 29755
subst 29754 298 2830 7363 29756
= 29477 7682
= 29476 1
+ 64 29467
+ 29760 17
+ 9612 3332
+ 29762 1
+ 9612 29511
= 29763 29764
spec 14181 29467 14182
spec 29765 17 29766
= 29476 5834
= 29475 1
* 1 29521
* 5 25
+ 9612 59
= 29771 29772
spec 73 5 28988
spec 29773 7318 29774
= 29475 59
= 29463 1
= 29463 42
refl 460
law 29779
subst 29778 363 7318 7407 29780
subst 29777 13269 29521 29535 29781
refl 463
law 29783
subst 29776 460 29521 29782 29784
subst 29769 29770 29760 29775 29785
refl 464
law 29787
subst 29768 463 29760 29786 29788
subst 29759 29761 29599 29767 29789
refl 465
law 29791
subst 29758 464 29599 29790 29792
subst 29597 29752 29600 29757 29793
subst 29597 29600 29484 29751 29794
refl 466
law 29796
subst 29596 465 29484 29795 29797
subst 29480 29485 29474 29595 29798
subst 29479 466 29474 29799 29797
+ 29469 29521
+ 29467 29801
+ 12549 29802
+ 64 29803
+ 17 29804
+ 17 3331
+ 29488 29806
+ 3332 29807
+ 12589 29808
+ 9612 29809
+ 112 29810
= 29811 1
+ 17 29803
+ 64 29813
+ 112 29809
+ 9612 29815
= 29816 13291
= 29815 1
+ 17 29802
+ 12549 29819
+ 112 29808
+ 12589 29821
= 29822 12618
= 29821 1
+ 17 29801
+ 29467 29825
+ 112 29807
+ 3332 29827
= 29828 29511
= 29827 1
+ 29469 29522
+ 112 29806
+ 29488 29832
= 29833 29518
refl 29831
law 29835
subst 29834 29522 29470 29527 29836
+ 112 29518
+ 29488 113
= 29838 29839
spec 7391 29469 7392
spec 29840 29521 29841
subst 29830 29831 29471 29837 29842
refl 29826
law 29844
subst 29829 29825 29471 29843 29845
+ 112 29511
+ 3332 113
= 29847 29848
spec 7391 29467 7392
spec 29849 29801 29850
subst 29824 29826 29472 29846 29851
refl 29820
law 29853
subst 29823 29819 29472 29852 29854
+ 112 12618
+ 12589 113
= 29856 29857
spec 7391 12549 7392
spec 29858 29802 29859
subst 29818 29820 29473 29855 29860
refl 29814
law 29862
subst 29817 29813 29473 29861 29863
+ 112 13291
+ 9612 113
= 29865 29866
spec 7391 64 7392
spec 29867 29803 29868
subst 29812 29814 29474 29864 29869
= 29465 113
= 29464 1
+ 1 906
+ 51 29873
* 29874 29521
+ 5 3502
+ 51 29876
* 29877 29806
= 29878 1
+ 12549 29624
+ 64 29880
+ 29521 29881
+ 12589 29626
+ 9612 29883
+ 29806 29884
= 29885 1
+ 29469 7318
+ 29467 29887
+ 12549 29888
+ 64 29889
+ 5 29890
+ 29488 3331
+ 3332 29892
+ 12589 29893
+ 9612 29894
+ 17 29895
= 29896 1
+ 5 29889
+ 64 29898
+ 17 29894
+ 9612 29900
= 29901 13291
= 29900 1
+ 5 29888
+ 12549 29904
+ 17 29893
+ 12589 29906
= 29907 12618
= 29906 1
+ 5 29887
+ 29467 29910
+ 17 29892
+ 3332 29912
= 29913 29511
+ 17 29518
+ 29488 25
= 29915 29916
spec 22722 29469 22723
spec 29917 7318 29918
refl 29911
law 29920
subst 29914 29910 29801 29919 29921
+ 17 29511
+ 3332 25
= 29923 29924
spec 22722 29467 22723
spec 29925 29887 29926
subst 29909 29911 29802 29922 29927
refl 29905
law 29929
subst 29908 29904 29802 29928 29930
+ 17 12618
+ 12589 25
= 29932 29933
spec 22722 12549 22723
spec 29934 29888 29935
subst 29903 29905 29803 29931 29936
refl 29899
law 29938
subst 29902 29898 29803 29937 29939
+ 17 13291
+ 9612 25
= 29941 29942
spec 22722 64 22723
spec 29943 29889 29944
subst 29897 29899 29804 29940 29945
+ 7318 29881
+ 5 29947
+ 3331 29884
+ 17 29949
= 29950 25
= 29949 1
+ 7318 29880
+ 64 29953
+ 3331 29883
+ 9612 29955
= 29956 13291
= 29955 1
+ 7318 29624
+ 12549 29959
+ 3331 29626
+ 12589 29961
= 29962 12618
= 29961 1
+ 7318 29469
+ 29467 29965
+ 3331 29488
+ 3332 29967
= 29968 29511
spec 29533 29469 29534
refl 29966
law 29971
subst 29969 29965 29887 29970 29972
+ 3331 29511
+ 3332 29532
= 29974 29975
+ 3343 8
+ 3343 1
+ 5 29978
= 29977 29979
all 29980
spec 34 7318 3269
spec 29981 29467 29982
spec 29976 29469 29983
subst 29964 29966 29888 29973 29984
refl 29960
law 29986
subst 29963 29959 29888 29985 29987
+ 3331 12618
+ 12589 29532
= 29989 29990
spec 29981 12549 29982
spec 29991 29624 29992
subst 29958 29960 29889 29988 29993
refl 29954
law 29995
subst 29957 29953 29889 29994 29996
+ 3331 13291
+ 9612 29532
= 29998 29999
spec 29981 64 29982
spec 30000 29880 30001
subst 29952 29954 29890 29997 30002
refl 29948
law 30004
subst 29951 29947 29890 30003 30005
+ 29806 1
+ 17 29532
= 30007 30008
spec 4104 7318 4105
spec 30009 29881 30010
subst 29886 29948 29891 30006 30011
subst 29886 29891 29804 29946 30012
* 51 29521
* 29873 29521
+ 30014 30015
* 51 29806
* 29876 29806
+ 30017 30018
= 30019 1
+ 29521 30015
+ 29806 30018
= 30022 30007
= 30018 1
+ 12549 29469
+ 29760 30025
+ 12589 29488
+ 29762 30027
= 30028 1
+ 29467 30025
+ 64 30030
+ 3332 30027
+ 9612 30032
= 30033 13291
+ 3332 12618
+ 12589 29511
= 30035 30036
+ 5 3381
= 29571 30038
all 30039
spec 34 29467 3269
spec 30040 12549 30041
spec 30037 29469 30042
refl 30031
law 30044
subst 30034 30030 29880 30043 30045
spec 29765 30025 29766
subst 30029 30031 29881 30046 30047
* 906 29521
+ 29770 30049
* 5 29806
* 3502 29806
+ 30051 30052
= 30053 1
+ 29760 30049
+ 29762 30052
= 30056 29763
= 30052 1
* 906 5
* 906 7318
+ 30059 30060
* 3502 17
* 3502 3331
+ 30062 30063
= 30064 1
+ 12549 30060
+ 12589 30063
= 30067 12618
= 30063 1
* 112 7318
* 1 30070
* 127 3331
* 5 30072
= 30073 59
= 30072 1
* 363 112
* 3591 127
= 30077 3522
refl 30076
law 30079
subst 30078 363 7318 7407 30080
= 1 30077
* 3591 1
* 127 253
= 30083 30084
spec 3537 17 3538
spec 30085 112 30086
subst 30082 30076 30070 30087 30080
subst 30075 30076 29655 30081 30088
subst 30075 29655 29468 29663 30089
refl 30071
law 30091
subst 30074 30070 29468 30090 30092
* 3502 1
* 5 3508
= 30094 30095
spec 85 112 13082
spec 30096 7318 30097
subst 30069 30071 29469 30093 30098
refl 30066
law 30100
subst 30068 30060 29469 30099 30101
+ 1 30063
= 30064 30103
= 30062 1
* 1 148
* 5 146
= 30107 59
refl 30106
law 30109
subst 30108 148 3330 3525 30110
spec 30096 5 30097
subst 30105 30106 12549 30111 30112
refl 30061
law 30114
subst 30104 30059 12549 30113 30115
subst 30065 30066 30025 30102 30116
* 3502 25
+ 30062 30094
= 30118 30119
* 3504 8
* 3504 5
+ 30122 20007
= 30121 30123
all 30124
spec 74 906 3269
spec 30125 5 30126
spec 30120 7318 30127
subst 30058 30061 30025 30117 30128
refl 30055
law 30130
subst 30057 30049 30025 30129 30131
+ 1 30052
= 30053 30133
refl 30050
law 30135
subst 30134 29770 29760 29775 30136
subst 30054 30055 30026 30132 30137
* 29876 1
+ 59 30094
= 30139 30140
spec 79 906 7414
spec 30141 29521 30142
subst 30024 30050 30026 30138 30143
subst 30024 30026 29881 30048 30144
refl 30021
law 30146
subst 30023 30015 29881 30145 30147
+ 1 30018
= 30019 30149
= 30017 1
* 51 7318
+ 734 30152
* 51 3331
+ 937 30154
= 30155 1
+ 5 30152
+ 17 30154
= 30158 25
spec 56 7318 3269
refl 30157
law 30161
subst 30159 30152 7318 30160 30162
+ 1 30154
= 30155 30164
refl 30153
law 30166
subst 30165 734 5 4120 30167
subst 30156 30157 29521 30163 30168
spec 25978 7318 25979
subst 30151 30153 29521 30169 30170
refl 30016
law 30172
subst 30150 30014 29521 30171 30173
subst 30020 30021 29882 30148 30174
* 29877 1
+ 55 30139
= 30176 30177
spec 3617 29873 3618
spec 30178 29521 30179
subst 29879 30016 29882 30175 30180
subst 29879 29882 29804 30013 30181
* 29874 460
* 29877 29463
= 30184 30176
refl 30183
law 30186
subst 30185 460 29521 29782 30187
* 1 29463
= 29464 30189
= 681 1
+ 29873 51
+ 29876 51
= 30193 1
+ 51 906
+ 1 30195
spec 7443 906 7445
+ 906 51
+ 1 30198
+ 3502 51
+ 5 30200
= 30201 8
+ 3502 1
= 30203 20398
spec 15 906 3269
spec 30204 51 30205
refl 30199
law 30207
subst 30202 30198 30195 30206 30208
+ 29876 1
+ 5 30203
= 30210 30211
spec 22 906 7455
spec 30212 51 30213
subst 30194 30199 30196 30209 30214
subst 30194 30196 29874 30197 30215
s 29873
= 1 30193
+ 29873 0
s 30219
+ 29876 0
s 30221
= 30222 193
add0 29873
law 30224
refl 30220
law 30226
subst 30223 30219 29873 30225 30227
addS 29873 0
law 30229
subst 30194 30220 30217 30228 30230
refl 30192
law 30232
subst 30218 30192 30217 30231 30233
= 681 193
= 583 1
* 2830 1
* 3586 5
= 30238 1
+ 55 253
+ 734 3544
= 30241 1
+ 1 253
+ 5 3544
= 30244 8
spec 3523 1 3524
refl 30243
law 30247
subst 30245 253 906 30246 30248
+ 1 3544
= 30241 30250
refl 30240
law 30252
subst 30251 55 1 7242 30253
subst 30242 30243 29873 30249 30254
* 3586 1
+ 55 3508
= 30256 30257
spec 3617 112 3618
spec 30258 1 30259
subst 30239 30240 29873 30255 30260
= 583 64
refl 303
law 30263
subst 30262 298 2830 7363 30264
subst 30236 30237 29873 30261 30265
refl 459
law 30267
subst 30235 303 29873 30266 30268
subst 30191 30217 30192 30234 30269
subst 30191 30192 29874 30216 30270
refl 461
law 30272
subst 30190 459 29874 30271 30273
subst 29872 30183 29875 30188 30274
subst 29872 29875 29804 30182 30275
refl 462
law 30277
subst 29871 461 29804 30276 30278
subst 29466 29805 29474 29870 30279
subst 29466 29474 466 29800 30280
gen 30281
gen 30282
gen 30283
gen 30284
mp 471 29462 30285
intro 30286
imp 438 28401
all 30288
imp 30289 89
all 30290
imp 30291 89
imp 204 30292
all 30293
spec 30293 1 3269
spec 92 1 3269
mp 92 30295 30296
intro 30297
imp 302 28401
all 30299
imp 30300 89
all 30301
imp 30302 89
imp 394 30303
imp 30293 30304
all 30305
imp 2772 449
all 30307
imp 30308 89
all 30309
imp 30310 89
imp 97 30311
ind 30293
* 6 112
s 30314
* 30315 1
* 318 0
s 30317
= 30316 30318
imp 30319 89
all 30320
imp 30321 89
imp 2772 30322
all 30323
spec 30309 0 3269
spec 181 1 3269
imp 97 186
imp 752 30327
all 9234
spec 125 193 3269
spec 30329 0 30330
spec 30328 1 30331
mp 2772 30332 3269
spec 97 1 3269
mp 97 30333 30334
mp 180 30326 30335
intro 30336
dne 30337
intro 30338
gen 30339
mp 30324 30325 30340
intro 30341
intro 30342
mp 30312 30313 30343
spec 27666 5 27667
mp 102 30345 27669
mp 394 30346 3269
mp 204 3269 30347
* 27208 17
s 30349
= 28409 30350
imp 30351 89
all 30352
imp 30353 89
imp 9055 30354
all 30355
imp 30356 89
all 30357
imp 30358 89
* 399 5
= 30360 28576
imp 30361 89
all 30362
imp 30363 89
imp 30364 89
all 30365
* 529 5
= 30367 28587
imp 30368 89
all 30369
imp 30370 89
imp 30371 89
all 30372
imp 30373 89
imp 8983 30374
imp 8810 30375
imp 27206 30376
imp 6049 30377
imp 7303 27252
imp 244 30379
all 30380
* 700 5
s 28612
= 30382 30383
imp 30384 89
all 30385
imp 30386 89
imp 30387 89
all 30388
imp 30389 89
imp 394 30390
imp 6304 30391
imp 30381 30392
imp 1442 30393
all 30394
= 59 705
imp 30396 89
all 30397
imp 30398 89
imp 378 30399
imp 244 30400
all 30401
* 1473 5
* 18776 1
s 30404
= 30403 30405
imp 30406 89
all 30407
imp 30408 89
imp 30409 89
all 30410
imp 30411 89
imp 394 30412
imp 390 30413
imp 30402 30414
imp 18913 30415
all 30416
all 30417
spec 415 112 3269
spec 30418 17 30419
spec 30395 17 30420
spec 30378 5 30421
mp 374 30422 3269
mp 386 30423 3269
spec 92 17 3269
mp 8754 30424 30425
mp 1494 30426 3269
= 7 578
imp 30428 89
all 30429
imp 30430 89
* 21660 17
s 30432
= 28713 30433
imp 30434 89
all 30435
imp 30436 89
imp 30431 30437
all 30438
imp 30439 89
all 30440
imp 30441 89
= 7 804
imp 30443 89
all 30444
imp 30445 89
* 24010 1
* 21698 17
s 30448
= 30447 30449
imp 30450 89
all 30451
imp 30452 89
imp 30446 30453
all 30454
imp 30455 89
all 30456
imp 30457 89
* 127 30433
+ 30459 17
* 21660 30460
s 30461
= 28713 30462
imp 30463 89
all 30464
imp 30465 89
imp 30431 30466
all 30467
* 17 28576
+ 30469 1
spec 30456 30470 3269
* 1473 1
= 30472 5
imp 30473 89
all 30474
imp 30475 89
s 28786
* 28458 30477
* 112 30477
+ 30479 5
* 27208 30480
s 30481
= 1 30462
* 21660 1
s 30484
* 127 30485
+ 30486 1
* 21660 30487
s 30488
* 28685 30485
= 30489 30490
* 21698 1
s 30492
* 5 30493
+ 30494 1
* 21698 30495
s 30496
* 21698 5
s 30498
* 30499 30493
= 30497 30500
all 30501
spec 426 27208 3269
spec 30502 112 30503
spec 30491 5 30504
refl 30482
law 30506
subst 30483 30482 30478 30505 30507
imp 9056 89
* 28685 30433
= 28713 30510
imp 30511 89
all 30512
imp 30513 89
* 21698 379
s 30515
= 30472 30516
imp 30517 89
all 30518
imp 30519 89
* 30516 5
= 30472 30521
imp 30522 89
all 30523
imp 30524 89
imp 30520 30525
= 28644 17
imp 30527 89
all 30528
imp 30529 89
= 28644 69
imp 30531 89
all 30532
imp 30533 89
imp 30530 30534
all 30535
* 193 527
s 30537
spec 264 30538 3269
spec 30536 28458 30539
spec 30526 30477 30540
= 7 379
imp 30542 89
all 30543
imp 30544 89
= 30447 30516
imp 30546 89
all 30547
imp 30548 89
imp 28712 30549
spec 30550 1 3269
spec 209 127 28356
spec 267 1 3269
spec 266 127 30553
mp 30431 30554 3269
mp 8363 30552 30555
mp 30509 30556 3269
mp 30545 30551 30557
mp 28717 30541 30558
mp 30514 3269 30559
intro 30560
* 21698 112
s 30562
* 30516 30563
= 30447 30564
imp 30565 89
all 30566
imp 30567 89
subst 9012 1 127 3269 9065
* 804 705
s 30570
* 30571 1
= 30572 5
imp 30573 89
all 30574
imp 30575 89
* 30477 28458
= 1 30510
* 28685 1
* 1 28685
= 30579 30580
spec 66 28458 3269
spec 30581 30477 30582
refl 30478
law 30584
subst 30578 30478 30577 30583 30585
* 18746 1
= 30587 30433
imp 30588 89
all 30589
imp 30590 89
= 30572 30563
imp 30592 89
all 30593
imp 30594 89
* 30563 5
= 30572 30596
imp 30597 89
all 30598
imp 30599 89
imp 30595 30600
* 1704 972
s 30602
* 30603 1
= 30604 17
imp 30605 89
all 30606
imp 30607 89
= 30604 69
imp 30609 89
all 30610
imp 30611 89
imp 30608 30612
all 30613
spec 264 1024 3269
spec 30614 30477 30615
spec 30601 28458 30616
* 1024 17
= 30618 30477
spec 30589 17 3269
mp 30619 30620 3269
intro 30621
mp 30591 30617 30622
subst 30576 30577 30478 30586 30623
subst 30568 127 1 30569 30624
mp 30514 3269 30625
intro 30626
mp 30509 30561 30627
intro 30628
dne 30629
subst 30476 30478 30482 30508 30630
intro 30631
gen 30632
mp 30468 30471 30633
intro 30634
mp 30458 3269 30635
intro 30636
gen 30637
mp 30363 3269 30638
intro 30639
dne 30640
mp 30442 3269 30641
intro 30642
gen 30643
mp 30366 30427 30644
intro 30645
dne 30646
mp 30359 3269 30647
intro 30648
gen 30649
mp 30291 30348 30650
intro 30651
dne 30652
intro 30653
intro 30654
gen 30655
mp 30306 30344 30656
mp 30294 30298 30657
intro 30658
intro 30659
gen 30660
gen 30661
mp 458 30287 30662
intro 30663
s 148
* 17 30665
+ 30666 5
* 112 30667
s 30668
= 30669 1
* 5 5777
* 1 30671
+ 3583 9612
+ 30672 30673
+ 51 30674
s 363
* 30676 30665
= 1 30677
= 30677 1
+ 51 9612
+ 51 3583
* 30680 30681
+ 51 7318
+ 51 3330
* 30683 30684
= 30685 1
+ 30672 9612
+ 30681 30687
* 5 29468
+ 30689 7318
+ 30684 30690
= 30691 1
+ 3583 30687
+ 51 30693
+ 3330 30690
+ 51 30695
= 30696 231
+ 30689 1
+ 3330 30698
+ 30689 7325
= 30699 30700
+ 3342 8
+ 5 3352
= 30702 30703
all 30704
spec 34 3583 3269
spec 30705 30672 30706
spec 30701 9612 30707
refl 30694
law 30709
subst 30697 30693 30674 30708 30710
+ 30684 1
+ 51 7325
= 30712 30713
spec 11636 3583 11637
spec 30714 30687 30715
subst 30692 30694 30675 30711 30716
* 51 30681
* 9612 30681
+ 30718 30719
* 51 30684
* 7318 30684
+ 30721 30722
= 30723 1
+ 30681 30719
+ 30684 30722
= 30726 30712
= 30722 1
+ 9612 30672
+ 1 7318
= 14843 30730
spec 15 9612 3269
spec 30731 30672 30732
* 9612 3583
+ 29719 30734
* 7318 51
* 7318 3330
+ 30736 30737
= 30738 1
+ 9612 30734
+ 7318 30737
= 30741 14843
= 30737 1
* 1 5777
* 5 30744
* 5 1127
* 17 30746
= 30747 1
* 64 5777
spec 13259 5777 13260
* 59 5777
* 69 1127
* 1 1127
= 30752 30753
refl 30751
law 30755
subst 30754 59 64 13303 30756
= 1 30752
spec 84 5777 13308
subst 30758 30751 30745 30759 30756
subst 30748 30751 30749 30757 30760
subst 30748 30749 30672 30750 30761
* 17 3583
* 5 30763
* 112 3330
* 17 30765
= 30766 70
= 30765 1
* 3583 17
* 3330 1
* 5 253
= 30770 30771
spec 85 17 13082
spec 30772 17 30773
* 70 17
* 148 112
= 30776 906
refl 30775
law 30778
subst 30777 70 3583 5846 30779
= 1 30776
spec 14603 1 14604
spec 3513 17 30782
subst 30781 30775 30763 30783 30779
subst 30768 30775 30769 30780 30784
subst 30768 30769 30744 30774 30785
refl 30764
law 30787
subst 30767 30763 30744 30786 30788
spec 9667 3583 9668
subst 30743 30764 30745 30789 30790
subst 30743 30745 30672 30762 30791
refl 30740
law 30793
subst 30742 30734 30672 30792 30794
+ 1 30737
= 30738 30796
spec 53 9612 3269
refl 30735
law 30799
subst 30797 29719 9612 30798 30800
subst 30739 30740 30729 30795 30801
* 7318 231
+ 30736 9665
= 30803 30804
* 3331 8
+ 3493 14826
= 30806 30807
all 30808
spec 74 9612 3269
spec 30809 51 30810
spec 30805 3583 30811
subst 30728 30735 30729 30802 30812
subst 30728 30729 30687 30733 30813
refl 30725
law 30815
subst 30727 30719 30687 30814 30816
+ 1 30722
= 30723 30818
= 30721 1
* 51 3583
+ 18155 30821
+ 18155 3702
= 30823 1
+ 51 30821
+ 51 3702
= 30826 231
spec 56 3583 3269
refl 30825
law 30829
subst 30827 30821 3583 30828 30830
+ 1 3702
= 30823 30832
refl 30822
law 30834
subst 30833 18155 51 18218 30835
subst 30824 30825 30681 30831 30836
spec 21950 3583 21951
subst 30820 30822 30681 30837 30838
refl 30720
law 30840
subst 30819 30718 30681 30839 30841
subst 30724 30725 30688 30817 30842
* 30683 1
+ 55 9665
= 30844 30845
spec 3617 9612 3618
spec 30846 30681 30847
subst 30686 30720 30688 30843 30848
subst 30686 30688 30675 30717 30849
* 30680 417
* 30683 30665
= 30852 30844
= 30665 1
+ 3583 51
+ 1 3330
= 7325 30856
spec 15 3583 3269
spec 30857 51 30858
s 3583
+ 3330 51
= 1 30861
= 30861 1
+ 3583 0
s 30864
+ 3330 0
s 30866
= 30867 193
add0 3583
law 30869
refl 30865
law 30871
subst 30868 30864 3583 30870 30872
addS 3583 0
law 30874
subst 30863 30865 30860 30873 30875
refl 30855
law 30877
subst 30862 30855 30860 30876 30878
= 30665 193
refl 417
law 30881
subst 30880 70 3583 5846 30882
subst 30854 30860 30855 30879 30883
subst 30854 30855 30681 30859 30884
refl 30851
law 30886
subst 30853 417 30681 30885 30887
* 1 30665
= 30677 30889
= 30676 1
+ 9612 51
spec 30731 51 30732
s 9612
+ 7318 51
= 1 30895
= 30895 1
+ 9612 0
s 30898
+ 7318 0
s 30900
= 30901 193
add0 9612
law 30903
refl 30899
law 30905
subst 30902 30898 9612 30904 30906
addS 9612 0
law 30908
subst 30897 30899 30894 30907 30909
refl 30892
law 30911
subst 30896 30892 30894 30910 30912
= 30676 193
refl 422
law 30915
subst 30914 69 9612 9658 30916
subst 30891 30894 30892 30913 30917
subst 30891 30892 30680 30893 30918
refl 423
law 30920
subst 30890 422 30680 30919 30921
subst 30679 30851 30682 30888 30922
subst 30679 30682 30675 30850 30923
subst 30678 423 30675 30924 30921
+ 30674 51
+ 3330 7318
+ 30689 30927
+ 30928 51
= 30929 1
+ 51 30673
+ 30672 30931
+ 30689 231
+ 51 30698
= 30933 30934
* 17 29487
+ 30936 8
+ 30936 1
+ 5 30938
= 30937 30939
all 30940
spec 34 30672 3269
spec 30941 51 30942
spec 30935 30673 30943
+ 30673 51
+ 30672 30945
+ 30927 51
+ 30689 30947
= 30948 30698
= 30947 1
+ 3583 30680
+ 3330 231
= 30952 30713
spec 30705 51 30706
spec 30953 9612 30954
+ 3583 30892
+ 3330 30895
= 30957 7325
refl 30956
law 30959
subst 30958 30892 30680 30893 30960
+ 30927 1
+ 3330 14843
= 30962 30963
+ 3342 5
+ 30965 1
= 30966 30702
all 30967
spec 23 3583 3269
spec 30968 9612 30969
spec 30964 51 30970
subst 30950 30956 30951 30961 30971
subst 30950 30951 30931 30955 30972
refl 30946
law 30974
subst 30949 30945 30931 30973 30975
+ 30928 1
+ 30689 30962
= 30977 30978
+ 30936 5
+ 30980 1
= 30981 30937
all 30982
spec 23 30672 3269
spec 30983 30673 30984
spec 30979 51 30985
subst 30930 30946 30932 30976 30986
subst 30930 30932 30675 30944 30987
s 30674
= 1 30929
+ 30674 0
s 30991
+ 30928 0
s 30993
= 30994 193
add0 30674
law 30996
refl 30992
law 30998
subst 30995 30991 30674 30997 30999
addS 30674 0
law 31001
subst 30930 30992 30989 31000 31002
refl 30926
law 31004
subst 30990 30926 30989 31003 31005
= 30669 193
= 30668 1
* 1 9612
+ 31009 5
+ 1 31010
* 17 31011
* 5 7318
+ 31013 17
+ 5 31014
* 112 31015
= 31016 1
* 17 31010
+ 70 31018
* 112 31014
+ 148 31020
= 31021 1
+ 3583 31018
+ 3330 31020
= 31024 7325
= 31020 1
* 17 31009
+ 31027 69
* 112 31013
+ 31029 363
= 31030 1
+ 30672 69
+ 30689 363
= 31033 30698
refl 31032
law 31035
subst 31034 69 9612 9658 31036
+ 1 363
= 31030 31038
= 31029 1
* 17 9612
* 1 31041
* 5 30070
= 31043 59
= 30070 1
* 9612 17
spec 9667 17 9668
* 69 17
= 30076 906
refl 31048
law 31050
subst 31049 69 9612 9658 31051
= 1 30076
spec 14858 17 14859
subst 31053 31048 31041 31054 31051
subst 31045 31048 31046 31052 31055
subst 31045 31046 30671 31047 31056
refl 31042
law 31058
subst 31044 31041 30671 31057 31059
* 3583 9612
spec 30772 9612 30773
* 70 9612
* 148 7318
= 31064 29467
refl 31063
law 31066
subst 31065 70 3583 5846 31067
= 1 31064
spec 3513 9612 30782
subst 31069 31063 31027 31070 31067
subst 31040 31063 31061 31068 31071
subst 31040 31061 31042 31062 31072
subst 31040 31042 30672 31060 31073
refl 31028
law 31075
subst 31039 31027 30672 31074 31076
subst 31031 31032 30687 31037 31077
+ 31013 1
* 112 31079
+ 31029 253
= 31080 31081
spec 5714 31009 5715
spec 31082 5 31083
subst 31026 31028 30687 31078 31084
refl 31023
law 31086
subst 31025 31018 30687 31085 31087
+ 1 31020
= 31021 31089
refl 31019
law 31091
subst 31090 70 3583 5846 31092
subst 31022 31023 30693 31088 31093
spec 5714 1 5715
spec 6345 31010 31095
subst 31017 31019 30693 31094 31096
subst 31017 30693 30674 30708 31097
= 30668 253
= 30667 1
+ 31010 1
+ 31014 5
= 31102 1
+ 31009 13
+ 31013 8
+ 5 31079
= 31105 31106
* 17 3331
+ 31108 8
+ 31108 1
+ 5 31110
= 31109 31111
all 31112
spec 34 31009 3269
spec 31113 1 31114
spec 31107 5 31115
+ 31009 8
+ 31013 18
= 31118 31079
refl 31117
law 31120
subst 31119 8 13 29088 31121
+ 31014 1
+ 31013 25
= 31123 31124
+ 31108 5
+ 31126 1
= 31127 31109
all 31128
spec 23 31009 3269
spec 31129 5 31130
spec 31125 1 31131
subst 31103 31117 31104 31122 31132
subst 31103 31104 31011 31116 31133
= 30667 13
= 30666 1
* 5 30681
* 17 30684
= 31138 1
+ 5 31009
spec 22982 31009 22983
* 5 3583
+ 6327 31142
* 17 3330
+ 5690 31144
= 31145 1
+ 5 31142
+ 17 31144
= 31148 25
= 31144 1
* 64 17
spec 13259 17 13260
* 59 17
* 69 112
= 31154 906
refl 31153
law 31156
subst 31155 59 64 13303 31157
= 1 31154
spec 84 17 13308
subst 31159 31153 31142 31160 31157
subst 31150 31153 31151 31158 31161
subst 31150 31151 31009 31152 31162
refl 31147
law 31164
subst 31149 31142 31009 31163 31165
+ 1 31144
= 31145 31167
refl 31143
law 31169
subst 31168 6327 5 6332 31170
subst 31146 31147 31140 31166 31171
spec 6342 3583 6348
subst 31139 31143 31140 31172 31173
subst 31139 31140 31010 31141 31174
= 30666 70
refl 418
law 31177
subst 31176 417 30681 30885 31178
subst 31136 31137 31010 31175 31179
refl 419
law 31181
subst 31135 418 31010 31180 31182
subst 31100 31101 31011 31134 31183
refl 420
law 31185
subst 31099 419 31011 31184 31186
subst 31008 31012 30674 31098 31187
refl 421
law 31189
subst 31007 420 30674 31188 31190
subst 30670 30989 30926 31006 31191
subst 30670 30926 30675 30988 31192
subst 30670 30675 423 30925 31193
gen 31194
gen 31195
gen 31196
mp 427 30664 31197
intro 31198
* 17592 5
* 1024 1
s 31201
= 31200 31202
imp 31203 89
all 31204
imp 31205 89
imp 31206 89
all 31207
imp 31208 89
= 58 379
imp 31210 89
all 31211
spec 27205 193 3269
spec 235 1 3269
mp 235 31213 31214
imp 650 186
imp 27112 31216
spec 30329 17 30330
spec 31217 112 31218
+ 193 5
= 31220 17
spec 436 5 3269
+ 6 17
= 31223 1
+ 51 13
+ 168 5
= 1 31226
= 31226 1
+ 15821 5
= 31229 1
+ 51 18
= 31231 231
refl 7442
law 31233
subst 31232 8 13 29088 31234
+ 15821 1
= 31236 25692
spec 11636 5 11637
spec 31237 1 31238
subst 31230 7442 31225 31235 31239
= 31226 13
= 168 1
spec 22982 51 22983
= 1 15826
= 15826 1
= 15830 193
refl 5803
law 31247
subst 31246 5802 5 9480 31248
addS 5 0
law 31250
subst 31245 5803 6 31249 31251
refl 5789
law 31253
subst 31244 5789 6 31252 31254
subst 31242 5789 3613 31243 31255
refl 7
law 31257
subst 31241 6 3613 31256 31258
subst 31228 11634 31225 31240 31259
subst 31227 7 31225 31260 31258
+ 231 5
spec 11636 1 11637
spec 11635 5 31263
= 31223 42
refl 31220
law 31266
subst 31265 193 231 5816 31267
subst 31224 31262 31225 31264 31268
subst 31224 31225 7 31261 31269
subst 31224 7 17 3269 31270
mp 31221 31222 31271
intro 31272
mp 438 31219 31273
mp 1990 31274 3269
mp 8983 31215 31275
* 1195 5
s 30587
= 31277 31278
imp 31279 89
all 31280
imp 31281 89
imp 31282 89
all 31283
imp 31284 89
* 17592 1
* 17591 17591
* 17591 31287
s 31288
= 31286 31289
imp 31290 89
all 31291
= 231 17591
imp 31293 89
all 31294
imp 31295 89
spec 361 395 3269
spec 16593 379 16594
mp 6852 31298 16596
mp 1442 31299 3269
mp 31296 31297 31300
* 1073 5
s 30572
= 31302 31303
imp 31304 89
all 31305
imp 31306 89
imp 31307 89
all 31308
imp 31309 89
* 576 1194
* 7283 31311
+ 31312 5
* 1195 31313
= 31314 31278
imp 31315 89
all 31316
imp 31317 89
* 298 17591
* 2189 31319
+ 31320 1
spec 31308 31321 3269
* 17592 31321
* 1024 31320
s 31324
= 31323 31325
spec 31316 31320 3269
= 31314 1
* 17592 31320
+ 31329 31286
* 1195 31312
+ 31331 31277
= 31332 1
+ 31329 31289
* 1194 1194
* 1194 31335
s 31336
+ 31331 31337
= 31338 1
* 528 31320
s 31340
+ 31329 31341
* 18673 31312
s 31343
+ 31331 31344
= 31345 1
+ 17592 528
* 31347 31320
s 31348
+ 1195 18673
* 31350 31312
s 31351
* 1 31312
s 31353
= 31352 31354
= 1 18746
= 18746 1
+ 298 168
* 31358 527
s 31359
+ 576 298
* 31361 534
s 31362
= 31363 1
+ 17591 528
s 31365
= 1 31350
+ 1195 1
+ 1194 1
s 31369
= 31368 31370
spec 11 17591 3269
spec 31371 528 31372
refl 31347
law 31374
subst 31367 31347 31366 31373 31375
= 31363 193
* 31361 1
+ 586 303
= 31378 31379
+ 578 5
* 31381 1
+ 10751 59
= 31382 31383
all 31384
spec 80 298 3269
spec 31385 168 31386
spec 31380 527 31387
refl 31360
law 31389
subst 31377 31359 31365 31388 31390
subst 31364 31366 31347 31376 31391
s 10550
= 18746 31393
s 2210
= 1 31361
addS 298 17
law 31397
refl 31358
law 31399
subst 31396 31358 31395 31398 31400
= 578 193
+ 576 112
= 1 31403
refl 2210
law 31405
subst 31404 2210 127 3269 31406
refl 576
law 31408
subst 31402 127 2210 31407 31409
subst 3623 31395 31358 31401 31410
refl 1024
law 31412
subst 31394 576 31358 31411 31413
subst 31357 31360 31347 31392 31414
subst 31356 1024 31347 31415 31413
refl 31349
law 31417
subst 31355 31347 1024 31416 31418
+ 31329 31340
s 31420
+ 31331 31343
s 31422
= 31423 193
= 1 31351
* 31350 1
* 1195 1
* 18673 1
+ 31427 31428
= 31426 31429
+ 1073 5
* 31431 1
* 1073 1
+ 31433 59
= 31432 31434
all 31435
spec 80 17592 3269
spec 31436 528 31437
spec 31430 31320 31438
refl 31348
law 31440
subst 31425 31348 31420 31439 31441
refl 31421
law 31443
subst 31424 31420 31348 31442 31444
addS 31329 31340
law 31446
subst 31346 31421 31349 31445 31447
subst 31346 31349 31325 31419 31448
+ 31331 193
= 31338 31450
= 1 31343
= 31343 1
* 168 2189
* 527 31319
* 31454 31455
* 534 31311
* 1 31457
= 31458 31336
* 298 7283
= 1 31460
= 31460 1
* 298 1555
* 576 3244
= 31464 586
refl 31463
law 31466
subst 31465 1555 527 3269 31467
+ 31013 3330
+ 9612 31469
+ 5 31470
= 1 31464
= 31464 1
+ 5 9612
* 2830 31474
* 3586 7319
= 31476 1
+ 31474 31469
+ 7319 1
+ 17 14843
= 31479 31480
spec 4104 9612 4105
spec 31481 31469 31482
* 51 31474
* 112 31474
+ 31484 31485
* 51 7319
* 127 7319
+ 31487 31488
= 31489 1
+ 31474 31485
+ 7319 31488
= 31492 31479
= 31488 1
+ 3330 31013
= 3352 8144
spec 15 3330 3269
spec 31496 31013 31497
* 112 9612
+ 148 31499
* 127 7318
+ 146 31501
= 31502 1
+ 3330 31499
+ 3342 31501
= 31505 3352
= 31501 1
* 5 363
* 17 3591
= 31509 70
refl 31508
law 31511
subst 31510 363 7318 7407 31512
* 3330 17
spec 3510 17 3516
* 148 17
* 146 112
= 31517 906
refl 31516
law 31519
subst 31518 148 3330 3525 31520
= 1 31517
spec 3532 17 3539
subst 31522 31516 31499 31523 31520
subst 31507 31516 31514 31521 31524
subst 31507 31514 31508 31515 31525
subst 31507 31508 31013 31513 31526
refl 31504
law 31528
subst 31506 31499 31013 31527 31529
+ 1 31501
= 31502 31531
refl 31500
law 31533
subst 31532 148 3330 3525 31534
subst 31503 31504 31495 31530 31535
spec 4065 9612 4071
subst 31494 31500 31495 31536 31537
subst 31494 31495 31469 31498 31538
refl 31491
law 31540
subst 31493 31485 31469 31539 31541
+ 1 31488
= 31489 31543
= 31487 1
* 51 9612
+ 734 31546
+ 937 30152
= 31548 1
+ 5 31546
+ 17 30152
= 31551 25
spec 56 9612 3269
refl 31550
law 31554
subst 31552 31546 9612 31553 31555
+ 1 30152
= 31548 31557
refl 31547
law 31559
subst 31558 734 5 4120 31560
subst 31549 31550 31474 31556 31561
spec 25978 9612 25979
subst 31545 31547 31474 31562 31563
refl 31486
law 31565
subst 31544 31484 31474 31564 31566
subst 31490 31491 31478 31542 31567
spec 30258 31474 30259
subst 31477 31486 31478 31568 31569
subst 31477 31478 31471 31483 31570
* 2830 1555
* 3586 3244
= 31573 30256
= 3244 1
* 15821 5
* 2830 17
= 31577 1
+ 734 69
+ 937 363
= 31580 1
+ 5 69
+ 17 363
= 31583 25
refl 31582
law 31585
subst 31584 69 9612 9658 31586
= 31580 31038
refl 31579
law 31589
subst 31588 734 5 4120 31590
subst 31581 31582 31474 31587 31591
= 30237 30240
spec 3617 17 3618
spec 31593 5 31594
subst 31578 31579 31474 31592 31595
= 3244 3583
refl 1555
law 31598
subst 31597 168 15821 15843 31599
subst 31575 31576 31474 31596 31600
refl 31572
law 31602
subst 31574 1555 31474 31601 31603
* 1 3244
= 31464 31605
subst 31606 298 2830 7363 31467
subst 31473 31572 31475 31604 31607
subst 31473 31475 31471 31571 31608
subst 31472 31463 31471 31609 31467
* 15821 8120
* 2830 8122
= 31612 1
+ 9612 31013
+ 8120 31614
+ 7318 31108
+ 8122 31616
= 31617 1
+ 3330 31614
+ 5 31619
+ 3342 31616
+ 17 31621
= 31622 25
= 31621 1
+ 9612 31495
+ 3342 31108
+ 7318 31626
= 31627 14843
refl 31625
law 31629
subst 31628 31495 31469 31498 31630
+ 3342 14843
+ 7318 3352
= 31632 31633
+ 1520 1
+ 5 31635
= 3357 31636
all 31637
spec 34 3330 3269
spec 31638 9612 31639
spec 31634 31013 31640
subst 31624 31625 31470 31631 31641
refl 31620
law 31643
subst 31623 31619 31470 31642 31644
spec 8125 31614 8126
subst 31618 31620 31471 31645 31646
* 51 8120
* 17 8120
+ 31648 31649
* 51 8122
* 112 8122
+ 31651 31652
= 31653 1
+ 8120 31649
+ 8122 31652
= 31656 8123
= 31652 1
+ 69 31144
* 112 3342
+ 363 31660
= 31661 1
+ 9612 31144
+ 7318 31660
= 31664 14843
= 31660 1
* 9612 112
spec 9667 112 9668
* 363 127
= 31669 3522
refl 31154
law 31671
subst 31670 69 9612 9658 31672
= 1 31669
spec 14858 112 14859
subst 31674 31154 31144 31675 31672
subst 31666 31154 31667 31673 31676
subst 31666 31667 31013 31668 31677
refl 31663
law 31679
subst 31665 31144 31013 31678 31680
+ 1 31660
= 31661 31682
refl 31659
law 31684
subst 31683 69 9612 9658 31685
subst 31662 31663 31614 31681 31686
* 112 25
+ 363 253
= 31688 31689
spec 5714 5 5715
spec 31690 3330 31691
subst 31658 31659 31614 31687 31692
refl 31655
law 31694
subst 31657 31649 31614 31693 31695
+ 1 31652
= 31653 31697
= 31651 1
+ 734 3702
+ 937 3705
= 31701 1
+ 5 3702
+ 17 3705
= 31704 25
refl 31703
law 31706
subst 31705 3702 3330 3718 31707
+ 1 3705
= 31701 31709
refl 31700
law 31711
subst 31710 734 5 4120 31712
subst 31702 31703 8120 31708 31713
spec 25978 3330 25979
subst 31699 31700 8120 31714 31715
refl 31650
law 31717
subst 31698 31648 8120 31716 31718
subst 31654 31655 31615 31696 31719
spec 31593 8120 31594
subst 31613 31650 31615 31720 31721
subst 31613 31615 31471 31647 31722
* 15821 2189
* 2830 7283
= 31725 30237
= 7283 1
* 2830 5
* 3586 17
= 31729 1
+ 734 148
+ 937 146
= 31732 1
+ 5 148
+ 17 146
= 31735 25
refl 31734
law 31737
subst 31736 148 3330 3525 31738
+ 1 146
= 31732 31740
refl 31731
law 31742
subst 31741 734 5 4120 31743
subst 31733 31734 8120 31739 31744
spec 30258 5 30259
subst 31730 31731 8120 31745 31746
= 7283 3583
refl 2189
law 31749
subst 31748 298 2830 7363 31750
subst 31727 31728 8120 31747 31751
refl 31724
law 31753
subst 31726 2189 8120 31752 31754
* 1 7283
= 31460 31756
refl 31454
law 31758
subst 31757 168 15821 15843 31759
subst 31462 31724 31611 31755 31760
subst 31462 31611 31471 31723 31761
subst 31462 31471 31463 31610 31762
subst 31462 31463 17591 31468 31763
subst 31461 31454 17591 31764 31759
* 1194 1
= 31766 31336
= 1 31457
= 31457 1
* 527 298
* 31770 17591
* 534 576
* 31772 1194
* 1 1194
= 31773 31774
spec 10564 298 10565
refl 31771
law 31777
subst 31775 31770 17591 31776 31778
= 1 31773
* 31772 1
* 534 586
= 31781 31782
spec 10593 298 10594
spec 31783 17591 31784
subst 31780 31771 31455 31785 31778
subst 31769 31771 31287 31779 31786
refl 31455
law 31788
subst 31768 31455 31287 31787 31789
refl 31288
law 31791
subst 31767 31287 31455 31790 31792
subst 31459 17591 31454 31765 31793
* 7283 1
* 18673 31795
* 31460 9595
= 31796 31797
* 966 59
* 583 13565
= 31799 31800
all 31801
* 11905 59
* 879 70
= 31803 31804
all 31805
all 31806
spec 369 168 3269
spec 31807 527 31808
spec 31802 2189 31809
spec 31798 31319 31810
subst 31453 31456 31288 31794 31811
refl 31340
law 31813
subst 31452 31340 31288 31812 31814
refl 31334
law 31816
subst 31451 31288 31340 31815 31817
subst 31339 31342 31325 31449 31818
+ 31331 1
= 31332 31820
refl 31330
law 31822
subst 31821 31286 31289 3269 31823
subst 31333 31334 31325 31819 31824
+ 31312 1
* 1195 31826
+ 31331 31427
= 31827 31828
* 1073 8
+ 31302 31433
= 31830 31831
all 31832
spec 74 17592 3269
spec 31833 31320 31834
spec 31829 1 31835
subst 31328 31330 31325 31825 31836
mp 31326 31327 31837
intro 31838
mp 31318 31322 31839
intro 31840
mp 31310 3269 31841
intro 31842
gen 31843
mp 31292 31301 31844
intro 31845
dne 31846
mp 31285 3269 31847
intro 31848
gen 31849
mp 31212 31276 31850
intro 31851
dne 31852
mp 31209 3269 31853
intro 31854
gen 31855
mp 393 3269 31856
intro 31857
dne 31858
intro 31859
intro 31860
intro 31861
intro 31862
gen 31863
gen 31864
gen 31865
gen 31866
mp 416 31199 31867
intro 31868
* 3591 69
= 31870 1
* 112 83
* 112 69
* 127 31873
= 31874 1
* 112 13258
* 146 148
= 1 31877
spec 3532 70 3539
refl 365
law 31880
subst 31878 365 31876 31879 31881
= 31874 3508
= 31873 1
* 17 148
= 1 31885
= 31885 1
= 31885 70
refl 13258
law 31889
subst 31888 70 3583 5846 31890
subst 31887 31142 31009 31163 31891
subst 31886 13258 31009 31892 31890
* 17 64
= 31499 1
* 1 69
= 31508 59
refl 31896
law 31898
subst 31897 69 9612 9658 31899
* 3583 5
spec 30772 5 30773
* 70 5
= 31516 3583
refl 31903
law 31905
subst 31904 70 3583 5846 31906
= 1 31516
spec 3513 5 30782
subst 31908 31903 31894 31909 31906
subst 31895 31903 31901 31907 31910
subst 31895 31901 31896 31902 31911
subst 31895 31896 31009 31900 31912
= 31873 253
refl 83
law 31915
subst 31914 59 64 13303 31916
subst 31884 31894 31009 31913 31917
subst 31884 31009 13258 31893 31918
refl 31872
law 31920
subst 31883 83 13258 31919 31921
subst 31875 31876 365 31882 31922
spec 30085 59 30086
subst 31871 31872 365 31923 31924
gen 31925
gen 31926
gen 31927
gen 31928
mp 370 31869 31929
intro 31930
spec 352 1 3269
mp 244 31932 3269
* 17 5777
s 31934
= 1674 31935
imp 31936 89
all 31937
imp 31938 89
s 59
* 6 31940
= 31941 356
spec 31937 31940 3269
s 64
* 193 31944
* 1 1
* 1 31946
s 31947
= 31945 31948
subst 8274 5 193 3269 8305
* 6 5
s 31951
* 6485 31952
= 31953 1
+ 31946 31947
+ 31946 31955
+ 31946 31956
+ 1 31957
+ 1 31958
+ 1 31959
+ 51 31960
+ 51 31961
* 193 193
* 193 31963
s 31964
* 6 6
* 6 31966
s 31967
= 1 31968
= 31968 1
+ 31961 51
+ 354 355
+ 354 31972
+ 354 31973
+ 5 31974
+ 5 31975
+ 5 31976
+ 51 31977
+ 31978 51
= 31979 1
+ 31960 51
+ 51 31981
+ 31977 51
+ 51 31983
= 31984 231
= 31983 1
+ 51 31959
+ 1 31987
spec 7443 31959 7445
+ 31959 51
+ 1 31990
+ 31976 51
+ 5 31992
= 31993 8
= 31992 1
+ 51 31958
+ 1 31996
spec 7443 31958 7445
+ 31958 51
+ 1 31999
+ 31975 51
+ 5 32001
= 32002 8
= 32001 1
+ 51 31957
+ 1 32005
spec 7443 31957 7445
+ 31957 51
+ 1 32008
+ 31974 51
+ 5 32010
= 32011 8
= 32010 1
+ 51 31956
+ 31946 32014
+ 354 231
+ 354 1
+ 51 32017
= 32016 32018
+ 5777 8
+ 5777 1
+ 5 32021
= 32020 32022
all 32023
spec 34 31946 3269
spec 32024 51 32025
spec 32019 31956 32026
+ 31956 51
+ 31946 32028
+ 31973 51
+ 354 32030
= 32031 32017
= 32030 1
+ 51 31955
+ 31946 32034
spec 32019 31955 32026
+ 31955 51
+ 31946 32037
+ 31972 51
+ 354 32039
= 32040 32017
= 32039 1
+ 51 31947
+ 31946 32043
spec 32019 31947 32026
+ 31947 51
+ 31946 32046
+ 355 51
+ 354 32048
= 32049 32017
+ 355 1
+ 1 355
= 32051 32052
spec 15 31947 3269
spec 32053 51 32054
refl 32047
law 32056
subst 32050 32046 32043 32055 32057
+ 31972 1
+ 354 32051
= 32059 32060
+ 5777 5
+ 32062 1
= 32063 32020
all 32064
spec 23 31946 3269
spec 32065 31947 32066
spec 32061 51 32067
subst 32042 32047 32044 32058 32068
subst 32042 32044 32034 32045 32069
refl 32038
law 32071
subst 32041 32037 32034 32070 32072
+ 31973 1
+ 354 32059
= 32074 32075
spec 32065 31955 32066
spec 32076 51 32077
subst 32033 32038 32035 32073 32078
subst 32033 32035 32014 32036 32079
refl 32029
law 32081
subst 32032 32028 32014 32080 32082
+ 31974 1
+ 354 32074
= 32084 32085
spec 32065 31956 32066
spec 32086 51 32087
subst 32013 32029 32015 32083 32088
subst 32013 32015 32005 32027 32089
refl 32009
law 32091
subst 32012 32008 32005 32090 32092
+ 31975 1
+ 5 32084
= 32094 32095
spec 22 31957 7455
spec 32096 51 32097
subst 32004 32009 32006 32093 32098
subst 32004 32006 31996 32007 32099
refl 32000
law 32101
subst 32003 31999 31996 32100 32102
+ 31976 1
+ 5 32094
= 32104 32105
spec 22 31958 7455
spec 32106 51 32107
subst 31995 32000 31997 32103 32108
subst 31995 31997 31987 31998 32109
refl 31991
law 32111
subst 31994 31990 31987 32110 32112
+ 31977 1
+ 5 32104
= 32114 32115
spec 22 31959 7455
spec 32116 51 32117
subst 31986 31991 31988 32113 32118
subst 31986 31988 31961 31989 32119
refl 31982
law 32121
subst 31985 31981 31961 32120 32122
+ 31978 1
+ 51 32114
= 32124 32125
spec 11636 31960 11637
spec 32126 51 32127
subst 31980 31982 31962 32123 32128
s 31961
= 1 31979
+ 31961 0
s 32132
+ 31978 0
s 32134
= 32135 193
add0 31961
law 32137
refl 32133
law 32139
subst 32136 32132 31961 32138 32140
addS 31961 0
law 32142
subst 31980 32133 32130 32141 32143
refl 31971
law 32145
subst 32131 31971 32130 32144 32146
= 31968 193
= 31967 1
+ 1 31946
+ 1 32150
+ 51 32151
* 231 32152
+ 5 354
+ 5 32154
+ 51 32155
* 3613 32156
= 32157 1
+ 1 31956
+ 32152 32159
+ 5 31973
+ 32156 32161
= 32162 1
+ 32151 32159
+ 51 32164
+ 32155 32161
+ 51 32166
= 32167 231
= 32166 1
+ 32150 32159
+ 1 32170
+ 32154 32161
+ 5 32172
= 32173 8
= 32172 1
+ 31946 32159
+ 1 32176
+ 354 32161
+ 5 32178
= 32179 8
+ 354 8
+ 5 32017
= 32181 32182
spec 32024 1 32025
spec 32183 31956 32184
refl 32177
law 32186
subst 32180 32176 31958 32185 32187
+ 32154 1
= 32189 32182
spec 22 31946 7455
spec 32190 32159 32191
subst 32175 32177 31959 32188 32192
refl 32171
law 32194
subst 32174 32170 31959 32193 32195
+ 32155 1
+ 5 32189
= 32197 32198
spec 22 32150 7455
spec 32199 32159 32200
subst 32169 32171 31960 32196 32201
refl 32165
law 32203
subst 32168 32164 31960 32202 32204
+ 32156 1
+ 51 32197
= 32206 32207
spec 11636 32151 11637
spec 32208 32159 32209
subst 32163 32165 31961 32205 32210
* 51 32152
* 1 32152
+ 32212 32213
* 51 32156
* 5 32156
+ 32215 32216
= 32217 1
+ 32152 32213
+ 32156 32216
= 32220 32206
= 32216 1
* 1 32151
+ 52 32223
* 5 32155
+ 6327 32225
= 32226 1
+ 1 32223
+ 5 32225
= 32229 8
= 32225 1
* 1 32150
+ 31946 32232
* 5 32154
+ 354 32234
= 32235 32017
* 5 8
+ 354 59
= 32237 32238
spec 73 1 28988
spec 32239 31946 32240
refl 32233
law 32242
subst 32236 32232 31955 32241 32243
spec 32239 32150 32240
subst 32231 32233 31956 32244 32245
refl 32228
law 32247
subst 32230 32223 31956 32246 32248
+ 1 32225
= 32226 32250
refl 32224
law 32252
subst 32251 52 1 7240 32253
subst 32227 32228 32159 32249 32254
spec 29002 32151 29003
subst 32222 32224 32159 32255 32256
refl 32219
law 32258
subst 32221 32213 32159 32257 32259
+ 1 32216
= 32217 32261
= 32215 1
* 51 32151
+ 18155 32264
* 51 32155
+ 18155 32266
= 32267 1
+ 51 32264
+ 51 32266
= 32270 231
= 32266 1
* 51 32150
+ 55 32273
* 51 32154
+ 734 32275
= 32276 1
+ 1 32273
+ 5 32275
= 32279 8
= 32275 1
* 51 31946
+ 55 32282
* 51 354
+ 734 32284
= 32285 1
+ 1 32282
+ 5 32284
= 32288 8
spec 56 31946 3269
refl 32287
law 32291
subst 32289 32282 31946 32290 32292
+ 1 32284
= 32285 32294
refl 32283
law 32296
subst 32295 55 1 7242 32297
subst 32286 32287 32150 32293 32298
spec 3729 1 3730
spec 3728 31946 32300
subst 32281 32283 32150 32299 32301
refl 32278
law 32303
subst 32280 32273 32150 32302 32304
+ 1 32275
= 32276 32306
refl 32274
law 32308
subst 32307 55 1 7242 32309
subst 32277 32278 32151 32305 32310
spec 3728 32150 32300
subst 32272 32274 32151 32311 32312
refl 32269
law 32314
subst 32271 32264 32151 32313 32315
+ 1 32266
= 32267 32317
refl 32265
law 32319
subst 32318 18155 51 18218 32320
subst 32268 32269 32152 32316 32321
spec 21950 32151 21951
subst 32263 32265 32152 32322 32323
refl 32214
law 32325
subst 32262 32212 32152 32324 32326
subst 32218 32219 32160 32260 32327
spec 3617 1 3618
spec 3616 32152 32329
subst 32158 32214 32160 32328 32330
subst 32158 32160 31961 32211 32331
* 231 31963
* 3613 31966
= 32334 3614
= 31966 1
* 231 231
* 3613 3613
= 32338 1
+ 231 32150
spec 11635 32150 31263
* 1 231
+ 21948 32342
* 51 3613
* 5 3613
+ 32344 32345
= 32346 1
+ 231 32342
+ 3613 32345
= 32349 11634
= 32345 1
+ 52 31946
+ 6327 354
+ 1 354
= 32353 32354
refl 32352
law 32356
subst 32355 52 1 7240 32357
spec 29002 1 29003
subst 32351 32352 32150 32358 32359
refl 32348
law 32361
subst 32350 32342 32150 32360 32362
+ 1 32345
= 32346 32364
= 32344 1
+ 18155 734
= 32367 1
+ 51 55
+ 51 734
= 32370 231
refl 32369
law 32372
subst 32371 55 1 7242 32373
= 32367 20503
refl 21949
law 32376
subst 32375 18155 51 18218 32377
subst 32368 32369 231 32374 32378
spec 21950 1 21951
subst 32366 21949 231 32379 32380
refl 32343
law 32382
subst 32365 21948 231 32381 32383
subst 32347 32348 32340 32363 32384
spec 3616 231 32329
subst 32339 32343 32340 32385 32386
subst 32339 32340 32152 32341 32387
* 231 193
* 3613 6
= 32390 3614
refl 32389
law 32392
subst 32391 193 231 5816 32393
* 1 6
= 31966 32395
refl 31963
law 32397
subst 32396 193 231 5816 32398
subst 32336 32389 32337 32394 32399
subst 32336 32337 32152 32388 32400
refl 32333
law 32402
subst 32335 31963 32152 32401 32403
* 1 31966
= 31967 32405
refl 31964
law 32407
subst 32406 193 231 5816 32408
subst 32149 32333 32153 32404 32409
subst 32149 32153 31961 32332 32410
refl 31965
law 32412
subst 32148 31964 31961 32411 32413
subst 31970 32130 31971 32147 32414
subst 31970 31971 31962 32129 32415
subst 31969 31965 31962 32416 32413
+ 51 231
+ 51 32150
* 32418 32419
+ 51 3613
+ 51 32154
* 32421 32422
= 32423 1
+ 1 32159
+ 51 32425
+ 32419 32426
+ 5 32161
+ 51 32428
+ 32422 32429
= 32430 1
+ 32150 32426
+ 51 32432
+ 32154 32429
+ 51 32434
= 32435 231
= 32434 1
+ 31946 32426
+ 1 32438
+ 354 32429
+ 5 32440
= 32441 8
= 32440 1
+ 31946 32425
+ 51 32444
+ 354 32428
+ 51 32446
= 32447 231
= 32446 1
spec 32183 32159 32184
subst 32449 32177 31959 32188 32450
refl 32445
law 32452
subst 32448 32444 31959 32451 32453
spec 32019 32425 32026
subst 32443 32445 31987 32454 32455
refl 32439
law 32457
subst 32442 32438 31987 32456 32458
spec 32190 32426 32191
subst 32437 32439 31988 32459 32460
subst 32437 31988 31961 31989 32461
refl 32433
law 32463
subst 32436 32432 31961 32462 32464
+ 32422 1
+ 51 32189
= 32466 32467
spec 11636 32150 11637
spec 32468 32426 32469
subst 32431 32433 31962 32465 32470
* 51 32419
* 231 32419
+ 32472 32473
* 51 32422
* 3613 32422
+ 32475 32476
= 32477 1
+ 32419 32473
+ 32422 32476
= 32480 32466
= 32476 1
+ 1 31955
+ 32419 32483
+ 5 31972
+ 32422 32485
= 32486 1
+ 32150 32483
+ 51 32488
+ 32154 32485
+ 51 32490
= 32491 231
= 32490 1
+ 31946 32483
+ 1 32494
+ 354 32485
+ 5 32496
= 32497 8
spec 32183 31955 32184
refl 32495
law 32500
subst 32498 32494 32159 32499 32501
spec 32190 32483 32191
subst 32493 32495 32425 32502 32503
refl 32489
law 32505
subst 32492 32488 32425 32504 32506
spec 32468 32483 32469
subst 32487 32489 32426 32507 32508
* 1 32419
+ 32472 32510
* 5 32422
+ 32475 32512
= 32513 1
+ 32419 32510
+ 32422 32512
= 32516 32466
= 32512 1
+ 52 32232
+ 6327 32234
= 32520 1
+ 1 32232
+ 5 32234
= 32523 8
refl 32522
law 32525
subst 32524 32232 31955 32241 32526
+ 1 32234
= 32520 32528
refl 32519
law 32530
subst 32529 52 1 7240 32531
subst 32521 32522 32483 32527 32532
spec 29002 32150 29003
subst 32518 32519 32483 32533 32534
refl 32515
law 32536
subst 32517 32510 32483 32535 32537
+ 1 32512
= 32513 32539
= 32475 1
+ 18155 32273
+ 18155 32275
= 32543 1
+ 51 32273
+ 51 32275
= 32546 231
refl 32545
law 32548
subst 32547 32273 32150 32302 32549
= 32543 32306
refl 32542
law 32552
subst 32551 18155 51 18218 32553
subst 32544 32545 32419 32550 32554
spec 21950 32150 21951
subst 32541 32542 32419 32555 32556
refl 32511
law 32558
subst 32540 32472 32419 32557 32559
subst 32514 32515 32484 32538 32560
spec 3616 32419 32329
subst 32482 32511 32484 32561 32562
subst 32482 32484 32426 32509 32563
refl 32479
law 32565
subst 32481 32473 32426 32564 32566
+ 1 32476
= 32477 32568
refl 32474
law 32570
subst 32569 32472 32419 32557 32571
subst 32478 32479 32427 32567 32572
* 32421 1
+ 55 3614
= 32574 32575
spec 3617 231 3618
spec 32576 32419 32577
subst 32424 32474 32427 32573 32578
subst 32424 32427 31962 32471 32579
* 193 1
s 32581
* 32418 32582
* 32421 31952
= 32584 32574
= 31952 1
+ 32150 51
+ 32154 51
= 32588 1
+ 51 31946
+ 1 32590
spec 7443 31946 7445
+ 31946 51
+ 1 32593
+ 354 51
+ 5 32595
= 32596 8
= 32017 32354
spec 15 31946 3269
spec 32598 51 32599
refl 32594
law 32601
subst 32597 32593 32590 32600 32602
spec 32190 51 32191
subst 32589 32594 32591 32603 32604
subst 32589 32591 32419 32592 32605
s 32150
= 1 32588
+ 32150 0
s 32609
+ 32154 0
s 32611
= 32612 193
add0 32150
law 32614
refl 32610
law 32616
subst 32613 32609 32150 32615 32617
addS 32150 0
law 32619
subst 32589 32610 32607 32618 32620
refl 32587
law 32622
subst 32608 32587 32607 32621 32623
= 31952 193
= 31951 1
* 231 1
* 3613 5
= 32628 1
+ 55 31946
+ 734 354
= 32631 32354
refl 32630
law 32633
subst 32632 55 1 7242 32634
spec 3616 1 32329
subst 32629 32630 32150 32635 32636
= 31951 64
refl 32581
law 32639
subst 32638 193 231 5816 32640
subst 32626 32627 32150 32637 32641
refl 32582
law 32643
subst 32625 32581 32150 32642 32644
subst 32586 32607 32587 32624 32645
subst 32586 32587 32419 32606 32646
refl 32583
law 32648
subst 32585 32582 32419 32647 32649
* 1 31952
= 31953 32651
s 193
= 6485 1
+ 231 51
+ 3613 51
= 32656 1
+ 51 5786
+ 51 5789
= 32659 231
refl 32658
law 32661
subst 32660 5786 231 5799 32662
spec 11635 51 31263
subst 32657 32658 32418 32663 32664
s 231
= 1 32656
+ 231 0
s 32668
+ 3613 0
s 32670
= 32671 193
add0 231
law 32673
refl 32669
law 32675
subst 32672 32668 231 32674 32676
addS 231 0
law 32678
subst 32657 32669 32666 32677 32679
refl 32655
law 32681
subst 32667 32655 32666 32680 32682
= 6485 193
refl 32653
law 32685
subst 32684 193 231 5816 32686
subst 32654 32666 32655 32683 32687
subst 32654 32655 32418 32665 32688
* 32653 32582
refl 32690
law 32691
subst 32652 32653 32418 32689 32692
subst 31954 32583 32420 32650 32693
subst 31954 32420 31962 32580 32694
subst 31954 31962 31965 32417 32695
subst 31949 193 5 31950 32696
mp 31942 31943 32697
intro 32698
mp 31939 3269 32699
intro 32700
gen 32701
mp 196 31933 32702
intro 32703
dne 32704
intro 32705
gen 32706
mp 362 31931 32707
intro 32708
spec 198 1 3269
spec 3290 1 3291
mp 244 32711 3269
subst 9012 1 0 3269 9065
mp 3288 32712 32713
intro 32714
mp 192 32710 32715
intro 32716
gen 32717
mp 353 32709 32718
intro 32719
imp 331 89
all 32721
= 27687 17
imp 32723 89
all 32724
imp 32725 89
imp 32726 89
imp 631 32727
imp 32728 89
imp 32729 89
all 32730
imp 32731 89
* 193 5
spec 315 32733 3269
spec 32732 17 32734
imp 639 89
all 32736
imp 32737 89
spec 32736 1 3269
imp 27694 639
* 396 1
+ 32741 5
= 32742 527
imp 32743 89
all 32744
imp 32745 89
imp 32746 89
imp 17325 32747
imp 32748 89
imp 32749 17334
all 32750
= 324 534
imp 32752 89
all 32753
imp 32754 89
imp 32755 89
imp 322 32756
imp 32757 89
= 534 333
imp 32759 89
all 32760
imp 32761 89
imp 32762 89
imp 322 32763
imp 32764 89
imp 32758 32765
all 32766
all 32767
spec 344 112 3269
spec 32768 17 32769
spec 32751 5 32770
spec 32740 1 32771
mp 331 32772 3269
mp 340 32739 32773
intro 32774
mp 32738 3269 32775
intro 32776
gen 32777
mp 32722 32735 32778
intro 32779
dne 32780
gen 32781
gen 32782
gen 32783
mp 351 32720 32784
intro 32785
mp 330 3269 27814
intro 32787
dne 32788
mp 322 3269 32789
mp 328 3269 3269
intro 32791
intro 32792
mp 330 3269 32793
intro 32794
dne 32795
spec 479 1 3269
= 1 27827
subst 32798 324 127 3269 27835
subst 16130 324 333 27836 32799
mp 334 32797 32800
intro 32801
mp 481 3269 32802
intro 32803
gen 32804
mp 327 32796 32805
intro 32806
dne 32807
mp 337 32790 32808
intro 32809
intro 32810
gen 32811
gen 32812
gen 32813
gen 32814
mp 345 32786 32815
intro 32816
= 304 168
imp 32818 89
all 32819
imp 32820 89
imp 32821 89
imp 302 32822
imp 32823 89
imp 32824 89
all 32825
imp 32826 89
imp 314 32827
all 32828
= 7 168
imp 32830 89
all 32831
imp 32832 89
+ 1674 5
= 32834 0
imp 32835 89
all 32836
imp 32837 89
imp 32838 89
imp 32833 32839
imp 32840 89
imp 32841 89
all 32842
imp 32843 89
ind 314
+ 58 0
= 32846 0
imp 32847 89
all 32848
imp 32849 89
imp 32850 89
imp 235 32851
imp 32852 89
spec 32842 0 3269
mp 235 3269 31214
* 193 0
+ 32856 0
= 32857 0
spec 32848 0 3269
* 6 0
+ 32860 0
= 32861 1
mul0 193
law 32863
add0 32856
law 32865
subst 32862 32856 0 32864 32866
mp 32858 32859 32867
intro 32868
mp 32850 32855 32869
intro 32870
mp 32853 32854 32871
intro 32872
mp 32844 32845 32873
+ 586 5
= 32875 298
imp 32876 89
all 32877
imp 32878 89
imp 32879 89
imp 9055 32880
imp 32881 89
imp 32882 89
all 32883
imp 32884 89
mp 308 3269 3269
intro 32886
intro 32887
mp 310 3269 32888
intro 32889
dne 32890
+ 10751 5
= 32892 576
imp 32893 89
all 32894
imp 32895 89
imp 32896 89
imp 30431 32897
imp 32898 89
imp 32899 89
all 32900
imp 32901 89
= 6 298
imp 32903 89
= 6644 576
imp 32905 89
all 32906
imp 32907 89
+ 586 168
= 32909 298
imp 32910 89
all 32911
imp 32912 89
imp 32913 89
imp 32908 32914
imp 32915 89
spec 32900 6 3269
imp 31242 89
= 6843 5
imp 32919 89
all 32920
imp 32921 89
imp 32918 32922
imp 9232 32923
spec 210 6 3269
spec 32924 298 32925
mp 27128 32926 3269
mp 32904 32927 3269
mp 32908 3269 32928
+ 303 6
= 32930 168
spec 32911 1 3269
+ 583 168
= 32933 1
s 304
s 27857
= 32936 193
refl 32935
law 32938
subst 32937 304 17 3269 32939
addS 303 5
law 32941
subst 32934 32935 168 32940 32942
mp 32931 32932 32943
intro 32944
mp 32913 32929 32945
intro 32946
mp 32916 32917 32947
intro 32948
mp 32902 3269 32949
intro 32950
+ 586 0
= 32952 298
imp 32953 89
all 32954
imp 32955 89
imp 32956 89
imp 16587 32957
imp 32958 89
spec 32900 0 3269
spec 235 112 3269
mp 16587 3269 32961
* 298 193
+ 32963 0
= 32964 168
spec 32954 193 3269
+ 28268 0
= 32967 1
+ 303 298
= 28113 1
+ 64 1
+ 64 168
= 32971 32972
= 1 576
= 1 168
refl 6
law 32976
subst 32975 6 298 3269 32977
refl 298
law 32979
subst 32974 298 6 32978 32980
+ 58 6
refl 32982
law 32983
subst 32973 6 298 32981 32984
subst 32970 32930 168 32943 32985
mulS 298 1
law 32987
add0 32963
law 32989
subst 32968 32963 32969 32988 32990
subst 32968 32969 168 32986 32991
mp 32965 32966 32992
intro 32993
mp 32956 32962 32994
intro 32995
mp 32959 32960 32996
intro 32997
mp 32902 3269 32998
intro 32999
mp 32904 32951 33000
intro 33001
dne 33002
mp 32902 3269 33003
intro 33004
gen 33005
mp 307 32891 33006
intro 33007
dne 33008
intro 33009
mp 310 3269 28004
intro 33011
dne 33012
mp 302 33010 33013
mp 32885 3269 33014
intro 33015
gen 33016
mp 313 3269 33017
intro 33018
dne 33019
intro 33020
gen 33021
mp 32829 32874 33022
gen 33023
mp 316 32817 33024
intro 33025
= 8 298
imp 33027 89
all 33028
imp 33029 89
imp 33030 283
imp 244 33031
all 33032
imp 33033 287
imp 33034 89
imp 33035 89
imp 244 33036
imp 33037 89
imp 33038 89
all 33039
imp 33040 89
imp 295 33041
all 33042
imp 6615 283
imp 244 33044
all 33045
imp 33046 200
imp 33047 89
imp 33048 89
imp 244 33049
imp 33050 89
imp 33051 89
all 33052
imp 33053 89
ind 295
= 59 168
imp 33056 89
all 33057
imp 33058 89
imp 6615 33059
imp 244 33060
all 33061
imp 102 89
imp 33062 33063
imp 33064 89
imp 33065 89
imp 235 33066
imp 33067 89
spec 33052 193 3269
spec 181 0 3269
spec 5768 1 5769
spec 5767 0 33071
mp 244 33072 3269
mp 6615 33073 3269
mp 6561 33070 33074
intro 33075
dne 33076
intro 33077
intro 33078
gen 33079
mp 33062 3269 33080
mp 102 33081 27669
intro 33082
mp 33065 32855 33083
intro 33084
mp 33068 33069 33085
intro 33086
mp 33054 33055 33087
= 8 576
imp 33089 89
all 33090
imp 33091 89
imp 33092 283
imp 244 33093
all 33094
imp 650 89
imp 33095 33096
imp 33097 89
imp 33098 89
imp 244 33099
imp 33100 89
imp 33101 89
all 33102
imp 33103 89
* 5 168
= 231 33105
imp 33106 89
all 33107
imp 33108 89
= 59 7258
imp 33110 89
all 33111
imp 33112 89
imp 33030 33113
imp 244 33114
all 33115
= 113 33105
imp 33117 89
all 33118
imp 33119 89
imp 33120 89
imp 33116 33121
imp 33122 89
imp 33123 89
imp 33109 33124
imp 33125 89
spec 33102 32395 3269
spec 251 1 3269
spec 250 6 33128
mp 244 33129 3269
spec 235 5 3269
mp 6653 33130 33131
mp 33109 3269 33132
imp 32975 89
= 70 112
imp 33135 89
all 33136
imp 33137 89
= 70 148
imp 33139 89
all 33140
imp 33141 89
imp 33138 33142
spec 264 1 3269
spec 263 5 33144
spec 33143 168 33145
imp 378 431
imp 244 33147
spec 33148 1 3269
mp 244 33149 3269
spec 266 17 30553
spec 209 168 28356
mp 33030 33152 3269
mp 33134 33153 3269
mp 302 33151 33154
mp 279 33150 33155
mp 283 33146 33156
mp 33113 3269 33157
intro 33158
= 64 33105
spec 33111 5 3269
= 3583 7258
subst 9012 1 168 3269 9065
= 303 15773
spec 66 168 3269
spec 33164 5 33165
subst 33162 168 1 33163 33166
mp 33160 33161 33167
intro 33168
mp 33113 3269 33169
intro 33170
mp 33134 33159 33171
intro 33172
dne 33173
intro 33174
intro 33175
gen 33176
mp 33116 3269 33177
= 8 33105
imp 33179 89
all 33180
imp 33181 89
spec 26937 1 26938
spec 20213 32395 33183
mp 121 33184 3269
spec 274 1 3269
spec 273 6 33186
mp 6653 33187 33131
mp 33182 33185 33188
mp 33120 33178 33189
intro 33190
mp 33123 33133 33191
intro 33192
mp 33126 33127 33193
intro 33194
intro 33195
mp 121 3269 3269
intro 33197
intro 33198
mp 288 3269 33199
intro 33200
dne 33201
mp 121 33196 33202
intro 33203
mp 286 3269 3269
intro 33205
intro 33206
mp 288 3269 33207
intro 33208
dne 33209
mp 286 33204 33210
intro 33211
mp 289 3269 3269
intro 33213
intro 33214
mp 291 3269 33215
intro 33216
dne 33217
mp 289 33212 33218
intro 33219
mp 291 3269 27090
intro 33221
dne 33222
mp 244 33220 33223
intro 33224
mp 292 33225 3269
mp 33104 3269 33226
intro 33227
gen 33228
mp 294 3269 33229
intro 33230
dne 33231
intro 33232
gen 33233
mp 33043 33088 33234
gen 33235
mp 297 33026 33236
intro 33237
+ 5690 1
= 33239 69
imp 33240 89
all 33241
imp 33242 89
= 25 5690
imp 33244 89
all 33245
imp 33246 89
= 113 5692
imp 33248 89
all 33249
imp 33250 89
+ 5692 1
= 33252 5
imp 33253 89
all 33254
imp 33255 89
imp 33256 121
imp 33251 33257
spec 20214 6327 20215
spec 33258 59 33259
= 5 6327
spec 20241 6327 20242
= 1 5690
refl 6327
law 33264
subst 33263 6327 5 6332 33265
mp 33261 33262 33266
mp 33247 33260 33267
= 33252 148
imp 33269 89
all 33270
imp 33271 89
imp 244 33272
imp 8754 33273
= 147 3544
imp 33275 89
all 33276
imp 33277 89
imp 108 33278
imp 8810 33279
all 33280
= 2750 112
imp 33282 89
all 33283
imp 33284 89
+ 3546 1
= 33286 148
imp 33287 89
all 33288
imp 33289 89
imp 108 33290
imp 33285 33291
all 33292
all 33293
spec 157 5 3269
spec 33294 5 33295
spec 33281 51 33296
spec 33274 1 33297
mp 9262 33298 20328
mp 244 33299 3269
mp 33243 33268 33300
intro 33301
gen 33302
gen 33303
mp 275 33238 33304
intro 33305
+ 15826 1
= 33307 5789
imp 33308 89
all 33309
imp 33310 89
= 5625 18
imp 33312 89
all 33313
imp 33314 89
imp 33315 20211
all 33316
spec 166 5 3269
spec 33317 1 33318
spec 164 51 33319
= 169 5789
imp 33321 89
all 33322
imp 33323 89
= 33307 168
imp 33325 89
all 33326
imp 33327 89
+ 7342 1
= 33329 298
imp 33330 89
all 33331
imp 33332 89
= 33329 5
imp 33334 89
all 33335
imp 33336 89
imp 9232 33337
imp 33333 33338
+ 3624 1
= 33340 17
imp 33341 89
all 33342
imp 33343 89
= 33340 5
imp 33345 89
all 33346
imp 33347 89
imp 108 33348
imp 33344 33349
all 33350
spec 125 5789 3269
spec 33351 6 33352
spec 33339 5786 33353
= 5789 6
imp 31245 33337
spec 110 5789 3269
spec 33356 6 33357
subst 32975 6 3613 31256 32977
subst 31245 3613 6 33359 31243
mp 33355 33358 33360
mp 33328 33354 33361
= 7 5789
imp 33363 89
all 33364
imp 33365 89
= 680 168
imp 33367 89
all 33368
imp 33369 89
imp 186 9232
imp 33370 33371
spec 9241 193 9242
spec 33372 5786 33373
mp 173 33374 3269
= 193 5786
imp 5797 186
spec 110 193 3269
spec 33377 5786 33378
subst 5790 5786 231 5799 5814
subst 5797 231 5786 33380 5816
mp 33376 33379 33381
mp 33366 33375 33382
mp 33324 33362 33383
mp 33311 33320 33384
intro 33385
gen 33386
gen 33387
mp 268 33306 33388
intro 33389
= 3508 363
imp 33391 89
all 33392
imp 33393 89
* 112 64
= 33395 69
spec 33392 64 3269
* 127 9612
= 33398 1
* 253 5
* 3544 17
= 33401 3583
refl 33400
law 33403
subst 33402 253 17 3269 33404
= 1 33401
spec 3537 1 3538
spec 14602 5 33407
subst 33406 33400 33395 33408 33404
subst 33399 33400 69 33405 33409
mp 33396 33397 33410
intro 33411
mp 33394 3269 33412
intro 33413
gen 33414
mp 256 3269 33415
intro 33416
dne 33417
intro 33418
gen 33419
gen 33420
gen 33421
mp 265 33390 33422
intro 33423
+ 18155 1
= 33425 69
imp 33426 89
all 33427
imp 33428 89
= 231 18155
imp 33430 89
all 33431
imp 33432 89
= 33425 5
imp 33434 89
all 33435
imp 33436 89
imp 33437 244
imp 33433 33438
spec 5768 18155 5769
spec 33439 59 33440
= 51 18155
= 51 1
imp 33443 244
spec 110 51 3269
spec 33444 18155 33445
= 1 18155
refl 18155
law 33448
subst 33447 18155 51 18218 33449
mp 33442 33446 33450
mp 33433 33441 33451
= 33425 148
imp 33453 89
all 33454
imp 33455 89
imp 244 33456
imp 508 33457
= 20218 3544
imp 33459 89
all 33460
imp 33461 89
imp 108 33462
imp 374 33463
all 33464
spec 20319 5 20320
spec 33465 51 33466
spec 33458 1 33467
mp 240 33468 3269
mp 244 33469 3269
mp 33429 33452 33470
intro 33471
intro 33472
gen 33473
gen 33474
mp 252 33424 33475
intro 33476
imp 97 235
spec 175 0 3269
spec 33478 1 33479
mp 97 33480 30334
gen 33481
mp 236 33477 33482
intro 33483
imp 117 89
= 221 220
= 220 3306
imp 33487 8343
imp 1990 33488
imp 20211 18865
all 33490
spec 226 5 3269
spec 33491 17 33492
spec 33489 1 33493
imp 33096 378
spec 206 17 3269
spec 33495 5 33496
mp 33485 33497 3269
mp 390 33494 33498
* 112 6
= 1 33500
refl 220
law 33502
subst 33501 220 221 3269 33503
mp 33486 33499 33504
subst 8274 5 17 33505 8305
mp 37 3269 33506
intro 33507
= 3306 220
imp 33509 8341
imp 132 33510
imp 6309 3316
all 33512
spec 226 17 3269
spec 33513 5 33514
spec 33511 1 33515
mp 117 33516 3269
mp 222 33517 3269
mp 37 3269 33518
intro 33519
mp 33485 33508 33520
intro 33521
dne 33522
intro 33523
gen 33524
gen 33525
gen 33526
mp 230 33484 33527
intro 33528
= 32395 0
= 127 128
= 1 3632
refl 7349
law 33533
subst 33532 7349 112 7353 33534
subst 33531 0 1 32713 33535
subst 9604 113 17 3269 33536
intro 33537
= 32971 0
= 13291 0
imp 33540 191
spec 218 64 3269
spec 33541 1 33542
+ 9612 5
= 33544 1
= 1 33105
mulS 1 5
law 33547
refl 32395
law 33549
subst 33546 32395 32971 33548 33550
subst 33545 32395 0 3269 33551
mp 33539 33543 33552
mp 191 33538 33553
intro 33554
+ 33500 32395
+ 33500 0
= 33556 33557
+ 1 33105
= 33559 5800
= 33105 0
imp 33560 33561
+ 1 7258
= 33563 13
= 7258 5
imp 33564 33565
all 33566
spec 46 32395 3269
spec 33567 0 33568
spec 33562 33500 33569
* 127 168
+ 33571 33105
= 33572 1
* 113 6
* 5624 168
= 33575 1
* 17 6
* 112 168
= 33578 1
+ 33571 0
= 1 33580
add0 33500
law 33582
refl 33557
law 33584
subst 33581 33557 33500 33583 33585
= 1 33571
refl 33500
law 33588
subst 33587 33500 33577 3269 33589
subst 33579 33500 33557 33586 33590
= 33575 2190
refl 33574
law 33593
subst 33592 113 17 3269 33594
subst 33576 33577 33557 33591 33595
+ 3330 112
+ 64 33597
+ 1 33598
= 1 33575
* 5834 3613
* 7380 15821
= 33602 1
+ 1 64
+ 33604 33597
+ 31474 1
+ 5 13291
= 33606 33607
spec 22 64 7455
spec 33608 33597 33609
* 1 3613
+ 33611 5831
* 5 15821
* 127 15821
+ 33613 33614
= 33615 1
+ 33604 5831
+ 31474 33614
= 33618 33606
= 33614 1
+ 112 3330
spec 7344 3330 7345
* 127 51
+ 33623 146
= 33624 1
+ 127 146
= 33626 128
refl 5842
law 33628
subst 33627 148 3330 3525 33629
= 33624 31740
spec 53 112 3269
refl 5839
law 33633
subst 33631 5692 112 33632 33634
subst 33625 5842 33621 33630 33635
* 127 231
+ 33623 3508
= 33637 33638
spec 4069 51 4070
spec 33639 5 33640
subst 33620 5839 33621 33636 33641
subst 33620 33621 33597 33622 33642
refl 33617
law 33644
subst 33619 5831 33597 33643 33645
+ 1 33614
= 33615 33647
= 33613 1
+ 52 64
+ 6327 9612
+ 1 9612
= 33651 33652
refl 33650
law 33654
subst 33653 52 1 7240 33655
spec 29002 5 29003
subst 33649 33650 33604 33656 33657
refl 33612
law 33659
subst 33648 33611 33604 33658 33660
subst 33616 33617 33605 33646 33661
spec 7413 3613 7415
subst 33603 33612 33605 33662 33663
subst 33603 33605 33599 33610 33664
* 5834 6
* 7380 168
= 33667 7411
refl 33666
law 33669
subst 33668 6 3613 31256 33670
subst 33592 113 5834 7479 33594
subst 33576 33666 33601 33671 33672
subst 33576 33601 33599 33665 33673
subst 33600 33574 33599 33674 33594
+ 33597 33604
+ 3342 127
+ 33677 31474
= 33678 1
+ 64 112
+ 1 33680
+ 3330 33681
+ 9612 127
+ 5 33683
+ 3342 33684
= 33685 1
+ 3330 33680
+ 1 33687
+ 3342 33683
+ 5 33689
= 33690 8
+ 3342 13291
+ 9612 3352
= 33692 33693
spec 31638 64 31639
spec 33694 112 33695
refl 33688
law 33697
subst 33691 33687 33598 33696 33698
spec 31638 1 31639
spec 30704 33680 33700
subst 33686 33688 33599 33699 33701
+ 112 33604
+ 3330 33703
+ 127 31474
+ 3342 33705
= 33706 3352
= 33705 1
+ 112 64
+ 1 33709
+ 127 9612
+ 5 33711
= 33712 8
spec 7344 64 7345
refl 33710
law 33715
subst 33713 33709 33680 33714 33716
spec 7390 64 29284
subst 33708 33710 33681 33717 33718
refl 33704
law 33720
subst 33707 33703 33681 33719 33721
+ 33677 1
+ 3342 128
= 33723 33724
spec 3359 112 3360
spec 33725 33604 33726
subst 33679 33704 33682 33722 33727
subst 33679 33682 33599 33702 33728
+ 33597 32395
+ 33677 33105
= 33731 33723
= 33105 1
= 33105 59
subst 33734 6 3613 31256 33550
subst 33733 33611 33604 33658 33735
refl 33730
law 33737
subst 33732 32395 33604 33736 33738
= 33572 33559
= 33571 1
= 33571 3508
subst 33742 6 3613 31256 33589
subst 33741 5831 33597 33643 33743
refl 33556
law 33745
subst 33740 33500 33597 33744 33746
subst 33573 33730 33676 33739 33747
subst 33573 33676 33599 33729 33748
subst 33573 33599 33574 33675 33749
subst 33573 33574 33557 33596 33750
mp 33558 33570 33751
mp 33530 33555 33752
mp 8341 3269 33753
intro 33754
gen 33755
mp 116 3269 33756
intro 33757
dne 33758
intro 33759
intro 33760
gen 33761
gen 33762
gen 33763
mp 227 33529 33764
intro 33765
+ 5 193
= 33767 0
imp 33768 6491
imp 217 33769
all 33770
= 5800 0
imp 33772 2570
ind 217
mp 33773 33774 6471
= 9 0
nz 8
law 33777
s 18
= 33779 1
+ 17 6
= 1 33781
addS 5 1
law 33783
refl 33767
law 33785
subst 33782 33767 9 33784 33786
subst 33780 33767 0 3269 33787
mp 33776 33778 33788
intro 33789
dne 33790
intro 33791
intro 33792
gen 33793
mp 33771 33775 33794
gen 33795
mp 219 33766 33796
intro 33797
spec 17790 1 17791
mp 108 33799 3269
mp 187 33800 3269
mp 186 9244 33801
mp 204 33802 3269
mp 9227 9228 33803
intro 33804
dne 33805
intro 33806
intro 33807
gen 33808
gen 33809
mp 215 33798 33810
intro 33811
mp 192 32710 3269
spec 1982 1 3269
= 8373 1
= 1 133
refl 135
law 33817
subst 33816 135 17 3269 33818
subst 5792 17 135 33819 5794
= 8373 128
+ 112 193
+ 127 6
= 1 33823
= 33823 1
+ 112 231
+ 127 3613
= 33827 1
+ 51 113
+ 51 5624
= 33830 231
refl 33829
law 33832
subst 33831 113 5834 7479 33833
spec 24545 1 24550
subst 33828 33829 7378 33834 33835
= 33823 128
refl 33822
law 33838
subst 33837 193 231 5816 33839
subst 33825 33826 7378 33836 33840
subst 33824 33822 7378 33841 33839
+ 2830 1
+ 3586 5
= 33844 1
+ 3586 1
= 33846 24544
spec 11636 112 11637
spec 33847 1 33848
subst 33845 33829 7378 33834 33849
= 8373 13
refl 680
law 33852
subst 33851 298 2830 7363 33853
subst 33815 33843 7378 33850 33854
subst 33815 7378 33822 33842 33855
subst 33821 193 5 31950 33856
subst 33815 135 17 33820 33857
mp 1943 33814 33858
intro 33859
mp 1984 3269 33860
intro 33861
gen 33862
mp 196 33813 33863
intro 33864
dne 33865
mp 1946 3269 33866
intro 33867
= 112 113
= 1 7349
refl 9291
law 33871
subst 33870 9291 17 15833 33872
subst 33869 0 1 32713 33873
subst 8345 25 5 3269 33874
mp 37 3269 33875
intro 33876
dne 33877
mp 1946 3269 33878
intro 33879
mp 192 33868 33880
intro 33881
dne 33882
mp 1946 3269 33883
intro 33884
gen 33885
mp 107 3269 33886
intro 33887
dne 33888
intro 33889
intro 33890
gen 33891
gen 33892
mp 211 33812 33893
intro 33894
= 8 168
imp 33896 89
all 33897
imp 33898 89
imp 1551 33899
all 33900
imp 206 33901
all 33902
imp 97 89
imp 33904 6615
all 33905
ind 206
mp 97 3269 30334
intro 33908
dne 33909
intro 33910
gen 33911
mp 33906 33907 33912
= 25 298
imp 33914 89
all 33915
imp 33916 89
spec 175 1 3269
spec 174 17 33918
spec 33495 1 3269
= 577 6
imp 33921 89
all 33922
imp 33923 89
imp 650 33924
spec 175 17 3269
spec 33925 1 33926
mp 121 33927 3269
subst 8350 193 5 31950 33928
mp 1946 3269 33929
intro 33930
mp 287 33920 33931
mp 279 33919 33932
subst 33092 193 5 31950 33933
mp 33917 3269 33934
intro 33935
gen 33936
mp 196 33813 33937
intro 33938
dne 33939
mp 33899 3269 33940
intro 33941
spec 97 6 3269
subst 33030 0 1 32713 33943
mp 33899 3269 33944
intro 33945
mp 192 33942 33946
intro 33947
dne 33948
intro 33949
gen 33950
intro 33951
gen 33952
mp 33903 33913 33953
mp 207 33895 33954
intro 33955
imp 6491 89
= 6 193
imp 33958 89
all 33959
imp 33960 89
imp 33957 33961
imp 198 33962
all 33963
imp 2570 89
= 0 193
imp 33966 89
all 33967
imp 33968 89
imp 33965 33969
ind 198
mp 2570 3269 6470
intro 33972
dne 33973
intro 33974
mp 33970 33971 33975
= 193 193
spec 33959 1 3269
mp 33977 33978 5818
intro 33979
intro 33980
intro 33981
gen 33982
mp 33964 33976 33983
mp 199 33956 33984
intro 33985
spec 110 1 3269
spec 109 5 33987
subst 8274 5 1 3269 8305
mp 9012 33988 33989
mp 204 9245 33990
mp 9227 9228 33991
intro 33992
intro 33993
gen 33994
gen 33995
mp 190 33986 33996
intro 33997
nz 1
law 33999
= 33767 5802
+ 1 6
= 34002 5800
= 6 0
imp 34003 34004
+ 1 168
= 34006 13
= 168 5
imp 34007 34008
all 34009
spec 46 193 3269
spec 34010 0 34011
spec 34005 5 34012
= 33781 1
= 1 9291
refl 5802
law 34016
subst 34015 5802 5 9480 34017
subst 31228 5 5802 34018 3269
+ 17 3613
= 34020 1
spec 25693 1 25694
subst 34021 7442 31225 31235 34022
= 33781 25
subst 34024 193 231 5816 33786
subst 34014 7441 31225 34023 34025
subst 34014 31225 7 31261 34026
subst 34014 7 5802 34019 34027
mp 34001 34013 34028
mp 6491 34000 34029
mp 89 3269 34030
intro 34031
gen 34032
mp 179 3269 34033
intro 34034
dne 34035
intro 34036
gen 34037
mp 182 33998 34038
intro 34039
spec 33368 1 3269
+ 298 5
= 34042 193
refl 25
law 34044
subst 21727 25 5 3269 34045
subst 8274 5 25 34046 8305
= 34042 1
+ 51 42
s 25
s 135
= 1 34051
= 34051 1
+ 42 51
+ 22198 51
= 34055 1
+ 1 15821
spec 7443 17 7445
+ 1 15826
+ 5 7342
= 34060 8
refl 34059
law 34062
subst 34061 15826 15821 15827 34063
+ 22198 1
= 34065 22720
spec 22 17 7455
spec 34066 51 34067
subst 34056 34059 34057 34064 34068
subst 34056 34057 34049 34058 34069
s 42
= 1 34055
+ 42 0
s 34073
+ 22198 0
s 34075
= 34076 193
add0 42
law 34078
refl 34074
law 34080
subst 34077 34073 42 34079 34081
addS 42 0
law 34083
subst 34056 34074 34071 34082 34084
refl 34054
law 34086
subst 34072 34054 34071 34085 34087
= 34051 193
refl 34050
law 34090
subst 34089 25 42 22283 34091
subst 34053 34071 34054 34088 34092
subst 34053 34054 34049 34070 34093
subst 34052 34050 34049 34094 34091
+ 2830 5
= 34096 1
+ 51 135
= 34098 231
refl 25692
law 34100
subst 34099 25 42 22283 34101
= 33843 33829
spec 11636 17 11637
spec 34103 1 34104
subst 34097 25692 34049 34102 34105
= 34042 13
refl 169
law 34108
subst 34107 168 15821 15843 34109
subst 34048 31236 34049 34106 34110
subst 34048 34049 34050 34095 34111
subst 34043 25 5 34047 34112
mp 170 34041 34113
intro 34114
mp 33370 3269 34115
intro 34116
gen 34117
mp 107 3269 34118
intro 34119
dne 34120
intro 34121
gen 34122
gen 34123
mp 176 34040 34124
intro 34125
spec 130 1 3269
+ 113 5
= 34128 18
= 5625 113
= 5624 112
imp 34130 34131
= 26653 8
= 26652 5
imp 34133 34134
all 34135
spec 40 113 3269
spec 34136 17 34137
spec 34132 5 34138
+ 5624 17
= 34140 1
+ 1 22198
+ 133 5
= 1 34143
= 34143 1
+ 17 127
+ 34146 5
= 34147 1
+ 5 5834
spec 32 112 29142
+ 17 5624
= 34151 25
refl 22720
law 34153
subst 34152 113 5834 7479 34154
+ 34146 1
+ 17 128
= 34156 34157
spec 4104 112 4105
spec 34158 1 34159
subst 34148 22720 34149 34155 34160
subst 34148 34149 34142 34150 34161
= 34143 13
spec 7344 5 7345
refl 159
law 34165
subst 34163 135 22198 34164 34166
subst 34145 34065 34142 34162 34167
subst 34144 159 34142 34168 34166
+ 5834 5
+ 7380 17
= 34171 1
+ 1 135
+ 5 133
= 34174 8
refl 34173
law 34176
subst 34175 135 22198 34164 34177
spec 7454 5 7456
subst 34172 34173 34142 34178 34179
= 34140 42
refl 34128
law 34182
subst 34181 113 5834 7479 34183
subst 34141 34170 34142 34180 34184
subst 34141 34142 159 34169 34185
subst 34141 159 18 3269 34186
mp 34129 34139 34187
mp 114 34127 34188
intro 34189
mp 132 3269 34190
intro 34191
gen 34192
mp 162 3269 34193
intro 34194
dne 34195
intro 34196
gen 34197
gen 34198
gen 34199
mp 167 34126 34200
intro 34201
+ 13039 1
= 34203 146
imp 34204 89
all 34205
imp 34206 89
+ 13041 1
= 34208 13039
imp 34209 89
all 34210
imp 34211 89
+ 3330 3508
+ 13039 34213
= 34214 146
spec 34210 34213 3269
+ 3342 64
+ 13041 34217
= 34218 906
= 1 28759
refl 490
law 34221
subst 34220 490 127 3269 34222
subst 7287 127 490 34223 7313
* 28759 5
+ 3342 34225
+ 13041 34226
* 28759 1
= 34227 34228
subst 7288 113 17 3269 7310
subst 5792 17 113 34230 5794
= 34227 1
+ 3330 1520
+ 3520 34233
+ 64 34234
* 490 113
* 28759 5624
= 1 34237
= 34237 1
* 25682 5834
* 25685 7380
= 34241 1
+ 64 3330
+ 3520 1520
+ 34243 34244
+ 9612 3342
+ 753 12562
+ 34246 34247
= 34248 1
+ 3330 34244
+ 64 34250
+ 3342 34247
+ 9612 34252
= 34253 13291
+ 3342 28833
+ 753 3352
= 34255 34256
spec 31638 3520 31639
spec 34257 1520 34258
refl 34251
law 34260
subst 34254 34250 34234 34259 34261
+ 34246 1
= 34263 33693
spec 14181 3330 14182
spec 34264 34244 34265
subst 34249 34251 34235 34262 34266
* 5 5834
* 379 5834
+ 34268 34269
* 17 7380
* 527 7380
+ 34271 34272
= 34273 1
+ 34243 34269
+ 34246 34272
= 34276 34263
= 34272 1
+ 3549 13039
+ 4380 13041
= 34280 1
+ 3520 13039
+ 753 13041
= 34283 28833
refl 34282
law 34285
subst 34284 13039 1520 13044 34286
+ 1 13041
= 34280 34288
refl 34279
law 34290
subst 34289 3549 3520 13089 34291
subst 34281 34282 34244 34287 34292
* 527 8
+ 4380 9596
= 34294 34295
spec 13160 1 13161
spec 34296 112 34297
subst 34278 34279 34244 34293 34298
refl 34275
law 34300
subst 34277 34269 34244 34299 34301
+ 1 34272
= 34273 34303
= 34271 1
+ 59 3330
+ 69 3342
= 34307 8144
refl 34306
law 34309
subst 34308 59 64 13303 34310
spec 72 112 13709
subst 34305 34306 34243 34311 34312
refl 34270
law 34314
subst 34304 34268 34243 34313 34315
subst 34274 34275 34245 34302 34316
* 25685 1
+ 70 9596
= 34318 34319
spec 8161 379 8162
spec 34320 5834 34321
subst 34242 34270 34245 34317 34322
subst 34242 34245 34235 34267 34323
* 25682 113
* 25685 5624
= 34326 34318
refl 34325
law 34328
subst 34327 113 5834 7479 34329
* 1 5624
= 34237 34331
spec 11735 5 11736
refl 34236
law 34334
subst 34332 490 25682 34333 34335
subst 34239 34325 34240 34330 34336
subst 34239 34240 34235 34324 34337
subst 34238 34236 34235 34338 34335
+ 3520 3330
+ 64 34340
+ 1520 34341
+ 753 3342
+ 9612 34343
+ 12562 34344
= 34345 1
+ 1520 34340
+ 64 34347
+ 12562 34343
+ 9612 34349
= 34350 13291
= 34349 1
+ 1520 3330
+ 3520 34353
+ 12562 3342
+ 753 34355
= 34356 28833
+ 12562 1
+ 1 12562
= 34358 34359
spec 15 1520 3269
spec 34360 3330 34361
refl 34354
law 34363
subst 34357 34353 34233 34362 34364
+ 12562 28833
+ 753 34358
= 34366 34367
+ 12583 8
+ 12583 1
+ 5 34370
= 34369 34371
all 34372
spec 34 1520 3269
spec 34373 3520 34374
spec 34368 3330 34375
subst 34352 34354 34234 34365 34376
refl 34348
law 34378
subst 34351 34347 34234 34377 34379
+ 12562 13291
+ 9612 34358
= 34381 34382
spec 34373 64 34374
spec 34383 34340 34384
subst 34346 34348 34235 34380 34385
+ 3330 3575
+ 1520 34387
+ 12562 34226
= 34389 34358
= 34226 1
+ 64 3520
+ 3330 34392
+ 9612 753
+ 3342 34394
= 34395 1
+ 3330 3520
+ 64 34397
+ 3342 753
+ 9612 34399
= 34400 13291
spec 31496 3520 31497
refl 34398
law 34403
subst 34401 34397 34340 34402 34404
spec 33694 3520 33695
subst 34396 34398 34341 34405 34406
= 34226 3352
= 34225 1
* 25682 1
* 25685 5
= 34411 1
+ 59 3549
+ 69 4380
= 34414 1
+ 64 3549
+ 9612 4380
= 34417 13291
refl 34416
law 34419
subst 34418 3549 3520 13089 34420
= 34414 13721
refl 34413
law 34423
subst 34422 59 64 13303 34424
subst 34415 34416 34392 34421 34425
spec 34320 1 34321
subst 34412 34413 34392 34426 34427
= 34225 64
refl 3575
law 34430
subst 34429 490 25682 34333 34431
subst 34409 34410 34392 34428 34432
refl 34387
law 34434
subst 34408 3575 34392 34433 34435
subst 34391 34393 34341 34407 34436
refl 34388
law 34438
subst 34390 34387 34341 34437 34439
+ 1 34226
= 34227 34441
+ 13039 34387
refl 34443
law 34444
subst 34442 13039 1520 13044 34445
subst 34232 34388 34342 34440 34446
subst 34232 34342 34235 34386 34447
subst 34232 34235 34236 34339 34448
subst 34229 113 17 34231 34449
subst 34219 490 127 34224 34450
mp 34215 34216 34451
intro 34452
mp 34212 3269 34453
intro 34454
gen 34455
mp 116 3269 34456
intro 34457
dne 34458
mp 34207 3269 34459
intro 34460
gen 34461
mp 131 3269 34462
intro 34463
dne 34464
intro 34465
intro 34466
gen 34467
gen 34468
gen 34469
gen 34470
mp 158 34202 34471
intro 34472
+ 1857 1
= 34474 133
imp 34475 89
all 34476
imp 34477 89
+ 14446 1
= 34479 1857
imp 34480 89
all 34481
imp 34482 89
+ 1857 8
= 34484 133
spec 34481 8 3269
+ 14446 18
= 34487 5834
+ 28759 1
= 34487 34489
= 34487 1
+ 112 379
+ 5 34492
+ 1 34493
+ 490 113
+ 28759 5624
= 1 34496
= 34496 1
+ 25682 5834
+ 25685 7380
= 34500 1
+ 1 34492
+ 5 34502
spec 32 34492 29142
+ 379 5834
+ 5 34505
+ 527 7380
+ 17 34507
= 34508 25
= 34507 1
+ 1 1857
+ 5 14446
= 34512 8
spec 11735 112 11736
refl 34511
law 34515
subst 34513 1857 34492 34514 34516
spec 11600 1 11601
spec 15291 112 34518
subst 34510 34511 34502 34517 34519
refl 34506
law 34521
subst 34509 34505 34502 34520 34522
spec 25742 5834 25743
subst 34501 34506 34503 34523 34524
subst 34501 34503 34494 34504 34525
+ 25682 113
+ 25685 5624
= 34528 25740
refl 34527
law 34530
subst 34529 113 5834 7479 34531
+ 1 5624
= 34496 34533
refl 34495
law 34535
subst 34534 490 25682 34333 34536
subst 34498 34527 34499 34532 34537
subst 34498 34499 34494 34526 34538
subst 34497 34495 34494 34539 34536
+ 34492 13
+ 127 527
+ 34542 997
= 34543 1
+ 1 25682
+ 112 34545
+ 5 25685
+ 127 34547
= 34548 1
+ 112 25682
+ 1 34550
+ 127 25685
+ 5 34552
= 34553 8
+ 127 25
= 34555 34157
spec 24548 5 24549
spec 34556 379 34557
refl 34551
law 34559
subst 34554 34550 34493 34558 34560
spec 7390 25682 29284
subst 34549 34551 34494 34561 34562
+ 379 13
+ 112 34564
+ 527 997
+ 127 34566
= 34567 128
= 34566 1
+ 1 490
+ 5 28759
= 34571 8
refl 34570
law 34573
subst 34572 490 25682 34333 34574
spec 15291 5 34518
subst 34569 34570 34545 34575 34576
refl 34565
law 34578
subst 34568 34564 34545 34577 34579
+ 34542 1
+ 127 1712
= 34581 34582
spec 24060 379 24061
spec 34583 13 34584
subst 34544 34565 34546 34580 34585
subst 34544 34546 34494 34563 34586
+ 34492 8
+ 34542 18
= 34589 34581
refl 34588
law 34591
subst 34590 8 13 29088 34592
+ 1 18
= 34487 34594
refl 34484
law 34596
subst 34595 1857 34492 34514 34597
subst 34491 34588 34541 34593 34598
subst 34491 34541 34494 34587 34599
subst 34491 34494 34495 34540 34600
subst 34490 113 17 34231 34601
subst 34488 490 127 34224 34602
mp 34485 34486 34603
intro 34604
mp 34483 3269 34605
intro 34606
gen 34607
mp 116 3269 34608
intro 34609
dne 34610
mp 34478 3269 34611
intro 34612
gen 34613
mp 131 3269 34614
intro 34615
dne 34616
intro 34617
intro 34618
gen 34619
gen 34620
gen 34621
gen 34622
mp 145 34473 34623
intro 34624
= 5626 17
spec 33283 8 3269
+ 379 18
= 34628 1
= 34628 13
= 1 26652
subst 34631 5624 112 3269 26777
subst 9056 112 5624 34632 9058
+ 1 7380
+ 26652 5
= 1 34635
= 34635 1
+ 26941 5
= 34638 1
+ 5 7343
spec 32 127 29142
+ 17 490
= 34642 25
spec 3626 1 3627
refl 7389
law 34645
subst 34643 128 7343 34644 34646
+ 26941 1
= 34648 25887
spec 4104 127 4105
spec 34649 1 34650
subst 34639 7389 34640 34647 34651
subst 34639 34640 34634 34641 34652
= 34635 13
spec 3626 5 3627
refl 5625
law 34656
subst 34654 5624 7380 34655 34657
subst 34637 7453 34634 34653 34658
subst 34636 5625 34634 34659 34657
+ 127 13
+ 379 997
= 34662 1
+ 5 26652
= 34664 8
refl 34533
law 34666
subst 34665 5624 7380 34655 34667
spec 15292 1 15293
spec 24547 5 34669
subst 34663 34533 34634 34668 34670
= 34628 2750
refl 5626
law 34673
subst 34672 8 13 29088 34674
subst 34629 34661 34634 34671 34675
subst 34629 34634 5625 34660 34676
subst 34630 5624 112 34633 34677
subst 34629 113 17 34231 34678
mp 34626 34627 34679
intro 34680
mp 33285 3269 34681
intro 34682
gen 34683
mp 116 3269 34684
intro 34685
dne 34686
mp 20211 3269 34687
intro 34688
gen 34689
mp 116 3269 34690
intro 34691
dne 34692
intro 34693
intro 34694
gen 34695
gen 34696
gen 34697
mp 126 34625 34698
intro 34699
spec 106 0 3269
= 9291 1
subst 34702 5 1 3269 9480
mp 6461 34701 34703
intro 34704
intro 34705
gen 34706
gen 34707
mp 111 34700 34708
intro 34709
= 5786 193
spec 100 51 3269
mp 34711 34712 5820
intro 34713
gen 34714
mp 103 34710 34715
intro 34716
spec 95 1 3269
spec 3 1 3269
mp 3 34718 34719
intro 34720
gen 34721
mp 98 34717 34722
intro 34723
= 5800 1
spec 90 0 3269
mp 34725 34726 5806
intro 34727
gen 34728
mp 93 34724 34729
intro 34730
* 69 193
* 17 221
= 34732 34733
imp 84 34734
all 34735
* 5 15852
= 2597 34737
ind 84
* 69 0
= 34740 1
* 5 0
* 17 0
= 34743 70
= 1 34742
mul0 1
law 34746
refl 15852
law 34748
subst 34745 15852 0 34747 34749
refl 34742
law 34751
subst 34744 0 15852 34750 34752
= 1 34743
mul0 5
law 34755
subst 34754 34742 0 34756 34752
subst 3288 34742 34737 34753 34757
mul0 59
law 34759
subst 34741 0 34737 34758 34760
mp 34738 34739 34761
* 363 6
= 34763 1
+ 82 69
* 363 5
+ 34766 363
= 34767 1
+ 83 69
+ 31873 363
= 34770 1
+ 59 5
* 17 34772
+ 69 17
* 112 34774
= 34775 253
= 1 33577
mulS 5 1
law 34778
refl 221
law 34780
subst 34777 221 34772 34779 34781
refl 34773
law 34783
subst 34776 34772 221 34782 34784
= 1 34775
+ 69 1
* 112 34787
+ 31873 253
= 34788 34789
spec 5714 59 5715
spec 34790 5 34791
subst 34786 34773 34769 34792 34784
subst 34771 34773 34733 34785 34793
= 34767 31038
refl 34765
law 34796
subst 34795 82 83 3269 34797
subst 34768 34769 34733 34794 34798
mulS 69 1
law 34800
subst 34764 34765 34733 34799 34801
intro 34802
gen 34803
mp 34736 34762 34804
gen 34805
gen 34806
mp 87 34731 34807
intro 34808
* 6400 5
= 34810 1
* 1 18
* 5 6400
= 34813 1
+ 3583 64
+ 3330 9612
= 34816 1
+ 70 64
+ 148 9612
= 34819 7264
spec 66 1 3269
spec 65 5 34821
refl 34818
law 34823
subst 34820 64 59 34822 34824
= 34816 33652
spec 65 17 34821
refl 34815
law 34828
subst 34826 3583 70 34827 34829
subst 34817 34818 77 34825 34830
* 5 113
+ 3330 59
= 34832 34833
spec 73 17 28988
spec 34834 5 34835
subst 34814 34815 77 34831 34836
* 6400 1
* 1 6400
= 34838 34839
spec 66 18 3269
spec 34840 1 34841
subst 34811 34812 77 34837 34842
gen 34843
gen 34844
gen 34845
mp 81 34809 34846
intro 34847
* 17 33767
+ 69 220
= 34849 34850
imp 72 34851
all 34852
* 5 5800
+ 59 34742
= 34854 34855
ind 72
* 17 5802
= 34858 1
= 69 1
+ 59 0
+ 69 0
= 34862 34787
refl 34861
law 34864
subst 34863 0 34742 34757 34865
= 1 34862
add0 59
law 34868
subst 34867 34861 59 34869 34865
subst 34860 34861 34855 34866 34870
= 34858 70
refl 34854
law 34873
subst 34872 5800 1 5806 34874
subst 34859 59 34855 34871 34875
mp 34856 34857 34876
* 112 33781
= 34878 1
* 17 9
* 112 33779
= 34881 1
+ 68 17
* 112 18
+ 34884 112
= 34885 1
+ 71 17
+ 363 148
+ 34888 112
= 34889 1
+ 70 17
+ 69 34891
+ 148 112
+ 363 34893
+ 363 1
= 34894 34895
mulS 17 1
law 34897
subst 33501 220 34891 34898 33503
refl 34892
law 34900
subst 34896 34891 220 34899 34901
+ 34888 1
+ 363 7264
= 34903 34904
+ 3591 5
+ 34906 1
+ 3591 8
= 34907 34908
all 34909
spec 23 69 3269
spec 34910 70 34911
spec 34905 17 34912
subst 34890 34892 34850 34902 34913
= 34885 5834
refl 34883
law 34916
subst 34915 68 71 3269 34917
subst 34886 34887 34850 34914 34918
mulS 17 8
law 34920
subst 34882 34883 34850 34919 34921
= 34878 253
refl 34849
law 34924
subst 34923 33767 9 33784 34925
subst 34879 34880 34850 34922 34926
intro 34927
gen 34928
mp 34853 34877 34929
gen 34930
gen 34931
mp 75 34848 34932
intro 34933
= 221 32733
imp 65 34935
all 34936
= 15852 48
ind 65
= 34742 1
subst 34940 0 48 8313 34747
mp 34938 34939 34941
= 33577 1
= 34774 1
+ 64 5
= 1 17806
spec 62 1 3269
spec 61 5 34947
refl 32733
law 34949
subst 34946 32733 34945 34948 34950
= 34774 42
refl 34772
law 34953
subst 34952 59 64 3269 34954
subst 34944 34945 32733 34951 34955
subst 34943 34772 32733 34956 34779
intro 34957
gen 34958
mp 34937 34942 34959
gen 34960
mp 67 34934 34961
intro 34962
* 6 193
+ 221 193
= 34964 34965
imp 61 34966
all 34967
+ 15852 0
= 32856 34969
ind 61
= 32860 1
+ 34742 0
= 1 34973
add0 15852
law 34975
refl 34969
law 34977
subst 34974 34969 15852 34976 34978
subst 3288 15852 34969 34979 34750
subst 34972 0 34969 34980 32864
mp 34970 34971 34981
* 168 6
= 34983 1
+ 1555 168
= 34985 1
+ 60 6
+ 69 5
+ 34988 168
= 34989 1
+ 60 5
s 34991
+ 34988 17
s 34993
= 34994 1
+ 34772 1
s 34996
+ 34774 5
s 34998
= 34999 1
+ 34772 193
+ 34774 6
= 35002 34002
refl 35001
law 35004
subst 35003 34772 221 34782 35005
= 1 35002
addS 34772 1
law 35008
subst 35007 35001 34997 35009 35005
subst 35000 35001 34965 35006 35010
= 34994 193
+ 34988 1
+ 34787 5
= 35013 35014
+ 460 1
+ 34895 5
= 35016 35017
all 35018
spec 29 59 3269
spec 35019 1 35020
spec 35015 5 35021
refl 34992
law 35023
subst 35012 34991 34996 35022 35024
subst 34995 34997 34965 35011 35025
addS 60 5
law 35027
subst 34990 34992 34965 35026 35028
= 34985 34006
subst 35030 58 60 3269 32984
subst 34986 34987 34965 35029 35031
mulS 6 1
law 35033
subst 34984 32982 34965 35032 35034
intro 35035
gen 35036
mp 34968 34982 35037
gen 35038
mp 63 34963 35039
intro 35040
* 51 193
= 35042 193
imp 56 35043
all 35044
* 51 0
= 35046 0
ind 56
mul0 51
law 35049
mp 35047 35048 35050
* 51 6
= 35052 1
+ 55 51
+ 734 51
= 35055 1
+ 55 0
s 35057
+ 734 0
s 35059
= 35060 1
s 55
= 735 193
refl 35062
law 35064
subst 35063 55 1 3269 35065
= 35060 193
add0 55
law 35068
refl 35058
law 35070
subst 35067 35057 55 35069 35071
subst 35061 35062 193 35066 35072
addS 55 0
law 35074
subst 35056 35058 193 35073 35075
mulS 51 1
law 35077
subst 35053 35054 193 35076 35078
intro 35079
gen 35080
mp 35045 35051 35081
mp 57 35041 35082
intro 35083
= 6327 1
+ 15852 1
+ 34742 5
= 35087 1
= 35087 13
refl 35086
law 35090
subst 35089 15852 0 34747 35091
subst 35088 2 1 34719 35092
mulS 1 0
law 35094
subst 35085 35086 1 35093 35095
gen 35096
mp 54 35084 35097
intro 35098
= 18859 0
imp 49 35100
all 35101
= 24263 0
ind 49
mp 35103 35104 24356
* 0 6
= 35106 1
+ 48 0
+ 8272 0
= 35109 1
add0 48
law 35111
subst 35110 48 0 3269 35112
mulS 0 1
law 35114
subst 35107 35108 0 35113 35115
intro 35116
gen 35117
mp 35102 35105 35118
mp 50 35099 35119
intro 35120
= 113 25
imp 35122 8341
= 128 8
imp 35124 3315
all 35125
spec 40 17 3269
spec 35126 5 35127
spec 35123 1 35128
= 22198 1
spec 14 5 5798
subst 35130 13 8 35131 3269
subst 6399 42 8 35132 22283
mp 36 35129 35133
intro 35134
gen 35135
gen 35136
gen 35137
mp 47 35121 35138
intro 35139
+ 17 193
= 35141 33767
imp 35142 37
imp 38 35143
all 35144
= 5802 5800
imp 35146 104
ind 38
subst 34702 5800 1 5806 3269
subst 8858 5802 1 35149 34018
intro 35150
mp 35147 35148 35151
= 34050 9
inj 25 8
law 35154
+ 112 6
= 35156 1
subst 35157 33767 9 33784 3269
= 1 35156
addS 17 1
law 35160
refl 35141
law 35162
subst 35159 35141 34050 35161 35163
subst 34053 35141 9 35158 35164
mp 35153 35155 35165
mp 36 3269 35166
intro 35167
intro 35168
gen 35169
mp 35145 35152 35170
gen 35171
gen 35172
mp 41 35140 35173
intro 35174
+ 112 18
= 35176 1
+ 6400 5
= 35178 1
+ 997 1
+ 8117 1
= 35181 29524
spec 4104 17 4105
spec 35182 1 35183
= 35178 13
refl 19
law 35186
subst 35185 18 997 8174 35187
subst 35179 35180 31 35184 35188
= 1 35178
+ 6400 1
= 35191 29523
spec 5628 5 5629
spec 35192 1 35193
subst 35190 19 20 35194 35187
subst 35177 19 31 35189 35195
gen 35196
gen 35197
gen 35198
mp 35 35175 35199
intro 35200
+ 17 13
+ 135 17
= 1 35203
spec 5628 1 5629
spec 4103 5 35205
refl 26
law 35207
subst 35204 26 35202 35206 35208
= 35176 113
refl 20
law 35211
subst 35210 8 13 29088 35212
subst 35177 35202 26 35209 35213
subst 35179 20 26 35214 35194
gen 35215
gen 35216
gen 35217
mp 30 35201 35218
intro 35219
+ 18 193
+ 17 33767
= 35221 35222
imp 21 35223
all 35224
+ 8 0
+ 5 5800
= 35226 35227
ind 21
+ 18 0
= 35230 1
= 18 25
refl 5800
law 35233
subst 19629 5800 1 5806 35234
subst 35232 1 5800 35235 9070
add0 8
law 35237
subst 35231 8 35227 35236 35238
mp 35228 35229 35239
+ 6400 6
= 35241 1
s 19
s 35178
= 35244 1
s 20
s 35176
= 35247 1
+ 17 9
+ 112 33779
= 35250 113
refl 35249
law 35252
subst 35251 9 33767 33787 35253
= 1 35250
addS 17 8
law 35256
subst 35255 35249 35246 35257 35253
subst 35248 35249 35222 35254 35258
= 35244 193
refl 35243
law 35261
subst 35260 19 20 3269 35262
subst 35245 35246 35222 35259 35263
addS 18 1
law 35265
subst 35242 35243 35222 35264 35266
intro 35267
gen 35268
mp 35225 35240 35269
gen 35270
gen 35271
mp 24 35220 35272
intro 35273
= 33767 31220
imp 14 35275
all 35276
= 5800 2
ind 14
= 1 6921
refl 2
law 35281
subst 35280 2 1 34719 35282
subst 6461 1 2 35283 5806
mp 35278 35279 35284
s 13
= 1 31223
spec 11 1 3269
spec 10 5 35288
subst 35287 31220 35286 35289 31267
= 33779 193
refl 9
law 35292
subst 35291 8 13 3269 35293
subst 33780 35286 31220 35290 35294
subst 34014 9 31220 35295 33784
intro 35296
gen 35297
mp 35277 35285 35298
gen 35299
mp 16 35274 35300
intro 35301
+ 6 193
s 33767
= 35303 35304
imp 10 35305
all 35306
+ 193 0
= 35308 5801
ind 10
+ 6 0
= 35311 1
subst 33958 1 5800 35235 5818
add0 193
law 35314
subst 35312 193 5801 35313 35315
mp 35309 35310 35316
+ 168 6
= 35318 1
s 7
s 31226
= 35321 1
s 9
s 33779
= 35324 193
refl 35323
law 35326
subst 35325 9 33767 33787 35327
= 35321 193
refl 35320
law 35330
subst 35329 7 9 3269 35331
subst 35322 35323 35304 35328 35332
addS 6 1
law 35334
subst 35319 35320 35304 35333 35335
intro 35336
gen 35337
mp 35307 35317 35338
gen 35339
mp 12 35302 35340
intro 35341
+ 0 193
= 35343 193
imp 3 35344
all 35345
= 19580 0
ind 3
mp 35347 35348 9162
+ 0 6
= 35350 1
s 2
s 6921
= 35353 193
refl 35352
law 35355
subst 35354 2 1 3269 35356
addS 0 1
law 35358
subst 35351 35352 193 35357 35359
intro 35360
gen 35361
mp 35346 35349 35362
mp 4 35342 35363"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 6
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 4
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 1
theorem result20 : part20.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part20.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 1 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 2 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 1 result16
    (link Peanis.Theory.pa target part16.rest 1 result17
    (link Peanis.Theory.pa target part17.rest 6 result18
    (link Peanis.Theory.pa target part18.rest 4 result19
    (link Peanis.Theory.pa target part19.rest 1 result20 bodyOk)))))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n0) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ ((n0 * n7) + n8)) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ ((n0 * n7) + n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ ((n0 * n7) + n8)) * n3))) + n10)) → False)) → False) → False)) → False) → (n10 = (n9 + n8)))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ n7) * n5))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n11 : Nat, ((n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n10)) → False)) → False) → False)) → False) → (n10 = (n9 + n8)))))))))) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + n6)) → False)) → False) → False)) → False) → (n6 = 0))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n0) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ ((n0 * n10) + n11)) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ ((n0 * n10) + n11)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ ((n0 * n10) + n11)) * n3))) + n13)) → False)) → False) → False)) → False) → (n13 = (n12 + n11)))))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n10) * n5))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) + n13)) → False)) → False) → False)) → False) → (n13 = (n12 + n11)))))))))) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((n7 * n0) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (n7 * n0)) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ (n7 * n0)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n0) + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((((Nat.succ (Nat.succ 0)) + n10) = n0) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n8 = (((Nat.succ n6) * n7) * n9))))))))))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n0)) → ((∃ n11 : Nat, (((Nat.succ ((n0 * n7) + n8)) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ ((n0 * n7) + n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ ((n0 * n7) + n8)) * n3))) + n10)))) → (n10 = (n9 + n8)))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ n7) * n5))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n11 : Nat, (n4 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n10)))) → (n10 = (n9 + n8)))))))))) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + n6)))) → (n6 = 0))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n0)) → ((∃ n14 : Nat, (((Nat.succ ((n0 * n10) + n11)) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ ((n0 * n10) + n11)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ ((n0 * n10) + n11)) * n3))) + n13)))) → (n13 = (n12 + n11)))))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n10) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n10) * n5))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n5))) + n13)))) → (n13 = (n12 + n11)))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n7)))))))) → ((∃ n10 : Nat, (((n7 * n0) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ (n7 * n0)) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ (n7 * n0)) * n5))) + n8)))) → ((((∃ n10 : Nat, (((Nat.succ n0) + n10) = (Nat.succ (Nat.succ 0)))) → (n9 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n0)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n0) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ (Nat.succ 0)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) → (n8 = (((Nat.succ n6) * n7) * n9))))))))))))))))))))))) :=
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
