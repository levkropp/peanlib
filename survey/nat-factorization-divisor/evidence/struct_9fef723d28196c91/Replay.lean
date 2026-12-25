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
  peanis_table% "v n1
z
= 0 1
bot
imp 2 3
v n2
s 5
v n0
+ 6 7
= 8 0
imp 9 3
all 10
imp 11 3
+ 0 7
= 13 5
imp 14 3
all 15
imp 16 3
s 1
s 18
+ 19 7
v n3
= 20 21
imp 22 3
all 23
imp 24 3
* 0 7
v n4
= 26 27
imp 28 3
all 29
imp 30 3
= 7 18
imp 32 3
= 7 21
imp 33 34
imp 31 35
all 36
imp 37 3
imp 25 38
imp 39 3
+ 27 7
= 41 18
imp 42 3
all 43
imp 44 3
= 5 1
imp 45 46
v n5
= 48 1
imp 49 46
* 18 0
s 51
= 20 52
imp 53 3
all 54
imp 55 3
* 7 52
+ 57 18
= 5 58
imp 59 3
all 60
imp 61 3
imp 62 3
imp 56 63
imp 64 3
v n8
= 8 66
imp 67 3
all 68
imp 69 3
s 0
+ 71 7
* 6 21
s 73
= 72 74
imp 75 3
all 76
imp 77 3
* 7 74
+ 79 0
= 27 80
imp 81 3
all 82
imp 83 3
imp 84 3
imp 78 85
imp 86 3
v n9
* 0 88
s 89
+ 90 7
s 6
* 92 21
s 93
= 91 94
imp 95 3
all 96
imp 97 3
* 7 94
+ 99 89
= 27 100
imp 101 3
all 102
imp 103 3
imp 104 3
imp 98 105
imp 106 3
imp 87 107
imp 70 108
all 109
all 110
s 21
+ 112 7
v n6
s 114
* 115 0
s 116
= 113 117
imp 118 3
all 119
imp 120 3
* 7 117
+ 122 21
= 5 123
imp 124 3
all 125
imp 126 3
imp 127 3
imp 121 128
imp 129 3
imp 130 3
imp 111 131
imp 132 3
imp 133 3
imp 65 134
imp 135 3
imp 136 3
all 137
imp 138 3
imp 139 3
all 140
imp 141 3
* 7 0
= 143 114
imp 144 3
imp 142 145
imp 146 3
imp 147 3
all 148
imp 149 3
= 20 27
imp 151 3
all 152
imp 153 3
imp 49 3
* 27 7
= 156 0
imp 157 3
all 158
imp 159 3
imp 160 3
imp 155 161
imp 154 162
imp 163 3
imp 150 164
imp 165 3
imp 166 3
imp 50 167
imp 168 3
imp 169 3
imp 47 170
imp 171 3
imp 172 3
all 173
imp 174 3
imp 40 175
imp 40 3
imp 177 2
imp 178 3
imp 176 179
imp 180 3
imp 45 2
= 27 1
imp 183 2
v n7
= 8 185
imp 186 3
all 187
imp 188 3
imp 189 108
all 190
all 191
s 48
* 193 0
s 194
= 113 195
imp 196 3
all 197
imp 198 3
* 7 195
+ 200 21
= 5 201
imp 202 3
all 203
imp 204 3
imp 205 3
imp 199 206
imp 207 3
imp 208 3
imp 192 209
imp 210 3
imp 211 3
imp 65 212
imp 213 3
imp 214 3
all 215
imp 216 3
imp 217 3
all 218
imp 219 3
= 143 48
imp 221 3
imp 220 222
imp 223 3
imp 224 3
all 225
imp 226 3
imp 183 3
imp 228 161
imp 154 229
imp 230 3
imp 227 231
imp 232 3
imp 233 3
imp 184 234
imp 235 3
imp 236 3
imp 182 237
imp 238 3
imp 239 3
all 240
imp 241 3
imp 40 242
= 7 1
imp 177 244
imp 245 3
imp 243 246
imp 247 3
imp 248 12
imp 181 249
all 250
all 251
imp 252 3
imp 17 253
imp 254 3
imp 255 3
all 256
imp 257 3
imp 12 258
imp 4 259
all 260
all 261"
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
= 246 5
imp 247 89
all 248
imp 249 89
= 25 69
imp 251 89
all 252
imp 253 89
imp 250 254
all 255
all 256
= 70 5
imp 258 89
all 259
imp 260 89
imp 207 123
imp 261 262
all 263
all 264
imp 188 123
all 266
all 267
s 51
+ 269 1
= 270 5
imp 271 89
all 272
imp 273 89
= 59 17
imp 275 89
all 276
imp 277 89
= 1 51
imp 279 89
= 1 5
imp 280 281
imp 278 282
all 283
imp 284 89
imp 274 285
imp 286 89
imp 287 89
imp 281 89
imp 289 89
imp 280 290
imp 291 89
imp 292 89
imp 278 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 288 298
imp 274 299
all 300
= 48 5
imp 302 89
all 303
imp 304 89
imp 305 206
all 306
= 5 0
imp 308 89
imp 207 309
imp 261 310
all 311
all 312
= 7 17
imp 314 89
all 315
imp 316 89
imp 317 89
imp 274 318
imp 319 89
imp 320 89
imp 278 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 288 326
imp 274 327
all 328
* 127 1
= 330 17
imp 331 89
all 332
imp 333 89
= 330 5
imp 335 89
all 336
imp 337 89
imp 261 338
imp 334 339
all 340
all 341
all 342
* 0 0
+ 344 1
= 345 0
imp 346 89
all 347
imp 348 89
* 51 51
= 246 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 215 317
all 358
all 359
imp 201 89
imp 361 219
all 362
all 363
* 5 5
s 365
+ 366 1
* 6 6
= 367 368
imp 369 89
all 370
imp 371 89
all 372
+ 365 1
= 374 365
imp 375 89
all 376
imp 377 89
imp 372 89
imp 378 379
imp 380 89
all 381
= 374 17
imp 383 89
all 384
imp 385 89
= 184 368
imp 387 89
all 388
imp 389 89
imp 390 89
imp 386 391
imp 392 89
s 127
= 374 394
imp 395 89
all 396
imp 397 89
s 394
+ 399 1
= 400 368
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 393 410
all 411
all 412
imp 393 89
all 414
imp 415 89
all 416
= 5 51
imp 418 89
imp 202 288
imp 419 420
imp 261 421
all 422
all 423
= 270 17
imp 425 89
all 426
imp 427 89
imp 201 288
imp 428 429
imp 261 430
all 431
all 432
s 142
+ 434 1
= 435 127
imp 436 89
all 437
imp 438 89
= 246 17
imp 440 89
all 441
imp 442 89
s 161
+ 444 1
= 445 163
imp 446 89
all 447
imp 448 89
imp 123 449
imp 443 450
imp 439 451
all 452
all 453
all 454
all 455
= 7 365
imp 457 89
all 458
imp 459 89
imp 274 460
all 461
imp 393 317
imp 428 463
all 464
all 465
all 463
imp 274 467
all 468
* 17 17
+ 470 1
= 471 127
imp 472 89
all 473
imp 474 89
= 374 127
imp 476 89
all 477
imp 478 89
+ 394 1
= 480 368
imp 481 89
all 482
imp 483 89
imp 484 89
imp 479 485
imp 486 89
imp 487 123
imp 475 488
all 489
all 490
all 491
all 488
imp 278 89
imp 493 494
imp 274 495
all 496
imp 497 89
imp 274 498
imp 499 89
imp 287 500
imp 500 287
imp 502 89
imp 501 503
imp 504 89
all 505
= 59 127
imp 507 89
all 508
imp 509 89
imp 510 89
imp 219 511
imp 274 512
all 513
= 1 17
imp 280 515
imp 510 516
all 517
imp 518 89
imp 428 519
imp 520 89
imp 514 521
imp 390 522
imp 428 523
all 524
all 525
= 270 269
imp 527 89
all 528
imp 529 89
= 59 269
imp 531 89
all 532
imp 533 89
= 1 269
imp 280 535
imp 534 536
all 537
imp 538 89
imp 530 539
imp 540 89
imp 287 494
imp 542 89
imp 543 89
all 544
imp 545 89
imp 280 546
all 547
* 51 5
s 549
= 270 550
imp 551 89
all 552
imp 553 89
* 1 550
+ 555 51
= 17 556
imp 557 89
all 558
imp 559 89
imp 560 89
imp 554 561
imp 562 89
= 184 0
imp 564 89
all 565
imp 566 89
* 183 127
s 568
= 7 569
imp 570 89
all 571
imp 572 89
* 1 569
+ 574 5
= 142 575
imp 576 89
all 577
imp 578 89
imp 579 89
imp 573 580
imp 581 89
v n5
* 5 583
s 584
+ 585 1
s 183
* 587 127
s 588
= 586 589
imp 590 89
all 591
imp 592 89
* 1 589
+ 594 584
= 142 595
imp 596 89
all 597
imp 598 89
imp 599 89
imp 593 600
imp 601 89
imp 582 602
imp 567 603
all 604
all 605
imp 563 89
imp 606 607
imp 608 89
imp 609 89
imp 563 610
imp 611 89
imp 612 89
all 613
imp 614 89
imp 615 89
all 616
imp 617 89
all 618
= 246 6
imp 620 89
all 621
imp 622 89
all 623
= 246 69
imp 625 89
all 626
imp 627 89
imp 250 628
imp 443 629
all 630
all 631
= 330 69
imp 633 89
all 634
imp 635 89
imp 334 636
all 637
all 638
all 639
= 8 127
imp 641 89
all 642
imp 643 89
imp 644 278
imp 250 645
all 646
imp 136 89
imp 647 648
imp 649 89
imp 650 89
imp 250 651
imp 652 89
imp 653 89
all 654
imp 655 89
all 656
all 657
= 7 394
imp 659 89
all 660
imp 661 89
* 394 1
+ 663 5
= 664 17
imp 665 89
all 666
imp 667 89
imp 668 89
imp 662 669
imp 670 89
imp 671 89
all 672
imp 673 89
all 674
all 675
* 569 1
+ 677 5
= 678 142
imp 679 89
all 680
imp 681 89
imp 682 89
imp 573 683
imp 684 89
imp 685 582
all 686
all 687
all 688
all 689
imp 582 89
all 691
imp 692 89
all 693
all 694
all 695
imp 250 212
all 697
* 5 365
s 699
= 58 700
imp 701 89
all 702
imp 703 89
imp 250 704
all 705
* 127 17
* 707 59
* 163 70
= 708 709
all 710
all 711
all 712
all 713
= 246 142
imp 715 89
all 716
imp 717 89
= 8 142
imp 719 89
all 720
imp 721 89
= 59 583
imp 723 89
all 724
imp 725 89
imp 722 726
imp 250 727
all 728
= 25 127
imp 730 89
all 731
imp 732 89
* 183 583
s 734
* 735 5
* 394 583
s 737
* 738 1
s 739
= 736 740
imp 741 89
all 742
imp 743 89
imp 744 89
all 745
imp 746 89
imp 317 747
imp 733 748
imp 729 749
imp 718 750
all 751
all 752
all 753
all 754
s 70
* 5 756
+ 757 1
* 17 758
s 759
s 69
* 761 756
= 760 762
all 763
all 764
all 765
imp 219 510
imp 250 767
all 768
= 7 127
imp 770 89
all 771
imp 772 89
* 6 142
s 774
* 775 1
* 394 142
s 777
* 778 17
s 779
= 776 780
imp 781 89
all 782
imp 783 89
imp 773 784
all 785
imp 786 89
all 787
imp 788 89
imp 769 789
imp 443 790
all 791
all 792
s 663
+ 707 5
* 794 795
+ 17 796
* 1 795
+ 798 17
* 799 394
+ 800 5
= 797 801
all 802
all 803
all 804
all 805
= 184 778
imp 807 89
all 808
imp 809 89
* 1 778
+ 811 17
= 583 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 810 817
imp 818 89
* 778 1
= 820 5
imp 821 89
all 822
imp 823 89
+ 583 5
= 825 812
imp 826 89
all 827
imp 828 89
imp 829 89
imp 810 830
imp 831 89
imp 824 832
imp 819 833
all 834
all 835
all 836
all 837
all 838
= 246 127
imp 840 89
all 841
imp 842 89
= 59 142
imp 844 89
all 845
imp 846 89
imp 644 847
imp 250 848
all 849
= 5 812
imp 851 89
all 852
imp 853 89
imp 854 89
imp 810 855
imp 856 89
= 184 583
imp 858 89
all 859
imp 860 89
v n6
* 183 862
s 863
= 7 864
imp 865 89
all 866
imp 867 89
v n7
* 1 864
+ 870 5
= 869 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 868 876
imp 877 89
= 127 871
imp 879 89
all 880
imp 881 89
imp 882 89
imp 868 883
imp 884 89
imp 878 885
imp 861 886
all 887
all 888
imp 889 89
imp 857 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 644 895
imp 850 896
imp 843 897
all 898
all 899
all 900
all 901
imp 582 722
all 903
all 904
all 905
all 906
s 583
= 435 908
imp 909 89
all 910
imp 911 89
* 434 5
+ 913 127
= 914 583
* 434 1
+ 916 17
= 917 583
imp 918 219
imp 915 919
imp 912 920
all 921
all 922
all 923
all 924
all 925
all 926
= 184 394
imp 928 89
all 929
imp 930 89
+ 663 17
= 932 142
imp 933 89
all 934
imp 935 89
imp 936 89
imp 931 937
imp 938 89
= 664 142
imp 940 89
all 941
imp 942 89
imp 943 89
imp 662 944
imp 945 89
imp 946 119
imp 939 947
all 948
all 949
all 950
all 951
imp 582 685
all 953
all 954
all 955
all 956
= 7 778
imp 958 89
all 959
imp 960 89
+ 811 5
= 583 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 961 967
imp 968 89
imp 969 119
imp 819 970
all 971
all 972
all 973
all 974
all 975
= 143 5
imp 977 89
all 978
imp 979 89
* 183 142
s 981
= 7 982
imp 983 89
all 984
imp 985 89
* 1 982
+ 987 5
= 127 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 986 993
imp 994 89
imp 878 995
imp 861 996
all 997
all 998
imp 999 89
all 1000
imp 1001 89
imp 980 1002
imp 647 1003
imp 250 1004
all 1005
all 1006
all 1007
all 1008
s 913
= 480 1010
imp 1011 89
all 1012
imp 1013 89
* 1 1010
+ 1015 127
= 17 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1014 1021
imp 1022 89
= 184 862
imp 1024 89
all 1025
imp 1026 89
* 183 869
s 1028
= 7 1029
imp 1030 89
all 1031
imp 1032 89
v n8
* 1 1029
+ 1035 5
= 1034 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1033 1041
imp 1042 89
imp 1043 582
imp 1027 1044
all 1045
all 1046
imp 1047 89
imp 1023 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
all 1056
all 1057
all 1058
all 1059
* 183 1034
s 1061
= 7 1062
imp 1063 89
all 1064
imp 1065 89
v n9
* 1 1062
+ 1068 5
= 1067 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1066 1074
imp 1075 89
imp 1076 878
imp 861 1077
all 1078
all 1079
= 184 127
imp 1081 89
all 1082
imp 1083 89
= 583 988
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 986 1089
imp 1090 89
imp 1091 878
imp 1084 1092
imp 1080 1093
all 1094
all 1095
all 1096
all 1097
all 1098
all 1099
all 1100
* 5 869
s 1102
+ 1103 1
= 1104 589
imp 1105 89
all 1106
imp 1107 89
+ 594 1102
= 142 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 1108 1114
imp 1115 89
imp 582 1116
imp 1027 1117
all 1118
all 1119
imp 1023 89
imp 1120 1121
imp 1122 89
imp 1123 89
imp 563 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
s 862
= 184 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 1117
all 1138
all 1139
* 127 583
s 1141
+ 1142 1
s 434
* 1144 5
s 1145
= 1143 1146
imp 1147 89
all 1148
imp 1149 89
* 1 1146
+ 1151 1141
= 17 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
imp 1150 1157
imp 1158 89
imp 1159 89
imp 1140 1160
imp 1161 89
imp 1162 89
imp 563 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1132 1171
all 1172
all 1173
all 1174
= 143 51
imp 1176 89
all 1177
imp 1178 89
imp 1179 308
= 17 0
imp 1181 308
= 184 869
imp 1183 89
all 1184
imp 1185 89
* 5 1067
s 1187
+ 1188 1
= 1189 589
imp 1190 89
all 1191
imp 1192 89
+ 594 1187
= 142 1194
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
imp 1193 1199
imp 1200 89
imp 582 1201
imp 1186 1202
all 1203
all 1204
* 908 5
s 1206
= 480 1207
imp 1208 89
all 1209
imp 1210 89
* 1 1207
+ 1212 127
= 17 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
imp 1211 1218
imp 1219 89
imp 1220 89
imp 1205 1221
imp 1222 89
imp 1223 89
imp 563 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
= 64 127
imp 1233 89
imp 1232 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
= 270 142
imp 1240 89
all 1241
imp 1242 89
imp 1181 89
* 142 1
= 1245 5
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1244 1250
imp 1243 1251
imp 1252 89
imp 1239 1253
imp 1254 89
imp 1255 89
imp 1182 1256
imp 1257 89
imp 1258 89
imp 1180 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
all 1267
all 1268
= 128 51
imp 1270 89
all 1271
imp 1272 89
imp 1273 308
= 127 0
imp 1275 308
* 5 1034
s 1277
+ 1278 1
= 1279 589
imp 1280 89
all 1281
imp 1282 89
+ 594 1277
= 142 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1283 1289
imp 1290 89
imp 582 1291
imp 1186 1292
all 1293
all 1294
imp 1295 1221
imp 1296 89
imp 1297 89
imp 563 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
= 64 142
imp 1307 89
imp 1306 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
= 270 127
imp 1314 89
all 1315
imp 1316 89
imp 1275 89
imp 338 89
imp 1318 1319
imp 1317 1320
imp 1321 89
imp 1313 1322
imp 1323 89
imp 1324 89
imp 1276 1325
imp 1326 89
imp 1327 89
imp 1274 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 521 1333
imp 521 89
imp 1335 206
imp 1336 89
imp 1334 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
all 1342
all 1343
imp 1132 89
all 1345
imp 1346 89
all 1347
all 1348
* 5 862
s 1350
+ 1351 1
= 1352 589
imp 1353 89
all 1354
imp 1355 89
+ 594 1350
= 142 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1356 1362
imp 1363 89
imp 582 1364
imp 567 1365
all 1366
all 1367
= 480 550
imp 1369 89
all 1370
imp 1371 89
+ 555 127
= 17 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1368 1381
imp 1382 89
imp 1383 89
imp 563 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 279
all 1393
all 1394
= 480 1146
imp 1396 89
all 1397
imp 1398 89
+ 1151 127
= 17 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1399 1405
imp 1406 89
imp 1407 89
imp 1140 1408
imp 1409 89
imp 1410 89
imp 563 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
* 1 127
= 5 1420
imp 1421 89
imp 1306 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1419 1427
all 1428
all 1429
all 1430
= 435 1207
imp 1432 89
all 1433
imp 1434 89
+ 1212 142
= 17 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1435 1441
imp 1442 89
imp 1443 89
imp 1295 1444
imp 1445 89
imp 1446 89
imp 563 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1306 119
imp 1455 1456
all 1457
all 1458
all 1459
all 1460
imp 1027 1202
all 1462
all 1463
imp 1464 1121
imp 1465 89
imp 1466 89
imp 563 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
+ 1034 862
= 184 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 1202
all 1481
all 1482
* 583 127
s 1484
+ 1485 1
+ 862 142
s 1487
* 1488 5
s 1489
= 1486 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 1484
= 17 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 1503 89
imp 1483 1504
imp 1505 89
imp 1506 89
imp 563 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1475 1515
all 1516
all 1517
imp 1132 1518
all 1519
all 1520
all 1521
= 184 1034
imp 1523 89
all 1524
imp 1525 89
imp 1526 1202
all 1527
all 1528
* 1133 5
s 1530
= 435 1531
imp 1532 89
all 1533
imp 1534 89
* 1 1531
+ 1536 142
= 17 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
imp 1535 1542
imp 1543 89
imp 1544 89
imp 1529 1545
imp 1546 89
imp 1547 89
imp 563 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1232 261
imp 1556 1557
imp 147 1558
all 1559
all 1560
all 1561
all 1562
all 1563
* 707 1
= 1565 163
imp 1566 89
all 1567
imp 1568 89
imp 1569 261
imp 1244 1570
all 1571
all 1572
all 1573
= 270 583
imp 1575 89
all 1576
imp 1577 89
v n10
* 5 1579
s 1580
+ 1581 1
= 1582 589
imp 1583 89
all 1584
imp 1585 89
+ 594 1580
= 142 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1586 1592
imp 1593 89
imp 582 1594
imp 1186 1595
all 1596
all 1597
imp 1598 1221
imp 1599 89
imp 1600 89
imp 563 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 1233
all 1610
* 583 1
= 1612 5
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
= 184 1067
imp 1618 89
all 1619
imp 1620 89
imp 1621 1595
all 1622
all 1623
s 869
* 1625 5
s 1626
= 480 1627
imp 1628 89
all 1629
imp 1630 89
* 1 1627
+ 1632 127
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1631 1638
imp 1639 89
imp 1640 89
imp 1624 1641
imp 1642 89
imp 1643 89
imp 563 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 847
all 1653
= 143 17
imp 1655 89
all 1656
imp 1657 89
imp 1654 1658
imp 1658 1654
imp 1660 89
imp 1659 1661
imp 1662 89
imp 1617 1663
imp 1611 1664
imp 1244 1665
imp 1578 1666
all 1667
all 1668
all 1669
all 1670
all 1671
+ 583 1
= 1673 51
imp 1674 89
all 1675
imp 1676 89
imp 1677 1181
imp 1275 1181
imp 1526 1595
all 1680
all 1681
= 480 1531
imp 1683 89
all 1684
imp 1685 89
+ 1536 127
= 17 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1686 1692
imp 1693 89
imp 1694 89
imp 1682 1695
imp 1696 89
imp 1697 89
imp 563 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
* 1 17
= 1707 142
imp 1708 89
imp 1706 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
= 1612 17
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 1318 1719
imp 1578 1720
imp 1721 89
imp 1714 1722
imp 1723 89
imp 1724 89
imp 1679 1725
imp 1726 89
imp 1727 89
imp 1678 1728
imp 1729 89
imp 1232 1233
imp 1730 1731
all 1732
all 1733
all 1734
all 1735
all 1736
all 1731
imp 1261 1738
all 1739
all 1740
all 1741
all 1742
imp 1261 1252
all 1744
all 1745
all 1746
all 1747
imp 1232 847
all 1749
imp 1261 1750
all 1751
all 1752
all 1753
all 1754
= 0 0
imp 1756 308
= 64 0
imp 1758 89
imp 1306 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1756 89
imp 1765 1319
imp 1317 1766
imp 1767 89
imp 1764 1768
imp 1769 89
imp 1770 89
imp 1757 1771
imp 1772 89
imp 1773 89
imp 1274 1774
imp 1775 89
imp 1776 308
all 1777
all 1778
all 1779
imp 1261 1180
all 1781
all 1782
all 1783
all 1784
+ 862 1
= 1786 51
imp 1787 89
all 1788
imp 1789 89
imp 1790 1275
= 142 0
imp 1792 1275
v n11
* 5 1794
s 1795
+ 1796 1
= 1797 589
imp 1798 89
all 1799
imp 1800 89
+ 594 1795
= 142 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1801 1807
imp 1808 89
imp 582 1809
imp 1621 1810
all 1811
all 1812
imp 1813 1641
imp 1814 89
imp 1815 89
imp 563 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
= 1420 583
imp 1825 89
imp 1824 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
= 270 862
imp 1832 89
all 1833
imp 1834 89
imp 1792 89
* 862 1
= 1837 127
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1836 1842
imp 1835 1843
imp 1844 89
imp 1831 1845
imp 1846 89
imp 1847 89
imp 1793 1848
imp 1849 89
imp 1850 89
imp 1791 1851
imp 1852 89
imp 1790 308
imp 1792 308
imp 1186 1810
all 1856
all 1857
imp 1858 1221
imp 1859 89
imp 1860 89
imp 563 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
= 64 583
imp 1870 89
imp 1869 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
= 1837 5
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1836 1881
imp 1835 1882
imp 1883 89
imp 1876 1884
imp 1885 89
imp 1886 89
imp 1855 1887
imp 1888 89
imp 1889 89
imp 1854 1890
imp 1891 89
= 127 5
imp 1892 1893
imp 1853 1894
all 1895
all 1896
all 1897
all 1898
all 1899
all 1900
imp 261 89
imp 1264 206
all 1903
imp 1902 1904
all 1905
all 1906
imp 1339 206
all 1908
imp 494 1909
all 1910
all 1911
imp 1339 250
all 1913
imp 1914 278
all 1915
all 1916
imp 1306 278
all 1918
imp 1677 308
imp 1609 1234
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1244 1617
imp 1578 1926
imp 1927 89
imp 1925 1928
imp 1929 89
imp 1930 89
imp 1182 1931
imp 1932 89
imp 1933 89
imp 1920 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 136
all 1940
imp 1919 1941
imp 1941 1919
imp 1943 89
imp 1942 1944
imp 1945 89
imp 207 1946
imp 1317 1947
all 1948
all 1949
all 1950
imp 1706 1308
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1318 1617
imp 1578 1957
imp 1958 89
imp 1956 1959
imp 1960 89
imp 1961 89
imp 1679 1962
imp 1963 89
imp 1964 89
imp 1678 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1609 1308
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 1959
imp 1976 89
imp 1977 89
imp 1276 1978
imp 1979 89
imp 1980 89
imp 1920 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 119
imp 1970 1987
all 1988
all 1989
all 1990
all 1991
= 1 127
imp 280 1993
imp 847 1994
all 1995
imp 1996 89
imp 1317 1997
imp 1998 89
= 1 142
imp 280 2000
imp 726 2001
all 2002
imp 2003 89
imp 1243 2004
imp 2005 89
imp 2006 1939
imp 2006 89
imp 2008 206
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 136
all 2013
imp 1919 2014
imp 2014 1919
imp 2016 89
imp 2015 2017
imp 2018 89
imp 207 2019
imp 1999 2020
all 2021
all 2022
all 2023
= 184 51
imp 2025 89
all 2026
imp 2027 89
imp 2028 603
all 2029
all 2030
* 269 5
s 2032
= 480 2033
imp 2034 89
all 2035
imp 2036 89
* 1 2033
+ 2038 127
= 17 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2037 2044
imp 2045 89
imp 2046 89
imp 2031 2047
imp 2048 89
imp 2049 89
imp 563 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
all 2058
imp 1999 1264
imp 1999 89
imp 2061 206
imp 2062 89
imp 2060 2063
imp 2064 89
imp 2065 250
all 2066
imp 261 2067
imp 2067 261
imp 2069 89
imp 2068 2070
imp 2071 89
imp 207 2072
imp 521 2073
all 2074
all 2075
imp 278 1914
imp 309 2077
imp 287 2078
all 2079
all 2080
imp 1892 89
all 2082
imp 2083 89
imp 2084 515
all 2085
imp 1261 2086
all 2087
all 2088
all 2089
all 2090
imp 231 89
all 2092
imp 2093 89
imp 2094 206
all 2095
imp 278 278
imp 102 2097
all 2098
imp 2099 89
imp 92 2100
imp 2101 89
imp 2102 89
imp 102 2103
imp 2104 89
all 2105
+ 69 1
= 2107 127
imp 2108 89
imp 773 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 250 2117
all 2118
all 2119
imp 1181 1993
+ 330 5
= 2122 142
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 773 2127
imp 2128 89
imp 843 2129
imp 2130 89
imp 2121 2131
imp 2132 89
imp 2111 2133
all 2134
all 2135
all 2136
all 2137
imp 308 515
+ 70 5
= 2140 127
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 317 2145
imp 2146 89
imp 443 2147
imp 2148 89
imp 2139 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
all 2154
all 2155
imp 510 278
imp 847 2157
all 2158
imp 2159 89
imp 278 2160
imp 2161 89
imp 2162 89
imp 510 2163
imp 2164 89
imp 847 278
imp 510 2166
all 2167
imp 2168 89
imp 510 2169
imp 2170 89
imp 2171 89
imp 278 2172
imp 2173 89
imp 2165 2174
all 2175
all 2176
all 2177
= 330 18
imp 2179 89
all 2180
imp 2181 89
imp 2182 338
imp 334 2183
all 2184
all 2185
all 2186
imp 2182 334
imp 338 2188
all 2189
all 2190
all 2191
+ 17 163
+ 0 330
= 2193 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 261
all 2202
all 2203
* 583 5
+ 142 2205
+ 127 1612
= 2206 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
+ 127 2205
+ 17 1612
= 2215 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
= 2206 2216
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2223 2230
imp 2214 2231
all 2232
all 2233
all 2234
all 2235
* 142 5
+ 127 2237
+ 17 1245
= 2238 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
+ 17 2237
+ 127 1245
= 2247 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2246 2255
all 2256
all 2257
all 2258
= 1245 127
imp 2260 89
all 2261
imp 2262 89
imp 2246 2223
imp 2263 2264
all 2265
all 2266
all 2267
all 2268
imp 261 2201
all 2270
all 2271
imp 726 278
imp 847 2273
all 2274
imp 2275 89
imp 847 2276
imp 2277 89
imp 2278 89
imp 510 2279
imp 2280 89
imp 510 2273
all 2282
imp 2283 89
imp 847 2284
imp 2285 89
imp 2286 89
imp 278 2287
imp 2288 89
imp 2281 2289
imp 2214 2290
all 2291
all 2292
all 2293
all 2294
= 7 142
imp 2296 89
all 2297
imp 2298 89
+ 707 1
= 2300 142
imp 2301 89
imp 2299 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 843 2307
imp 2308 89
imp 1182 2309
imp 2310 89
imp 2111 2311
all 2312
all 2313
all 2314
all 2315
imp 308 206
imp 443 2114
imp 2318 89
imp 2317 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
all 2324
all 2325
= 480 583
imp 2327 89
all 2328
imp 2329 89
* 142 127
+ 2331 17
= 2332 583
imp 2333 89
imp 2330 2334
imp 2335 89
= 7 583
imp 2337 89
all 2338
imp 2339 89
+ 2237 1
= 2341 583
imp 2342 89
imp 2340 2343
imp 2344 89
= 17 1
imp 2346 89
imp 1893 2347
imp 2348 89
imp 2345 2349
imp 2336 2350
all 2351
all 2352
all 2353
all 2354
all 2355
all 2356
imp 2133 2111
imp 2311 2358
imp 843 2359
all 2360
all 2361
all 2362
all 2363
imp 2133 2108
imp 2311 2365
all 2366
all 2367
all 2368
all 2369
+ 142 330
= 2193 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2151 2378
all 2379
all 2380
all 2381
= 5 17
imp 1275 2383
= 184 142
imp 2385 89
all 2386
imp 2387 89
+ 1245 17
= 2389 127
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2388 2394
imp 2395 89
imp 718 2396
imp 2397 89
imp 2384 2398
imp 2399 89
imp 726 2166
all 2401
imp 2402 89
imp 510 2403
imp 2404 89
imp 2405 89
imp 847 2406
imp 2407 89
imp 2289 2408
imp 2400 2409
all 2410
all 2411
all 2412
all 2413
imp 2165 89
all 2415
imp 2416 89
imp 733 2417
all 2418
all 2419
all 2420
all 2417
all 2422
imp 261 1569
all 2424
all 2425
all 2426
= 330 583
imp 2428 89
all 2429
imp 2430 89
= 330 142
imp 2432 89
all 2433
imp 2434 89
= 59 862
imp 2436 89
all 2437
imp 2438 89
imp 726 847
imp 2439 2440
all 2441
imp 2442 89
imp 2435 2443
imp 2444 89
imp 2445 89
imp 2431 2446
imp 2447 89
* 17 583
= 59 2449
imp 2450 89
all 2451
imp 2452 89
* 17 142
= 59 2454
imp 2455 89
all 2456
imp 2457 89
* 17 127
= 59 2459
imp 2460 89
all 2461
imp 2462 89
imp 2458 2463
imp 2453 2464
imp 2448 2465
all 2466
all 2467
all 2468
all 2469
all 2470
imp 119 261
all 2472
all 2473
imp 278 279
imp 510 2475
all 2476
= 55 17
imp 2478 89
all 2479
imp 2480 89
= 59 51
imp 2482 89
all 2483
imp 2484 89
imp 278 2485
imp 510 2486
all 2487
imp 2488 89
imp 97 2489
imp 2490 89
imp 2491 89
imp 2481 2492
imp 2493 89
imp 2477 2494
all 2495
all 2496
imp 510 279
imp 278 2498
all 2499
= 59 707
imp 2501 89
all 2502
imp 2503 89
imp 2504 510
imp 510 2504
imp 2506 89
imp 2505 2507
imp 2508 89
imp 2500 2509
all 2510
all 2511
all 2512
imp 847 279
imp 278 2514
all 2515
imp 2504 278
imp 278 2504
imp 2518 89
imp 2517 2519
imp 2520 89
imp 2516 2521
all 2522
all 2523
all 2524
imp 334 89
imp 636 89
imp 1319 2527
imp 2526 2528
imp 1999 2529
all 2530
all 2531
all 2532
= 270 869
imp 2534 89
all 2535
imp 2536 89
= 59 1034
imp 2538 89
all 2539
imp 2540 89
= 1 869
imp 280 2542
imp 2541 2543
all 2544
imp 2545 89
imp 2537 2546
imp 2547 89
= 583 0
imp 2549 89
+ 869 1
= 2551 51
imp 2552 89
all 2553
imp 2554 89
imp 2555 1275
imp 2549 1275
v n12
* 5 2558
s 2559
+ 2560 1
= 2561 589
imp 2562 89
all 2563
imp 2564 89
+ 594 2559
= 142 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2565 2571
imp 2572 89
imp 582 2573
imp 1621 2574
all 2575
all 2576
imp 2577 1641
imp 2578 89
imp 2579 89
imp 563 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
= 1707 862
imp 2589 89
imp 2588 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
* 869 1
= 2596 17
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2550 2601
imp 2537 2602
imp 2603 89
imp 2595 2604
imp 2605 89
imp 2606 89
imp 2557 2607
imp 2608 89
imp 2609 89
imp 2556 2610
imp 2611 89
imp 2555 1181
imp 1792 1181
imp 1526 2574
all 2615
all 2616
imp 2617 1695
imp 2618 89
imp 2619 89
imp 563 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 1871
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
= 2596 5
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 1836 2638
imp 2537 2639
imp 2640 89
imp 2633 2641
imp 2642 89
imp 2643 89
imp 2614 2644
imp 2645 89
imp 2646 89
imp 2613 2647
imp 2648 89
+ 127 17
= 2650 0
imp 2555 2651
* 583 142
= 2653 0
imp 2654 2651
+ 1067 1034
= 184 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 2574
all 2661
all 2662
+ 869 862
s 2664
* 2665 5
s 2666
= 480 2667
imp 2668 89
all 2669
imp 2670 89
* 1 2667
+ 2672 127
= 17 2673
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
imp 2671 2678
imp 2679 89
imp 2680 89
imp 2663 2681
imp 2682 89
imp 2683 89
imp 563 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
* 1 69
* 862 583
= 2693 2694
imp 2695 89
imp 2692 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2654 89
= 2596 69
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2702 2707
imp 2537 2708
imp 2709 89
imp 2701 2710
imp 2711 89
imp 2712 89
imp 2655 2713
imp 2714 89
imp 2715 89
imp 2652 2716
imp 2717 89
imp 2649 2718
imp 2612 2719
imp 1836 2720
imp 2550 2721
imp 2548 2722
all 2723
all 2724
all 2725
all 2726
all 2727
all 2728
all 2729
imp 2654 1275
= 64 2694
imp 2732 89
imp 2588 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2702 2638
imp 2537 2739
imp 2740 89
imp 2738 2741
imp 2742 89
imp 2743 89
imp 2731 2744
imp 2745 89
imp 2746 89
imp 2556 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2549 1181
= 64 862
imp 2754 89
imp 2628 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2550 2638
imp 2537 2761
imp 2762 89
imp 2760 2763
imp 2764 89
imp 2765 89
imp 2753 2766
imp 2767 89
imp 2768 89
imp 2613 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2555 308
imp 1186 2574
all 2776
all 2777
imp 2778 1221
imp 2779 89
imp 2780 89
imp 563 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 1871
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 2641
imp 2795 89
imp 2796 89
imp 1855 2797
imp 2798 89
imp 2799 89
imp 2775 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
= 17 8
imp 2805 2806
imp 2774 2807
imp 2752 2808
all 2809
all 2810
all 2811
imp 207 2812
imp 309 2813
imp 1999 2814
all 2815
all 2816
all 2817
= 59 869
imp 2819 89
all 2820
imp 2821 89
= 1 862
imp 280 2823
imp 2822 2824
all 2825
imp 2826 89
imp 1835 2827
imp 2828 89
imp 2829 2752
imp 2829 89
imp 2831 1181
imp 2832 89
imp 2830 2833
imp 2834 89
imp 2829 2774
imp 2831 308
imp 2837 89
imp 2836 2838
imp 2839 89
imp 2829 2805
imp 2831 206
imp 2842 89
imp 2841 2843
imp 2844 89
imp 2845 2806
imp 2840 2846
imp 2835 2847
all 2848
all 2849
all 2850
imp 207 2851
imp 309 2852
all 2853
all 2854
all 2855
imp 1179 1181
imp 1529 1695
imp 2858 89
imp 2859 89
imp 563 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 2755
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2550 1250
imp 1243 2874
imp 2875 89
imp 2873 2876
imp 2877 89
imp 2878 89
imp 2753 2879
imp 2880 89
imp 2881 89
imp 2857 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 1999 2887
imp 2061 308
imp 2889 89
imp 2888 2890
imp 2891 89
imp 1232 1871
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 1836 1250
imp 1243 2898
imp 2899 89
imp 2897 2900
imp 2901 89
imp 2902 89
imp 1855 2903
imp 2904 89
imp 2905 89
imp 1180 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 1999 2911
imp 2912 2063
imp 2913 89
imp 2914 123
imp 2892 2915
all 2916
all 2917
imp 287 2918
all 2919
imp 2920 261
imp 207 2921
all 2922
imp 207 2923
all 2924
imp 2868 1871
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 2900
imp 2931 89
imp 2932 89
imp 2614 2933
imp 2934 89
imp 2935 89
imp 2857 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 1999 2941
imp 2942 2890
imp 2943 89
imp 1132 847
imp 2944 2945
all 2946
all 2947
all 2948
all 2949
= 1 583
imp 280 2951
imp 2439 2952
all 2953
imp 2954 89
imp 1578 2955
imp 2956 89
imp 1790 1181
imp 1526 1810
all 2959
all 2960
imp 2961 1695
imp 2962 89
imp 2963 89
imp 563 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 1871
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 1884
imp 2978 89
imp 2979 89
imp 2614 2980
imp 2981 89
imp 2982 89
imp 2958 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2957 2988
imp 2957 89
imp 2990 308
imp 2991 89
imp 2989 2992
imp 2993 89
imp 1869 1308
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 1318 1881
imp 1835 3000
imp 3001 89
imp 2999 3002
imp 3003 89
imp 3004 89
imp 1276 3005
imp 3006 89
imp 3007 89
imp 1854 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 2957 3013
imp 2990 206
imp 3015 89
imp 3014 3016
imp 3017 89
imp 3018 123
imp 2994 3019
all 3020
all 3021
imp 207 3022
imp 309 3023
imp 261 3024
all 3025
all 3026
all 3027
imp 261 2920
imp 3029 89
imp 2921 3030
imp 3031 89
imp 207 3032
imp 309 3033
all 3034
all 3035
imp 2914 119
imp 2944 3037
all 3038
all 3039
all 3040
all 3041
= 184 17
imp 3043 89
all 3044
imp 3045 89
hyp
spec 196 5 3047
= 480 17
imp 3049 89
all 3050
imp 3051 89
= 480 5
imp 3053 89
all 3054
imp 3055 89
imp 123 3056
imp 3052 3057
= 435 17
imp 3059 89
all 3060
imp 3061 89
= 435 5
imp 3063 89
all 3064
imp 3065 89
imp 123 3066
imp 3062 3067
all 3068
spec 140 6 3047
spec 3069 1 3070
spec 3058 5 3071
mp 201 3072 3047
spec 264 1 3047
spec 263 5 3074
imp 2549 308
imp 1232 2755
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 2876
imp 3082 89
imp 3083 89
imp 3076 3084
imp 3085 89
imp 3086 89
imp 1180 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 1999 3092
imp 3093 2063
imp 3094 89
imp 3095 123
imp 2944 3096
all 3097
all 3098
imp 287 3099
all 3100
imp 3101 278
imp 278 3101
imp 3103 89
imp 3102 3104
spec 3035 1 3047
spec 3034 5 3106
= 0 1
imp 3108 89
imp 250 3109
spec 204 0 3047
spec 3110 1 3111
= 246 183
imp 3113 89
all 3114
imp 3115 89
= 246 394
imp 3117 89
all 3118
imp 3119 89
imp 3056 250
imp 3120 3121
imp 123 250
imp 443 3123
all 3124
spec 140 51 3047
spec 3125 6 3126
spec 3122 1 3127
= 2 17
imp 3129 89
all 3130
imp 3131 89
imp 112 623
spec 190 0 3047
spec 3133 5 3134
spec 112 5 3047
mp 3132 3135 3136
mp 3116 3128 3137
mp 201 3138 3047
mp 250 3112 3139
refl 1
law 3141
subst 281 1 0 3047 3142
mp 3108 3140 3143
intro 3144
mp 207 3107 3145
mp 309 3146 3047
mp 3102 3047 3047
intro 3148
intro 3149
mp 3105 3147 3150
intro 3151
dne 3152
spec 363 1 3047
spec 362 5 3154
= 8 583
imp 3156 89
all 3157
imp 3158 89
= 1034 0
imp 3160 1181
= 64 1067
imp 3162 89
imp 2868 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3160 89
imp 3169 1250
imp 1243 3170
imp 3171 89
imp 3168 3172
imp 3173 89
imp 3174 89
imp 3161 3175
imp 3176 89
imp 3177 89
imp 2857 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 1999 3183
imp 3184 2890
imp 3185 89
= 869 0
imp 3187 308
= 64 1034
imp 3189 89
imp 1232 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3187 89
imp 3196 1250
imp 1243 3197
imp 3198 89
imp 3195 3199
imp 3200 89
imp 3201 89
imp 3188 3202
imp 3203 89
imp 3204 89
imp 1180 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 1999 3210
imp 3211 2063
imp 3212 89
imp 3213 201
imp 3186 3214
all 3215
all 3216
imp 3217 89
imp 3159 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
= 128 142
imp 3224 89
all 3225
imp 3226 89
imp 3187 1181
imp 2972 3190
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3196 1881
imp 1835 3234
imp 3235 89
imp 3233 3236
imp 3237 89
imp 3238 89
imp 3228 3239
imp 3240 89
imp 3241 89
imp 2958 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 2957 3247
imp 3248 2992
imp 3249 89
= 862 0
imp 3251 308
= 64 869
imp 3253 89
imp 1869 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3251 89
imp 3260 1881
imp 1835 3261
imp 3262 89
imp 3259 3263
imp 3264 89
imp 3265 89
imp 3252 3266
imp 3267 89
imp 3268 89
imp 1854 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 2957 3274
imp 3275 3016
imp 3276 89
imp 3277 201
imp 3250 3278
all 3279
all 3280
imp 3281 89
imp 3227 3282
imp 3283 89
spec 3221 17 3047
imp 207 980
imp 1249 3286
spec 264 17 3047
spec 3287 127 3288
imp 1609 2755
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 2550 1617
imp 1578 3295
imp 3296 89
imp 3294 3297
imp 3298 89
imp 3299 89
imp 3076 3300
imp 3301 89
imp 3302 89
imp 1920 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 2006 3308
imp 3309 2010
imp 3310 89
imp 3311 250
all 3312
imp 1306 3254
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3260 1319
imp 1317 3319
imp 3320 89
imp 3318 3321
imp 3322 89
imp 3323 89
imp 3252 3324
imp 3325 89
imp 3326 89
imp 1274 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 521 3332
imp 3333 1337
imp 3334 89
imp 3335 250
all 3336
imp 3337 726
spec 1916 127 3047
spec 3338 17 3339
imp 1677 1275
imp 1652 2755
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 3297
imp 3347 89
imp 3348 89
imp 2557 3349
imp 3350 89
imp 3351 89
imp 3341 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 2006 3357
imp 2008 1181
imp 3359 89
imp 3358 3360
imp 3361 89
imp 1790 1792
imp 3251 1792
= 184 1579
imp 3365 89
all 3366
imp 3367 89
imp 3368 1810
all 3369
all 3370
s 1034
* 3372 5
s 3373
= 480 3374
imp 3375 89
all 3376
imp 3377 89
* 1 3374
+ 3379 127
= 17 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 3378 3385
imp 3386 89
imp 3387 89
imp 3371 3388
imp 3389 89
imp 3390 89
imp 563 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 3254
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 3263
imp 3405 89
imp 3406 89
imp 3364 3407
imp 3408 89
imp 3409 89
imp 3363 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 2957 3415
imp 2990 1275
imp 3417 89
imp 3416 3418
imp 3419 89
= 127 1
imp 3277 3421
imp 3420 3422
imp 2628 3190
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3196 2638
imp 2537 3429
imp 3430 89
imp 3428 3431
imp 3432 89
imp 3433 89
imp 3228 3434
imp 3435 89
imp 3436 89
imp 2613 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 2829 3442
imp 3443 2838
imp 3444 89
imp 2789 3190
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 3431
imp 3451 89
imp 3452 89
imp 3188 3453
imp 3454 89
imp 3455 89
imp 2775 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 2829 3461
imp 3462 2843
imp 3463 89
imp 3464 119
imp 3445 3465
all 3466
imp 3160 308
imp 1232 3163
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 3172
imp 3474 89
imp 3475 89
imp 3468 3476
imp 3477 89
imp 3478 89
imp 1180 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 1999 3484
imp 3485 2063
imp 3486 89
imp 3487 119
imp 3186 3488
all 3489
all 3490
spec 3041 142 3047
spec 3491 127 3492
spec 3467 17 3493
spec 3423 1 3494
mp 3362 3495 3047
mp 3311 3496 3047
spec 3122 17 3127
mp 3116 3498 3137
mp 1084 3499 3047
subst 250 17 1 3497 3500
intro 3501
gen 3502
mp 3313 3340 3503
mp 2435 3289 3504
= 0 127
spec 3110 127 3111
+ 908 1
= 3508 142
imp 3509 89
all 3510
imp 3511 89
= 246 908
imp 3513 89
all 3514
imp 3515 89
= 246 1133
imp 3517 89
all 3518
imp 3519 89
+ 1133 1
= 3521 5
imp 3522 89
all 3523
imp 3524 89
imp 3525 250
imp 3520 3526
spec 3125 434 3126
spec 3527 127 3528
= 2 583
imp 3530 89
all 3531
imp 3532 89
spec 3133 142 3134
spec 112 142 3047
mp 3533 3534 3535
mp 3516 3529 3536
mp 3512 3537 3047
mp 718 3507 3538
refl 127
law 3540
subst 2000 127 0 3047 3541
mp 3506 3539 3542
intro 3543
mp 1318 3505 3544
mp 3227 3047 3545
imp 3187 1275
imp 1824 3190
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 3236
imp 3553 89
imp 3554 89
imp 3547 3555
imp 3556 89
imp 3557 89
imp 1791 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 2957 3563
imp 2990 1181
imp 3565 89
imp 3564 3566
imp 3567 89
imp 2555 1792
imp 3160 1792
imp 3368 2574
all 3571
all 3572
imp 3573 3388
imp 3574 89
imp 3575 89
imp 563 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 3163
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3169 2638
imp 2537 3590
imp 3591 89
imp 3589 3592
imp 3593 89
imp 3594 89
imp 3570 3595
imp 3596 89
imp 3597 89
imp 3569 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 2829 3603
imp 2831 1275
imp 3605 89
imp 3604 3606
imp 3607 89
imp 2789 3163
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 3592
imp 3614 89
imp 3615 89
imp 3468 3616
imp 3617 89
imp 3618 89
imp 2775 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 2829 3624
imp 3625 2843
imp 3626 89
imp 3627 3421
imp 3608 3628
+ 1034 1
= 3630 51
imp 3631 89
all 3632
imp 3633 89
imp 3634 1181
= 1067 0
imp 3636 1181
v n13
* 5 3638
s 3639
+ 3640 1
= 3641 589
imp 3642 89
all 3643
imp 3644 89
+ 594 3639
= 142 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 3645 3651
imp 3652 89
imp 582 3653
imp 1526 3654
all 3655
all 3656
imp 3657 1695
imp 3658 89
imp 3659 89
imp 563 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
= 64 1579
imp 3669 89
imp 3668 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
= 270 1034
imp 3676 89
all 3677
imp 3678 89
imp 3636 89
* 1034 1
= 3681 5
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3680 3686
imp 3679 3687
imp 3688 89
imp 3675 3689
imp 3690 89
imp 3691 89
imp 3637 3692
imp 3693 89
imp 3694 89
imp 3635 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 2548 3700
imp 2548 89
imp 3702 308
imp 3703 89
imp 3701 3704
imp 3705 89
imp 3634 308
imp 3636 308
imp 1186 3654
all 3709
all 3710
imp 3711 1221
imp 3712 89
imp 3713 89
imp 563 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 3670
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 3689
imp 3728 89
imp 3729 89
imp 3708 3730
imp 3731 89
imp 3732 89
imp 3707 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 2548 3738
imp 3702 206
imp 3740 89
imp 3739 3741
imp 3742 89
imp 3743 119
imp 3706 3744
all 3745
= 1579 0
imp 3747 1181
= 64 1794
imp 3749 89
imp 2868 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3747 89
imp 3756 1250
imp 1243 3757
imp 3758 89
imp 3755 3759
imp 3760 89
imp 3761 89
imp 3748 3762
imp 3763 89
imp 3764 89
imp 2857 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 1999 3770
imp 3771 2890
imp 3772 89
imp 3747 308
imp 1232 3750
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 3759
imp 3780 89
imp 3781 89
imp 3774 3782
imp 3783 89
imp 3784 89
imp 1180 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 1999 3790
imp 3791 2063
imp 3792 89
imp 3793 119
imp 3773 3794
all 3795
all 3796
spec 3041 862 3047
spec 3797 142 3798
spec 3746 17 3799
spec 3629 5 3800
mp 3568 3801 3047
mp 3250 3802 3047
imp 2555 2549
imp 3187 2549
= 184 1794
imp 3806 89
all 3807
imp 3808 89
imp 3809 2574
all 3810
all 3811
s 1067
* 3813 5
s 3814
= 480 3815
imp 3816 89
all 3817
imp 3818 89
* 1 3815
+ 3820 127
= 17 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 3819 3826
imp 3827 89
imp 3828 89
imp 3812 3829
imp 3830 89
imp 3831 89
imp 563 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 3190
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 3431
imp 3846 89
imp 3847 89
imp 3805 3848
imp 3849 89
imp 3850 89
imp 3804 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 2829 3856
imp 2831 1792
imp 3858 89
imp 3857 3859
imp 3860 89
= 142 1
imp 3464 3862
imp 3861 3863
imp 3668 3163
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3169 3686
imp 3679 3870
imp 3871 89
imp 3869 3872
imp 3873 89
imp 3874 89
imp 3161 3875
imp 3876 89
imp 3877 89
imp 3635 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 2548 3883
imp 3884 3704
imp 3885 89
imp 3722 3163
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 3872
imp 3892 89
imp 3893 89
imp 3468 3894
imp 3895 89
imp 3896 89
imp 3707 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 2548 3902
imp 3903 3741
imp 3904 89
imp 3905 119
imp 3886 3906
all 3907
imp 2868 3670
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3680 1250
imp 1243 3914
imp 3915 89
imp 3913 3916
imp 3917 89
imp 3918 89
imp 3637 3919
imp 3920 89
imp 3921 89
imp 2857 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 1999 3927
imp 3928 2890
imp 3929 89
imp 1232 3670
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 3916
imp 3936 89
imp 3937 89
imp 3708 3938
imp 3939 89
imp 3940 89
imp 1180 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 1999 3946
imp 3947 2063
imp 3948 89
imp 3949 119
imp 3930 3950
all 3951
all 3952
spec 3041 583 3047
spec 3953 142 3954
spec 3908 127 3955
spec 3864 1 3956
mp 3420 3957 3047
mp 3277 3958 3047
subst 3066 127 1 3959 3047
subst 317 17 5 3803 3960
intro 3961
intro 3962
gen 3963
gen 3964
mp 3281 3546 3965
intro 3966
mp 3284 3285 3967
intro 3968
mp 3223 3047 3969
intro 3970
mp 318 3155 3971
intro 3972
intro 3973
gen 3974
gen 3975
intro 3976
gen 3977
mp 3101 3153 3978
mp 278 3075 3979
mp 309 3980 3047
mp 219 3073 3981
mp 3046 3048 3982
intro 3983
dne 3984
intro 3985
intro 3986
gen 3987
gen 3988
intro 3989
mp 2062 3047 3047
intro 3991
intro 3992
mp 2913 3047 3993
intro 3994
dne 3995
mp 2061 3996 3047
subst 281 1 0 3997 3142
mp 2889 3047 3047
intro 3999
intro 4000
mp 2943 3047 4001
intro 4002
dne 4003
mp 2061 4004 3047
subst 2346 0 1 3998 4005
mp 119 3047 4006
intro 4007
imp 3308 2346
imp 3357 4009
imp 3251 1181
imp 2972 3254
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 3263
imp 4017 89
imp 4018 89
imp 4011 4019
imp 4020 89
imp 4021 89
imp 2958 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 3274 119
imp 4027 4028
all 4029
imp 2628 1308
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 1318 2638
imp 2537 4036
imp 4037 89
imp 4035 4038
imp 4039 89
imp 4040 89
imp 1679 4041
imp 4042 89
imp 4043 89
imp 2613 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 2789 1308
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 4038
imp 4055 89
imp 4056 89
imp 1276 4057
imp 4058 89
imp 4059 89
imp 2775 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 119
imp 4049 4066
all 4067
all 4068
spec 1991 17 3047
spec 4069 127 4070
spec 4030 5 4071
spec 4010 1 4072
mp 2942 3047 3047
intro 4074
intro 4075
mp 2943 3047 4076
intro 4077
dne 4078
mp 1999 4079 3047
mp 2941 4073 4080
mp 2912 3047 3047
intro 4082
intro 4083
mp 2913 3047 4084
intro 4085
dne 4086
mp 1999 4087 3047
mp 2911 4081 4088
mp 119 3047 4089
intro 4090
mp 2061 4008 4091
intro 4092
dne 4093
intro 4094
intro 4095
gen 4096
gen 4097
gen 4098
gen 4099
mp 3042 3990 4100
intro 4101
imp 2868 3254
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 3260 1250
imp 1243 4108
imp 4109 89
imp 4107 4110
imp 4111 89
imp 4112 89
imp 4011 4113
imp 4114 89
imp 4115 89
imp 2857 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 1999 4121
imp 4122 2890
imp 4123 89
imp 4124 2915
all 4125
all 4126
imp 287 4127
all 4128
imp 4129 338
imp 207 4130
spec 2924 5 3047
mp 309 4132 3047
spec 4131 1 4133
mp 207 4134 3047
mp 2920 4135 3047
intro 4136
mp 2921 3047 4137
imp 1706 3254
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 3260 1617
imp 1578 4144
imp 4145 89
imp 4143 4146
imp 4147 89
imp 4148 89
imp 4011 4149
imp 4150 89
imp 4151 89
imp 1678 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 2006 4157
imp 2008 308
imp 4159 89
imp 4158 4160
imp 4161 89
imp 2006 1986
imp 4163 2010
imp 4164 89
imp 4165 123
imp 4162 4166
all 4167
all 4168
imp 207 4169
imp 1318 4170
imp 1249 4171
spec 3027 1 3047
spec 3026 17 4173
spec 4172 5 4174
mp 334 4175 3047
mp 1244 4176 3047
mp 309 4177 3047
intro 4178
gen 4179
intro 4180
mp 3029 4138 4181
intro 4182
intro 4183
intro 4184
gen 4185
gen 4186
mp 3036 4102 4187
intro 4188
imp 2346 136
spec 125 5 3047
spec 4190 1 4191
mp 3015 3047 3047
intro 4193
intro 4194
mp 3017 3047 4195
intro 4196
dne 4197
mp 2990 4198 3047
subst 281 1 0 4199 3142
mp 2991 3047 3047
intro 4201
intro 4202
mp 2993 3047 4203
intro 4204
dne 4205
mp 2990 4206 3047
subst 2346 0 1 4200 4207
mp 119 4192 4208
mp 123 3047 4209
intro 4210
imp 2805 136
imp 1609 847
all 4213
all 4212
imp 4214 4215
imp 4215 4214
imp 4217 89
imp 4216 4218
imp 2972 278
all 4220
imp 3722 1234
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 1244 3686
imp 3679 4227
imp 4228 89
imp 4226 4229
imp 4230 89
imp 4231 89
imp 1182 4232
imp 4233 89
imp 4234 89
imp 3707 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 980
all 4241
imp 4221 4242
imp 4242 4221
imp 4244 89
imp 4243 4245
imp 4246 89
imp 207 4247
imp 1835 4248
imp 2789 278
all 4250
+ 1067 1
= 4252 51
imp 4253 89
all 4254
imp 4255 89
imp 4256 308
v n14
* 5 4258
s 4259
+ 4260 1
= 4261 589
imp 4262 89
all 4263
imp 4264 89
+ 594 4259
= 142 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4265 4271
imp 4272 89
imp 582 4273
imp 1186 4274
all 4275
all 4276
imp 4277 1221
imp 4278 89
imp 4279 89
imp 563 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 1234
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
= 270 1067
imp 4294 89
all 4295
imp 4296 89
* 1067 1
= 4298 5
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 1244 4303
imp 4297 4304
imp 4305 89
imp 4293 4306
imp 4307 89
imp 4308 89
imp 1182 4309
imp 4310 89
imp 4311 89
imp 4257 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 136
all 4318
imp 4251 4319
imp 4319 4251
imp 4321 89
imp 4320 4322
imp 4323 89
imp 207 4324
imp 2537 4325
all 4326
spec 1950 142 3047
spec 4327 5 4328
spec 4249 17 4329
mp 1578 3047 3047
intro 4331
intro 4332
mp 2956 3047 4333
intro 4334
dne 4335
mp 1578 4330 4336
mp 1244 4337 3047
mp 4216 3047 3047
intro 4339
intro 4340
mp 4219 4338 4341
intro 4342
dne 4343
= 1612 142
imp 4345 89
all 4346
imp 4347 89
= 70 862
imp 4349 89
all 4350
imp 4351 89
imp 1880 261
imp 4352 4353
spec 342 1 3047
spec 341 142 4355
spec 4354 127 4356
imp 2588 2755
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 2763
imp 4363 89
imp 4364 89
imp 2557 4365
imp 4366 89
imp 4367 89
imp 2556 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 2829 4373
imp 4374 2833
imp 4375 89
imp 3634 1792
imp 3368 3654
all 4378
all 4379
imp 4380 3388
imp 4381 89
imp 4382 89
imp 563 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 3254
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 3260 3686
imp 3679 4397
imp 4398 89
imp 4396 4399
imp 4400 89
imp 4401 89
imp 3364 4402
imp 4403 89
imp 4404 89
imp 4377 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 2548 4410
imp 3702 1275
imp 4412 89
imp 4411 4413
imp 4414 89
imp 2972 2439
imp 4415 4416
= 59 1067
imp 4418 89
all 4419
imp 4420 89
= 1 1034
imp 280 4422
imp 4421 4423
all 4424
imp 4425 89
imp 3679 4426
imp 4427 89
imp 4256 1181
imp 1526 4274
all 4430
all 4431
imp 4432 1695
imp 4433 89
imp 4434 89
imp 563 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 3190
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 3196 4303
imp 4297 4449
imp 4450 89
imp 4448 4451
imp 4452 89
imp 4453 89
imp 3228 4454
imp 4455 89
imp 4456 89
imp 4429 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4428 4462
imp 4428 89
imp 4464 308
imp 4465 89
imp 4463 4466
imp 4467 89
imp 1027 2574
all 4469
all 4470
imp 4471 1121
imp 4472 89
imp 4473 89
imp 563 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 2822
imp 4468 4483
all 4484
imp 1132 2541
imp 3186 4486
all 4487
all 4488
spec 2949 142 3047
spec 4489 583 4490
spec 4485 17 4491
spec 4417 1 4492
mp 4376 4493 3047
mp 1609 4494 3047
mp 726 4357 4495
mp 4348 4496 3047
intro 4497
gen 4498
mp 4214 4344 4499
spec 4212 1 4500
mp 3014 3047 3047
intro 4502
intro 4503
mp 3017 3047 4504
intro 4505
dne 4506
mp 2957 4507 3047
mp 3013 4501 4508
mp 123 3047 4509
intro 4510
mp 2990 4211 4511
intro 4512
dne 4513
intro 4514
intro 4515
gen 4516
gen 4517
intro 4518
intro 4519
intro 4520
gen 4521
gen 4522
gen 4523
mp 3028 4189 4524
intro 4525
imp 567 1117
all 4527
all 4528
imp 4529 1381
imp 4530 89
imp 4531 89
imp 563 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 567 1292
all 4541
all 4542
imp 4543 1381
imp 4544 89
imp 4545 89
imp 563 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 279
spec 1394 17 3047
spec 4555 1 4556
imp 861 1292
all 4558
all 4559
* 394 5
s 4561
= 435 4562
imp 4563 89
all 4564
imp 4565 89
* 1 4562
+ 4567 142
= 17 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 4566 4573
imp 4574 89
imp 4575 89
imp 4560 4576
imp 4577 89
imp 4578 89
imp 563 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
subst 4587 5 0 4005 3047
mp 4540 4557 4588
subst 281 1 51 4589 3142
spec 97 127 3047
subst 726 51 1 4590 4591
mp 847 3047 4592
intro 4593
= 70 583
imp 4595 89
all 4596
imp 4597 89
spec 4596 1 3047
imp 1652 2590
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 2550 1719
imp 1578 4605
imp 4606 89
imp 4604 4607
imp 4608 89
imp 4609 89
imp 2557 4610
imp 4611 89
imp 4612 89
imp 3341 4613
imp 4614 89
imp 2868 1870
imp 4615 4616
= 1707 869
imp 4618 89
imp 3399 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
= 1837 17
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 3260 4629
imp 1835 4630
imp 4631 89
imp 4624 4632
imp 4633 89
imp 4634 89
imp 3364 4635
imp 4636 89
imp 4637 89
imp 3363 4638
imp 4639 89
imp 1652 2754
imp 4640 4641
all 4642
= 1707 1034
imp 4644 89
imp 2628 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 3196 2601
imp 2537 4651
imp 4652 89
imp 4650 4653
imp 4654 89
imp 4655 89
imp 3228 4656
imp 4657 89
imp 4658 89
imp 2613 4659
imp 4660 89
imp 1869 3253
imp 4661 4662
all 4663
all 4664
imp 3668 1709
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
= 3681 17
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 1318 4675
imp 3679 4676
imp 4677 89
imp 4670 4678
imp 4679 89
imp 4680 89
imp 1679 4681
imp 4682 89
imp 4683 89
imp 3635 4684
imp 4685 89
imp 2789 1233
imp 4686 4687
all 4688
all 4689
all 4690
spec 1736 127 3047
spec 4691 142 4692
spec 4665 17 4693
spec 4643 1 4694
spec 4617 5 4695
mp 2938 4696 3047
mp 1455 4697 3047
mp 844 4599 4698
intro 4699
mp 4598 3047 4700
intro 4701
gen 4702
mp 2940 4080 4703
intro 4704
dne 4705
mp 847 3047 4706
intro 4707
mp 2061 4594 4708
intro 4709
dne 4710
intro 4711
intro 4712
gen 4713
gen 4714
gen 4715
gen 4716
mp 2950 4526 4717
intro 4718
imp 317 2924
all 4720
all 4721
= 7 6
imp 4723 89
all 4724
imp 4725 89
= 7 183
imp 4727 89
all 4728
imp 4729 89
imp 4730 2924
spec 4721 208 3047
spec 4731 1 4732
spec 107 208 3047
mp 4726 4733 4734
gen 4735
intro 4736
all 4731
imp 4721 4738
all 4739
= 7 0
imp 4741 89
all 4742
imp 4743 89
imp 4744 2924
all 4745
ind 4721
spec 196 1 3047
imp 112 201
imp 567 4749
all 3058
spec 140 208 3047
spec 4751 0 4752
spec 4750 1 4753
mp 4744 4754 3047
spec 112 1 3047
mp 112 4755 4756
mp 195 4748 4757
intro 4758
dne 4759
intro 4760
gen 4761
mp 4746 4747 4762
imp 287 511
imp 4764 89
imp 4765 89
all 4766
spec 547 5 3047
mp 419 4768 3047
= 70 127
imp 4770 89
all 4771
imp 2914 250
all 4773
imp 1306 2755
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 2550 1319
imp 1317 4780
imp 4781 89
imp 4779 4782
imp 4783 89
imp 4784 89
imp 3076 4785
imp 4786 89
imp 4787 89
imp 1274 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 521 4793
imp 4794 1337
imp 4795 89
imp 4796 250
all 4797
imp 4798 847
spec 1916 17 3047
spec 4799 5 4800
imp 1609 3254
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 4146
imp 4807 89
imp 4808 89
imp 3252 4809
imp 4810 89
imp 4811 89
imp 1920 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 2006 4817
imp 4818 2010
imp 4819 89
imp 4820 89
all 4821
imp 1306 3190
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 3196 1319
imp 1317 4828
imp 4829 89
imp 4827 4830
imp 4831 89
imp 4832 89
imp 3188 4833
imp 4834 89
imp 4835 89
imp 1274 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 521 4841
imp 4842 1337
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
spec 1343 142 3047
spec 4847 17 4848
spec 3125 1 3126
spec 3124 5 4850
imp 1869 3190
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 3236
imp 4857 89
imp 4858 89
imp 3188 4859
imp 4860 89
imp 4861 89
imp 1854 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
imp 2957 4867
imp 4868 3016
imp 4869 89
imp 4870 250
= 1245 862
imp 4872 89
all 4873
imp 4874 89
imp 1306 3163
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 3169 1319
imp 1317 4881
imp 4882 89
imp 4880 4883
imp 4884 89
imp 4885 89
imp 3468 4886
imp 4887 89
imp 4888 89
imp 1274 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 521 4894
imp 4895 1337
imp 4896 89
imp 4897 250
all 4898
imp 2822 4899
imp 3260 4900
imp 287 4901
spec 2080 583 3047
spec 4902 127 4903
mp 2006 4904 3047
mp 2550 4905 3047
mp 4875 4906 3047
spec 4871 1 4907
mp 4820 4908 3047
mp 250 4851 4909
imp 1706 2755
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 3297
imp 4916 89
imp 4917 89
imp 2753 4918
imp 4919 89
imp 4920 89
imp 1678 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 2006 4926
imp 4927 4160
imp 4928 89
imp 3277 123
imp 3250 4930
imp 2628 3163
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 3592
imp 4937 89
imp 4938 89
imp 3161 4939
imp 4940 89
imp 4941 89
imp 2613 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 2829 4947
imp 4948 2838
imp 4949 89
imp 3464 123
imp 4950 4951
all 4952
imp 3487 123
imp 3930 4954
all 4955
all 4956
imp 287 4957
spec 4958 127 3047
mp 2006 4959 3047
spec 4953 1 4960
spec 4931 5 4961
mp 4820 4962 3047
mp 4929 4963 3047
mp 219 4910 4964
mp 443 3047 4965
intro 4966
gen 4967
mp 4822 4849 4968
intro 4969
dne 4970
intro 4971
gen 4972
mp 4774 4801 4973
= 7 862
imp 4975 89
all 4976
imp 4977 89
imp 4978 2924
spec 4979 5 3047
= 7 2331
imp 4981 89
all 4982
imp 4983 89
spec 56 5 3047
= 25 17
imp 4986 89
all 4987
imp 4988 89
* 51 127
s 4990
+ 4991 1
= 4992 2237
imp 4993 89
all 4994
imp 4995 89
imp 136 4996
imp 843 4997
imp 1243 4998
* 51 17
s 5000
+ 5001 1
= 5002 2205
imp 5003 89
all 5004
imp 5005 89
imp 123 5006
imp 443 5007
imp 1578 5008
all 5009
= 5002 163
imp 5011 89
all 5012
imp 5013 89
imp 123 5014
imp 443 5015
imp 1317 5016
all 5017
all 5018
spec 455 51 3047
spec 5019 17 5020
spec 5010 5 5021
spec 4999 5 5022
mp 1317 3047 3047
intro 5024
intro 5025
mp 1998 3047 5026
intro 5027
dne 5028
mp 1317 5023 5029
= 0 5
imp 5031 89
imp 3109 250
imp 112 5033
spec 225 0 3047
spec 5034 5 5035
mp 3132 5036 3136
= 583 1
= 707 1
* 17 0
mul0 17
law 5041
= 707 330
refl 69
law 5044
subst 5043 5 0 3047 5045
subst 5039 5040 0 5042 5046
= 1 707
subst 5048 69 142 3047 5045
subst 5038 69 0 5047 5049
mp 1792 3047 5050
intro 5051
refl 0
law 5053
subst 206 0 5 3047 5054
mp 308 5052 5055
intro 5056
mp 5032 5037 5057
mp 443 5030 5058
spec 107 5 3047
mp 4989 5059 5060
subst 4984 549 5 4985 5061
subst 3056 69 142 3047 5062
mp 861 4980 5063
mp 309 5064 5052
spec 4131 1 5065
= 163 1
= 163 330
refl 70
law 5069
subst 5068 1 0 3047 5070
subst 5067 5040 0 5042 5071
= 1 163
subst 5073 70 127 3047 5070
subst 3862 70 0 5072 5074
mp 1275 3047 5075
intro 5076
mp 207 5066 5077
imp 1609 3190
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 3196 1617
imp 1578 5084
imp 5085 89
imp 5083 5086
imp 5087 89
imp 5088 89
imp 3188 5089
imp 5090 89
imp 5091 89
imp 1920 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 2006 5097
imp 5098 2010
imp 5099 89
imp 5100 89
all 5101
imp 4897 89
all 5103
imp 5104 89
spec 1343 583 3047
spec 5105 17 5106
imp 1869 3750
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 3756 1881
imp 1835 5113
imp 5114 89
imp 5112 5115
imp 5116 89
imp 5117 89
imp 3774 5118
imp 5119 89
imp 5120 89
imp 1854 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 2957 5126
imp 5127 3016
imp 5128 89
imp 5129 89
all 5130
= 1794 0
imp 5132 308
= 64 2558
imp 5134 89
imp 1306 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5132 89
imp 5141 1319
imp 1317 5142
imp 5143 89
imp 5140 5144
imp 5145 89
imp 5146 89
imp 5133 5147
imp 5148 89
imp 5149 89
imp 1274 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 521 5155
imp 5156 1337
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
spec 1343 1034 3047
spec 5161 127 5162
imp 2789 3750
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 3756 2638
imp 2537 5169
imp 5170 89
imp 5168 5171
imp 5172 89
imp 5173 89
imp 3774 5174
imp 5175 89
imp 5176 89
imp 2775 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 2829 5182
imp 5183 2843
imp 5184 89
imp 5185 89
all 5186
spec 5161 142 5162
= 1673 142
imp 5189 89
all 5190
imp 5191 89
+ 583 127
+ 5193 1
+ 142 127
= 5194 5195
imp 5196 89
all 5197
imp 5198 89
+ 862 5
+ 5200 1
= 5201 825
imp 5202 89
all 5203
imp 5204 89
= 1786 583
imp 5206 89
all 5207
imp 5208 89
imp 5205 5209
+ 869 5
+ 5211 1
= 5212 18
imp 5213 89
all 5214
imp 5215 89
= 2551 17
imp 5217 89
all 5218
imp 5219 89
imp 5216 5220
all 5221
spec 181 142 3047
spec 5222 127 5223
spec 5210 17 5224
+ 127 583
+ 5226 1
= 5227 5195
imp 5228 89
all 5229
imp 5230 89
= 5194 5226
imp 5232 89
all 5233
imp 5234 89
+ 1487 1
+ 142 862
= 5236 5237
imp 5238 89
all 5239
imp 5240 89
+ 5237 1
= 5242 5
imp 5243 89
all 5244
imp 5245 89
= 5236 5
imp 5247 89
all 5248
imp 5249 89
imp 5246 5250
imp 5241 5251
+ 869 583
+ 5253 1
= 5254 17
imp 5255 89
all 5256
imp 5257 89
= 5254 5
imp 5259 89
all 5260
imp 5261 89
imp 123 5262
imp 5258 5263
all 5264
+ 17 142
spec 140 148 3047
spec 5265 5266 5267
spec 5252 2650 5268
= 148 5266
= 5193 1
imp 5271 5250
spec 125 148 3047
spec 5272 5266 5273
+ 1 583
= 1673 5275
spec 15 142 3047
spec 5276 17 5277
mp 5270 5274 5278
mp 5235 5269 5279
+ 127 142
+ 5281 1
= 5282 5195
imp 5283 89
all 5284
imp 5285 89
= 5227 5281
imp 5287 89
all 5288
imp 5289 89
+ 142 583
= 5242 5291
imp 5292 89
all 5293
imp 5294 89
+ 5291 1
= 5296 5
imp 5297 89
all 5298
imp 5299 89
imp 5300 5246
imp 5295 5301
+ 583 869
+ 5303 1
= 5304 17
imp 5305 89
all 5306
imp 5307 89
= 5304 5
imp 5309 89
all 5310
imp 5311 89
imp 123 5312
imp 5308 5313
all 5314
+ 17 127
spec 140 5266 3047
spec 5315 5316 5317
spec 5302 2650 5318
imp 3187 1792
imp 3584 3190
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 3431
imp 5326 89
imp 5327 89
imp 5320 5328
imp 5329 89
imp 5330 89
imp 3569 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 2829 5336
imp 5337 3606
imp 5338 89
imp 3636 1275
imp 2588 3670
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 3680 2638
imp 2537 5346
imp 5347 89
imp 5345 5348
imp 5349 89
imp 5350 89
imp 5340 5351
imp 5352 89
imp 5353 89
imp 2556 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 2829 5359
imp 5360 2833
imp 5361 89
* 1067 869
= 5363 0
imp 5364 308
* 1579 1034
= 64 5366
imp 5367 89
imp 2789 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5364 89
imp 5374 2638
imp 2537 5375
imp 5376 89
imp 5373 5377
imp 5378 89
imp 5379 89
imp 5365 5380
imp 5381 89
imp 5382 89
imp 2775 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 2829 5388
imp 5389 2843
imp 5390 89
= 5366 0
imp 5392 1181
* 1794 1067
= 64 5394
imp 5395 89
imp 3668 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5392 89
imp 5402 3686
imp 3679 5403
imp 5404 89
imp 5401 5405
imp 5406 89
imp 5407 89
imp 5393 5408
imp 5409 89
imp 5410 89
imp 3635 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 2548 5416
imp 5417 3704
imp 5418 89
imp 3747 1792
imp 4391 3750
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 3756 3686
imp 3679 5426
imp 5427 89
imp 5425 5428
imp 5429 89
imp 5430 89
imp 5420 5431
imp 5432 89
imp 5433 89
imp 4377 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 2548 5439
imp 5440 4413
imp 5441 89
= 5 128
imp 3905 5443
imp 5442 5444
imp 5419 5445
imp 4256 1275
= 5394 0
imp 5448 1275
imp 1621 4274
all 5450
all 5451
imp 5452 1641
imp 5453 89
imp 5454 89
imp 563 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
* 2558 1579
= 64 5464
imp 5465 89
imp 5463 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5448 89
imp 5472 4303
imp 4297 5473
imp 5474 89
imp 5471 5475
imp 5476 89
imp 5477 89
imp 5449 5478
imp 5479 89
imp 5480 89
imp 5447 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 4428 5486
imp 4464 1181
imp 5488 89
imp 5487 5489
imp 5490 89
imp 5132 1181
imp 4443 5135
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5141 4303
imp 4297 5498
imp 5499 89
imp 5497 5500
imp 5501 89
imp 5502 89
imp 5492 5503
imp 5504 89
imp 5505 89
imp 4429 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 4428 5511
imp 5512 4466
imp 5513 89
imp 4288 3670
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 3680 4303
imp 4297 5520
imp 5521 89
imp 5519 5522
imp 5523 89
imp 5524 89
imp 3708 5525
imp 5526 89
imp 5527 89
imp 4257 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 4428 5533
imp 4464 206
imp 5535 89
imp 5534 5536
imp 5537 89
imp 5538 2806
imp 5514 5539
imp 5491 5540
all 5541
= 59 1579
imp 5543 89
all 5544
imp 5545 89
= 1 1067
imp 280 5547
imp 5546 5548
all 5549
imp 5550 89
imp 4297 5551
imp 5552 89
+ 1579 1
= 5554 51
imp 5555 89
all 5556
imp 5557 89
imp 5558 1275
= 5464 0
imp 5560 1275
v n15
* 5 5562
s 5563
+ 5564 1
= 5565 589
imp 5566 89
all 5567
imp 5568 89
+ 594 5563
= 142 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5569 5575
imp 5576 89
imp 582 5577
imp 1621 5578
all 5579
all 5580
imp 5581 1641
imp 5582 89
imp 5583 89
imp 563 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
* 3638 1794
= 64 5593
imp 5594 89
imp 5592 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
= 270 1579
imp 5601 89
all 5602
imp 5603 89
imp 5560 89
* 1579 1
= 5606 5
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 5605 5611
imp 5604 5612
imp 5613 89
imp 5600 5614
imp 5615 89
imp 5616 89
imp 5561 5617
imp 5618 89
imp 5619 89
imp 5559 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5553 5625
imp 5553 89
imp 5627 1181
imp 5628 89
imp 5626 5629
imp 5630 89
imp 5558 1181
= 2558 0
imp 5633 1181
imp 1526 5578
all 5635
all 5636
imp 5637 1695
imp 5638 89
imp 5639 89
imp 563 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
= 64 3638
imp 5649 89
imp 5648 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5633 89
imp 5656 5611
imp 5604 5657
imp 5658 89
imp 5655 5659
imp 5660 89
imp 5661 89
imp 5634 5662
imp 5663 89
imp 5664 89
imp 5632 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5553 5670
imp 5627 308
imp 5672 89
imp 5671 5673
imp 5674 89
imp 5558 308
imp 1186 5578
all 5677
all 5678
imp 5679 1221
imp 5680 89
imp 5681 89
imp 563 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 3750
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 3756 5611
imp 5604 5696
imp 5697 89
imp 5695 5698
imp 5699 89
imp 5700 89
imp 3774 5701
imp 5702 89
imp 5703 89
imp 5676 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5553 5709
imp 5627 206
imp 5711 89
imp 5710 5712
imp 5713 89
imp 5714 2806
imp 5675 5715
imp 5631 5716
all 5717
all 5718
= 59 1794
imp 5720 89
all 5721
imp 5722 89
= 1 1579
imp 280 5724
imp 5723 5725
all 5726
imp 5727 89
imp 5604 5728
imp 5729 89
+ 1794 1
= 5731 51
imp 5732 89
all 5733
imp 5734 89
imp 5735 1275
* 3638 142
= 5737 0
imp 5738 1275
v n16
* 5 5740
s 5741
+ 5742 1
= 5743 589
imp 5744 89
all 5745
imp 5746 89
+ 594 5741
= 142 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5747 5753
imp 5754 89
imp 582 5755
imp 1621 5756
all 5757
all 5758
imp 5759 1641
imp 5760 89
imp 5761 89
imp 563 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
* 4258 583
= 64 5771
imp 5772 89
imp 5770 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
= 270 1794
imp 5779 89
all 5780
imp 5781 89
imp 5738 89
* 1794 1
= 5784 5
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5783 5789
imp 5782 5790
imp 5791 89
imp 5778 5792
imp 5793 89
imp 5794 89
imp 5739 5795
imp 5796 89
imp 5797 89
imp 5736 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5730 5803
imp 5730 89
imp 5805 1181
imp 5806 89
imp 5804 5807
imp 5808 89
imp 5735 1181
= 3638 0
imp 5811 1181
imp 1526 5756
all 5813
all 5814
imp 5815 1695
imp 5816 89
imp 5817 89
imp 563 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
= 64 4258
imp 5827 89
imp 5826 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5811 89
imp 5834 5789
imp 5782 5835
imp 5836 89
imp 5833 5837
imp 5838 89
imp 5839 89
imp 5812 5840
imp 5841 89
imp 5842 89
imp 5810 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5730 5848
imp 5805 308
imp 5850 89
imp 5849 5851
imp 5852 89
imp 5735 308
imp 1186 5756
all 5855
all 5856
imp 5857 1221
imp 5858 89
imp 5859 89
imp 563 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 1871
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 1836 5789
imp 5782 5874
imp 5875 89
imp 5873 5876
imp 5877 89
imp 5878 89
imp 1855 5879
imp 5880 89
imp 5881 89
imp 5854 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5730 5887
imp 5805 206
imp 5889 89
imp 5888 5890
imp 5891 89
imp 5892 2806
imp 5853 5893
imp 5809 5894
all 5895
all 5896
all 5897
imp 207 5898
imp 3680 5899
= 59 2558
imp 5901 89
all 5902
imp 5903 89
= 1 1794
imp 280 5905
imp 5904 5906
all 5907
imp 5908 89
imp 5782 5909
imp 5910 89
+ 2558 1
= 5912 51
imp 5913 89
all 5914
imp 5915 89
imp 5916 1275
v n17
* 5 5918
s 5919
+ 5920 1
= 5921 589
imp 5922 89
all 5923
imp 5924 89
+ 594 5919
= 142 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5925 5931
imp 5932 89
imp 582 5933
imp 1621 5934
all 5935
all 5936
imp 5937 1641
imp 5938 89
imp 5939 89
imp 563 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5948 2733
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
= 270 2558
imp 5954 89
all 5955
imp 5956 89
* 2558 1
= 5958 5
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 2702 5963
imp 5957 5964
imp 5965 89
imp 5953 5966
imp 5967 89
imp 5968 89
imp 2731 5969
imp 5970 89
imp 5971 89
imp 5917 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5911 5977
imp 5911 89
imp 5979 1181
imp 5980 89
imp 5978 5981
imp 5982 89
imp 5916 1181
imp 1526 5934
all 5985
all 5986
imp 5987 1695
imp 5988 89
imp 5989 89
imp 563 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 2755
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 2550 5963
imp 5957 6004
imp 6005 89
imp 6003 6006
imp 6007 89
imp 6008 89
imp 2753 6009
imp 6010 89
imp 6011 89
imp 5984 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 5911 6017
imp 5979 308
imp 6019 89
imp 6018 6020
imp 6021 89
imp 5916 308
imp 1186 5934
all 6024
all 6025
imp 6026 1221
imp 6027 89
imp 6028 89
imp 563 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 1871
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 1836 5963
imp 5957 6043
imp 6044 89
imp 6042 6045
imp 6046 89
imp 6047 89
imp 1855 6048
imp 6049 89
imp 6050 89
imp 6023 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 5911 6056
imp 5979 206
imp 6058 89
imp 6057 6059
imp 6060 89
imp 6061 2806
imp 6022 6062
imp 5983 6063
all 6064
all 6065
all 6066
imp 207 6067
imp 309 6068
all 6069
spec 2855 583 3047
spec 6070 1034 6071
spec 5900 862 6072
= 0 1034
= 246 1067
imp 6075 89
all 6076
imp 6077 89
spec 3110 1034 3111
= 246 269
imp 6080 89
all 6081
imp 6082 89
imp 274 250
imp 6083 6084
spec 3125 269 3126
spec 6085 1034 6086
spec 117 51 3047
mp 6083 6087 6088
mp 4297 3047 3047
intro 6090
intro 6091
mp 5552 3047 6092
intro 6093
dne 6094
mp 4297 6089 6095
mp 6078 6079 6096
refl 1034
law 6098
subst 5547 1034 0 3047 6099
mp 6074 6097 6100
intro 6101
mp 3169 6073 6102
= 1579 1
* 1034 862
= 5363 1
* 1034 0
mul0 1034
law 6108
= 5363 4298
refl 6105
law 6111
subst 6110 862 0 3047 6112
subst 6106 6107 0 6109 6113
= 1 5363
subst 6115 6105 1067 3047 6112
subst 6104 6105 0 6114 6116
mp 3636 3047 6117
intro 6118
mp 3260 6103 6119
spec 5719 1 6120
spec 5542 17 6121
spec 5446 127 6122
imp 308 1181
= 64 17
imp 6125 89
imp 3668 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 309 3686
imp 3679 6132
imp 6133 89
imp 6131 6134
imp 6135 89
imp 6136 89
imp 6124 6137
imp 6138 89
imp 6139 89
imp 3635 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 2548 6145
imp 6146 3704
imp 6147 89
subst 6148 1067 6105 6116 3047
mp 5391 6123 6149
mp 5362 6150 3047
mp 5339 6151 3047
imp 3160 2549
imp 3840 3163
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 3592
imp 6159 89
imp 6160 89
imp 6153 6161
imp 6162 89
imp 6163 89
imp 3804 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 2829 6169
imp 6170 3859
imp 6171 89
* 1067 1034
= 6173 0
imp 6174 1181
* 1579 1067
= 64 6176
imp 6177 89
imp 2628 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6174 89
imp 6184 2638
imp 2537 6185
imp 6186 89
imp 6183 6187
imp 6188 89
imp 6189 89
imp 6175 6190
imp 6191 89
imp 6192 89
imp 2613 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 2829 6198
imp 6199 2838
imp 6200 89
imp 3634 1275
= 6176 0
imp 6203 1275
imp 1621 3654
all 6205
all 6206
imp 6207 1641
imp 6208 89
imp 6209 89
imp 563 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
* 1794 1579
= 64 6219
imp 6220 89
imp 6218 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6203 89
imp 6227 3686
imp 3679 6228
imp 6229 89
imp 6226 6230
imp 6231 89
imp 6232 89
imp 6204 6233
imp 6234 89
imp 6235 89
imp 6202 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 2548 6241
imp 3702 1181
imp 6243 89
imp 6242 6244
imp 6245 89
= 17 128
imp 3743 6247
imp 5442 6248
imp 6246 6249
imp 4256 1792
= 6219 0
imp 6252 1792
imp 3368 4274
all 6254
all 6255
imp 6256 3388
imp 6257 89
imp 6258 89
imp 563 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
* 2558 1794
= 64 6268
imp 6269 89
imp 6267 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6252 89
imp 6276 4303
imp 4297 6277
imp 6278 89
imp 6275 6279
imp 6280 89
imp 6281 89
imp 6253 6282
imp 6283 89
imp 6284 89
imp 6251 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 4428 6290
imp 4464 1275
imp 6292 89
imp 6291 6293
imp 6294 89
imp 4288 3750
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 3756 4303
imp 4297 6301
imp 6302 89
imp 6300 6303
imp 6304 89
imp 6305 89
imp 3774 6306
imp 6307 89
imp 6308 89
imp 4257 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 4428 6314
imp 6315 5536
imp 6316 89
= 127 8
imp 6317 6318
imp 5514 6319
imp 6295 6320
all 6321
= 6268 0
imp 6323 1275
* 3638 2558
= 64 6325
imp 6326 89
imp 5592 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6323 89
imp 6333 5611
imp 5604 6334
imp 6335 89
imp 6332 6336
imp 6337 89
imp 6338 89
imp 6324 6339
imp 6340 89
imp 6341 89
imp 5559 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 5553 6347
imp 6348 5629
imp 6349 89
imp 5690 5135
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 5141 5611
imp 5604 6356
imp 6357 89
imp 6355 6358
imp 6359 89
imp 6360 89
imp 5133 6361
imp 6362 89
imp 6363 89
imp 5676 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 5553 6369
imp 6370 5712
imp 6371 89
imp 6372 2806
imp 5675 6373
imp 6350 6374
all 6375
all 6376
spec 5900 869 6072
mp 3169 6378 6102
= 1794 1
* 1034 869
= 6173 1
= 6173 4298
refl 6381
law 6384
subst 6383 869 0 3047 6385
subst 6382 6107 0 6109 6386
= 1 6173
subst 6388 6381 1579 3047 6385
subst 6380 6381 0 6387 6389
mp 3747 3047 6390
intro 6391
mp 3196 6379 6392
spec 6377 5 6393
spec 6322 17 6394
spec 6250 142 6395
imp 308 1275
imp 6218 6126
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 6134
imp 6403 89
imp 6404 89
imp 6397 6405
imp 6406 89
imp 6407 89
imp 6202 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 2548 6413
imp 6414 6244
imp 6415 89
subst 6416 1579 6381 6389 3047
mp 6201 6396 6417
mp 5362 6418 3047
mp 6172 6419 3047
imp 2628 5135
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 5141 2638
imp 2537 6426
imp 6427 89
imp 6425 6428
imp 6429 89
imp 6430 89
imp 5492 6431
imp 6432 89
imp 6433 89
imp 2613 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 2829 6439
imp 6440 2838
imp 6441 89
imp 5633 1275
imp 6218 5650
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 5656 3686
imp 3679 6449
imp 6450 89
imp 6448 6451
imp 6452 89
imp 6453 89
imp 6443 6454
imp 6455 89
imp 6456 89
imp 6202 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 2548 6462
imp 6463 6244
imp 6464 89
imp 3722 5135
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 5141 3686
imp 3679 6471
imp 6472 89
imp 6470 6473
imp 6474 89
imp 6475 89
imp 5133 6476
imp 6477 89
imp 6478 89
imp 3707 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 2548 6484
imp 6485 3741
imp 6486 89
imp 6487 136
imp 6465 6488
imp 4443 5828
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 5834 4303
imp 4297 6495
imp 6496 89
imp 6494 6497
imp 6498 89
imp 6499 89
imp 5812 6500
imp 6501 89
imp 6502 89
imp 4429 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 4428 6508
imp 6509 4466
imp 6510 89
imp 5633 308
imp 4288 5650
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 5656 4303
imp 4297 6518
imp 6519 89
imp 6517 6520
imp 6521 89
imp 6522 89
imp 6512 6523
imp 6524 89
imp 6525 89
imp 4257 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 4428 6531
imp 6532 5536
imp 6533 89
imp 6534 123
imp 6511 6535
all 6536
= 4258 0
imp 6538 1181
= 64 5562
imp 6540 89
imp 2868 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6538 89
imp 6547 1250
imp 1243 6548
imp 6549 89
imp 6546 6550
imp 6551 89
imp 6552 89
imp 6539 6553
imp 6554 89
imp 6555 89
imp 2857 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 1999 6561
imp 6562 2890
imp 6563 89
imp 5811 308
imp 1232 5828
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 5834 1250
imp 1243 6571
imp 6572 89
imp 6570 6573
imp 6574 89
imp 6575 89
imp 6565 6576
imp 6577 89
imp 6578 89
imp 1180 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 1999 6584
imp 6585 2063
imp 6586 89
imp 6587 123
imp 6564 6588
all 6589
all 6590
imp 287 6591
spec 6592 583 3047
mp 2829 6593 3047
spec 6537 5 6594
spec 6489 1 6595
mp 6442 6596 3047
mp 5185 6597 3047
subst 219 5 5266 6420 6598
subst 5246 1 5316 6152 6599
mp 5290 5319 6600
= 5316 2650
= 5281 1
imp 6603 5300
spec 125 5316 3047
spec 6604 2650 6605
= 1 5195
+ 1 142
= 143 6608
spec 15 127 3047
spec 6609 17 6610
refl 2650
law 6612
subst 6607 2650 5316 6611 6613
mp 6602 6606 6614
mp 5286 6601 6615
mp 5231 5280 6616
mp 5199 5225 6617
mp 5192 3047 6618
intro 6619
gen 6620
mp 5187 5188 6621
intro 6622
dne 6623
mp 147 3047 6624
intro 6625
gen 6626
mp 5131 5163 6627
intro 6628
dne 6629
mp 132 3047 6630
intro 6631
gen 6632
mp 5102 5107 6633
intro 6634
dne 6635
intro 6636
intro 6637
gen 6638
gen 6639
intro 6640
gen 6641
mp 2920 5078 6642
= 1837 583
imp 6644 89
all 6645
imp 6646 89
spec 6645 1 3047
* 862 5
= 6649 1
* 2331 5
= 6651 1
* 127 70
* 142 163
= 6654 1
= 6654 1245
refl 6653
law 6657
subst 6656 70 5 3047 6658
subst 6655 163 142 3047 6659
* 1 2459
= 1 6654
* 127 1707
* 5 127
* 142 6664
= 6665 1
* 1 707
* 5 2331
= 6668 59
* 1 142
= 1245 6670
spec 66 127 3047
spec 6671 17 6672
refl 6667
law 6674
subst 6669 707 2459 6673 6675
* 1420 17
* 5 142
* 6678 1
* 5 1245
= 6679 6680
spec 86 1 3047
spec 85 127 6682
spec 6681 17 6683
* 330 17
* 2237 127
= 6686 1420
spec 6671 1 6672
refl 6685
law 6689
subst 6687 330 1420 6688 6690
= 1 6686
* 2237 1
* 142 59
= 6693 6694
* 2205 1
* 583 59
= 6696 6697
all 6698
spec 86 127 3047
spec 6699 1 6700
spec 6695 17 6701
subst 6692 6685 6663 6702 6690
subst 6666 6685 6677 6691 6703
subst 6666 6677 6667 6684 6704
subst 6666 6667 6661 6676 6705
= 330 1420
spec 66 17 3047
spec 6707 1 6708
subst 6656 70 1707 6709 6658
subst 6655 6663 6661 6706 6710
subst 6662 6653 6661 6711 6658
* 2459 1
* 127 142
* 6714 5
= 6715 1
* 17 1420
* 127 6678
= 6718 1
* 1707 127
* 6664 1
* 5 330
= 6721 6722
spec 85 17 6682
spec 6723 127 6724
* 70 127
* 163 142
= 6727 6670
refl 6726
law 6729
subst 6728 70 1707 6709 6730
= 1 6727
* 163 1
* 127 59
= 6733 6734
all 6695
spec 86 17 3047
spec 6736 1 6737
spec 6735 127 6738
subst 6732 6726 6717 6739 6730
subst 6719 6726 6720 6731 6740
subst 6719 6720 6661 6725 6741
* 17 330
* 127 2237
= 6744 330
refl 6743
law 6746
subst 6745 330 1420 6688 6747
* 6714 1
* 127 1245
= 6749 6750
spec 6736 127 6737
spec 6751 1 6752
subst 6716 6743 6717 6748 6753
subst 6716 6717 6661 6742 6754
= 6651 64
refl 1565
law 6757
subst 6756 707 2459 6673 6758
subst 6652 6713 6661 6755 6759
subst 6652 6661 6653 6712 6760
subst 6652 6653 142 6660 6761
= 6649 64
= 1 2331
refl 707
law 6765
subst 6764 707 583 3047 6766
refl 1612
law 6768
subst 6763 583 707 6767 6769
subst 6650 1565 142 6762 6770
mp 4345 6648 6771
intro 6772
mp 6647 3047 6773
intro 6774
gen 6775
mp 260 6643 6776
intro 6777
dne 6778
mp 4348 3047 6779
intro 6780
gen 6781
mp 4772 4974 6782
intro 6783
dne 6784
mp 2263 3047 6785
intro 6786
gen 6787
mp 509 3047 6788
intro 6789
dne 6790
intro 6791
mp 510 3047 3047
intro 6793
intro 6794
mp 4764 3047 6795
intro 6796
dne 6797
mp 510 6792 6798
intro 6799
mp 287 3047 3047
intro 6801
intro 6802
mp 4764 3047 6803
intro 6804
dne 6805
mp 287 6800 6806
intro 6807
mp 4765 6808 3047
mp 334 3047 6809
intro 6810
gen 6811
mp 4767 4769 6812
intro 6813
dne 6814
mp 261 3047 6815
intro 6816
refl 5
law 6818
subst 515 5 51 3047 6819
spec 97 1 3047
subst 278 51 5 6820 6821
mp 261 3047 6822
intro 6823
mp 419 6817 6824
intro 6825
dne 6826
intro 6827
intro 6828
gen 6829
intro 6830
intro 6831
imp 2299 2924
spec 6833 1 3047
imp 136 201
imp 1084 6835
spec 4751 5 4752
spec 6836 17 6837
mp 317 6838 3047
= 480 6
imp 6840 89
all 6841
imp 6842 89
imp 6843 136
spec 267 5 3047
spec 6844 17 6845
mp 931 6846 3047
mp 733 6839 6847
mp 773 6834 6848
intro 6849
gen 6850
mp 4721 6832 6851
intro 6852
gen 6853
intro 6854
gen 6855
mp 4740 4763 6856
mp 4722 4737 6857
mp 2925 4719 6858
intro 6859
= 1 18
= 13 0
mp 2837 3047 3047
intro 6863
intro 6864
mp 2839 3047 6865
intro 6866
dne 6867
mp 2831 6868 3047
subst 515 5 0 6869 6819
= 2 0
mp 2842 3047 3047
intro 6872
intro 6873
mp 2844 3047 6874
intro 6875
dne 6876
mp 2831 6877 3047
subst 281 1 0 6878 3142
add0 0
law 6880
subst 6871 0 1 6879 6881
subst 6862 0 5 6870 6882
refl 8
law 6884
subst 6861 8 0 6883 6885
mp 2832 3047 3047
intro 6887
intro 6888
mp 2834 3047 6889
intro 6890
dne 6891
mp 2831 6892 3047
subst 3421 0 8 6886 6893
mp 2806 3047 6894
intro 6895
= 2694 0
imp 6897 1792
* 869 862
= 64 6899
imp 6900 89
imp 4391 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6897 89
imp 6907 3686
imp 3679 6908
imp 6909 89
imp 6906 6910
imp 6911 89
imp 6912 89
imp 6898 6913
imp 6914 89
imp 6915 89
imp 4377 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 3251 1275
imp 6218 3254
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 6927 4399
imp 6928 89
imp 6929 89
imp 6922 6930
imp 6931 89
imp 6932 89
imp 6202 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 3722 2755
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 2550 3686
imp 3679 6944
imp 6945 89
imp 6943 6946
imp 6947 89
imp 6948 89
imp 3076 6949
imp 6950 89
imp 6951 89
imp 3707 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
= 127 25
imp 6957 6958
imp 6938 6959
imp 6921 6960
imp 4256 2549
= 6899 0
imp 6963 2549
imp 3809 4274
all 6965
all 6966
imp 6967 3829
imp 6968 89
imp 6969 89
imp 563 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
= 64 6381
imp 6979 89
imp 6978 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6963 89
imp 6986 4303
imp 4297 6987
imp 6988 89
imp 6985 6989
imp 6990 89
imp 6991 89
imp 6964 6992
imp 6993 89
imp 6994 89
imp 6962 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 4288 3254
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 3260 4303
imp 4297 7006
imp 7007 89
imp 7005 7008
imp 7009 89
imp 7010 89
imp 3252 7011
imp 7012 89
imp 7013 89
imp 4257 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
= 142 8
imp 7019 7020
imp 4462 7021
imp 7000 7022
all 7023
= 6381 0
imp 7025 1275
= 64 6173
imp 7027 89
imp 5592 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 7025 89
imp 7034 5611
imp 5604 7035
imp 7036 89
imp 7033 7037
imp 7038 89
imp 7039 89
imp 7026 7040
imp 7041 89
imp 7042 89
imp 5559 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 5648 3163
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 3169 5611
imp 5604 7054
imp 7055 89
imp 7053 7056
imp 7057 89
imp 7058 89
imp 3161 7059
imp 7060 89
imp 7061 89
imp 5632 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 5690 3190
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 3196 5611
imp 5604 7073
imp 7074 89
imp 7072 7075
imp 7076 89
imp 7077 89
imp 3188 7078
imp 7079 89
imp 7080 89
imp 5676 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 2806
imp 7067 7087
imp 7048 7088
all 7089
all 7090
* 1067 142
= 7092 0
imp 7093 1275
* 1579 583
= 64 7095
imp 7096 89
imp 5770 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7093 89
imp 7103 5789
imp 5782 7104
imp 7105 89
imp 7102 7106
imp 7107 89
imp 7108 89
imp 7094 7109
imp 7110 89
imp 7111 89
imp 5736 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 5826 3670
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 3680 5789
imp 5782 7123
imp 7124 89
imp 7122 7125
imp 7126 89
imp 7127 89
imp 3637 7128
imp 7129 89
imp 7130 89
imp 5810 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
imp 5887 2806
imp 7136 7137
imp 7117 7138
all 7139
all 7140
all 7141
imp 207 7142
imp 2550 7143
imp 2548 7144
imp 6056 2806
imp 6017 7146
imp 5977 7147
all 7148
all 7149
all 7150
imp 207 7151
imp 309 7152
imp 4428 7153
all 7154
spec 2817 583 3047
spec 7155 142 7156
spec 7145 127 7157
mp 2829 7158 3047
mp 1836 7159 3047
mp 1318 7160 3047
spec 7091 17 7161
spec 7024 5 7162
spec 6961 1 7163
mp 2830 3047 3047
intro 7165
intro 7166
mp 2834 3047 7167
intro 7168
dne 7169
mp 2829 7170 3047
mp 2752 7164 7171
mp 2836 3047 3047
intro 7173
intro 7174
mp 2839 3047 7175
intro 7176
dne 7177
mp 2829 7178 3047
mp 2774 7172 7179
mp 2841 3047 3047
intro 7181
intro 7182
mp 2844 3047 7183
intro 7184
dne 7185
mp 2829 7186 3047
mp 2805 7180 7187
mp 2806 3047 7188
intro 7189
mp 2831 6896 7190
intro 7191
dne 7192
intro 7193
intro 7194
intro 7195
gen 7196
gen 7197
gen 7198
intro 7199
intro 7200
gen 7201
gen 7202
gen 7203
mp 2856 6860 7204
intro 7205
= 127 18
imp 3668 2755
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 6946
imp 7213 89
imp 7214 89
imp 2753 7215
imp 7216 89
imp 7217 89
imp 3635 7218
imp 7219 89
imp 7220 89
all 7221
= 142 2650
imp 7025 308
imp 5690 7028
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 7037
imp 7230 89
imp 7231 89
imp 7224 7232
imp 7233 89
imp 7234 89
imp 5676 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 6607
imp 3634 2651
imp 6897 2651
imp 2660 3654
all 7244
all 7245
imp 7246 2681
imp 7247 89
imp 7248 89
imp 563 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
= 2693 6899
imp 7258 89
imp 7257 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
= 3681 69
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 6907 7269
imp 3679 7270
imp 7271 89
imp 7264 7272
imp 7273 89
imp 7274 89
imp 7243 7275
imp 7276 89
imp 7277 89
imp 7242 7278
imp 7279 89
= 5195 0
imp 4256 7281
imp 6963 7281
+ 1579 1067
= 184 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 4274
all 7289
all 7290
+ 1034 869
s 7292
* 7293 5
s 7294
= 480 7295
imp 7296 89
all 7297
imp 7298 89
* 1 7295
+ 7300 127
= 17 7301
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 7299 7306
imp 7307 89
imp 7308 89
imp 7291 7309
imp 7310 89
imp 7311 89
imp 563 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 6980
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 6989
imp 7326 89
imp 7327 89
imp 7283 7328
imp 7329 89
imp 7330 89
imp 7282 7331
imp 7332 89
imp 6174 308
imp 5868 6178
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 6184 5789
imp 5782 7340
imp 7341 89
imp 7339 7342
imp 7343 89
imp 7344 89
imp 7334 7345
imp 7346 89
imp 7347 89
imp 5854 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
+ 583 142
= 1 7354
imp 7353 7355
all 7356
imp 7333 7357
imp 6203 308
imp 6037 6221
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 6227 5963
imp 5957 7365
imp 7366 89
imp 7364 7367
imp 7368 89
imp 7369 89
imp 7359 7370
imp 7371 89
imp 7372 89
imp 6023 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 515
all 7379
imp 7237 7380
all 7381
imp 5868 1234
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 1244 5789
imp 5782 7388
imp 7389 89
imp 7387 7390
imp 7391 89
imp 7392 89
imp 1182 7393
imp 7394 89
imp 7395 89
imp 5854 7396
imp 7397 89
+ 3638 1
= 7399 51
imp 7400 89
all 7401
imp 7402 89
imp 7403 308
v n18
* 5 7405
s 7406
+ 7407 1
= 7408 589
imp 7409 89
all 7410
imp 7411 89
+ 594 7406
= 142 7413
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 7412 7418
imp 7419 89
imp 582 7420
imp 1186 7421
all 7422
all 7423
imp 7424 1221
imp 7425 89
imp 7426 89
imp 563 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7435 1871
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
= 270 3638
imp 7441 89
all 7442
imp 7443 89
* 3638 1
= 7445 5
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 1836 7450
imp 7444 7451
imp 7452 89
imp 7440 7453
imp 7454 89
imp 7455 89
imp 1855 7456
imp 7457 89
imp 7458 89
imp 7404 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 515
all 7465
imp 7398 7466
all 7467
all 7468
spec 2090 869 3047
spec 7469 2694 7470
spec 7382 2650 7471
spec 7358 59 7472
imp 6218 4619
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 3260 4675
imp 3679 7479
imp 7480 89
imp 7478 7481
imp 7482 89
imp 7483 89
imp 6922 7484
imp 7485 89
imp 7486 89
imp 6202 7487
imp 7488 89
= 1420 1034
imp 7490 89
imp 6267 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
= 4298 127
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 3196 7501
imp 4297 7502
imp 7503 89
imp 7496 7504
imp 7505 89
imp 7506 89
imp 5320 7507
imp 7508 89
imp 7509 89
imp 6251 7510
imp 7511 89
imp 5463 3254
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 7008
imp 7518 89
imp 7519 89
imp 6922 7520
imp 7521 89
imp 7522 89
imp 5447 7523
imp 7524 89
* 1 163
= 7526 6381
imp 7527 89
imp 7320 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
= 4298 163
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 6986 7538
imp 4297 7539
imp 7540 89
imp 7533 7541
imp 7542 89
imp 7543 89
imp 7283 7544
imp 7545 89
imp 7546 89
imp 7282 7547
imp 7548 89
imp 7525 7549
imp 7512 7550
imp 3260 7551
imp 3196 7552
imp 5553 7553
imp 5558 2549
imp 3809 5578
all 7556
all 7557
imp 7558 3829
imp 7559 89
imp 7560 89
imp 563 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
= 1707 1067
imp 7570 89
imp 7569 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
= 5606 17
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 3169 7581
imp 5604 7582
imp 7583 89
imp 7576 7584
imp 7585 89
imp 7586 89
imp 6153 7587
imp 7588 89
imp 7589 89
imp 7555 7590
imp 7591 89
imp 5558 1792
imp 3368 5578
all 7594
all 7595
imp 7596 3388
imp 7597 89
imp 7598 89
imp 563 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 3190
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7612 7075
imp 7613 89
imp 7614 89
imp 5320 7615
imp 7616 89
imp 7617 89
imp 7593 7618
imp 7619 89
= 7354 0
imp 5558 7621
imp 7025 7621
+ 1794 1579
= 184 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 5578
all 7629
all 7630
s 2656
* 7632 5
s 7633
= 480 7634
imp 7635 89
all 7636
imp 7637 89
* 1 7634
+ 7639 127
= 17 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7638 7645
imp 7646 89
imp 7647 89
imp 7631 7648
imp 7649 89
imp 7650 89
imp 563 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
= 2693 6173
imp 7660 89
imp 7659 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
= 5606 69
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7034 7671
imp 5604 7672
imp 7673 89
imp 7666 7674
imp 7675 89
imp 7676 89
imp 7623 7677
imp 7678 89
imp 7679 89
imp 7622 7680
imp 7681 89
imp 7620 7682
imp 7592 7683
imp 3196 7684
imp 3169 7685
imp 5730 7686
all 7687
imp 5735 3251
imp 3636 3251
= 184 2558
imp 7691 89
all 7692
imp 7693 89
imp 7694 5756
all 7695
all 7696
s 1579
* 7698 5
s 7699
= 480 7700
imp 7701 89
all 7702
imp 7703 89
* 1 7700
+ 7705 127
= 17 7706
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 7704 7711
imp 7712 89
imp 7713 89
imp 7697 7714
imp 7715 89
imp 7716 89
imp 563 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
= 1707 1579
imp 7726 89
imp 7725 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
= 5784 17
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 3680 7737
imp 5782 7738
imp 7739 89
imp 7732 7740
imp 7741 89
imp 7742 89
imp 7690 7743
imp 7744 89
imp 7745 89
imp 7689 7746
imp 7747 89
imp 5826 3163
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 3169 5789
imp 5782 7754
imp 7755 89
imp 7753 7756
imp 7757 89
imp 7758 89
imp 3161 7759
imp 7760 89
imp 7761 89
imp 5810 7762
imp 7763 89
+ 862 17
= 7765 0
imp 5735 7766
imp 6174 7766
+ 2558 1034
= 184 7769
imp 7770 89
all 7771
imp 7772 89
imp 7773 5756
all 7774
all 7775
+ 1579 862
s 7777
* 7778 5
s 7779
= 480 7780
imp 7781 89
all 7782
imp 7783 89
* 1 7780
+ 7785 127
= 17 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7784 7791
imp 7792 89
imp 7793 89
imp 7776 7794
imp 7795 89
imp 7796 89
imp 563 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
= 2693 6176
imp 7806 89
imp 7805 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
= 5784 69
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
imp 6184 7817
imp 5782 7818
imp 7819 89
imp 7812 7820
imp 7821 89
imp 7822 89
imp 7768 7823
imp 7824 89
imp 7825 89
imp 7767 7826
imp 7827 89
imp 7764 7828
imp 7748 7829
imp 3169 7830
imp 3680 7831
imp 5911 7832
all 7833
all 7834
= 59 3638
imp 7836 89
all 7837
imp 7838 89
= 1 2558
imp 280 7840
imp 7839 7841
all 7842
imp 7843 89
imp 5957 7844
imp 7845 89
imp 3747 1275
= 1707 1794
imp 7848 89
imp 5948 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
= 5958 17
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 3756 7859
imp 5957 7860
imp 7861 89
imp 7854 7862
imp 7863 89
imp 7864 89
imp 7847 7865
imp 7866 89
imp 7867 89
imp 5917 7868
imp 7869 89
imp 5998 3670
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 3680 5963
imp 5957 7876
imp 7877 89
imp 7875 7878
imp 7879 89
imp 7880 89
imp 3637 7881
imp 7882 89
imp 7883 89
imp 5984 7884
imp 7885 89
imp 5916 2651
imp 6203 2651
imp 2660 5934
all 7889
all 7890
imp 7891 2681
imp 7892 89
imp 7893 89
imp 563 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
= 2693 6219
imp 7903 89
imp 7902 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
= 5958 69
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 6227 7914
imp 5957 7915
imp 7916 89
imp 7909 7917
imp 7918 89
imp 7919 89
imp 7888 7920
imp 7921 89
imp 7922 89
imp 7887 7923
imp 7924 89
imp 7886 7925
imp 7870 7926
imp 3680 7927
imp 3756 7928
imp 7846 7929
all 7930
all 7931
all 7932
= 59 4258
imp 7934 89
all 7935
imp 7936 89
= 1 3638
imp 280 7938
imp 7937 7939
all 7940
imp 7941 89
imp 7444 7942
imp 7943 89
imp 7403 1275
imp 5132 1275
imp 1621 7421
all 7947
all 7948
imp 7949 1641
imp 7950 89
imp 7951 89
imp 563 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
= 1707 2558
imp 7961 89
imp 7960 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
= 7445 17
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 5141 7972
imp 7444 7973
imp 7974 89
imp 7967 7975
imp 7976 89
imp 7977 89
imp 7946 7978
imp 7979 89
imp 7980 89
imp 7945 7981
imp 7982 89
imp 7403 1181
imp 1526 7421
all 7985
all 7986
imp 7987 1695
imp 7988 89
imp 7989 89
imp 563 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 1871
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 7453
imp 8004 89
imp 8005 89
imp 2614 8006
imp 8007 89
imp 8008 89
imp 7984 8009
imp 8010 89
imp 7403 2651
* 1794 142
= 8013 0
imp 8014 2651
imp 2660 7421
all 8016
all 8017
imp 8018 2681
imp 8019 89
imp 8020 89
imp 563 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
* 2558 583
= 2693 8030
imp 8031 89
imp 8029 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8014 89
= 7445 69
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
imp 8038 8043
imp 7444 8044
imp 8045 89
imp 8037 8046
imp 8047 89
imp 8048 89
imp 8015 8049
imp 8050 89
imp 8051 89
imp 8012 8052
imp 8053 89
imp 8011 8054
imp 7983 8055
imp 1836 8056
imp 5141 8057
imp 7944 8058
all 8059
all 8060
all 8061
all 8062
= 270 4258
imp 8064 89
all 8065
imp 8066 89
= 59 5562
imp 8068 89
all 8069
imp 8070 89
= 1 4258
imp 280 8072
imp 8071 8073
all 8074
imp 8075 89
imp 8067 8076
imp 8077 89
+ 4258 1
= 8079 51
imp 8080 89
all 8081
imp 8082 89
imp 8083 1275
v n19
* 5 8085
s 8086
+ 8087 1
= 8088 589
imp 8089 89
all 8090
imp 8091 89
+ 594 8086
= 142 8093
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 8092 8098
imp 8099 89
imp 582 8100
imp 1621 8101
all 8102
all 8103
imp 8104 1641
imp 8105 89
imp 8106 89
imp 563 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8115 2590
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
* 4258 1
= 8121 17
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 2550 8126
imp 8067 8127
imp 8128 89
imp 8120 8129
imp 8130 89
imp 8131 89
imp 2557 8132
imp 8133 89
imp 8134 89
imp 8084 8135
imp 8136 89
imp 8083 1181
imp 1526 8101
all 8139
all 8140
imp 8141 1695
imp 8142 89
imp 8143 89
imp 563 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 1871
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
= 8121 5
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 1836 8162
imp 8067 8163
imp 8164 89
imp 8157 8165
imp 8166 89
imp 8167 89
imp 2614 8168
imp 8169 89
imp 8170 89
imp 8138 8171
imp 8172 89
imp 8083 2651
imp 2660 8101
all 8175
all 8176
imp 8177 2681
imp 8178 89
imp 8179 89
imp 563 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 2696
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
= 8121 69
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
imp 2702 8198
imp 8067 8199
imp 8200 89
imp 8193 8201
imp 8202 89
imp 8203 89
imp 2655 8204
imp 8205 89
imp 8206 89
imp 8174 8207
imp 8208 89
imp 8173 8209
imp 8137 8210
imp 1836 8211
imp 2550 8212
imp 8078 8213
all 8214
all 8215
all 8216
all 8217
all 8218
spec 2729 869 3047
spec 8219 862 8220
spec 8063 583 8221
spec 7933 127 8222
spec 7835 17 8223
spec 7688 5 8224
spec 7554 1 8225
mp 4428 8226 3047
mp 3260 8227 3047
mp 2550 8228 3047
mp 7489 8229 3047
mp 7220 8230 3047
mp 7280 7473 8231
spec 7241 142 8232
mp 7000 8233 3047
mp 7223 3047 8234
intro 8235
gen 8236
mp 7222 3047 8237
intro 8238
dne 8239
mp 7207 3047 8240
intro 8241
gen 8242
mp 2773 3047 8243
intro 8244
dne 8245
intro 8246
intro 8247
intro 8248
gen 8249
gen 8250
gen 8251
intro 8252
intro 8253
intro 8254
gen 8255
gen 8256
gen 8257
mp 2818 7206 8258
intro 8259
imp 3634 7281
imp 6897 7281
imp 7288 3654
all 8263
all 8264
imp 8265 7309
imp 8266 89
imp 8267 89
imp 563 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
= 6667 6899
imp 8277 89
imp 8276 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
= 3681 707
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 6907 8288
imp 3679 8289
imp 8290 89
imp 8283 8291
imp 8292 89
imp 8293 89
imp 8262 8294
imp 8295 89
imp 8296 89
imp 8261 8297
imp 8298 89
imp 6218 2590
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 2550 4675
imp 3679 8305
imp 8306 89
imp 8304 8307
imp 8308 89
imp 8309 89
imp 2557 8310
imp 8311 89
imp 8312 89
imp 6202 8313
imp 8314 89
imp 4256 7621
imp 6963 7621
imp 7628 4274
all 8318
all 8319
imp 8320 7648
imp 8321 89
imp 8322 89
imp 563 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
* 1 2331
= 8332 6381
imp 8333 89
imp 8331 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
= 4298 2331
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 6986 8344
imp 4297 8345
imp 8346 89
imp 8339 8347
imp 8348 89
imp 8349 89
imp 8317 8350
imp 8351 89
imp 8352 89
imp 8316 8353
imp 8354 89
= 270 51
imp 8356 89
all 8357
imp 8358 89
spec 196 51 3047
= 5554 5
imp 8361 89
all 8362
imp 8363 89
imp 8364 274
imp 5604 8365
imp 123 274
imp 428 8367
all 8368
spec 140 269 3047
spec 8369 1034 8370
spec 8366 51 8371
mp 4297 8372 6095
mp 4256 8373 3047
mp 8359 8360 8374
intro 8375
dne 8376
intro 8377
mp 8316 3047 8378
= 0 6899
= 246 6381
imp 8381 89
all 8382
imp 8383 89
spec 3110 6899 3111
= 246 869
imp 8386 89
all 8387
imp 8388 89
= 246 1034
imp 8390 89
all 8391
imp 8392 89
* 1067 5
= 246 8394
imp 8395 89
all 8396
imp 8397 89
imp 250 8398
imp 6078 8399
spec 631 869 3047
spec 8400 862 8401
= 0 869
imp 8403 89
= 2 1034
imp 8405 89
all 8406
imp 8407 89
spec 5034 869 5035
spec 112 869 3047
mp 8408 8409 8410
subst 206 0 869 3047 5054
mp 3187 3047 8412
intro 8413
mp 8404 8411 8414
mp 8393 8402 8415
= 0 862
imp 8417 89
= 2 869
imp 8419 89
all 8420
imp 8421 89
spec 5034 862 5035
spec 112 862 3047
mp 8422 8423 8424
subst 206 0 862 3047 5054
mp 3251 3047 8426
intro 8427
mp 8418 8425 8428
mp 8389 8416 8429
mp 8384 8385 8430
= 1 6381
refl 6899
law 8433
subst 8432 6899 0 3047 8434
mp 8380 8431 8435
intro 8436
mp 6963 8437 3047
intro 8438
dne 8439
intro 8440
mp 8317 3047 8441
s 2331
+ 8443 1
= 8444 7295
imp 8445 89
all 8446
imp 8447 89
+ 7300 2331
= 17 8449
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
imp 8448 8454
imp 8455 89
imp 8456 89
imp 8265 8457
imp 8458 89
imp 8459 89
imp 563 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
* 59 707
= 8469 6899
imp 8470 89
imp 8468 8471
imp 8472 89
spec 8337 59 3047
= 1486 7634
imp 8475 89
all 8476
imp 8477 89
+ 7639 1484
= 17 8479
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 8478 8484
imp 8485 89
imp 8486 89
imp 8320 8487
imp 8488 89
imp 8489 89
imp 563 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 6267 8498
imp 1027 5578
all 8500
all 8501
imp 8502 1121
imp 8503 89
imp 8504 89
imp 563 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
+ 2558 862
= 184 8514
imp 8515 89
all 8516
imp 8517 89
imp 8518 5578
all 8519
all 8520
* 862 127
s 8522
+ 8523 1
+ 1579 142
s 8525
* 8526 5
s 8527
= 8524 8528
imp 8529 89
all 8530
imp 8531 89
* 1 8528
+ 8533 8522
= 17 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8532 8539
imp 8540 89
imp 8541 89
imp 8521 8542
imp 8543 89
imp 8544 89
imp 563 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8513 8553
all 8554
= 435 3374
imp 8556 89
all 8557
imp 8558 89
+ 3379 142
= 17 8560
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
imp 8559 8565
imp 8566 89
imp 8567 89
imp 4380 8568
imp 8569 89
imp 8570 89
imp 563 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 1027 5756
all 8580
all 8581
imp 8582 1121
imp 8583 89
imp 8584 89
imp 563 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
+ 3638 862
= 184 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 5756
all 8599
all 8600
+ 1794 142
s 8602
* 8603 5
s 8604
= 1486 8605
imp 8606 89
all 8607
imp 8608 89
* 1 8605
+ 8610 1484
= 17 8611
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 8609 8616
imp 8617 89
imp 8618 89
imp 8601 8619
imp 8620 89
imp 8621 89
imp 563 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8593 8630
all 8631
all 8632
imp 6978 8633
imp 1027 5934
all 8635
all 8636
imp 8637 1121
imp 8638 89
imp 8639 89
imp 563 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 1480 5934
all 8649
all 8650
imp 8651 1504
imp 8652 89
imp 8653 89
imp 563 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
all 8660
imp 8661 89
imp 8648 8662
all 8663
all 8664
imp 8513 8665
all 8666
spec 1521 1034 3047
spec 8667 583 8668
spec 8634 5 8669
mp 8579 8670 3047
spec 8555 142 8671
spec 8499 1 8672
mp 6218 8673 3047
mp 8468 3047 8674
* 69 2331
= 8676 1
* 6664 1707
* 2454 6664
= 8679 1
* 869 1707
* 1034 6664
= 8682 3681
refl 8681
law 8684
subst 8683 1707 862 3047 8685
* 1 6664
= 8679 8687
refl 8678
law 8689
subst 8688 6664 869 3047 8690
subst 8680 8681 6899 8686 8691
* 5 2459
* 1 8693
= 1 8679
* 5 6661
* 5 6714
* 17 8697
= 8698 1
* 64 2459
* 5 17
* 8701 1
* 5 70
= 8702 8703
spec 85 5 6682
spec 8704 2459 8705
* 59 2459
* 69 6714
* 1 6714
= 8708 8709
= 70 1707
spec 66 5 3047
spec 8711 1 8712
refl 8707
law 8714
subst 8710 59 64 8713 8715
= 1 8708
all 6735
spec 86 5 3047
spec 8718 1 8719
spec 84 2459 8720
subst 8717 8707 8696 8721 8715
subst 8699 8707 8700 8716 8722
subst 8699 8700 8694 8706 8723
* 5 6663
* 17 6665
= 8726 70
refl 8725
law 8728
subst 8727 6663 6661 6706 8729
* 2454 1
* 17 1245
= 8731 8732
spec 8718 127 8719
spec 8733 1707 8734
subst 8680 8725 8696 8730 8735
subst 8680 8696 8694 8724 8736
subst 8695 8678 8694 8737 8690
* 64 707
* 8701 2331
= 8740 8702
refl 8739
law 8742
subst 8741 707 2459 6673 8743
= 8676 8332
refl 8469
law 8746
subst 8745 59 64 8713 8747
subst 8677 8739 8700 8744 8748
subst 8677 8700 8694 8706 8749
subst 8677 8694 8678 8738 8750
subst 8677 8678 6899 8692 8751
mp 8470 8675 8752
intro 8753
mp 8473 8474 8754
intro 8755
mp 8339 3047 8756
= 4298 142
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
= 5606 583
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
= 5606 2205
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 5611 8772
imp 8767 8773
imp 5730 8774
imp 5789 7817
imp 7737 8776
imp 5911 8777
all 8778
spec 2532 1034 3047
spec 8779 127 8780
spec 8775 17 8781
mp 5553 8782 3047
= 6670 1034
imp 8784 89
imp 6978 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 3196 8762
imp 4297 8791
imp 8792 89
imp 8790 8793
imp 8794 89
imp 8795 89
imp 3805 8796
imp 8797 89
imp 8798 89
imp 6962 8799
imp 8800 89
imp 5558 3251
imp 3160 3251
imp 7694 5578
all 8804
all 8805
imp 8806 7714
imp 8807 89
imp 8808 89
imp 563 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8817 3163
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 7056
imp 8823 89
imp 8824 89
imp 8803 8825
imp 8826 89
imp 8827 89
imp 8802 8828
imp 8829 89
imp 8830 7055
imp 5868 3670
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 7125
imp 8837 89
imp 8838 89
imp 3708 8839
imp 8840 89
imp 8841 89
imp 5854 8842
imp 8843 89
imp 8844 7124
all 8845
imp 6037 1234
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 1244 5963
imp 5957 8852
imp 8853 89
imp 8851 8854
imp 8855 89
imp 8856 89
imp 1182 8857
imp 8858 89
imp 8859 89
imp 6023 8860
imp 8861 89
imp 8862 8853
all 8863
all 8864
spec 1747 1034 3047
spec 8865 869 8866
spec 8846 583 8867
spec 8831 127 8868
mp 8801 8869 3047
mp 4297 8870 6095
mp 3196 8871 3047
mp 8762 8783 8872
= 1420 869
imp 8874 89
imp 6267 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 3260 7501
imp 4297 8881
imp 8882 89
imp 8880 8883
imp 8884 89
imp 8885 89
imp 3364 8886
imp 8887 89
imp 8888 89
imp 6251 8889
imp 8890 89
imp 7569 3190
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
imp 8896 7075
imp 8897 89
imp 8898 89
imp 3805 8899
imp 8900 89
imp 8901 89
imp 7555 8902
imp 8903 89
imp 8904 7074
imp 5868 3163
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
imp 8910 7756
imp 8911 89
imp 8912 89
imp 3468 8913
imp 8914 89
imp 8915 89
imp 5854 8916
imp 8917 89
imp 8918 7755
all 8919
spec 8865 862 8866
spec 8920 142 8921
spec 8905 17 8922
mp 8891 8923 3047
mp 4297 8924 6095
mp 3260 8925 3047
mp 7501 8873 8926
intro 8927
intro 8928
mp 8346 8757 8929
intro 8930
mp 8349 8442 8931
intro 8932
mp 8352 8379 8933
intro 8934
intro 8935
mp 2589 3047 3047
intro 8937
intro 8938
mp 8300 3047 8939
intro 8940
dne 8941
mp 2589 8936 8942
intro 8943
mp 6218 3047 3047
intro 8945
intro 8946
mp 8300 3047 8947
intro 8948
dne 8949
mp 6218 8944 8950
intro 8951
mp 8301 8952 3047
mp 8355 3047 8953
intro 8954
gen 8955
mp 8303 3047 8956
intro 8957
dne 8958
intro 8959
mp 8306 3047 3047
intro 8961
intro 8962
mp 8308 3047 8963
intro 8964
dne 8965
mp 8306 8960 8966
intro 8967
mp 8304 3047 3047
intro 8969
intro 8970
mp 8308 3047 8971
intro 8972
dne 8973
mp 8304 8968 8974
intro 8975
mp 8309 3047 3047
intro 8977
intro 8978
mp 8311 3047 8979
intro 8980
dne 8981
mp 8309 8976 8982
intro 8983
mp 2557 3047 3047
intro 8985
intro 8986
mp 8311 3047 8987
intro 8988
dne 8989
mp 2557 8984 8990
intro 8991
mp 8312 3047 3047
intro 8993
intro 8994
mp 8314 3047 8995
intro 8996
dne 8997
mp 8312 8992 8998
intro 8999
mp 6202 3047 3047
intro 9001
intro 9002
mp 8314 3047 9003
intro 9004
dne 9005
mp 6202 9000 9006
intro 9007
mp 8315 9008 3047
intro 9009
mp 2591 3047 8939
intro 9011
dne 9012
mp 2589 9010 9013
intro 9014
mp 2588 3047 3047
intro 9016
intro 9017
mp 2591 3047 9018
intro 9019
dne 9020
mp 2588 9015 9021
intro 9022
mp 2592 9023 3047
mp 8299 3047 9024
intro 9025
gen 9026
mp 2594 3047 9027
intro 9028
dne 9029
intro 9030
mp 2603 3047 3047
intro 9032
intro 9033
mp 2605 3047 9034
intro 9035
dne 9036
mp 2603 9031 9037
intro 9038
mp 2595 3047 3047
intro 9040
intro 9041
mp 2605 3047 9042
intro 9043
dne 9044
mp 2595 9039 9045
intro 9046
mp 2606 3047 3047
intro 9048
intro 9049
mp 2608 3047 9050
intro 9051
dne 9052
mp 2606 9047 9053
intro 9054
mp 2608 3047 8987
intro 9056
dne 9057
mp 2557 9055 9058
intro 9059
mp 2609 3047 3047
intro 9061
intro 9062
mp 2611 3047 9063
intro 9064
dne 9065
mp 2609 9060 9066
intro 9067
mp 2556 3047 3047
intro 9069
intro 9070
mp 2611 3047 9071
intro 9072
dne 9073
mp 2556 9068 9074
intro 9075
mp 2612 9076 3047
intro 9077
intro 9078
intro 9079
intro 9080
intro 9081
gen 9082
gen 9083
gen 9084
gen 9085
gen 9086
gen 9087
gen 9088
mp 2730 8260 9089
intro 9090
imp 636 338
imp 338 636
imp 9093 89
imp 9092 9094
imp 847 2498
all 9096
imp 726 279
imp 278 9098
all 9099
= 59 161
imp 9101 89
all 9102
imp 9103 89
imp 9104 278
imp 278 9104
imp 9106 89
imp 9105 9107
imp 9108 89
imp 9100 9109
all 9110
spec 2524 5 3047
spec 9111 1 9112
spec 2522 17 9113
mp 2003 3047 3047
intro 9115
intro 9116
mp 2005 3047 9117
intro 9118
dne 9119
spec 2002 1 9120
mp 847 9121 3047
mp 280 9122 3047
subst 847 1 127 9123 3047
mp 2263 3047 9124
intro 9125
dne 9126
intro 9127
intro 9128
gen 9129
mp 9097 9114 9130
mp 9092 3047 3047
intro 9132
intro 9133
mp 9095 9131 9134
intro 9135
dne 9136
mp 636 9137 3047
mp 338 3047 9138
intro 9139
intro 9140
intro 9141
intro 9142
gen 9143
gen 9144
gen 9145
mp 2533 9091 9146
intro 9147
imp 2463 278
imp 278 2463
imp 9150 89
imp 9149 9151
= 59 6714
imp 9153 89
all 9154
imp 9155 89
imp 9156 510
imp 510 9156
imp 9158 89
imp 9157 9159
imp 9160 89
imp 9100 9161
imp 9104 847
imp 847 9104
imp 9164 89
imp 9163 9165
imp 9166 89
imp 2500 9167
all 9168
spec 2512 5 3047
spec 9169 17 9170
spec 9162 1 9171
mp 2516 9172 3047
mp 9149 3047 3047
intro 9174
intro 9175
mp 9152 9173 9176
intro 9177
dne 9178
spec 6707 5 6708
subst 261 69 8701 9180 3047
mp 2463 9179 9181
intro 9182
mp 2517 3047 9183
subst 5048 69 8701 9180 5045
imp 4772 89
= 70 163
imp 9187 89
all 9188
imp 9189 89
imp 9186 9190
spec 639 1 3047
spec 638 5 9192
spec 9191 17 9193
mp 278 9194 3047
subst 261 8701 69 9185 9195
intro 9196
mp 2518 9184 9197
intro 9198
intro 9199
gen 9200
gen 9201
gen 9202
mp 2525 9148 9203
intro 9204
* 17 51
spec 53 17 3047
= 59 163
imp 9208 89
all 9209
imp 9210 89
imp 510 2485
imp 278 9212
all 9213
imp 9214 89
imp 2481 9215
imp 9216 89
imp 9217 89
imp 97 9218
imp 9219 89
= 55 127
imp 9221 89
all 9222
imp 9223 89
imp 847 2485
imp 510 9225
all 9226
imp 9227 89
imp 9224 9228
imp 9229 89
imp 9230 89
imp 2481 9231
imp 9232 89
= 59 2331
imp 9234 89
all 9235
imp 9236 89
* 142 51
= 59 9238
imp 9239 89
all 9240
imp 9241 89
imp 9237 9242
imp 9104 9243
imp 9233 9244
= 55 142
imp 9246 89
all 9247
imp 9248 89
imp 726 2485
imp 847 9250
all 9251
imp 9252 89
imp 9249 9253
imp 9254 89
imp 9255 89
imp 9224 9256
imp 9257 89
= 59 9206
imp 9259 89
all 9260
imp 9261 89
imp 2458 9262
imp 2463 9263
imp 9258 9264
all 9265
imp 2439 847
imp 726 9267
all 9268
imp 9269 89
imp 2431 9270
imp 9271 89
imp 9272 89
imp 2435 9273
imp 9274 89
imp 2453 2463
imp 2458 9276
imp 9275 9277
all 9278
all 9279
spec 2470 1 3047
spec 2469 5 9281
spec 9280 51 9282
spec 9266 17 9283
spec 9245 1 9284
spec 2496 1 3047
spec 2495 5 9286
mp 2500 9287 3047
mp 9220 9285 9288
= 1707 70
spec 9209 17 3047
subst 5073 70 1707 6709 5070
mp 9290 9291 9292
intro 9293
mp 9211 9289 9294
mp 2504 9295 3047
subst 261 9206 17 9207 9296
intro 9297
mp 2505 3047 9298
= 70 142
imp 9300 89
all 9301
imp 9302 89
= 70 2237
imp 9304 89
all 9305
imp 9306 89
imp 9303 9307
spec 638 17 9192
spec 9308 5 9309
mp 510 9310 3047
intro 9311
mp 2506 9299 9312
intro 9313
intro 9314
gen 9315
gen 9316
gen 9317
mp 2513 9205 9318
intro 9319
spec 97 5 3047
mp 2481 3047 9321
mp 97 3047 6821
spec 2473 1 3047
spec 2472 51 9324
spec 9096 1 3047
mp 510 9326 3047
mp 278 9327 3047
mp 279 9325 9328
intro 9329
intro 9330
gen 9331
mp 2488 9323 9332
intro 9333
mp 2491 9322 9334
intro 9335
intro 9336
gen 9337
gen 9338
mp 2497 9320 9339
intro 9340
spec 92 5 3047
subst 338 5 1 3047 9342
intro 9343
gen 9344
gen 9345
mp 2474 9341 9346
intro 9347
* 127 862
= 59 9349
imp 9350 89
all 9351
imp 9352 89
= 59 1141
imp 9354 89
all 9355
imp 9356 89
* 142 869
= 59 9358
imp 9359 89
all 9360
imp 9361 89
* 142 862
= 59 9363
imp 9364 89
all 9365
imp 9366 89
imp 9367 278
imp 9362 9368
all 9369
imp 9370 89
imp 9357 9371
imp 9372 89
imp 9373 89
imp 9353 9374
imp 9375 89
imp 9376 89
all 9377
* 583 1034
= 59 9379
imp 9380 89
all 9381
imp 9382 89
imp 9383 2157
all 9384
imp 9385 89
imp 278 9386
imp 9387 89
imp 9388 89
imp 9362 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
spec 2422 6678 3047
spec 9394 6664 9395
= 70 6714
imp 9397 89
all 9398
imp 9399 89
= 330 1141
imp 9401 89
all 9402
imp 9403 89
= 330 9349
imp 9405 89
all 9406
imp 9407 89
mp 9373 3047 3047
intro 9409
intro 9410
mp 9375 3047 9411
intro 9412
dne 9413
mp 9370 3047 3047
intro 9415
intro 9416
mp 9372 9414 9417
intro 9418
dne 9419
spec 9369 17 9420
= 2449 2449
spec 9406 583 3047
refl 2449
law 9424
mp 9422 9423 9425
intro 9426
mp 9408 9421 9427
= 2454 2454
spec 9402 142 3047
refl 2454
law 9431
mp 9429 9430 9432
intro 9433
mp 9404 9428 9434
* 142 583
= 330 9436
imp 9437 89
all 9438
imp 9439 89
= 70 9436
imp 9441 89
all 9442
imp 9443 89
imp 338 1249
imp 2263 9445
imp 261 1616
imp 1718 9447
all 9448
spec 342 17 3047
spec 9449 5 9450
spec 9446 6714 9451
= 330 9363
imp 9453 89
all 9454
imp 9455 89
= 330 9358
imp 9457 89
all 9458
imp 9459 89
* 583 869
= 59 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 510
imp 9383 9466
= 70 9363
imp 9468 89
all 9469
imp 9470 89
all 9467
imp 9472 89
imp 9471 9473
= 70 9358
imp 9475 89
all 9476
imp 9477 89
imp 9474 89
imp 9479 89
imp 9478 9480
mp 9479 3047 3047
intro 9482
intro 9483
mp 9481 3047 9484
intro 9485
dne 9486
mp 9472 3047 3047
intro 9488
intro 9489
mp 9474 9487 9490
intro 9491
dne 9492
spec 9467 17 9493
mp 9460 9494 3047
mp 9456 9495 3047
mp 334 9452 9496
* 583 862
= 59 9498
imp 9499 89
all 9500
imp 9501 89
* 583 17
* 9503 1
= 9504 2205
imp 9505 89
all 9506
imp 9507 89
imp 261 9508
* 862 17
* 9510 1
= 9511 6649
imp 9512 89
all 9513
imp 9514 89
imp 261 9515
all 9516
spec 2426 127 3047
spec 9517 1 9518
spec 9509 142 9519
imp 2822 2439
imp 2541 9521
= 1612 862
imp 9523 89
all 9524
imp 9525 89
all 9522
imp 9527 89
imp 9526 9528
= 1612 869
imp 9530 89
all 9531
imp 9532 89
imp 9529 89
imp 9534 89
imp 9533 9535
mp 9534 3047 3047
intro 9537
intro 9538
mp 9536 3047 9539
intro 9540
dne 9541
mp 9527 3047 3047
intro 9543
intro 9544
mp 9529 9542 9545
intro 9546
dne 9547
spec 9522 1 9548
= 6693 9358
imp 9550 89
all 9551
imp 9552 89
imp 9508 261
imp 1836 9554
imp 9515 261
imp 2550 9556
all 9557
spec 1573 127 3047
spec 9558 1 9559
spec 9555 862 9560
mp 1318 9561 3047
= 1 2237
refl 330
law 9564
subst 9563 330 5 3047 9565
mp 9478 3047 3047
intro 9567
intro 9568
mp 9481 3047 9569
intro 9570
dne 9571
subst 9383 5 330 9566 9572
mp 9553 9562 9573
mp 2822 9549 9574
= 6693 9363
imp 9576 89
all 9577
imp 9578 89
spec 9555 583 9560
mp 1318 9580 3047
mp 9471 3047 3047
intro 9582
intro 9583
mp 9474 9487 9584
intro 9585
dne 9586
subst 9465 5 330 9566 9587
mp 9579 9581 9588
mp 2439 9575 9589
mp 726 9520 9590
subst 9502 330 5 3047 9591
mp 9444 9497 9592
mp 9440 3047 9593
intro 9594
gen 9595
mp 337 9435 9596
intro 9597
dne 9598
mp 9400 3047 9599
intro 9600
gen 9601
mp 9378 9396 9602
intro 9603
dne 9604
mp 2463 3047 9605
intro 9606
= 1 2459
= 1420 0
subst 515 5 0 3047 6819
spec 49 17 3047
subst 9609 0 5 9610 9611
refl 8701
law 9613
subst 9608 8701 0 9612 9614
spec 102 1 3047
subst 261 0 8701 9615 9616
mp 2463 3047 9617
intro 9618
mp 309 9607 9619
intro 9620
dne 9621
intro 9622
intro 9623
intro 9624
gen 9625
gen 9626
gen 9627
gen 9628
gen 9629
mp 2471 9348 9630
intro 9631
* 2331 1
= 9633 161
imp 9634 89
all 9635
imp 9636 89
spec 9635 1 3047
subst 6652 6653 163 6659 6761
mp 1566 9638 9639
intro 9640
mp 9637 3047 9641
intro 9642
gen 9643
mp 260 3047 9644
intro 9645
dne 9646
intro 9647
gen 9648
gen 9649
gen 9650
mp 2427 9632 9651
intro 9652
= 128 127
imp 9654 89
all 9655
imp 9656 89
imp 726 2157
all 9658
imp 9659 89
imp 278 9660
imp 9661 89
imp 9662 89
imp 847 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 9657 9668
= 25 142
imp 9670 89
all 9671
imp 9672 89
imp 9673 2417
all 9674
spec 2420 5 3047
spec 9675 5 9676
spec 9669 1 9677
mp 4989 9678 5060
gen 9679
gen 9680
mp 2423 9653 9681
intro 9682
= 25 394
imp 9684 89
all 9685
imp 9686 89
imp 9687 2417
all 9688
all 9689
imp 2420 9690
all 9691
= 25 0
imp 9693 89
all 9694
imp 9695 89
imp 9696 2417
all 9697
all 9698
ind 2420
imp 510 2097
all 9701
imp 9702 89
imp 92 9703
imp 9704 89
imp 9705 89
imp 278 9706
imp 9707 89
spec 2415 1 3047
= 70 17
imp 9710 89
all 9711
imp 9712 89
imp 510 510
imp 278 9714
all 9715
imp 9716 89
imp 9713 9717
imp 9718 89
imp 9719 89
imp 261 9720
imp 9721 89
spec 2095 5 3047
mp 9696 9723 3047
subst 515 5 0 9724 6819
spec 2105 1 3047
subst 9722 0 5 9725 9726
mp 9708 9709 9727
intro 9728
intro 9729
gen 9730
gen 9731
mp 9699 9700 9732
imp 1181 281
= 2122 17
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 773 9739
imp 9740 89
imp 843 9741
imp 9742 89
imp 9734 9743
imp 9744 89
imp 9745 89
all 9746
spec 2155 1 3047
spec 2154 5 9748
imp 2408 89
all 9750
imp 9751 89
imp 2289 89
all 9753
= 25 583
imp 9755 89
all 9756
imp 9757 89
imp 9758 2417
= 25 862
imp 9760 89
all 9761
imp 9762 89
imp 9763 2417
all 9764
spec 9765 1 3047
spec 9759 17 9766
= 7 434
imp 9768 89
all 9769
imp 9770 89
spec 267 1 3047
spec 266 127 9772
= 128 434
imp 9774 89
all 9775
imp 9776 89
imp 980 201
imp 2388 9778
spec 4751 17 4752
spec 9779 394 9780
mp 9742 3047 3047
intro 9782
intro 9783
mp 9744 3047 9784
intro 9785
dne 9786
= 0 17
imp 9788 89
= 2 127
imp 9790 89
all 9791
imp 9792 89
spec 5034 17 5035
spec 112 17 3047
mp 9793 9794 9795
subst 206 0 17 3047 5054
mp 1181 3047 9797
intro 9798
mp 9789 9796 9799
mp 843 9787 9800
mp 773 3047 3047
intro 9802
intro 9803
mp 9740 9801 9804
intro 9805
dne 9806
mp 773 9781 9807
mp 9777 9808 3047
mp 9771 9773 9809
mp 722 9767 9810
imp 2439 2273
all 9812
imp 9813 89
imp 847 9814
imp 9815 89
imp 9816 89
imp 726 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
spec 9820 1 3047
= 17 127
imp 1792 9824
= 246 583
imp 9826 89
all 9827
imp 9828 89
+ 1612 127
= 9830 142
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
imp 2330 9835
imp 9836 89
imp 9829 9837
imp 9838 89
imp 9825 9839
imp 9840 89
imp 2439 278
imp 847 9842
all 9843
imp 9844 89
imp 726 9845
imp 9846 89
imp 9847 89
imp 510 9848
imp 9849 89
imp 9850 9819
imp 9841 9851
= 5 142
imp 2549 9853
= 246 862
imp 9855 89
all 9856
imp 9857 89
+ 1837 17
= 9859 583
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 1027 9864
imp 9865 89
imp 9858 9866
imp 9867 89
imp 9854 9868
imp 9869 89
imp 2822 278
imp 510 9871
all 9872
imp 9873 89
imp 2439 9874
imp 9875 89
imp 9876 89
imp 278 9877
imp 9878 89
imp 2822 9842
all 9880
imp 9881 89
imp 726 9882
imp 9883 89
imp 9884 89
imp 2439 9885
imp 9886 89
imp 9879 9887
imp 9870 9888
all 9889
imp 3251 2383
+ 2596 17
= 9892 127
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
imp 1186 9897
imp 9898 89
imp 8389 9899
imp 9900 89
imp 9891 9901
imp 9902 89
imp 2541 278
imp 510 9904
all 9905
imp 9906 89
imp 2822 9907
imp 9908 89
imp 9909 89
imp 278 9910
imp 9911 89
imp 2541 2166
all 9913
imp 9914 89
imp 510 9915
imp 9916 89
imp 9917 89
imp 2822 9918
imp 9919 89
imp 9912 9920
imp 9903 9921
all 9922
all 9923
spec 2413 127 3047
spec 9924 17 9925
spec 9890 5 9926
spec 9852 1 9927
mp 2400 9928 3047
mp 2289 9929 3047
mp 2408 9823 9930
intro 9931
mp 9822 3047 9932
intro 9933
gen 9934
mp 9754 9811 9935
intro 9936
dne 9937
mp 9752 3047 9938
intro 9939
gen 9940
mp 9747 9749 9941
intro 9942
dne 9943
mp 2417 3047 9944
intro 9945
subst 9722 0 5 9610 9726
mp 9708 9709 9947
intro 9948
mp 2417 3047 9949
intro 9950
mp 309 9946 9951
intro 9952
dne 9953
intro 9954
gen 9955
gen 9956
intro 9957
gen 9958
mp 9692 9733 9959
mp 2421 9683 9960
intro 9961
imp 726 9842
all 9963
imp 9964 89
imp 726 9965
imp 9966 89
imp 9967 89
imp 847 9968
imp 9969 89
imp 9970 9819
imp 2439 2157
all 9972
imp 9973 89
imp 278 9974
imp 9975 89
imp 9976 89
imp 726 9977
imp 9978 89
imp 510 9842
all 9980
imp 9981 89
imp 726 9982
imp 9983 89
imp 9984 89
imp 278 9985
imp 9986 89
imp 9979 9987
all 9988
spec 2177 17 3047
spec 9989 127 9990
spec 9971 1 9991
+ 142 1612
= 2215 9993
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
+ 142 6649
+ 583 1837
= 10001 10002
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 9850 9970
imp 10009 10010
* 869 5
+ 583 10012
+ 127 2596
= 10013 10014
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 726 9871
all 10022
imp 10023 89
imp 2439 10024
imp 10025 89
imp 10026 89
imp 847 10027
imp 10028 89
imp 10029 9879
imp 10021 10030
all 10031
* 1034 5
+ 142 10033
+ 127 3681
= 10034 10035
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 847 9904
all 10043
imp 10044 89
imp 2822 10045
imp 10046 89
imp 10047 89
imp 510 10048
imp 10049 89
imp 10050 9912
imp 10042 10051
all 10052
all 10053
spec 2294 127 3047
spec 10054 5 10055
spec 10032 17 10056
spec 10011 1 10057
imp 1792 1993
+ 1612 5
= 10060 142
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 2340 10065
imp 10066 89
imp 9829 10067
imp 10068 89
imp 10059 10069
imp 10070 89
+ 17 6649
= 10072 10002
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
imp 10071 10079
imp 308 2000
= 2140 583
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
imp 317 10086
imp 10087 89
imp 443 10088
imp 10089 89
imp 10081 10090
imp 10091 89
+ 862 330
= 2193 10093
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 10092 10100
all 10101
spec 2381 17 3047
spec 10102 127 10103
spec 10080 5 10104
mp 2400 10105 3047
mp 10000 10058 10106
mp 2289 10107 3047
mp 2281 9992 10108
intro 10109
intro 10110
gen 10111
gen 10112
gen 10113
gen 10114
mp 2414 9962 10115
intro 10116
imp 1181 206
+ 163 1
= 10119 142
imp 10120 89
imp 2299 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 843 10126
imp 10127 89
imp 10118 10128
imp 10129 89
imp 10130 89
all 10131
= 2107 583
imp 10133 89
imp 773 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
imp 443 10139
imp 10140 89
imp 2317 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
spec 2325 17 3047
spec 10146 5 10147
+ 583 1245
= 2238 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
spec 10154 1 3047
+ 5 70
+ 127 5040
= 10158 10159
spec 2373 0 3047
= 2193 1
+ 163 17
= 10163 1
* 127 0
+ 142 10165
= 1 10166
= 10166 1
+ 127 0
add0 127
law 10170
= 10166 143
refl 10159
law 10173
subst 10172 5040 0 5042 10174
subst 10168 10169 127 10171 10175
subst 10167 10159 127 10176 10174
= 5 127
imp 1181 10178
+ 330 17
= 10180 142
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
imp 1084 10185
imp 10186 89
imp 843 10187
imp 10188 89
imp 10179 10189
imp 10190 89
= 162 583
imp 10192 89
imp 2340 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 718 10198
imp 10199 89
imp 1276 10200
imp 10201 89
imp 1275 2000
+ 1245 5
= 10204 583
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
imp 2299 10209
imp 10210 89
imp 718 10211
imp 10212 89
imp 10203 10213
imp 10214 89
imp 10215 10120
imp 10202 10216
+ 9503 1
= 10218 862
imp 10219 89
imp 4978 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 9829 10225
imp 10226 89
imp 1855 10227
imp 10228 89
imp 1792 2951
= 10060 862
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 2340 10235
imp 10236 89
imp 9829 10237
imp 10238 89
imp 10230 10239
imp 10240 89
imp 10241 2342
imp 10229 10242
all 10243
= 2300 869
imp 10245 89
imp 2299 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 843 10251
imp 10252 89
imp 1182 10253
imp 10254 89
imp 1181 2823
= 2122 869
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
imp 773 10261
imp 10262 89
imp 843 10263
imp 10264 89
imp 10256 10265
imp 10266 89
= 2107 862
imp 10267 10268
imp 10255 10269
all 10270
all 10271
spec 2369 127 3047
spec 10272 17 10273
spec 10244 1 10274
spec 10217 5 10275
mp 10130 10276 3047
mp 10191 10277 3047
subst 10164 127 10159 10177 10278
+ 1707 5
= 1 10163
= 10163 42
refl 2140
law 10283
subst 10282 70 1707 6709 10284
subst 10281 2140 10280 10285 10284
+ 5 1707
= 25 42
spec 15 5 3047
spec 10288 1707 10289
= 2193 25
refl 10158
law 10292
subst 10291 70 1707 6709 10293
subst 10162 10287 10280 10290 10294
subst 10162 10280 2140 10286 10295
subst 10162 2140 10159 10279 10296
mp 10160 10161 10297
intro 10298
mp 2375 10157 10299
intro 10300
mp 10156 3047 10301
intro 10302
gen 10303
mp 10132 10148 10304
intro 10305
dne 10306
intro 10307
gen 10308
gen 10309
gen 10310
mp 2382 10117 10311
intro 10312
+ 2331 1
= 10314 583
imp 10315 89
imp 2340 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 718 10321
imp 10322 89
imp 1679 10323
imp 10324 89
imp 10215 2304
imp 10325 10326
imp 718 10327
imp 10241 2345
imp 10229 10329
imp 9829 10330
all 10331
imp 10268 89
imp 773 10333
imp 10334 89
imp 10267 10335
imp 10255 10336
imp 843 10337
all 10338
all 10339
spec 2363 127 3047
spec 10340 17 10341
spec 10332 5 10342
spec 10328 1 10343
mp 843 10344 9800
mp 2311 10345 3047
mp 2133 10346 3047
mp 2108 3047 3047
intro 10348
intro 10349
mp 2110 10347 10350
intro 10351
dne 10352
mp 2108 3047 10353
intro 10354
= 795 1
mp 2121 3047 3047
intro 10357
intro 10358
mp 2132 3047 10359
intro 10360
dne 10361
mp 1181 10362 3047
spec 3 1 3047
= 795 13
* 0 5
spec 49 5 3047
= 707 1707
subst 10368 17 0 3047 5045
subst 5039 10366 0 10367 10369
refl 2107
law 10371
subst 10365 69 0 10370 10372
subst 10356 2 1 10364 10373
subst 10356 1 127 10363 10374
mp 2108 3047 10375
intro 10376
mp 1244 10355 10377
intro 10378
dne 10379
intro 10380
intro 10381
gen 10382
gen 10383
gen 10384
gen 10385
mp 2370 10313 10386
intro 10387
mp 2308 3047 3047
intro 10389
intro 10390
mp 2310 3047 10391
intro 10392
dne 10393
mp 843 10394 3047
= 795 142
imp 10396 89
imp 2388 10397
imp 10398 89
= 2389 583
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 2388 10404
imp 10405 89
imp 2330 10401
imp 10407 89
+ 2653 1
= 10409 862
imp 10410 89
imp 4978 10411
imp 10412 89
imp 2383 89
imp 3421 10414
+ 2331 5
= 10416 583
imp 10417 89
imp 861 10418
imp 10419 89
= 480 862
imp 10421 89
all 10422
imp 10423 89
+ 2653 17
= 10425 862
imp 10426 89
imp 10424 10427
imp 10428 89
+ 2205 1
= 10430 862
imp 10431 89
imp 4978 10432
imp 10433 89
= 142 5
imp 10435 2347
imp 10436 89
imp 10434 10437
imp 10429 10438
= 435 869
imp 10440 89
all 10441
imp 10442 89
+ 2694 127
= 10444 869
imp 10445 89
imp 10443 10446
imp 10447 89
= 7 869
imp 10449 89
all 10450
imp 10451 89
+ 6649 1
= 10453 869
imp 10454 89
imp 10452 10455
imp 10456 89
= 583 5
imp 3421 89
imp 10458 10459
imp 10460 89
imp 10457 10461
imp 10448 10462
all 10463
= 480 1034
imp 10465 89
all 10466
imp 10467 89
+ 6899 17
= 10469 1034
imp 10470 89
imp 10468 10471
imp 10472 89
= 7 1034
imp 10474 89
all 10475
imp 10476 89
+ 10012 1
= 10478 1034
imp 10479 89
imp 10477 10480
imp 10481 89
= 862 5
imp 10483 2347
imp 10484 89
imp 10482 10485
imp 10473 10486
all 10487
all 10488
= 480 1067
imp 10490 89
all 10491
imp 10492 89
* 1034 127
+ 10494 17
= 10495 1067
imp 10496 89
imp 10493 10497
imp 10498 89
= 7 1067
imp 10500 89
all 10501
imp 10502 89
+ 10033 1
= 10504 1067
imp 10505 89
imp 10503 10506
imp 10507 89
imp 10508 2349
imp 10499 10509
all 10510
all 10511
all 10512
= 2332 1579
imp 10514 89
imp 2330 10515
imp 10516 89
= 2341 1579
imp 10518 89
imp 2340 10519
imp 10520 89
imp 10521 2349
imp 10517 10522
all 10523
all 10524
all 10525
all 10526
spec 2356 583 3047
spec 10527 142 10528
spec 10513 127 10529
spec 10489 5 10530
spec 10464 1 10531
spec 10439 17 10532
mp 10420 10533 3047
mp 10408 10534 3047
mp 2383 3047 3047
intro 10536
intro 10537
mp 10415 10535 10538
intro 10539
dne 10540
subst 10413 5 17 10541 3047
intro 10542
mp 2330 3047 3047
mp 10400 10544 3047
intro 10545
mp 10408 10543 10546
mp 2336 3047 10547
intro 10548
gen 10549
mp 10402 3047 10550
intro 10551
dne 10552
intro 10553
mp 10403 3047 3047
intro 10555
intro 10556
mp 10405 3047 10557
intro 10558
dne 10559
mp 10403 10554 10560
intro 10561
mp 2388 3047 3047
intro 10563
intro 10564
mp 10405 3047 10565
intro 10566
dne 10567
mp 2388 10562 10568
intro 10569
imp 1275 9853
imp 718 10406
imp 10572 89
imp 10571 10573
mp 10572 3047 3047
intro 10575
intro 10576
mp 10574 3047 10577
intro 10578
dne 10579
mp 718 10580 3047
mp 10406 10570 10581
intro 10582
mp 2301 3047 3047
intro 10584
intro 10585
mp 2303 3047 10586
intro 10587
dne 10588
mp 2301 10583 10589
intro 10590
mp 2299 3047 3047
intro 10592
intro 10593
mp 2303 3047 10594
intro 10595
dne 10596
mp 2299 10591 10597
intro 10598
mp 2304 10599 3047
mp 10399 3047 10600
intro 10601
gen 10602
mp 2306 10395 10603
intro 10604
dne 10605
intro 10606
intro 10607
intro 10608
gen 10609
gen 10610
gen 10611
gen 10612
mp 2364 10388 10613
intro 10614
= 583 208
imp 10616 89
all 10617
spec 697 142 3047
= 246 434
imp 10620 89
all 10621
imp 10622 89
imp 3066 250
imp 10623 10624
spec 3125 183 3126
spec 10625 142 10626
spec 3133 17 3134
mp 9793 10628 9795
mp 3120 10627 10629
intro 10544
intro 10631
mp 2335 3047 10632
intro 10633
dne 10634
mp 2330 10630 10635
mp 9829 10619 10636
= 142 17
imp 1893 89
imp 10638 10639
imp 10640 89
= 435 6
imp 10642 89
all 10643
imp 10644 89
* 208 142
+ 10646 127
= 10647 862
imp 10648 89
imp 10645 10649
imp 10650 89
* 208 17
+ 10652 5
= 10653 862
imp 10654 89
imp 188 10655
imp 10656 89
= 128 583
imp 10658 89
all 10659
imp 10660 89
= 1673 127
imp 10662 89
all 10663
imp 10664 89
= 1786 5
imp 10666 89
all 10667
imp 10668 89
= 8 862
imp 10670 89
all 10671
imp 10672 89
imp 10673 5038
imp 10669 10674
spec 229 142 3047
spec 10675 17 10676
= 480 183
imp 10678 89
all 10679
imp 10680 89
* 6 127
+ 10682 17
= 10683 869
+ 58 142
= 10685 869
imp 10686 722
imp 10684 10687
imp 10681 10688
= 435 394
imp 10690 89
all 10691
imp 10692 89
* 183 5
+ 10694 127
= 10695 1034
* 183 1
+ 10697 583
= 10698 1034
imp 10699 219
imp 10696 10700
imp 10693 10701
all 10702
= 3508 434
imp 10704 89
all 10705
imp 10706 89
+ 4561 142
= 10708 1067
= 932 1067
imp 10710 219
imp 10709 10711
imp 10707 10712
all 10713
all 10714
= 914 1579
= 917 1579
imp 10717 219
imp 10716 10718
imp 912 10719
all 10720
all 10721
all 10722
= 914 1794
= 917 1794
imp 10725 219
imp 10724 10726
imp 912 10727
all 10728
all 10729
all 10730
all 10731
spec 926 862 3047
spec 10732 1 10733
spec 10723 5 10734
spec 10715 127 10735
spec 10703 17 10736
spec 10689 142 10737
mp 188 10738 3047
mp 10654 10739 3047
mp 10648 10740 3047
mp 10665 10677 10741
= 3508 183
imp 10743 89
all 10744
imp 10745 89
* 6 583
+ 10747 142
= 10748 869
+ 58 17
= 10750 869
imp 10751 10673
imp 10749 10752
imp 10746 10753
= 3521 394
imp 10755 89
all 10756
imp 10757 89
+ 10694 583
= 10759 1034
+ 10697 127
= 10761 1034
imp 10762 219
imp 10760 10763
imp 10758 10764
all 10765
+ 1625 1
= 10767 434
imp 10768 89
all 10769
imp 10770 89
+ 4561 862
= 10772 1067
imp 10773 10711
imp 10771 10774
all 10775
all 10776
spec 10723 127 10734
spec 10777 5 10778
spec 10766 142 10779
spec 10754 17 10780
mp 10645 10781 3047
mp 10648 10782 3047
mp 10654 10783 3047
mp 10661 10742 10784
mp 10638 3047 10785
+ 10646 5
= 10647 10787
= 6608 42
imp 10789 10638
= 5275 13
imp 10791 10458
all 10792
spec 46 127 3047
spec 10793 5 10794
spec 10790 10646 10795
= 10748 1
= 869 1
= 10683 10750
refl 142
law 10800
subst 2951 142 17 10785 10801
refl 10653
law 10803
subst 10799 17 142 10802 10804
= 1 10683
subst 10806 10653 862 3047 10804
subst 10798 10653 10787 10805 10807
subst 10797 862 10787 10808 3047
mp 10788 10796 10809
mp 1893 10786 10810
intro 10811
intro 10812
mp 10654 3047 3047
intro 10814
intro 10815
mp 10656 3047 10816
intro 10817
dne 10818
mp 10654 10813 10819
intro 10820
mp 188 3047 3047
intro 10822
intro 10823
mp 10656 3047 10824
intro 10825
dne 10826
mp 188 10821 10827
intro 10828
+ 1420 17
= 10830 869
imp 10831 89
imp 3056 10832
imp 10833 89
subst 10834 583 208 3047 3047
mp 10657 10829 10835
intro 10836
mp 10648 3047 3047
intro 10838
intro 10839
mp 10650 3047 10840
intro 10841
dne 10842
mp 10648 10837 10843
intro 10844
mp 10645 3047 3047
intro 10846
intro 10847
mp 10650 3047 10848
intro 10849
dne 10850
mp 10645 10845 10851
intro 10852
= 3508 5
imp 10854 89
all 10855
imp 10856 89
* 1 583
+ 10858 142
= 10859 869
imp 10860 89
imp 10857 10861
imp 10862 89
subst 10863 583 208 3047 3047
mp 10651 10853 10864
mp 10641 3047 10865
intro 10866
gen 10867
mp 10618 10637 10868
intro 10869
dne 10870
intro 10871
intro 10872
gen 10873
gen 10874
gen 10875
gen 10876
gen 10877
gen 10878
mp 2357 10615 10879
intro 10880
= 2107 142
imp 10882 89
imp 773 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 250 10891
spec 2119 5 3047
spec 10892 1 10893
spec 5034 1 5035
mp 112 10895 4756
subst 206 0 1 3047 5054
mp 206 3047 10897
intro 10898
mp 3109 10896 10899
mp 250 10894 10900
imp 10132 89
imp 1275 206
imp 2345 89
all 10904
imp 10905 89
imp 718 10906
imp 10907 89
imp 10903 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
spec 10911 5 3047
imp 2304 10325
imp 2345 10229
all 10916
imp 10335 10255
all 10918
all 10919
spec 2315 127 3047
spec 10920 17 10921
spec 10917 5 10922
spec 10915 1 10923
mp 2111 10924 3047
mp 2311 10914 10925
intro 10926
mp 10913 3047 10927
intro 10928
gen 10929
mp 2113 3047 10930
intro 10931
dne 10932
mp 10902 3047 10933
intro 10934
gen 10935
mp 2116 10901 10936
intro 10937
dne 10938
mp 2324 3047 10939
intro 10940
imp 206 1756
* 5 0
+ 10943 1
= 10944 17
imp 10945 89
imp 317 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 250 10951
imp 10952 89
imp 10942 10953
imp 10954 89
spec 2322 0 3047
intro 5054
mp 10942 3047 10957
mp 250 3112 3047
mp 3108 10959 3143
intro 10960
dne 10961
intro 10962
mp 10952 10958 10963
intro 10964
mp 10955 10956 10965
intro 10966
mp 2324 3047 10967
intro 10968
mp 207 10941 10969
intro 10970
dne 10971
gen 10972
gen 10973
mp 2326 10881 10974
intro 10975
spec 3110 17 3111
imp 201 250
imp 3116 10978
spec 3125 208 3126
spec 10979 17 10980
spec 3133 1 3134
mp 112 10982 4756
mp 623 10981 10983
mp 2110 3047 9804
intro 10985
dne 10986
mp 773 10984 10987
mp 843 10977 10988
refl 17
law 10990
subst 1993 17 0 3047 10991
mp 9788 10989 10992
intro 10993
dne 10994
intro 10995
mp 1182 3047 10996
spec 2305 1 3047
mp 2111 10998 3047
intro 10999
intro 11000
mp 2308 10997 11001
intro 11002
intro 11003
gen 11004
gen 11005
gen 11006
gen 11007
mp 2316 10976 11008
intro 11009
+ 127 69
+ 0 70
= 11011 11012
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
spec 2203 1 3047
spec 2202 5 11020
+ 142 69
= 11022 11012
imp 11023 89
all 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
+ 142 70
= 11011 11030
imp 11031 89
all 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
+ 142 163
+ 583 330
= 11038 11039
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
+ 583 163
+ 17 330
= 11047 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
= 11038 11048
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 11055 11062
imp 11046 11063
+ 583 2237
= 11065 2248
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
= 11065 2239
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 2246 11079
imp 11072 11080
all 11081
spec 2235 1 3047
spec 2234 5 11083
spec 11082 17 11084
spec 11064 0 11085
+ 127 70
= 11022 11087
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
= 2193 11039
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11055 11101
spec 2258 1 3047
spec 2257 17 11103
spec 11102 5 11104
+ 583 6649
+ 17 1837
= 11106 11107
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11114 11055
imp 4598 11115
= 330 862
imp 11117 89
all 11118
imp 11119 89
+ 127 10012
+ 17 2596
= 11121 11122
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
imp 11129 2246
imp 11120 11130
all 11131
spec 2268 1 3047
spec 2267 127 11133
spec 11132 17 11134
spec 11116 5 11135
mp 2278 3047 3047
intro 11137
intro 11138
mp 2280 3047 11139
intro 11140
dne 11141
mp 847 3047 3047
intro 11143
intro 11144
mp 2277 11142 11145
intro 11146
dne 11147
mp 847 11136 11148
mp 2214 11149 3047
mp 11094 11105 11150
mp 11037 11086 11151
spec 2271 1 3047
spec 2270 17 11153
mp 2280 3047 6795
intro 11155
dne 11156
mp 510 11154 11157
mp 11029 11152 11158
mp 11019 11021 11159
mp 278 3047 11160
mp 847 3047 11148
imp 2439 510
imp 726 11163
all 11164
imp 11165 89
imp 4598 11166
imp 11167 89
imp 11168 89
imp 9303 11169
mp 11168 3047 3047
intro 11171
intro 11172
mp 11170 3047 11173
intro 11174
dne 11175
mp 11165 3047 3047
intro 11177
intro 11178
mp 11167 11176 11179
intro 11180
dne 11181
spec 11164 1 11182
+ 583 69
= 11184 11012
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
spec 2202 127 11020
= 11184 11030
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
+ 862 163
= 11200 11039
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
= 11200 11048
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11055 11214
imp 11207 11215
+ 869 2237
= 11217 2248
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
= 11217 2239
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 2246 11231
imp 11224 11232
all 11233
spec 2234 127 11083
spec 11234 17 11235
spec 11216 0 11236
+ 583 70
= 11022 11238
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
spec 11102 127 11104
= 10013 11122
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 11253 11055
imp 4352 11254
= 330 869
imp 11256 89
all 11257
imp 11258 89
+ 127 10033
+ 17 3681
= 11260 11261
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 11268 2246
imp 11259 11269
all 11270
spec 2267 142 11133
spec 11271 17 11272
spec 11255 127 11273
mp 726 11274 3047
+ 142 1837
= 11106 11276
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
+ 862 10012
= 11284 11122
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
+ 17 10012
+ 862 2596
= 11292 11293
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 11291 11300
+ 17 10033
= 11302 10035
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11268 11309
all 11310
spec 2258 142 3047
spec 11311 127 11312
spec 11301 17 11313
mp 11283 11314 3047
mp 10009 11275 11315
mp 11245 11246 11316
mp 11199 11237 11317
mp 510 11154 3047
mp 11029 11318 11319
mp 11191 11192 11320
mp 847 11183 11321
mp 726 11322 3047
intro 11323
intro 11324
gen 11325
mp 2283 11162 11326
intro 11327
mp 2286 11161 11328
intro 11329
intro 11330
intro 11331
gen 11332
gen 11333
gen 11334
gen 11335
mp 2295 11010 11336
intro 11337
+ 0 1245
= 2238 11339
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
+ 17 10165
= 11347 2194
imp 11348 89
all 11349
imp 11350 89
spec 11344 0 3047
+ 5 5040
= 11353 11012
spec 11349 1 3047
= 11347 1
+ 0 163
= 1 11357
= 11357 1
+ 0 1707
spec 3 1707 3047
= 11357 2
refl 11012
law 11363
subst 11362 70 1707 6709 11364
subst 11359 11360 1707 11361 11365
subst 11358 11012 1707 11366 11364
subst 5067 1707 11012 11367 6709
subst 5073 70 5 3047 5070
subst 2346 70 11012 11368 11369
+ 5 0
add0 5
law 11372
= 11347 25
refl 11353
law 11375
subst 11374 5040 0 5042 11376
subst 11356 11371 5 11373 11377
subst 11356 5 11012 11370 11378
mp 11354 11355 11379
intro 11380
mp 11351 11352 11381
intro 11382
mp 11346 3047 11383
intro 11384
gen 11385
mp 260 3047 11386
intro 11387
dne 11388
intro 11389
gen 11390
gen 11391
mp 2272 11338 11392
intro 11393
+ 127 1837
= 10001 11395
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
+ 142 2596
= 10013 11403
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
+ 862 10033
+ 583 3681
= 11411 11412
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
* 869 707
+ 583 11420
= 11421 11403
imp 11422 89
all 11423
imp 11424 89
spec 11417 69 3047
* 862 69
+ 142 11427
* 862 70
+ 127 11429
= 11428 11430
spec 11423 70 3047
= 11421 1
* 9510 5
+ 142 11434
* 869 127
* 11436 17
+ 583 11437
= 11438 1
+ 583 9510
= 11440 1
= 10001 1
+ 127 9511
* 11436 5
+ 142 11444
= 11445 1
* 17 862
* 1 11447
+ 11448 127
* 869 163
+ 142 11450
= 1 11451
= 11451 1
+ 127 11448
spec 6609 11448 6610
= 11451 143
= 11450 1
* 862 1707
* 869 6664
= 11459 1
* 1 9510
* 5 11436
= 11462 59
* 1 869
= 2596 11464
spec 66 862 3047
spec 11465 17 11466
refl 11461
law 11468
subst 11463 9510 11447 11467 11469
* 1 862
* 11471 17
* 1102 1
* 5 2596
= 11473 11474
spec 85 862 6682
spec 11475 17 11476
* 1837 17
* 10012 127
= 11479 1420
spec 11465 1 11466
refl 11478
law 11482
subst 11480 1837 11471 11481 11483
= 1 11479
* 10012 1
* 869 59
= 11486 11487
* 10033 1
* 1034 59
= 11489 11490
all 11491
spec 86 862 3047
spec 11492 1 11493
spec 11488 17 11494
subst 11485 11478 11458 11495 11483
subst 11460 11478 11472 11484 11496
subst 11460 11472 11461 11477 11497
subst 11460 11461 11448 11470 11498
= 11450 2596
refl 11429
law 11501
subst 11500 70 1707 6709 11502
subst 11457 11458 11448 11499 11503
refl 11430
law 11505
subst 11456 11429 11448 11504 11506
subst 11453 11454 11449 11455 11507
subst 11452 11430 11449 11508 11506
= 11445 143
= 11444 1
* 11447 1
* 127 869
* 11513 5
= 11514 1
* 17 11471
* 127 1102
= 11517 1
* 1707 862
spec 6723 862 6724
* 70 862
* 163 869
= 11522 11464
refl 11521
law 11524
subst 11523 70 1707 6709 11525
= 1 11522
spec 6735 862 6738
subst 11527 11521 11516 11528 11525
subst 11518 11521 11519 11526 11529
subst 11518 11519 11448 11520 11530
* 17 1837
* 127 10012
= 11533 330
refl 11532
law 11535
subst 11534 1837 11471 11481 11536
* 11513 1
* 127 2596
= 11538 11539
spec 6736 862 6737
spec 11540 1 11541
subst 11515 11532 11516 11537 11542
subst 11515 11516 11448 11531 11543
= 11444 64
refl 9511
law 11546
subst 11545 9510 11447 11467 11547
subst 11511 11512 11448 11544 11548
refl 11443
law 11550
subst 11510 9511 11448 11549 11551
subst 11446 11454 11449 11455 11552
subst 11446 11449 11430 11509 11553
+ 142 64
= 10001 11555
= 1 11436
refl 9510
law 11558
subst 11557 9510 583 3047 11559
refl 2207
law 11561
subst 11556 583 9510 11560 11562
subst 11442 11443 11430 11554 11563
subst 11441 2207 11430 11564 3047
+ 583 1707
= 11438 11566
refl 11435
law 11568
subst 11567 9510 583 3047 11569
subst 11439 2206 11430 11565 11570
* 5 11447
+ 11572 142
= 1 11438
+ 142 11572
spec 5276 11572 5277
= 11438 1673
= 11437 1
* 11447 5
* 11513 17
= 11580 1
* 17 1350
* 17 869
* 127 11583
= 11584 1
* 8701 862
= 6713 6743
spec 8718 17 8719
spec 11587 862 11588
* 69 862
* 707 869
= 11591 11464
refl 11590
law 11593
subst 11592 69 8701 9180 11594
= 1 11591
= 1565 6653
spec 6736 5 6737
spec 11597 862 11598
subst 11596 11590 11582 11599 11594
subst 11585 11590 11586 11595 11600
subst 11585 11586 11572 11589 11601
* 17 6649
* 869 17
* 127 11604
= 11605 330
spec 11465 5 11466
refl 11603
law 11608
subst 11606 6649 1350 11607 11609
spec 11540 5 11541
subst 11581 11603 11582 11610 11611
subst 11581 11582 11572 11602 11612
= 11437 1707
refl 11434
law 11615
subst 11614 9510 11447 11467 11616
subst 11578 11579 11572 11613 11617
subst 11577 11434 11572 11618 11569
subst 11439 11575 11573 11576 11619
subst 11574 11435 11573 11620 11569
= 11421 1673
= 11420 1
* 862 8701
* 869 2459
= 11625 1
* 5 9510
* 17 11436
= 11628 70
refl 11627
law 11630
subst 11629 9510 11447 11467 11631
* 1350 17
* 11583 1
* 17 2596
= 11634 11635
spec 8718 862 8719
spec 11636 17 11637
* 6649 17
* 11604 127
= 11640 1420
refl 11639
law 11642
subst 11641 6649 1350 11607 11643
= 1 11640
* 11604 1
* 869 70
= 11646 11647
spec 11492 5 11493
spec 11648 17 11649
subst 11645 11639 11624 11650 11643
subst 11626 11639 11633 11644 11651
subst 11626 11633 11627 11638 11652
subst 11626 11627 11572 11632 11653
= 11420 2596
refl 11427
law 11656
subst 11655 69 8701 9180 11657
subst 11623 11624 11572 11654 11658
refl 11428
law 11660
subst 11622 11427 11572 11659 11661
subst 11433 11575 11573 11576 11662
subst 11433 11573 11435 11621 11663
subst 11433 11435 11430 11571 11664
mp 11431 11432 11665
intro 11666
mp 11425 11426 11667
intro 11668
mp 11419 3047 11669
intro 11670
gen 11671
mp 2210 3047 11672
intro 11673
dne 11674
mp 11410 3047 11675
intro 11676
gen 11677
mp 2213 3047 11678
intro 11679
dne 11680
mp 11402 3047 11681
intro 11682
gen 11683
mp 2262 3047 11684
intro 11685
dne 11686
intro 11687
intro 11688
gen 11689
gen 11690
gen 11691
gen 11692
mp 2269 11394 11693
intro 11694
spec 10007 1 3047
= 2239 2238
spec 9995 5 3047
+ 142 9503
= 1 11699
refl 2238
law 11701
subst 11700 2238 2239 3047 11702
mp 11697 11698 11703
intro 11704
mp 9997 11696 11705
intro 11706
mp 10009 3047 11707
intro 11708
gen 11709
mp 2242 3047 11710
intro 11711
dne 11712
mp 10000 3047 11713
intro 11714
gen 11715
mp 2245 3047 11716
intro 11717
dne 11718
intro 11719
gen 11720
gen 11721
gen 11722
mp 2259 11695 11723
intro 11724
= 11106 11395
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
= 11284 11403
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
+ 869 10033
= 11740 11412
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
+ 1034 8394
+ 862 4298
= 11748 11749
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
all 11754
imp 11755 89
* 1034 148
+ 869 11757
= 11758 11412
imp 11759 89
all 11760
imp 11761 89
spec 11754 150 3047
* 869 150
+ 862 11764
* 869 25
+ 142 11766
= 11765 11767
spec 11760 25 3047
= 11758 1
+ 862 11436
+ 11771 10012
* 1034 142
+ 869 11773
* 1034 17
+ 11774 11775
= 11776 1
+ 583 11604
+ 11778 10012
+ 862 10494
+ 11780 11775
= 11781 1
+ 10013 11604
+ 862 11775
+ 11784 10494
= 11785 1
+ 11403 11604
+ 583 10033
+ 11788 10494
= 11789 1
+ 11583 142
+ 11464 11791
* 1034 150
+ 583 11793
= 1 11794
= 11794 1
+ 11464 11583
+ 142 11797
* 127 1034
+ 1277 11799
+ 583 11800
= 11801 1
+ 142 11583
+ 11464 11803
+ 583 11799
+ 1277 11805
+ 1277 1
= 11806 11807
spec 5276 11583 5277
refl 11804
law 11810
subst 11808 11803 11791 11809 11811
+ 583 11807
+ 1277 1673
= 11813 11814
+ 862 8
+ 5 1786
= 11816 11817
all 11818
spec 34 142 3047
spec 11819 11464 11820
spec 11815 11583 11821
subst 11802 11804 11792 11812 11822
= 11794 1673
= 11793 1
* 869 42
+ 5 127
* 1034 11827
= 11828 1
+ 2596 11604
+ 10033 10494
= 11831 1
+ 11464 11604
+ 1277 10494
= 11834 11807
* 1 1034
= 3681 11836
spec 66 869 3047
spec 11837 17 11838
refl 11833
law 11840
subst 11835 11604 11583 11839 11841
+ 1 10494
= 11831 11843
spec 11837 1 11838
refl 11830
law 11846
subst 11844 2596 11464 11845 11847
subst 11832 11833 11797 11842 11848
* 1034 8
+ 10033 3681
= 11850 11851
* 1067 8
+ 8394 4298
= 11853 11854
all 11855
spec 74 869 3047
spec 11856 1 11857
spec 11852 17 11858
subst 11829 11830 11797 11849 11859
= 11793 3681
+ 1 127
= 128 11862
spec 15 17 3047
spec 11863 1 11864
refl 11766
law 11866
subst 11861 25 42 11865 11867
subst 11825 11826 11797 11860 11868
refl 11767
law 11870
subst 11824 11766 11797 11869 11871
subst 11796 11798 11792 11823 11872
subst 11795 11767 11792 11873 11871
+ 11464 142
+ 11875 11583
+ 1277 583
+ 11877 11799
= 11878 1
+ 11877 1
= 11880 11814
* 17 1067
+ 11882 5
+ 11883 1
+ 11882 8
= 11884 11885
all 11886
spec 23 11464 3047
spec 11887 142 11888
spec 11881 11583 11889
subst 11879 11804 11792 11812 11890
+ 11875 11604
+ 11877 10494
= 11893 11880
refl 11892
law 11895
subst 11894 11604 11583 11839 11896
= 11789 11843
= 11788 1
+ 142 11464
spec 5276 11464 5277
= 11788 1673
refl 11403
law 11903
subst 11902 2596 11464 11845 11904
subst 11899 11900 11875 11901 11905
refl 11787
law 11907
subst 11898 11403 11875 11906 11908
subst 11790 11892 11876 11897 11909
subst 11790 11876 11792 11891 11910
subst 11790 11792 11767 11874 11911
= 11785 11843
refl 11783
law 11914
subst 11913 10013 11403 3047 11915
subst 11786 11787 11767 11912 11916
+ 11583 583
+ 1102 11918
= 1 11785
+ 1102 583
+ 11921 11583
* 17 1034
+ 11923 862
+ 11924 11799
= 11925 1
+ 583 11583
+ 1102 11927
+ 862 11799
+ 11923 11929
+ 11923 1
= 11930 11931
+ 1 862
= 1786 11933
spec 15 583 3047
spec 11934 11583 11935
refl 11928
law 11937
subst 11932 11927 11918 11936 11938
+ 11924 1
+ 11923 1786
= 11940 11941
* 127 1067
+ 11943 5
+ 11944 1
+ 11943 8
= 11945 11946
all 11947
spec 23 1102 3047
spec 11948 583 11949
spec 11942 11583 11950
subst 11926 11928 11919 11939 11951
+ 11921 11604
+ 11924 10494
= 11954 11940
refl 11953
law 11956
subst 11955 11604 11583 11839 11957
= 11784 1
+ 583 1102
spec 11934 1102 11935
= 11784 1786
spec 11837 5 11838
refl 10013
law 11964
subst 11962 10012 1102 11963 11965
subst 11959 11960 11921 11961 11966
subst 11913 10013 11921 11967 11915
subst 11786 11953 11922 11958 11968
subst 11786 11922 11919 11952 11969
subst 11920 11783 11919 11970 11915
+ 11918 1102
+ 11799 862
+ 11973 11923
= 11974 1
+ 11583 11921
+ 11799 11931
+ 11799 1
+ 11923 11978
= 11977 11979
* 142 1067
+ 11981 8
+ 11981 1
+ 5 11983
= 11982 11984
all 11985
spec 34 11583 3047
spec 11986 1102 11987
spec 11980 583 11988
+ 11583 11960
+ 862 11923
+ 11799 11991
= 11992 11978
refl 11990
law 11994
subst 11993 11960 11921 11961 11995
+ 11973 1
+ 11799 1786
= 11997 11998
+ 11981 5
+ 12000 1
= 12001 11982
all 12002
spec 23 11583 3047
spec 12003 583 12004
spec 11999 1102 12005
subst 11975 11990 11976 11996 12006
subst 11975 11976 11919 11989 12007
+ 11918 10012
+ 11973 11775
= 12010 11997
refl 12009
law 12012
subst 12011 10012 1102 11963 12013
+ 1 11775
= 11781 12015
= 11780 1
= 11780 1786
refl 11778
law 12019
subst 12018 11604 11583 11839 12020
subst 12017 11927 11918 11936 12021
refl 11779
law 12023
subst 12016 11778 11918 12022 12024
subst 11782 12009 11972 12014 12025
subst 11782 11972 11919 12008 12026
subst 11782 11919 11783 11971 12027
subst 11782 11783 11767 11917 12028
= 11776 12015
refl 11772
law 12031
subst 12030 11771 11778 3047 12032
subst 11777 11779 11767 12029 12033
+ 11513 862
+ 1102 12035
= 1 11776
+ 12035 1102
* 142 1034
+ 12039 869
+ 12040 11923
= 12041 1
+ 1102 862
+ 11513 12043
+ 12039 11931
+ 12039 1
+ 11923 12046
= 12045 12047
* 583 1067
+ 12049 8
+ 12049 1
+ 5 12051
= 12050 12052
all 12053
spec 34 11513 3047
spec 12054 1102 12055
spec 12048 862 12056
+ 862 1102
+ 11513 12058
+ 869 11923
+ 12039 12060
= 12061 12046
+ 1 869
= 2551 12063
spec 15 862 3047
spec 12064 1102 12065
refl 12059
law 12067
subst 12062 12058 12043 12066 12068
+ 12040 1
+ 12039 2551
= 12070 12071
+ 12049 5
+ 12073 1
= 12074 12050
all 12075
spec 23 11513 3047
spec 12076 862 12077
spec 12072 1102 12078
subst 12042 12059 12044 12069 12079
subst 12042 12044 12036 12057 12080
+ 12035 10012
+ 12040 11775
= 12083 12070
refl 12082
law 12085
subst 12084 10012 1102 11963 12086
= 11774 1
+ 862 11513
spec 12064 11513 12065
= 11774 2551
spec 11837 127 11838
refl 11771
law 12093
subst 12091 11436 11513 12092 12094
subst 12088 12089 12035 12090 12095
subst 12030 11771 12035 12096 12032
subst 11777 12082 12038 12087 12097
subst 11777 12038 12036 12081 12098
subst 12037 11772 12036 12099 12032
+ 1102 11513
+ 862 12101
+ 11923 12039
+ 869 12103
= 12104 1
+ 1102 12089
+ 869 12039
+ 11923 12107
= 12108 11931
refl 12106
law 12110
subst 12109 12089 12035 12090 12111
+ 869 11931
+ 11923 2551
= 12113 12114
+ 1034 8
+ 5 3630
= 12116 12117
all 12118
spec 34 862 3047
spec 12119 1102 12120
spec 12115 11513 12121
subst 12105 12106 12036 12112 12122
= 11758 2551
= 11757 1
* 869 11827
* 1034 5266
= 12127 1
+ 10012 11436
+ 11775 11773
= 12130 1
+ 1102 11436
+ 11923 11773
= 12133 11931
refl 12132
law 12135
subst 12134 11436 11513 12092 12136
+ 1 11773
= 12130 12138
refl 12129
law 12140
subst 12139 10012 1102 11963 12141
subst 12131 12132 12101 12137 12142
* 1034 25
+ 11775 3681
= 12144 12145
spec 11856 5 11857
spec 12146 127 12147
subst 12128 12129 12101 12143 12148
= 11757 3681
spec 6609 5 6610
refl 11764
law 12152
subst 12150 150 11827 12151 12153
subst 12125 12126 12101 12149 12154
refl 11765
law 12156
subst 12124 11764 12101 12155 12157
subst 11770 12102 12036 12123 12158
subst 11770 12036 11772 12100 12159
subst 11770 11772 11767 12034 12160
mp 11768 11769 12161
intro 12162
mp 11762 11763 12163
intro 12164
mp 11756 3047 12165
intro 12166
gen 12167
mp 11406 3047 12168
intro 12169
dne 12170
mp 11747 3047 12171
intro 12172
gen 12173
mp 11409 3047 12174
intro 12175
dne 12176
mp 11739 3047 12177
intro 12178
gen 12179
mp 2210 3047 12180
intro 12181
dne 12182
mp 11732 3047 12183
intro 12184
gen 12185
mp 2213 3047 12186
intro 12187
dne 12188
intro 12189
intro 12190
gen 12191
gen 12192
gen 12193
gen 12194
mp 2236 11725 12195
intro 12196
+ 127 161
= 1245 12198
imp 12199 89
all 12200
imp 12201 89
= 1245 161
imp 12203 89
all 12204
imp 12205 89
+ 142 5
= 1612 12207
imp 12208 89
all 12209
imp 12210 89
imp 12211 4348
imp 1616 12212
= 1837 18
imp 12214 89
all 12215
imp 12216 89
imp 12217 4628
imp 1880 12218
all 12219
spec 2191 127 3047
spec 12220 17 12221
spec 12213 163 12222
= 163 163
spec 12204 5 3047
refl 163
law 12226
mp 12224 12225 12227
intro 12228
mp 12206 12223 12229
= 330 2193
spec 12200 1 3047
= 2237 1
= 1 12198
refl 2193
law 12235
subst 12234 2193 2194 3047 12236
+ 0 2237
= 1 12238
= 12238 1
+ 0 1420
spec 3 1420 3047
= 12238 2
refl 2194
law 12244
subst 12243 330 1420 6688 12245
subst 12240 12241 1420 12242 12246
subst 12239 2194 1420 12247 12245
subst 12233 1420 2194 12248 6688
subst 12233 2194 2193 12237 12249
mp 12231 12232 12250
intro 12251
mp 12202 12230 12252
mp 2263 3047 12253
intro 12254
gen 12255
mp 2197 3047 12256
intro 12257
dne 12258
mp 334 3047 12259
intro 12260
gen 12261
mp 2200 3047 12262
intro 12263
dne 12264
intro 12265
gen 12266
gen 12267
mp 2204 12197 12268
intro 12269
+ 5 17
= 330 12271
imp 12272 89
all 12273
imp 12274 89
= 1245 17
imp 12276 89
all 12277
imp 12278 89
= 1245 18
imp 12280 89
all 12281
imp 12282 89
imp 12283 1249
imp 12279 12284
= 1612 18
imp 12286 89
all 12287
imp 12288 89
imp 12289 1616
imp 1718 12290
all 12291
spec 2186 17 3047
spec 12292 1 12293
spec 12285 5 12294
mp 338 12295 3047
spec 10288 1 10289
subst 1249 8 13 12297 3047
mp 12275 12296 12298
intro 12299
intro 12300
gen 12301
gen 12302
gen 12303
mp 2192 12270 12304
intro 12305
= 1245 2650
imp 12307 89
all 12308
= 1612 127
imp 12310 89
all 12311
imp 12312 89
+ 5195 1
= 12314 142
imp 12315 89
all 12316
imp 12317 89
spec 102 142 3047
subst 1880 0 17 10992 12319
intro 12320
= 128 0
imp 12322 89
all 12323
imp 12324 89
spec 2095 17 3047
+ 0 142
= 5282 12327
imp 12328 89
all 12329
imp 12330 89
+ 12207 1
+ 0 5
= 12332 12333
imp 12334 89
all 12335
imp 12336 89
= 143 0
imp 12338 89
all 12339
imp 12340 89
imp 12337 12341
+ 825 1
= 12343 18
imp 12344 89
all 12345
imp 12346 89
= 1673 17
imp 12348 89
all 12349
imp 12350 89
imp 12347 12351
all 12352
spec 181 17 3047
spec 12353 0 12354
spec 12342 127 12355
= 12314 12327
imp 12357 89
all 12358
imp 12359 89
= 5296 7354
imp 12361 89
all 12362
imp 12363 89
+ 7354 1
= 12365 5
imp 12366 89
all 12367
imp 12368 89
imp 12369 5300
imp 12364 12370
+ 0 127
+ 583 862
+ 12373 1
= 12374 17
imp 12375 89
all 12376
imp 12377 89
= 12374 5
imp 12379 89
all 12380
imp 12381 89
imp 123 12382
imp 12378 12383
all 12384
spec 140 5316 3047
spec 12385 2650 12386
spec 12371 12372 12387
mp 5286 12388 6615
= 143 12327
imp 12390 89
all 12391
imp 12392 89
= 12365 583
imp 12394 89
all 12395
imp 12396 89
= 1673 5
imp 12398 89
all 12399
imp 12400 89
imp 12401 12369
imp 12397 12402
+ 862 583
+ 12404 1
= 12405 17
imp 12406 89
all 12407
imp 12408 89
= 12405 5
imp 12410 89
all 12411
imp 12412 89
imp 123 12413
imp 12409 12414
all 12415
spec 140 2650 3047
spec 12416 127 12417
spec 12403 12372 12418
mp 12318 12419 3047
= 127 12372
imp 3862 12401
spec 125 127 3047
spec 12422 12372 12423
= 1 12327
spec 3 127 3047
refl 12372
law 12427
subst 12425 12372 127 12426 12428
mp 12421 12424 12429
mp 12393 12420 12430
mp 12360 12389 12431
mp 12331 12356 12432
mp 12325 12326 12433
mp 1181 12321 12434
intro 12435
= 10430 142
imp 12437 89
all 12438
imp 12439 89
= 12314 2205
imp 12441 89
all 12442
imp 12443 89
= 12365 9510
imp 12445 89
all 12446
imp 12447 89
+ 9510 1
= 12449 5
imp 12450 89
all 12451
imp 12452 89
imp 12453 12369
imp 12448 12454
spec 12416 1245 12417
spec 12455 127 12456
= 2650 1245
= 5195 1
imp 12459 12369
spec 125 2650 3047
spec 12460 1245 12461
= 1 2205
refl 1245
law 12464
subst 12463 1245 2650 3047 12465
mp 12458 12462 12466
mp 12444 12457 12467
= 10218 142
imp 12469 89
all 12470
imp 12471 89
= 10430 9503
imp 12473 89
all 12474
imp 12475 89
= 12449 8522
imp 12477 89
all 12478
imp 12479 89
+ 8522 1
= 12481 5
imp 12482 89
all 12483
imp 12484 89
imp 12485 12453
imp 12480 12486
+ 11436 1
= 12488 17
imp 12489 89
all 12490
imp 12491 89
= 12488 5
imp 12493 89
all 12494
imp 12495 89
imp 123 12496
imp 12492 12497
all 12498
spec 140 1245 3047
spec 12499 2237 12500
spec 12487 127 12501
= 1673 583
imp 12503 89
all 12504
imp 12505 89
= 1786 862
imp 12507 89
all 12508
imp 12509 89
= 12449 6649
imp 12511 89
all 12512
imp 12513 89
imp 123 12514
imp 12510 12515
= 2551 869
imp 12517 89
all 12518
imp 12519 89
+ 11604 1
= 12521 10012
imp 12522 89
all 12523
imp 12524 89
imp 123 12525
imp 12520 12526
all 12527
= 3630 127
imp 12529 89
all 12530
imp 12531 89
+ 11775 1
= 12533 163
imp 12534 89
all 12535
imp 12536 89
imp 123 12537
imp 12532 12538
all 12539
all 12540
spec 172 142 3047
spec 12541 142 12542
spec 12528 1 12543
spec 12516 5 12544
spec 107 142 3047
mp 12506 12545 12546
imp 648 644
spec 221 5 3047
spec 12548 1 12549
mp 215 12550 3047
mp 219 12547 12551
mp 12476 12502 12552
= 2237 127
= 9503 1
imp 12555 12485
spec 125 2237 3047
spec 12556 127 12557
mp 12554 12558 3047
mp 12472 12553 12559
mp 12440 12468 12560
mp 12318 12436 12561
mp 12313 3047 12562
intro 12563
= 1837 142
imp 12565 89
all 12566
imp 12567 89
spec 12566 1 3047
= 9993 5195
+ 1 6649
= 12571 6608
= 6649 142
imp 12572 12573
+ 1 11604
= 12575 13
= 11604 5
imp 12576 12577
all 12578
spec 46 1612 3047
spec 12579 127 12580
spec 12574 142 12581
= 11106 1
+ 9503 1612
+ 8522 6649
= 12585 1
* 583 25
* 862 150
= 12588 1
= 12588 1837
refl 12587
law 12591
subst 12590 25 5 3047 12592
subst 12589 2205 5195 3047 12593
= 1 12588
* 862 128
+ 8522 1837
= 12596 12597
* 869 8
+ 10012 2596
= 12599 12600
all 12601
spec 74 583 3047
spec 12602 17 12603
spec 12598 1 12604
subst 12595 12587 12584 12605 12592
subst 12586 12587 5195 12594 12606
= 11106 12571
= 1 8522
refl 9503
law 12610
subst 12609 9503 142 3047 12611
refl 9993
law 12613
subst 12608 142 9503 12612 12614
subst 12583 12584 5195 12607 12615
mp 12570 12582 12616
mp 12310 12569 12617
intro 12618
mp 12568 3047 12619
intro 12620
gen 12621
mp 122 3047 12622
intro 12623
dne 12624
mp 12313 3047 12625
intro 12626
mp 215 12564 12627
intro 12628
dne 12629
mp 12313 3047 12630
intro 12631
gen 12632
mp 12309 3047 12633
intro 12634
dne 12635
mp 12279 3047 12636
intro 12637
gen 12638
mp 333 3047 12639
intro 12640
dne 12641
intro 12642
intro 12643
gen 12644
gen 12645
gen 12646
mp 2187 12306 12647
intro 12648
mp 2162 3047 3047
intro 12650
intro 12651
mp 2164 3047 12652
intro 12653
dne 12654
mp 278 3047 3047
intro 12656
intro 12657
mp 2161 12655 12658
intro 12659
dne 12660
mp 278 3047 12661
mp 2164 3047 6795
intro 12663
dne 12664
mp 510 3047 12665
imp 847 510
imp 726 12667
all 12668
imp 12669 89
imp 9186 12670
imp 12671 89
imp 12672 89
imp 9303 12673
mp 12672 3047 3047
intro 12675
intro 12676
mp 12674 3047 12677
intro 12678
dne 12679
mp 12669 3047 3047
intro 12681
intro 12682
mp 12671 12680 12683
intro 12684
dne 12685
spec 12668 1 12686
mp 847 12687 3047
mp 510 12688 3047
intro 12689
intro 12690
gen 12691
mp 2168 12666 12692
intro 12693
mp 2171 12662 12694
intro 12695
intro 12696
gen 12697
gen 12698
gen 12699
mp 2178 12649 12700
intro 12701
imp 2133 89
all 12703
imp 12704 89
imp 10215 89
all 12706
imp 12707 89
spec 12706 1 3047
imp 2304 10215
imp 2345 10241
all 12711
imp 10335 10267
all 12713
all 12714
spec 2137 127 3047
spec 12715 17 12716
spec 12712 5 12717
spec 12710 1 12718
mp 2111 12719 3047
mp 2133 12709 12720
intro 12721
mp 12708 3047 12722
intro 12723
gen 12724
mp 2113 3047 12725
intro 12726
dne 12727
mp 12705 3047 12728
intro 12729
gen 12730
mp 2116 10901 12731
intro 12732
dne 12733
mp 2154 3047 12734
intro 12735
= 5 5
imp 206 12737
+ 59 17
= 12739 17
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
imp 201 12744
imp 12745 89
imp 250 12746
imp 12747 89
imp 12738 12748
imp 12749 89
spec 2152 5 3047
intro 6819
mp 12738 3047 12752
mp 12747 12753 10963
intro 12754
mp 12750 12751 12755
intro 12756
mp 2154 3047 12757
intro 12758
mp 207 12736 12759
intro 12760
dne 12761
gen 12762
gen 12763
mp 2156 12702 12764
intro 12765
mp 2121 3047 10996
mp 773 3047 10987
spec 2124 5 3047
mp 2110 3047 10350
intro 12770
dne 12771
mp 2108 12769 12772
intro 12773
mp 2126 12768 12774
intro 12775
intro 12776
mp 2130 12767 12777
intro 12778
intro 12779
gen 12780
gen 12781
gen 12782
gen 12783
mp 2138 12766 12784
intro 12785
spec 697 1 3047
mp 250 12787 3047
imp 10126 89
all 12789
imp 12790 89
imp 10139 89
all 12792
imp 12793 89
subst 515 5 208 3047 6819
+ 10697 5
= 12796 142
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
imp 4730 12801
imp 12802 89
imp 12803 89
all 12804
spec 675 1 3047
spec 674 17 12806
+ 4561 1
= 12808 583
imp 12809 89
imp 9771 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
= 7 908
imp 12819 89
all 12820
imp 12821 89
+ 913 1
= 12823 862
imp 12824 89
imp 12822 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
all 12831
imp 12832 89
spec 12831 1 3047
imp 931 12798
imp 12835 89
spec 12813 5 3047
mp 931 3047 3047
mp 12797 12838 3047
intro 12839
mp 12836 12837 12840
intro 12841
mp 12815 12834 12842
intro 12843
mp 12833 3047 12844
intro 12845
gen 12846
mp 12799 3047 12847
intro 12848
dne 12849
intro 12850
mp 12800 3047 3047
intro 12852
intro 12853
mp 12802 3047 12854
intro 12855
dne 12856
mp 12800 12851 12857
intro 12858
mp 4730 3047 3047
intro 12860
intro 12861
mp 12802 3047 12862
intro 12863
dne 12864
mp 4730 12859 12865
intro 12866
mp 12803 12867 3047
mp 12818 3047 12868
intro 12869
gen 12870
mp 12805 12807 12871
intro 12872
dne 12873
subst 12794 208 5 12795 12874
mp 12791 3047 12875
intro 12876
gen 12877
mp 211 12788 12878
intro 12879
dne 12880
intro 12881
gen 12882
gen 12883
mp 2120 12786 12884
intro 12885
mp 102 3047 9616
spec 92 1 3047
mp 92 3047 12888
intro 3047
intro 12890
gen 12891
mp 2099 12889 12892
intro 12893
mp 2102 12887 12894
intro 12895
gen 12896
mp 2106 12886 12897
intro 12898
spec 229 1 3047
spec 228 0 12900
mp 2094 12901 3047
mp 112 12902 4756
intro 12903
gen 12904
mp 2096 12899 12905
intro 12906
imp 2628 2590
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 12912 2604
imp 12913 89
imp 12914 89
imp 2753 12915
imp 12916 89
imp 12917 89
imp 2613 12918
imp 12919 89
imp 2549 1792
imp 3584 2755
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 12926 2763
imp 12927 89
imp 12928 89
imp 12921 12929
imp 12930 89
imp 12931 89
imp 3569 12932
imp 12933 89
= 17 142
imp 12934 12935
imp 12920 12936
imp 6218 8875
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
= 3681 127
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
imp 3260 12947
imp 3679 12948
imp 12949 89
imp 12942 12950
imp 12951 89
imp 12952 89
imp 6922 12953
imp 12954 89
imp 12955 89
imp 6202 12956
imp 12957 89
imp 3722 3254
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 4399
imp 12964 89
imp 12965 89
imp 3252 12966
imp 12967 89
imp 12968 89
imp 3707 12969
imp 12970 89
imp 12971 1893
imp 12958 12972
all 12973
imp 4288 3190
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 12979 4451
imp 12980 89
imp 12981 89
imp 3188 12982
imp 12983 89
imp 12984 89
imp 4257 12985
imp 12986 89
imp 12987 10435
imp 7512 12988
all 12989
all 12990
imp 3160 1275
= 1420 1067
imp 12993 89
imp 5592 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
= 5606 127
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 3169 13004
imp 5604 13005
imp 13006 89
imp 12999 13007
imp 13008 89
imp 13009 89
imp 12992 13010
imp 13011 89
imp 13012 89
imp 5559 13013
imp 13014 89
imp 5690 3163
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
imp 13020 7056
imp 13021 89
imp 13022 89
imp 3468 13023
imp 13024 89
imp 13025 89
imp 5676 13026
imp 13027 89
imp 13028 1893
imp 13015 13029
all 13030
all 13031
all 13032
imp 5770 1826
imp 13034 89
imp 13035 89
all 13036
imp 13037 89
= 5784 127
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
imp 1836 13043
imp 5782 13044
imp 13045 89
imp 13038 13046
imp 13047 89
imp 13048 89
imp 1793 13049
imp 13050 89
imp 13051 89
imp 5736 13052
imp 13053 89
imp 5884 1893
imp 13054 13055
all 13056
all 13057
all 13058
all 13059
spec 1900 583 3047
spec 13060 142 13061
spec 13033 5 13062
spec 12991 1 13063
spec 12974 127 13064
spec 12937 17 13065
mp 1892 13066 3047
mp 1853 13067 3047
mp 10178 3047 13068
intro 13069
gen 13070
mp 2083 3047 13071
intro 13072
dne 13073
intro 13074
gen 13075
intro 13076
gen 13077
gen 13078
gen 13079
gen 13080
mp 2091 12907 13081
intro 13082
imp 1915 89
imp 2077 13084
spec 2075 1 3047
spec 2074 5 13086
mp 287 13087 3047
mp 309 13088 3047
mp 2077 3047 3047
intro 13090
intro 13091
mp 13085 13089 13092
intro 13093
dne 13094
mp 278 13095 3047
intro 13096
intro 13097
intro 13098
gen 13099
gen 13100
mp 2081 13083 13101
intro 13102
imp 2028 1117
all 13104
all 13105
imp 13106 2047
imp 13107 89
imp 13108 89
imp 563 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
all 13115
imp 13116 89
imp 13117 278
all 13118
imp 13119 2067
imp 2067 13119
imp 13121 89
imp 13120 13122
imp 2028 1292
all 13124
all 13125
imp 13126 2047
imp 13127 89
imp 13128 89
imp 563 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 13137 278
all 13138
imp 2012 250
all 13140
imp 13139 13141
imp 13141 13139
imp 13143 89
imp 13142 13144
imp 13145 89
imp 207 13146
imp 1999 13147
imp 1232 278
all 13149
imp 1869 1234
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 1244 1881
imp 1835 13156
imp 13157 89
imp 13155 13158
imp 13159 89
imp 13160 89
imp 1182 13161
imp 13162 89
imp 13163 89
imp 1854 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 2957 13169
imp 13170 3016
imp 13171 89
imp 13172 136
all 13173
imp 13150 13174
imp 13174 13150
imp 13176 89
imp 13175 13177
imp 13178 89
imp 207 13179
imp 2006 13180
all 13181
spec 2023 5 3047
spec 13182 51 13183
spec 13148 1 13184
mp 521 13185 3047
mp 207 13186 3047
mp 13120 3047 3047
intro 13188
intro 13189
mp 13123 13187 13190
intro 13191
dne 13192
= 3508 2033
imp 13194 89
all 13195
imp 13196 89
+ 2038 583
= 17 13198
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
imp 13197 13203
imp 13204 89
imp 13205 89
imp 13106 13206
imp 13207 89
imp 13208 89
imp 563 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
= 435 2033
imp 13218 89
all 13219
imp 13220 89
+ 2038 142
= 17 13222
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
imp 13221 13227
imp 13228 89
imp 13229 89
imp 13126 13230
imp 13231 89
imp 13232 89
imp 563 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
imp 13137 119
imp 13241 13242
imp 2028 1202
all 13244
all 13245
imp 13246 13230
imp 13247 89
imp 13248 89
imp 563 13249
imp 13250 89
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
imp 13246 2047
imp 13258 89
imp 13259 89
imp 563 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13268 119
imp 13257 13269
all 13270
imp 1598 1444
imp 13272 89
imp 13273 89
imp 563 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
all 13280
imp 13281 89
imp 1609 119
imp 13282 13283
all 13284
all 13285
spec 1460 17 3047
spec 13286 51 13287
spec 13271 1 13288
spec 13243 17 13289
mp 13117 13290 3047
spec 2058 17 3047
mp 13217 13291 13292
subst 281 1 17 13293 3142
subst 510 17 1 13294 3047
intro 13295
gen 13296
mp 13119 13193 13297
intro 13298
mp 2068 3047 13299
imp 2028 1365
all 13301
all 13302
imp 13303 13230
imp 13304 89
imp 13305 89
imp 563 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
mp 13121 3047 3047
intro 13315
intro 13316
mp 13123 13187 13317
intro 13318
dne 13319
mp 2067 13320 3047
spec 13118 5 13321
spec 2058 5 3047
mp 13314 13322 13323
intro 13324
mp 2069 13300 13325
intro 13326
intro 13327
intro 13328
gen 13329
gen 13330
mp 2076 13103 13331
intro 13332
imp 13303 2047
imp 13334 89
imp 13335 89
imp 563 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
spec 56 1 3047
s 6714
+ 13346 1
= 13347 2033
imp 13348 89
all 13349
imp 13350 89
+ 2038 6714
= 17 13352
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
imp 13351 13357
imp 13358 89
imp 13359 89
imp 13303 13360
imp 13361 89
imp 13362 89
imp 563 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 1392 13371
spec 1174 1 3047
spec 1173 0 13373
spec 13372 51 13374
spec 618 1 3047
mp 618 13375 13376
subst 13344 55 1 13345 13377
gen 13378
mp 2059 13333 13379
intro 13380
imp 3013 980
spec 13382 1 3047
mp 2007 3047 3047
intro 13384
intro 13385
mp 2011 3047 13386
intro 13387
dne 13388
mp 2006 13389 3047
mp 1939 13383 13390
intro 13391
gen 13392
intro 13393
imp 2868 278
all 13395
imp 13169 980
all 13397
imp 13396 13398
imp 13398 13396
imp 13400 89
imp 13399 13401
imp 13402 89
imp 207 13403
imp 1243 13404
imp 1609 278
all 13406
imp 2789 1234
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 1244 2638
imp 2537 13413
imp 13414 89
imp 13412 13415
imp 13416 89
imp 13417 89
imp 1182 13418
imp 13419 89
imp 13420 89
imp 2775 13421
imp 13422 89
imp 13423 89
all 13424
imp 13425 89
imp 13426 136
all 13427
imp 13407 13428
imp 13428 13407
imp 13430 89
imp 13429 13431
imp 13432 89
imp 207 13433
imp 1578 13434
all 13435
spec 1950 17 3047
spec 13436 5 13437
spec 13405 1 13438
mp 1317 13439 5029
mp 207 13440 3047
mp 1942 3047 3047
intro 13442
intro 13443
mp 1945 13441 13444
intro 13445
dne 13446
mp 1919 13447 3047
mp 1941 13394 13448
intro 13449
mp 2015 3047 13450
mp 1943 3047 3047
intro 13452
intro 13453
mp 1945 13441 13454
intro 13455
dne 13456
imp 3018 89
all 13458
imp 1306 1871
imp 13460 89
imp 13461 89
all 13462
imp 13463 89
imp 1836 1319
imp 1317 13465
imp 13466 89
imp 13464 13467
imp 13468 89
imp 13469 89
imp 1855 13470
imp 13471 89
imp 13472 89
imp 1274 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
imp 521 13478
imp 13479 1337
imp 13480 89
imp 13481 89
all 13482
imp 13483 89
spec 1343 5 3047
spec 13484 127 13485
imp 2972 1308
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 13491 3002
imp 13492 89
imp 13493 89
imp 1679 13494
imp 13495 89
imp 13496 89
imp 2958 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 2649 89
all 13503
imp 13504 89
imp 2805 119
imp 13505 13506
imp 7222 89
imp 6957 119
imp 13508 13509
all 13510
imp 4443 1308
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 1318 4303
imp 4297 13517
imp 13518 89
imp 13516 13519
imp 13520 89
imp 13521 89
imp 1679 13522
imp 13523 89
imp 13524 89
imp 4429 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 4288 1308
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
imp 13535 13519
imp 13536 89
imp 13537 89
imp 1276 13538
imp 13539 89
imp 13540 89
imp 4257 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
imp 13546 119
imp 13530 13547
all 13548
all 13549
spec 1991 142 3047
spec 13550 17 13551
spec 13511 1 13552
spec 13507 5 13553
mp 3013 13554 4508
mp 13502 13555 3047
imp 2845 12401
spec 13557 1 3047
mp 3018 13558 3047
subst 12401 1 5 13556 13559
mp 1658 3047 13560
intro 13561
gen 13562
mp 13459 13486 13563
intro 13564
dne 13565
intro 13566
gen 13567
mp 1941 13457 13568
intro 13569
mp 2016 13451 13570
intro 13571
intro 13572
intro 13573
gen 13574
gen 13575
gen 13576
mp 2024 13381 13577
intro 13578
= 127 17
= 1707 583
imp 13581 89
imp 1824 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
imp 1836 4629
imp 1835 13588
imp 13589 89
imp 13587 13590
imp 13591 89
imp 13592 89
imp 1793 13593
imp 13594 89
imp 13595 89
imp 1791 13596
imp 13597 89
= 1420 862
imp 13599 89
imp 3584 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
= 2596 127
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
imp 2550 13610
imp 2537 13611
imp 13612 89
imp 13605 13613
imp 13614 89
imp 13615 89
imp 12921 13616
imp 13617 89
imp 13618 89
imp 3569 13619
imp 13620 89
= 142 127
imp 4370 13622
imp 13621 13623
imp 3634 2549
imp 3251 2549
imp 3809 3654
all 13627
all 13628
imp 13629 3829
imp 13630 89
imp 13631 89
imp 563 13632
imp 13633 89
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
= 6670 869
imp 13641 89
imp 13640 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
= 3681 142
imp 13648 89
all 13649
imp 13650 89
imp 13651 89
imp 3260 13652
imp 3679 13653
imp 13654 89
imp 13647 13655
imp 13656 89
imp 13657 89
imp 13626 13658
imp 13659 89
imp 13660 89
imp 13625 13661
imp 13662 89
imp 12971 10458
imp 13663 13664
all 13665
imp 4256 3251
imp 3187 3251
imp 7694 4274
all 13669
all 13670
imp 13671 7714
imp 13672 89
imp 13673 89
imp 563 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
imp 13682 7491
imp 13683 89
imp 13684 89
all 13685
imp 13686 89
imp 13687 7504
imp 13688 89
imp 13689 89
imp 13668 13690
imp 13691 89
imp 13692 89
imp 13667 13693
imp 13694 89
imp 12987 10483
imp 13695 13696
all 13697
all 13698
spec 13033 127 13062
spec 13699 5 13700
spec 13666 17 13701
spec 13624 1 13702
mp 13598 13703 3047
mp 2985 13704 3047
mp 13580 3047 13705
intro 13706
gen 13707
mp 2987 3047 13708
intro 13709
dne 13710
mp 37 3047 13711
intro 13712
gen 13713
mp 1969 3047 13714
intro 13715
dne 13716
intro 13717
intro 13718
gen 13719
gen 13720
gen 13721
gen 13722
mp 1992 13579 13723
intro 13724
imp 2972 1307
all 13726
imp 3399 726
all 13728
imp 13729 10665
imp 10665 13729
imp 13731 89
imp 13730 13732
imp 13733 89
imp 1881 13734
imp 13727 13735
imp 1318 13736
imp 1835 13737
imp 2789 1870
all 13739
imp 3840 2439
all 13741
= 1786 17
imp 13743 89
all 13744
imp 13745 89
imp 13742 13746
imp 13746 13742
imp 13748 89
imp 13747 13749
imp 13750 89
imp 2638 13751
imp 13740 13752
imp 1836 13753
imp 2537 13754
all 13755
imp 3722 1233
all 13757
imp 7694 3654
all 13759
all 13760
imp 13761 7714
imp 13762 89
imp 13763 89
imp 563 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 13772 847
all 13773
imp 13774 5220
imp 5220 13774
imp 13776 89
imp 13775 13777
imp 13778 89
imp 3686 13779
imp 13758 13780
imp 1244 13781
imp 3679 13782
all 13783
all 13784
imp 4288 1233
all 13786
imp 5463 847
all 13788
imp 13789 1658
imp 1658 13789
imp 13791 89
imp 13790 13792
imp 13793 89
imp 4303 13794
imp 13787 13795
imp 1244 13796
imp 4297 13797
all 13798
all 13799
all 13800
spec 1671 142 3047
spec 13801 127 13802
spec 13785 17 13803
spec 13756 5 13804
spec 13738 1 13805
mp 1578 13806 3047
mp 1244 13807 3047
imp 13499 13727
imp 2802 13740
all 13810
imp 4237 13758
all 13812
all 13813
spec 1742 142 3047
spec 13814 17 13815
spec 13811 5 13816
spec 13809 1 13817
mp 1936 13818 3047
mp 1611 13808 13819
imp 13499 3001
imp 2802 2640
all 13822
imp 4237 4228
all 13824
all 13825
spec 1747 142 3047
spec 13826 17 13827
spec 13823 5 13828
spec 13821 1 13829
mp 1936 13830 3047
mp 1578 13831 3047
mp 1244 13832 3047
mp 1617 13820 13833
mp 1659 3047 3047
intro 13835
intro 13836
mp 1662 13834 13837
intro 13838
dne 13839
mp 1654 13840 3047
mp 1658 3047 13841
intro 13842
gen 13843
mp 1938 3047 13844
intro 13845
dne 13846
intro 13847
gen 13848
intro 13849
mp 1942 3047 13850
imp 1939 89
all 13852
imp 13169 89
all 13854
imp 13855 89
spec 1268 17 3047
spec 13856 1 13857
imp 2868 510
all 13859
mp 1660 3047 3047
intro 13861
intro 13862
mp 1662 13834 13863
intro 13864
dne 13865
imp 2805 12401
spec 13867 5 3047
spec 13500 1 3047
mp 1936 13869 3047
intro 13870
mp 13502 13868 13871
mp 1658 13866 13872
mp 1654 3047 13873
intro 13874
gen 13875
mp 1938 3047 13876
intro 13877
dne 13878
mp 13860 3047 13879
intro 13880
gen 13881
mp 13853 13858 13882
intro 13883
dne 13884
intro 13885
mp 1943 13851 13886
intro 13887
intro 13888
intro 13889
gen 13890
gen 13891
gen 13892
mp 1951 13725 13893
intro 13894
spec 13484 1 13485
spec 4773 1 3047
mp 1339 13897 3047
mp 250 3112 13898
imp 2914 206
imp 9186 89
imp 847 89
imp 4796 206
all 13903
imp 13902 13904
spec 1911 17 3047
spec 13905 5 13906
mp 13901 13907 3047
spec 13900 1 13908
mp 1339 13909 3047
subst 281 1 0 13910 3142
mp 3108 13899 13911
mp 89 3047 13912
intro 13913
gen 13914
mp 1341 13896 13915
intro 13916
dne 13917
intro 13918
dne 13919
intro 13920
gen 13921
gen 13922
mp 1917 13895 13923
intro 13924
mp 1336 3047 3047
intro 13926
intro 13927
mp 1338 3047 13928
intro 13929
dne 13930
mp 1335 13931 3047
mp 206 3047 13932
intro 13933
imp 2911 206
imp 1939 206
all 13936
imp 1319 13937
spec 1906 5 3047
spec 13938 17 13939
mp 13901 13940 3047
spec 13935 1 13941
mp 1334 3047 3047
intro 13943
intro 13944
mp 1338 3047 13945
intro 13946
dne 13947
mp 521 13948 3047
mp 1333 13942 13949
mp 206 3047 13950
intro 13951
mp 1335 13934 13952
intro 13953
dne 13954
intro 13955
gen 13956
intro 13957
gen 13958
gen 13959
mp 1912 13925 13960
intro 13961
imp 1179 1756
imp 1181 1756
imp 567 1202
all 13965
all 13966
imp 13967 1381
imp 13968 89
imp 13969 89
imp 563 13970
imp 13971 89
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
all 13976
imp 13977 89
= 1420 127
imp 13979 89
imp 13978 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
imp 2263 89
imp 1244 13986
imp 1243 13987
imp 13988 89
imp 13985 13989
imp 13990 89
imp 13991 89
imp 13964 13992
imp 13993 89
imp 13994 89
imp 13963 13995
imp 13996 89
imp 1677 1756
imp 1275 1756
imp 567 1595
all 14000
all 14001
imp 14002 1381
imp 14003 89
imp 14004 89
imp 563 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
imp 14013 1308
imp 14014 89
imp 14015 89
all 14016
imp 14017 89
imp 14018 1959
imp 14019 89
imp 14020 89
imp 13999 14021
imp 14022 89
imp 14023 89
imp 13998 14024
imp 14025 89
imp 14026 1181
imp 1730 14027
imp 2789 2755
imp 14029 89
imp 14030 89
all 14031
imp 14032 89
imp 14033 2763
imp 14034 89
imp 14035 89
imp 3076 14036
imp 14037 89
imp 14038 89
imp 2775 14039
imp 14040 89
imp 14041 10435
imp 13621 14042
all 14043
all 14044
all 12974
all 14046
imp 5463 1826
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 1836 7501
imp 4297 14053
imp 14054 89
imp 14052 14055
imp 14056 89
imp 14057 89
imp 1793 14058
imp 14059 89
imp 14060 89
imp 5447 14061
imp 14062 89
imp 4288 1871
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 1836 4303
imp 4297 14069
imp 14070 89
imp 14068 14071
imp 14072 89
imp 14073 89
imp 1855 14074
imp 14075 89
imp 14076 89
imp 4257 14077
imp 14078 89
imp 14079 1893
imp 14063 14080
all 14081
all 14082
all 14083
all 14084
spec 1900 127 3047
spec 14085 17 14086
spec 14047 5 14087
spec 14045 1 14088
spec 1896 0 14089
spec 14028 17 14090
mp 1261 14091 3047
mp 13963 3047 10957
mp 13964 3047 10957
imp 4543 607
imp 14095 89
imp 14096 89
imp 563 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
all 14103
imp 14104 89
= 5000 17
imp 14106 89
imp 14105 14107
imp 14108 89
spec 13983 51 3047
spec 618 127 3047
mp 14105 3047 14111
spec 56 17 3047
mp 14106 14112 14113
intro 14114
mp 14109 14110 14115
intro 14116
mp 13985 3047 14117
mp 13988 14118 12891
intro 14119
mp 13991 14094 14120
intro 14121
mp 13994 14093 14122
intro 14123
mp 13997 14092 14124
mp 308 3047 14125
intro 14126
gen 14127
mp 1263 3047 14128
intro 14129
dne 14130
intro 14131
gen 14132
intro 14133
gen 14134
gen 14135
mp 1907 13962 14136
intro 14137
imp 1790 89
imp 3159 3862
imp 12401 14140
spec 229 127 3047
spec 14141 5 14142
imp 1824 2439
all 14144
imp 14145 1658
imp 1658 14145
imp 14147 89
imp 14146 14148
imp 1869 1870
all 14150
imp 2628 2754
all 14152
imp 3584 2822
all 14154
imp 14155 10665
imp 10665 14155
imp 14157 89
imp 14156 14158
imp 14159 89
imp 2638 14160
imp 14153 14161
imp 2550 14162
imp 2537 14163
imp 3722 3253
all 14165
imp 13640 2541
all 14167
imp 14168 13746
imp 13746 14168
imp 14170 89
imp 14169 14171
imp 14172 89
imp 3686 14173
imp 14166 14174
imp 3260 14175
imp 3679 14176
all 14177
imp 13682 847
all 14179
imp 14180 5220
imp 5220 14180
imp 14182 89
imp 14181 14183
imp 14184 89
imp 4303 14185
imp 13787 14186
imp 1244 14187
imp 4297 14188
all 14189
all 14190
imp 5690 1233
all 14192
imp 5592 847
all 14194
imp 14195 1658
imp 1658 14195
imp 14197 89
imp 14196 14198
imp 14199 89
imp 5611 14200
imp 14193 14201
imp 1244 14202
imp 5604 14203
all 14204
all 14205
all 14206
spec 1671 583 3047
spec 14207 127 14208
spec 14191 142 14209
spec 14178 5 14210
spec 14164 1 14211
= 2551 5
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 14217 10452
spec 359 583 3047
spec 14218 51 14219
mp 14139 14220 3047
mp 1835 14212 14221
mp 1836 14222 3047
imp 2771 14153
imp 12971 14166
all 14225
imp 4314 13787
all 14227
all 14228
spec 1742 583 3047
spec 14229 142 14230
spec 14226 5 14231
spec 14224 1 14232
mp 1892 14233 3047
mp 14151 14223 14234
imp 2771 2762
imp 12971 4398
all 14237
imp 4314 4305
all 14239
all 14240
spec 1747 583 3047
spec 14241 142 14242
spec 14238 5 14243
spec 14236 1 14244
mp 1892 14245 3047
mp 1835 14246 14221
mp 1836 14247 3047
mp 1881 14235 14248
mp 14146 3047 3047
intro 14250
intro 14251
mp 14149 14249 14252
intro 14253
dne 14254
imp 12934 14155
imp 3722 2541
all 14257
imp 12971 14258
all 14259
imp 4288 847
all 14261
imp 4314 14262
all 14263
all 14264
spec 1754 583 3047
spec 14265 142 14266
spec 14260 127 14267
spec 14256 17 14268
mp 1853 14269 3047
mp 14145 14255 14270
mp 1658 14143 14271
imp 1869 2439
all 14273
imp 14274 9673
imp 9673 14274
imp 14276 89
imp 14275 14277
imp 1824 1825
all 14279
imp 3584 2754
all 14281
imp 2628 2822
all 14283
imp 14284 10661
imp 10661 14284
imp 14286 89
imp 14285 14287
imp 14288 89
imp 2638 14289
imp 14282 14290
imp 2550 14291
imp 2537 14292
imp 6218 2541
all 14294
imp 14295 1658
imp 1658 14295
imp 14297 89
imp 14296 14298
imp 14299 89
imp 3686 14300
imp 14166 14301
imp 3260 14302
imp 3679 14303
all 14304
imp 6267 847
all 14306
imp 14307 12351
imp 12351 14307
imp 14309 89
imp 14308 14310
imp 14311 89
imp 4303 14312
imp 13787 14313
imp 1244 14314
imp 4297 14315
all 14316
all 14317
spec 14207 5 14208
spec 14318 142 14319
spec 14305 127 14320
spec 14293 17 14321
mp 1835 14322 14221
mp 1836 14323 3047
imp 12934 14282
spec 14226 127 14231
spec 14325 17 14326
mp 1853 14327 3047
mp 14280 14324 14328
imp 12934 2762
spec 14238 127 14243
spec 14330 17 14331
mp 1853 14332 3047
mp 1835 14333 14221
mp 1836 14334 3047
mp 1842 14329 14335
mp 14275 3047 3047
intro 14337
intro 14338
mp 14278 14336 14339
intro 14340
dne 14341
imp 2771 14284
spec 14260 5 14267
spec 14343 1 14344
mp 1892 14345 3047
mp 14274 14342 14346
mp 9673 14272 14347
mp 1893 3047 14348
intro 14349
imp 1869 1759
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
imp 1765 1881
imp 1835 14356
imp 14357 89
imp 14355 14358
imp 14359 89
imp 14360 89
imp 1757 14361
imp 14362 89
imp 14363 89
imp 1854 14364
imp 14365 89
imp 1756 1181
imp 2628 1759
imp 14368 89
imp 14369 89
all 14370
imp 14371 89
imp 1765 2638
imp 2537 14373
imp 14374 89
imp 14372 14375
imp 14376 89
imp 14377 89
imp 14367 14378
imp 14379 89
imp 14380 89
imp 2613 14381
imp 14382 89
imp 14383 1181
imp 3722 1759
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 1765 3686
imp 3679 14390
imp 14391 89
imp 14389 14392
imp 14393 89
imp 14394 89
imp 1757 14395
imp 14396 89
imp 14397 89
imp 3707 14398
imp 14399 89
imp 14400 308
all 14401
spec 1779 583 3047
spec 14402 5 14403
spec 14384 1 14404
imp 206 1181
= 1707 5
imp 14407 89
imp 2628 14408
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
imp 207 2601
imp 2537 14414
imp 14415 89
imp 14413 14416
imp 14417 89
imp 14418 89
imp 14406 14419
imp 14420 89
imp 14421 89
imp 2613 14422
imp 14423 89
subst 14424 142 0 3047 3047
mp 14366 14405 14425
subst 515 5 0 14426 6819
imp 1756 1275
imp 9609 89
imp 1824 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 1765 1842
imp 1835 14435
imp 14436 89
imp 14434 14437
imp 14438 89
imp 14439 89
imp 14428 14440
imp 14441 89
imp 14442 89
imp 1791 14443
imp 14444 89
imp 1756 1792
imp 3584 1759
imp 14447 89
imp 14448 89
all 14449
imp 14450 89
imp 14451 14375
imp 14452 89
imp 14453 89
imp 14446 14454
imp 14455 89
imp 14456 89
imp 3569 14457
imp 14458 89
imp 14459 1792
spec 14402 127 14403
spec 14460 17 14461
imp 206 1792
= 6670 5
imp 14464 89
imp 3584 14465
imp 14466 89
imp 14467 89
all 14468
imp 14469 89
= 2596 142
imp 14471 89
all 14472
imp 14473 89
imp 14474 89
imp 207 14475
imp 2537 14476
imp 14477 89
imp 14470 14478
imp 14479 89
imp 14480 89
imp 14463 14481
imp 14482 89
imp 14483 89
imp 3569 14484
imp 14485 89
subst 14486 142 0 3047 3047
mp 14445 14462 14487
subst 3862 0 5 14427 14488
mp 1893 3047 14489
intro 14490
mp 1836 14350 14491
intro 14492
dne 14493
mp 1893 3047 14494
intro 14495
imp 2771 2613
imp 12971 3707
all 14498
imp 4314 4257
all 14500
all 14501
spec 1784 583 3047
spec 14502 142 14503
spec 14499 5 14504
spec 14497 1 14505
mp 1892 14506 3047
mp 1790 14507 3047
subst 515 5 0 14508 6819
imp 12934 3569
spec 14499 127 14504
spec 14510 17 14511
mp 1853 14512 3047
mp 1790 14513 3047
subst 3862 0 5 14509 14514
mp 1893 3047 14515
intro 14516
mp 14139 14496 14517
intro 14518
dne 14519
intro 14520
intro 14521
gen 14522
gen 14523
gen 14524
gen 14525
gen 14526
gen 14527
mp 1901 14138 14528
intro 14529
mp 1179 3047 3047
intro 14531
mp 1252 3047 3047
intro 14533
intro 14534
mp 1254 3047 14535
intro 14536
dne 14537
mp 1252 14532 14538
intro 14539
mp 1239 3047 3047
intro 14541
intro 14542
mp 1254 3047 14543
intro 14544
dne 14545
mp 1239 14540 14546
intro 14547
mp 1255 3047 3047
intro 14549
intro 14550
mp 1257 3047 14551
intro 14552
dne 14553
mp 1255 14548 14554
intro 14555
mp 1182 3047 3047
intro 14557
intro 14558
mp 1257 3047 14559
intro 14560
dne 14561
mp 1182 14556 14562
intro 14563
mp 1258 3047 3047
intro 14565
intro 14566
mp 1260 3047 14567
intro 14568
dne 14569
mp 1258 14564 14570
intro 14571
mp 1180 3047 3047
intro 14573
intro 14574
mp 1260 3047 14575
intro 14576
dne 14577
mp 1180 14572 14578
intro 14579
mp 1261 14580 3047
intro 14581
intro 14582
gen 14583
gen 14584
gen 14585
gen 14586
mp 1785 14530 14587
intro 14588
mp 1756 3047 5054
intro 14590
mp 1767 3047 3047
intro 14592
intro 14593
mp 1769 3047 14594
intro 14595
dne 14596
mp 1767 14591 14597
intro 14598
mp 1764 3047 3047
intro 14600
intro 14601
mp 1769 3047 14602
intro 14603
dne 14604
mp 1764 14599 14605
intro 14606
mp 1770 3047 3047
intro 14608
intro 14609
mp 1772 3047 14610
intro 14611
dne 14612
mp 1770 14607 14613
intro 14614
mp 1757 3047 3047
intro 14616
intro 14617
mp 1772 3047 14618
intro 14619
dne 14620
mp 1757 14615 14621
intro 14622
mp 1773 3047 3047
intro 14624
intro 14625
mp 1775 3047 14626
intro 14627
dne 14628
mp 1773 14623 14629
intro 14630
mp 1274 3047 3047
intro 14632
intro 14633
mp 1775 3047 14634
intro 14635
dne 14636
mp 1274 14631 14637
intro 14638
mp 1776 14639 3047
intro 14640
gen 14641
gen 14642
gen 14643
mp 1780 14589 14644
intro 14645
spec 845 5 3047
imp 1706 1708
imp 1853 14648
imp 3584 2590
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
imp 14654 2604
imp 14655 89
imp 14656 89
imp 12921 14657
imp 14658 89
imp 14659 89
imp 3569 14660
imp 14661 89
imp 1824 1870
imp 14662 14663
all 14664
imp 3668 4619
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 14670 7481
imp 14671 89
imp 14672 89
imp 4011 14673
imp 14674 89
imp 14675 89
imp 3635 14676
imp 14677 89
imp 2789 2754
imp 14678 14679
all 14680
all 14681
imp 4443 1709
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
= 4298 17
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
imp 1318 14692
imp 4297 14693
imp 14694 89
imp 14687 14695
imp 14696 89
imp 14697 89
imp 1679 14698
imp 14699 89
imp 14700 89
imp 4429 14701
imp 14702 89
imp 14703 13757
all 14704
all 14705
all 14706
spec 1736 142 3047
spec 14707 127 14708
spec 14682 17 14709
spec 14665 5 14710
spec 14649 1 14711
mp 1730 14712 3047
mp 1232 14713 3047
mp 1233 14647 14714
intro 14715
intro 14716
gen 14717
intro 14718
gen 14719
gen 14720
gen 14721
gen 14722
mp 1755 14646 14723
intro 14724
mp 1243 3047 3047
mp 1244 14726 3047
intro 14727
mp 1252 14728 14538
intro 14729
mp 1239 14730 14546
intro 14731
mp 1255 14732 14554
intro 14733
mp 1182 14734 14562
intro 14735
mp 1258 14736 14570
intro 14737
mp 1180 14738 14578
intro 14739
mp 1261 14740 3047
intro 14741
intro 14742
intro 14743
gen 14744
gen 14745
gen 14746
gen 14747
mp 1748 14725 14748
intro 14749
intro 14714
gen 14751
intro 14752
gen 14753
gen 14754
gen 14755
gen 14756
mp 1743 14750 14757
intro 14758
= 8701 142
imp 1682 1545
imp 14761 89
imp 14762 89
imp 563 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
= 435 1627
imp 14772 89
all 14773
imp 14774 89
+ 1632 142
= 17 14776
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
imp 14775 14781
imp 14782 89
imp 14783 89
imp 1813 14784
imp 14785 89
imp 14786 89
imp 563 14787
imp 14788 89
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
all 14793
imp 14794 89
imp 1824 119
imp 14795 14796
imp 3573 8568
imp 14798 89
imp 14799 89
imp 563 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
imp 14805 89
all 14806
imp 14807 89
imp 3584 119
imp 14808 14809
all 14810
imp 3711 1444
imp 14812 89
imp 14813 89
imp 563 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
all 14820
imp 14821 89
imp 3722 119
imp 14822 14823
all 14824
all 14825
spec 1460 583 3047
spec 14826 127 14827
spec 14811 1 14828
spec 14797 5 14829
mp 1706 14830 3047
mp 14771 14831 3047
subst 1825 1 5 14832 3047
intro 14833
mp 1708 3047 3047
intro 14835
intro 14836
mp 1710 3047 14837
intro 14838
dne 14839
mp 1708 14834 14840
intro 14841
mp 1706 3047 3047
intro 14843
intro 14844
mp 1710 3047 14845
intro 14846
dne 14847
mp 1706 14842 14848
intro 14849
mp 1711 14850 3047
mp 14760 3047 14851
intro 14852
gen 14853
mp 1713 3047 14854
intro 14855
dne 14856
intro 14857
mp 1721 3047 3047
intro 14859
intro 14860
mp 1723 3047 14861
intro 14862
dne 14863
mp 1721 14858 14864
intro 14865
mp 1714 3047 3047
intro 14867
intro 14868
mp 1723 3047 14869
intro 14870
dne 14871
mp 1714 14866 14872
intro 14873
mp 1724 3047 3047
intro 14875
intro 14876
mp 1726 3047 14877
intro 14878
dne 14879
mp 1724 14874 14880
intro 14881
mp 1679 3047 3047
intro 14883
intro 14884
mp 1726 3047 14885
intro 14886
dne 14887
mp 1679 14882 14888
intro 14889
mp 1727 3047 3047
intro 14891
intro 14892
mp 1729 3047 14893
intro 14894
dne 14895
mp 1727 14890 14896
intro 14897
mp 1678 3047 3047
intro 14899
intro 14900
mp 1729 3047 14901
intro 14902
dne 14903
mp 1678 14898 14904
intro 14905
mp 1730 14906 3047
intro 14907
intro 14908
gen 14909
gen 14910
gen 14911
gen 14912
gen 14913
mp 1737 14759 14914
intro 14915
imp 1609 89
all 14917
imp 1027 1810
all 14919
all 14920
imp 14921 1121
imp 14922 89
imp 14923 89
imp 563 14924
imp 14925 89
imp 14926 89
all 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
all 14933
imp 14934 89
spec 1348 142 3047
spec 14935 5 14936
imp 3399 89
all 14938
imp 4482 89
all 14940
imp 14941 89
spec 1348 583 3047
spec 14942 142 14943
= 11634 583
imp 14945 89
all 14946
imp 14947 89
= 11634 2459
imp 14949 89
all 14950
imp 14951 89
* 11799 1
= 14953 163
imp 14954 89
all 14955
imp 14956 89
imp 14957 3685
imp 1244 14958
* 161 1
= 14960 2237
imp 14961 89
all 14962
imp 14963 89
imp 14964 261
imp 1318 14965
all 14966
spec 1573 5 3047
spec 14967 862 14968
spec 14959 17 14969
subst 9608 8701 142 3047 9614
subst 5038 8701 0 9612 14971
mp 1792 3047 14972
intro 14973
mp 309 14970 14974
= 14953 5
imp 14976 89
all 14977
imp 14978 89
subst 14979 142 8701 14971 3047
mp 14952 14975 14980
mp 13609 3047 14981
intro 14982
= 11634 5
imp 14984 89
all 14985
imp 14986 89
= 14953 17
imp 14988 89
all 14989
imp 14990 89
imp 261 14979
imp 14991 14992
* 11981 1
= 14994 17
imp 14995 89
all 14996
imp 14997 89
= 14994 5
imp 14999 89
all 15000
imp 15001 89
imp 261 15002
imp 14998 15003
all 15004
spec 342 1350 3047
spec 15005 1 15006
spec 14993 142 15007
= 184 3372
imp 15009 89
all 15010
imp 15011 89
imp 15012 1810
all 15013
all 15014
s 11981
+ 15016 1
s 1133
* 15018 5
s 15019
= 15017 15020
imp 15021 89
all 15022
imp 15023 89
* 1 15020
+ 15025 11981
= 17 15026
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 15024 15031
imp 15032 89
imp 15033 89
imp 15015 15034
imp 15035 89
imp 15036 89
imp 563 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
= 435 862
imp 15046 89
all 15047
imp 15048 89
= 3508 869
imp 15050 89
all 15051
imp 15052 89
= 184 3813
imp 15054 89
all 15055
imp 15056 89
imp 15057 2574
all 15058
all 15059
* 583 1579
s 15061
+ 15062 1
s 1625
* 15064 5
s 15065
= 15063 15066
imp 15067 89
all 15068
imp 15069 89
* 1 15066
+ 15071 15061
= 17 15072
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 15070 15077
imp 15078 89
imp 15079 89
imp 15060 15080
imp 15081 89
imp 15082 89
imp 563 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
imp 3840 14979
imp 15091 15092
imp 15053 15093
= 3521 1034
imp 15095 89
all 15096
imp 15097 89
= 184 7698
imp 15099 89
all 15100
imp 15101 89
imp 15102 3654
all 15103
all 15104
s 3372
* 15106 5
s 15107
= 435 15108
imp 15109 89
all 15110
imp 15111 89
* 1 15108
+ 15113 142
= 17 15114
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
imp 15112 15119
imp 15120 89
imp 15121 89
imp 15105 15122
imp 15123 89
imp 15124 89
imp 563 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 13772 261
imp 15133 15134
imp 15098 15135
all 15136
= 10767 127
imp 15138 89
all 15139
imp 15140 89
s 1794
= 184 15142
imp 15143 89
all 15144
imp 15145 89
imp 15146 4274
all 15147
all 15148
s 3813
* 15150 5
s 15151
= 435 15152
imp 15153 89
all 15154
imp 15155 89
* 1 15152
+ 15157 142
= 17 15158
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
imp 15156 15163
imp 15164 89
imp 15165 89
imp 15149 15166
imp 15167 89
imp 15168 89
imp 563 15169
imp 15170 89
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 4288 261
imp 15177 15178
imp 15141 15179
all 15180
all 15181
imp 5637 1545
imp 15183 89
imp 15184 89
imp 563 15185
imp 15186 89
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
all 15191
imp 15192 89
imp 5690 261
imp 15193 15194
imp 147 15195
all 15196
all 15197
all 15198
spec 1563 862 3047
spec 15199 394 15200
spec 15182 583 15201
spec 15137 1350 15202
spec 15094 1 15203
= 1786 142
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
spec 14218 127 14219
mp 15209 15210 3047
mp 15049 15204 15211
imp 2961 1545
imp 15213 89
imp 15214 89
imp 563 15215
imp 15216 89
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
* 127 1579
s 15224
+ 15225 1
= 15226 15066
imp 15227 89
all 15228
imp 15229 89
+ 15071 15224
= 17 15231
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
imp 15230 15236
imp 15237 89
imp 15238 89
imp 15060 15239
imp 15240 89
imp 15241 89
imp 563 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
all 15248
imp 15249 89
imp 2588 15250
imp 1027 3654
all 15252
all 15253
imp 15254 1121
imp 15255 89
imp 15256 89
imp 563 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 1137 3654
all 15266
all 15267
* 127 1794
s 15269
+ 15270 1
= 15271 1146
imp 15272 89
all 15273
imp 15274 89
+ 1151 15269
= 17 15276
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
imp 15275 15281
imp 15282 89
imp 15283 89
imp 15268 15284
imp 15285 89
imp 15286 89
imp 563 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
imp 15265 15295
all 15296
spec 1174 862 3047
spec 15297 127 15298
spec 15251 5 15299
mp 15223 15300 3047
mp 15045 15212 15301
mp 3399 15302 3047
mp 14987 15008 15303
spec 13741 1 3047
mp 3399 15305 3047
mp 726 15304 15306
mp 14948 14983 15307
intro 15308
imp 2588 1825
spec 15310 5 3047
mp 15223 15311 3047
mp 14760 15309 15312
mp 89 3047 15313
intro 15314
gen 15315
mp 14939 14944 15316
intro 15317
dne 15318
mp 89 3047 15319
intro 15320
gen 15321
mp 14918 14937 15322
intro 15323
dne 15324
intro 15325
dne 15326
intro 15327
mp 1659 3047 15328
imp 2972 89
all 15330
spec 14942 17 14943
imp 261 1249
imp 12279 15333
all 15334
spec 342 5 3047
spec 15335 1 15336
spec 340 142 15337
imp 3371 8568
imp 15339 89
imp 15340 89
imp 563 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 15346 89
all 15347
imp 15348 89
= 2551 583
imp 15350 89
all 15351
imp 15352 89
= 3508 3815
imp 15354 89
all 15355
imp 15356 89
+ 3820 583
= 17 15358
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 15357 15363
imp 15364 89
imp 15365 89
imp 3812 15366
imp 15367 89
imp 15368 89
imp 563 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 2588 338
imp 15377 15378
imp 15353 15379
= 3630 862
imp 15381 89
all 15382
imp 15383 89
= 435 7700
imp 15385 89
all 15386
imp 15387 89
+ 7705 142
= 17 15389
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
imp 15388 15394
imp 15395 89
imp 15396 89
imp 13761 15397
imp 15398 89
imp 15399 89
imp 563 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
imp 15405 89
all 15406
imp 15407 89
imp 4391 261
imp 15408 15409
imp 15384 15410
all 15411
= 4252 127
imp 15413 89
all 15414
imp 15415 89
= 184 3638
imp 15417 89
all 15418
imp 15419 89
imp 15420 4274
all 15421
all 15422
* 15142 5
s 15424
= 435 15425
imp 15426 89
all 15427
imp 15428 89
* 1 15425
+ 15430 142
= 17 15431
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
imp 15429 15436
imp 15437 89
imp 15438 89
imp 15423 15439
imp 15440 89
imp 15441 89
imp 563 15442
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
all 15448
imp 15449 89
imp 15450 15178
imp 15416 15451
all 15452
all 15453
spec 15199 583 15200
spec 15454 127 15455
spec 15412 5 15456
spec 15380 1 15457
mp 15208 15458 3047
mp 15349 15459 3047
mp 2972 15460 3047
mp 261 15338 15461
spec 724 17 3047
spec 15310 1 3047
mp 2972 15464 3047
mp 1708 15463 15465
intro 15466
mp 726 15462 15467
mp 4598 3047 15468
intro 15469
gen 15470
mp 15331 15332 15471
intro 15472
dne 15473
intro 15474
gen 15475
intro 15476
mp 1660 15329 15477
intro 15478
intro 15479
intro 15480
intro 15481
intro 15482
gen 15483
gen 15484
gen 15485
gen 15486
gen 15487
mp 1672 14916 15488
intro 15489
spec 332 1 3047
= 142 208
imp 15492 89
all 15493
spec 213 127 3047
mp 1318 15495 3047
= 163 17
* 163 208
= 15498 235
* 161 208
* 127 208
= 15500 15501
= 161 127
imp 15502 15503
* 1484 208
= 15505 236
= 1484 5
imp 15506 15507
all 15508
spec 244 163 3047
spec 15509 17 15510
spec 15504 1 15511
= 14960 330
* 161 583
= 15514 1
* 2653 17
= 15516 1
= 1612 10858
spec 66 142 3047
spec 15518 17 15519
subst 15517 161 2454 15520 3047
= 1 15516
* 9436 17
= 15523 1
* 142 2449
= 15525 1
* 6664 142
spec 8733 142 8734
= 15514 10858
spec 6671 5 6672
refl 6727
law 15531
subst 15529 163 6664 15530 15532
= 1 15514
* 142 70
= 14960 15535
spec 6699 5 6700
spec 15536 142 15537
subst 15534 6727 6718 15538 15532
subst 15526 6727 15527 15533 15539
subst 15526 15527 8697 15528 15540
* 142 9503
= 15542 1245
spec 15518 5 15519
refl 6744
law 15545
subst 15543 2237 6678 15544 15546
* 9436 1
* 142 1612
= 15548 15549
spec 6699 142 6700
spec 15550 5 15551
subst 15524 6744 6718 15547 15552
subst 15524 6718 8697 15541 15553
= 15516 1707
spec 15518 127 15519
refl 6651
law 15557
subst 15555 2331 6714 15556 15558
subst 15517 6715 8697 15554 15559
subst 15522 6651 8697 15560 15558
subst 15515 15527 8697 15528 15533
subst 15515 8697 6651 15561 15562
subst 15515 6651 2454 15521 15563
subst 15513 142 208 3047 15564
mp 15499 15512 15565
mp 15497 3047 15566
intro 15567
gen 15568
mp 15494 15496 15569
intro 15570
dne 15571
mp 258 15491 15572
intro 15573
mp 334 3047 15574
intro 15575
gen 15576
mp 1568 3047 15577
intro 15578
dne 15579
intro 15580
intro 15581
gen 15582
gen 15583
gen 15584
mp 1574 15490 15585
intro 15586
spec 14942 1 14943
= 3508 1627
imp 15589 89
all 15590
imp 15591 89
+ 1632 583
= 17 15593
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
imp 15592 15598
imp 15599 89
imp 15600 89
imp 1813 15601
imp 15602 89
imp 15603 89
imp 563 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
all 15610
imp 15611 89
= 8524 1627
imp 15613 89
all 15614
imp 15615 89
+ 1632 8522
= 17 15617
imp 15618 89
all 15619
imp 15620 89
imp 15621 89
imp 15616 15622
imp 15623 89
imp 15624 89
imp 1813 15625
imp 15626 89
imp 15627 89
imp 563 15628
imp 15629 89
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
* 869 142
s 15637
+ 15638 1
= 15639 3374
imp 15640 89
all 15641
imp 15642 89
+ 3379 15637
= 17 15644
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
imp 15643 15649
imp 15650 89
imp 15651 89
imp 3573 15652
imp 15653 89
imp 15654 89
imp 563 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
imp 3584 12233
imp 15663 15664
= 435 3815
imp 15666 89
all 15667
imp 15668 89
+ 3820 142
= 17 15670
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
imp 15669 15675
imp 15676 89
imp 15677 89
imp 13629 15678
imp 15679 89
imp 15680 89
imp 563 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
all 15687
imp 15688 89
imp 13640 119
imp 15689 15690
all 15691
imp 4277 1444
imp 15693 89
imp 15694 89
imp 563 15695
imp 15696 89
imp 15697 89
all 15698
imp 15699 89
imp 15700 89
all 15701
imp 15702 89
imp 4288 119
imp 15703 15704
all 15705
all 15706
spec 1460 862 3047
spec 15707 142 15708
spec 15692 330 15709
spec 15665 17 15710
imp 861 2574
all 15712
all 15713
= 15639 4562
imp 15715 89
all 15716
imp 15717 89
+ 4567 15637
= 17 15719
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
imp 15718 15724
imp 15725 89
imp 15726 89
imp 15714 15727
imp 15728 89
imp 15729 89
imp 563 15730
imp 15731 89
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
all 15736
imp 15737 89
+ 1794 869
= 184 15739
imp 15740 89
all 15741
imp 15742 89
imp 15743 2574
all 15744
all 15745
s 11436
+ 15747 1
+ 1067 583
s 15749
* 15750 5
s 15751
= 15748 15752
imp 15753 89
all 15754
imp 15755 89
* 1 15752
+ 15757 11436
= 17 15758
imp 15759 89
all 15760
imp 15761 89
imp 15762 89
imp 15756 15763
imp 15764 89
imp 15765 89
imp 15746 15766
imp 15767 89
imp 15768 89
imp 563 15769
imp 15770 89
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
imp 2789 15777
imp 8518 3654
all 15779
all 15780
s 10494
+ 15782 1
= 15783 8528
imp 15784 89
all 15785
imp 15786 89
+ 8533 10494
= 17 15788
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
imp 15787 15793
imp 15794 89
imp 15795 89
imp 15781 15796
imp 15797 89
imp 15798 89
imp 563 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
imp 15265 15807
all 15808
= 3521 3374
imp 15810 89
all 15811
imp 15812 89
+ 3379 862
= 17 15814
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
imp 15813 15819
imp 15820 89
imp 15821 89
imp 3371 15822
imp 15823 89
imp 15824 89
imp 563 15825
imp 15826 89
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 1027 4274
all 15834
all 15835
imp 15836 1121
imp 15837 89
imp 15838 89
imp 563 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
imp 8598 4274
all 15848
all 15849
imp 15850 8619
imp 15851 89
imp 15852 89
imp 563 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
imp 15847 15861
all 15862
all 15863
imp 3840 15864
imp 1480 5578
all 15866
all 15867
imp 15868 1504
imp 15869 89
imp 15870 89
imp 563 15871
imp 15872 89
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
all 15877
imp 15878 89
imp 8513 15879
all 15880
all 15881
imp 15265 15882
all 15883
spec 1521 862 3047
spec 15884 583 15885
spec 15865 127 15886
mp 15833 15887 3047
spec 15809 5 15888
spec 15778 1 15889
mp 14932 15890 3047
subst 15738 825 142 3047 15891
mp 15636 15711 15892
mp 15612 15893 3047
= 330 330
= 1245 2237
imp 15896 89
spec 15897 1 3047
mp 15895 15898 9565
intro 15899
subst 1616 330 17 15894 15900
mp 2263 3047 15901
intro 15902
gen 15903
mp 14934 15588 15904
intro 15905
dne 15906
mp 334 3047 15907
intro 15908
gen 15909
mp 146 3047 15910
intro 15911
dne 15912
intro 15913
intro 15914
intro 15915
gen 15916
gen 15917
gen 15918
gen 15919
gen 15920
mp 1564 15587 15921
intro 15922
imp 1137 1202
all 15924
all 15925
imp 15926 1408
imp 15927 89
imp 15928 89
imp 563 15929
imp 15930 89
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
all 15935
imp 15936 89
+ 1034 1133
= 184 15938
imp 15939 89
all 15940
imp 15941 89
imp 15942 1202
all 15943
all 15944
+ 862 434
s 15946
* 15947 5
s 15948
= 1486 15949
imp 15950 89
all 15951
imp 15952 89
* 1 15949
+ 15954 1484
= 17 15955
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
imp 15953 15960
imp 15961 89
imp 15962 89
imp 15945 15963
imp 15964 89
imp 15965 89
imp 563 15966
imp 15967 89
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
all 15972
imp 15973 89
imp 15937 15974
all 15975
imp 1517 15976
all 15977
+ 869 0
= 184 15979
imp 15980 89
all 15981
imp 15982 89
imp 15983 1292
all 15984
all 15985
+ 583 0
s 15987
* 15988 5
s 15989
= 8444 15990
imp 15991 89
all 15992
imp 15993 89
* 1 15990
+ 15995 2331
= 17 15996
imp 15997 89
all 15998
imp 15999 89
imp 16000 89
imp 15994 16001
imp 16002 89
imp 16003 89
imp 15986 16004
imp 16005 89
imp 16006 89
imp 563 16007
imp 16008 89
imp 16009 89
all 16010
imp 16011 89
imp 16012 89
all 16013
imp 16014 89
imp 4554 16015
all 16016
ind 1517
+ 1034 0
= 184 16019
imp 16020 89
all 16021
imp 16022 89
imp 16023 1202
all 16024
all 16025
+ 862 0
s 16027
* 16028 5
s 16029
= 480 16030
imp 16031 89
all 16032
imp 16033 89
* 1 16030
+ 16035 127
= 17 16036
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
imp 16034 16041
imp 16042 89
imp 16043 89
imp 16026 16044
imp 16045 89
imp 16046 89
imp 563 16047
imp 16048 89
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
all 16053
imp 16054 89
= 1 69
imp 13978 279
spec 1394 127 3047
spec 16057 1 16058
mp 4554 16059 3047
subst 281 1 51 16060 3142
spec 53 5 3047
subst 9710 51 1 16061 16062
refl 59
law 16064
subst 16056 59 5 16063 16065
imp 861 1202
all 16067
all 16068
= 3508 4562
imp 16070 89
all 16071
imp 16072 89
+ 4567 583
= 17 16074
imp 16075 89
all 16076
imp 16077 89
imp 16078 89
imp 16073 16079
imp 16080 89
imp 16081 89
imp 16069 16082
imp 16083 89
imp 16084 89
imp 563 16085
imp 16086 89
imp 16087 89
all 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
+ 17 0
= 1 10169
add0 17
law 16096
refl 16094
law 16098
subst 16095 16094 17 16097 16099
subst 16093 17 16094 16100 3047
subst 16055 5 59 16066 16101
intro 16102
gen 16103
mp 16017 16018 16104
= 5 10858
imp 16106 89
imp 1609 16107
imp 16108 89
imp 16109 89
all 16110
= 184 1625
imp 16112 89
all 16113
imp 16114 89
imp 16115 1595
all 16116
all 16117
s 908
* 16119 5
s 16120
= 480 16121
imp 16122 89
all 16123
imp 16124 89
* 1 16121
+ 16126 127
= 17 16127
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
imp 16125 16132
imp 16133 89
imp 16134 89
imp 16118 16135
imp 16136 89
imp 16137 89
imp 563 16138
imp 16139 89
imp 16140 89
all 16141
imp 16142 89
imp 16143 89
all 16144
imp 16145 89
= 5 11471
imp 16147 89
imp 2972 16148
imp 16149 89
imp 16150 89
all 16151
imp 16152 89
imp 16146 16153
imp 1137 1810
all 16155
all 16156
imp 16157 1408
imp 16158 89
imp 16159 89
imp 563 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
all 16166
imp 16167 89
= 5 11464
imp 16169 89
imp 2789 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 16168 16175
all 16176
spec 1430 142 3047
spec 16177 5 16178
spec 16154 1 16179
mp 15937 16180 3047
+ 1067 1625
= 184 16182
imp 16183 89
all 16184
imp 16185 89
imp 16186 1595
all 16187
all 16188
* 862 142
s 16190
+ 16191 1
+ 869 908
s 16193
* 16194 5
s 16195
= 16192 16196
imp 16197 89
all 16198
imp 16199 89
* 1 16196
+ 16201 16190
= 17 16202
imp 16203 89
all 16204
imp 16205 89
imp 16206 89
imp 16200 16207
imp 16208 89
imp 16209 89
imp 16189 16210
imp 16211 89
imp 16212 89
imp 563 16213
imp 16214 89
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
+ 1579 3372
= 184 16222
imp 16223 89
all 16224
imp 16225 89
imp 16226 1810
all 16227
all 16228
s 15938
* 16230 5
s 16231
= 480 16232
imp 16233 89
all 16234
imp 16235 89
* 1 16232
+ 16237 127
= 17 16238
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
imp 16236 16243
imp 16244 89
imp 16245 89
imp 16229 16246
imp 16247 89
imp 16248 89
imp 563 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
* 330 583
* 2237 862
= 16259 1
* 127 10858
* 142 1350
= 16262 1245
subst 515 5 10858 3047 6819
refl 16261
law 16265
subst 16263 10858 5 16264 16266
* 1 1141
= 1 16262
= 16262 1
* 1420 583
spec 6681 583 6683
= 16259 11471
refl 16258
law 16274
subst 16273 330 1420 6688 16275
= 1 16259
spec 6695 583 6701
subst 16277 16258 16261 16278 16275
subst 16270 16258 16271 16276 16279
subst 16270 16271 16268 16272 16280
subst 16269 16261 16268 16281 16266
subst 16260 16271 16268 16272 16276
subst 16260 16268 16261 16282 16283
subst 16260 16261 163 16267 16284
imp 861 1810
all 16286
all 16287
* 15637 1067
s 16289
+ 16290 1
= 16291 4562
imp 16292 89
all 16293
imp 16294 89
+ 4567 16289
= 17 16296
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
imp 16295 16301
imp 16302 89
imp 16303 89
imp 16288 16304
imp 16305 89
imp 16306 89
imp 563 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
s 148
+ 142 183
s 5193
= 16318 1
+ 51 5266
+ 583 394
= 1 16321
= 16321 1
+ 51 17
+ 142 16324
+ 51 127
+ 583 16326
= 16327 1
+ 51 148
+ 51 5193
= 16330 246
refl 16329
law 16332
subst 16331 148 5266 5278 16333
+ 583 246
+ 51 1673
= 16335 16336
spec 11819 51 11820
spec 16337 17 16338
subst 16328 16329 16320 16334 16339
= 16321 1673
= 394 1
+ 17 51
spec 11863 51 11864
+ 127 51
= 1 16345
= 16345 1
s 16094
s 10169
= 16349 208
refl 16348
law 16351
subst 16350 16094 17 16097 16352
addS 17 0
law 16354
subst 16347 16348 183 16353 16355
refl 16343
law 16357
subst 16346 16343 183 16356 16358
subst 16342 16343 16324 16344 16359
refl 16317
law 16361
subst 16341 183 16324 16360 16362
subst 16323 16325 16320 16340 16363
subst 16322 16317 16320 16364 16362
+ 5266 51
+ 5226 51
= 16367 1
+ 51 142
+ 17 16369
+ 127 246
+ 51 128
= 16371 16372
+ 142 8
+ 5 143
= 16374 16375
all 16376
spec 34 17 3047
spec 16377 51 16378
spec 16373 142 16379
+ 142 51
+ 17 16381
+ 583 51
+ 127 16383
= 16384 128
spec 5276 51 5277
refl 16382
law 16387
subst 16385 16381 16369 16386 16388
+ 127 1673
= 5227 16390
= 12332 16374
all 16392
spec 23 17 3047
spec 16393 142 16394
spec 16391 51 16395
subst 16368 16382 16370 16389 16396
subst 16368 16370 16320 16380 16397
s 5266
= 1 16367
+ 5266 0
s 16401
+ 5226 0
s 16403
= 16404 208
add0 5266
law 16406
refl 16402
law 16408
subst 16405 16401 5266 16407 16409
addS 5266 0
law 16411
subst 16368 16402 16399 16410 16412
refl 16366
law 16414
subst 16400 16366 16399 16413 16415
= 16318 208
refl 16316
law 16418
subst 16417 148 5266 5278 16419
subst 16319 16399 16366 16416 16420
subst 16319 16366 16320 16398 16421
subst 16319 16320 16317 16365 16422
+ 1067 869
= 184 16424
imp 16425 89
all 16426
imp 16427 89
imp 16428 1595
all 16429
all 16430
s 5253
* 16432 5
s 16433
= 8524 16434
imp 16435 89
all 16436
imp 16437 89
* 1 16434
+ 16439 8522
= 17 16440
imp 16441 89
all 16442
imp 16443 89
imp 16444 89
imp 16438 16445
imp 16446 89
imp 16447 89
imp 16431 16448
imp 16449 89
imp 16450 89
imp 563 16451
imp 16452 89
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
all 16457
imp 16458 89
+ 1579 1034
= 184 16460
imp 16461 89
all 16462
imp 16463 89
imp 16464 1810
all 16465
all 16466
s 1476
* 16468 5
s 16469
= 480 16470
imp 16471 89
all 16472
imp 16473 89
* 1 16470
+ 16475 127
= 17 16476
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
imp 16474 16481
imp 16482 89
imp 16483 89
imp 16467 16484
imp 16485 89
imp 16486 89
imp 563 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
all 16493
imp 16494 89
s 16460
= 184 16496
imp 16497 89
all 16498
imp 16499 89
imp 16500 1810
all 16501
all 16502
s 11943
+ 16504 1
s 16468
* 16506 5
s 16507
= 16505 16508
imp 16509 89
all 16510
imp 16511 89
* 1 16508
+ 16513 11943
= 17 16514
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
imp 16512 16519
imp 16520 89
imp 16521 89
imp 16503 16522
imp 16523 89
imp 16524 89
imp 563 16525
imp 16526 89
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
all 16531
imp 16532 89
imp 16495 16533
imp 1137 2574
all 16535
all 16536
= 15226 1146
imp 16538 89
all 16539
imp 16540 89
+ 1151 15224
= 17 16542
imp 16543 89
all 16544
imp 16545 89
imp 16546 89
imp 16541 16547
imp 16548 89
imp 16549 89
imp 16537 16550
imp 16551 89
imp 16552 89
imp 563 16553
imp 16554 89
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
all 16559
imp 16560 89
imp 4482 16561
all 16562
spec 1174 583 3047
spec 16563 148 16564
spec 16534 330 16565
= 15748 16470
imp 16567 89
all 16568
imp 16569 89
+ 16475 11436
= 17 16571
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
imp 16570 16576
imp 16577 89
imp 16578 89
imp 16467 16579
imp 16580 89
imp 16581 89
imp 563 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
all 16588
imp 16589 89
imp 2972 16590
spec 16591 1 3047
mp 1609 16592 3047
mp 16459 16566 16593
subst 16315 16316 16317 16423 16594
subst 16257 16258 163 16285 16595
intro 16596
mp 16106 3047 3047
intro 16598
intro 16599
mp 16108 3047 16600
intro 16601
dne 16602
mp 16106 16597 16603
intro 16604
mp 1609 3047 3047
intro 16606
intro 16607
mp 16108 3047 16608
intro 16609
dne 16610
mp 1609 16605 16611
intro 16612
mp 16109 16613 3047
mp 16221 3047 16614
intro 16615
gen 16616
mp 16111 16181 16617
intro 16618
dne 16619
intro 16620
gen 16621
intro 16622
gen 16623
mp 15978 16105 16624
intro 16625
gen 16626
gen 16627
gen 16628
mp 1522 15923 16629
intro 16630
imp 16115 1292
all 16632
all 16633
= 435 16121
imp 16635 89
all 16636
imp 16637 89
+ 16126 142
= 17 16639
imp 16640 89
all 16641
imp 16642 89
imp 16643 89
imp 16638 16644
imp 16645 89
imp 16646 89
imp 16634 16647
imp 16648 89
imp 16649 89
imp 563 16650
imp 16651 89
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
all 16656
imp 16657 89
imp 16634 16135
imp 16659 89
imp 16660 89
imp 563 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
all 16667
imp 16668 89
imp 16669 119
imp 16658 16670
all 16671
all 16672
imp 1459 16673
all 16674
= 435 550
imp 16676 89
all 16677
imp 16678 89
+ 555 142
= 17 16680
imp 16681 89
all 16682
imp 16683 89
imp 16684 89
imp 16679 16685
imp 16686 89
imp 16687 89
imp 4529 16688
imp 16689 89
imp 16690 89
imp 563 16691
imp 16692 89
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
all 16697
imp 16698 89
imp 4540 119
imp 16699 16700
all 16701
all 16702
ind 1459
mp 4540 4557 3047
subst 281 1 51 16705 3142
spec 4555 5 4556
mp 16699 16707 3047
subst 2346 51 1 16706 16708
intro 16709
intro 16710
gen 16711
gen 16712
mp 16703 16704 16713
= 17 6670
imp 16715 89
imp 2868 16716
imp 16717 89
imp 16718 89
all 16719
imp 15012 1202
all 16721
all 16722
= 480 15020
imp 16724 89
all 16725
imp 16726 89
+ 15025 127
= 17 16728
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
imp 16727 16733
imp 16734 89
imp 16735 89
imp 16723 16736
imp 16737 89
imp 16738 89
imp 563 16739
imp 16740 89
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
imp 1652 16107
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
imp 16747 16752
imp 1137 1595
all 16754
all 16755
imp 16756 1408
imp 16757 89
imp 16758 89
imp 563 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
imp 1869 16148
imp 16768 89
imp 16769 89
all 16770
imp 16771 89
imp 16767 16772
all 16773
spec 1430 127 3047
spec 16774 17 16775
spec 16753 5 16776
mp 16658 16777 3047
= 17 10858
imp 16779 89
imp 1652 16780
imp 16781 89
imp 16782 89
all 16783
= 435 15020
imp 16785 89
all 16786
imp 16787 89
+ 15025 142
= 17 16789
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
imp 16788 16794
imp 16795 89
imp 16796 89
imp 16723 16797
imp 16798 89
imp 16799 89
imp 563 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 15057 1595
all 16809
all 16810
= 480 15066
imp 16812 89
all 16813
imp 16814 89
+ 15071 127
= 17 16816
imp 16817 89
all 16818
imp 16819 89
imp 16820 89
imp 16815 16821
imp 16822 89
imp 16823 89
imp 16811 16824
imp 16825 89
imp 16826 89
imp 563 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
imp 3399 16148
imp 16836 89
imp 16837 89
all 16838
imp 16839 89
imp 16835 16840
spec 16177 127 16178
spec 16841 5 16842
mp 16808 16843 3047
= 11447 1
mp 16779 3047 3047
intro 16846
intro 16847
mp 16781 3047 16848
intro 16849
dne 16850
subst 1993 17 10858 16851 10991
= 11447 11471
imp 1624 14784
imp 16854 89
imp 16855 89
imp 563 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
all 16862
imp 16863 89
= 3508 3374
imp 16865 89
all 16866
imp 16867 89
+ 3379 583
= 17 16869
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
imp 16868 16874
imp 16875 89
imp 16876 89
imp 3371 16877
imp 16878 89
imp 16879 89
imp 563 16880
imp 16881 89
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
all 16886
imp 16887 89
imp 3399 2346
imp 16888 16889
imp 3812 15678
imp 16891 89
imp 16892 89
imp 563 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 3840 119
imp 16901 16902
all 16903
spec 16904 5 3047
spec 16890 1 16905
= 127 584
imp 16907 89
imp 16864 16908
mp 16864 3047 3047
intro 16910
intro 16911
mp 16909 3047 16912
intro 16913
dne 16914
mp 16864 16906 16915
mp 1652 3047 3047
intro 16917
intro 16918
mp 16781 3047 16919
intro 16920
dne 16921
mp 1652 16916 16922
refl 584
law 16924
subst 16853 5 1 16923 16925
subst 16845 10858 17 16852 16926
mp 16907 3047 3047
intro 16928
intro 16929
mp 16909 3047 16930
intro 16931
dne 16932
subst 3862 584 17 16927 16933
mp 13580 3047 16934
intro 16935
gen 16936
mp 16784 16844 16937
intro 16938
dne 16939
mp 37 3047 16940
intro 16941
gen 16942
mp 16720 16778 16943
intro 16944
dne 16945
intro 16946
intro 16947
gen 16948
gen 16949
intro 16950
gen 16951
mp 16675 16714 16952
gen 16953
mp 1461 16631 16954
intro 16955
imp 16720 89
= 127 10858
imp 16958 89
imp 1652 16959
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
* 908 17
s 16965
= 7 16966
imp 16967 89
all 16968
imp 16969 89
* 1 16966
+ 16971 5
= 127 16972
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
imp 16970 16977
imp 16978 89
imp 16979 89
all 16980
= 583 575
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
imp 573 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
all 16991
spec 695 5 3047
spec 16992 1 16993
spec 693 127 16994
= 142 11471
imp 16996 89
imp 3399 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
spec 17000 1 3047
= 142 556
imp 17004 89
all 17005
imp 17006 89
imp 17007 89
imp 554 17008
imp 17009 89
= 862 575
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
imp 573 17015
imp 17016 89
= 862 1194
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
imp 1193 17022
imp 17023 89
imp 17017 17024
imp 1526 17025
all 17026
all 17027
= 184 1531
imp 17029 89
all 17030
imp 17031 89
+ 1536 17
= 142 17033
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
imp 17032 17038
imp 17039 89
imp 17040 89
imp 17028 17041
imp 17042 89
imp 17043 89
imp 17010 17044
imp 17045 89
imp 17046 89
all 17047
imp 17048 89
spec 1650 17 3047
= 270 5001
imp 17051 89
all 17052
imp 17053 89
* 1 5001
+ 17055 51
= 127 17056
imp 17057 89
all 17058
imp 17059 89
imp 17060 89
imp 17054 17061
imp 17062 89
* 587 142
s 17064
= 1279 17065
imp 17066 89
all 17067
imp 17068 89
* 1 17065
+ 17070 1277
= 583 17071
imp 17072 89
all 17073
imp 17074 89
imp 17075 89
imp 17069 17076
imp 17077 89
imp 1091 17078
imp 1186 17079
all 17080
all 17081
imp 17082 16980
imp 17083 89
imp 17084 89
imp 17063 17085
imp 17086 89
spec 17047 5 3047
mp 17063 3047 3047
= 480 3372
imp 17090 89
all 17091
imp 17092 89
= 7 738
imp 17094 89
all 17095
imp 17096 89
* 1 738
+ 17098 5
= 862 17099
imp 17100 89
all 17101
imp 17102 89
imp 17103 89
imp 17097 17104
imp 17105 89
* 399 583
s 17107
= 1189 17108
imp 17109 89
all 17110
imp 17111 89
* 1 17108
+ 17113 1187
= 862 17114
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
imp 17112 17119
imp 17120 89
imp 17106 17121
imp 17093 17122
* 587 862
s 17124
= 1582 17125
imp 17126 89
all 17127
imp 17128 89
* 1 17125
+ 17130 1580
= 869 17131
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
imp 17129 17136
imp 17137 89
imp 878 17138
imp 15057 17139
all 17140
spec 17141 5 3047
spec 17123 1 17142
= 2551 1625
imp 17144 89
all 17145
imp 17146 89
= 3630 5
imp 17148 89
all 17149
imp 17150 89
imp 17151 3056
imp 10468 17152
spec 3069 862 3070
spec 17153 1133 17154
mp 1186 17155 3047
spec 117 862 3047
mp 17147 17156 17157
mp 16115 17143 17158
mp 1091 17159 3047
intro 17160
intro 17161
gen 17162
gen 17163
mp 17082 3047 17164
mp 16979 17165 3047
intro 17166
mp 17084 17089 17167
intro 17168
mp 17087 17088 17169
intro 17170
mp 17049 17050 17171
intro 17172
mp 1652 3047 17173
* 16119 17
s 17175
= 1352 17176
imp 17177 89
all 17178
imp 17179 89
* 1 17176
+ 17181 1350
= 127 17182
imp 17183 89
all 17184
imp 17185 89
imp 17186 89
imp 17180 17187
imp 17188 89
= 435 17176
imp 17190 89
all 17191
imp 17192 89
+ 17181 142
= 127 17194
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
imp 17193 17199
imp 17200 89
* 15018 127
s 17202
= 3508 17203
imp 17204 89
all 17205
imp 17206 89
* 1 17203
+ 17208 583
= 142 17209
imp 17210 89
all 17211
imp 17212 89
imp 17213 89
imp 17207 17214
imp 17215 89
= 7 17203
imp 17217 89
all 17218
imp 17219 89
+ 17208 5
= 142 17221
imp 17222 89
all 17223
imp 17224 89
imp 17225 89
imp 17220 17226
imp 17227 89
imp 17228 3862
imp 17216 17229
* 15064 142
s 17231
= 184 17232
imp 17233 89
all 17234
imp 17235 89
* 1 17232
+ 17237 17
= 583 17238
imp 17239 89
all 17240
imp 17241 89
imp 17242 89
imp 17236 17243
imp 17244 89
= 7 17232
imp 17246 89
all 17247
imp 17248 89
+ 17237 5
= 583 17250
imp 17251 89
all 17252
imp 17253 89
imp 17254 89
imp 17249 17255
imp 17256 89
imp 17257 119
imp 17245 17258
all 17259
= 184 738
imp 17261 89
all 17262
imp 17263 89
+ 17098 17
= 862 17265
imp 17266 89
all 17267
imp 17268 89
imp 17269 89
imp 17264 17270
imp 17271 89
imp 17106 119
imp 17272 17273
all 17274
all 17275
= 869 812
imp 17277 89
all 17278
imp 17279 89
imp 17280 89
imp 810 17281
imp 17282 89
= 869 962
imp 17284 89
all 17285
imp 17286 89
imp 17287 89
imp 961 17288
imp 17289 89
imp 17290 119
imp 17283 17291
all 17292
all 17293
all 17294
spec 975 17 3047
spec 17295 5 17296
spec 17276 434 17297
spec 17260 127 17298
spec 17230 10858 17299
mp 17201 17300 3047
= 3508 908
imp 17302 89
all 17303
imp 17304 89
= 3521 1133
imp 17306 89
all 17307
imp 17308 89
* 1133 127
s 17310
= 7 17311
imp 17312 89
all 17313
imp 17314 89
* 1 17311
+ 17316 5
= 142 17317
imp 17318 89
all 17319
imp 17320 89
imp 17321 89
imp 17315 17322
imp 17323 89
= 1104 17203
imp 17325 89
all 17326
imp 17327 89
+ 17208 1102
= 142 17329
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
imp 17328 17334
imp 17335 89
imp 17324 17336
imp 17309 17337
imp 16115 17079
all 17339
spec 17340 142 3047
spec 17338 1 17341
spec 107 434 3047
mp 17305 17342 17343
mp 16979 17344 3047
mp 17189 17301 17345
mp 16958 17174 17346
intro 17347
mp 16961 17003 17348
intro 17349
mp 17002 3047 17350
intro 17351
gen 17352
mp 16981 16995 17353
intro 17354
dne 17355
intro 17356
mp 1407 3047 3047
intro 17358
intro 17359
mp 1409 3047 17360
intro 17361
dne 17362
mp 1407 17357 17363
intro 17364
mp 1140 3047 3047
intro 17366
intro 17367
mp 1409 3047 17368
intro 17369
dne 17370
mp 1140 17365 17371
intro 17372
mp 1410 3047 3047
intro 17374
intro 17375
mp 1412 3047 17376
intro 17377
dne 17378
mp 1410 17373 17379
intro 17380
mp 563 3047 3047
intro 17382
intro 17383
mp 1412 3047 17384
intro 17385
dne 17386
mp 563 17381 17387
intro 17388
mp 1413 17389 3047
mp 16964 3047 17390
intro 17391
gen 17392
mp 1415 3047 17393
intro 17394
dne 17395
mp 16957 3047 17396
intro 17397
gen 17398
mp 1418 3047 17399
intro 17400
dne 17401
intro 17402
gen 17403
gen 17404
gen 17405
mp 1431 16956 17406
intro 17407
= 17 51
= 435 5001
imp 17410 89
all 17411
imp 17412 89
+ 17055 142
= 127 17414
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
imp 17413 17419
imp 17420 89
= 7 5001
imp 17422 89
all 17423
imp 17424 89
+ 17055 5
= 127 17426
imp 17427 89
all 17428
imp 17429 89
imp 17430 89
imp 17425 17431
imp 17432 89
imp 17433 3421
imp 17421 17434
= 184 4991
imp 17436 89
all 17437
imp 17438 89
* 1 4991
+ 17440 17
= 142 17441
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
imp 17439 17446
imp 17447 89
= 7 4991
imp 17449 89
all 17450
imp 17451 89
+ 17440 5
= 142 17453
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
imp 17452 17458
imp 17459 89
imp 17460 119
imp 17448 17461
all 17462
= 862 812
imp 17464 89
all 17465
imp 17466 89
imp 17467 89
imp 810 17468
imp 17469 89
= 862 962
imp 17471 89
all 17472
imp 17473 89
imp 17474 89
imp 961 17475
imp 17476 89
imp 17477 119
imp 17470 17478
all 17479
all 17480
all 17481
spec 975 5 3047
spec 17482 1 17483
spec 973 0 17484
spec 17463 17 17485
spec 17435 51 17486
mp 1380 17487 3047
mp 563 17488 3047
intro 17489
mp 1380 3047 3047
intro 17491
intro 17492
mp 1382 3047 17493
intro 17494
dne 17495
mp 1380 17490 17496
intro 17497
mp 1368 3047 3047
intro 17499
intro 17500
mp 1382 3047 17501
intro 17502
dne 17503
mp 1368 17498 17504
intro 17505
mp 1383 3047 3047
intro 17507
intro 17508
mp 1385 3047 17509
intro 17510
dne 17511
mp 1383 17506 17512
intro 17513
mp 1385 3047 17384
intro 17515
dne 17516
mp 563 17514 17517
intro 17518
mp 1386 17519 3047
mp 17409 3047 17520
intro 17521
gen 17522
mp 1388 3047 17523
intro 17524
dne 17525
mp 418 3047 17526
intro 17527
gen 17528
mp 1391 3047 17529
intro 17530
dne 17531
intro 17532
gen 17533
gen 17534
mp 1395 17408 17535
intro 17536
imp 1419 89
all 17538
imp 17539 89
imp 1347 17540
all 17541
imp 1392 89
all 17543
imp 17544 89
ind 1347
spec 17543 51 3047
mp 618 17547 13376
intro 17548
mp 17545 17546 17549
imp 16669 89
all 17551
imp 17552 89
spec 17551 1707 3047
s 9349
+ 17555 1
= 17556 16121
imp 17557 89
all 17558
imp 17559 89
+ 16126 9349
= 17 17561
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
imp 17560 17566
imp 17567 89
imp 17568 89
imp 16634 17569
imp 17570 89
imp 17571 89
imp 563 17572
imp 17573 89
imp 17574 89
all 17575
imp 17576 89
imp 17577 89
all 17578
imp 17579 89
imp 1306 17580
s 11513
+ 17582 1
= 17583 1146
imp 17584 89
all 17585
imp 17586 89
+ 1151 11513
= 17 17588
imp 17589 89
all 17590
imp 17591 89
imp 17592 89
imp 17587 17593
imp 17594 89
imp 17595 89
imp 15926 17596
imp 17597 89
imp 17598 89
imp 563 17599
imp 17600 89
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
all 17605
imp 17606 89
imp 1475 17607
all 17608
spec 1174 17 3047
spec 17609 5 17610
spec 17581 1 17611
mp 1132 17612 3047
mp 1171 17554 17613
intro 17614
mp 17553 3047 17615
intro 17616
gen 17617
mp 1346 3047 17618
intro 17619
dne 17620
intro 17621
gen 17622
mp 17542 17550 17623
gen 17624
mp 1349 17537 17625
intro 17626
= 25 51
imp 17628 89
all 17629
imp 17630 89
imp 17631 1756
imp 4540 1234
imp 17633 89
imp 17634 89
all 17635
imp 17636 89
imp 1244 1902
imp 428 17638
imp 17639 89
imp 17637 17640
imp 17641 89
imp 17642 89
imp 13964 17643
imp 17644 89
imp 17645 89
imp 17632 17646
imp 17647 89
imp 17648 89
all 17649
imp 17650 89
imp 287 17651
imp 288 1756
imp 17653 89
imp 17652 17654
imp 17655 89
spec 1340 0 3047
dne 6802
intro 17658
mp 17652 3047 17659
mp 17653 17660 10957
intro 17661
mp 17656 17657 17662
intro 17663
mp 1342 3047 17664
intro 17665
imp 1333 89
all 17667
spec 1268 1 3047
spec 1267 5 17669
imp 2914 89
all 17671
imp 17672 89
spec 17671 1 3047
mp 1334 3047 12890
mp 521 3047 3047
intro 17676
dne 17677
intro 17678
mp 1336 17675 17679
intro 17680
mp 1339 17674 17681
intro 17682
mp 17673 3047 17683
intro 17684
gen 17685
mp 17668 17670 17686
intro 17687
dne 17688
mp 1342 3047 17689
intro 17690
mp 288 17666 17691
intro 17692
dne 17693
gen 17694
gen 17695
mp 1344 17627 17696
intro 17697
imp 13853 89
spec 1268 5 3047
spec 17699 1 17700
imp 1986 89
all 17702
imp 17703 89
imp 2084 89
all 17705
imp 17706 89
spec 17705 5 3047
spec 1968 1 3047
mp 1261 17709 3047
intro 17710
mp 1970 17708 17711
intro 17712
mp 17707 3047 17713
intro 17714
gen 17715
mp 1263 3047 17716
intro 17717
dne 17718
mp 17704 3047 17719
intro 17720
gen 17721
mp 1266 17701 17722
intro 17723
dne 17724
gen 17725
gen 17726
mp 1269 17698 17727
intro 17728
imp 317 17699
all 17730
all 17731
imp 4730 17699
imp 317 13856
all 17734
spec 17735 208 3047
spec 17733 1 17736
mp 4726 17737 4734
gen 17738
intro 17739
all 17733
imp 17731 17741
all 17742
imp 4744 1267
all 17744
ind 17731
mp 17745 17746 4762
imp 1273 89
imp 308 1756
imp 13978 6126
imp 17750 89
imp 17751 89
all 17752
imp 17753 89
imp 309 1250
imp 1243 17755
imp 17756 89
imp 17754 17757
imp 17758 89
imp 17759 89
imp 17749 17760
imp 17761 89
imp 17762 89
imp 13963 17763
imp 17764 89
imp 17765 89
all 17766
imp 17767 89
spec 13852 0 3047
imp 1273 1756
= 64 5
imp 17771 89
imp 4554 17772
imp 17773 89
imp 17774 89
all 17775
imp 17776 89
imp 207 1319
imp 1317 17778
imp 17779 89
imp 17777 17780
imp 17781 89
imp 17782 89
imp 10942 17783
imp 17784 89
imp 17785 89
imp 17770 17786
imp 17787 89
spec 17766 1 3047
mp 17770 3047 10957
imp 4529 607
imp 17791 89
imp 17792 89
imp 563 17793
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
all 17799
imp 17800 89
imp 56 89
imp 17801 17802
imp 17803 89
spec 17775 51 3047
spec 618 17 3047
mp 17801 3047 17806
mp 56 17807 13345
intro 17808
mp 17804 17805 17809
intro 17810
mp 17777 3047 17811
mp 17779 17812 12891
intro 17813
mp 17782 10958 17814
intro 17815
mp 17785 17790 17816
intro 17817
mp 17788 17789 17818
intro 17819
mp 17768 17769 17820
intro 17821
mp 17699 3047 17822
intro 17823
imp 3013 89
all 17825
imp 17826 89
imp 13426 89
all 17828
imp 17829 89
imp 773 17830
spec 17831 1 3047
+ 550 1
= 17833 17
imp 17834 89
all 17835
imp 17836 89
= 7 550
imp 17838 89
all 17839
imp 17840 89
= 184 5001
imp 17842 89
all 17843
imp 17844 89
= 5002 5
imp 17846 89
all 17847
imp 17848 89
imp 17849 201
imp 17845 17850
s 55
spec 4751 17852 4752
spec 17851 5 17853
= 208 17852
= 6 1
imp 17856 201
spec 125 208 3047
spec 17857 17852 17858
= 1 550
= 550 1
+ 1 51
spec 15 1 3047
spec 14 51 17863
+ 5 51
= 1 17865
= 17865 1
+ 1 0
s 17868
s 11371
= 17870 208
add0 1
law 17872
refl 17869
law 17874
subst 17871 17868 1 17873 17875
addS 1 0
law 17877
subst 17867 17869 208 17876 17878
refl 17862
law 17880
subst 17866 17862 208 17879 17881
= 550 208
refl 17852
law 17884
subst 17883 55 1 13345 17885
subst 17861 208 17862 17882 17886
subst 17861 17862 246 17864 17887
subst 17860 17852 246 17888 17885
subst 17856 17862 246 17864 17882
subst 17856 246 17852 17889 17890
mp 17855 17859 17891
mp 17841 17854 17892
= 2341 17
imp 17894 89
all 17895
imp 17896 89
= 17833 2237
imp 17898 89
all 17899
imp 17900 89
= 5002 9503
imp 17902 89
all 17903
imp 17904 89
= 10218 5
imp 17906 89
all 17907
imp 17908 89
imp 17909 17849
imp 17905 17910
= 4992 17
imp 17912 89
all 17913
imp 17914 89
= 4992 5
imp 17916 89
all 17917
imp 17918 89
imp 123 17919
imp 17915 17920
all 17921
spec 140 17852 3047
spec 17922 330 17923
spec 17911 5 17924
= 5002 6649
imp 17926 89
all 17927
imp 17928 89
imp 123 17929
imp 443 17930
imp 1835 17931
all 17932
spec 5019 127 5020
spec 17933 1 17934
spec 5009 1 17935
imp 1179 89
imp 12401 89
imp 17938 2340
spec 359 127 3047
spec 17939 51 17940
mp 17937 17941 3047
mp 1243 17936 17942
= 1245 0
mul0 127
law 17945
subst 17944 0 1 3143 17946
subst 2346 330 0 17947 9566
mp 308 3047 17948
intro 17949
mp 206 17950 10897
intro 17951
mp 3109 10896 17952
mp 250 17943 17953
spec 107 1 3047
mp 107 17954 17955
mp 17901 17925 17956
imp 12233 17909
spec 125 330 3047
spec 17958 5 17959
mp 335 17960 3047
mp 17897 17957 17961
mp 17837 17893 17962
mp 317 17832 17963
imp 2805 89
all 17965
imp 17966 89
imp 6957 89
all 17968
imp 17969 89
imp 7019 89
all 17971
imp 17972 89
= 394 0
imp 3634 17974
imp 2549 17974
imp 15057 3654
all 17977
all 17978
imp 17979 16824
imp 17980 89
imp 17981 89
imp 563 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
all 17988
imp 17989 89
imp 17990 2755
imp 17991 89
imp 17992 89
all 17993
imp 17994 89
imp 17995 6946
imp 17996 89
imp 17997 89
imp 17976 17998
imp 17999 89
imp 18000 89
imp 17975 18001
imp 18002 89
imp 18003 89
all 18004
imp 18005 89
spec 17971 183 3047
= 183 0
imp 2555 18008
imp 1792 18008
imp 15012 2574
all 18011
all 18012
imp 18013 16736
imp 18014 89
imp 18015 89
imp 563 18016
imp 18017 89
imp 18018 89
all 18019
imp 18020 89
imp 18021 89
all 18022
imp 18023 89
imp 18024 13582
imp 18025 89
imp 18026 89
all 18027
imp 18028 89
imp 1836 2601
imp 2537 18030
imp 18031 89
imp 18029 18032
imp 18033 89
imp 18034 89
imp 18010 18035
imp 18036 89
imp 18037 89
imp 18009 18038
imp 18039 89
spec 18004 5 3047
mp 2555 3047 3047
intro 18042
dne 18043
intro 18044
mp 18009 3047 18045
mp 1792 3047 3047
intro 18047
dne 18048
intro 18049
mp 18010 3047 18050
imp 16115 1810
all 18052
all 18053
= 16505 16121
imp 18055 89
all 18056
imp 18057 89
+ 16126 11943
= 17 18059
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
imp 18058 18064
imp 18065 89
imp 18066 89
imp 18054 18067
imp 18068 89
imp 18069 89
imp 563 18070
imp 18071 89
imp 18072 89
all 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
* 11471 5
= 18079 142
imp 18080 89
imp 18078 18081
imp 18082 89
spec 18027 11471 3047
= 15226 15020
imp 18085 89
all 18086
imp 18087 89
+ 15025 15224
= 17 18089
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
imp 18088 18094
imp 18095 89
imp 18096 89
imp 18013 18097
imp 18098 89
imp 18099 89
imp 563 18100
imp 18101 89
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
all 18106
imp 18107 89
imp 2628 18108
spec 15297 17 15298
spec 18109 1 18110
mp 1869 18111 3047
mp 18078 3047 18112
* 1102 17
= 18114 1
* 862 64
* 869 8701
= 18117 1
= 18117 2596
refl 18116
law 18120
subst 18119 64 127 3047 18121
subst 18118 8522 142 3047 18122
* 1 1350
= 1 18117
* 1 6649
* 5 11604
= 18127 59
refl 18126
law 18129
subst 18128 6649 1350 11607 18130
spec 11475 5 11476
* 1837 5
* 10012 17
= 18134 1707
refl 18133
law 18136
subst 18135 1837 11471 11481 18137
= 1 18134
spec 11488 5 11494
subst 18139 18133 18116 18140 18137
subst 18118 18133 18079 18138 18141
subst 18118 18079 18126 18132 18142
subst 18118 18126 18124 18131 18143
subst 18125 18116 18124 18144 18121
subst 18115 18126 18124 18131 18132
subst 18115 18124 18116 18145 18146
subst 18115 18116 142 18123 18147
mp 18080 18113 18148
intro 18149
mp 18083 18084 18150
intro 18151
mp 18029 3047 18152
mp 2537 3047 3047
= 2596 0
mul0 862
law 18156
subst 18155 0 127 3542 18157
= 1 15637
refl 8522
law 18160
subst 18159 8522 142 3047 18161
subst 5038 8522 0 18158 18162
mp 1792 3047 18163
intro 18164
mp 1318 18154 18165
intro 18166
intro 18167
mp 18031 18153 18168
intro 18169
mp 18034 18051 18170
intro 18171
mp 18037 18046 18172
intro 18173
mp 18040 18041 18174
intro 18175
mp 18006 18007 18176
intro 18177
intro 18178
mp 1233 3047 3047
intro 18180
intro 18181
mp 13151 3047 18182
intro 18183
dne 18184
mp 1233 18179 18185
intro 18186
mp 1869 3047 3047
intro 18188
intro 18189
mp 13151 3047 18190
intro 18191
dne 18192
mp 1869 18187 18193
intro 18194
mp 13152 18195 3047
mp 17973 3047 18196
intro 18197
gen 18198
mp 13154 3047 18199
intro 18200
dne 18201
intro 18202
mp 13157 3047 3047
intro 18204
intro 18205
mp 13159 3047 18206
intro 18207
dne 18208
mp 13157 18203 18209
intro 18210
mp 13155 3047 3047
intro 18212
intro 18213
mp 13159 3047 18214
intro 18215
dne 18216
mp 13155 18211 18217
intro 18218
mp 13160 3047 3047
intro 18220
intro 18221
mp 13162 3047 18222
intro 18223
dne 18224
mp 13160 18219 18225
intro 18226
mp 13162 3047 14559
intro 18228
dne 18229
mp 1182 18227 18230
intro 18231
mp 13163 3047 3047
intro 18233
intro 18234
mp 13165 3047 18235
intro 18236
dne 18237
mp 13163 18232 18238
intro 18239
mp 1854 3047 3047
intro 18241
intro 18242
mp 13165 3047 18243
intro 18244
dne 18245
mp 1854 18240 18246
intro 18247
mp 13166 18248 3047
mp 17970 3047 18249
intro 18250
gen 18251
mp 13168 3047 18252
intro 18253
dne 18254
mp 17967 3047 18255
intro 18256
gen 18257
mp 13855 17964 18258
intro 18259
dne 18260
mp 17827 3047 18261
intro 18262
gen 18263
mp 337 3047 18264
intro 18265
dne 18266
mp 17699 3047 18267
intro 18268
mp 1319 17824 18269
intro 18270
dne 18271
mp 17699 3047 18272
intro 18273
mp 206 3047 3047
intro 18275
dne 18276
intro 18277
intro 18278
mp 17779 17812 18279
intro 18280
mp 17782 10958 18281
intro 18282
mp 17785 17790 18283
intro 18284
mp 17788 17789 18285
intro 18286
mp 17768 17769 18287
intro 18288
mp 17699 3047 18289
intro 18290
mp 207 18274 18291
intro 18292
dne 18293
mp 17699 3047 18294
intro 18295
imp 980 274
imp 1243 18297
spec 8369 17 8370
spec 18298 51 18299
mp 1317 18300 3047
mp 1273 18301 3047
mp 8359 8360 18302
intro 18303
dne 18304
intro 18305
intro 18306
mp 17779 17812 18307
intro 18308
mp 17782 10958 18309
intro 18310
mp 17785 17790 18311
intro 18312
mp 17788 17789 18313
intro 18314
mp 17768 17769 18315
intro 18316
mp 17699 3047 18317
intro 18318
mp 17748 18296 18319
intro 18320
dne 18321
intro 18322
imp 2299 17830
spec 18324 1 3047
mp 773 18325 6848
intro 18326
gen 18327
mp 17735 18323 18328
intro 18329
gen 18330
intro 18331
gen 18332
mp 17743 17747 18333
mp 17732 17740 18334
gen 18335
mp 1269 17729 18336
intro 18337
s 9363
+ 18339 1
= 18340 16121
imp 18341 89
all 18342
imp 18343 89
+ 16126 9363
= 17 18345
imp 18346 89
all 18347
imp 18348 89
imp 18349 89
imp 18344 18350
imp 18351 89
imp 18352 89
imp 16634 18353
imp 18354 89
imp 18355 89
imp 563 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
s 9461
+ 18365 1
= 18366 15020
imp 18367 89
all 18368
imp 18369 89
+ 15025 9461
= 17 18371
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
imp 18370 18376
imp 18377 89
imp 18378 89
imp 16723 18379
imp 18380 89
imp 18381 89
imp 563 18382
imp 18383 89
imp 18384 89
all 18385
imp 18386 89
imp 18387 89
all 18388
imp 18389 89
= 7 735
imp 18391 89
all 18392
imp 18393 89
* 1 735
+ 18395 5
= 862 18396
imp 18397 89
all 18398
imp 18399 89
imp 18400 89
imp 18394 18401
imp 18402 89
imp 18403 582
imp 15012 18404
all 18405
all 18406
imp 18407 89
imp 18378 18408
imp 18409 89
imp 18410 89
all 18411
imp 18412 89
imp 18413 89
all 18414
imp 878 582
imp 15057 18416
all 18417
all 18418
imp 18419 89
imp 16823 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
imp 18425 89
all 18426
imp 18427 89
= 1067 1036
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
imp 1033 18433
imp 18434 89
imp 18435 582
imp 1027 18436
all 18437
all 18438
imp 18439 89
imp 1023 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
imp 18445 89
all 18446
imp 18447 89
all 18448
all 18449
spec 1059 5 3047
spec 18450 1 18451
spec 1057 394 18452
spec 18428 2454 18453
* 862 1034
s 18455
+ 18456 1
= 18457 15066
imp 18458 89
all 18459
imp 18460 89
+ 15071 18455
= 17 18462
imp 18463 89
all 18464
imp 18465 89
imp 18466 89
imp 18461 18467
imp 18468 89
imp 18469 89
imp 16811 18470
imp 18471 89
imp 18472 89
imp 563 18473
imp 18474 89
imp 18475 89
all 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
imp 15102 1810
all 18482
all 18483
* 869 1067
s 18485
+ 18486 1
= 18487 15108
imp 18488 89
all 18489
imp 18490 89
+ 15113 18485
= 17 18492
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
imp 18491 18497
imp 18498 89
imp 18499 89
imp 18484 18500
imp 18501 89
imp 18502 89
imp 563 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
= 127 556
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
imp 554 18516
imp 18517 89
= 583 1587
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
imp 1586 18523
imp 18524 89
imp 16988 18525
imp 15057 18526
all 18527
all 18528
= 127 18462
imp 18530 89
all 18531
imp 18532 89
imp 18533 89
imp 18461 18534
imp 18535 89
imp 18536 89
imp 18529 18537
imp 18538 89
imp 18539 89
imp 18518 18540
imp 18541 89
imp 18542 89
all 18543
imp 18544 89
spec 18509 5 3047
spec 18543 1 3047
= 270 4991
imp 18548 89
all 18549
imp 18550 89
+ 17440 51
= 142 18552
imp 18553 89
all 18554
imp 18555 89
imp 18556 89
imp 18551 18557
imp 18558 89
= 246 1625
imp 18560 89
all 18561
imp 18562 89
* 51 142
s 18564
= 7 18565
imp 18566 89
all 18567
imp 18568 89
* 1 18565
+ 18570 5
= 583 18571
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
imp 18569 18576
imp 18577 89
imp 18578 17433
imp 18563 18579
spec 18406 0 3047
spec 18580 51 18581
spec 623 583 3047
mp 3520 18582 18583
mp 18559 18584 3047
mp 563 3047 18585
= 5 869
imp 18587 89
* 587 583
s 18589
= 1189 18590
imp 18591 89
all 18592
imp 18593 89
* 1 18590
+ 18595 1187
= 862 18596
imp 18597 89
all 18598
imp 18599 89
imp 18600 89
imp 18594 18601
imp 18602 89
+ 587 1
= 18604 3372
imp 18605 89
all 18606
imp 18607 89
= 400 3813
imp 18609 89
all 18610
imp 18611 89
* 399 862
s 18613
= 7 18614
imp 18615 89
all 18616
imp 18617 89
* 1 18614
+ 18619 5
= 869 18620
imp 18621 89
all 18622
imp 18623 89
imp 18624 89
imp 18618 18625
imp 18626 89
* 399 142
s 18628
= 7 18629
imp 18630 89
all 18631
imp 18632 89
* 1 18629
+ 18634 5
= 583 18635
imp 18636 89
all 18637
imp 18638 89
imp 18639 89
imp 18633 18640
imp 18641 89
imp 18627 18642
imp 18612 18643
imp 1043 18403
imp 15102 18645
all 18646
spec 18647 6 3047
spec 18644 11836 18648
= 400 6
imp 18650 89
all 18651
imp 18652 89
imp 3056 18653
spec 190 6 3047
spec 18654 869 18655
mp 1526 18656 3047
mp 18608 18649 18657
* 394 862
s 18659
= 7 18660
imp 18661 89
all 18662
imp 18663 89
* 1 18660
+ 18665 5
= 869 18666
imp 18667 89
all 18668
imp 18669 89
imp 18670 89
imp 18664 18671
imp 18672 89
= 1582 18614
imp 18674 89
all 18675
imp 18676 89
+ 18619 1580
= 869 18678
imp 18679 89
all 18680
imp 18681 89
imp 18682 89
imp 18677 18683
imp 18684 89
imp 18673 18685
imp 10493 18686
* 587 869
s 18688
= 1797 18689
imp 18690 89
all 18691
imp 18692 89
* 1 18689
+ 18694 1795
= 1034 18695
imp 18696 89
all 18697
imp 18698 89
imp 18699 89
imp 18693 18700
imp 18701 89
imp 1043 18702
imp 3368 18703
all 18704
spec 18705 5 3047
spec 18687 1 18706
mp 1526 18707 3047
all 18647
imp 15146 1077
all 18710
all 18711
= 480 3813
imp 18713 89
all 18714
imp 18715 89
imp 969 18673
imp 18716 18717
imp 18712 18718
s 2558
= 184 18720
imp 18721 89
all 18722
imp 18723 89
* 183 1067
s 18725
= 7 18726
imp 18727 89
all 18728
imp 18729 89
* 1 18726
+ 18731 5
= 1579 18732
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
imp 18730 18737
imp 18738 89
imp 18739 1043
imp 18724 18740
all 18741
all 18742
imp 18403 1043
imp 15102 18744
imp 18743 18745
all 18746
* 183 1579
s 18748
= 7 18749
imp 18750 89
all 18751
imp 18752 89
* 1 18749
+ 18754 5
= 1794 18755
imp 18756 89
all 18757
imp 18758 89
imp 18759 89
imp 18753 18760
imp 18761 89
imp 18762 1076
imp 861 18763
all 18764
all 18765
imp 878 1076
imp 1084 18767
imp 18766 18768
all 18769
all 18770
* 183 1794
s 18772
= 7 18773
imp 18774 89
all 18775
imp 18776 89
* 1 18773
+ 18778 5
= 2558 18779
imp 18780 89
all 18781
imp 18782 89
imp 18783 89
imp 18777 18784
imp 18785 89
= 1579 871
imp 18787 89
all 18788
imp 18789 89
imp 18790 89
imp 868 18791
imp 18792 89
imp 18786 18793
imp 861 18794
all 18795
all 18796
= 1034 988
imp 18798 89
all 18799
imp 18800 89
imp 18801 89
imp 986 18802
imp 18803 89
imp 18804 18739
imp 1084 18805
imp 18797 18806
all 18807
all 18808
all 18809
* 183 2558
s 18811
= 7 18812
imp 18813 89
all 18814
imp 18815 89
* 1 18812
+ 18817 5
= 3638 18818
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
imp 18816 18823
imp 18824 89
imp 18825 878
imp 861 18826
all 18827
all 18828
imp 1091 18762
imp 1084 18830
imp 18829 18831
all 18832
all 18833
all 18834
all 18835
= 4258 1069
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
imp 1066 18841
imp 18842 89
imp 18843 878
imp 861 18844
all 18845
all 18846
= 2558 871
imp 18848 89
all 18849
imp 18850 89
imp 18851 89
imp 868 18852
imp 18853 89
imp 1091 18854
imp 1084 18855
imp 18847 18856
all 18857
all 18858
all 18859
all 18860
all 18861
spec 1100 583 3047
spec 18862 142 18863
spec 18836 127 18864
spec 18810 17 18865
spec 18771 1625 18866
spec 18747 5 18867
spec 18719 1 18868
mp 18709 18869 3047
mp 15012 18870 3047
mp 582 18871 3047
mp 18403 18708 18872
mp 18603 18658 18873
intro 18874
= 25 1034
imp 18876 89
all 18877
imp 18878 89
imp 2347 3056
imp 136 18880
spec 225 5 3047
spec 18881 869 18882
spec 6844 869 6845
mp 15012 18884 3047
mp 18879 18883 18885
mp 18588 18886 3047
mp 1526 18875 18887
mp 1201 3047 18888
intro 18889
* 17 1579
s 18891
+ 18892 1
s 6
* 18894 142
s 18895
= 18893 18896
imp 18897 89
all 18898
imp 18899 89
* 1 18896
+ 18901 18891
= 583 18902
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
imp 18900 18907
imp 18908 89
subst 515 5 869 3047 6819
* 15150 142
s 18911
= 1582 18912
imp 18913 89
all 18914
imp 18915 89
* 1 18912
+ 18917 1580
= 583 18918
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
imp 18916 18923
imp 18924 89
* 3372 127
s 18926
= 7 18927
imp 18928 89
all 18929
imp 18930 89
* 1 18927
+ 18932 5
= 142 18933
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
imp 18931 18938
imp 18939 89
= 10767 18927
imp 18941 89
all 18942
imp 18943 89
+ 18932 869
= 142 18945
imp 18946 89
all 18947
imp 18948 89
imp 18949 89
imp 18944 18950
imp 18951 89
+ 3372 1
* 3813 142
s 18954
= 18953 18955
imp 18956 89
all 18957
imp 18958 89
* 1 18955
+ 18960 1034
= 583 18961
imp 18962 89
all 18963
imp 18964 89
imp 18965 89
imp 18959 18966
imp 18967 89
= 7 18955
imp 18969 89
all 18970
imp 18971 89
+ 18960 5
= 583 18973
imp 18974 89
all 18975
imp 18976 89
imp 18977 89
imp 18972 18978
imp 18979 89
imp 18980 10798
imp 18968 18981
* 7698 583
s 18983
= 184 18984
imp 18985 89
all 18986
imp 18987 89
* 1 18984
+ 18989 17
= 862 18990
imp 18991 89
all 18992
imp 18993 89
imp 18994 89
imp 18988 18995
imp 18996 89
= 7 18984
imp 18998 89
all 18999
imp 19000 89
+ 18989 5
= 862 19002
imp 19003 89
all 19004
imp 19005 89
imp 19006 89
imp 19001 19007
imp 19008 89
imp 19009 119
imp 18997 19010
all 19011
= 184 18660
imp 19013 89
all 19014
imp 19015 89
+ 18665 17
= 869 19017
imp 19018 89
all 19019
imp 19020 89
imp 19021 89
imp 19016 19022
imp 19023 89
imp 18673 119
imp 19024 19025
all 19026
all 19027
= 1034 812
imp 19029 89
all 19030
imp 19031 89
imp 19032 89
imp 810 19033
imp 19034 89
= 1034 962
imp 19036 89
all 19037
imp 19038 89
imp 19039 89
imp 961 19040
imp 19041 89
imp 19042 119
imp 19035 19043
all 19044
all 19045
all 19046
spec 975 127 3047
spec 19047 17 19048
spec 19028 869 19049
spec 19012 862 19050
spec 18982 1 19051
* 3372 583
s 19053
= 10767 19054
imp 19055 89
all 19056
imp 19057 89
* 1 19054
+ 19059 869
= 862 19060
imp 19061 89
all 19062
imp 19063 89
imp 19064 89
imp 19058 19065
imp 19066 89
= 18953 3372
imp 19068 89
all 19069
imp 19070 89
+ 3813 1
= 19072 3813
imp 19073 89
all 19074
imp 19075 89
* 3813 862
s 19077
= 7 19078
imp 19079 89
all 19080
imp 19081 89
* 1 19078
+ 19083 5
= 869 19084
imp 19085 89
all 19086
imp 19087 89
imp 19088 89
imp 19082 19089
imp 19090 89
imp 19091 18980
imp 19076 19092
spec 18647 869 3047
spec 19093 862 19094
spec 107 1625 3047
mp 19071 19095 19096
mp 19067 19097 3047
mp 18952 19052 19098
= 184 775
imp 19100 89
all 19101
imp 19102 89
* 1 775
+ 19104 17
= 583 19105
imp 19106 89
all 19107
imp 19108 89
imp 19109 89
imp 19103 19110
imp 19111 89
subst 19112 5 869 3047 3047
mp 18940 19099 19113
subst 18925 862 1 19114 3047
subst 18909 869 5 18910 19115
mp 1201 3047 19116
intro 19117
mp 18588 18890 19118
intro 19119
dne 19120
intro 19121
intro 19122
gen 19123
gen 19124
mp 16723 3047 19125
mp 18378 19126 3047
intro 19127
mp 18381 18586 19128
intro 19129
mp 18384 18547 19130
intro 19131
mp 18545 18546 19132
intro 19133
intro 19134
mp 18407 3047 3047
intro 19136
intro 19137
mp 18409 3047 19138
intro 19139
dne 19140
mp 18407 19135 19141
intro 19142
mp 18378 3047 3047
intro 19144
intro 19145
mp 18409 3047 19146
intro 19147
dne 19148
mp 18378 19143 19149
intro 19150
mp 18410 19151 3047
mp 18511 3047 19152
intro 19153
gen 19154
mp 18412 3047 19155
intro 19156
dne 19157
mp 18481 3047 19158
intro 19159
gen 19160
mp 18415 18454 19161
intro 19162
dne 19163
intro 19164
mp 1023 3047 3047
intro 19166
intro 19167
mp 1122 3047 19168
intro 19169
dne 19170
mp 1023 19165 19171
intro 19172
mp 1120 3047 3047
intro 19174
intro 19175
mp 1122 3047 19176
intro 19177
dne 19178
mp 1120 19173 19179
intro 19180
mp 1123 3047 3047
intro 19182
intro 19183
mp 1125 3047 19184
intro 19185
dne 19186
mp 1123 19181 19187
intro 19188
mp 1125 3047 17384
intro 19190
dne 19191
mp 563 19189 19192
intro 19193
mp 1126 19194 3047
mp 18390 3047 19195
intro 19196
gen 19197
mp 1128 3047 19198
intro 19199
dne 19200
mp 18364 3047 19201
intro 19202
gen 19203
mp 1131 3047 19204
intro 19205
dne 19206
intro 19207
gen 19208
gen 19209
gen 19210
mp 1175 18338 19211
intro 19212
* 394 869
s 19214
= 7 19215
imp 19216 89
all 19217
imp 19218 89
* 1 19215
+ 19220 5
= 1034 19221
imp 19222 89
all 19223
imp 19224 89
imp 19225 89
imp 19219 19226
imp 19227 89
imp 19228 89
all 19229
imp 1076 89
all 19231
imp 19232 89
= 1579 575
imp 19234 89
all 19235
imp 19236 89
imp 19237 89
imp 573 19238
imp 19239 89
imp 19240 89
all 19241
imp 19242 89
all 19243
spec 695 862 3047
spec 19244 583 19245
spec 19233 5 19246
= 184 19215
imp 19248 89
all 19249
imp 19250 89
+ 19220 17
= 1034 19252
imp 19253 89
all 19254
imp 19255 89
imp 19256 89
imp 19251 19257
imp 19258 89
* 434 1034
s 19260
= 7 19261
imp 19262 89
all 19263
imp 19264 89
* 1 19261
+ 19266 5
= 1067 19267
imp 19268 89
all 19269
imp 19270 89
imp 19271 89
imp 19265 19272
imp 19273 89
* 434 862
s 19275
= 184 19276
imp 19277 89
all 19278
imp 19279 89
* 1 19276
+ 19281 17
= 869 19282
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
imp 19280 19287
imp 19288 89
= 7 19276
imp 19290 89
all 19291
imp 19292 89
+ 19281 5
= 869 19294
imp 19295 89
all 19296
imp 19297 89
imp 19298 89
imp 19293 19299
imp 19300 89
imp 19301 119
imp 19289 19302
* 908 869
s 19304
= 184 19305
imp 19306 89
all 19307
imp 19308 89
* 1 19305
+ 19310 17
= 1034 19311
imp 19312 89
all 19313
imp 19314 89
imp 19315 89
imp 19309 19316
imp 19317 89
= 7 19305
imp 19319 89
all 19320
imp 19321 89
+ 19310 5
= 1034 19323
imp 19324 89
all 19325
imp 19326 89
imp 19327 89
imp 19322 19328
imp 19329 89
imp 19330 119
imp 19318 19331
all 19332
* 394 1034
s 19334
= 184 19335
imp 19336 89
all 19337
imp 19338 89
* 1 19335
+ 19340 17
= 1067 19341
imp 19342 89
all 19343
imp 19344 89
imp 19345 89
imp 19339 19346
imp 19347 89
= 7 19335
imp 19349 89
all 19350
imp 19351 89
+ 19340 5
= 1067 19353
imp 19354 89
all 19355
imp 19356 89
imp 19357 89
imp 19352 19358
imp 19359 89
imp 19360 119
imp 19348 19361
all 19362
all 19363
= 1579 812
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
imp 810 19369
imp 19370 89
= 1579 962
imp 19372 89
all 19373
imp 19374 89
imp 19375 89
imp 961 19376
imp 19377 89
imp 19378 119
imp 19371 19379
all 19380
all 19381
all 19382
spec 975 583 3047
spec 19383 142 19384
spec 19364 17 19385
spec 19333 1 19386
spec 19303 5 19387
= 480 142
imp 19389 89
all 19390
imp 19391 89
= 435 583
imp 19393 89
all 19394
imp 19395 89
imp 19274 19301
imp 19396 19397
imp 1027 18740
all 19399
spec 19400 17 3047
spec 19398 1 19401
mp 19392 19402 3047
mp 19228 19403 3047
mp 17106 19388 19404
mp 17272 19405 3047
subst 19274 1 5 19406 3047
mp 19259 3047 19407
intro 19408
gen 19409
mp 19230 19247 19410
intro 19411
dne 19412
intro 19413
intro 19414
intro 19415
gen 19416
gen 19417
gen 19418
gen 19419
gen 19420
gen 19421
gen 19422
mp 1101 19213 19423
intro 19424
imp 722 278
imp 250 19426
all 19427
+ 583 17
+ 19429 1
= 19430 5
imp 19431 89
all 19432
imp 19433 89
imp 19434 89
imp 19428 19435
imp 19436 89
imp 19437 89
imp 250 19438
imp 19439 89
imp 19440 89
all 19441
+ 862 127
+ 19443 1
= 19444 5
imp 19445 89
all 19446
imp 19447 89
imp 19448 89
imp 647 19449
imp 19450 89
imp 19451 89
imp 250 19452
imp 19453 89
imp 19454 89
all 19455
imp 19456 89
spec 657 128 3047
spec 19457 5 19458
imp 1076 582
imp 1186 19460
all 19461
all 19462
imp 19463 89
imp 1443 19464
imp 19465 89
imp 19466 89
all 19467
imp 19468 89
imp 19469 89
all 19470
imp 19471 89
imp 1043 995
imp 1027 19473
all 19474
all 19475
imp 19476 89
all 19477
imp 3159 278
imp 250 19479
all 19480
imp 1076 995
imp 1186 19482
all 19483
all 19484
imp 19485 89
all 19486
imp 19487 89
imp 10669 19488
imp 19481 19489
imp 250 19490
imp 18739 995
imp 861 19492
all 19493
all 19494
imp 19495 89
all 19496
imp 19497 89
imp 14216 19498
imp 647 19499
imp 250 19500
all 19501
= 1794 871
imp 19503 89
all 19504
imp 19505 89
imp 19506 89
imp 868 19507
imp 19508 89
imp 19509 995
imp 861 19510
all 19511
all 19512
imp 19513 89
all 19514
imp 19515 89
imp 17151 19516
imp 647 19517
imp 250 19518
all 19519
all 19520
spec 1008 142 3047
spec 19521 127 19522
spec 19502 17 19523
spec 19491 1 19524
mp 250 19525 3047
mp 19428 19526 3047
= 1673 19429
imp 19528 89
all 19529
imp 19530 89
= 1786 19443
imp 19532 89
all 19533
imp 19534 89
imp 19448 10669
imp 19535 19536
imp 123 14216
imp 5220 19538
all 19539
spec 140 142 3047
spec 19540 12207 19541
spec 19537 1 19542
= 12207 12207
spec 19529 5 3047
refl 12207
law 19546
mp 19544 19545 19547
intro 19548
mp 19531 19543 19549
mp 19434 19550 3047
mp 12401 19527 19551
= 3508 1531
imp 19553 89
all 19554
imp 19555 89
+ 1536 583
= 17 19557
imp 19558 89
all 19559
imp 19560 89
imp 19561 89
imp 19556 19562
imp 19563 89
imp 18739 582
imp 1526 19565
all 19566
all 19567
imp 19568 89
imp 19564 19569
imp 19570 89
imp 19571 89
all 19572
imp 19573 89
imp 19574 89
all 19575
imp 19576 89
* 908 127
s 19578
= 435 19579
imp 19580 89
all 19581
imp 19582 89
* 1 19579
+ 19584 142
= 5 19585
imp 19586 89
all 19587
imp 19588 89
imp 19589 89
imp 19583 19590
imp 19591 89
= 142 18396
imp 19593 89
all 19594
imp 19595 89
imp 19596 89
imp 18394 19597
imp 19598 89
= 127 18396
imp 19600 89
all 19601
imp 19602 89
imp 19603 89
imp 18394 19604
imp 19605 89
imp 19599 19606
imp 1186 19607
all 19608
all 19609
imp 19610 89
imp 19592 19611
imp 19612 89
imp 19613 89
all 19614
imp 3159 510
imp 250 19616
all 19617
imp 10673 847
imp 250 19619
all 19620
* 1133 142
s 19622
= 184 19623
imp 19624 89
all 19625
imp 19626 89
* 1 19623
+ 19628 17
= 5 19629
imp 19630 89
all 19631
imp 19632 89
imp 19633 89
imp 19627 19634
imp 19635 89
= 583 871
imp 19637 89
all 19638
imp 19639 89
imp 19640 89
imp 868 19641
imp 19642 89
imp 19643 885
imp 1526 19644
all 19645
all 19646
imp 19647 89
imp 19636 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 644 19653
imp 19621 19654
imp 843 19655
imp 644 726
imp 250 19657
all 19658
= 5 17265
imp 19660 89
all 19661
imp 19662 89
imp 19663 89
imp 17264 19664
imp 19665 89
= 862 1036
imp 19667 89
all 19668
imp 19669 89
imp 19670 89
imp 1033 19671
imp 19672 89
= 127 1036
imp 19674 89
all 19675
imp 19676 89
imp 19677 89
imp 1033 19678
imp 19679 89
imp 19673 19680
imp 861 19681
all 19682
all 19683
imp 19684 89
imp 19666 19685
imp 19686 89
imp 19687 89
all 19688
imp 19689 89
imp 722 19690
imp 19659 19691
imp 718 19692
all 19693
spec 901 1 3047
spec 900 5 19695
spec 19694 127 19696
spec 19656 17 19697
mp 443 19698 3047
mp 19618 19699 3047
= 19444 17
imp 19701 89
all 19702
imp 19703 89
= 128 19443
imp 19705 89
all 19706
imp 19707 89
+ 869 142
= 143 19709
imp 19710 89
all 19711
imp 19712 89
+ 19709 1
= 19714 5
imp 19715 89
all 19716
imp 19717 89
imp 19718 980
imp 19713 19719
imp 123 12401
imp 12351 19721
all 19722
spec 140 17 3047
spec 19723 19429 19724
spec 19720 5 19725
+ 17 583
= 19727 19429
spec 19706 583 3047
spec 11863 583 11864
mp 19728 19729 19730
intro 19731
mp 19708 19726 19732
mp 19704 19733 3047
mp 132 19700 19734
= 3521 1627
imp 19736 89
all 19737
imp 19738 89
+ 1632 862
= 17 19740
imp 19741 89
all 19742
imp 19743 89
imp 19744 89
imp 19739 19745
imp 19746 89
imp 18762 582
imp 1621 19748
all 19749
all 19750
imp 19751 89
imp 19747 19752
imp 19753 89
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
all 19758
imp 19759 89
spec 19758 1 3047
imp 1076 19606
imp 1186 19762
all 19763
all 19764
imp 19765 89
imp 19592 19766
imp 19767 89
spec 19572 17 3047
mp 19592 3047 3047
= 583 18666
imp 19771 89
all 19772
imp 19773 89
imp 19774 89
imp 18664 19775
imp 19776 89
= 142 18666
imp 19778 89
all 19779
imp 19780 89
imp 19781 89
imp 18664 19782
imp 19783 89
imp 19777 19784
imp 10468 19785
= 583 1036
imp 19787 89
all 19788
imp 19789 89
imp 19790 89
imp 1033 19791
imp 19792 89
imp 19673 19793
imp 1621 19794
all 19795
spec 19796 5 3047
spec 19786 1 19797
mp 1186 19798 3047
* 394 1067
s 19800
= 7 19801
imp 19802 89
all 19803
imp 19804 89
* 1 19801
+ 19806 5
= 1579 19807
imp 19808 89
all 19809
imp 19810 89
imp 19811 89
imp 19805 19812
imp 19813 89
imp 19814 19777
imp 10468 19815
imp 18762 19673
imp 1621 19817
all 19818
spec 19819 5 3047
spec 19816 1 19820
mp 1186 19821 3047
mp 1076 19822 3047
mp 19599 19799 19823
intro 19824
intro 19825
gen 19826
gen 19827
mp 19765 19770 19828
intro 19829
mp 19768 19769 19830
intro 19831
mp 19574 19761 19832
intro 19833
intro 19834
mp 19610 3047 3047
intro 19836
intro 19837
mp 19612 3047 19838
intro 19839
dne 19840
mp 19610 19835 19841
intro 19842
intro 19770
intro 19844
mp 19612 3047 19845
intro 19846
dne 19847
mp 19592 19843 19848
intro 19849
mp 19613 19850 3047
mp 19760 3047 19851
intro 19852
gen 19853
mp 19615 19735 19854
intro 19855
dne 19856
mp 19577 3047 19857
intro 19858
gen 19859
mp 19478 19552 19860
intro 19861
dne 19862
intro 19863
mp 19434 3047 3047
intro 19865
intro 19866
mp 19436 3047 19867
intro 19868
dne 19869
mp 19434 19864 19870
intro 19871
mp 19428 3047 3047
intro 19873
intro 19874
mp 19436 3047 19875
intro 19876
dne 19877
mp 19428 19872 19878
intro 19879
mp 19437 3047 3047
intro 19881
intro 19882
mp 19439 3047 19883
intro 19884
dne 19885
mp 19437 19880 19886
intro 19887
mp 250 3047 3047
intro 19889
intro 19890
mp 19439 3047 19891
intro 19892
dne 19893
mp 250 19888 19894
intro 19895
mp 19440 19896 3047
mp 19472 3047 19897
intro 19898
gen 19899
mp 19442 19459 19900
intro 19901
dne 19902
gen 19903
gen 19904
gen 19905
gen 19906
mp 1060 19425 19907
intro 19908
imp 1043 19606
imp 2388 19910
all 19911
all 19912
imp 19913 89
all 19914
imp 19915 89
imp 644 19916
all 19917
spec 19917 5 3047
mp 4989 19919 5060
intro 19920
= 184 434
imp 19922 89
all 19923
imp 19924 89
imp 19925 19910
all 19926
all 19927
imp 19928 89
all 19929
imp 19930 89
imp 773 19931
imp 19917 19932
all 19933
imp 567 996
all 19935
all 19936
imp 19937 89
all 19938
imp 19939 89
imp 3132 19940
ind 19917
= 0 575
imp 19943 89
all 19944
imp 19945 89
imp 19946 89
imp 573 19947
imp 19948 89
imp 18403 19949
imp 567 19950
all 19951
all 19952
spec 19938 0 3047
= 480 0
imp 19955 89
all 19956
imp 19957 89
imp 112 3056
imp 19958 19959
spec 3069 0 3070
spec 19960 5 19961
mp 567 19962 3047
mp 3132 19963 3136
mp 3046 3048 19964
intro 19965
dne 19966
intro 19967
intro 19968
gen 19969
gen 19970
mp 19953 19954 19971
intro 19972
intro 19973
mp 19941 19942 19974
mp 644 3047 3047
= 184 908
imp 19977 89
all 19978
imp 19979 89
imp 1076 885
imp 19980 19981
all 19982
all 19983
imp 19984 89
all 19985
imp 19986 89
imp 18673 89
all 19988
imp 1043 89
all 19990
imp 19991 89
= 1067 575
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
imp 573 19997
imp 19998 89
imp 19999 89
all 20000
imp 20001 89
all 20002
spec 695 583 3047
spec 20003 142 20004
spec 19992 5 20005
imp 18739 19680
imp 1137 20007
all 20008
all 20009
imp 20010 89
all 20011
imp 20012 89
* 434 583
s 20014
= 184 20015
imp 20016 89
all 20017
imp 20018 89
* 1 20015
+ 20020 17
= 5 20021
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
imp 20019 20026
imp 20027 89
imp 19793 19680
imp 1027 20029
all 20030
all 20031
imp 20032 89
imp 20028 20033
imp 20034 89
imp 20035 89
all 20036
imp 3159 2439
imp 250 20038
all 20039
* 908 862
s 20041
= 184 20042
imp 20043 89
all 20044
imp 20045 89
* 1 20042
+ 20047 17
= 5 20048
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
imp 20046 20053
imp 20054 89
= 862 1069
imp 20056 89
all 20057
imp 20058 89
imp 20059 89
imp 1066 20060
imp 20061 89
= 127 1069
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
imp 1066 20067
imp 20068 89
imp 20062 20069
imp 1186 20070
all 20071
all 20072
imp 20073 89
imp 20055 20074
imp 20075 89
imp 20076 89
all 20077
imp 20078 89
imp 3159 20079
imp 20040 20080
imp 9829 20081
imp 644 2822
imp 250 20083
all 20084
= 5 19252
imp 20086 89
all 20087
imp 20088 89
imp 20089 89
imp 19251 20090
imp 20091 89
= 869 18732
imp 20093 89
all 20094
imp 20095 89
imp 20096 89
imp 18730 20097
imp 20098 89
= 127 18732
imp 20100 89
all 20101
imp 20102 89
imp 20103 89
imp 18730 20104
imp 20105 89
imp 20099 20106
imp 861 20107
all 20108
all 20109
imp 20110 89
imp 20092 20111
imp 20112 89
imp 20113 89
all 20114
imp 20115 89
imp 10673 20116
imp 20085 20117
imp 9858 20118
all 20119
= 1034 871
imp 20121 89
all 20122
imp 20123 89
imp 20124 89
imp 868 20125
imp 20126 89
imp 20127 885
imp 861 20128
all 20129
all 20130
imp 20131 89
imp 857 20132
imp 20133 89
imp 20134 89
all 20135
imp 20136 89
imp 644 20137
imp 850 20138
imp 843 20139
all 20140
all 20141
spec 901 5 3047
spec 20142 127 20143
spec 20120 17 20144
spec 20082 1 20145
mp 718 20146 3047
= 8 869
imp 20148 89
all 20149
imp 20150 89
imp 20151 2439
imp 250 20152
spec 20153 1 3047
mp 250 20154 3047
= 143 862
imp 20156 89
all 20157
imp 20158 89
imp 12401 123
imp 9758 20160
spec 140 1 3047
spec 139 127 20162
spec 20161 583 20163
mp 722 20164 3047
mp 20159 20165 3047
mp 10673 20155 20166
intro 20167
intro 20168
gen 20169
mp 729 20147 20170
= 2551 142
imp 20172 89
all 20173
imp 20174 89
imp 17151 123
imp 18879 20176
spec 139 862 20162
spec 20177 127 20178
* 434 869
s 20180
= 7 20181
imp 20182 89
all 20183
imp 20184 89
* 1 20181
+ 20186 5
= 1034 20187
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
imp 20185 20192
imp 20193 89
= 8 1034
imp 20195 89
all 20196
imp 20197 89
imp 20194 20198
= 8 1067
imp 20200 89
all 20201
imp 20202 89
imp 1076 20203
all 20204
= 8 1579
imp 20206 89
all 20207
imp 20208 89
imp 19240 20209
all 20210
all 20211
spec 906 862 3047
spec 20212 583 20213
spec 20205 17 20214
spec 20199 1 20215
mp 18673 20216 3047
mp 20151 20179 20217
mp 20175 20218 3047
mp 722 20171 20219
imp 18762 20069
imp 16115 20221
all 20222
all 20223
imp 20224 89
all 20225
imp 20226 89
spec 20225 1 3047
= 5 583
imp 20229 89
= 480 869
imp 20231 89
all 20232
imp 20233 89
= 862 19353
imp 20235 89
all 20236
imp 20237 89
imp 20238 89
imp 19352 20239
imp 20240 89
= 142 19353
imp 20242 89
all 20243
imp 20244 89
imp 20245 89
imp 19352 20246
imp 20247 89
imp 20241 20248
imp 20234 20249
= 583 18732
imp 20251 89
all 20252
imp 20253 89
imp 20254 89
imp 18730 20255
imp 20256 89
imp 20099 20257
imp 1526 20258
all 20259
spec 20260 5 3047
spec 20250 1 20261
mp 1027 20262 3047
* 394 1579
s 20264
= 7 20265
imp 20266 89
all 20267
imp 20268 89
* 1 20265
+ 20270 5
= 1794 20271
imp 20272 89
all 20273
imp 20274 89
imp 20275 89
imp 20269 20276
imp 20277 89
imp 20278 20241
imp 20234 20279
imp 18786 20099
imp 1526 20281
all 20282
spec 20283 5 3047
spec 20280 1 20284
mp 1027 20285 3047
mp 18739 20286 3047
mp 19793 20263 20287
intro 20288
spec 18881 583 18882
spec 6844 583 6845
mp 1137 20291 3047
mp 9763 20290 20292
mp 20230 20293 3047
mp 1027 20289 20294
mp 19680 3047 20295
intro 20296
* 6 1034
s 20298
= 184 20299
imp 20300 89
all 20301
imp 20302 89
* 1 20299
+ 20304 17
= 142 20305
imp 20306 89
all 20307
imp 20308 89
imp 20309 89
imp 20303 20310
imp 20311 89
subst 515 5 583 3047 6819
* 1133 1067
s 20314
= 7 20315
imp 20316 89
all 20317
imp 20318 89
* 1 20315
+ 20320 5
= 1579 20321
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
imp 20319 20326
imp 20327 89
* 1625 1034
s 20329
= 7 20330
imp 20331 89
all 20332
imp 20333 89
* 1 20330
+ 20335 5
= 142 20336
imp 20337 89
all 20338
imp 20339 89
imp 20340 89
imp 20334 20341
imp 20342 89
= 435 20315
imp 20344 89
all 20345
imp 20346 89
+ 20320 142
= 1579 20348
imp 20349 89
all 20350
imp 20351 89
imp 20352 89
imp 20347 20353
imp 20354 89
* 1625 1579
s 20356
= 3508 20357
imp 20358 89
all 20359
imp 20360 89
* 1 20357
+ 20362 583
= 1794 20363
imp 20364 89
all 20365
imp 20366 89
imp 20367 89
imp 20361 20368
imp 20369 89
= 7 20357
imp 20371 89
all 20372
imp 20373 89
+ 20362 5
= 1794 20375
imp 20376 89
all 20377
imp 20378 89
imp 20379 89
imp 20374 20380
imp 20381 89
imp 20382 3862
imp 20370 20383
* 3372 1794
s 20385
= 184 20386
imp 20387 89
all 20388
imp 20389 89
* 1 20386
+ 20391 17
= 2558 20392
imp 20393 89
all 20394
imp 20395 89
imp 20396 89
imp 20390 20397
imp 20398 89
= 7 20386
imp 20400 89
all 20401
imp 20402 89
+ 20391 5
= 2558 20404
imp 20405 89
all 20406
imp 20407 89
imp 20408 89
imp 20403 20409
imp 20410 89
imp 20411 119
imp 20399 20412
all 20413
* 394 2558
s 20415
= 184 20416
imp 20417 89
all 20418
imp 20419 89
* 1 20416
+ 20421 17
= 3638 20422
imp 20423 89
all 20424
imp 20425 89
imp 20426 89
imp 20420 20427
imp 20428 89
= 7 20416
imp 20430 89
all 20431
imp 20432 89
+ 20421 5
= 3638 20434
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
imp 20433 20439
imp 20440 89
imp 20441 119
imp 20429 20442
all 20443
all 20444
= 4258 812
imp 20446 89
all 20447
imp 20448 89
imp 20449 89
imp 810 20450
imp 20451 89
= 4258 962
imp 20453 89
all 20454
imp 20455 89
imp 20456 89
imp 961 20457
imp 20458 89
imp 20459 119
imp 20452 20460
all 20461
all 20462
all 20463
spec 975 1067 3047
spec 20464 1034 20465
spec 20445 583 20466
spec 20414 127 20467
spec 20384 1 20468
mp 20355 20469 3047
mp 20328 20470 3047
subst 20343 127 1 20471 3047
intro 20472
* 6 1579
s 20474
= 184 20475
imp 20476 89
all 20477
imp 20478 89
* 1 20475
+ 20480 17
= 1794 20481
imp 20482 89
all 20483
imp 20484 89
imp 20485 89
imp 20479 20486
imp 20487 89
refl 583
law 20489
subst 2823 583 5 20313 20490
subst 20488 5 583 20491 3047
mp 20328 20473 20492
subst 20312 583 5 20313 20493
mp 19680 3047 20494
intro 20495
mp 20230 20297 20496
intro 20497
dne 20498
intro 20499
intro 20500
gen 20501
gen 20502
mp 20010 20228 20503
intro 20504
intro 20505
mp 20032 3047 3047
intro 20507
intro 20508
mp 20034 3047 20509
intro 20510
dne 20511
mp 20032 20506 20512
intro 20513
mp 20028 3047 3047
intro 20515
intro 20516
mp 20034 3047 20517
intro 20518
dne 20519
mp 20028 20514 20520
intro 20521
mp 20035 20522 3047
mp 20227 3047 20523
intro 20524
gen 20525
mp 20037 20220 20526
intro 20527
dne 20528
mp 20013 3047 20529
intro 20530
gen 20531
mp 19989 20006 20532
intro 20533
dne 20534
mp 19987 3047 20535
intro 20536
gen 20537
mp 19915 19976 20538
intro 20539
dne 20540
intro 20541
= 25 183
imp 20543 89
all 20544
imp 20545 89
imp 201 123
imp 20546 20547
spec 139 208 20162
spec 20548 17 20549
spec 117 1 3047
mp 117 20550 20551
mp 773 20552 3047
mp 644 20542 20553
intro 20554
intro 20555
gen 20556
mp 19934 19975 20557
mp 19918 19921 20558
intro 20559
intro 20560
intro 20561
gen 20562
gen 20563
gen 20564
gen 20565
mp 1009 19909 20566
intro 20567
+ 820 5
= 20569 583
imp 20570 89
all 20571
imp 20572 89
imp 20573 89
imp 961 20574
imp 20575 89
+ 820 17
= 20577 583
imp 20578 89
all 20579
imp 20580 89
imp 20581 89
imp 810 20582
imp 20583 89
= 480 20015
imp 20585 89
all 20586
imp 20587 89
* 20015 1
+ 20589 127
= 20590 862
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
imp 20588 20595
imp 20596 89
= 7 20015
imp 20598 89
all 20599
imp 20600 89
+ 20589 5
= 20602 862
imp 20603 89
all 20604
imp 20605 89
imp 20606 89
imp 20601 20607
imp 20608 89
imp 20609 2346
imp 20597 20610
* 20042 1
+ 20612 17
= 20613 869
imp 20614 89
all 20615
imp 20616 89
imp 20617 89
imp 20046 20618
imp 20619 89
= 7 20042
imp 20621 89
all 20622
imp 20623 89
+ 20612 5
= 20625 869
imp 20626 89
all 20627
imp 20628 89
imp 20629 89
imp 20624 20630
imp 20631 89
imp 20632 119
imp 20620 20633
all 20634
= 932 1034
imp 20636 89
all 20637
imp 20638 89
imp 20639 89
imp 931 20640
imp 20641 89
= 664 1034
imp 20643 89
all 20644
imp 20645 89
imp 20646 89
imp 662 20647
imp 20648 89
imp 20649 119
imp 20642 20650
all 20651
all 20652
spec 951 142 3047
spec 20653 568 20654
spec 20635 5 20655
spec 20611 1 20656
+ 20020 5
= 862 20658
imp 20659 89
all 20660
imp 20661 89
imp 20662 89
imp 20601 20663
imp 20664 89
imp 20665 20609
* 864 1
+ 20667 5
= 20668 869
imp 20669 89
all 20670
imp 20671 89
imp 20672 89
imp 868 20673
imp 20674 89
imp 878 20675
all 20676
= 1034 575
imp 20678 89
all 20679
imp 20680 89
imp 20681 89
imp 573 20682
imp 20683 89
= 678 1034
imp 20685 89
all 20686
imp 20687 89
imp 20688 89
imp 573 20689
imp 20690 89
imp 20684 20691
all 20692
all 20693
spec 956 142 3047
spec 20694 127 20695
spec 20677 17 20696
spec 20666 5 20697
mp 819 20698 3047
mp 20584 20657 20699
spec 20666 1 20697
mp 969 20701 3047
mp 20576 20700 20702
intro 20703
intro 20704
gen 20705
gen 20706
gen 20707
gen 20708
gen 20709
mp 976 20568 20710
intro 20711
mp 573 3047 3047
intro 20713
intro 20714
mp 581 3047 20715
intro 20716
dne 20717
mp 573 3047 20718
mp 579 3047 3047
intro 20720
intro 20721
mp 581 3047 20722
intro 20723
dne 20724
spec 20579 1 3047
* 778 5
+ 20727 17
= 20728 1
subst 2951 142 575 3047 10801
= 20728 42
= 820 811
spec 66 569 3047
spec 20732 1 20733
refl 678
law 20735
subst 20731 677 574 20734 20736
subst 20729 575 142 20730 20737
mp 679 20726 20738
intro 20739
mp 20581 3047 20740
intro 20741
gen 20742
mp 578 20725 20743
intro 20744
dne 20745
mp 682 20719 20746
intro 20747
intro 20748
gen 20749
gen 20750
gen 20751
gen 20752
mp 957 20712 20753
intro 20754
imp 918 89
all 20756
+ 913 17
= 914 20758
= 6608 11862
imp 20760 13622
spec 10793 17 10794
spec 20761 913 20762
+ 16965 142
= 20764 1
= 862 1
* 908 1
+ 20767 127
+ 16965 127
= 20768 20769
imp 644 2346
imp 136 20771
spec 229 5 3047
spec 20772 1 20773
= 480 908
imp 20775 89
all 20776
imp 20777 89
= 435 1133
imp 20779 89
all 20780
imp 20781 89
+ 1206 127
= 20783 862
+ 20767 142
= 20785 862
imp 20786 219
imp 20784 20787
imp 20782 20788
= 3508 1625
imp 20790 89
all 20791
imp 20792 89
+ 1530 142
= 20794 869
* 1133 1
+ 20796 583
= 20797 869
imp 20798 219
imp 20795 20799
imp 20793 20800
all 20801
= 3521 3372
imp 20803 89
all 20804
imp 20805 89
+ 1626 583
= 20807 1034
* 1625 1
+ 20809 17
= 20810 1034
imp 20811 219
imp 20808 20812
imp 20806 20813
all 20814
all 20815
= 435 3813
imp 20817 89
all 20818
imp 20819 89
+ 3373 127
= 20821 1067
* 3372 1
+ 20823 17
= 20824 1067
imp 20825 219
imp 20822 20826
imp 20820 20827
all 20828
all 20829
all 20830
all 10723
spec 926 583 3047
spec 20832 142 20833
spec 20831 17 20834
spec 20816 127 20835
spec 20802 1 20836
spec 20789 5 20837
mp 20778 20838 3047
mp 918 20839 3047
mp 915 20840 3047
mp 123 20774 20841
= 3508 1133
imp 20843 89
all 20844
imp 20845 89
= 20764 862
= 20768 862
imp 20848 644
imp 20847 20849
imp 20846 20850
= 3521 1625
imp 20852 89
all 20853
imp 20854 89
+ 1530 583
= 20856 869
+ 20796 142
= 20858 869
imp 20859 219
imp 20857 20860
imp 20855 20861
all 20862
= 10767 3372
imp 20864 89
all 20865
imp 20866 89
+ 1626 862
= 20868 1034
imp 20869 20812
imp 20867 20870
all 20871
all 20872
spec 20831 127 20834
spec 20873 17 20874
spec 20863 5 20875
spec 20851 1 20876
mp 912 20877 3047
mp 915 20878 3047
mp 918 20879 3047
mp 219 20842 20880
subst 515 5 1 20881 6819
subst 281 1 5 20882 3142
refl 20758
law 20884
subst 20770 5 1 20883 20885
= 1 20783
refl 917
law 20888
subst 20887 917 583 3047 20889
subst 20766 917 20758 20886 20890
subst 20765 583 20758 20891 3047
mp 20759 20763 20892
mp 13580 3047 20893
intro 20894
gen 20895
mp 20757 3047 20896
intro 20897
dne 20898
mp 37 3047 20899
intro 20900
gen 20901
mp 935 3047 20902
intro 20903
dne 20904
intro 20905
mp 943 3047 3047
intro 20907
intro 20908
mp 945 3047 20909
intro 20910
dne 20911
mp 943 20906 20912
intro 20913
mp 662 3047 3047
intro 20915
intro 20916
mp 945 3047 20917
intro 20918
dne 20919
mp 662 20914 20920
intro 20921
mp 946 20922 3047
intro 20923
mp 936 3047 3047
intro 20925
intro 20926
mp 938 3047 20927
intro 20928
dne 20929
mp 936 20924 20930
intro 20931
intro 12838
intro 20933
mp 938 3047 20934
intro 20935
dne 20936
mp 931 20932 20937
intro 20938
mp 939 20939 3047
intro 20940
intro 20941
gen 20942
gen 20943
gen 20944
gen 20945
mp 952 20755 20946
intro 20947
s 20764
+ 20949 1
= 20950 20764
imp 20951 89
all 20952
imp 20953 89
spec 196 914 3047
+ 20783 1
= 20956 20764
imp 20957 89
all 20958
imp 20959 89
= 20950 20783
imp 20961 89
all 20962
imp 20963 89
+ 17310 583
s 20965
+ 20966 1
* 1133 17
+ 20968 142
= 20967 20969
imp 20970 89
all 20971
imp 20972 89
+ 20969 1
= 20974 5
imp 20975 89
all 20976
imp 20977 89
= 20967 5
imp 20979 89
all 20980
imp 20981 89
imp 20978 20982
imp 20973 20983
* 1625 142
+ 20985 862
s 20986
+ 20987 1
= 20988 17
imp 20989 89
all 20990
imp 20991 89
= 20988 5
imp 20993 89
all 20994
imp 20995 89
imp 123 20996
imp 20992 20997
all 20998
s 914
spec 140 21000 3047
spec 20999 917 21001
spec 20984 914 21002
+ 16965 908
+ 21004 1
= 21005 20783
imp 21006 89
all 21007
imp 21008 89
= 20950 21004
imp 21010 89
all 21011
imp 21012 89
+ 17310 1133
= 20967 21014
imp 21015 89
all 21016
imp 21017 89
+ 21014 1
= 21019 5
imp 21020 89
all 21021
imp 21022 89
imp 21023 20982
imp 21018 21024
+ 913 434
spec 20999 21026 21001
spec 21025 917 21027
+ 16965 434
+ 21029 1
= 21030 21004
imp 21031 89
all 21032
imp 21033 89
= 20950 21029
imp 21035 89
all 21036
imp 21037 89
+ 17310 908
= 20967 21039
imp 21040 89
all 21041
imp 21042 89
+ 21039 1
= 21044 5
imp 21045 89
all 21046
imp 21047 89
imp 21048 20982
imp 21043 21049
+ 913 394
spec 20999 21051 21001
spec 21050 21026 21052
= 21000 21051
= 20949 1
imp 21055 20982
spec 125 21000 3047
spec 21056 21051 21057
= 1 21029
addS 913 127
law 21060
refl 21051
law 21062
subst 21059 21051 21000 21061 21063
mp 21054 21058 21064
mp 21038 21053 21065
+ 16965 1
= 21067 16965
imp 21068 89
all 21069
imp 21070 89
+ 17310 1
= 21072 17310
imp 21073 89
all 21074
imp 21075 89
+ 17310 5
= 21044 21077
imp 21078 89
all 21079
imp 21080 89
imp 10857 21081
imp 21076 21082
+ 20985 1
= 21084 20985
imp 21085 89
all 21086
imp 21087 89
+ 20985 17
+ 21089 1
+ 20985 5
= 21090 21091
imp 21092 89
all 21093
imp 21094 89
imp 123 21095
imp 21088 21096
all 21097
+ 19053 1
= 21099 127
imp 21100 89
all 21101
imp 21102 89
+ 19053 17
+ 21104 1
= 21105 150
imp 21106 89
all 21107
imp 21108 89
imp 123 21109
imp 21103 21110
all 21111
all 21112
spec 159 913 3047
spec 21113 913 21114
spec 21098 394 21115
spec 21083 434 21116
spec 107 913 3047
mp 21071 21117 21118
mp 912 21119 3047
mp 21034 21066 21120
mp 21013 21028 21121
+ 1206 1
= 21123 20783
imp 21124 89
all 21125
imp 21126 89
= 21005 1206
imp 21128 89
all 21129
imp 21130 89
= 21019 20968
imp 21132 89
all 21133
imp 21134 89
+ 20968 1
= 21136 5
imp 21137 89
all 21138
imp 21139 89
imp 21140 21023
imp 21135 21141
+ 20985 1625
+ 21143 1
= 21144 17
imp 21145 89
all 21146
imp 21147 89
= 21144 5
imp 21149 89
all 21150
imp 21151 89
imp 123 21152
imp 21148 21153
all 21154
spec 140 21026 3047
spec 21155 916 21156
spec 21142 917 21157
* 908 183
+ 21159 1
= 21160 1206
imp 21161 89
all 21162
imp 21163 89
= 21005 21159
imp 21165 89
all 21166
imp 21167 89
* 1133 394
= 21019 21169
imp 21170 89
all 21171
imp 21172 89
+ 21169 1
= 21174 5
imp 21175 89
all 21176
imp 21177 89
imp 21178 21023
imp 21173 21179
* 434 6
spec 21155 21181 21156
spec 21180 916 21182
= 21026 21181
= 21004 1
imp 21185 21023
spec 125 21026 3047
spec 21186 21181 21187
= 1 21159
mulS 434 5
law 21190
refl 21181
law 21192
subst 21189 21181 21026 21191 21193
mp 21184 21188 21194
mp 21168 21183 21195
= 21174 1530
imp 21197 89
all 21198
imp 21199 89
imp 3056 21200
imp 17309 21201
= 10767 1625
imp 21203 89
all 21204
imp 21205 89
* 1625 17
+ 21207 1
= 21208 1626
imp 21209 89
all 21210
imp 21211 89
imp 123 21212
imp 21206 21213
all 21214
= 18953 127
imp 21216 89
all 21217
imp 21218 89
* 3372 17
+ 21220 1
= 21221 163
imp 21222 89
all 21223
imp 21224 89
imp 123 21225
imp 21219 21226
all 21227
all 21228
spec 172 434 3047
spec 21229 434 21230
spec 21215 6 21231
spec 21202 1 21232
mp 17305 21233 17343
mp 201 21234 3047
mp 21164 21196 21235
mp 21131 21158 21236
= 917 917
spec 21125 17 3047
mp 21238 21239 20889
intro 21240
mp 21127 21237 21241
mp 21009 21122 21242
mp 20964 21003 21243
= 917 914
= 20783 1
imp 21246 20978
spec 125 917 3047
spec 21247 914 21248
= 1 20764
refl 914
law 21251
subst 21250 914 583 3047 21252
subst 21246 583 914 21253 3047
mp 21245 21249 21254
mp 20960 21244 21255
mp 20954 20955 21256
intro 21257
imp 219 89
spec 359 1 3047
spec 358 5 21260
mp 21259 21261 3047
mp 201 21258 21262
intro 21263
dne 21264
intro 21265
intro 21266
intro 21267
gen 21268
gen 21269
gen 21270
gen 21271
gen 21272
gen 21273
mp 927 20948 21274
intro 21275
+ 5 574
= 21277 142
spec 9756 574 3047
* 5 778
+ 17 21280
= 21281 1
spec 10288 574 10289
subst 21282 575 142 20730 21283
mp 21278 21279 21284
intro 21285
mp 9758 3047 21286
intro 21287
gen 21288
mp 578 20725 21289
intro 21290
dne 21291
intro 21292
gen 21293
gen 21294
gen 21295
gen 21296
mp 907 21276 21297
intro 21298
s 10747
* 21300 1
* 20015 17
s 21302
= 21301 21303
imp 21304 89
all 21305
imp 21306 89
imp 2299 21307
all 21308
imp 21309 89
all 21310
imp 219 726
imp 250 21312
all 21313
* 6 862
s 21315
* 21316 1
* 18660 17
s 21318
= 21317 21319
imp 21320 89
all 21321
imp 21322 89
imp 773 21323
all 21324
imp 21325 89
all 21326
imp 21327 89
imp 21314 21328
imp 718 21329
spec 792 17 3047
spec 21330 5 21331
mp 843 21332 3047
mp 850 21333 3047
+ 20020 127
= 5 21335
imp 21336 89
all 21337
imp 21338 89
imp 21339 89
imp 20588 21340
imp 21341 89
imp 1043 19680
imp 1027 21343
all 21344
all 21345
imp 21346 89
imp 21342 21347
imp 21348 89
imp 21349 89
all 21350
imp 21351 89
s 20727
* 777 583
+ 21354 17
* 21353 21355
+ 583 21356
= 21357 812
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
imp 810 21362
imp 21363 89
* 20042 127
s 21365
* 20041 869
+ 21367 142
* 21366 21368
+ 869 21369
= 21370 871
imp 21371 89
all 21372
imp 21373 89
imp 21374 89
imp 868 21375
imp 21376 89
imp 878 21377
imp 861 21378
all 21379
all 21380
imp 21381 89
imp 21364 21382
imp 21383 89
s 677
* 568 142
+ 21386 5
* 21385 21387
+ 142 21388
spec 21350 21389 3047
= 25 777
imp 21391 89
all 21392
imp 21393 89
imp 136 6843
spec 190 5 3047
spec 21395 568 21396
= 143 777
imp 21398 89
all 21399
imp 21400 89
imp 12401 136
imp 10661 21402
imp 123 980
imp 1658 21404
all 21405
spec 140 5 3047
spec 21406 127 21407
spec 21403 568 21408
mp 9673 21409 3047
+ 18564 1
= 21411 777
imp 21412 89
all 21413
imp 21414 89
= 143 18564
imp 21416 89
all 21417
imp 21418 89
* 51 583
= 1673 21420
imp 21421 89
all 21422
imp 21423 89
+ 21420 1
= 21425 5
imp 21426 89
all 21427
imp 21428 89
imp 21429 12401
imp 21424 21430
imp 123 10669
imp 13746 21432
all 21433
spec 140 127 3047
spec 21434 4990 21435
spec 21431 568 21436
= 127 4990
spec 12422 4990 12423
= 1 18564
spec 56 127 3047
refl 4990
law 21442
subst 21440 4990 127 21441 21443
mp 21438 21439 21444
mp 21419 21437 21445
= 143 142
imp 21447 89
all 21448
imp 21449 89
= 21425 913
imp 21451 89
all 21452
imp 21453 89
imp 12401 21454
imp 10623 21455
+ 5000 1
= 21457 1206
imp 21458 89
all 21459
imp 21460 89
imp 123 21461
imp 3516 21462
all 21463
= 21457 163
imp 21465 89
all 21466
imp 21467 89
imp 123 21468
imp 843 21469
all 21470
all 21471
spec 172 51 3047
spec 21472 183 21473
spec 21464 127 21474
spec 21456 127 21475
spec 623 17 3047
mp 3120 21476 21477
spec 107 127 3047
mp 21450 21478 21479
mp 21415 21446 21480
mp 21401 21410 21481
mp 21394 21397 21482
mp 810 3047 21483
* 1 21387
+ 21485 142
* 21486 569
+ 21487 5
= 21389 21488
spec 21359 21486 3047
s 820
* 21491 21355
+ 583 21492
* 1 21355
+ 21494 583
* 21495 778
+ 21496 17
= 21493 21497
s 20589
* 20014 862
+ 21500 5
* 21499 21501
+ 862 21502
* 1 21501
+ 21504 862
* 21505 20015
+ 21506 5
= 21503 21507
all 21508
s 20612
* 20041 17
+ 21511 5
* 21510 21512
+ 17 21513
* 1 21512
+ 21515 17
* 21516 20042
+ 21517 5
= 21514 21518
all 21519
all 21520
spec 805 568 3047
spec 21521 142 21522
spec 21509 5 21523
spec 21498 1 21524
mp 21489 21490 21525
intro 21526
mp 21361 21484 21527
intro 21528
mp 21364 3047 21529
= 20667 21369
imp 21531 89
all 21532
imp 21533 89
* 19215 1
= 21535 5
imp 21536 89
all 21537
imp 21538 89
+ 1034 5
= 21540 19252
imp 21541 89
all 21542
imp 21543 89
imp 21544 89
imp 19251 21545
imp 21546 89
imp 21539 21547
imp 19259 21548
+ 21500 127
* 21303 21550
= 184 19261
imp 21552 89
all 21553
imp 21554 89
+ 19266 17
= 1067 21556
imp 21557 89
all 21558
imp 21559 89
imp 21560 89
imp 21555 21561
imp 21562 89
* 19261 1
= 21564 5
imp 21565 89
all 21566
imp 21567 89
+ 1067 5
= 21569 21556
imp 21570 89
all 21571
imp 21572 89
imp 21573 89
imp 21555 21574
imp 21575 89
imp 21568 21576
imp 21563 21577
all 21578
= 184 19801
imp 21580 89
all 21581
imp 21582 89
+ 19806 17
= 1579 21584
imp 21585 89
all 21586
imp 21587 89
imp 21588 89
imp 21583 21589
imp 21590 89
* 19801 1
= 21592 5
imp 21593 89
all 21594
imp 21595 89
+ 1579 5
= 21597 21584
imp 21598 89
all 21599
imp 21600 89
imp 21601 89
imp 21583 21602
imp 21603 89
imp 21596 21604
imp 21591 21605
all 21606
all 21607
= 1794 812
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
imp 810 21613
imp 21614 89
+ 1794 5
= 21616 812
imp 21617 89
all 21618
imp 21619 89
imp 21620 89
imp 810 21621
imp 21622 89
imp 824 21623
imp 21615 21624
all 21625
all 21626
all 21627
spec 838 862 3047
spec 21628 583 21629
spec 21608 5 21630
spec 21579 1 21631
spec 21549 21551 21632
mp 878 21633 3047
= 20667 21366
imp 21635 89
all 21636
imp 21637 89
* 1133 869
s 21639
* 21640 142
s 21641
= 21535 21642
imp 21643 89
all 21644
imp 21645 89
* 21642 5
= 21535 21647
imp 21648 89
all 21649
imp 21650 89
imp 21646 21651
= 21564 17
imp 21653 89
all 21654
imp 21655 89
= 21564 69
imp 21657 89
all 21658
imp 21659 89
imp 21656 21660
all 21661
spec 639 21300 3047
spec 21662 21303 21663
spec 21652 21550 21664
* 6 869
s 21666
* 21667 1
= 21668 21642
imp 21669 89
all 21670
imp 21671 89
imp 4978 21672
spec 21673 5 3047
mp 861 21674 3047
mp 21638 21665 21675
mp 21534 21634 21676
intro 21677
intro 21678
gen 21679
gen 21680
mp 21381 21530 21681
intro 21682
mp 21384 21390 21683
intro 21684
mp 21352 3047 21685
intro 21686
gen 21687
mp 21311 21334 21688
intro 21689
dne 21690
intro 21691
intro 21692
intro 21693
gen 21694
gen 21695
gen 21696
gen 21697
mp 902 21299 21698
intro 21699
mp 810 3047 3047
intro 21701
intro 21702
mp 818 3047 21703
intro 21704
dne 21705
mp 810 3047 21706
mp 816 3047 3047
intro 21708
intro 21709
mp 818 3047 21710
intro 21711
dne 21712
= 7765 21335
imp 21714 89
all 21715
imp 21716 89
= 20589 17
imp 21718 89
all 21719
+ 869 127
+ 20047 142
= 21721 21722
imp 21723 89
all 21724
imp 21725 89
* 8 20015
+ 21727 127
= 7765 21728
spec 21724 8 3047
* 18 20042
+ 21731 142
= 11862 21732
* 5 20015
+ 21734 127
refl 862
law 21736
subst 2542 862 21735 3047 21737
* 17 20042
+ 21739 142
+ 21740 1
= 21741 21732
* 20042 5
= 1 21743
refl 20589
law 21745
subst 21744 20589 17 3047 21746
subst 1993 17 20589 21747 10991
+ 21740 21743
= 21749 1
* 1 9436
* 5 9436
+ 584 127
+ 21752 21753
+ 5 21754
+ 10858 21755
+ 21751 21756
+ 1 21757
= 1 21732
= 21732 1
+ 21752 584
+ 5 21761
+ 10858 21762
+ 21751 21763
+ 1 21764
+ 21765 127
* 5 9498
* 17 9498
+ 21768 11447
+ 17 21769
+ 1350 21770
+ 21767 21771
+ 5 21772
+ 21773 142
= 21774 1
+ 21764 127
+ 1 21776
+ 21772 142
+ 5 21778
= 21779 8
= 21778 1
+ 21763 127
+ 21751 21782
+ 21771 142
+ 21767 21784
+ 21767 1
= 21785 21786
= 21784 1
+ 21762 127
+ 10858 21789
+ 21770 142
+ 1350 21791
+ 1350 1
= 21792 21793
= 21791 1
+ 21761 127
+ 5 21796
+ 21769 142
+ 17 21798
= 21799 25
+ 21769 1
+ 11447 1
+ 21768 21802
= 21801 21803
* 862 869
* 127 21805
+ 21806 5
+ 21807 1
+ 21806 8
= 21808 21809
all 21810
spec 23 21752 3047
spec 21811 584 21812
spec 21804 127 21813
refl 21797
law 21815
subst 21800 21796 21754 21814 21816
+ 21770 1
+ 17 21801
= 21818 21819
+ 127 8
= 174 21821
all 21822
spec 23 5 3047
spec 21823 21761 21824
spec 21820 127 21825
subst 21795 21797 21755 21817 21826
refl 21790
law 21828
subst 21794 21789 21755 21827 21829
+ 21771 1
+ 1350 21818
= 21831 21832
+ 11583 5
+ 21834 1
+ 11583 8
= 21835 21836
all 21837
spec 23 10858 3047
spec 21838 21762 21839
spec 21833 127 21840
subst 21788 21790 21756 21830 21841
refl 21783
law 21843
subst 21787 21782 21756 21842 21844
+ 21772 1
+ 21767 21831
= 21846 21847
* 17 21805
+ 21849 5
+ 21850 1
+ 21849 8
= 21851 21852
all 21853
spec 23 21751 3047
spec 21854 21763 21855
spec 21848 127 21856
subst 21781 21783 21757 21845 21857
refl 21777
law 21859
subst 21780 21776 21757 21858 21860
+ 21773 1
+ 5 21846
= 21862 21863
spec 23 1 3047
spec 22 21764 21865
spec 21864 127 21866
subst 21775 21777 21758 21861 21867
= 21732 6608
= 21731 1
+ 9436 583
+ 51 21871
* 13 21872
+ 9498 862
+ 51 21874
* 12271 21875
= 21876 1
+ 21751 10858
+ 1 21878
+ 21879 21762
+ 21767 1350
+ 5 21881
+ 21882 21770
= 21883 1
+ 21878 21762
+ 1 21885
+ 21881 21770
+ 5 21887
= 21888 8
+ 21881 1
+ 21767 21793
= 21890 21891
spec 21854 10858 21855
spec 21892 21762 21893
refl 21886
law 21895
subst 21889 21885 21764 21894 21896
+ 21882 1
+ 5 21890
= 21898 21899
spec 22 21878 21865
spec 21900 21762 21901
subst 21884 21886 21765 21897 21902
* 1 21872
* 5 21872
+ 21904 21905
* 5 21875
* 17 21875
+ 21907 21908
= 21909 1
+ 21879 21905
+ 21882 21908
= 21912 21898
= 21908 1
* 5 51
* 5 21871
+ 21915 21916
* 17 21874
+ 9206 21918
= 21919 1
+ 5 21916
+ 17 21918
= 21922 25
+ 9498 1
* 17 21924
+ 21768 70
= 21925 21926
* 127 8
+ 163 330
= 21928 21929
all 21930
spec 74 5 3047
spec 21931 9436 21932
spec 21927 583 21933
refl 21921
law 21935
subst 21923 21916 21761 21934 21936
+ 1 21918
= 21919 21938
refl 21917
law 21940
subst 21939 21915 5 16062 21941
subst 21920 21921 21762 21937 21942
* 17 246
+ 9206 70
= 21944 21945
spec 21931 51 21932
spec 21946 21871 21947
subst 21914 21917 21762 21943 21948
refl 21911
law 21950
subst 21913 21905 21762 21949 21951
+ 1 21908
= 21909 21953
= 21907 1
* 1 21871
+ 52 21956
* 5 21874
+ 21915 21958
= 21959 1
+ 1 21956
+ 5 21958
= 21962 8
* 5 21924
+ 21767 59
= 21964 21965
spec 74 1 3047
spec 73 9436 21967
spec 21966 583 21968
refl 21961
law 21970
subst 21963 21956 21878 21969 21971
+ 1 21958
= 21959 21973
spec 53 1 3047
refl 21957
law 21976
subst 21974 52 1 21975 21977
subst 21960 21961 21879 21972 21978
* 5 246
+ 21915 59
= 21980 21981
spec 73 51 21967
spec 21982 21871 21983
subst 21955 21957 21879 21979 21984
refl 21906
law 21986
subst 21954 21904 21879 21985 21987
subst 21910 21911 21880 21952 21988
* 12271 1
+ 59 70
= 21990 21991
spec 80 1 3047
spec 79 5 21993
spec 21992 21872 21994
subst 21877 21906 21880 21989 21995
subst 21877 21880 21765 21903 21996
* 13 20015
* 12271 20042
= 21999 21990
= 20042 1
+ 21871 51
+ 21874 51
= 22003 1
+ 51 583
+ 9436 22005
+ 9498 246
+ 51 21924
= 22007 22008
+ 21805 8
+ 21805 1
+ 5 22011
= 22010 22012
all 22013
spec 34 9436 3047
spec 22014 51 22015
spec 22009 583 22016
+ 9436 16383
+ 862 51
+ 9498 22019
= 22020 21924
spec 11934 51 11935
refl 22018
law 22023
subst 22021 16383 22005 22022 22024
+ 21874 1
+ 9498 1786
= 22026 22027
+ 21805 5
+ 22029 1
= 22030 22010
all 22031
spec 23 9436 3047
spec 22032 583 22033
spec 22028 51 22034
subst 22004 22018 22006 22025 22035
subst 22004 22006 21872 22017 22036
s 21871
= 1 22003
+ 21871 0
s 22040
+ 21874 0
s 22042
= 22043 208
add0 21871
law 22045
refl 22041
law 22047
subst 22044 22040 21871 22046 22048
addS 21871 0
law 22050
subst 22004 22041 22038 22049 22051
refl 22002
law 22053
subst 22039 22002 22038 22052 22054
= 20042 208
= 20041 1
* 16369 583
* 22005 862
= 22059 1
+ 583 9436
spec 11934 9436 11935
+ 21420 9436
* 51 862
+ 22064 9498
+ 1 9498
= 22065 22066
spec 56 583 3047
refl 22063
law 22069
subst 22067 21420 583 22068 22070
* 22005 1
+ 55 1612
= 22072 22073
+ 51 5
* 22075 1
+ 55 59
= 22076 22077
all 22078
spec 80 51 3047
spec 22079 142 22080
spec 22074 583 22081
subst 22060 22063 22061 22071 22082
subst 22060 22061 21871 22062 22083
= 20041 11471
= 908 1
= 1 16383
= 16383 1
+ 142 0
s 22089
= 15988 208
add0 142
law 22092
refl 22090
law 22094
subst 22091 22089 142 22093 22095
addS 142 0
law 22097
subst 22088 22090 434 22096 22098
refl 16381
law 22100
subst 22087 16381 434 22099 22101
subst 22086 16381 16369 16386 22102
refl 20014
law 22104
subst 22085 434 16369 22103 22105
subst 22057 22058 21871 22084 22106
refl 20015
law 22108
subst 22056 20014 21871 22107 22109
subst 22001 22038 22002 22055 22110
subst 22001 22002 21872 22037 22111
refl 21998
law 22113
subst 22000 20015 21872 22112 22114
= 21731 20047
refl 21727
law 22117
subst 22116 8 13 12297 22118
subst 21870 21998 21873 22115 22119
subst 21870 21873 21765 21997 22120
refl 21728
law 22122
subst 21869 21727 21765 22121 22123
subst 21760 21766 21758 21868 22124
subst 21759 21728 21758 22125 22123
+ 21755 21879
+ 11447 142
+ 21768 22128
+ 17 22129
+ 22130 21882
= 22131 1
+ 10858 21754
+ 21751 22133
+ 1 22134
+ 5 22135
+ 1350 22129
+ 21767 22137
+ 5 22138
+ 17 22139
= 22140 1
+ 5 22134
+ 1 22142
+ 17 22138
+ 5 22144
= 22145 8
= 22144 1
+ 5 22133
+ 21751 22148
+ 17 22137
+ 21767 22150
= 22151 21786
+ 17 21793
+ 1350 25
= 22153 22154
+ 5 128
= 21821 22156
all 22157
spec 34 5 3047
spec 22158 10858 22159
spec 22155 21754 22160
refl 22149
law 22162
subst 22152 22148 21756 22161 22163
+ 17 21786
+ 21767 25
= 22165 22166
spec 22158 21751 22159
spec 22167 22133 22168
subst 22147 22149 21757 22164 22169
refl 22143
law 22171
subst 22146 22142 21757 22170 22172
spec 22158 1 22159
spec 32 22134 22174
subst 22141 22143 21758 22173 22175
+ 21754 21879
+ 5 22177
+ 22129 21882
+ 17 22179
= 22180 25
= 22179 1
+ 10858 21753
+ 21751 22183
+ 1 22184
+ 21752 22185
+ 1350 22128
+ 21767 22187
+ 5 22188
+ 21768 22189
= 22190 1
+ 21752 22184
+ 1 22192
+ 21768 22188
+ 5 22194
= 22195 8
= 22194 1
+ 21752 22183
+ 21751 22198
+ 21768 22187
+ 21767 22200
= 22201 21786
+ 21768 21793
+ 21768 1
+ 1350 22204
= 22203 22205
+ 21806 1
+ 5 22207
= 21809 22208
all 22209
spec 34 21752 3047
spec 22210 10858 22211
spec 22206 21753 22212
refl 22199
law 22214
subst 22202 22198 22133 22213 22215
+ 21768 21786
+ 21767 22204
= 22217 22218
spec 22210 21751 22211
spec 22219 22183 22220
subst 22197 22199 22134 22216 22221
refl 22193
law 22223
subst 22196 22192 22134 22222 22224
+ 21768 8
+ 5 22204
= 22226 22227
spec 22210 1 22211
spec 22228 22184 22229
subst 22191 22193 22135 22225 22230
+ 21753 21879
+ 21752 22232
+ 22128 21882
+ 21768 22234
= 22235 22204
= 22234 1
+ 10858 127
+ 21751 22238
+ 1 22239
+ 584 22240
+ 1350 142
+ 21767 22242
+ 5 22243
+ 11447 22244
= 22245 1
+ 584 22239
+ 1 22247
+ 11447 22243
+ 5 22249
= 22250 8
= 22249 1
+ 584 22238
+ 21751 22253
+ 11447 22242
+ 21767 22255
= 22256 21786
+ 11447 21793
+ 1350 21802
= 22258 22259
+ 11513 8
+ 11513 1
+ 5 22262
= 22261 22263
all 22264
spec 34 584 3047
spec 22265 10858 22266
spec 22260 127 22267
refl 22254
law 22269
subst 22257 22253 22183 22268 22270
+ 11447 21786
+ 21767 21802
= 22272 22273
spec 22265 21751 22266
spec 22274 22238 22275
subst 22252 22254 22184 22271 22276
refl 22248
law 22278
subst 22251 22247 22184 22277 22279
+ 11447 8
+ 5 21802
= 22281 22282
spec 22265 1 22266
spec 22283 22239 22284
subst 22246 22248 22185 22280 22285
+ 127 21879
+ 584 22287
+ 142 21882
+ 11447 22289
= 22290 21802
= 22289 1
+ 127 21878
+ 1 22293
+ 142 21881
+ 5 22295
= 22296 8
= 22295 1
+ 127 10858
+ 21751 22299
+ 142 1350
+ 21767 22301
= 22302 21786
spec 6609 10858 6610
refl 22300
law 22305
subst 22303 22299 22238 22304 22306
+ 142 21786
+ 21767 143
= 22308 22309
+ 583 8
+ 5 1673
= 22311 22312
all 22313
spec 34 127 3047
spec 22314 21751 22315
spec 22310 10858 22316
subst 22298 22300 22239 22307 22317
refl 22294
law 22319
subst 22297 22293 22239 22318 22320
spec 22314 1 22315
spec 16376 21878 22322
subst 22292 22294 22240 22321 22323
refl 22288
law 22325
subst 22291 22287 22240 22324 22326
+ 22128 1
+ 11447 143
= 22328 22329
+ 11513 5
+ 22331 1
= 22332 22261
all 22333
spec 23 584 3047
spec 22334 127 22335
spec 22330 21879 22336
subst 22237 22288 22241 22327 22337
subst 22237 22241 22185 22286 22338
refl 22233
law 22340
subst 22236 22232 22185 22339 22341
+ 22129 1
+ 21768 22328
= 22343 22344
spec 21811 21753 21812
spec 22345 21879 22346
subst 22182 22233 22186 22342 22347
subst 22182 22186 22135 22231 22348
refl 22178
law 22350
subst 22181 22177 22135 22349 22351
+ 22130 1
+ 17 22343
= 22353 22354
spec 21823 21754 21824
spec 22355 21879 22356
subst 22132 22178 22136 22352 22357
subst 22132 22136 21758 22176 22358
+ 21755 20589
+ 22130 21743
= 22361 22353
= 21743 1
* 21872 1
* 21875 5
= 22365 1
* 21871 1
+ 55 22367
* 21874 5
+ 549 22369
= 22370 1
+ 1 22367
+ 5 22369
= 22373 8
= 22369 1
+ 15548 1612
* 9498 5
+ 22377 6649
= 22378 1
+ 21751 1612
+ 21767 6649
= 22381 21786
= 1837 11471
spec 66 583 3047
spec 22383 1 22384
refl 22380
law 22386
subst 22382 1612 10858 22385 22387
= 22378 12571
= 22377 1
* 142 10858
* 583 1350
= 22392 1
* 6670 583
* 584 1
* 5 1612
= 22395 22396
spec 85 142 6682
spec 22397 583 22398
* 1245 583
* 2205 862
= 22401 11471
spec 15518 1 15519
refl 22400
law 22404
subst 22402 1245 6670 22403 22405
= 1 22401
* 6649 1
* 862 59
= 22408 22409
all 22410
spec 86 142 3047
spec 22411 1 22412
spec 6698 583 22413
subst 22407 22400 22391 22414 22405
subst 22393 22400 22394 22406 22415
subst 22393 22394 21751 22399 22416
* 583 6649
= 22418 1612
refl 15549
law 22420
subst 22419 1612 10858 22385 22421
* 9498 1
* 583 1837
= 22423 22424
spec 22411 583 22412
spec 22425 1 22426
subst 22390 15549 22391 22422 22427
subst 22390 22391 21751 22417 22428
refl 22376
law 22430
subst 22389 15548 21751 22429 22431
subst 22379 22380 21878 22388 22432
* 21874 1
+ 22423 1837
= 22434 22435
* 22029 1
* 21805 1
+ 22438 59
= 22437 22439
all 22440
spec 80 9436 3047
spec 22441 583 22442
spec 22436 1 22443
subst 22375 22376 21878 22433 22444
refl 22372
law 22446
subst 22374 22367 21878 22445 22447
+ 1 22369
= 22370 22449
refl 22368
law 22451
subst 22450 55 1 13345 22452
subst 22371 22372 21879 22448 22453
* 21875 1
+ 55 22434
= 22455 22456
spec 22079 21871 22080
spec 22457 1 22458
subst 22366 22368 21879 22454 22459
= 21743 64
subst 22461 20015 21872 22112 21746
subst 22363 22364 21879 22460 22462
refl 22360
law 22464
subst 22362 20589 21879 22463 22465
+ 1 21743
= 21749 22467
= 21740 1
= 21740 6608
= 21739 1
= 21739 70
refl 21734
law 22473
subst 22472 20015 21872 22112 22474
subst 22471 21905 21762 21949 22475
refl 21735
law 22477
subst 22470 21734 21762 22476 22478
subst 22469 21789 21755 21827 22479
+ 21735 20589
refl 22481
law 22482
subst 22468 21735 21755 22480 22483
subst 21750 22360 22127 22466 22484
subst 21750 22127 21758 22359 22485
subst 21750 21758 21728 22126 22486
subst 21742 20589 17 21748 22487
subst 21733 21735 862 21738 22488
mp 21729 21730 22489
intro 22490
mp 21726 3047 22491
intro 22492
gen 22493
mp 21720 3047 22494
intro 22495
dne 22496
mp 21717 3047 22497
intro 22498
gen 22499
mp 815 21713 22500
intro 22501
dne 22502
mp 829 21707 22503
intro 22504
intro 22505
intro 22506
gen 22507
gen 22508
gen 22509
gen 22510
gen 22511
mp 839 21700 22512
intro 22513
* 1010 2332
+ 127 22515
= 22516 1
* 127 127
* 17 22518
* 1 22519
+ 17 2459
+ 5 22521
+ 22520 22522
+ 6661 22523
+ 8687 22524
+ 64 22525
* 5 2332
+ 22527 127
* 22528 434
+ 22529 17
= 1 22530
= 22530 1
+ 22520 22521
+ 6661 22533
+ 8687 22534
+ 64 22535
+ 22536 5
* 5 2454
* 142 142
* 127 22539
* 5 22540
+ 127 6714
+ 22541 22542
+ 8697 22543
+ 22538 22544
+ 8701 22545
+ 22546 17
= 22547 1
+ 22535 5
+ 64 22549
+ 22545 17
+ 8701 22551
+ 8701 1
= 22552 22553
= 22551 1
+ 22534 5
+ 8687 22556
+ 22544 17
+ 22538 22558
+ 22538 1
= 22559 22560
= 22558 1
+ 22533 5
+ 6661 22563
+ 22543 17
+ 8697 22565
+ 8697 1
= 22566 22567
= 22565 1
+ 22521 5
+ 22520 22570
+ 22542 17
+ 22541 22572
+ 22541 1
= 22573 22574
= 22572 1
+ 5 2459
+ 17 22577
+ 127 25
+ 17 128
= 22579 22580
spec 16377 5 16378
spec 22581 2459 22582
+ 2459 5
+ 17 22584
+ 6714 17
+ 127 22586
= 22587 128
+ 6714 1
+ 1 6714
= 22589 22590
spec 15 2459 3047
spec 22591 5 22592
refl 22585
law 22594
subst 22588 22584 22577 22593 22595
+ 22542 1
+ 127 22589
= 22597 22598
spec 16393 2459 16394
spec 22599 5 22600
subst 22576 22585 22578 22596 22601
subst 22576 22578 22522 22583 22602
refl 22571
law 22604
subst 22575 22570 22522 22603 22605
+ 22543 1
+ 22541 22597
= 22607 22608
* 583 583
* 142 22610
* 17 22611
+ 22612 5
+ 22613 1
+ 22612 8
= 22614 22615
all 22616
spec 23 22520 3047
spec 22617 22521 22618
spec 22609 5 22619
subst 22569 22571 22523 22606 22620
refl 22564
law 22622
subst 22568 22563 22523 22621 22623
+ 22544 1
+ 8697 22607
= 22625 22626
* 17 9436
+ 22628 5
+ 22629 1
+ 22628 8
= 22630 22631
all 22632
spec 23 6661 3047
spec 22633 22533 22634
spec 22627 5 22635
subst 22562 22564 22524 22624 22636
refl 22557
law 22638
subst 22561 22556 22524 22637 22639
+ 22545 1
+ 22538 22625
= 22641 22642
* 17 1141
+ 22644 5
+ 22645 1
+ 22644 8
= 22646 22647
all 22648
spec 23 8687 3047
spec 22649 22534 22650
spec 22643 5 22651
subst 22555 22557 22525 22640 22652
refl 22550
law 22654
subst 22554 22549 22525 22653 22655
+ 22546 1
+ 8701 22641
= 22657 22658
+ 22584 1
+ 2459 8
= 22660 22661
all 22662
spec 23 64 3047
spec 22663 22535 22664
spec 22659 5 22665
subst 22548 22550 22526 22656 22666
= 22530 42
= 22529 1
+ 6661 17
+ 64 22670
* 22671 16326
+ 8697 127
+ 8701 22673
* 22674 16369
= 22675 1
+ 64 8687
+ 22677 22534
+ 8701 22538
+ 22679 1
+ 8701 22560
= 22680 22681
spec 22663 8687 22664
spec 22682 22534 22683
* 64 16326
* 22670 16326
+ 22685 22686
* 8701 16369
* 22673 16369
+ 22688 22689
= 22690 1
+ 22677 22686
+ 22679 22689
= 22693 22680
= 22689 1
+ 6661 22520
+ 22696 22521
+ 8697 22541
+ 22698 1
+ 8697 22574
= 22699 22700
spec 22633 22520 22634
spec 22701 22521 22702
* 6661 16326
* 17 16326
+ 22704 22705
* 8697 16369
* 127 16369
+ 22707 22708
= 22709 1
+ 22696 22705
+ 22698 22708
= 22712 22699
= 22708 1
+ 9206 2459
* 127 51
+ 22716 6714
= 22717 22590
refl 22715
law 22719
subst 22718 9206 17 9207 22720
* 127 246
+ 22716 330
= 22722 22723
* 142 8
+ 2237 1245
= 22725 22726
all 22727
spec 74 17 3047
spec 22728 51 22729
spec 22724 127 22730
subst 22714 22715 22521 22721 22731
refl 22711
law 22733
subst 22713 22705 22521 22732 22734
+ 1 22708
= 22709 22736
= 22707 1
* 6661 51
* 6661 127
+ 22739 22740
* 8697 51
* 8697 142
+ 22742 22743
= 22744 1
+ 6661 22740
+ 8697 22743
= 22747 22567
= 22743 1
* 2459 127
* 1 22750
* 6714 142
* 5 22752
= 22753 59
spec 6751 127 6752
refl 22751
law 22756
subst 22754 22750 22519 22755 22757
* 8697 1
* 5 6749
= 22759 22760
spec 85 2459 6682
spec 22761 127 22762
subst 22749 22751 22520 22758 22763
refl 22746
law 22765
subst 22748 22740 22520 22764 22766
+ 1 22743
= 22744 22768
spec 53 6661 3047
refl 22741
law 22771
subst 22769 22739 6661 22770 22772
subst 22745 22746 22696 22767 22773
* 8697 246
+ 22742 22759
= 22775 22776
* 22628 8
* 22628 5
* 22628 1
+ 22779 22780
= 22778 22781
all 22782
spec 74 6661 3047
spec 22783 51 22784
spec 22777 127 22785
subst 22738 22741 22696 22774 22786
refl 22706
law 22788
subst 22737 22704 22696 22787 22789
subst 22710 22711 22697 22735 22790
* 22673 1
+ 22759 330
= 22792 22793
* 22629 1
+ 22780 59
= 22795 22796
all 22797
spec 80 6661 3047
spec 22798 17 22799
spec 22794 16326 22800
subst 22695 22706 22697 22791 22801
subst 22695 22697 22534 22703 22802
refl 22692
law 22804
subst 22694 22686 22534 22803 22805
+ 1 22689
= 22690 22807
= 22688 1
* 64 51
* 64 127
+ 22810 22811
* 8701 51
* 8701 142
+ 22813 22814
= 22815 1
+ 64 22811
+ 8701 22814
= 22818 22553
spec 8704 127 8705
refl 22817
law 22821
subst 22819 22811 8687 22820 22822
+ 1 22814
= 22815 22824
spec 53 64 3047
refl 22812
law 22827
subst 22825 22810 64 22826 22828
subst 22816 22817 22677 22823 22829
* 8701 246
+ 22813 8702
= 22831 22832
* 2459 8
* 2459 5
+ 22835 6713
= 22834 22836
all 22837
spec 74 64 3047
spec 22838 51 22839
spec 22833 127 22840
subst 22809 22812 22677 22830 22841
refl 22687
law 22843
subst 22808 22685 22677 22842 22844
subst 22691 22692 22678 22806 22845
* 22674 1
+ 8702 22792
= 22847 22848
* 22584 1
+ 6713 59
= 22850 22851
all 22852
spec 80 64 3047
spec 22853 22670 22854
spec 22849 16326 22855
subst 22676 22687 22678 22846 22856
subst 22676 22678 22536 22684 22857
* 22671 394
* 22674 434
= 22860 22847
= 434 1
spec 6609 51 6610
= 1 16381
= 16381 1
= 22090 208
refl 16349
law 22867
subst 22866 10169 127 10171 22868
addS 127 0
law 22870
subst 22865 16349 394 22869 22871
refl 16345
law 22873
subst 22864 16345 394 22872 22874
subst 22862 16345 16326 22863 22875
refl 22859
law 22877
subst 22861 394 16326 22876 22878
* 1 434
= 22529 22880
= 22528 1
+ 64 6661
+ 22883 17
+ 8701 8697
+ 22885 1
+ 8701 22567
= 22886 22887
spec 22663 6661 22664
spec 22888 17 22889
= 22528 11862
= 22527 1
* 1 22577
* 5 25
+ 8701 59
= 22894 22895
spec 73 5 21967
spec 22896 2459 22897
= 22527 59
= 2332 1
= 2332 42
refl 795
law 22902
subst 22901 707 2459 6673 22903
subst 22900 22584 22577 22593 22904
refl 798
law 22906
subst 22899 795 22577 22905 22907
subst 22892 22893 22883 22898 22908
refl 799
law 22910
subst 22891 798 22883 22909 22911
subst 22882 22884 22671 22890 22912
refl 800
law 22914
subst 22881 799 22671 22913 22915
subst 22669 22859 22672 22879 22916
subst 22669 22672 22536 22858 22917
refl 801
law 22919
subst 22668 800 22536 22918 22920
subst 22532 22537 22526 22667 22921
subst 22531 801 22526 22922 22920
+ 22520 22577
+ 6661 22924
+ 8687 22925
+ 64 22926
+ 17 22927
+ 17 6714
+ 22541 22929
+ 8697 22930
+ 22538 22931
+ 8701 22932
+ 127 22933
= 22934 1
+ 17 22926
+ 64 22936
+ 127 22932
+ 8701 22938
= 22939 22553
= 22938 1
+ 17 22925
+ 8687 22942
+ 127 22931
+ 22538 22944
= 22945 22560
= 22944 1
+ 17 22924
+ 6661 22948
+ 127 22930
+ 8697 22950
= 22951 22567
= 22950 1
+ 22520 22578
+ 127 22929
+ 22541 22955
= 22956 22574
refl 22954
law 22958
subst 22957 22578 22522 22583 22959
+ 127 22574
+ 22541 128
= 22961 22962
spec 16377 22520 16378
spec 22963 22577 22964
subst 22953 22954 22523 22960 22965
refl 22949
law 22967
subst 22952 22948 22523 22966 22968
+ 127 22567
+ 8697 128
= 22970 22971
spec 16377 6661 16378
spec 22972 22924 22973
subst 22947 22949 22524 22969 22974
refl 22943
law 22976
subst 22946 22942 22524 22975 22977
+ 127 22560
+ 22538 128
= 22979 22980
spec 16377 8687 16378
spec 22981 22925 22982
subst 22941 22943 22525 22978 22983
refl 22937
law 22985
subst 22940 22936 22525 22984 22986
+ 127 22553
+ 8701 128
= 22988 22989
spec 16377 64 16378
spec 22990 22926 22991
subst 22935 22937 22526 22987 22992
= 22516 128
= 22515 1
+ 1 1420
+ 51 22996
* 22997 22577
+ 5 6678
+ 51 22999
* 23000 22929
= 23001 1
+ 8687 22696
+ 64 23003
+ 22577 23004
+ 22538 22698
+ 8701 23006
+ 22929 23007
= 23008 1
+ 22520 2459
+ 6661 23010
+ 8687 23011
+ 64 23012
+ 5 23013
+ 22541 6714
+ 8697 23015
+ 22538 23016
+ 8701 23017
+ 17 23018
= 23019 1
+ 5 23012
+ 64 23021
+ 17 23017
+ 8701 23023
= 23024 22553
= 23023 1
+ 5 23011
+ 8687 23027
+ 17 23016
+ 22538 23029
= 23030 22560
= 23029 1
+ 5 23010
+ 6661 23033
+ 17 23015
+ 8697 23035
= 23036 22567
+ 17 22574
+ 22541 25
= 23038 23039
spec 22158 22520 22159
spec 23040 2459 23041
refl 23034
law 23043
subst 23037 23033 22924 23042 23044
+ 17 22567
+ 8697 25
= 23046 23047
spec 22158 6661 22159
spec 23048 23010 23049
subst 23032 23034 22925 23045 23050
refl 23028
law 23052
subst 23031 23027 22925 23051 23053
+ 17 22560
+ 22538 25
= 23055 23056
spec 22158 8687 22159
spec 23057 23011 23058
subst 23026 23028 22926 23054 23059
refl 23022
law 23061
subst 23025 23021 22926 23060 23062
+ 17 22553
+ 8701 25
= 23064 23065
spec 22158 64 22159
spec 23066 23012 23067
subst 23020 23022 22927 23063 23068
+ 2459 23004
+ 5 23070
+ 6714 23007
+ 17 23072
= 23073 25
= 23072 1
+ 2459 23003
+ 64 23076
+ 6714 23006
+ 8701 23078
= 23079 22553
= 23078 1
+ 2459 22696
+ 8687 23082
+ 6714 22698
+ 22538 23084
= 23085 22560
= 23084 1
+ 2459 22520
+ 6661 23088
+ 6714 22541
+ 8697 23090
= 23091 22567
spec 22591 22520 22592
refl 23089
law 23094
subst 23092 23088 23010 23093 23095
+ 6714 22567
+ 8697 22589
= 23097 23098
+ 9436 8
+ 9436 1
+ 5 23101
= 23100 23102
all 23103
spec 34 2459 3047
spec 23104 6661 23105
spec 23099 22520 23106
subst 23087 23089 23011 23096 23107
refl 23083
law 23109
subst 23086 23082 23011 23108 23110
+ 6714 22560
+ 22538 22589
= 23112 23113
spec 23104 8687 23105
spec 23114 22696 23115
subst 23081 23083 23012 23111 23116
refl 23077
law 23118
subst 23080 23076 23012 23117 23119
+ 6714 22553
+ 8701 22589
= 23121 23122
spec 23104 64 23105
spec 23123 23003 23124
subst 23075 23077 23013 23120 23125
refl 23071
law 23127
subst 23074 23070 23013 23126 23128
+ 22929 1
+ 17 22589
= 23130 23131
spec 21823 2459 21824
spec 23132 23004 23133
subst 23009 23071 23014 23129 23134
subst 23009 23014 22927 23069 23135
* 51 22577
* 22996 22577
+ 23137 23138
* 51 22929
* 22999 22929
+ 23140 23141
= 23142 1
+ 22577 23138
+ 22929 23141
= 23145 23130
= 23141 1
+ 8687 22520
+ 22883 23148
+ 22538 22541
+ 22885 23150
= 23151 1
+ 6661 23148
+ 64 23153
+ 8697 23150
+ 8701 23155
= 23156 22553
+ 8697 22560
+ 22538 22567
= 23158 23159
+ 22628 1
+ 5 23161
= 22631 23162
all 23163
spec 34 6661 3047
spec 23164 8687 23165
spec 23160 22520 23166
refl 23154
law 23168
subst 23157 23153 23003 23167 23169
spec 22888 23148 22889
subst 23152 23154 23004 23170 23171
* 1420 22577
+ 22893 23173
* 5 22929
* 6678 22929
+ 23175 23176
= 23177 1
+ 22883 23173
+ 22885 23176
= 23180 22886
= 23176 1
* 1420 5
* 1420 2459
+ 23183 23184
* 6678 17
* 6678 6714
+ 23186 23187
= 23188 1
+ 8687 23184
+ 22538 23187
= 23191 22560
= 23187 1
* 127 2459
* 1 23194
* 142 6714
* 5 23196
= 23197 59
= 23196 1
* 707 127
* 2331 142
= 23201 6670
refl 23200
law 23203
subst 23202 707 2459 6673 23204
= 1 23201
* 142 330
= 9633 23207
spec 6699 17 6700
spec 23208 127 23209
subst 23206 23200 23194 23210 23204
subst 23199 23200 22750 23205 23211
subst 23199 22750 22519 22755 23212
refl 23195
law 23214
subst 23198 23194 22519 23213 23215
spec 6681 2459 6683
subst 23193 23195 22520 23216 23217
refl 23190
law 23219
subst 23192 23184 22520 23218 23220
+ 1 23187
= 23188 23222
= 23186 1
* 5 161
= 23225 59
refl 7526
law 23227
subst 23226 163 6664 15530 23228
spec 6681 5 6683
subst 23224 7526 8687 23229 23230
refl 23185
law 23232
subst 23223 23183 8687 23231 23233
subst 23189 23190 23148 23221 23234
* 6678 25
+ 23186 6679
= 23236 23237
* 2449 8
* 2449 5
* 2449 1
+ 23240 23241
= 23239 23242
all 23243
spec 74 1420 3047
spec 23244 5 23245
spec 23238 2459 23246
subst 23182 23185 23148 23235 23247
refl 23179
law 23249
subst 23181 23173 23148 23248 23250
+ 1 23176
= 23177 23252
refl 23174
law 23254
subst 23253 22893 22883 22898 23255
subst 23178 23179 23149 23251 23256
* 22999 1
+ 59 6679
= 23258 23259
spec 79 1420 21993
spec 23260 22577 23261
subst 23147 23174 23149 23257 23262
subst 23147 23149 23004 23172 23263
refl 23144
law 23265
subst 23146 23138 23004 23264 23266
+ 1 23141
= 23142 23268
= 23140 1
* 51 2459
+ 549 23271
* 51 6714
+ 5000 23273
= 23274 1
+ 5 23271
+ 17 23273
= 23277 25
spec 56 2459 3047
refl 23276
law 23280
subst 23278 23271 2459 23279 23281
+ 1 23273
= 23274 23283
refl 23272
law 23285
subst 23284 549 5 4985 23286
subst 23275 23276 22577 23282 23287
* 51 25
+ 5000 55
= 23289 23290
* 51 8
+ 549 55
= 23292 23293
all 23294
spec 74 51 3047
spec 23295 5 23296
spec 23291 2459 23297
subst 23270 23272 22577 23288 23298
refl 23139
law 23300
subst 23269 23137 22577 23299 23301
subst 23143 23144 23005 23267 23302
* 23000 1
+ 55 23258
= 23304 23305
spec 22079 22996 22080
spec 23306 22577 23307
subst 23002 23139 23005 23303 23308
subst 23002 23005 22927 23136 23309
* 22997 795
* 23000 2332
= 23312 23304
refl 23311
law 23314
subst 23313 795 22577 22905 23315
* 1 2332
= 22515 23317
= 1010 1
+ 22996 51
+ 22999 51
= 23321 1
+ 51 1420
+ 1 23323
+ 5 246
+ 51 8
= 23325 23326
spec 34 1 3047
spec 33 51 23328
spec 23327 1420 23329
+ 1420 51
+ 1 23331
+ 6678 51
+ 5 23333
= 23334 8
+ 6678 1
+ 1 6678
= 23336 23337
spec 15 1420 3047
spec 23338 51 23339
refl 23332
law 23341
subst 23335 23331 23323 23340 23342
+ 22999 1
+ 5 23336
= 23344 23345
spec 22 1420 21865
spec 23346 51 23347
subst 23322 23332 23324 23343 23348
subst 23322 23324 22997 23330 23349
s 22996
= 1 23321
+ 22996 0
s 23353
+ 22999 0
s 23355
= 23356 208
add0 22996
law 23358
refl 23354
law 23360
subst 23357 23353 22996 23359 23361
addS 22996 0
law 23363
subst 23322 23354 23351 23362 23364
refl 23320
law 23366
subst 23352 23320 23351 23365 23367
= 1010 208
= 913 1
* 16326 1
* 16369 5
= 23372 1
+ 55 330
+ 549 2237
= 23375 1
+ 1 330
+ 5 2237
= 23378 8
refl 23377
law 23380
subst 23379 330 1420 6688 23381
+ 1 2237
= 23375 23383
refl 23374
law 23385
subst 23384 55 1 13345 23386
subst 23376 23377 22996 23382 23387
* 16369 1
+ 55 1245
= 23389 23390
spec 22079 127 22080
spec 23391 1 23392
subst 23373 23374 22996 23388 23393
= 913 64
refl 663
law 23396
subst 23395 394 16326 22876 23397
subst 23370 23371 22996 23394 23398
refl 794
law 23400
subst 23369 663 22996 23399 23401
subst 23319 23351 23320 23368 23402
subst 23319 23320 22997 23350 23403
refl 796
law 23405
subst 23318 794 22997 23404 23406
subst 22995 23311 22998 23316 23407
subst 22995 22998 22927 23310 23408
refl 797
law 23410
subst 22994 796 22927 23409 23411
subst 22517 22928 22526 22993 23412
subst 22517 22526 801 22923 23413
gen 23414
gen 23415
gen 23416
gen 23417
mp 806 22514 23418
intro 23419
imp 773 21307
all 23421
imp 23422 89
all 23423
imp 23424 89
imp 219 23425
all 23426
spec 23426 1 3047
mp 107 23428 17955
intro 23429
imp 662 21307
all 23431
imp 23432 89
all 23433
imp 23434 89
imp 317 23435
imp 23426 23436
all 23437
imp 4744 784
all 23439
imp 23440 89
all 23441
imp 23442 89
imp 112 23443
ind 23426
s 10682
* 23446 1
* 569 0
s 23448
= 23447 23449
imp 23450 89
all 23451
imp 23452 89
imp 4744 23453
all 23454
spec 23441 0 3047
mp 23455 23456 4762
intro 23457
intro 23458
mp 23444 23445 23459
spec 20548 5 20549
mp 117 23461 20551
mp 317 23462 3047
mp 219 3047 23463
* 20042 17
s 23465
= 21317 23466
imp 23467 89
all 23468
imp 23469 89
imp 9771 23470
all 23471
imp 23472 89
all 23473
imp 23474 89
* 738 5
= 23476 21499
imp 23477 89
all 23478
imp 23479 89
imp 23480 89
all 23481
* 864 5
= 23483 21510
imp 23484 89
all 23485
imp 23486 89
imp 23487 89
all 23488
imp 23489 89
imp 2299 23490
imp 21450 23491
imp 20040 23492
imp 9829 23493
imp 10673 2822
imp 250 23495
all 23496
* 1029 5
s 21535
= 23498 23499
imp 23500 89
all 23501
imp 23502 89
imp 23503 89
all 23504
imp 23505 89
imp 317 23506
imp 9758 23507
imp 23497 23508
imp 9858 23509
all 23510
imp 722 2541
imp 250 23512
all 23513
* 1062 5
* 19335 1
s 23516
= 23515 23517
imp 23518 89
all 23519
imp 23520 89
imp 23521 89
all 23522
imp 23523 89
imp 317 23524
imp 733 23525
imp 23514 23526
imp 8389 23527
all 23528
all 23529
spec 754 127 3047
spec 23530 17 23531
spec 23511 17 23532
spec 23494 5 23533
mp 718 23534 3047
mp 729 23535 3047
spec 107 17 3047
mp 9657 23536 23537
mp 1084 23538 3047
* 21640 17
s 23540
= 21668 23541
imp 23542 89
all 23543
imp 23544 89
imp 12822 23545
all 23546
imp 23547 89
all 23548
imp 23549 89
= 7 1133
imp 23551 89
all 23552
imp 23553 89
* 20299 1
* 20330 17
s 23556
= 23555 23557
imp 23558 89
all 23559
imp 23560 89
imp 23554 23561
all 23562
imp 23563 89
all 23564
imp 23565 89
* 142 23541
+ 23567 17
* 21640 23568
s 23569
= 21668 23570
imp 23571 89
all 23572
imp 23573 89
imp 12822 23574
all 23575
* 17 21499
+ 23577 1
spec 23564 23578 3047
* 1062 1
= 23580 5
imp 23581 89
all 23582
imp 23583 89
s 21743
* 21366 23585
* 127 23585
+ 23587 5
* 20042 23588
s 23589
= 1 23570
* 21640 1
s 23592
* 142 23593
+ 23594 1
* 21640 23595
s 23596
* 21642 23593
= 23597 23598
* 20330 1
s 23600
* 5 23601
+ 23602 1
* 20330 23603
s 23604
* 20330 5
s 23606
* 23607 23601
= 23605 23608
all 23609
spec 765 20042 3047
spec 23610 127 23611
spec 23599 5 23612
refl 23590
law 23614
subst 23591 23590 23586 23613 23615
imp 2000 89
* 21642 23541
= 21668 23618
imp 23619 89
all 23620
imp 23621 89
* 20330 583
s 23623
= 23580 23624
imp 23625 89
all 23626
imp 23627 89
* 23624 5
= 23580 23629
imp 23630 89
all 23631
imp 23632 89
imp 23628 23633
= 21592 17
imp 23635 89
all 23636
imp 23637 89
= 21592 69
imp 23639 89
all 23640
imp 23641 89
imp 23638 23642
all 23643
* 208 862
s 23645
spec 639 23646 3047
spec 23644 21366 23647
spec 23634 23585 23648
= 23555 23624
imp 23650 89
all 23651
imp 23652 89
imp 4978 23653
spec 23654 1 3047
spec 225 1 3047
spec 224 142 23656
spec 266 142 9772
mp 12822 23658 3047
mp 3159 23657 23659
mp 23617 23660 3047
mp 2340 23655 23661
mp 21672 23649 23662
mp 23622 3047 23663
intro 23664
* 20330 127
s 23666
* 23624 23667
= 23555 23668
imp 23669 89
all 23670
imp 23671 89
subst 281 1 142 3047 3142
* 1133 1034
s 23674
* 23675 1
= 23676 5
imp 23677 89
all 23678
imp 23679 89
* 23585 21366
= 1 23618
* 21642 1
* 1 21642
= 23683 23684
spec 66 21366 3047
spec 23685 23585 23686
refl 23586
law 23688
subst 23682 23586 23681 23687 23689
* 19305 1
= 23691 23541
imp 23692 89
all 23693
imp 23694 89
= 23676 23667
imp 23696 89
all 23697
imp 23698 89
* 23667 5
= 23676 23700
imp 23701 89
all 23702
imp 23703 89
imp 23699 23704
* 1625 1067
s 23706
* 23707 1
= 23708 17
imp 23709 89
all 23710
imp 23711 89
= 23708 69
imp 23713 89
all 23714
imp 23715 89
imp 23712 23716
all 23717
spec 639 19276 3047
spec 23718 23585 23719
spec 23705 21366 23720
* 19276 17
= 23722 23585
spec 23693 17 3047
mp 23723 23724 3047
intro 23725
mp 23695 23721 23726
subst 23680 23681 23586 23690 23727
subst 23672 142 1 23673 23728
mp 23622 3047 23729
intro 23730
mp 23617 23665 23731
intro 23732
dne 23733
subst 23584 23586 23590 23616 23734
intro 23735
gen 23736
mp 23576 23579 23737
intro 23738
mp 23566 3047 23739
intro 23740
gen 23741
mp 23479 3047 23742
intro 23743
dne 23744
mp 23550 3047 23745
intro 23746
gen 23747
mp 23482 23539 23748
intro 23749
dne 23750
mp 23475 3047 23751
intro 23752
gen 23753
mp 23424 23464 23754
intro 23755
dne 23756
intro 23757
intro 23758
gen 23759
mp 23438 23460 23760
mp 23427 23430 23761
intro 23762
intro 23763
gen 23764
gen 23765
mp 793 23420 23766
intro 23767
s 163
* 17 23769
+ 23770 5
* 127 23771
s 23772
= 23773 1
* 5 470
* 1 23775
+ 1707 8701
+ 23776 23777
+ 51 23778
s 707
* 23780 23769
= 1 23781
= 23781 1
+ 51 8701
+ 51 1707
* 23784 23785
+ 51 2459
+ 51 6664
* 23787 23788
= 23789 1
+ 23776 8701
+ 23785 23791
* 5 22519
+ 23793 2459
+ 23788 23794
= 23795 1
+ 1707 23791
+ 51 23797
+ 6664 23794
+ 51 23799
= 23800 246
+ 23793 1
+ 6664 23802
+ 6664 1
+ 23793 23804
= 23803 23805
+ 2454 8
+ 2454 1
+ 5 23808
= 23807 23809
all 23810
spec 34 1707 3047
spec 23811 23776 23812
spec 23806 8701 23813
refl 23798
law 23815
subst 23801 23797 23778 23814 23816
+ 23788 1
+ 51 23804
= 23818 23819
+ 22075 1
= 23821 23326
all 23822
spec 23 51 3047
spec 23823 1707 23824
spec 23820 23791 23825
subst 23796 23798 23779 23817 23826
* 51 23785
* 8701 23785
+ 23828 23829
* 51 23788
* 2459 23788
+ 23831 23832
= 23833 1
+ 23785 23829
+ 23788 23832
= 23836 23818
= 23832 1
+ 8701 23776
+ 2459 1
+ 1 2459
= 23840 23841
spec 15 8701 3047
spec 23842 23776 23843
* 8701 1707
+ 22813 23845
* 2459 51
* 2459 6664
+ 23847 23848
= 23849 1
+ 8701 23845
+ 2459 23848
= 23852 23840
= 23848 1
* 1 470
* 5 23855
* 5 22518
* 17 23857
= 23858 1
* 64 470
spec 8704 470 8705
* 59 470
* 69 22518
* 1 22518
= 23863 23864
refl 23862
law 23866
subst 23865 59 64 8713 23867
= 1 23863
spec 84 470 8720
subst 23869 23862 23856 23870 23867
subst 23859 23862 23860 23868 23871
subst 23859 23860 23776 23861 23872
* 17 1707
* 5 23874
* 127 6664
* 17 23876
= 23877 70
= 23876 1
* 1707 17
spec 6723 17 6724
* 70 17
* 163 127
= 23883 1420
refl 23882
law 23885
subst 23884 70 1707 6709 23886
= 1 23883
spec 6735 17 6738
subst 23888 23882 23874 23889 23886
subst 23879 23882 23880 23887 23890
subst 23879 23880 23855 23881 23891
refl 23875
law 23893
subst 23878 23874 23855 23892 23894
spec 11587 1707 11588
subst 23854 23875 23856 23895 23896
subst 23854 23856 23776 23873 23897
refl 23851
law 23899
subst 23853 23845 23776 23898 23900
+ 1 23848
= 23849 23902
spec 53 8701 3047
refl 23846
law 23905
subst 23903 22813 8701 23904 23906
subst 23850 23851 23839 23901 23907
* 2459 246
+ 23847 6713
= 23909 23910
* 6714 8
+ 6715 6749
= 23912 23913
all 23914
spec 74 8701 3047
spec 23915 51 23916
spec 23911 1707 23917
subst 23838 23846 23839 23908 23918
subst 23838 23839 23791 23844 23919
refl 23835
law 23921
subst 23837 23829 23791 23920 23922
+ 1 23832
= 23833 23924
= 23831 1
* 51 1707
+ 350 23927
* 51 6664
+ 350 23929
= 23930 1
+ 51 23927
+ 51 23929
= 23933 246
spec 56 1707 3047
refl 23932
law 23936
subst 23934 23927 1707 23935 23937
+ 1 23929
= 23930 23939
spec 56 51 3047
refl 23928
law 23942
subst 23940 350 51 23941 23943
subst 23931 23932 23785 23938 23944
* 51 246
+ 350 55
= 23946 23947
spec 23295 51 23296
spec 23948 1707 23949
subst 23926 23928 23785 23945 23950
refl 23830
law 23952
subst 23925 23828 23785 23951 23953
subst 23834 23835 23792 23923 23954
* 23787 1
+ 55 6713
= 23956 23957
spec 22079 8701 22080
spec 23958 23785 23959
subst 23790 23830 23792 23955 23960
subst 23790 23792 23779 23827 23961
* 23784 756
* 23787 23769
= 23964 23956
= 23769 1
+ 1707 51
+ 1 6664
= 23804 23968
spec 15 1707 3047
spec 23969 51 23970
s 1707
+ 6664 51
= 1 23973
= 23973 1
+ 1707 0
s 23976
+ 6664 0
s 23978
= 23979 208
add0 1707
law 23981
refl 23977
law 23983
subst 23980 23976 1707 23982 23984
addS 1707 0
law 23986
subst 23975 23977 23972 23985 23987
refl 23967
law 23989
subst 23974 23967 23972 23988 23990
= 23769 208
refl 756
law 23993
subst 23992 70 1707 6709 23994
subst 23966 23972 23967 23991 23995
subst 23966 23967 23785 23971 23996
refl 23963
law 23998
subst 23965 756 23785 23997 23999
* 1 23769
= 23781 24001
= 23780 1
+ 8701 51
spec 23842 51 23843
s 8701
+ 2459 51
= 1 24007
= 24007 1
+ 8701 0
s 24010
+ 2459 0
s 24012
= 24013 208
add0 8701
law 24015
refl 24011
law 24017
subst 24014 24010 8701 24016 24018
addS 8701 0
law 24020
subst 24009 24011 24006 24019 24021
refl 24004
law 24023
subst 24008 24004 24006 24022 24024
= 23780 208
refl 761
law 24027
subst 24026 69 8701 9180 24028
subst 24003 24006 24004 24025 24029
subst 24003 24004 23784 24005 24030
refl 762
law 24032
subst 24002 761 23784 24031 24033
subst 23783 23963 23786 24000 24034
subst 23783 23786 23779 23962 24035
subst 23782 762 23779 24036 24033
+ 23778 51
+ 6664 2459
+ 23793 24039
+ 24040 51
= 24041 1
+ 51 23777
+ 23776 24043
+ 23793 246
+ 51 23802
= 24045 24046
* 17 22540
+ 24048 8
+ 24048 1
+ 5 24050
= 24049 24051
all 24052
spec 34 23776 3047
spec 24053 51 24054
spec 24047 23777 24055
+ 23777 51
+ 23776 24057
+ 24039 51
+ 23793 24059
= 24060 23802
= 24059 1
+ 1707 23784
+ 6664 246
= 24064 23819
spec 23811 51 23812
spec 24065 8701 24066
+ 1707 24004
+ 6664 24007
= 24069 23804
refl 24068
law 24071
subst 24070 24004 23784 24005 24072
+ 24039 1
+ 6664 23840
= 24074 24075
+ 2454 5
+ 24077 1
= 24078 23807
all 24079
spec 23 1707 3047
spec 24080 8701 24081
spec 24076 51 24082
subst 24062 24068 24063 24073 24083
subst 24062 24063 24043 24067 24084
refl 24058
law 24086
subst 24061 24057 24043 24085 24087
+ 24040 1
+ 23793 24074
= 24089 24090
+ 24048 5
+ 24092 1
= 24093 24049
all 24094
spec 23 23776 3047
spec 24095 23777 24096
spec 24091 51 24097
subst 24042 24058 24044 24088 24098
subst 24042 24044 23779 24056 24099
s 23778
= 1 24041
+ 23778 0
s 24103
+ 24040 0
s 24105
= 24106 208
add0 23778
law 24108
refl 24104
law 24110
subst 24107 24103 23778 24109 24111
addS 23778 0
law 24113
subst 24042 24104 24101 24112 24114
refl 24038
law 24116
subst 24102 24038 24101 24115 24117
= 23773 208
= 23772 1
* 1 8701
+ 24121 5
+ 1 24122
* 17 24123
+ 8693 17
+ 5 24125
* 127 24126
= 24127 1
* 17 24122
+ 70 24129
* 127 24125
+ 163 24131
= 24132 1
+ 1707 24129
+ 6664 24131
= 24135 23804
= 24131 1
* 17 24121
+ 24138 69
* 127 8693
+ 24140 707
= 24141 1
+ 23776 69
+ 23793 707
= 24144 23802
refl 24143
law 24146
subst 24145 69 8701 9180 24147
+ 1 707
= 24141 24149
= 24140 1
* 17 8701
* 1 24152
* 5 23194
= 24154 59
= 23194 1
* 8701 17
spec 11587 17 11588
* 69 17
= 23200 1420
refl 24159
law 24161
subst 24160 69 8701 9180 24162
= 1 23200
spec 11597 17 11598
subst 24164 24159 24152 24165 24162
subst 24156 24159 24157 24163 24166
subst 24156 24157 23775 24158 24167
refl 24153
law 24169
subst 24155 24152 23775 24168 24170
* 1707 8701
spec 6723 8701 6724
* 70 8701
* 163 2459
= 24175 6661
refl 24174
law 24177
subst 24176 70 1707 6709 24178
= 1 24175
spec 6735 8701 6738
subst 24180 24174 24138 24181 24178
subst 24151 24174 24172 24179 24182
subst 24151 24172 24153 24173 24183
subst 24151 24153 23776 24171 24184
refl 24139
law 24186
subst 24150 24138 23776 24185 24187
subst 24142 24143 23791 24148 24188
+ 8693 1
* 127 24190
+ 24140 330
= 24191 24192
spec 22728 24121 22729
spec 24193 5 24194
subst 24137 24139 23791 24189 24195
refl 24134
law 24197
subst 24136 24129 23791 24196 24198
+ 1 24131
= 24132 24200
refl 24130
law 24202
subst 24201 70 1707 6709 24203
subst 24133 24134 23797 24199 24204
spec 22728 1 22729
spec 21930 24122 24206
subst 24128 24130 23797 24205 24207
subst 24128 23797 23778 23814 24208
= 23772 330
= 23771 1
+ 24122 1
+ 24125 5
= 24213 1
+ 24121 13
+ 8693 8
+ 5 24190
= 24216 24217
* 17 6714
+ 24219 8
+ 24219 1
+ 5 24221
= 24220 24222
all 24223
spec 34 24121 3047
spec 24224 1 24225
spec 24218 5 24226
+ 24121 8
+ 8693 18
= 24229 24190
refl 24228
law 24231
subst 24230 8 13 12297 24232
+ 24125 1
+ 8693 25
= 24234 24235
+ 24219 5
+ 24237 1
= 24238 24220
all 24239
spec 23 24121 3047
spec 24240 5 24241
spec 24236 1 24242
subst 24214 24228 24215 24233 24243
subst 24214 24215 24123 24227 24244
= 23771 13
= 23770 1
* 5 23785
* 17 23788
= 24249 1
+ 5 24121
spec 10288 24121 10289
* 5 1707
+ 21915 24253
* 17 6664
+ 9206 24255
= 24256 1
+ 5 24253
+ 17 24255
= 24259 25
= 24255 1
* 64 17
spec 8704 17 8705
* 59 17
* 69 127
= 24265 1420
refl 24264
law 24267
subst 24266 59 64 8713 24268
= 1 24265
spec 84 17 8720
subst 24270 24264 24253 24271 24268
subst 24261 24264 24262 24269 24272
subst 24261 24262 24121 24263 24273
refl 24258
law 24275
subst 24260 24253 24121 24274 24276
+ 1 24255
= 24256 24278
refl 24254
law 24280
subst 24279 21915 5 16062 24281
subst 24257 24258 24251 24277 24282
spec 21946 1707 21947
subst 24250 24254 24251 24283 24284
subst 24250 24251 24122 24252 24285
= 23770 70
refl 757
law 24288
subst 24287 756 23785 23997 24289
subst 24247 24248 24122 24286 24290
refl 758
law 24292
subst 24246 757 24122 24291 24293
subst 24211 24212 24123 24245 24294
refl 759
law 24296
subst 24210 758 24123 24295 24297
subst 24120 24124 23778 24209 24298
refl 760
law 24300
subst 24119 759 23778 24299 24301
subst 23774 24101 24038 24118 24302
subst 23774 24038 23779 24100 24303
subst 23774 23779 762 24037 24304
gen 24305
gen 24306
gen 24307
mp 766 23768 24308
intro 24309
* 18660 5
* 19276 1
s 24312
= 24311 24313
imp 24314 89
all 24315
imp 24316 89
imp 24317 89
all 24318
imp 24319 89
= 58 583
imp 24321 89
all 24322
spec 20039 208 3047
spec 623 1 3047
mp 623 24324 24325
spec 9779 127 9780
+ 208 5
= 24328 17
spec 771 5 3047
+ 6 17
= 24331 1
+ 51 13
+ 183 5
= 1 24334
= 24334 1
+ 16324 5
= 24337 1
+ 51 18
= 24339 246
refl 23326
law 24341
subst 24340 8 13 12297 24342
+ 16324 1
+ 51 25
= 24344 24345
spec 23823 5 23824
spec 24346 1 24347
subst 24338 23326 24333 24343 24348
= 24334 13
= 183 1
spec 10288 51 10289
= 1 16343
= 16343 1
= 16348 208
refl 17870
law 24356
subst 24355 11371 5 11373 24357
addS 5 0
law 24359
subst 24354 17870 6 24358 24360
refl 17865
law 24362
subst 24353 17865 6 24361 24363
subst 24351 17865 22075 24352 24364
refl 7
law 24366
subst 24350 6 22075 24365 24367
subst 24336 23821 24333 24349 24368
subst 24335 7 24333 24369 24367
+ 246 5
spec 23823 1 23824
spec 23822 5 24372
= 24331 42
refl 24328
law 24375
subst 24374 208 246 17890 24376
subst 24332 24371 24333 24373 24377
subst 24332 24333 7 24370 24378
subst 24332 7 17 3047 24379
mp 24329 24330 24380
intro 24381
mp 773 24327 24382
mp 3227 24383 3047
mp 2299 24326 24384
* 20181 5
s 23691
= 24386 24387
imp 24388 89
all 24389
imp 24390 89
imp 24391 89
all 24392
imp 24393 89
* 18660 1
* 18659 18659
* 18659 24396
s 24397
= 24395 24398
imp 24399 89
all 24400
= 246 18659
imp 24402 89
all 24403
imp 24404 89
spec 705 734 3047
= 246 913
imp 24407 89
all 24408
imp 24409 89
imp 250 24410
imp 10623 24411
spec 631 183 3047
spec 24412 583 24413
mp 3120 24414 21477
mp 9858 24415 3047
mp 24405 24406 24416
* 908 1034
s 24418
* 24419 5
s 23676
= 24420 24421
imp 24422 89
all 24423
imp 24424 89
imp 24425 89
all 24426
imp 24427 89
* 434 17
* 434 20180
* 24429 24430
+ 24431 5
* 20181 24432
= 24433 24387
imp 24434 89
all 24435
imp 24436 89
* 394 18659
* 4561 24438
+ 24439 1
spec 24426 24440 3047
* 18660 24440
* 19276 24439
s 24443
= 24442 24444
spec 24435 24439 3047
= 24433 1
* 18660 24439
+ 24448 24395
* 20181 24431
+ 24450 24386
= 24451 1
+ 24448 24398
* 20180 20180
* 20180 24454
s 24455
+ 24450 24456
= 24457 1
* 863 24439
s 24459
+ 24448 24460
* 19214 24431
s 24462
+ 24450 24463
= 24464 1
+ 18660 863
* 24466 24439
s 24467
+ 20181 19214
* 24469 24431
s 24470
* 1 24431
s 24472
= 24471 24473
= 1 19305
= 19305 1
+ 394 183
* 24477 862
s 24478
+ 434 394
* 24480 869
s 24481
= 24482 1
+ 18659 863
s 24484
= 1 24469
+ 20181 1
+ 20180 1
s 24488
= 24487 24489
spec 11 18659 3047
spec 24490 863 24491
refl 24466
law 24493
subst 24486 24466 24485 24492 24494
= 24482 208
* 24480 1
+ 916 663
= 24497 24498
+ 908 5
* 24500 1
+ 20767 59
= 24501 24502
all 24503
spec 80 394 3047
spec 24504 183 24505
spec 24499 862 24506
refl 24479
law 24508
subst 24496 24478 24484 24507 24509
subst 24483 24485 24466 24495 24510
s 11464
= 19305 24512
+ 394 17
s 24514
= 1 24480
addS 394 17
law 24517
refl 24477
law 24519
subst 24516 24477 24515 24518 24520
= 908 208
+ 434 127
= 1 24523
refl 24514
law 24525
subst 24524 24514 142 3047 24526
refl 434
law 24528
subst 24522 142 24514 24527 24529
subst 22086 24515 24477 24521 24530
refl 19276
law 24532
subst 24513 434 24477 24531 24533
subst 24476 24479 24466 24511 24534
subst 24475 19276 24466 24535 24533
refl 24468
law 24537
subst 24474 24466 19276 24536 24538
+ 24448 24459
s 24540
+ 24450 24462
s 24542
= 24543 208
= 1 24470
* 24469 1
* 20181 1
* 19214 1
+ 24547 24548
= 24546 24549
+ 24419 5
* 24551 1
* 24419 1
+ 24553 59
= 24552 24554
all 24555
spec 80 18660 3047
spec 24556 863 24557
spec 24550 24439 24558
refl 24467
law 24560
subst 24545 24467 24540 24559 24561
refl 24541
law 24563
subst 24544 24540 24467 24562 24564
addS 24448 24459
law 24566
subst 24465 24541 24468 24565 24567
subst 24465 24468 24444 24539 24568
+ 24450 208
= 24457 24570
= 1 24462
= 24462 1
* 183 4561
* 862 24438
* 24574 24575
* 869 24430
* 1 24577
= 24578 24455
* 394 24429
= 1 24580
= 24580 1
* 394 10694
* 394 17
* 434 24584
= 24585 916
refl 24583
law 24587
subst 24586 10694 862 3047 24588
+ 8693 6664
+ 8701 24590
+ 5 24591
= 1 24585
= 24585 1
+ 5 8701
* 16326 24595
* 16369 22521
= 24597 1
+ 24595 24590
+ 22521 1
+ 17 23840
= 24600 24601
spec 21823 8701 21824
spec 24602 24590 24603
* 51 24595
* 127 24595
+ 24605 24606
* 51 22521
* 142 22521
+ 24608 24609
= 24610 1
+ 24595 24606
+ 22521 24609
= 24613 24600
= 24609 1
+ 6664 8693
+ 1 2454
= 23808 24617
spec 15 6664 3047
spec 24618 8693 24619
* 127 8701
+ 163 24621
* 142 2459
+ 161 24623
= 24624 1
+ 6664 24621
+ 2454 24623
= 24627 23808
= 24623 1
* 5 707
* 17 2331
= 24631 70
refl 24630
law 24633
subst 24632 707 2459 6673 24634
* 6664 17
spec 8733 17 8734
* 163 17
* 161 127
= 24639 1420
refl 24638
law 24641
subst 24640 163 6664 15530 24642
= 1 24639
spec 15536 17 15537
subst 24644 24638 24621 24645 24642
subst 24629 24638 24636 24643 24646
subst 24629 24636 24630 24637 24647
subst 24629 24630 8693 24635 24648
refl 24626
law 24650
subst 24628 24621 8693 24649 24651
+ 1 24623
= 24624 24653
refl 24622
law 24655
subst 24654 163 6664 15530 24656
subst 24625 24626 24616 24652 24657
* 142 25
+ 161 1245
= 24659 24660
* 583 8
+ 2205 1612
= 24662 24663
all 24664
spec 74 127 3047
spec 24665 5 24666
spec 24661 8701 24667
subst 24615 24622 24616 24658 24668
subst 24615 24616 24590 24620 24669
refl 24612
law 24671
subst 24614 24606 24590 24670 24672
+ 1 24609
= 24610 24674
= 24608 1
* 51 8701
+ 549 24677
+ 5000 23271
= 24679 1
+ 5 24677
+ 17 23271
= 24682 25
spec 56 8701 3047
refl 24681
law 24685
subst 24683 24677 8701 24684 24686
+ 1 23271
= 24679 24688
refl 24678
law 24690
subst 24689 549 5 4985 24691
subst 24680 24681 24595 24687 24692
spec 23291 8701 23297
subst 24676 24678 24595 24693 24694
refl 24607
law 24696
subst 24675 24605 24595 24695 24697
subst 24611 24612 24599 24673 24698
spec 23391 24595 23392
subst 24598 24607 24599 24699 24700
subst 24598 24599 24592 24604 24701
* 16326 10694
* 16369 24584
= 24704 23389
= 24584 1
* 16324 5
* 16326 17
= 24708 1
+ 549 69
+ 5000 707
= 24711 1
+ 5 69
+ 17 707
= 24714 25
refl 24713
law 24716
subst 24715 69 8701 9180 24717
= 24711 24149
refl 24710
law 24720
subst 24719 549 5 4985 24721
subst 24712 24713 24595 24718 24722
= 23371 23374
spec 22079 17 22080
spec 24724 5 24725
subst 24709 24710 24595 24723 24726
= 24584 1707
refl 10694
law 24729
subst 24728 183 16324 16360 24730
subst 24706 24707 24595 24727 24731
refl 24703
law 24733
subst 24705 10694 24595 24732 24734
* 1 24584
= 24585 24736
subst 24737 394 16326 22876 24588
subst 24594 24703 24596 24735 24738
subst 24594 24596 24592 24702 24739
subst 24593 24583 24592 24740 24588
+ 5 6664
* 16324 24742
+ 17 2454
* 16326 24744
= 24745 1
+ 8701 8693
+ 24742 24747
+ 2459 24219
+ 24744 24749
= 24750 1
+ 6664 24747
+ 5 24752
+ 2454 24749
+ 17 24754
= 24755 25
= 24754 1
+ 8701 24616
+ 2454 24219
+ 2459 24759
= 24760 23840
refl 24758
law 24762
subst 24761 24616 24590 24620 24763
+ 2454 23840
+ 2459 23808
= 24765 24766
+ 1141 8
+ 1141 1
+ 5 24769
= 24768 24770
all 24771
spec 34 6664 3047
spec 24772 8701 24773
spec 24767 8693 24774
subst 24757 24758 24591 24764 24775
refl 24753
law 24777
subst 24756 24752 24591 24776 24778
+ 24744 1
+ 17 23808
= 24780 24781
spec 21823 6664 21824
spec 24782 24747 24783
subst 24751 24753 24592 24779 24784
* 51 24742
* 17 24742
+ 24786 24787
* 51 24744
* 127 24744
+ 24789 24790
= 24791 1
+ 24742 24787
+ 24744 24790
= 24794 24780
= 24790 1
+ 69 24255
* 127 2454
+ 707 24798
= 24799 1
+ 8701 24255
+ 2459 24798
= 24802 23840
= 24798 1
* 8701 127
spec 11587 127 11588
* 707 142
= 24807 6670
refl 24265
law 24809
subst 24808 69 8701 9180 24810
= 1 24807
spec 11597 127 11598
subst 24812 24265 24255 24813 24810
subst 24804 24265 24805 24811 24814
subst 24804 24805 8693 24806 24815
refl 24801
law 24817
subst 24803 24255 8693 24816 24818
+ 1 24798
= 24799 24820
refl 24797
law 24822
subst 24821 69 8701 9180 24823
subst 24800 24801 24747 24819 24824
* 127 25
+ 707 330
= 24826 24827
spec 22728 5 22729
spec 24828 6664 24829
subst 24796 24797 24747 24825 24830
refl 24793
law 24832
subst 24795 24787 24747 24831 24833
+ 1 24790
= 24791 24835
= 24789 1
+ 549 23929
* 51 2454
+ 5000 24839
= 24840 1
+ 5 23929
+ 17 24839
= 24843 25
spec 56 6664 3047
refl 24842
law 24846
subst 24844 23929 6664 24845 24847
+ 1 24839
= 24840 24849
refl 24838
law 24851
subst 24850 549 5 4985 24852
subst 24841 24842 24742 24848 24853
spec 23291 6664 23297
subst 24837 24838 24742 24854 24855
refl 24788
law 24857
subst 24836 24786 24742 24856 24858
subst 24792 24793 24748 24834 24859
spec 24724 24742 24725
subst 24746 24788 24748 24860 24861
subst 24746 24748 24592 24785 24862
* 16324 4561
* 16326 24429
= 24865 23371
= 24429 1
* 16326 5
* 16369 17
= 24869 1
+ 549 163
+ 5000 161
= 24872 1
+ 5 163
+ 17 161
= 24875 25
refl 24874
law 24877
subst 24876 163 6664 15530 24878
+ 1 161
= 24872 24880
refl 24871
law 24882
subst 24881 549 5 4985 24883
subst 24873 24874 24742 24879 24884
spec 23391 5 23392
subst 24870 24871 24742 24885 24886
= 24429 1707
refl 4561
law 24889
subst 24888 394 16326 22876 24890
subst 24867 24868 24742 24887 24891
refl 24864
law 24893
subst 24866 4561 24742 24892 24894
* 1 24429
= 24580 24896
refl 24574
law 24898
subst 24897 183 16324 16360 24899
subst 24582 24864 24743 24895 24900
subst 24582 24743 24592 24863 24901
subst 24582 24592 24583 24741 24902
subst 24582 24583 18659 24589 24903
subst 24581 24574 18659 24904 24899
* 20180 1
= 24906 24455
= 1 24577
= 24577 1
* 862 394
* 24910 18659
* 869 434
* 24912 20180
* 1 20180
= 24913 24914
spec 11465 394 11466
refl 24911
law 24917
subst 24915 24910 18659 24916 24918
= 1 24913
* 24912 1
* 869 916
= 24921 24922
spec 11492 394 11493
spec 24923 18659 24924
subst 24920 24911 24575 24925 24918
subst 24909 24911 24396 24919 24926
refl 24575
law 24928
subst 24908 24575 24396 24927 24929
refl 24397
law 24931
subst 24907 24396 24575 24930 24932
subst 24579 18659 24574 24905 24933
* 24429 1
* 19214 24935
* 24580 2596
= 24936 24937
* 19260 59
* 913 3681
= 24939 24940
all 24941
* 16965 59
* 1206 70
= 24943 24944
all 24945
all 24946
spec 713 183 3047
spec 24947 862 24948
spec 24942 4561 24949
spec 24938 24438 24950
subst 24573 24576 24397 24934 24951
refl 24459
law 24953
subst 24572 24459 24397 24952 24954
refl 24453
law 24956
subst 24571 24397 24459 24955 24957
subst 24458 24461 24444 24569 24958
+ 24450 1
= 24451 24960
refl 24449
law 24962
subst 24961 24395 24398 3047 24963
subst 24452 24453 24444 24959 24964
+ 24431 1
* 20181 24966
+ 24450 24547
= 24967 24968
* 24419 8
+ 24420 24553
= 24970 24971
all 24972
spec 74 18660 3047
spec 24973 24439 24974
spec 24969 1 24975
subst 24447 24449 24444 24965 24976
mp 24445 24446 24977
intro 24978
mp 24437 24441 24979
intro 24980
mp 24428 3047 24981
intro 24982
gen 24983
mp 24401 24417 24984
intro 24985
dne 24986
mp 24394 3047 24987
intro 24988
gen 24989
mp 24323 24385 24990
intro 24991
dne 24992
mp 24320 3047 24993
intro 24994
gen 24995
mp 316 3047 24996
intro 24997
dne 24998
intro 24999
intro 25000
intro 25001
intro 25002
gen 25003
gen 25004
gen 25005
gen 25006
mp 755 24310 25007
intro 25008
* 2331 69
= 25010 1
* 127 83
* 127 69
* 142 25013
= 25014 1
* 127 8703
* 161 163
= 1 25017
spec 15536 70 15537
refl 709
law 25020
subst 25018 709 25016 25019 25021
= 25014 1245
= 25013 1
* 17 163
= 1 25025
= 25025 1
= 25025 70
refl 8703
law 25029
subst 25028 70 1707 6709 25030
subst 25027 24253 24121 24274 25031
subst 25026 8703 24121 25032 25030
* 17 64
= 24621 1
= 24630 59
refl 2693
law 25037
subst 25036 69 8701 9180 25038
* 1707 5
spec 6723 5 6724
* 70 5
= 24638 1707
refl 25042
law 25044
subst 25043 70 1707 6709 25045
= 1 24638
spec 6735 5 6738
subst 25047 25042 25034 25048 25045
subst 25035 25042 25040 25046 25049
subst 25035 25040 2693 25041 25050
subst 25035 2693 24121 25039 25051
= 25013 330
refl 83
law 25054
subst 25053 59 64 8713 25055
subst 25024 25034 24121 25052 25056
subst 25024 24121 8703 25033 25057
refl 25012
law 25059
subst 25023 83 8703 25058 25060
subst 25015 25016 709 25022 25061
spec 23208 59 23209
subst 25011 25012 709 25062 25063
gen 25064
gen 25065
gen 25066
gen 25067
mp 714 25009 25068
intro 25069
* 17 470
s 25071
= 10697 25072
imp 25073 89
all 25074
imp 25075 89
s 59
* 6 25077
= 25078 700
spec 25074 25077 3047
s 64
* 208 25081
* 1 1
* 1 25083
s 25084
= 25082 25085
* 6 5
s 25087
* 18894 25088
= 25089 1
+ 25083 25084
+ 25083 25091
+ 25083 25092
+ 1 25093
+ 1 25094
+ 1 25095
+ 51 25096
+ 51 25097
* 208 208
* 208 25099
s 25100
* 6 368
s 25102
= 1 25103
= 25103 1
+ 25097 51
+ 365 699
+ 365 25107
+ 365 25108
+ 5 25109
+ 5 25110
+ 5 25111
+ 51 25112
+ 25113 51
= 25114 1
+ 25096 51
+ 51 25116
+ 25112 51
+ 51 25118
= 25119 246
= 25118 1
+ 51 25095
+ 1 25122
spec 23327 25095 23329
+ 25095 51
+ 1 25125
+ 25111 51
+ 5 25127
= 25128 8
= 25127 1
+ 51 25094
+ 1 25131
spec 23327 25094 23329
+ 25094 51
+ 1 25134
+ 25110 51
+ 5 25136
= 25137 8
= 25136 1
+ 51 25093
+ 1 25140
spec 23327 25093 23329
+ 25093 51
+ 1 25143
+ 25109 51
+ 5 25145
= 25146 8
= 25145 1
+ 51 25092
+ 25083 25149
+ 365 246
+ 51 374
= 25151 25152
+ 470 8
+ 5 471
= 25154 25155
all 25156
spec 34 25083 3047
spec 25157 51 25158
spec 25153 25092 25159
+ 25092 51
+ 25083 25161
+ 25108 51
+ 365 25163
= 25164 374
= 25163 1
+ 51 25091
+ 25083 25167
spec 25153 25091 25159
+ 25091 51
+ 25083 25170
+ 25107 51
+ 365 25172
= 25173 374
= 25172 1
+ 51 25084
+ 25083 25176
spec 25153 25084 25159
+ 25084 51
+ 25083 25179
+ 699 51
+ 365 25181
= 25182 374
+ 699 1
+ 1 699
= 25184 25185
spec 15 25084 3047
spec 25186 51 25187
refl 25180
law 25189
subst 25183 25179 25176 25188 25190
+ 25107 1
+ 365 25184
= 25192 25193
+ 470 5
+ 25195 1
= 25196 25154
all 25197
spec 23 25083 3047
spec 25198 25084 25199
spec 25194 51 25200
subst 25175 25180 25177 25191 25201
subst 25175 25177 25167 25178 25202
refl 25171
law 25204
subst 25174 25170 25167 25203 25205
+ 25108 1
+ 365 25192
= 25207 25208
spec 25198 25091 25199
spec 25209 51 25210
subst 25166 25171 25168 25206 25211
subst 25166 25168 25149 25169 25212
refl 25162
law 25214
subst 25165 25161 25149 25213 25215
+ 25109 1
+ 365 25207
= 25217 25218
spec 25198 25092 25199
spec 25219 51 25220
subst 25148 25162 25150 25216 25221
subst 25148 25150 25140 25160 25222
refl 25144
law 25224
subst 25147 25143 25140 25223 25225
+ 25110 1
+ 5 25217
= 25227 25228
spec 22 25093 21865
spec 25229 51 25230
subst 25139 25144 25141 25226 25231
subst 25139 25141 25131 25142 25232
refl 25135
law 25234
subst 25138 25134 25131 25233 25235
+ 25111 1
+ 5 25227
= 25237 25238
spec 22 25094 21865
spec 25239 51 25240
subst 25130 25135 25132 25236 25241
subst 25130 25132 25122 25133 25242
refl 25126
law 25244
subst 25129 25125 25122 25243 25245
+ 25112 1
+ 5 25237
= 25247 25248
spec 22 25095 21865
spec 25249 51 25250
subst 25121 25126 25123 25246 25251
subst 25121 25123 25097 25124 25252
refl 25117
law 25254
subst 25120 25116 25097 25253 25255
+ 25113 1
+ 51 25247
= 25257 25258
spec 23823 25096 23824
spec 25259 51 25260
subst 25115 25117 25098 25256 25261
s 25097
= 1 25114
+ 25097 0
s 25265
+ 25113 0
s 25267
= 25268 208
add0 25097
law 25270
refl 25266
law 25272
subst 25269 25265 25097 25271 25273
addS 25097 0
law 25275
subst 25115 25266 25263 25274 25276
refl 25106
law 25278
subst 25264 25106 25263 25277 25279
= 25103 208
= 25102 1
+ 1 25083
+ 1 25283
+ 51 25284
* 246 25285
+ 5 365
+ 5 25287
+ 51 25288
* 22075 25289
= 25290 1
+ 1 25092
+ 25285 25292
+ 5 25108
+ 25289 25294
= 25295 1
+ 25284 25292
+ 51 25297
+ 25288 25294
+ 51 25299
= 25300 246
= 25299 1
+ 25283 25292
+ 1 25303
+ 25287 25294
+ 5 25305
= 25306 8
= 25305 1
+ 25083 25292
+ 1 25309
+ 365 25294
+ 5 25311
= 25312 8
+ 365 8
+ 5 374
= 25314 25315
spec 25157 1 25158
spec 25316 25092 25317
refl 25310
law 25319
subst 25313 25309 25094 25318 25320
+ 25287 1
= 25322 25315
spec 22 25083 21865
spec 25323 25292 25324
subst 25308 25310 25095 25321 25325
refl 25304
law 25327
subst 25307 25303 25095 25326 25328
+ 25288 1
+ 5 25322
= 25330 25331
spec 22 25283 21865
spec 25332 25292 25333
subst 25302 25304 25096 25329 25334
refl 25298
law 25336
subst 25301 25297 25096 25335 25337
+ 25289 1
+ 51 25330
= 25339 25340
spec 23823 25284 23824
spec 25341 25292 25342
subst 25296 25298 25097 25338 25343
* 51 25285
* 1 25285
+ 25345 25346
* 51 25289
* 5 25289
+ 25348 25349
= 25350 1
+ 25285 25346
+ 25289 25349
= 25353 25339
= 25349 1
* 1 25284
+ 52 25356
* 5 25288
+ 21915 25358
= 25359 1
+ 1 25356
+ 5 25358
= 25362 8
= 25358 1
* 1 25283
+ 25083 25365
* 5 25287
+ 365 25367
= 25368 374
* 5 8
+ 365 59
= 25370 25371
spec 73 1 21967
spec 25372 25083 25373
refl 25366
law 25375
subst 25369 25365 25091 25374 25376
spec 25372 25283 25373
subst 25364 25366 25092 25377 25378
refl 25361
law 25380
subst 25363 25356 25092 25379 25381
+ 1 25358
= 25359 25383
refl 25357
law 25385
subst 25384 52 1 21975 25386
subst 25360 25361 25292 25382 25387
spec 21982 25284 21983
subst 25355 25357 25292 25388 25389
refl 25352
law 25391
subst 25354 25346 25292 25390 25392
+ 1 25349
= 25350 25394
= 25348 1
* 51 25284
+ 350 25397
* 51 25288
+ 350 25399
= 25400 1
+ 51 25397
+ 51 25399
= 25403 246
= 25399 1
* 51 25283
+ 55 25406
* 51 25287
+ 549 25408
= 25409 1
+ 1 25406
+ 5 25408
= 25412 8
= 25408 1
* 51 25083
+ 55 25415
* 51 365
+ 549 25417
= 25418 1
+ 1 25415
+ 5 25417
= 25421 8
spec 56 25083 3047
refl 25420
law 25424
subst 25422 25415 25083 25423 25425
+ 1 25417
= 25418 25427
refl 25416
law 25429
subst 25428 55 1 13345 25430
subst 25419 25420 25283 25426 25431
spec 23295 1 23296
spec 23294 25083 25433
subst 25414 25416 25283 25432 25434
refl 25411
law 25436
subst 25413 25406 25283 25435 25437
+ 1 25408
= 25409 25439
refl 25407
law 25441
subst 25440 55 1 13345 25442
subst 25410 25411 25284 25438 25443
spec 23294 25283 25433
subst 25405 25407 25284 25444 25445
refl 25402
law 25447
subst 25404 25397 25284 25446 25448
+ 1 25399
= 25400 25450
refl 25398
law 25452
subst 25451 350 51 23941 25453
subst 25401 25402 25285 25449 25454
spec 23948 25284 23949
subst 25396 25398 25285 25455 25456
refl 25347
law 25458
subst 25395 25345 25285 25457 25459
subst 25351 25352 25293 25393 25460
spec 22079 1 22080
spec 22078 25285 25462
subst 25291 25347 25293 25461 25463
subst 25291 25293 25097 25344 25464
* 246 25099
* 22075 368
= 25467 22076
= 368 1
* 246 246
* 22075 22075
= 25471 1
+ 246 25283
spec 23822 25283 24372
* 1 246
+ 23946 25475
* 51 22075
* 5 22075
+ 25477 25478
= 25479 1
+ 246 25475
+ 22075 25478
= 25482 23821
= 25478 1
+ 52 25083
+ 21915 365
+ 1 365
= 25486 25487
refl 25485
law 25489
subst 25488 52 1 21975 25490
spec 21982 1 21983
subst 25484 25485 25283 25491 25492
refl 25481
law 25494
subst 25483 25475 25283 25493 25495
+ 1 25478
= 25479 25497
= 25477 1
+ 350 549
= 25500 1
+ 51 55
+ 51 549
= 25503 246
refl 25502
law 25505
subst 25504 55 1 13345 25506
+ 1 549
= 25500 25508
refl 23947
law 25510
subst 25509 350 51 23941 25511
subst 25501 25502 246 25507 25512
spec 23948 1 23949
subst 25499 23947 246 25513 25514
refl 25476
law 25516
subst 25498 23946 246 25515 25517
subst 25480 25481 25473 25496 25518
spec 22078 246 25462
subst 25472 25476 25473 25519 25520
subst 25472 25473 25285 25474 25521
* 246 208
* 22075 6
= 25524 22076
refl 25523
law 25526
subst 25525 208 246 17890 25527
* 1 6
= 368 25529
refl 25099
law 25531
subst 25530 208 246 17890 25532
subst 25469 25523 25470 25528 25533
subst 25469 25470 25285 25522 25534
refl 25466
law 25536
subst 25468 25099 25285 25535 25537
* 1 368
= 25102 25539
refl 25100
law 25541
subst 25540 208 246 17890 25542
subst 25282 25466 25286 25538 25543
subst 25282 25286 25097 25465 25544
refl 25101
law 25546
subst 25281 25100 25097 25545 25547
subst 25105 25263 25106 25280 25548
subst 25105 25106 25098 25262 25549
subst 25104 25101 25098 25550 25547
+ 51 246
+ 51 25283
* 25552 25553
+ 51 22075
+ 51 25287
* 25555 25556
= 25557 1
+ 1 25292
+ 51 25559
+ 25553 25560
+ 5 25294
+ 51 25562
+ 25556 25563
= 25564 1
+ 25283 25560
+ 51 25566
+ 25287 25563
+ 51 25568
= 25569 246
= 25568 1
+ 25083 25560
+ 1 25572
+ 365 25563
+ 5 25574
= 25575 8
= 25574 1
+ 25083 25559
+ 51 25578
+ 365 25562
+ 51 25580
= 25581 246
= 25580 1
spec 25316 25292 25317
subst 25583 25310 25095 25321 25584
refl 25579
law 25586
subst 25582 25578 25095 25585 25587
spec 25153 25559 25159
subst 25577 25579 25122 25588 25589
refl 25573
law 25591
subst 25576 25572 25122 25590 25592
spec 25323 25560 25324
subst 25571 25573 25123 25593 25594
subst 25571 25123 25097 25124 25595
refl 25567
law 25597
subst 25570 25566 25097 25596 25598
+ 25556 1
+ 51 25322
= 25600 25601
spec 23823 25283 23824
spec 25602 25560 25603
subst 25565 25567 25098 25599 25604
* 51 25553
* 246 25553
+ 25606 25607
* 51 25556
* 22075 25556
+ 25609 25610
= 25611 1
+ 25553 25607
+ 25556 25610
= 25614 25600
= 25610 1
+ 1 25091
+ 25553 25617
+ 5 25107
+ 25556 25619
= 25620 1
+ 25283 25617
+ 51 25622
+ 25287 25619
+ 51 25624
= 25625 246
= 25624 1
+ 25083 25617
+ 1 25628
+ 365 25619
+ 5 25630
= 25631 8
spec 25316 25091 25317
refl 25629
law 25634
subst 25632 25628 25292 25633 25635
spec 25323 25617 25324
subst 25627 25629 25559 25636 25637
refl 25623
law 25639
subst 25626 25622 25559 25638 25640
spec 25602 25617 25603
subst 25621 25623 25560 25641 25642
* 1 25553
+ 25606 25644
* 5 25556
+ 25609 25646
= 25647 1
+ 25553 25644
+ 25556 25646
= 25650 25600
= 25646 1
+ 52 25365
+ 21915 25367
= 25654 1
+ 1 25365
+ 5 25367
= 25657 8
refl 25656
law 25659
subst 25658 25365 25091 25374 25660
+ 1 25367
= 25654 25662
refl 25653
law 25664
subst 25663 52 1 21975 25665
subst 25655 25656 25617 25661 25666
spec 21982 25283 21983
subst 25652 25653 25617 25667 25668
refl 25649
law 25670
subst 25651 25644 25617 25669 25671
+ 1 25646
= 25647 25673
= 25609 1
+ 350 25406
+ 350 25408
= 25677 1
+ 51 25406
+ 51 25408
= 25680 246
refl 25679
law 25682
subst 25681 25406 25283 25435 25683
= 25677 25439
refl 25676
law 25686
subst 25685 350 51 23941 25687
subst 25678 25679 25553 25684 25688
spec 23948 25283 23949
subst 25675 25676 25553 25689 25690
refl 25645
law 25692
subst 25674 25606 25553 25691 25693
subst 25648 25649 25618 25672 25694
spec 22078 25553 25462
subst 25616 25645 25618 25695 25696
subst 25616 25618 25560 25643 25697
refl 25613
law 25699
subst 25615 25607 25560 25698 25700
+ 1 25610
= 25611 25702
refl 25608
law 25704
subst 25703 25606 25553 25691 25705
subst 25612 25613 25561 25701 25706
* 25555 1
+ 55 22076
= 25708 25709
spec 22079 246 22080
spec 25710 25553 25711
subst 25558 25608 25561 25707 25712
subst 25558 25561 25098 25605 25713
* 208 1
s 25715
* 25552 25716
* 25555 25088
= 25718 25708
= 25088 1
+ 25283 51
+ 25287 51
= 25722 1
+ 51 25083
+ 1 25724
spec 23327 25083 23329
+ 25083 51
+ 1 25727
+ 365 51
+ 5 25729
= 25730 8
= 374 25487
spec 15 25083 3047
spec 25732 51 25733
refl 25728
law 25735
subst 25731 25727 25724 25734 25736
spec 25323 51 25324
subst 25723 25728 25725 25737 25738
subst 25723 25725 25553 25726 25739
s 25283
= 1 25722
+ 25283 0
s 25743
+ 25287 0
s 25745
= 25746 208
add0 25283
law 25748
refl 25744
law 25750
subst 25747 25743 25283 25749 25751
addS 25283 0
law 25753
subst 25723 25744 25741 25752 25754
refl 25721
law 25756
subst 25742 25721 25741 25755 25757
= 25088 208
= 25087 1
* 246 1
* 22075 5
= 25762 1
+ 55 25083
+ 549 365
= 25765 25487
refl 25764
law 25767
subst 25766 55 1 13345 25768
spec 22078 1 25462
subst 25763 25764 25283 25769 25770
= 25087 64
refl 25715
law 25773
subst 25772 208 246 17890 25774
subst 25760 25761 25283 25771 25775
refl 25716
law 25777
subst 25759 25715 25283 25776 25778
subst 25720 25741 25721 25758 25779
subst 25720 25721 25553 25740 25780
refl 25717
law 25782
subst 25719 25716 25553 25781 25783
* 1 25088
= 25089 25785
s 208
= 18894 1
+ 246 51
+ 22075 51
= 25790 1
+ 51 17862
+ 51 17865
= 25793 246
refl 25792
law 25795
subst 25794 17862 246 17864 25796
spec 23822 51 24372
subst 25791 25792 25552 25797 25798
s 246
= 1 25790
+ 246 0
s 25802
+ 22075 0
s 25804
= 25805 208
add0 246
law 25807
refl 25803
law 25809
subst 25806 25802 246 25808 25810
addS 246 0
law 25812
subst 25791 25803 25800 25811 25813
refl 25789
law 25815
subst 25801 25789 25800 25814 25816
= 18894 208
refl 25787
law 25819
subst 25818 208 246 17890 25820
subst 25788 25800 25789 25817 25821
subst 25788 25789 25552 25799 25822
* 25787 25716
refl 25824
law 25825
subst 25786 25787 25552 25823 25826
subst 25090 25717 25554 25784 25827
subst 25090 25554 25098 25714 25828
subst 25090 25098 25101 25551 25829
subst 25086 208 5 12795 25830
mp 25079 25080 25831
intro 25832
mp 25076 3047 25833
intro 25834
gen 25835
mp 211 12788 25836
intro 25837
dne 25838
intro 25839
gen 25840
mp 706 25070 25841
intro 25842
spec 213 1 3047
mp 207 25844 10961
intro 25845
gen 25846
mp 698 25843 25847
intro 25848
imp 685 89
all 25850
= 20569 17
imp 25852 89
all 25853
imp 25854 89
imp 25855 89
imp 961 25856
imp 25857 89
imp 25858 89
all 25859
imp 25860 89
* 208 5
spec 675 25862 3047
spec 25861 17 25863
imp 969 89
all 25865
imp 25866 89
spec 25865 1 3047
imp 20576 969
* 735 1
+ 25870 5
= 25871 862
imp 25872 89
all 25873
imp 25874 89
imp 25875 89
imp 18394 25876
imp 25877 89
imp 25878 18403
all 25879
= 678 869
imp 25881 89
all 25882
imp 25883 89
imp 25884 89
imp 573 25885
imp 25886 89
= 869 575
imp 25888 89
all 25889
imp 25890 89
imp 25891 89
imp 573 25892
imp 25893 89
imp 25887 25894
all 25895
all 25896
spec 689 127 3047
spec 25897 17 25898
spec 25880 5 25899
spec 25869 1 25900
mp 685 25901 3047
mp 582 25868 25902
intro 25903
mp 25867 3047 25904
intro 25905
gen 25906
mp 25851 25864 25907
intro 25908
dne 25909
gen 25910
gen 25911
gen 25912
mp 696 25849 25913
intro 25914
mp 684 3047 20715
intro 25916
dne 25917
mp 573 3047 25918
mp 682 3047 3047
intro 25920
intro 25921
mp 684 3047 25922
intro 25923
dne 25924
spec 814 1 3047
= 1 20728
subst 25927 678 142 3047 20736
subst 5038 678 575 20737 25928
mp 576 25926 25929
intro 25930
mp 816 3047 25931
intro 25932
gen 25933
mp 681 25925 25934
intro 25935
dne 25936
mp 579 25919 25937
intro 25938
intro 25939
gen 25940
gen 25941
gen 25942
gen 25943
mp 690 25915 25944
intro 25945
= 664 183
imp 25947 89
all 25948
imp 25949 89
imp 25950 89
imp 662 25951
imp 25952 89
imp 25953 89
all 25954
imp 25955 89
imp 674 25956
all 25957
= 12796 0
imp 25959 89
all 25960
imp 25961 89
imp 25962 89
imp 4730 25963
imp 25964 89
imp 25965 89
all 25966
imp 25967 89
ind 674
+ 58 0
= 25970 0
imp 25971 89
all 25972
imp 25973 89
imp 25974 89
imp 623 25975
imp 25976 89
spec 25966 0 3047
mp 623 3047 24325
* 208 0
+ 25980 0
= 25981 0
spec 25972 0 3047
* 6 0
+ 25984 0
= 25985 1
mul0 208
law 25987
add0 25980
law 25989
subst 25986 25980 0 25988 25990
mp 25982 25983 25991
intro 25992
mp 25974 25979 25993
intro 25994
mp 25977 25978 25995
intro 25996
mp 25968 25969 25997
+ 916 5
= 25999 394
imp 26000 89
all 26001
imp 26002 89
imp 26003 89
imp 9771 26004
imp 26005 89
imp 26006 89
all 26007
imp 26008 89
mp 668 3047 3047
intro 26010
intro 26011
mp 670 3047 26012
intro 26013
dne 26014
+ 20767 5
= 26016 434
imp 26017 89
all 26018
imp 26019 89
imp 26020 89
imp 12822 26021
imp 26022 89
imp 26023 89
all 26024
imp 26025 89
= 6 394
imp 26027 89
= 18604 434
imp 26029 89
all 26030
imp 26031 89
+ 916 183
= 26033 394
imp 26034 89
all 26035
imp 26036 89
imp 26037 89
imp 26032 26038
imp 26039 89
spec 26024 6 3047
imp 24351 89
= 400 5
imp 26043 89
all 26044
imp 26045 89
imp 26042 26046
imp 3056 26047
spec 225 6 3047
spec 26048 394 26049
mp 19925 26050 3047
mp 26028 26051 3047
mp 26032 3047 26052
+ 663 6
= 26054 183
spec 26035 1 3047
+ 913 183
= 26057 1
s 664
s 20758
= 26060 208
refl 26059
law 26062
subst 26061 664 17 3047 26063
addS 663 5
law 26065
subst 26058 26059 183 26064 26066
mp 26055 26056 26067
intro 26068
mp 26037 26053 26069
intro 26070
mp 26040 26041 26071
intro 26072
mp 26026 3047 26073
intro 26074
+ 916 0
= 26076 394
imp 26077 89
all 26078
imp 26079 89
imp 26080 89
imp 10623 26081
imp 26082 89
spec 26024 0 3047
spec 623 127 3047
mp 10623 3047 26085
* 394 208
+ 26087 0
= 26088 183
spec 26078 208 3047
+ 21181 0
= 26091 1
+ 663 394
= 21026 1
+ 64 1
+ 64 183
= 26095 26096
= 1 434
= 1 183
refl 6
law 26100
subst 26099 6 394 3047 26101
refl 394
law 26103
subst 26098 394 6 26102 26104
+ 58 6
refl 26106
law 26107
subst 26097 6 394 26105 26108
subst 26094 26054 183 26067 26109
mulS 394 1
law 26111
add0 26087
law 26113
subst 26092 26087 26093 26112 26114
subst 26092 26093 183 26110 26115
mp 26089 26090 26116
intro 26117
mp 26080 26086 26118
intro 26119
mp 26083 26084 26120
intro 26121
mp 26026 3047 26122
intro 26123
mp 26028 26075 26124
intro 26125
dne 26126
mp 26026 3047 26127
intro 26128
gen 26129
mp 667 26015 26130
intro 26131
dne 26132
intro 26133
mp 670 3047 20917
intro 26135
dne 26136
mp 662 26134 26137
mp 26009 3047 26138
intro 26139
gen 26140
mp 673 3047 26141
intro 26142
dne 26143
intro 26144
gen 26145
mp 25958 25998 26146
gen 26147
mp 676 25946 26148
intro 26149
= 8 394
imp 26151 89
all 26152
imp 26153 89
imp 26154 278
imp 250 26155
all 26156
imp 26157 648
imp 26158 89
imp 26159 89
imp 250 26160
imp 26161 89
imp 26162 89
all 26163
imp 26164 89
imp 656 26165
all 26166
imp 2094 278
imp 250 26168
all 26169
imp 26170 215
imp 26171 89
imp 26172 89
imp 250 26173
imp 26174 89
imp 26175 89
all 26176
imp 26177 89
ind 656
= 59 183
imp 26180 89
all 26181
imp 26182 89
imp 2094 26183
imp 250 26184
all 26185
imp 117 89
imp 26186 26187
imp 26188 89
imp 26189 89
imp 623 26190
imp 26191 89
spec 26176 208 3047
= 246 0
imp 26194 89
all 26195
imp 26196 89
spec 196 0 3047
spec 3124 0 4850
mp 250 26199 3047
mp 2094 26200 3047
mp 26197 26198 26201
intro 26202
dne 26203
intro 26204
intro 26205
gen 26206
mp 26186 3047 26207
mp 117 26208 20551
intro 26209
mp 26189 25979 26210
intro 26211
mp 26192 26193 26212
intro 26213
mp 26178 26179 26214
= 8 434
imp 26216 89
all 26217
imp 26218 89
imp 26219 278
imp 250 26220
all 26221
imp 980 89
imp 26222 26223
imp 26224 89
imp 26225 89
imp 250 26226
imp 26227 89
imp 26228 89
all 26229
imp 26230 89
* 5 183
= 246 26232
imp 26233 89
all 26234
imp 26235 89
* 17 394
= 59 26237
imp 26238 89
all 26239
imp 26240 89
imp 26154 26241
imp 250 26242
all 26243
= 128 26232
imp 26245 89
all 26246
imp 26247 89
imp 26248 89
imp 26244 26249
imp 26250 89
imp 26251 89
imp 26236 26252
imp 26253 89
spec 26229 25529 3047
spec 631 1 3047
spec 630 6 26256
mp 250 26257 3047
spec 623 5 3047
mp 3116 26258 26259
mp 26236 3047 26260
imp 26099 89
spec 9191 183 9193
imp 722 510
imp 250 26264
spec 26265 1 3047
mp 250 26266 3047
spec 266 17 9772
spec 224 183 23656
mp 26154 26269 3047
mp 26262 26270 3047
mp 662 26268 26271
mp 644 26267 26272
mp 278 26263 26273
mp 26241 3047 26274
intro 26275
= 64 26232
spec 26239 5 3047
= 1707 26237
subst 281 1 183 3047 3142
* 1 394
= 663 26281
spec 66 183 3047
spec 26282 5 26283
subst 26279 183 1 26280 26284
mp 26277 26278 26285
intro 26286
mp 26241 3047 26287
intro 26288
mp 26262 26276 26289
intro 26290
dne 26291
intro 26292
intro 26293
gen 26294
mp 26244 3047 26295
= 8 26232
imp 26297 89
all 26298
imp 26299 89
spec 19723 1 19724
spec 21405 25529 26301
mp 136 26302 3047
spec 256 1 3047
spec 255 6 26304
mp 3116 26305 26259
mp 26300 26303 26306
mp 26248 26296 26307
intro 26308
mp 26251 26261 26309
intro 26310
mp 26254 26255 26311
intro 26312
intro 26313
mp 136 3047 3047
intro 26315
intro 26316
mp 649 3047 26317
intro 26318
dne 26319
mp 136 26314 26320
intro 26321
mp 647 3047 3047
intro 26323
intro 26324
mp 649 3047 26325
intro 26326
dne 26327
mp 647 26322 26328
intro 26329
mp 650 3047 3047
intro 26331
intro 26332
mp 652 3047 26333
intro 26334
dne 26335
mp 650 26330 26336
intro 26337
mp 652 3047 19891
intro 26339
dne 26340
mp 250 26338 26341
intro 26342
mp 653 26343 3047
mp 26231 3047 26344
intro 26345
gen 26346
mp 655 3047 26347
intro 26348
dne 26349
intro 26350
gen 26351
mp 26167 26215 26352
gen 26353
mp 658 26150 26354
intro 26355
= 1245 707
imp 26357 89
all 26358
imp 26359 89
* 127 64
= 26361 69
spec 26358 64 3047
* 142 8701
= 26364 1
* 330 5
* 2237 17
= 26367 1707
refl 26366
law 26369
subst 26368 330 17 3047 26370
= 1 26367
spec 6695 5 6701
subst 26372 26366 26361 26373 26370
subst 26365 26366 69 26371 26374
mp 26362 26363 26375
intro 26376
mp 26360 3047 26377
intro 26378
gen 26379
mp 333 3047 26380
intro 26381
dne 26382
intro 26383
gen 26384
gen 26385
gen 26386
mp 640 26356 26387
intro 26388
+ 350 1
= 26390 69
imp 26391 89
all 26392
imp 26393 89
= 26390 5
imp 26395 89
all 26396
imp 26397 89
imp 26398 250
imp 354 26399
spec 3125 350 3126
spec 26400 59 26401
= 51 350
= 51 1
imp 26404 250
spec 125 51 3047
spec 26405 350 26406
= 1 350
refl 350
law 26409
subst 26408 350 51 23941 26410
mp 26403 26407 26411
mp 354 26402 26412
= 26390 163
imp 26414 89
all 26415
imp 26416 89
imp 250 26417
imp 843 26418
= 21457 2237
imp 26420 89
all 26421
imp 26422 89
imp 123 26423
imp 718 26424
all 26425
spec 21472 5 21473
spec 26426 51 26427
spec 26419 1 26428
mp 443 26429 3047
mp 250 26430 3047
mp 26394 26413 26431
intro 26432
intro 26433
gen 26434
gen 26435
mp 632 26389 26436
intro 26437
gen 10983
mp 624 26438 26439
intro 26440
= 51 556
imp 26442 89
all 26443
imp 26444 89
imp 26445 89
imp 554 26446
imp 26447 89
= 51 575
imp 26449 89
all 26450
imp 26451 89
imp 26452 89
imp 573 26453
imp 26454 89
s 6678
+ 26456 1
= 26457 589
imp 26458 89
all 26459
imp 26460 89
+ 594 6678
= 51 26462
imp 26463 89
all 26464
imp 26465 89
imp 26466 89
imp 26461 26467
imp 26468 89
imp 26455 26469
imp 567 26470
all 26471
all 26472
imp 26448 89
imp 26473 26474
imp 26475 89
imp 26476 89
imp 26448 26477
imp 26478 89
imp 26479 89
all 26480
imp 26481 89
spec 616 51 3047
s 350
= 270 26484
imp 26485 89
all 26486
imp 26487 89
* 1 26484
+ 26489 51
= 51 26490
imp 26491 89
all 26492
imp 26493 89
imp 26494 89
imp 26488 26495
imp 26496 89
* 183 51
s 26498
= 7 26499
imp 26500 89
all 26501
imp 26502 89
* 1 26499
+ 26504 5
= 51 26505
imp 26506 89
all 26507
imp 26508 89
imp 26509 89
imp 26503 26510
imp 26511 89
s 6664
+ 26513 1
* 587 51
s 26515
= 26514 26516
imp 26517 89
all 26518
imp 26519 89
* 1 26516
+ 26521 6664
= 51 26522
imp 26523 89
all 26524
imp 26525 89
imp 26526 89
imp 26520 26527
imp 26528 89
imp 26512 26529
imp 567 26530
all 26531
all 26532
imp 26497 89
imp 26533 26534
imp 26535 89
imp 26536 89
imp 26497 26537
imp 26538 89
spec 26480 51 3047
+ 269 0
= 26541 26484
spec 26486 0 3047
= 26541 1
+ 51 51
= 1 26484
= 26484 1
= 1 26545
= 26545 1
+ 51 0
s 26550
= 26551 208
add0 51
law 26553
refl 26551
law 26555
subst 26552 26550 51 26554 26556
addS 51 0
law 26558
subst 26549 26551 269 26557 26559
refl 26545
law 26561
subst 26548 26545 269 26560 26562
= 26484 208
refl 26484
law 26565
subst 26564 350 51 23941 26566
subst 26547 269 26545 26563 26567
subst 26546 26484 26545 26568 26566
+ 26545 0
add0 26545
law 26571
= 26541 17868
refl 26541
law 26574
subst 26573 269 26545 26563 26575
subst 26544 26570 26545 26572 26576
subst 26544 26545 26484 26569 26577
mp 26542 26543 26578
intro 26579
mp 26488 3047 26580
* 0 26484
+ 26582 51
= 51 26583
spec 26492 0 3047
= 1 26583
= 26583 1
+ 0 51
spec 3 51 3047
= 26583 17862
= 26582 1
* 0 26545
spec 49 26545 3047
= 26582 48
refl 26582
law 26595
subst 26594 26484 26545 26568 26596
subst 26591 26592 0 26593 26597
refl 26583
law 26599
subst 26590 26582 0 26598 26600
subst 26587 26588 51 26589 26601
subst 26586 26583 51 26602 26600
mp 26584 26585 26603
intro 26604
mp 26494 26581 26605
intro 26606
mp 26497 3047 26607
mp 26533 3047 19971
mp 26497 26609 26607
intro 26610
mp 26536 26608 26611
intro 26612
mp 26539 26540 26613
intro 26614
mp 26482 26483 26615
intro 26616
gen 26617
mp 619 26441 26618
intro 26619
imp 317 547
all 26621
all 26622
imp 4730 547
spec 26622 208 3047
spec 26624 1 26625
mp 4726 26626 4734
gen 26627
intro 26628
all 26624
imp 26622 26630
all 26631
imp 4744 547
all 26633
ind 26622
mp 26634 26635 4762
spec 328 1 3047
imp 26404 89
imp 26638 274
imp 250 26639
spec 225 51 3047
spec 26640 1 26641
mp 250 26642 10900
refl 51
law 26644
subst 279 51 1 3047 26645
mp 279 3047 26646
intro 26647
mp 26638 26643 26648
mp 274 26637 26649
mp 288 26650 3047
imp 4767 89
imp 773 547
spec 26653 1 3047
mp 317 26654 3047
imp 274 26638
spec 204 51 3047
spec 26656 1 26657
mp 274 26658 3047
subst 281 1 51 3047 3142
mp 26404 26659 26660
intro 26661
mp 280 26655 26662
imp 287 13902
imp 26664 89
imp 26665 89
all 26666
imp 26667 89
spec 26666 1 3047
imp 338 261
imp 9186 26670
spec 341 5 4355
spec 26671 17 26672
mp 278 26673 3047
mp 9186 26674 3047
mp 510 6801 26675
intro 26676
mp 4765 26669 26677
intro 26678
intro 26679
mp 542 3047 12658
intro 26681
dne 26682
mp 278 26680 26683
intro 26684
mp 542 3047 6803
intro 26686
dne 26687
mp 287 26685 26688
intro 26689
mp 543 26690 3047
mp 26668 3047 26691
intro 26692
gen 26693
mp 545 26663 26694
intro 26695
dne 26696
intro 26697
mp 317 3047 3047
intro 26699
intro 26700
mp 319 3047 26701
intro 26702
dne 26703
mp 317 26698 26704
intro 26705
mp 274 3047 3047
intro 26707
intro 26708
mp 319 3047 26709
intro 26710
dne 26711
mp 274 26706 26712
intro 26713
mp 320 3047 3047
intro 26715
intro 26716
mp 322 3047 26717
intro 26718
dne 26719
mp 320 26714 26720
intro 26721
mp 322 3047 12658
intro 26723
dne 26724
mp 278 26722 26725
intro 26726
mp 323 26727 3047
mp 26652 3047 26728
intro 26729
gen 26730
mp 325 26651 26731
intro 26732
dne 26733
mp 546 3047 26734
intro 26735
imp 92 89
imp 287 26737
imp 26738 89
spec 544 1 3047
mp 92 6801 12888
intro 26741
mp 26739 26740 26742
intro 26743
mp 546 3047 26744
intro 26745
mp 288 26736 26746
intro 26747
dne 26748
mp 546 3047 26749
intro 26750
* 269 1
= 26752 5
imp 26753 89
all 26754
imp 26755 89
imp 26756 89
imp 541 26757
imp 26758 89
spec 544 269 3047
mp 541 3047 3047
spec 102 269 3047
subst 26756 0 1 3143 26762
mp 26756 26761 26763
intro 26764
mp 26759 26760 26765
intro 26766
mp 546 3047 26767
intro 26768
mp 207 26751 26769
intro 26770
dne 26771
intro 26772
intro 26773
imp 2299 547
spec 26775 1 3047
mp 773 26776 6848
intro 26777
gen 26778
mp 26622 26774 26779
intro 26780
gen 26781
intro 26782
gen 26783
mp 26632 26636 26784
mp 26623 26629 26785
mp 548 26620 26786
intro 26787
= 8 51
imp 26789 89
all 26790
imp 26791 89
imp 534 89
imp 26792 26793
imp 274 26794
all 26795
s 269
+ 26797 1
* 269 269
= 26798 26799
imp 26800 89
all 26801
imp 26802 89
= 26798 368
imp 26804 89
all 26805
imp 26806 89
imp 219 26793
imp 274 26808
all 26809
imp 26810 541
imp 26807 26811
imp 530 26812
spec 525 269 3047
spec 26813 51 26814
= 26541 269
spec 528 0 3047
refl 269
law 26818
subst 535 269 26545 26563 26819
subst 26544 26545 269 26820 26577
mp 26816 26817 26821
intro 26822
mp 530 26815 26823
+ 26797 51
= 26825 26799
spec 26801 51 3047
= 26825 1
+ 51 26545
+ 51 26829
= 1 26799
= 26799 1
* 26545 26545
= 26833 1
+ 26545 26545
+ 26545 1
= 26836 25552
spec 23823 51 23824
spec 26837 26545 26838
* 51 26545
+ 26840 26840
= 26841 1
+ 26545 26840
= 26843 26836
= 26840 1
+ 350 350
= 26846 1
+ 51 350
= 26848 246
refl 26848
law 26850
subst 26849 350 51 23941 26851
+ 1 350
= 26846 26853
refl 26846
law 26855
subst 26854 350 51 23941 26856
subst 26847 26848 26545 26852 26857
spec 23948 51 23949
subst 26845 26846 26545 26858 26859
refl 26843
law 26861
subst 26844 26840 26545 26860 26862
+ 1 26840
= 26841 26864
refl 26841
law 26866
subst 26865 26840 26545 26860 26867
subst 26842 26843 26835 26863 26868
* 26545 1
+ 55 55
= 26870 26871
spec 22079 51 22080
spec 26872 26545 26873
subst 26834 26841 26835 26869 26874
subst 26834 26835 26830 26839 26875
* 26545 269
= 26877 26870
refl 26877
law 26879
subst 26878 269 26545 26563 26880
* 1 269
= 26799 26882
refl 26799
law 26884
subst 26883 269 26545 26563 26885
subst 26832 26877 26833 26881 26886
subst 26832 26833 26830 26876 26887
subst 26831 26799 26830 26888 26885
+ 26829 51
= 26890 1
+ 26545 51
+ 51 26892
= 26893 246
spec 26837 51 26838
refl 26893
law 26896
subst 26894 26892 26829 26895 26897
+ 26829 1
+ 51 26836
= 26899 26900
spec 23823 26545 23824
spec 26901 51 26902
subst 26891 26893 26830 26898 26903
= 26825 17862
= 26797 1
s 26545
= 1 26892
= 26892 1
s 26570
= 26910 208
refl 26910
law 26912
subst 26911 26570 26545 26572 26913
addS 26545 0
law 26915
subst 26909 26910 26907 26914 26916
refl 26892
law 26918
subst 26908 26892 26907 26917 26919
= 26797 208
refl 26797
law 26922
subst 26921 269 26545 26563 26923
subst 26906 26907 26892 26920 26924
subst 26906 26892 26829 26895 26925
refl 26825
law 26927
subst 26905 26797 26829 26926 26928
subst 26828 26890 26830 26904 26929
subst 26828 26830 26799 26889 26930
mp 26826 26827 26931
intro 26932
mp 26803 26824 26933
spec 8369 1 8370
spec 8368 51 26935
mp 274 26936 3047
mp 26792 26937 3047
mp 8359 8360 26938
intro 26939
intro 26940
intro 26941
gen 26942
mp 26796 26934 26943
mp 541 26788 26944
intro 26945
= 374 142
imp 26947 89
all 26948
imp 26949 89
= 435 368
imp 26951 89
all 26952
imp 26953 89
imp 26954 89
imp 26950 26955
imp 26956 89
imp 26957 123
all 26958
imp 26959 511
imp 274 26960
all 26961
imp 26962 89
imp 428 26963
imp 26964 89
imp 521 26965
imp 26965 521
imp 26967 89
imp 26966 26968
spec 505 5 3047
mp 26967 3047 3047
intro 26971
intro 26972
mp 26969 26970 26973
intro 26974
dne 26975
mp 428 3047 3047
imp 644 13902
imp 274 26978
spec 26979 1 3047
mp 274 26980 3047
imp 3056 89
imp 26982 644
spec 363 5 3047
spec 26983 1 26984
imp 26957 89
all 26986
spec 416 17 3047
= 435 142
imp 26989 89
all 26990
imp 26991 89
spec 196 127 3047
* 394 394
+ 26994 1
= 26995 142
imp 26996 89
all 26997
imp 26998 89
= 435 26994
imp 27000 89
all 27001
imp 27002 89
* 434 434
= 3508 27004
imp 27005 89
all 27006
imp 27007 89
+ 27004 1
= 27009 5
imp 27010 89
all 27011
imp 27012 89
imp 27013 10857
imp 27008 27014
= 3521 17
imp 27016 89
all 27017
imp 27018 89
imp 123 3525
imp 27019 27020
all 27021
* 183 183
spec 140 394 3047
spec 27022 27023 27024
spec 27015 127 27025
mp 27003 27026 3047
= 26995 365
imp 27028 89
all 27029
imp 27030 89
= 27009 470
imp 27032 89
all 27033
imp 27034 89
= 471 5
imp 27036 89
all 27037
imp 27038 89
imp 27039 27013
imp 27035 27040
* 908 908
+ 27042 1
= 27043 17
imp 27044 89
all 27045
imp 27046 89
= 27043 5
imp 27048 89
all 27049
imp 27050 89
imp 123 27051
imp 27047 27052
all 27053
spec 140 27023 3047
spec 27054 25083 27055
spec 27041 127 27056
= 27009 69
imp 27058 89
all 27059
imp 27060 89
imp 3066 27061
imp 3062 27062
= 3508 127
imp 27064 89
all 27065
imp 27066 89
= 21067 163
imp 27068 89
all 27069
imp 27070 89
imp 123 27071
imp 27067 27072
all 27073
= 3521 127
imp 27075 89
all 27076
imp 27077 89
= 21136 163
imp 27079 89
all 27080
imp 27081 89
imp 123 27082
imp 27078 27083
all 27084
all 27085
spec 172 183 3047
spec 27086 1 27087
spec 27074 183 27088
spec 27063 1 27089
imp 136 3066
imp 439 27091
= 3508 17
imp 27093 89
all 27094
imp 27095 89
imp 123 10857
imp 27096 27097
all 27098
spec 140 183 3047
spec 27099 5 27100
spec 27092 1 27101
mp 3052 27102 3047
= 374 583
imp 27104 89
all 27105
imp 27106 89
= 3508 368
imp 27108 89
all 27109
imp 27110 89
imp 27111 89
imp 27107 27112
imp 27113 89
imp 27114 136
spec 27115 1 3047
mp 26957 27116 3047
mp 123 27103 27117
mp 3056 27090 27118
mp 3056 27119 27118
mp 27031 27057 27120
mp 26950 3047 3047
intro 27122
intro 27123
mp 26956 3047 27124
intro 27125
dne 27126
mp 26950 27121 27127
mp 26999 27027 27128
mp 26992 26993 27129
mp 89 3047 27130
intro 27131
gen 27132
mp 26987 26988 27133
intro 27134
dne 27135
intro 27136
mp 361 26985 27137
mp 219 26981 27138
mp 510 27139 3047
intro 27140
intro 27141
intro 27142
gen 27143
mp 26962 26977 27144
intro 27145
mp 26965 26976 27146
intro 27147
intro 27148
intro 27149
gen 27150
gen 27151
mp 526 26946 27152
intro 27153
mp 286 3047 26709
intro 27155
dne 27156
mp 274 3047 27157
imp 487 89
all 27159
spec 416 5 3047
imp 3056 288
imp 1317 27162
imp 338 27163
spec 432 5 3047
spec 27164 17 27165
mp 9186 27166 3047
mp 428 27167 3047
imp 201 3056
imp 10681 27169
spec 3069 208 3070
spec 27170 17 27171
spec 21395 1 21396
imp 26957 136
spec 27174 1 3047
mp 487 27175 3047
mp 123 27173 27176
mp 188 27172 27177
imp 26957 2299
spec 468 17 3047
mp 1317 27180 5029
spec 27179 1 27181
mp 487 27182 3047
mp 773 27178 27183
mp 1084 27168 27184
mp 1999 27185 3047
mp 89 3047 27186
intro 27187
gen 27188
mp 27160 27161 27189
intro 27190
dne 27191
intro 27192
intro 27193
intro 27194
gen 27195
mp 497 27158 27196
intro 27197
intro 27198
mp 501 3047 27199
mp 274 26637 3047
mp 288 27201 3047
imp 27114 123
all 27203
imp 27204 13902
imp 274 27205
spec 27206 1 3047
spec 312 1 3047
spec 311 17 27208
spec 508 5 3047
= 8701 1
subst 16056 59 64 8713 16065
subst 27211 59 17 3047 27212
mp 6125 27210 27213
intro 27214
mp 510 27209 27215
spec 6085 17 6086
mp 6083 27217 6088
mp 1317 27218 3047
mp 843 10977 27219
mp 9788 27220 10992
intro 27221
mp 1244 27216 27222
mp 206 27223 10897
intro 27224
mp 3109 10896 27225
mp 250 26642 27226
imp 3056 2347
spec 204 5 3047
spec 27228 17 27229
mp 1084 27230 3047
subst 9710 51 1 26660 16062
subst 16056 59 5 27232 16065
subst 2346 59 17 3047 27233
mp 2383 27231 27234
intro 27235
mp 279 27236 26646
intro 27237
mp 26638 27227 27238
mp 274 27207 27239
= 471 142
imp 27241 89
all 27242
imp 27243 89
+ 22518 1
= 27245 583
imp 27246 89
all 27247
imp 27248 89
imp 27249 27115
= 471 862
imp 27251 89
all 27252
imp 27253 89
= 374 862
imp 27255 89
all 27256
imp 27257 89
= 3521 368
imp 27259 89
all 27260
imp 27261 89
imp 27262 89
imp 27258 27263
imp 27264 89
imp 27265 123
imp 27254 27266
all 27267
spec 491 127 3047
spec 27268 5 27269
spec 27250 1 27270
all 2302
imp 27272 89
= 471 707
imp 27274 89
all 27275
imp 27276 89
= 27245 2331
imp 27278 89
all 27279
imp 27280 89
= 10314 5
imp 27282 89
all 27283
imp 27284 89
= 27245 5
imp 27286 89
all 27287
imp 27288 89
imp 27285 27289
imp 27281 27290
+ 22539 1
= 27292 17
imp 27293 89
all 27294
imp 27295 89
= 27292 5
imp 27297 89
all 27298
imp 27299 89
imp 123 27300
imp 27296 27301
all 27302
spec 140 365 3047
spec 27303 69 27304
spec 27291 127 27305
= 27245 2237
imp 27307 89
all 27308
imp 27309 89
imp 136 27310
imp 3227 27311
= 143 583
imp 27313 89
all 27314
imp 27315 89
= 162 2205
imp 27317 89
all 27318
imp 27319 89
imp 123 27320
imp 27316 27321
all 27322
= 10218 163
imp 27324 89
all 27325
imp 27326 89
imp 123 27327
imp 10665 27328
all 27329
all 27330
spec 172 5 3047
spec 27331 17 27332
spec 27323 5 27333
spec 27312 5 27334
imp 132 89
imp 26223 722
spec 221 17 3047
spec 27337 5 27338
mp 27336 27339 3047
mp 733 27335 27340
mp 4989 27341 5060
mp 27277 27306 27342
= 69 127
imp 5039 27285
spec 125 69 3047
spec 27345 127 27346
mp 27344 27347 3047
mp 27273 27343 27348
mp 27244 27271 27349
mp 26957 27350 3047
intro 27351
gen 27352
mp 26959 27240 27353
mp 510 27354 27215
mp 89 3047 27355
intro 27356
all 27174
spec 27206 5 3047
mp 428 27359 3047
= 27245 142
imp 27361 89
all 27362
imp 27363 89
= 27292 583
imp 27365 89
all 27366
imp 27367 89
imp 27114 980
imp 27368 27369
spec 27268 17 27269
spec 27370 1 27371
= 27245 707
imp 27373 89
all 27374
imp 27375 89
= 27292 2331
imp 27377 89
all 27378
imp 27379 89
imp 27285 27300
imp 27380 27381
+ 22610 1
= 27383 17
imp 27384 89
all 27385
imp 27386 89
= 27383 5
imp 27388 89
all 27389
imp 27390 89
imp 123 27391
imp 27387 27392
all 27393
spec 140 470 3047
spec 27394 69 27395
spec 27382 127 27396
= 27292 2237
imp 27398 89
all 27399
imp 27400 89
imp 980 27401
imp 21450 27402
= 10218 2205
imp 27404 89
all 27405
imp 27406 89
imp 123 27407
imp 12506 27408
all 27409
= 1786 127
imp 27411 89
all 27412
imp 27413 89
= 12449 163
imp 27415 89
all 27416
imp 27417 89
imp 123 27418
imp 27414 27419
all 27420
all 27421
spec 172 17 3047
spec 27422 17 27423
spec 27410 17 27424
spec 27403 5 27425
mp 9657 27426 23537
mp 132 27427 3047
mp 27376 27397 27428
mp 27273 27429 27348
mp 27364 27372 27430
mp 26957 27431 3047
intro 27432
gen 27433
mp 27358 27360 27434
mp 9186 27435 3047
mp 89 3047 27436
intro 27437
mp 215 27357 27438
intro 27439
dne 27440
mp 89 3047 27441
intro 27442
gen 27443
mp 277 3047 27444
intro 27445
dne 27446
intro 27447
mp 317 27448 26704
intro 27449
mp 274 27450 26712
intro 27451
mp 320 27452 26720
intro 27453
mp 278 27454 26725
intro 27455
mp 323 27456 3047
mp 89 3047 27457
intro 27458
gen 27459
mp 325 27202 27460
intro 27461
dne 27462
intro 27463
dne 27464
intro 27465
mp 497 3047 3047
intro 27467
intro 27468
mp 499 3047 27469
intro 27470
dne 27471
mp 497 27466 27472
intro 27473
mp 499 3047 26709
intro 27475
dne 27476
mp 274 27474 27477
intro 27478
mp 500 27479 3047
intro 27480
mp 502 27200 27481
intro 27482
gen 27483
mp 506 27154 27484
intro 27485
= 480 127
imp 27487 89
all 27488
imp 27489 89
spec 196 17 3047
+ 368 1
= 27492 127
imp 27493 89
all 27494
imp 27495 89
= 435 27023
imp 27497 89
all 27498
imp 27499 89
+ 27023 1
= 27501 5
imp 27502 89
all 27503
imp 27504 89
imp 27505 3066
imp 27500 27506
spec 27099 25099 27100
spec 27507 17 27508
mp 484 3047 3047
intro 27510
intro 27511
mp 486 3047 27512
intro 27513
dne 27514
mp 484 27509 27515
= 27492 470
imp 27517 89
all 27518
imp 27519 89
= 27501 22518
imp 27521 89
all 27522
imp 27523 89
imp 27289 27505
imp 27524 27525
= 26995 17
imp 27527 89
all 27528
imp 27529 89
= 26995 5
imp 27531 89
all 27532
imp 27533 89
imp 123 27534
imp 27530 27535
all 27536
spec 140 25099 3047
spec 27537 365 27538
spec 27526 17 27539
= 27501 163
imp 27541 89
all 27542
imp 27543 89
imp 201 27544
imp 1084 27545
+ 24584 1
= 27547 2237
imp 27548 89
all 27549
imp 27550 89
imp 123 27551
imp 19392 27552
all 27553
+ 24429 1
= 27555 163
imp 27556 89
all 27557
imp 27558 89
imp 123 27559
imp 439 27560
all 27561
all 27562
spec 172 208 3047
spec 27563 5 27564
spec 27554 208 27565
spec 27546 5 27566
mp 317 27567 3047
mp 317 27568 3047
mp 27520 27540 27569
mp 475 27570 3047
mp 27496 27516 27571
mp 27490 27491 27572
intro 27573
mp 318 3155 27574
intro 27575
intro 27576
gen 27577
gen 27578
gen 27579
mp 492 27486 27580
intro 27581
imp 487 773
imp 1317 27583
spec 465 5 3047
spec 27584 1 27585
mp 428 27586 3047
mp 393 27587 3047
intro 27588
gen 27589
intro 27590
gen 27591
mp 469 27582 27592
intro 27593
imp 648 773
spec 359 5 3047
spec 27595 1 27596
= 471 17
imp 27598 89
all 27599
imp 27600 89
= 184 470
imp 27602 89
all 27603
imp 27604 89
= 480 22518
imp 27606 89
all 27607
imp 27608 89
imp 27289 3056
imp 27609 27610
spec 3069 365 3070
spec 27611 5 27612
spec 461 5 3047
mp 428 27614 3047
mp 27605 27613 27615
= 471 365
imp 27617 89
all 27618
imp 27619 89
= 27245 470
imp 27621 89
all 27622
imp 27623 89
imp 27039 27289
imp 27624 27625
spec 27303 25083 27304
spec 27626 5 27627
= 27245 69
imp 27629 89
all 27630
imp 27631 89
imp 136 27632
imp 132 27633
spec 27331 1 27332
spec 170 5 27635
spec 27634 1 27636
mp 123 27637 3047
mp 123 27638 3047
mp 27620 27628 27639
mp 386 3047 3047
intro 27641
intro 27642
mp 392 3047 27643
intro 27644
dne 27645
mp 386 27640 27646
mp 27601 27616 27647
mp 3046 3048 27648
intro 27649
mp 215 27597 27650
intro 27651
intro 27652
gen 27653
gen 27654
mp 466 27594 27655
intro 27656
= 17833 365
imp 27658 89
all 27659
imp 27660 89
spec 17851 25083 17853
mp 17841 27662 17892
= 5002 470
imp 27664 89
all 27665
imp 27666 89
imp 27039 17849
imp 27667 27668
spec 17922 25083 17923
spec 27669 25083 27670
= 5002 69
imp 27672 89
all 27673
imp 27674 89
imp 123 27675
imp 443 27676
imp 428 27677
spec 5019 1 5020
spec 5018 1 27679
spec 27678 1 27680
mp 274 27681 3047
spec 6085 1 6086
mp 6083 27683 6088
mp 274 27684 3047
mp 250 27682 27685
mp 107 27686 17955
mp 27661 27671 27687
= 25083 25083
= 365 1
imp 27690 27039
spec 125 25083 3047
spec 27691 25083 27692
refl 25083
law 27694
mp 27689 27693 27695
mp 378 27688 27696
mp 27661 27663 27697
intro 27698
gen 27699
mp 462 27657 27700
intro 27701
= 445 24429
imp 27703 89
all 27704
imp 27705 89
= 1486 19578
imp 27707 89
all 27708
imp 27709 89
+ 19578 1
= 27711 5
imp 27712 89
all 27713
imp 27714 89
= 1486 5
imp 27716 89
all 27717
imp 27718 89
imp 27715 27719
imp 27710 27720
= 16192 17
imp 27722 89
all 27723
imp 27724 89
= 16192 5
imp 27726 89
all 27727
imp 27728 89
imp 123 27729
imp 27725 27730
all 27731
spec 140 23769 3047
spec 27732 4561 27733
spec 27721 70 27734
+ 161 51
+ 27736 1
= 27737 24429
imp 27738 89
all 27739
imp 27740 89
= 445 27736
imp 27742 89
all 27743
imp 27744 89
+ 1484 51
= 1486 27746
imp 27747 89
all 27748
imp 27749 89
+ 27746 1
= 27751 5
imp 27752 89
all 27753
imp 27754 89
imp 27755 27719
imp 27750 27756
+ 163 51
spec 27732 27758 27733
spec 27757 4561 27759
= 23769 27758
= 444 1
imp 27762 27719
spec 125 23769 3047
spec 27763 27758 27764
= 1 27736
= 27736 1
spec 24618 51 24619
= 27736 17862
refl 27758
law 27770
subst 27769 163 6664 15530 27771
subst 27767 23973 23788 27768 27772
subst 27766 27758 23788 27773 27771
+ 2454 51
= 1 27775
= 27775 1
+ 2454 0
s 27778
= 27779 208
add0 6664
law 27781
refl 23979
law 27783
subst 27780 23978 6664 27782 27784
addS 6664 0
law 27786
subst 27777 23979 26513 27785 27787
refl 23973
law 27789
subst 27776 23973 26513 27788 27790
= 444 208
refl 23769
law 27793
subst 27792 163 6664 15530 27794
subst 27762 26513 23973 27791 27795
subst 27762 23973 23788 27768 27796
subst 27762 23788 27758 27774 27797
mp 27761 27765 27798
mp 27745 27760 27799
+ 161 17
+ 27801 1
= 27802 24429
imp 27803 89
all 27804
imp 27805 89
= 27737 27801
imp 27807 89
all 27808
imp 27809 89
+ 1484 127
= 27751 27811
imp 27812 89
all 27813
imp 27814 89
+ 27811 1
= 27816 5
imp 27817 89
all 27818
imp 27819 89
imp 27820 27755
imp 27815 27821
+ 16190 51
+ 27823 1
= 27824 17
imp 27825 89
all 27826
imp 27827 89
= 27824 5
imp 27829 89
all 27830
imp 27831 89
imp 123 27832
imp 27828 27833
all 27834
+ 163 5
spec 140 27758 3047
spec 27835 27836 27837
spec 27822 4561 27838
= 162 161
imp 27840 89
all 27841
imp 27842 89
+ 1484 1
= 27844 1484
imp 27845 89
all 27846
imp 27847 89
+ 1484 5
= 27751 27849
imp 27850 89
all 27851
imp 27852 89
imp 250 27853
imp 27848 27854
+ 16190 1
= 27856 16190
imp 27857 89
all 27858
imp 27859 89
+ 16190 17
+ 27861 1
+ 16190 5
= 27862 27863
imp 27864 89
all 27865
imp 27866 89
imp 123 27867
imp 27860 27868
all 27869
* 869 583
+ 27871 1
= 27872 127
imp 27873 89
all 27874
imp 27875 89
+ 27871 17
+ 27877 1
= 27878 150
imp 27879 89
all 27880
imp 27881 89
imp 123 27882
imp 27876 27883
all 27884
all 27885
spec 159 163 3047
spec 27886 163 27887
spec 27870 51 27888
spec 27855 5 27889
spec 107 163 3047
mp 27843 27890 27891
mp 443 27892 3047
mp 27810 27839 27893
= 27836 4561
= 27801 1
imp 27896 27820
spec 125 27836 3047
spec 27897 4561 27898
= 1 24429
subst 27900 4561 24742 24892 24890
+ 6664 5
spec 24618 5 24619
= 27801 42
refl 27836
law 27905
subst 27904 163 6664 15530 27906
subst 27896 27902 24742 27903 27907
subst 27896 24742 4561 27901 27908
mp 27895 27899 27909
mp 27806 27894 27910
mp 27741 27800 27911
mp 27706 27735 27912
= 27711 2237
imp 27914 89
all 27915
imp 27916 89
imp 136 27917
imp 3512 27918
= 3521 583
imp 27920 89
all 27921
imp 27922 89
= 21136 2205
imp 27924 89
all 27925
imp 27926 89
imp 123 27927
imp 27923 27928
all 27929
= 21208 163
imp 27931 89
all 27932
imp 27933 89
imp 123 27934
imp 15141 27935
all 27936
all 27937
spec 172 394 3047
spec 27938 17 27939
spec 27930 5 27940
spec 27919 1 27941
mp 439 27942 3047
mp 123 27943 3047
mp 27559 27913 27944
intro 27945
intro 27946
intro 27947
gen 27948
gen 27949
gen 27950
gen 27951
mp 456 27702 27952
intro 27953
imp 17409 89
imp 2347 288
imp 27955 27956
imp 338 27957
spec 423 5 3047
spec 27958 1 27959
mp 261 27960 3047
= 51 5
spec 26656 5 26657
mp 428 27963 3047
mp 27962 27964 6820
intro 27965
mp 419 27961 27966
spec 27228 1 27229
mp 201 27968 3047
mp 202 27967 27969
intro 27970
intro 27971
intro 27972
gen 27973
gen 27974
mp 433 27954 27975
intro 27976
mp 284 3047 3047
intro 27978
intro 27979
mp 286 3047 27980
intro 27981
dne 27982
spec 283 5 27983
mp 261 27984 3047
mp 419 27985 3047
mp 119 3047 27986
intro 27987
intro 27988
intro 27989
intro 27990
gen 27991
gen 27992
mp 424 27977 27993
intro 27994
= 374 183
imp 27996 89
all 27997
imp 27998 89
= 18604 368
imp 28000 89
all 28001
imp 28002 89
imp 28003 89
imp 27999 28004
imp 28005 89
imp 28006 89
all 28007
imp 28008 89
imp 416 28009
all 28010
= 374 0
imp 28012 89
all 28013
imp 28014 89
= 246 368
imp 28016 89
all 28017
imp 28018 89
imp 28019 89
imp 28015 28020
imp 28021 89
imp 28022 89
all 28023
imp 28024 89
ind 416
spec 28023 0 3047
mp 357 28027 3047
intro 28028
mp 28025 28026 28029
= 374 434
imp 28031 89
all 28032
imp 28033 89
+ 1144 1
= 28035 368
imp 28036 89
all 28037
imp 28038 89
imp 28039 89
imp 28034 28040
imp 28041 89
imp 28042 89
all 28043
imp 28044 89
imp 487 28045
spec 412 5 3047
spec 28046 1 28047
mp 393 28048 3047
mp 410 3047 28049
intro 28050
gen 28051
mp 415 3047 28052
intro 28053
dne 28054
intro 28055
gen 28056
mp 28011 28030 28057
mp 417 27995 28058
intro 28059
= 27492 183
imp 28061 89
all 28062
imp 28063 89
* 18894 18894
= 18604 28065
imp 28066 89
all 28067
imp 28068 89
imp 28069 89
imp 28064 28070
imp 28071 89
spec 408 208 3047
* 587 587
= 7 28074
imp 28075 89
all 28076
imp 28077 89
imp 28078 89
imp 27505 28079
imp 28080 89
= 8 27023
imp 28082 89
all 28083
imp 28084 89
imp 28085 25469
imp 27505 28086
spec 229 25099 3047
spec 28087 6 28088
imp 26046 89
imp 28090 26154
spec 363 6 3047
spec 28091 25099 28092
mp 28004 28093 3047
mp 28064 28089 28094
mp 390 3047 3047
intro 28096
intro 28097
mp 392 3047 28098
intro 28099
dne 28100
mp 390 28095 28101
spec 381 208 3047
subst 28081 25099 6 28102 28103
mp 28072 28073 28104
intro 28105
mp 410 3047 28106
intro 28107
spec 408 1 3047
imp 136 27039
imp 475 28110
= 27245 17
imp 28112 89
all 28113
imp 28114 89
imp 123 27289
imp 28115 28116
all 28117
spec 140 25083 3047
spec 28118 5 28119
spec 28111 6 28120
mp 386 28121 27646
spec 117 5 3047
mp 20546 28122 28123
mp 27999 3047 28124
mp 28003 28125 3047
intro 28126
mp 28006 28109 28127
intro 28128
mp 410 3047 28129
intro 28130
mp 28004 28108 28131
intro 28132
dne 28133
intro 28134
gen 28135
gen 28136
mp 413 28060 28137
intro 28138
spec 107 25083 3047
mp 378 3047 28140
spec 372 1 3047
mp 372 28141 28142
intro 28143
gen 28144
mp 382 28139 28145
intro 28146
s 25083
+ 1 1
+ 28148 28149
= 28150 25099
spec 370 28149 3047
+ 5 5
+ 366 28153
= 28154 1
= 1 368
subst 28156 25099 25285 25535 25532
+ 25724 28149
+ 51 365
+ 28159 28153
= 28160 1
+ 25083 28149
+ 51 28162
+ 365 28153
+ 51 28164
= 28165 246
= 28164 1
+ 25083 1
+ 1 28168
+ 365 5
+ 5 28170
= 28171 8
spec 25732 1 25733
refl 28169
law 28174
subst 28172 28168 25283 28173 28175
spec 25316 1 25317
subst 28167 28169 25284 28176 28177
refl 28163
law 28179
subst 28166 28162 25284 28178 28180
+ 28159 1
= 28182 25152
spec 23823 25083 23824
spec 28183 28149 28184
subst 28161 28163 25285 28181 28185
+ 1 28153
= 28154 28187
= 366 1
= 1 25729
= 25729 1
+ 25083 0
s 28192
+ 365 0
s 28194
= 28195 208
add0 25083
law 28197
refl 28193
law 28199
subst 28196 28192 25083 28198 28200
addS 25083 0
law 28202
subst 28191 28193 28148 28201 28203
refl 25727
law 28205
subst 28190 25727 28148 28204 28206
subst 28189 25727 25724 25734 28207
refl 28150
law 28209
subst 28188 28148 25724 28208 28210
subst 28155 28158 25285 28186 28211
subst 28155 25285 25099 28157 28212
mp 28151 28152 28213
intro 28214
gen 28215
mp 373 28147 28216
intro 28217
mp 201 3047 21262
intro 28219
dne 28220
intro 28221
gen 28222
gen 28223
mp 364 28218 28224
intro 28225
spec 224 5 23656
mp 219 28227 12551
subst 281 1 5 3047 3142
mp 119 4192 28229
mp 123 3047 28230
intro 28231
mp 289 28228 28232
intro 28233
gen 28234
gen 28235
mp 360 28226 28236
intro 28237
+ 344 0
= 28239 0
spec 347 0 3047
= 28239 1
+ 0 0
= 28239 17868
mul0 0
law 28245
refl 28239
law 28247
subst 28244 344 0 28246 28248
subst 28242 28243 0 6881 28249
mp 28240 28241 28250
intro 28251
mp 349 3047 28252
= 26550 350
spec 352 0 3047
= 26550 1
subst 28256 51 350 26411 26554
mp 28254 28255 28257
intro 28258
mp 354 28253 28259
intro 28260
mp 357 28238 28261
intro 28262
= 6694 17
spec 12311 59 3047
* 583 69
= 28266 1
* 9503 5
= 28268 1
= 28268 64
refl 6693
law 28271
subst 28270 2237 127 3047 28272
subst 28269 330 17 3047 28273
= 1 28268
* 583 70
= 9504 28276
spec 22411 5 22412
spec 28277 1 28278
subst 28275 6693 6694 28279 28272
subst 28267 6693 17 28274 28280
mp 28264 28265 28281
intro 28282
mp 12313 3047 28283
intro 28284
gen 28285
mp 333 3047 28286
intro 28287
dne 28288
mp 12279 3047 28289
intro 28290
gen 28291
mp 333 3047 28292
intro 28293
dne 28294
intro 28295
intro 28296
gen 28297
gen 28298
gen 28299
mp 343 28263 28300
intro 28301
spec 300 1 3047
mp 274 28303 3047
mp 288 28304 3047
imp 773 89
imp 274 28306
imp 28307 89
imp 28308 89
imp 510 28309
imp 28310 89
imp 28311 89
all 28312
imp 28313 89
spec 28312 1 3047
spec 311 5 27208
mp 278 28316 3047
spec 3110 5 3111
spec 6085 5 6086
mp 6083 28319 6088
mp 428 28320 3047
mp 443 28318 28321
mp 5031 28322 9610
intro 28323
mp 309 28317 28324
mp 206 28325 10897
intro 28326
mp 3109 10896 28327
mp 250 26642 28328
mp 26638 28329 26648
mp 274 3047 28330
mp 278 3075 3047
mp 309 28332 28324
mp 219 28227 28333
mp 289 28334 3047
mp 317 28331 28335
intro 28336
mp 320 12656 28337
intro 28338
mp 323 28315 28339
intro 28340
intro 28341
mp 289 3047 3047
intro 28343
intro 28344
mp 291 3047 28345
intro 28346
dne 28347
mp 289 28342 28348
intro 28349
mp 280 3047 3047
intro 28351
intro 28352
mp 291 3047 28353
intro 28354
dne 28355
mp 280 28350 28356
intro 28357
mp 292 3047 3047
intro 28359
intro 28360
mp 294 3047 28361
intro 28362
dne 28363
mp 292 28358 28364
intro 28365
mp 294 3047 12658
intro 28367
dne 28368
mp 278 28366 28369
intro 28370
mp 295 28371 3047
mp 28314 3047 28372
intro 28373
gen 28374
mp 297 28305 28375
intro 28376
dne 28377
intro 28378
intro 28379
gen 28380
mp 329 28302 28381
intro 28382
spec 306 1 3047
subst 278 5 0 3047 3047
mp 305 28384 28385
mp 206 3047 28386
intro 28387
intro 28388
intro 28389
gen 28390
gen 28391
mp 313 28383 28392
intro 28393
spec 49 1 3047
= 1 10366
refl 48
law 28397
subst 28396 48 5 3047 28398
subst 2346 48 0 28395 28399
mp 308 3047 28400
intro 28401
gen 28402
mp 304 3047 28403
intro 28404
dne 28405
intro 28406
gen 28407
mp 307 28394 28408
intro 28409
imp 515 89
imp 28411 89
imp 280 28412
imp 28413 89
imp 28414 89
imp 510 28415
imp 28416 89
imp 28417 89
all 28418
imp 28419 89
spec 28418 1 3047
mp 289 28351 3047
intro 28422
mp 292 12656 28423
intro 28424
mp 295 28421 28425
intro 28426
mp 28420 3047 28427
intro 28428
dne 28429
intro 28430
intro 28431
gen 28432
mp 284 26707 28433
intro 28434
mp 287 3047 28435
intro 28436
dne 28437
intro 28438
intro 28439
gen 28440
mp 301 28410 28441
intro 28442
+ 16343 1
= 28444 17865
imp 28445 89
all 28446
imp 28447 89
= 12332 18
imp 28449 89
all 28450
imp 28451 89
imp 28452 1658
all 28453
spec 181 5 3047
spec 28454 1 28455
spec 179 51 28456
= 184 17865
imp 28458 89
all 28459
imp 28460 89
= 28444 183
imp 28462 89
all 28463
imp 28464 89
+ 16345 1
= 28466 394
imp 28467 89
all 28468
imp 28469 89
= 28466 5
imp 28471 89
all 28472
imp 28473 89
imp 3056 28474
imp 28470 28475
+ 16381 1
= 28477 17
imp 28478 89
all 28479
imp 28480 89
= 28477 5
imp 28482 89
all 28483
imp 28484 89
imp 123 28485
imp 28481 28486
all 28487
spec 140 17865 3047
spec 28488 6 28489
spec 28476 17862 28490
= 17865 6
imp 24354 28474
spec 125 17865 3047
spec 28493 6 28494
subst 26099 6 22075 24365 26101
subst 24354 22075 6 28496 24352
mp 28492 28495 28497
mp 28465 28491 28498
= 7 17865
imp 28500 89
all 28501
imp 28502 89
spec 27170 17862 27171
mp 188 28504 3047
= 208 17862
spec 17857 17862 17858
subst 17866 17862 246 17864 17881
subst 17856 246 17862 28508 17890
mp 28506 28507 28509
mp 28503 28505 28510
mp 28461 28499 28511
mp 28448 28457 28512
intro 28513
gen 28514
gen 28515
mp 268 28443 28516
intro 28517
= 10119 17
imp 28519 89
all 28520
imp 28521 89
= 128 163
imp 28523 89
all 28524
imp 28525 89
= 143 161
imp 28527 89
all 28528
imp 28529 89
= 162 5
imp 28531 89
all 28532
imp 28533 89
imp 28534 980
imp 28530 28535
spec 19723 70 19724
spec 28536 5 28537
= 143 2237
imp 28539 89
all 28540
imp 28541 89
imp 250 28542
spec 256 17 3047
spec 28543 1 28544
mp 250 28545 10900
mp 28526 28538 28546
imp 5067 28534
spec 125 70 3047
spec 28548 5 28549
mp 258 28550 3047
mp 28522 28547 28551
intro 28552
subst 2346 70 0 5072 11369
mp 308 3047 28554
intro 28555
mp 207 28553 28556
mp 132 3047 28557
intro 28558
gen 28559
mp 260 3047 28560
intro 28561
dne 28562
intro 28563
intro 28564
gen 28565
gen 28566
mp 265 28518 28567
intro 28568
+ 9206 1
= 28570 69
imp 28571 89
all 28572
imp 28573 89
= 25 9206
imp 28575 89
all 28576
imp 28577 89
= 128 22716
imp 28579 89
all 28580
imp 28581 89
+ 22716 1
= 28583 5
imp 28584 89
all 28585
imp 28586 89
imp 28587 136
imp 28582 28588
spec 21406 21915 21407
spec 28589 59 28590
= 5 21915
spec 4190 21915 4191
= 1 9206
refl 21915
law 28595
subst 28594 21915 5 16062 28596
mp 28592 28593 28597
mp 28578 28591 28598
= 28583 163
imp 28600 89
all 28601
imp 28602 89
imp 250 28603
imp 9657 28604
= 162 2237
imp 28606 89
all 28607
imp 28608 89
imp 123 28609
imp 21450 28610
all 28611
spec 27331 5 27332
spec 28612 51 28613
spec 28605 1 28614
mp 4989 28615 5060
mp 250 28616 3047
mp 28574 28599 28617
intro 28618
gen 28619
gen 28620
mp 257 28569 28621
intro 28622
= 236 235
= 235 15501
imp 28625 9824
imp 3227 28626
= 15501 236
imp 28628 1893
imp 1658 28629
all 28630
spec 241 5 3047
spec 28631 17 28632
spec 28627 1 28633
mp 733 28634 27340
* 127 6
= 1 28636
refl 235
law 28638
subst 28637 235 236 3047 28639
mp 28624 28635 28640
subst 515 5 17 28641 6819
mp 37 3047 28642
intro 28643
= 15501 235
imp 28645 13580
imp 147 28646
* 142 208
= 28648 236
imp 28649 10435
imp 12351 28650
all 28651
spec 241 17 3047
spec 28652 5 28653
spec 28647 1 28654
mp 132 28655 3047
mp 237 28656 3047
mp 37 3047 28657
intro 28658
mp 27336 28644 28659
intro 28660
dne 28661
intro 28662
gen 28663
gen 28664
gen 28665
mp 245 28623 28666
intro 28667
= 25529 0
= 142 143
= 1 22089
refl 10169
law 28672
subst 28671 10169 127 10171 28673
subst 28670 0 1 3143 28674
subst 3862 128 17 3047 28675
intro 28676
= 26095 0
= 22553 0
imp 28679 206
spec 233 64 3047
spec 28680 1 28681
+ 8701 5
= 28683 1
= 1 26232
mulS 1 5
law 28686
refl 25529
law 28688
subst 28685 25529 26095 28687 28689
subst 28684 25529 0 3047 28690
mp 28678 28682 28691
mp 206 28677 28692
intro 28693
+ 28636 25529
+ 28636 0
= 28695 28696
+ 1 26232
= 28698 17868
= 26232 0
imp 28699 28700
+ 1 26237
= 28702 13
= 26237 5
imp 28703 28704
all 28705
spec 46 25529 3047
spec 28706 0 28707
spec 28701 28636 28708
* 142 183
+ 28710 26232
= 28711 1
* 128 6
* 12207 183
= 28714 1
* 17 6
* 127 183
= 28717 1
+ 28710 0
= 1 28719
add0 28636
law 28721
refl 28696
law 28723
subst 28720 28696 28636 28722 28724
= 1 28710
refl 28636
law 28727
subst 28726 28636 28716 3047 28728
subst 28718 28636 28696 28725 28729
* 1 183
= 28714 28731
refl 28713
law 28733
subst 28732 128 17 3047 28734
subst 28715 28716 28696 28730 28735
+ 6664 127
+ 64 28737
+ 1 28738
= 1 28714
* 11862 22075
+ 5 142
* 28742 16324
= 28743 1
+ 1 64
+ 28745 28737
+ 24595 1
+ 5 22553
= 28747 28748
spec 22 64 21865
spec 28749 28737 28750
* 1 22075
* 127 22075
+ 28752 28753
* 5 16324
* 142 16324
+ 28755 28756
= 28757 1
+ 28745 28753
+ 24595 28756
= 28760 28747
= 28756 1
+ 127 6664
spec 6609 6664 6610
+ 22716 163
+ 9238 161
= 28766 1
+ 127 163
+ 142 161
= 28769 143
refl 28768
law 28771
subst 28770 163 6664 15530 28772
= 28766 24880
spec 53 127 3047
refl 28765
law 28776
subst 28774 22716 127 28775 28777
subst 28767 28768 28763 28773 28778
* 142 246
+ 9238 1245
= 28780 28781
spec 24665 51 24666
spec 28782 5 28783
subst 28762 28765 28763 28779 28784
subst 28762 28763 28737 28764 28785
refl 28759
law 28787
subst 28761 28753 28737 28786 28788
+ 1 28756
= 28757 28790
= 28755 1
+ 52 64
+ 21915 8701
+ 1 8701
= 28794 28795
refl 28793
law 28797
subst 28796 52 1 21975 28798
spec 21982 5 21983
subst 28792 28793 28745 28799 28800
refl 28754
law 28802
subst 28791 28752 28745 28801 28803
subst 28758 28759 28746 28789 28804
* 28742 1
+ 59 1245
= 28806 28807
spec 79 127 21993
spec 28808 22075 28809
subst 28744 28754 28746 28805 28810
subst 28744 28746 28739 28751 28811
* 11862 6
* 28742 183
= 28814 28806
refl 28813
law 28816
subst 28815 6 22075 24365 28817
spec 6609 1 6610
subst 28732 128 11862 28819 28734
subst 28715 28813 28741 28818 28820
subst 28715 28741 28739 28812 28821
subst 28740 28713 28739 28822 28734
+ 28737 28745
+ 2454 142
+ 28825 24595
= 28826 1
+ 64 127
+ 1 28828
+ 6664 28829
+ 8701 142
+ 5 28831
+ 2454 28832
= 28833 1
+ 6664 28828
+ 1 28835
+ 2454 28831
+ 5 28837
= 28838 8
+ 2454 22553
+ 8701 23808
= 28840 28841
spec 24772 64 24773
spec 28842 127 28843
refl 28836
law 28845
subst 28839 28835 28738 28844 28846
spec 24772 1 24773
spec 23810 28828 28848
subst 28834 28836 28739 28847 28849
+ 127 28745
+ 6664 28851
+ 142 24595
+ 2454 28853
= 28854 23808
= 28853 1
+ 127 64
+ 1 28857
+ 142 8701
+ 5 28859
= 28860 8
spec 6609 64 6610
refl 28858
law 28863
subst 28861 28857 28828 28862 28864
spec 16376 64 22322
subst 28856 28858 28829 28865 28866
refl 28852
law 28868
subst 28855 28851 28829 28867 28869
+ 28825 1
+ 2454 143
= 28871 28872
+ 1141 5
+ 28874 1
= 28875 24768
all 28876
spec 23 6664 3047
spec 28877 127 28878
spec 28873 28745 28879
subst 28827 28852 28830 28870 28880
subst 28827 28830 28739 28850 28881
+ 28737 25529
+ 28825 26232
= 28884 28871
= 26232 1
= 26232 59
subst 28887 6 22075 24365 28689
subst 28886 28752 28745 28801 28888
refl 28883
law 28890
subst 28885 25529 28745 28889 28891
= 28711 28698
= 28710 1
= 28710 1245
subst 28895 6 22075 24365 28728
subst 28894 28753 28737 28786 28896
refl 28695
law 28898
subst 28893 28636 28737 28897 28899
subst 28712 28883 28824 28892 28900
subst 28712 28824 28739 28882 28901
subst 28712 28739 28713 28823 28902
subst 28712 28713 28696 28736 28903
mp 28697 28709 28904
mp 28669 28694 28905
mp 13580 3047 28906
intro 28907
gen 28908
mp 131 3047 28909
intro 28910
dne 28911
intro 28912
intro 28913
gen 28914
gen 28915
gen 28916
mp 242 28668 28917
intro 28918
+ 5 208
= 28920 0
= 208 0
imp 28921 28922
imp 232 28923
all 28924
= 17868 0
imp 28926 1756
ind 232
mp 28927 28928 10957
= 9 0
nz 8
law 28931
s 18
= 28933 1
+ 17 6
= 1 28935
addS 5 1
law 28937
refl 28920
law 28939
subst 28936 28920 9 28938 28940
subst 28934 28920 0 3047 28941
mp 28930 28932 28942
intro 28943
dne 28944
intro 28945
intro 28946
gen 28947
mp 28925 28929 28948
gen 28949
mp 234 28919 28950
intro 28951
spec 18881 1 18882
mp 123 28953 3047
mp 202 28954 3047
mp 201 3072 28955
mp 219 28956 3047
mp 3046 3048 28957
intro 28958
dne 28959
intro 28960
intro 28961
gen 28962
gen 28963
mp 230 28952 28964
intro 28965
mp 207 25844 3047
spec 437 1 3047
+ 434 5
= 28969 1
= 1 148
refl 150
law 28972
subst 28971 150 17 3047 28973
subst 1993 17 150 28974 10991
= 28969 143
+ 51 11862
+ 127 208
+ 142 6
= 1 28979
= 28979 1
+ 142 22075
= 28982 1
+ 51 12207
= 28984 246
refl 16372
law 28986
subst 28985 128 11862 28819 28987
+ 142 246
+ 51 143
= 28989 28990
spec 22314 51 22315
spec 28991 1 28992
subst 28983 16372 28977 28988 28993
= 28979 143
refl 28978
law 28996
subst 28995 208 246 17890 28997
subst 28981 16371 28977 28994 28998
subst 28980 28978 28977 28999 28997
+ 16326 1
+ 16369 5
= 29002 1
+ 16369 1
= 29004 28990
spec 23823 127 23824
spec 29005 1 29006
subst 29003 16372 28977 28988 29007
= 28969 13
refl 480
law 29010
subst 29009 394 16326 22876 29011
subst 28970 29001 28977 29008 29012
subst 28970 28977 28978 29000 29013
subst 28976 208 5 12795 29014
subst 28970 150 17 28975 29015
mp 3049 28968 29016
intro 29017
mp 439 3047 29018
intro 29019
gen 29020
mp 211 28967 29021
intro 29022
dne 29023
mp 3052 3047 29024
intro 29025
= 127 128
subst 29027 0 1 3143 16100
subst 3421 25 5 3047 29028
mp 37 3047 29029
intro 29030
dne 29031
mp 3052 3047 29032
intro 29033
mp 207 29026 29034
intro 29035
dne 29036
mp 3052 3047 29037
intro 29038
gen 29039
mp 122 3047 29040
intro 29041
dne 29042
intro 29043
intro 29044
gen 29045
gen 29046
mp 226 28966 29047
intro 29048
= 8 183
imp 29050 89
all 29051
imp 29052 89
imp 361 29053
all 29054
imp 221 29055
all 29056
imp 112 89
imp 29058 2094
all 29059
ind 221
mp 112 3047 4756
intro 29062
dne 29063
intro 29064
gen 29065
mp 29060 29061 29066
spec 190 1 3047
spec 189 17 29068
spec 27337 1 3047
imp 980 10645
spec 190 17 3047
spec 29071 1 29072
mp 136 29073 3047
subst 3066 208 5 12795 29074
mp 3052 3047 29075
intro 29076
mp 648 29070 29077
mp 644 29069 29078
subst 26219 208 5 12795 29079
mp 9687 3047 29080
intro 29081
gen 29082
mp 211 28967 29083
intro 29084
dne 29085
mp 29053 3047 29086
intro 29087
spec 112 6 3047
subst 26154 0 1 3143 29089
mp 29053 3047 29090
intro 29091
mp 207 29088 29092
intro 29093
dne 29094
intro 29095
gen 29096
intro 29097
gen 29098
mp 29057 29067 29099
mp 222 29049 29100
intro 29101
imp 28922 89
= 6 208
imp 29104 89
all 29105
imp 29106 89
imp 29103 29107
imp 213 29108
all 29109
= 0 208
imp 29111 89
all 29112
imp 29113 89
imp 1765 29114
ind 213
dne 14591
intro 29117
mp 29115 29116 29118
= 208 208
spec 29105 1 3047
refl 208
law 29122
mp 29120 29121 29123
intro 29124
intro 29125
intro 29126
gen 29127
mp 29110 29119 29128
mp 214 29102 29129
intro 29130
spec 125 1 3047
spec 124 5 29132
subst 515 5 1 3047 6819
mp 281 29133 29134
mp 219 3073 29135
mp 3046 3048 29136
intro 29137
intro 29138
gen 29139
gen 29140
mp 205 29131 29141
intro 29142
nz 1
law 29144
= 28920 11371
+ 1 6
= 29147 17868
= 6 0
imp 29148 29149
+ 1 183
= 29151 13
= 183 5
imp 29152 29153
all 29154
spec 46 208 3047
spec 29155 0 29156
spec 29150 5 29157
= 28935 1
= 1 16094
refl 11371
law 29161
subst 29160 11371 5 11373 29162
subst 24336 5 11371 29163 3047
+ 17 22075
= 29165 1
+ 17 246
= 29167 24345
spec 22158 51 22159
spec 29168 1 29169
subst 29166 23326 24333 24343 29170
= 28935 25
subst 29172 208 246 17890 28940
subst 29159 23325 24333 29171 29173
subst 29159 24333 7 24370 29174
subst 29159 7 11371 29164 29175
mp 29146 29158 29176
mp 28922 29145 29177
mp 89 3047 29178
intro 29179
gen 29180
mp 194 3047 29181
intro 29182
dne 29183
intro 29184
gen 29185
mp 197 29143 29186
intro 29187
spec 10679 1 3047
+ 394 5
= 29190 208
= 1 150
refl 25
law 29193
subst 29192 25 5 3047 29194
subst 515 5 25 29195 6819
= 29190 1
+ 51 42
s 25
s 150
= 1 29200
= 29200 1
+ 42 51
+ 11827 51
= 29204 1
+ 1 16324
spec 23327 17 23329
+ 1 16343
+ 5 16345
= 29209 8
refl 29208
law 29211
subst 29210 16343 16324 16344 29212
+ 11827 1
= 29214 22156
spec 22 17 21865
spec 29215 51 29216
subst 29205 29208 29206 29213 29217
subst 29205 29206 29198 29207 29218
s 42
= 1 29204
+ 42 0
s 29222
+ 11827 0
s 29224
= 29225 208
add0 42
law 29227
refl 29223
law 29229
subst 29226 29222 42 29228 29230
addS 42 0
law 29232
subst 29205 29223 29220 29231 29233
refl 29203
law 29235
subst 29221 29203 29220 29234 29236
= 29200 208
refl 29199
law 29239
subst 29238 25 42 11865 29240
subst 29202 29220 29203 29237 29241
subst 29202 29203 29198 29219 29242
subst 29201 29199 29198 29243 29240
+ 16326 5
= 29245 1
+ 51 150
= 29247 246
refl 24345
law 29249
subst 29248 25 42 11865 29250
= 29001 16372
spec 23823 17 23824
spec 29252 1 29253
subst 29246 24345 29198 29251 29254
= 29190 13
refl 184
law 29257
subst 29256 183 16324 16360 29258
subst 29197 24344 29198 29255 29259
subst 29197 29198 29199 29244 29260
subst 29191 25 5 29196 29261
mp 185 29189 29262
intro 29263
mp 10681 3047 29264
intro 29265
gen 29266
mp 122 3047 29267
intro 29268
dne 29269
intro 29270
gen 29271
gen 29272
mp 191 29188 29273
intro 29274
spec 145 1 3047
+ 128 5
= 29277 18
= 12332 128
= 12207 127
imp 29279 29280
= 19430 8
= 19429 5
imp 29282 29283
all 29284
spec 40 128 3047
spec 29285 17 29286
spec 29281 5 29287
+ 12207 17
= 29289 1
+ 1 11827
+ 148 5
= 1 29292
= 29292 1
+ 5266 5
= 29295 1
+ 5 11862
spec 32 127 22174
+ 17 12207
= 29299 25
refl 22156
law 29301
subst 29300 128 11862 28819 29302
+ 5266 1
+ 17 143
= 29304 29305
spec 21823 127 21824
spec 29306 1 29307
subst 29296 22156 29297 29303 29308
subst 29296 29297 29291 29298 29309
= 29292 13
refl 174
law 29312
subst 29311 150 11827 12151 29313
subst 29294 29214 29291 29310 29314
subst 29293 174 29291 29315 29313
+ 11862 5
+ 28742 17
= 29318 1
+ 1 150
+ 5 148
= 29321 8
refl 29320
law 29323
subst 29322 150 11827 12151 29324
+ 28742 1
= 29326 16375
spec 22 127 21865
spec 29327 5 29328
subst 29319 29320 29291 29325 29329
= 29289 42
refl 29277
law 29332
subst 29331 128 11862 28819 29333
subst 29290 29317 29291 29330 29334
subst 29290 29291 174 29316 29335
subst 29290 174 18 3047 29336
mp 29278 29288 29337
mp 129 29276 29338
intro 29339
mp 147 3047 29340
intro 29341
gen 29342
mp 177 3047 29343
intro 29344
dne 29345
intro 29346
gen 29347
gen 29348
gen 29349
mp 182 29275 29350
intro 29351
= 27844 161
imp 29353 89
all 29354
imp 29355 89
= 27856 1484
imp 29357 89
all 29358
imp 29359 89
+ 6664 1245
+ 1484 29361
= 29362 161
spec 29358 29361 3047
+ 2454 64
+ 16190 29365
= 29366 1420
= 1 7765
refl 825
law 29369
subst 29368 825 142 3047 29370
subst 2951 142 825 29371 10801
* 7765 5
+ 2454 29373
+ 16190 29374
* 7765 1
= 29375 29376
= 1 12207
refl 128
law 29379
subst 29378 128 17 3047 29380
subst 1993 17 128 29381 10991
= 29375 1
+ 6664 1141
+ 10858 29384
+ 64 29385
* 825 128
* 7765 12207
= 1 29388
= 29388 1
+ 5 583
* 29391 11862
+ 17 862
* 29393 28742
= 29394 1
+ 64 6664
+ 10858 1141
+ 29396 29397
+ 8701 2454
+ 1350 9363
+ 29399 29400
= 29401 1
+ 6664 29397
+ 64 29403
+ 2454 29400
+ 8701 29405
= 29406 22553
+ 2454 21793
+ 1350 23808
= 29408 29409
spec 24772 10858 24773
spec 29410 1141 29411
refl 29404
law 29413
subst 29407 29403 29385 29412 29414
+ 29399 1
= 29416 28841
spec 22663 6664 22664
spec 29417 29397 29418
subst 29402 29404 29386 29415 29419
* 5 11862
* 583 11862
+ 29421 29422
* 17 28742
* 862 28742
+ 29424 29425
= 29426 1
+ 29396 29422
+ 29399 29425
= 29429 29416
= 29425 1
+ 1612 1484
+ 6649 16190
= 29433 1
+ 10858 1484
+ 1350 16190
= 29436 21793
spec 22383 127 22384
refl 29435
law 29439
subst 29437 1484 1141 29438 29440
+ 1 16190
= 29433 29442
refl 29432
law 29444
subst 29443 1612 10858 22385 29445
subst 29434 29435 29397 29441 29446
* 862 8
+ 6649 1837
= 29448 29449
spec 12602 1 12603
spec 29450 127 29451
subst 29431 29432 29397 29447 29452
refl 29428
law 29454
subst 29430 29422 29397 29453 29455
+ 1 29425
= 29426 29457
= 29424 1
+ 59 6664
+ 69 2454
= 29461 24617
refl 29460
law 29463
subst 29462 59 64 8713 29464
spec 21931 1 21932
spec 72 127 29466
subst 29459 29460 29396 29465 29467
refl 29423
law 29469
subst 29458 29421 29396 29468 29470
subst 29427 29428 29398 29456 29471
* 29393 1
+ 70 1837
= 29473 29474
* 150 1
+ 330 59
= 29476 29477
all 29478
spec 80 5 3047
spec 29479 583 29480
spec 29475 11862 29481
subst 29395 29423 29398 29472 29482
subst 29395 29398 29386 29420 29483
* 29391 128
* 29393 12207
= 29486 29473
refl 29485
law 29488
subst 29487 128 11862 28819 29489
* 1 12207
= 29388 29491
spec 11934 5 11935
refl 29387
law 29494
subst 29492 825 29391 29493 29495
subst 29390 29485 29392 29490 29496
subst 29390 29392 29386 29484 29497
subst 29389 29387 29386 29498 29495
+ 10858 6664
+ 64 29500
+ 1141 29501
+ 1350 2454
+ 8701 29503
+ 9363 29504
= 29505 1
+ 1141 29500
+ 64 29507
+ 9363 29503
+ 8701 29509
= 29510 22553
= 29509 1
+ 1141 6664
+ 10858 29513
+ 9363 2454
+ 1350 29515
= 29516 21793
+ 9363 1
+ 1 9363
= 29518 29519
spec 15 1141 3047
spec 29520 6664 29521
refl 29514
law 29523
subst 29517 29513 29384 29522 29524
+ 9363 21793
+ 1350 29518
= 29526 29527
+ 9461 8
+ 9461 1
+ 5 29530
= 29529 29531
all 29532
spec 34 1141 3047
spec 29533 10858 29534
spec 29528 6664 29535
subst 29512 29514 29385 29525 29536
refl 29508
law 29538
subst 29511 29507 29385 29537 29539
+ 9363 22553
+ 8701 29518
= 29541 29542
spec 29533 64 29534
spec 29543 29500 29544
subst 29506 29508 29386 29540 29545
* 825 1
+ 6664 29547
+ 1141 29548
+ 9363 29374
= 29550 29518
= 29374 1
+ 64 10858
+ 6664 29553
+ 8701 1350
+ 2454 29555
= 29556 1
+ 6664 10858
+ 64 29558
+ 2454 1350
+ 8701 29560
= 29561 22553
spec 24618 10858 24619
refl 29559
law 29564
subst 29562 29558 29500 29563 29565
spec 28842 10858 28843
subst 29557 29559 29501 29566 29567
= 29374 23808
= 29373 1
* 29391 1
* 29393 5
= 29572 1
+ 59 1612
+ 69 6649
= 29575 1
+ 64 1612
+ 8701 6649
= 29578 22553
refl 29577
law 29580
subst 29579 1612 10858 22385 29581
= 29575 12571
refl 29574
law 29584
subst 29583 59 64 8713 29585
subst 29576 29577 29553 29582 29586
spec 29475 1 29481
subst 29573 29574 29553 29587 29588
= 29373 64
refl 29547
law 29591
subst 29590 825 29391 29493 29592
subst 29570 29571 29553 29589 29593
refl 29548
law 29595
subst 29569 29547 29553 29594 29596
subst 29552 29554 29501 29568 29597
refl 29549
law 29599
subst 29551 29548 29501 29598 29600
+ 1 29374
= 29375 29602
+ 1484 29548
refl 29604
law 29605
subst 29603 1484 1141 29438 29606
subst 29383 29549 29502 29601 29607
subst 29383 29502 29386 29546 29608
subst 29383 29386 29387 29499 29609
subst 29377 128 17 29382 29610
subst 29367 825 142 29372 29611
mp 29363 29364 29612
intro 29613
mp 29360 3047 29614
intro 29615
gen 29616
mp 131 3047 29617
intro 29618
dne 29619
mp 29356 3047 29620
intro 29621
gen 29622
mp 146 3047 29623
intro 29624
dne 29625
intro 29626
intro 29627
gen 29628
gen 29629
gen 29630
gen 29631
mp 173 29352 29632
intro 29633
= 5194 148
imp 29635 89
all 29636
imp 29637 89
= 5236 5193
imp 29639 89
all 29640
imp 29641 89
+ 5193 8
= 29643 148
spec 29640 8 3047
+ 1487 18
= 29646 11862
+ 7765 1
= 29646 29648
= 29646 1
+ 5 5226
+ 1 29651
+ 825 128
+ 7765 12207
= 1 29654
= 29654 1
+ 29391 11862
+ 29393 28742
= 29658 1
+ 1 5226
+ 5 29660
spec 32 5226 22174
+ 583 11862
+ 5 29663
+ 862 28742
+ 17 29665
= 29666 25
= 29665 1
+ 1 5193
+ 5 1487
= 29670 8
spec 11934 127 11935
refl 29669
law 29673
subst 29671 5193 5226 29672 29674
+ 869 8
+ 5 2551
= 29676 29677
all 29678
spec 34 583 3047
spec 29679 1 29680
spec 11818 127 29681
subst 29668 29669 29660 29675 29682
refl 29664
law 29684
subst 29667 29663 29660 29683 29685
+ 29393 1
+ 17 1786
= 29687 29688
spec 21823 583 21824
spec 29689 11862 29690
subst 29659 29664 29661 29686 29691
subst 29659 29661 29652 29662 29692
+ 29391 128
+ 29393 12207
= 29695 29687
refl 29694
law 29697
subst 29696 128 11862 28819 29698
+ 1 12207
= 29654 29700
refl 29653
law 29702
subst 29701 825 29391 29493 29703
subst 29656 29694 29657 29699 29704
subst 29656 29657 29652 29693 29705
subst 29655 29653 29652 29706 29703
+ 5226 13
+ 5237 12271
= 29709 1
+ 1 29391
+ 127 29711
+ 5 29393
+ 142 29713
= 29714 1
+ 127 29391
+ 1 29716
+ 142 29393
+ 5 29718
= 29719 8
+ 142 25
= 29721 29305
spec 22314 5 22315
spec 29722 583 29723
refl 29717
law 29725
subst 29720 29716 29651 29724 29726
spec 16376 29391 22322
subst 29715 29717 29652 29727 29728
+ 583 13
+ 127 29730
+ 862 12271
+ 142 29732
= 29733 143
= 29732 1
+ 1 825
+ 5 7765
= 29737 8
refl 29736
law 29739
subst 29738 825 29391 29493 29740
spec 11818 5 29681
subst 29735 29736 29711 29741 29742
refl 29731
law 29744
subst 29734 29730 29711 29743 29745
+ 142 1786
= 5242 29747
= 12343 22311
all 29749
spec 23 127 3047
spec 29750 583 29751
spec 29748 13 29752
subst 29710 29731 29712 29746 29753
subst 29710 29712 29652 29729 29754
+ 5226 8
+ 5237 18
= 29757 5242
refl 29756
law 29759
subst 29758 8 13 12297 29760
+ 1 18
= 29646 29762
refl 29643
law 29764
subst 29763 5193 5226 29672 29765
subst 29650 29756 29708 29761 29766
subst 29650 29708 29652 29755 29767
subst 29650 29652 29653 29707 29768
subst 29649 128 17 29382 29769
subst 29647 825 142 29372 29770
mp 29644 29645 29771
intro 29772
mp 29642 3047 29773
intro 29774
gen 29775
mp 131 3047 29776
intro 29777
dne 29778
mp 29638 3047 29779
intro 29780
gen 29781
mp 146 3047 29782
intro 29783
dne 29784
intro 29785
intro 29786
gen 29787
gen 29788
gen 29789
gen 29790
mp 160 29634 29791
intro 29792
= 16374 17
spec 10663 8 3047
+ 583 18
= 29796 1
= 29796 13
= 1 19429
subst 29799 12207 127 3047 19547
subst 2000 127 12207 29800 3541
+ 1 28742
+ 19429 5
= 1 29803
= 29803 1
+ 19727 5
= 29806 1
+ 5 6608
spec 32 142 22174
+ 17 825
= 29810 25
spec 5276 1 5277
refl 16375
law 29813
subst 29811 143 6608 29812 29814
+ 19727 1
+ 17 1673
= 29816 29817
spec 21823 142 21824
spec 29818 1 29819
subst 29807 16375 29808 29815 29820
subst 29807 29808 29802 29809 29821
= 29803 13
spec 5276 5 5277
refl 12332
law 29825
subst 29823 12207 28742 29824 29826
subst 29805 29326 29802 29822 29827
subst 29804 12332 29802 29828 29826
+ 142 13
+ 583 12271
= 29831 1
+ 5 19429
= 29833 8
refl 29700
law 29835
subst 29834 12207 28742 29824 29836
spec 11819 1 11820
spec 22313 5 29838
subst 29832 29700 29802 29837 29839
= 29796 1673
refl 16374
law 29842
subst 29841 8 13 12297 29843
subst 29797 29830 29802 29840 29844
subst 29797 29802 12332 29829 29845
subst 29798 12207 127 29801 29846
subst 29797 128 17 29382 29847
mp 29794 29795 29848
intro 29849
mp 10665 3047 29850
intro 29851
gen 29852
mp 131 3047 29853
intro 29854
dne 29855
mp 1658 3047 29856
intro 29857
gen 29858
mp 131 3047 29859
intro 29860
dne 29861
intro 29862
intro 29863
gen 29864
gen 29865
gen 29866
mp 141 29793 29867
intro 29868
= 11371 1
spec 121 0 3047
= 16094 1
subst 29872 5 1 3047 11373
mp 29870 29871 29873
intro 29874
intro 29875
gen 29876
gen 29877
mp 126 29869 29878
intro 29879
= 17862 208
spec 115 51 3047
= 1 6
subst 29883 208 246 17890 29123
subst 17867 246 208 29884 17864
mp 29881 29882 29885
intro 29886
gen 29887
mp 118 29880 29888
intro 29889
spec 110 1 3047
mp 3 29891 10364
intro 29892
gen 29893
mp 113 29890 29894
intro 29895
= 17868 1
spec 105 0 3047
mp 29897 29898 17873
intro 29899
gen 29900
mp 108 29896 29901
intro 29902
* 1 0
= 29904 0
spec 100 0 3047
mul0 1
law 29907
mp 29905 29906 29908
intro 29909
gen 29910
mp 103 29903 29911
intro 29912
spec 95 1 3047
mp 56 29914 13345
intro 29915
gen 29916
mp 98 29913 29917
intro 29918
spec 90 51 3047
mp 53 29920 21975
intro 29921
gen 29922
mp 93 29919 29923
intro 29924
* 69 208
* 17 236
= 29926 29927
imp 84 29928
all 29929
* 59 0
* 5 29904
= 29931 29932
ind 84
* 69 0
= 29935 1
= 5040 70
= 1 10943
refl 29904
law 29939
subst 29938 29904 0 29908 29940
refl 10943
law 29942
subst 29937 0 29904 29941 29943
= 1 5040
mul0 5
law 29946
subst 29945 10943 0 29947 29943
subst 3108 10943 29932 29944 29948
mul0 59
law 29950
subst 29936 0 29932 29949 29951
mp 29933 29934 29952
* 707 6
= 29954 1
+ 82 69
* 707 5
+ 29957 707
= 29958 1
+ 83 69
+ 25013 707
= 29961 1
+ 59 5
* 17 29963
+ 69 17
* 127 29965
= 29966 330
= 1 28716
mulS 5 1
law 29969
refl 236
law 29971
subst 29968 236 29963 29970 29972
refl 29964
law 29974
subst 29967 29963 236 29973 29975
= 1 29966
* 127 2107
+ 25013 330
= 29978 29979
spec 22728 59 22729
spec 29980 5 29981
subst 29977 29964 29960 29982 29975
subst 29962 29964 29927 29976 29983
= 29958 24149
refl 29956
law 29986
subst 29985 82 83 3047 29987
subst 29959 29960 29927 29984 29988
mulS 69 1
law 29990
subst 29955 29956 29927 29989 29991
intro 29992
gen 29993
mp 29930 29953 29994
gen 29995
gen 29996
mp 87 29925 29997
intro 29998
* 2650 5
= 30000 1
* 1 18
* 5 2650
= 30003 1
+ 1707 64
+ 6664 8701
= 30006 1
+ 70 64
+ 163 8701
= 30009 10119
spec 66 1 3047
spec 65 5 30011
refl 30008
law 30013
subst 30010 64 59 30012 30014
= 30006 28795
spec 65 17 30011
refl 30005
law 30018
subst 30016 1707 70 30017 30019
subst 30007 30008 77 30015 30020
* 5 128
+ 6664 59
= 30022 30023
spec 73 17 21967
spec 30024 5 30025
subst 30004 30005 77 30021 30026
* 2650 1
* 1 2650
= 30028 30029
spec 66 18 3047
spec 30030 1 30031
subst 30001 30002 77 30027 30032
gen 30033
gen 30034
gen 30035
mp 81 29999 30036
intro 30037
* 17 28920
+ 69 235
= 30039 30040
imp 72 30041
all 30042
* 5 17868
+ 59 10943
= 30044 30045
ind 72
* 17 11371
= 30048 1
= 69 1
+ 59 0
+ 69 0
= 30052 2107
refl 30051
law 30054
subst 30053 0 10943 29948 30055
= 1 30052
add0 59
law 30058
subst 30057 30051 59 30059 30055
subst 30050 30051 30045 30056 30060
= 30048 70
refl 30044
law 30063
subst 30062 17868 1 17873 30064
subst 30049 59 30045 30061 30065
mp 30046 30047 30066
* 127 28935
= 30068 1
* 17 9
* 127 28933
= 30071 1
+ 68 17
* 127 18
+ 30074 127
= 30075 1
+ 71 17
+ 707 163
+ 30078 127
= 30079 1
+ 70 17
+ 69 30081
+ 163 127
+ 707 30083
= 30084 2300
mulS 17 1
law 30086
subst 28637 235 30081 30087 28639
refl 30082
law 30089
subst 30085 30081 235 30088 30090
+ 30078 1
+ 707 10119
= 30092 30093
+ 10416 1
+ 2331 8
= 30095 30096
all 30097
spec 23 69 3047
spec 30098 70 30099
spec 30094 17 30100
subst 30080 30082 30040 30091 30101
= 30075 11862
refl 30073
law 30104
subst 30103 68 71 3047 30105
subst 30076 30077 30040 30102 30106
mulS 17 8
law 30108
subst 30072 30073 30040 30107 30109
= 30068 330
refl 30039
law 30112
subst 30111 28920 9 28938 30113
subst 30069 30070 30040 30110 30114
intro 30115
gen 30116
mp 30043 30067 30117
gen 30118
gen 30119
mp 75 30038 30120
intro 30121
= 236 25862
imp 65 30123
all 30124
= 29904 48
ind 65
= 10943 1
subst 28396 48 0 28395 28398
subst 30128 0 48 30129 29908
mp 30126 30127 30130
= 28716 1
= 29965 1
+ 64 5
* 6 17
= 1 30135
spec 62 1 3047
spec 61 5 30137
refl 25862
law 30139
subst 30136 25862 30134 30138 30140
= 29965 42
refl 29963
law 30143
subst 30142 59 64 3047 30144
subst 30133 30134 25862 30141 30145
subst 30132 29963 25862 30146 29970
intro 30147
gen 30148
mp 30125 30131 30149
gen 30150
mp 67 30122 30151
intro 30152
* 6 208
+ 236 208
= 30154 30155
imp 61 30156
all 30157
+ 29904 0
= 25980 30159
ind 61
= 25984 1
+ 10943 0
= 1 30163
add0 29904
law 30165
refl 30159
law 30167
subst 30164 30159 29904 30166 30168
subst 3108 29904 30159 30169 29941
subst 30162 0 30159 30170 25988
mp 30160 30161 30171
* 183 6
= 30173 1
+ 10694 183
= 30175 1
+ 60 6
+ 69 5
+ 30178 183
= 30179 1
+ 60 5
s 30181
+ 30178 17
s 30183
= 30184 1
+ 29963 1
s 30186
+ 29965 5
s 30188
= 30189 1
+ 29963 208
+ 29965 6
= 30192 29147
refl 30191
law 30194
subst 30193 29963 236 29973 30195
= 1 30192
addS 29963 1
law 30198
subst 30197 30191 30187 30199 30195
subst 30190 30191 30155 30196 30200
= 30184 208
+ 30178 1
+ 2107 5
= 30203 30204
+ 795 1
+ 2300 5
= 30206 30207
all 30208
spec 29 59 3047
spec 30209 1 30210
spec 30205 5 30211
refl 30182
law 30213
subst 30202 30181 30186 30212 30214
subst 30185 30187 30155 30201 30215
addS 60 5
law 30217
subst 30180 30182 30155 30216 30218
= 30175 29151
subst 30220 58 60 3047 26108
subst 30176 30177 30155 30219 30221
mulS 6 1
law 30223
subst 30174 26106 30155 30222 30224
intro 30225
gen 30226
mp 30158 30172 30227
gen 30228
mp 63 30153 30229
intro 30230
* 51 208
= 30232 208
imp 56 30233
all 30234
* 51 0
= 30236 0
ind 56
mul0 51
law 30239
mp 30237 30238 30240
* 51 6
= 30242 1
+ 55 51
+ 549 51
= 30245 1
+ 55 0
s 30247
+ 549 0
s 30249
= 30250 1
subst 17883 55 1 3047 17885
= 30250 208
add0 55
law 30254
refl 30248
law 30256
subst 30253 30247 55 30255 30257
subst 30251 17852 208 30252 30258
addS 55 0
law 30260
subst 30246 30248 208 30259 30261
mulS 51 1
law 30263
subst 30243 30244 208 30262 30264
intro 30265
gen 30266
mp 30235 30241 30267
mp 57 30231 30268
intro 30269
= 21915 1
+ 29904 1
+ 10943 5
= 30273 1
= 30273 13
refl 30272
law 30276
subst 30275 29904 0 29908 30277
subst 30274 2 1 10364 30278
mulS 1 0
law 30280
subst 30271 30272 1 30279 30281
gen 30282
mp 54 30270 30283
intro 30284
* 0 208
= 30286 0
imp 49 30287
all 30288
= 344 0
ind 49
mp 30290 30291 28246
* 0 6
= 30293 1
+ 48 0
+ 10366 0
= 30296 1
add0 48
law 30298
subst 30297 48 0 3047 30299
mulS 0 1
law 30301
subst 30294 30295 0 30300 30302
intro 30303
gen 30304
mp 30289 30292 30305
mp 50 30285 30306
intro 30307
= 128 25
imp 30309 13580
= 143 8
imp 30311 10435
all 30312
spec 40 17 3047
spec 30313 5 30314
spec 30310 1 30315
= 150 1
= 11827 1
spec 14 5 17863
subst 30318 13 8 30319 3047
subst 30317 42 8 30320 11865
mp 36 30316 30321
intro 30322
gen 30323
gen 30324
gen 30325
mp 47 30308 30326
intro 30327
+ 17 208
= 30329 28920
imp 30330 37
imp 38 30331
all 30332
= 11371 17868
imp 30334 119
ind 38
subst 29872 17868 1 17873 3047
subst 2346 11371 1 30337 29163
intro 30338
mp 30335 30336 30339
= 29199 9
inj 25 8
law 30342
+ 127 6
= 30344 1
subst 30345 28920 9 28938 3047
= 1 30344
addS 17 1
law 30348
refl 30329
law 30350
subst 30347 30329 29199 30349 30351
subst 29202 30329 9 30346 30352
mp 30341 30343 30353
mp 36 3047 30354
intro 30355
intro 30356
gen 30357
mp 30333 30340 30358
gen 30359
gen 30360
mp 41 30328 30361
intro 30362
+ 127 18
= 30364 1
+ 2650 5
= 30366 1
+ 12271 1
+ 5316 1
= 30369 22580
spec 21823 17 21824
spec 30370 1 30371
= 30366 13
spec 11863 5 11864
refl 19
law 30375
subst 30373 18 12271 30374 30376
subst 30367 30368 31 30372 30377
= 1 30366
+ 2650 1
= 30380 22579
spec 16393 5 16394
spec 30381 1 30382
subst 30379 19 20 30383 30376
subst 30365 19 31 30378 30384
gen 30385
gen 30386
gen 30387
mp 35 30363 30388
intro 30389
+ 17 13
+ 150 17
= 1 30392
spec 16393 1 16394
spec 21822 5 30394
refl 26
law 30396
subst 30393 26 30391 30395 30397
= 30364 128
refl 20
law 30400
subst 30399 8 13 12297 30401
subst 30365 30391 26 30398 30402
subst 30367 20 26 30403 30383
gen 30404
gen 30405
gen 30406
mp 30 30390 30407
intro 30408
+ 18 208
+ 17 28920
= 30410 30411
imp 21 30412
all 30413
+ 8 0
+ 5 17868
= 30415 30416
ind 21
+ 18 0
= 30419 1
= 18 25
= 1 11371
refl 17868
law 30423
subst 30422 17868 1 17873 30424
subst 30421 1 17868 30425 6885
add0 8
law 30427
subst 30420 8 30416 30426 30428
mp 30417 30418 30429
+ 2650 6
= 30431 1
s 19
s 30366
= 30434 1
s 20
s 30364
= 30437 1
+ 17 9
+ 127 28933
= 30440 128
refl 30439
law 30442
subst 30441 9 28920 28941 30443
= 1 30440
addS 17 8
law 30446
subst 30445 30439 30436 30447 30443
subst 30438 30439 30411 30444 30448
= 30434 208
refl 30433
law 30451
subst 30450 19 20 3047 30452
subst 30435 30436 30411 30449 30453
addS 18 1
law 30455
subst 30432 30433 30411 30454 30456
intro 30457
gen 30458
mp 30414 30430 30459
gen 30460
gen 30461
mp 24 30409 30462
intro 30463
= 28920 24328
imp 14 30465
all 30466
= 17868 2
ind 14
= 1 12333
refl 2
law 30471
subst 30470 2 1 10364 30472
subst 29870 1 2 30473 17873
mp 30468 30469 30474
s 13
= 1 24331
spec 11 1 3047
spec 10 5 30478
subst 30477 24328 30476 30479 24376
= 28933 208
refl 9
law 30482
subst 30481 8 13 3047 30483
subst 28934 30476 24328 30480 30484
subst 29159 9 24328 30485 28938
intro 30486
gen 30487
mp 30467 30475 30488
gen 30489
mp 16 30464 30490
intro 30491
+ 6 208
s 28920
= 30493 30494
imp 10 30495
all 30496
+ 208 0
= 30498 17869
ind 10
+ 6 0
= 30501 1
subst 29104 1 17868 30425 29123
add0 208
law 30504
subst 30502 208 17869 30503 30505
mp 30499 30500 30506
+ 183 6
= 30508 1
s 7
s 24334
= 30511 1
s 9
s 28933
= 30514 208
refl 30513
law 30516
subst 30515 9 28920 28941 30517
= 30511 208
refl 30510
law 30520
subst 30519 7 9 3047 30521
subst 30512 30513 30494 30518 30522
addS 6 1
law 30524
subst 30509 30510 30494 30523 30525
intro 30526
gen 30527
mp 30497 30507 30528
gen 30529
mp 12 30492 30530
intro 30531
+ 0 208
= 30533 208
imp 3 30534
all 30535
= 28243 0
ind 3
mp 30537 30538 6881
+ 0 6
= 30540 1
s 2
s 12333
= 30543 208
refl 30542
law 30545
subst 30544 2 1 3047 30546
addS 0 1
law 30548
subst 30541 30542 208 30547 30549
intro 30550
gen 30551
mp 30536 30539 30552
mp 4 30532 30553"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 8
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 9
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 15
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 8
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 9
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 3
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 4
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 1
theorem result20 : part20.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part20.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 3 result11
    (link Peanis.Theory.pa target part11.rest 8 result12
    (link Peanis.Theory.pa target part12.rest 9 result13
    (link Peanis.Theory.pa target part13.rest 15 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 8 result16
    (link Peanis.Theory.pa target part16.rest 9 result17
    (link Peanis.Theory.pa target part17.rest 3 result18
    (link Peanis.Theory.pa target part18.rest 4 result19
    (link Peanis.Theory.pa target part19.rest 1 result20 bodyOk)))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n0 = 0) → (n3 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n0) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n0 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → ((∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n2 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False))))) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n0 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((n6 * n5) = n0))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n0 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n3 = 0))) → (((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → (∃ n5 : Nat, (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n2 * n6) = n5)) → False)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n2))))) → False) → (n4 = 0))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)))))))))))) :=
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
