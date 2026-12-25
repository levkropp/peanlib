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
s 1
s 5
v n0
+ 6 7
= 8 0
imp 9 3
all 10
imp 11 3
* 0 7
v n2
= 13 14
imp 15 3
all 16
imp 17 3
= 7 5
imp 19 3
= 7 0
imp 20 21
imp 18 22
all 23
imp 24 3
imp 12 25
imp 26 3
v n3
= 8 28
imp 29 3
all 30
imp 31 3
v n4
= 13 33
imp 34 3
all 35
imp 36 3
= 7 28
imp 20 38
imp 37 39
all 40
imp 41 3
imp 32 42
imp 43 3
+ 33 7
= 45 5
imp 46 3
all 47
imp 48 3
= 14 1
imp 49 50
= 33 1
imp 52 50
* 5 0
s 54
= 8 55
imp 56 3
all 57
imp 58 3
* 7 55
+ 60 5
= 14 61
imp 62 3
all 63
imp 64 3
imp 65 3
imp 59 66
imp 67 3
s 14
+ 69 7
v n8
= 70 71
imp 72 3
all 73
imp 74 3
s 0
+ 76 7
* 69 28
s 78
= 77 79
imp 80 3
all 81
imp 82 3
* 7 79
+ 84 0
= 33 85
imp 86 3
all 87
imp 88 3
imp 89 3
imp 83 90
imp 91 3
v n9
* 0 93
s 94
+ 95 7
s 69
* 97 28
s 98
= 96 99
imp 100 3
all 101
imp 102 3
* 7 99
+ 104 94
= 33 105
imp 106 3
all 107
imp 108 3
imp 109 3
imp 103 110
imp 111 3
imp 92 112
imp 75 113
all 114
all 115
s 28
+ 117 7
v n6
s 119
* 120 0
s 121
= 118 122
imp 123 3
all 124
imp 125 3
* 7 122
+ 127 28
= 14 128
imp 129 3
all 130
imp 131 3
imp 132 3
imp 126 133
imp 134 3
imp 135 3
imp 116 136
imp 137 3
imp 138 3
imp 68 139
imp 140 3
imp 141 3
all 142
imp 143 3
imp 144 3
all 145
imp 146 3
* 7 0
v n5
= 148 149
imp 150 3
imp 147 151
imp 152 3
imp 153 3
all 154
imp 155 3
= 8 33
imp 157 3
all 158
imp 159 3
imp 52 3
* 33 7
= 162 0
imp 163 3
all 164
imp 165 3
imp 166 3
imp 161 167
imp 160 168
imp 169 3
imp 156 170
imp 171 3
imp 172 3
imp 53 173
imp 174 3
imp 175 3
imp 51 176
imp 177 3
imp 178 3
all 179
imp 180 3
imp 44 181
imp 44 3
imp 183 2
imp 184 3
imp 182 185
imp 186 3
+ 119 5
= 70 188
imp 189 3
all 190
imp 191 3
v n7
* 0 193
s 194
+ 195 7
= 196 99
imp 197 3
all 198
imp 199 3
+ 104 194
= 33 201
imp 202 3
all 203
imp 204 3
imp 205 3
imp 200 206
imp 207 3
imp 92 208
imp 192 209
all 210
all 211
+ 33 5
s 213
* 214 0
s 215
= 118 216
imp 217 3
all 218
imp 219 3
* 7 216
+ 221 28
= 14 222
imp 223 3
all 224
imp 225 3
imp 226 3
imp 220 227
imp 228 3
imp 229 3
imp 212 230
imp 231 3
imp 232 3
imp 68 233
imp 234 3
imp 235 3
all 236
imp 237 3
imp 238 3
all 239
imp 240 3
imp 241 37
imp 187 242
all 243
all 244
imp 245 3
imp 27 246
imp 4 247
all 248
all 249"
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
imp 173 108
all 231
all 232
s 51
+ 234 1
* 51 5
s 236
= 235 237
imp 238 89
all 239
imp 240 89
* 1 237
+ 242 51
= 17 243
imp 244 89
all 245
imp 246 89
imp 247 89
imp 241 248
imp 249 89
= 169 0
imp 251 89
all 252
imp 253 89
* 168 112
s 255
= 7 256
imp 257 89
all 258
imp 259 89
* 1 256
+ 261 5
= 127 262
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
v n5
* 5 270
s 271
+ 272 1
s 168
* 274 112
s 275
= 273 276
imp 277 89
all 278
imp 279 89
* 1 276
+ 281 271
= 127 282
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
imp 269 289
imp 254 290
all 291
all 292
imp 250 89
imp 293 294
imp 295 89
imp 296 89
imp 250 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
all 305
s 127
+ 307 1
= 308 112
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 17
imp 314 89
all 315
imp 316 89
s 146
+ 318 1
= 319 148
imp 320 89
all 321
imp 322 89
imp 108 323
imp 317 324
imp 312 325
all 326
all 327
all 328
all 329
= 7 17
imp 331 89
all 332
imp 333 89
imp 200 334
all 335
all 336
= 313 6
imp 338 89
all 339
imp 340 89
all 341
= 313 5
imp 343 89
all 344
imp 345 89
= 313 69
imp 347 89
all 348
imp 349 89
imp 346 350
imp 317 351
all 352
all 353
* 112 1
= 355 17
imp 356 89
all 357
imp 358 89
= 355 69
imp 360 89
all 361
imp 362 89
imp 359 363
all 364
all 365
all 366
= 25 69
imp 368 89
all 369
imp 370 89
imp 346 371
all 372
all 373
= 8 112
imp 375 89
all 376
imp 377 89
= 59 17
imp 379 89
all 380
imp 381 89
imp 378 382
imp 346 383
all 384
imp 121 89
imp 385 386
imp 387 89
imp 388 89
imp 346 389
imp 390 89
imp 391 89
all 392
imp 393 89
all 394
all 395
s 112
= 7 397
imp 398 89
all 399
imp 400 89
* 397 1
+ 402 5
= 403 17
imp 404 89
all 405
imp 406 89
imp 407 89
imp 401 408
imp 409 89
imp 410 89
all 411
imp 412 89
all 413
all 414
* 256 1
+ 416 5
= 417 127
imp 418 89
all 419
imp 420 89
imp 421 89
imp 260 422
imp 423 89
imp 424 269
all 425
all 426
all 427
all 428
imp 269 89
all 430
imp 431 89
all 432
all 433
all 434
imp 346 197
all 436
* 5 5
* 5 438
s 439
= 58 440
imp 441 89
all 442
imp 443 89
imp 346 444
all 445
* 112 17
* 447 59
* 148 70
= 448 449
all 450
all 451
all 452
all 453
= 313 127
imp 455 89
all 456
imp 457 89
= 8 127
imp 459 89
all 460
imp 461 89
= 59 270
imp 463 89
all 464
imp 465 89
imp 462 466
imp 346 467
all 468
= 25 112
imp 470 89
all 471
imp 472 89
* 168 270
s 474
* 475 5
* 397 270
s 477
* 478 1
s 479
= 476 480
imp 481 89
all 482
imp 483 89
imp 484 89
all 485
imp 486 89
imp 334 487
imp 473 488
imp 469 489
imp 458 490
all 491
all 492
all 493
all 494
s 70
* 5 496
+ 497 1
* 17 498
s 499
s 69
* 501 496
= 500 502
all 503
all 504
all 505
= 59 112
imp 507 89
all 508
imp 509 89
imp 204 510
imp 346 511
all 512
= 7 112
imp 514 89
all 515
imp 516 89
* 6 127
s 518
* 519 1
* 397 127
s 521
* 522 17
s 523
= 520 524
imp 525 89
all 526
imp 527 89
imp 517 528
all 529
imp 530 89
all 531
imp 532 89
imp 513 533
imp 317 534
all 535
all 536
s 402
+ 447 5
* 538 539
+ 17 540
* 1 539
+ 542 17
* 543 397
+ 544 5
= 541 545
all 546
all 547
all 548
all 549
= 169 522
imp 551 89
all 552
imp 553 89
* 1 522
+ 555 17
= 270 556
imp 557 89
all 558
imp 559 89
imp 560 89
imp 554 561
imp 562 89
* 522 1
= 564 5
imp 565 89
all 566
imp 567 89
+ 270 5
= 569 556
imp 570 89
all 571
imp 572 89
imp 573 89
imp 554 574
imp 575 89
imp 568 576
imp 563 577
all 578
all 579
all 580
all 581
all 582
= 313 112
imp 584 89
all 585
imp 586 89
= 59 127
imp 588 89
all 589
imp 590 89
imp 378 591
imp 346 592
all 593
= 5 556
imp 595 89
all 596
imp 597 89
imp 598 89
imp 554 599
imp 600 89
= 169 270
imp 602 89
all 603
imp 604 89
v n6
* 168 606
s 607
= 7 608
imp 609 89
all 610
imp 611 89
v n7
* 1 608
+ 614 5
= 613 615
imp 616 89
all 617
imp 618 89
imp 619 89
imp 612 620
imp 621 89
= 112 615
imp 623 89
all 624
imp 625 89
imp 626 89
imp 612 627
imp 628 89
imp 622 629
imp 605 630
all 631
all 632
imp 633 89
imp 601 634
imp 635 89
imp 636 89
all 637
imp 638 89
imp 378 639
imp 594 640
imp 587 641
all 642
all 643
all 644
all 645
imp 269 462
all 647
all 648
all 649
all 650
s 270
= 308 652
imp 653 89
all 654
imp 655 89
* 307 5
+ 657 112
= 658 270
* 307 1
+ 660 17
= 661 270
imp 662 204
imp 659 663
imp 656 664
all 665
all 666
all 667
all 668
all 669
all 670
= 169 397
imp 672 89
all 673
imp 674 89
+ 402 17
= 676 127
imp 677 89
all 678
imp 679 89
imp 680 89
imp 675 681
imp 682 89
= 403 127
imp 684 89
all 685
imp 686 89
imp 687 89
imp 401 688
imp 689 89
imp 690 104
imp 683 691
all 692
all 693
all 694
all 695
imp 269 424
all 697
all 698
all 699
all 700
= 7 522
imp 702 89
all 703
imp 704 89
+ 555 5
= 270 706
imp 707 89
all 708
imp 709 89
imp 710 89
imp 705 711
imp 712 89
imp 713 104
imp 563 714
all 715
all 716
all 717
all 718
all 719
= 128 5
imp 721 89
all 722
imp 723 89
* 168 127
s 725
= 7 726
imp 727 89
all 728
imp 729 89
* 1 726
+ 731 5
= 112 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 730 737
imp 738 89
imp 622 739
imp 605 740
all 741
all 742
imp 743 89
all 744
imp 745 89
imp 724 746
imp 385 747
imp 346 748
all 749
all 750
all 751
all 752
+ 397 1
s 657
= 754 755
imp 756 89
all 757
imp 758 89
* 1 755
+ 760 112
= 17 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 759 766
imp 767 89
= 169 606
imp 769 89
all 770
imp 771 89
* 168 613
s 773
= 7 774
imp 775 89
all 776
imp 777 89
v n8
* 1 774
+ 780 5
= 779 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 778 786
imp 787 89
imp 788 269
imp 772 789
all 790
all 791
imp 792 89
imp 768 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 798 89
all 799
imp 800 89
all 801
all 802
all 803
all 804
* 168 779
s 806
= 7 807
imp 808 89
all 809
imp 810 89
v n9
* 1 807
+ 813 5
= 812 814
imp 815 89
all 816
imp 817 89
imp 818 89
imp 811 819
imp 820 89
imp 821 622
imp 605 822
all 823
all 824
= 169 112
imp 826 89
all 827
imp 828 89
= 270 732
imp 830 89
all 831
imp 832 89
imp 833 89
imp 730 834
imp 835 89
imp 836 622
imp 829 837
imp 825 838
all 839
all 840
all 841
all 842
all 843
all 844
all 845
* 5 613
s 847
+ 848 1
= 849 276
imp 850 89
all 851
imp 852 89
+ 281 847
= 127 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 853 859
imp 860 89
imp 269 861
imp 772 862
all 863
all 864
imp 768 89
imp 865 866
imp 867 89
imp 868 89
imp 250 869
imp 870 89
imp 871 89
all 872
imp 873 89
imp 874 89
all 875
imp 876 89
s 606
= 169 878
imp 879 89
all 880
imp 881 89
imp 882 862
all 883
all 884
* 112 270
s 886
+ 887 1
s 307
* 889 5
s 890
= 888 891
imp 892 89
all 893
imp 894 89
* 1 891
+ 896 886
= 17 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 895 902
imp 903 89
imp 904 89
imp 885 905
imp 906 89
imp 907 89
imp 250 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 877 916
all 917
all 918
all 919
= 128 51
imp 921 89
all 922
imp 923 89
= 5 0
imp 924 925
= 17 0
imp 927 925
= 169 613
imp 929 89
all 930
imp 931 89
* 5 812
s 933
+ 934 1
= 935 276
imp 936 89
all 937
imp 938 89
+ 281 933
= 127 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 939 945
imp 946 89
imp 269 947
imp 932 948
all 949
all 950
* 652 5
s 952
= 754 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 250 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
= 64 112
imp 979 89
imp 978 980
imp 981 89
imp 982 89
all 983
imp 984 89
= 235 127
imp 986 89
all 987
imp 988 89
imp 927 89
* 127 1
= 991 5
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 989 997
imp 998 89
imp 985 999
imp 1000 89
imp 1001 89
imp 928 1002
imp 1003 89
imp 1004 89
imp 926 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
all 1013
all 1014
= 235 17
imp 1016 89
all 1017
imp 1018 89
= 1 51
imp 1020 89
= 1 17
imp 1021 1022
imp 510 1023
all 1024
imp 1025 89
imp 1019 1026
imp 1027 89
= 113 51
imp 1029 89
all 1030
imp 1031 89
imp 1032 925
= 112 0
imp 1034 925
* 5 779
s 1036
+ 1037 1
= 1038 276
imp 1039 89
all 1040
imp 1041 89
+ 281 1036
= 127 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 269 1050
imp 932 1051
all 1052
all 1053
imp 1054 967
imp 1055 89
imp 1056 89
imp 250 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
= 64 127
imp 1066 89
imp 1065 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
= 235 112
imp 1073 89
all 1074
imp 1075 89
imp 1034 89
= 355 5
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1077 1082
imp 1076 1083
imp 1084 89
imp 1072 1085
imp 1086 89
imp 1087 89
imp 1035 1088
imp 1089 89
imp 1090 89
imp 1033 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1028 1096
imp 1028 89
imp 1098 191
imp 1099 89
imp 1097 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
all 1105
all 1106
imp 877 89
all 1108
imp 1109 89
all 1110
all 1111
= 70 5
imp 1113 89
all 1114
imp 1115 89
imp 1116 1081
imp 359 1117
all 1118
all 1119
all 1120
* 5 606
s 1122
+ 1123 1
= 1124 276
imp 1125 89
all 1126
imp 1127 89
+ 281 1122
= 127 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 269 1136
imp 254 1137
all 1138
all 1139
= 754 237
imp 1141 89
all 1142
imp 1143 89
+ 242 112
= 17 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1144 1150
imp 1151 89
imp 1152 89
imp 1140 1153
imp 1154 89
imp 1155 89
imp 250 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1164 1020
all 1165
all 1166
= 754 891
imp 1168 89
all 1169
imp 1170 89
+ 896 112
= 17 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1171 1177
imp 1178 89
imp 1179 89
imp 885 1180
imp 1181 89
imp 1182 89
imp 250 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
* 1 112
= 5 1192
imp 1193 89
imp 1065 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1191 1199
all 1200
all 1201
all 1202
= 308 953
imp 1204 89
all 1205
imp 1206 89
+ 958 127
= 17 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1207 1213
imp 1214 89
imp 1215 89
imp 1054 1216
imp 1217 89
imp 1218 89
imp 250 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1065 104
imp 1227 1228
all 1229
all 1230
all 1231
all 1232
imp 772 948
all 1234
all 1235
imp 1236 866
imp 1237 89
imp 1238 89
imp 250 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
+ 779 606
= 169 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 948
all 1253
all 1254
* 270 112
s 1256
+ 1257 1
+ 606 127
s 1259
* 1260 5
s 1261
= 1258 1262
imp 1263 89
all 1264
imp 1265 89
* 1 1262
+ 1267 1256
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1266 1273
imp 1274 89
imp 1275 89
imp 1255 1276
imp 1277 89
imp 1278 89
imp 250 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1247 1287
all 1288
all 1289
imp 877 1290
all 1291
all 1292
all 1293
= 169 779
imp 1295 89
all 1296
imp 1297 89
imp 1298 948
all 1299
all 1300
* 878 5
s 1302
= 308 1303
imp 1304 89
all 1305
imp 1306 89
* 1 1303
+ 1308 127
= 17 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1307 1314
imp 1315 89
imp 1316 89
imp 1301 1317
imp 1318 89
imp 1319 89
imp 250 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 978 1116
imp 1328 1329
imp 132 1330
all 1331
all 1332
all 1333
all 1334
all 1335
* 447 1
= 1337 148
imp 1338 89
all 1339
imp 1340 89
imp 1341 1116
imp 990 1342
all 1343
all 1344
all 1345
= 235 270
imp 1347 89
all 1348
imp 1349 89
v n10
* 5 1351
s 1352
+ 1353 1
= 1354 276
imp 1355 89
all 1356
imp 1357 89
+ 281 1352
= 127 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 269 1366
imp 932 1367
all 1368
all 1369
imp 1370 967
imp 1371 89
imp 1372 89
imp 250 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 979
all 1382
* 270 1
= 1384 5
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
= 169 812
imp 1390 89
all 1391
imp 1392 89
imp 1393 1367
all 1394
all 1395
s 613
* 1397 5
s 1398
= 754 1399
imp 1400 89
all 1401
imp 1402 89
* 1 1399
+ 1404 112
= 17 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
imp 1412 89
imp 1396 1413
imp 1414 89
imp 1415 89
imp 250 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 591
all 1425
= 128 17
imp 1427 89
all 1428
imp 1429 89
imp 1426 1430
imp 1430 1426
imp 1432 89
imp 1431 1433
imp 1434 89
imp 1389 1435
imp 1383 1436
imp 990 1437
imp 1350 1438
all 1439
all 1440
all 1441
all 1442
all 1443
+ 270 1
= 1445 51
imp 1446 89
all 1447
imp 1448 89
imp 1449 927
imp 1034 927
imp 1298 1367
all 1452
all 1453
= 754 1303
imp 1455 89
all 1456
imp 1457 89
+ 1308 112
= 17 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1458 1464
imp 1465 89
imp 1466 89
imp 1454 1467
imp 1468 89
imp 1469 89
imp 250 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
* 1 17
= 1479 127
imp 1480 89
imp 1478 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
= 1384 17
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1077 1491
imp 1350 1492
imp 1493 89
imp 1486 1494
imp 1495 89
imp 1496 89
imp 1451 1497
imp 1498 89
imp 1499 89
imp 1450 1500
imp 1501 89
imp 978 979
imp 1502 1503
all 1504
all 1505
all 1506
all 1507
all 1508
all 1503
imp 1007 1510
all 1511
all 1512
all 1513
all 1514
imp 1007 998
all 1516
all 1517
all 1518
all 1519
imp 1065 382
all 1521
imp 1449 925
imp 1381 980
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 990 1389
imp 1350 1529
imp 1530 89
imp 1528 1531
imp 1532 89
imp 1533 89
imp 928 1534
imp 1535 89
imp 1536 89
imp 1523 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 121
all 1543
imp 1522 1544
imp 1544 1522
imp 1546 89
imp 1545 1547
imp 1548 89
imp 192 1549
imp 1076 1550
all 1551
all 1552
all 1553
imp 978 591
all 1555
imp 1007 1556
all 1557
all 1558
all 1559
all 1560
= 0 0
imp 1562 925
= 64 0
imp 1564 89
imp 1065 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1562 89
imp 1571 1082
imp 1076 1572
imp 1573 89
imp 1570 1574
imp 1575 89
imp 1576 89
imp 1563 1577
imp 1578 89
imp 1579 89
imp 1033 1580
imp 1581 89
imp 1582 925
all 1583
all 1584
all 1585
imp 1007 926
all 1587
all 1588
all 1589
all 1590
+ 606 1
= 1592 51
imp 1593 89
all 1594
imp 1595 89
imp 1596 1034
= 127 0
imp 1598 1034
v n11
* 5 1600
s 1601
+ 1602 1
= 1603 276
imp 1604 89
all 1605
imp 1606 89
+ 281 1601
= 127 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1607 1613
imp 1614 89
imp 269 1615
imp 1393 1616
all 1617
all 1618
imp 1619 1413
imp 1620 89
imp 1621 89
imp 250 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
= 1192 270
imp 1631 89
imp 1630 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
= 235 606
imp 1638 89
all 1639
imp 1640 89
imp 1598 89
* 606 1
= 1643 112
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1642 1648
imp 1641 1649
imp 1650 89
imp 1637 1651
imp 1652 89
imp 1653 89
imp 1599 1654
imp 1655 89
imp 1656 89
imp 1597 1657
imp 1658 89
imp 1596 925
imp 1598 925
imp 932 1616
all 1662
all 1663
imp 1664 967
imp 1665 89
imp 1666 89
imp 250 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
= 64 270
imp 1676 89
imp 1675 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
= 1643 5
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1642 1687
imp 1641 1688
imp 1689 89
imp 1682 1690
imp 1691 89
imp 1692 89
imp 1661 1693
imp 1694 89
imp 1695 89
imp 1660 1696
imp 1697 89
= 112 5
imp 1698 1699
imp 1659 1700
all 1701
all 1702
all 1703
all 1704
all 1705
all 1706
imp 1478 1067
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1077 1389
imp 1350 1713
imp 1714 89
imp 1712 1715
imp 1716 89
imp 1717 89
imp 1451 1718
imp 1719 89
imp 1720 89
imp 1450 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1381 1067
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 1715
imp 1732 89
imp 1733 89
imp 1035 1734
imp 1735 89
imp 1736 89
imp 1523 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 104
imp 1726 1743
all 1744
all 1745
all 1746
all 1747
= 1 112
imp 1021 1749
imp 591 1750
all 1751
imp 1752 89
imp 1076 1753
imp 1754 89
= 1 127
imp 1021 1756
imp 466 1757
all 1758
imp 1759 89
imp 989 1760
imp 1761 89
imp 1762 1542
imp 1762 89
imp 1764 191
imp 1765 89
imp 1763 1766
imp 1767 89
imp 1768 121
all 1769
imp 1522 1770
imp 1770 1522
imp 1772 89
imp 1771 1773
imp 1774 89
imp 192 1775
imp 1755 1776
all 1777
all 1778
all 1779
imp 925 89
= 235 5
imp 1782 89
all 1783
imp 1784 89
= 1 5
imp 1021 1786
imp 382 1787
all 1788
imp 1789 89
imp 1785 1790
imp 1791 89
imp 924 927
imp 1598 927
imp 1301 1467
imp 1795 89
imp 1796 89
imp 250 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 1677
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1642 996
imp 989 1811
imp 1812 89
imp 1810 1813
imp 1814 89
imp 1815 89
imp 1794 1816
imp 1817 89
imp 1818 89
imp 1793 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1755 1824
imp 1755 89
imp 1826 925
imp 1827 89
imp 1825 1828
imp 1829 89
+ 606 51
= 169 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 862
all 1836
all 1837
+ 127 51
s 1839
* 1840 5
s 1841
= 754 1842
imp 1843 89
all 1844
imp 1845 89
* 1 1842
+ 1847 112
= 17 1848
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 1846 1853
imp 1854 89
imp 1855 89
imp 1838 1856
imp 1857 89
imp 1858 89
imp 250 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 591 89
imp 1867 1868
imp 1830 1869
all 1870
all 1871
imp 1792 1872
imp 1781 1873
all 1874
all 1875
imp 1065 1677
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1642 1082
imp 1076 1882
imp 1883 89
imp 1881 1884
imp 1885 89
imp 1886 89
imp 1661 1887
imp 1888 89
imp 1889 89
imp 1033 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1028 1895
imp 1896 1100
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
hyp
spec 1106 5 1902
spec 1901 1 1903
imp 1867 89
all 1905
imp 772 1051
all 1907
all 1908
imp 1909 866
imp 1910 89
imp 1911 89
imp 250 1912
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
+ 1 51
spec 1111 5 1902
spec 1923 1924 1925
imp 1449 1034
= 270 0
imp 1928 1034
= 64 606
imp 1930 89
imp 1424 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1928 89
imp 1937 1389
imp 1350 1938
imp 1939 89
imp 1936 1940
imp 1941 89
imp 1942 89
imp 1929 1943
imp 1944 89
imp 1945 89
imp 1927 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1762 1951
imp 1764 927
imp 1953 89
imp 1952 1954
imp 1955 89
+ 613 51
= 169 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 1051
all 1962
all 1963
+ 270 51
s 1965
* 1966 5
s 1967
= 754 1968
imp 1969 89
all 1970
imp 1971 89
* 1 1968
+ 1973 112
= 17 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1972 1979
imp 1980 89
imp 1981 89
imp 1964 1982
imp 1983 89
imp 1984 89
imp 250 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 466 89
imp 1993 1994
imp 1956 1995
= 59 606
imp 1997 89
all 1998
imp 1999 89
= 1 270
imp 1021 2001
imp 2000 2002
all 2003
imp 2004 89
imp 1350 2005
imp 2006 89
imp 1596 927
= 606 0
imp 2009 927
imp 1298 1616
all 2011
all 2012
imp 2013 1467
imp 2014 89
imp 2015 89
imp 250 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
= 64 613
imp 2025 89
imp 2024 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2009 89
imp 2032 1687
imp 1641 2033
imp 2034 89
imp 2031 2035
imp 2036 89
imp 2037 89
imp 2010 2038
imp 2039 89
imp 2040 89
imp 2008 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2007 2046
imp 2007 89
imp 2048 925
imp 2049 89
imp 2047 2050
imp 2051 89
imp 1835 948
all 2053
all 2054
imp 2055 1856
imp 2056 89
imp 2057 89
imp 250 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2000 89
imp 2066 2067
imp 2052 2068
all 2069
= 613 0
imp 2071 927
= 64 779
imp 2073 89
imp 1805 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2071 89
imp 2080 996
imp 989 2081
imp 2082 89
imp 2079 2083
imp 2084 89
imp 2085 89
imp 2072 2086
imp 2087 89
imp 2088 89
imp 1793 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 1755 2094
imp 2095 1828
imp 2096 89
= 59 613
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 1867 2102
imp 2097 2103
all 2104
all 2105
imp 1792 2106
imp 1642 2107
spec 1875 112 1902
spec 2108 17 2109
mp 1077 2110 1902
mp 1755 2111 1902
spec 2070 5 2112
spec 1996 1 2113
mp 1830 2114 1902
mp 1867 2115 1902
imp 1993 466
imp 1956 2117
imp 2066 2000
imp 2052 2119
all 2120
spec 2121 5 1902
spec 2118 1 2122
mp 1830 2123 1902
mp 1867 2124 1902
mp 591 2116 2125
mp 89 1902 2126
intro 2127
gen 2128
mp 1906 1926 2129
intro 2130
dne 2131
mp 89 1902 2132
intro 2133
gen 2134
mp 1104 1904 2135
intro 2136
dne 2137
intro 2138
intro 2139
intro 2140
gen 2141
gen 2142
intro 2143
= 169 17
imp 2145 89
all 2146
imp 2147 89
spec 181 5 1902
imp 1928 925
imp 1381 1931
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 1940
imp 2156 89
imp 2157 89
imp 2150 2158
imp 2159 89
imp 2160 89
imp 1523 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 1762 2166
imp 2167 1766
imp 2168 89
= 754 5
imp 2170 89
all 2171
imp 2172 89
imp 2169 2173
= 169 1397
imp 2175 89
all 2176
imp 2177 89
imp 2178 1051
all 2179
all 2180
s 652
* 2182 5
s 2183
= 754 2184
imp 2185 89
all 2186
imp 2187 89
* 1 2184
+ 2189 112
= 17 2190
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 2188 2195
imp 2196 89
imp 2197 89
imp 2181 2198
imp 2199 89
imp 2200 89
imp 250 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 466
all 2210
all 2174
imp 2211 2212
imp 2212 2211
imp 2214 89
imp 2213 2215
s 779
= 169 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 948
all 2222
all 2223
s 878
* 2225 5
s 2226
= 754 2227
imp 2228 89
all 2229
imp 2230 89
* 1 2227
+ 2232 112
= 17 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 2231 2238
imp 2239 89
imp 2240 89
imp 2224 2241
imp 2242 89
imp 2243 89
imp 250 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 382
all 2253
imp 1675 980
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 990 1687
imp 1641 2260
imp 2261 89
imp 2259 2262
imp 2263 89
imp 2264 89
imp 928 2265
imp 2266 89
imp 2267 89
imp 1660 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2007 2273
imp 2048 191
imp 2275 89
imp 2274 2276
imp 2277 89
= 308 5
imp 2279 89
all 2280
imp 2281 89
imp 2278 2282
all 2283
imp 2254 2284
imp 2284 2254
imp 2286 89
imp 2285 2287
imp 2288 89
imp 192 2289
imp 1762 2290
imp 1381 382
all 2292
= 1 606
imp 1021 2294
imp 2101 2295
all 2296
imp 2297 89
imp 1641 2298
imp 2299 89
+ 613 1
= 2301 51
imp 2302 89
all 2303
imp 2304 89
imp 2305 925
v n12
* 5 2307
s 2308
+ 2309 1
= 2310 276
imp 2311 89
all 2312
imp 2313 89
+ 281 2308
= 127 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2314 2320
imp 2321 89
imp 269 2322
imp 932 2323
all 2324
all 2325
imp 2326 967
imp 2327 89
imp 2328 89
imp 250 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 980
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
= 235 613
imp 2343 89
all 2344
imp 2345 89
* 613 1
= 2347 5
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 990 2352
imp 2346 2353
imp 2354 89
imp 2342 2355
imp 2356 89
imp 2357 89
imp 928 2358
imp 2359 89
imp 2360 89
imp 2306 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2300 2366
imp 2300 89
imp 2368 191
imp 2369 89
imp 2367 2370
imp 2371 89
imp 2372 121
all 2373
imp 2293 2374
imp 2374 2293
imp 2376 89
imp 2375 2377
imp 2378 89
imp 192 2379
imp 2007 2380
all 2381
spec 1779 17 1902
spec 2382 6 2383
spec 2291 112 2384
mp 1755 2385 1902
mp 1077 2386 1902
mp 2213 1902 1902
intro 2388
intro 2389
mp 2216 2387 2390
intro 2391
dne 2392
= 308 2184
imp 2394 89
all 2395
imp 2396 89
+ 2189 127
= 17 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2397 2403
imp 2404 89
imp 2405 89
imp 2181 2406
imp 2407 89
imp 2408 89
imp 250 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
+ 652 1
= 2418 2227
imp 2419 89
all 2420
imp 2421 89
+ 2232 270
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2422 2428
imp 2429 89
imp 2430 89
imp 2224 2431
imp 2432 89
imp 2433 89
imp 250 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
= 17 1
imp 2252 2443
imp 2442 2444
s 812
= 169 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 1367
all 2451
all 2452
s 1397
* 2454 5
s 2455
= 308 2456
imp 2457 89
all 2458
imp 2459 89
* 1 2456
+ 2461 127
= 17 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2460 2467
imp 2468 89
imp 2469 89
imp 2453 2470
imp 2471 89
imp 2472 89
imp 250 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
= 754 2456
imp 2482 89
all 2483
imp 2484 89
+ 2461 112
= 17 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2485 2491
imp 2492 89
imp 2493 89
imp 2453 2494
imp 2495 89
imp 2496 89
imp 250 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 104
imp 2481 2506
all 2507
imp 1664 1216
imp 2509 89
imp 2510 89
imp 250 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 1675 104
imp 2519 2520
all 2521
all 2522
spec 1232 112 1902
spec 2523 168 2524
spec 2508 5 2525
spec 2445 1 2526
imp 605 948
all 2528
all 2529
* 397 5
s 2531
= 2418 2532
imp 2533 89
all 2534
imp 2535 89
* 1 2532
+ 2537 270
= 17 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2536 2543
imp 2544 89
imp 2545 89
imp 2530 2546
imp 2547 89
imp 2548 89
imp 250 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
+ 17 51
+ 112 51
= 2559 1
+ 51 17
= 1 397
= 397 1
+ 1 112
= 113 2564
spec 15 17 1902
spec 2565 51 2566
= 1 2559
+ 17 0
s 2569
+ 112 0
s 2571
= 2572 193
add0 17
law 2574
refl 2570
law 2576
subst 2573 2569 17 2575 2577
addS 17 0
law 2579
subst 2560 2570 168 2578 2580
refl 2558
law 2582
subst 2568 2558 168 2581 2583
subst 2563 2558 2561 2567 2584
refl 168
law 2586
subst 2562 168 2561 2585 2587
subst 2560 2561 168 2588 2567
subst 2557 2558 168 2589 1902
mp 2417 2527 2590
mp 2209 2591 1902
subst 2000 5 1 2592 1902
intro 2593
gen 2594
mp 2211 2393 2595
spec 2174 5 2596
mp 1830 2597 1902
mp 2148 2149 2598
intro 2599
intro 2600
intro 2601
gen 2602
gen 2603
intro 2604
intro 2605
gen 2606
gen 2607
mp 1876 2144 2608
intro 2609
imp 1675 1067
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 1077 1687
imp 1641 2616
imp 2617 89
imp 2615 2618
imp 2619 89
imp 2620 89
imp 1035 2621
imp 2622 89
imp 2623 89
imp 1660 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 724
spec 2630 1 1902
mp 1763 1902 1902
intro 2632
intro 2633
mp 1767 1902 2634
intro 2635
dne 2636
mp 1762 2637 1902
mp 1542 2631 2638
intro 2639
gen 2640
intro 2641
imp 1805 382
all 2643
imp 2273 724
all 2645
imp 2644 2646
imp 2646 2644
imp 2648 89
imp 2647 2649
imp 2650 89
imp 192 2651
imp 989 2652
imp 2366 121
all 2654
imp 2293 2655
imp 2655 2293
imp 2657 89
imp 2656 2658
imp 2659 89
imp 192 2660
imp 1350 2661
all 2662
spec 1553 17 1902
spec 2663 5 2664
spec 2653 1 2665
mp 1076 1902 1902
intro 2667
intro 2668
mp 1754 1902 2669
intro 2670
dne 2671
mp 1076 2666 2672
mp 192 2673 1902
mp 1545 1902 1902
intro 2675
intro 2676
mp 1548 2674 2677
intro 2678
dne 2679
mp 1522 2680 1902
mp 1544 2642 2681
intro 2682
mp 1771 1902 2683
mp 1546 1902 1902
intro 2685
intro 2686
mp 1548 2674 2687
intro 2688
dne 2689
imp 2007 2629
imp 2691 2276
imp 2692 89
imp 2693 89
all 2694
spec 1901 112 1903
= 1445 5
imp 2697 89
all 2698
imp 2699 89
imp 2024 1067
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 2618
imp 2706 89
imp 2707 89
imp 1451 2708
imp 2709 89
imp 2710 89
imp 2008 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2305 927
imp 1298 2323
all 2718
all 2719
imp 2720 1467
imp 2721 89
imp 2722 89
imp 250 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 1677
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 1642 2352
imp 2346 2737
imp 2738 89
imp 2736 2739
imp 2740 89
imp 2741 89
imp 1794 2742
imp 2743 89
imp 2744 89
imp 2717 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2337 1677
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 2739
imp 2756 89
imp 2757 89
imp 1661 2758
imp 2759 89
imp 2760 89
imp 2306 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 104
imp 2750 2767
+ 779 1
= 2769 51
imp 2770 89
all 2771
imp 2772 89
imp 2773 927
imp 1928 927
v n13
* 5 2776
s 2777
+ 2778 1
= 2779 276
imp 2780 89
all 2781
imp 2782 89
+ 281 2777
= 127 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2783 2789
imp 2790 89
imp 269 2791
imp 1298 2792
all 2793
all 2794
imp 2795 1467
imp 2796 89
imp 2797 89
imp 250 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 1931
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
= 235 779
imp 2812 89
all 2813
imp 2814 89
* 779 1
= 2816 5
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 1937 2821
imp 2815 2822
imp 2823 89
imp 2811 2824
imp 2825 89
imp 2826 89
imp 2775 2827
imp 2828 89
imp 2829 89
imp 2774 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2773 925
imp 932 2792
all 2837
all 2838
imp 2839 967
imp 2840 89
imp 2841 89
imp 250 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 1931
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 2824
imp 2856 89
imp 2857 89
imp 2150 2858
imp 2859 89
imp 2860 89
imp 2836 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 104
imp 2835 2867
all 2868
+ 812 1
= 2870 51
imp 2871 89
all 2872
imp 2873 89
imp 2874 927
v n14
* 5 2876
s 2877
+ 2878 1
= 2879 276
imp 2880 89
all 2881
imp 2882 89
+ 281 2877
= 127 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2883 2889
imp 2890 89
imp 269 2891
imp 1298 2892
all 2893
all 2894
imp 2895 1467
imp 2896 89
imp 2897 89
imp 250 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 1067
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
= 235 812
imp 2912 89
all 2913
imp 2914 89
* 812 1
= 2916 5
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 1077 2921
imp 2915 2922
imp 2923 89
imp 2911 2924
imp 2925 89
imp 2926 89
imp 1451 2927
imp 2928 89
imp 2929 89
imp 2875 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2874 925
imp 932 2892
all 2937
all 2938
imp 2939 967
imp 2940 89
imp 2941 89
imp 250 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 1067
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 2924
imp 2956 89
imp 2957 89
imp 1035 2958
imp 2959 89
imp 2960 89
imp 2936 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 104
imp 2935 2967
all 2968
all 2969
spec 1747 127 1902
spec 2970 17 2971
spec 2869 1 2972
spec 2768 5 2973
mp 2691 1902 1902
intro 2975
intro 2976
mp 2692 1902 2977
intro 2978
dne 2979
mp 2007 2980 1902
mp 2629 2974 2981
mp 2716 2982 1902
imp 2300 2766
imp 2984 2370
imp 2985 89
imp 2986 2700
spec 2987 1 1902
mp 2693 2988 1902
subst 2700 1 5 2983 2989
mp 1430 1902 2990
intro 2991
gen 2992
mp 2695 2696 2993
intro 2994
dne 2995
intro 2996
gen 2997
mp 1544 2690 2998
intro 2999
mp 1772 2684 3000
intro 3001
intro 3002
intro 3003
gen 3004
gen 3005
gen 3006
mp 1780 2610 3007
intro 3008
imp 2024 1677
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 1690
imp 3015 89
imp 3016 89
imp 1794 3017
imp 3018 89
imp 3019 89
imp 2008 3020
imp 3021 89
imp 3022 89
all 3023
= 112 17
= 1479 270
imp 3026 89
imp 1630 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
= 1643 17
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 1642 3037
imp 1641 3038
imp 3039 89
imp 3032 3040
imp 3041 89
imp 3042 89
imp 1599 3043
imp 3044 89
imp 3045 89
imp 1597 3046
imp 3047 89
imp 2305 1598
imp 1928 1598
= 169 1351
imp 3051 89
all 3052
imp 3053 89
imp 3054 2323
all 3055
all 3056
* 2217 5
s 3058
= 754 3059
imp 3060 89
all 3061
imp 3062 89
* 1 3059
+ 3064 112
= 17 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 3063 3070
imp 3071 89
imp 3072 89
imp 3057 3073
imp 3074 89
imp 3075 89
imp 250 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
= 1192 606
imp 3085 89
imp 3084 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
= 2347 112
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 1937 3096
imp 2346 3097
imp 3098 89
imp 3091 3099
imp 3100 89
imp 3101 89
imp 3050 3102
imp 3103 89
imp 3104 89
imp 3049 3105
imp 3106 89
imp 2305 1034
imp 1393 2323
all 3109
all 3110
imp 3111 1413
imp 3112 89
imp 3113 89
imp 250 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 1931
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 1937 2352
imp 2346 3128
imp 3129 89
imp 3127 3130
imp 3131 89
imp 3132 89
imp 1929 3133
imp 3134 89
imp 3135 89
imp 3108 3136
imp 3137 89
= 127 112
imp 3138 3139
imp 3107 3140
imp 2773 1928
imp 2009 1928
= 169 1600
imp 3144 89
all 3145
imp 3146 89
imp 3147 2792
all 3148
all 3149
* 2446 5
s 3151
= 754 3152
imp 3153 89
all 3154
imp 3155 89
* 1 3152
+ 3157 112
= 17 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3156 3163
imp 3164 89
imp 3165 89
imp 3150 3166
imp 3167 89
imp 3168 89
imp 250 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
* 1 127
= 3178 613
imp 3179 89
imp 3177 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
= 2816 127
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 2032 3190
imp 2815 3191
imp 3192 89
imp 3185 3193
imp 3194 89
imp 3195 89
imp 3143 3196
imp 3197 89
imp 3198 89
imp 3142 3199
imp 3200 89
imp 2009 925
imp 2850 2026
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 2032 2821
imp 2815 3208
imp 3209 89
imp 3207 3210
imp 3211 89
imp 3212 89
imp 3202 3213
imp 3214 89
imp 3215 89
imp 2836 3216
imp 3217 89
= 270 5
imp 3218 3219
imp 3201 3220
all 3221
imp 2874 2009
imp 2071 2009
= 169 2307
imp 3225 89
all 3226
imp 3227 89
imp 3228 2892
all 3229
all 3230
s 1351
* 3232 5
s 3233
= 754 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 112
= 17 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
imp 3247 89
imp 3231 3248
imp 3249 89
imp 3250 89
imp 250 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
= 1192 779
imp 3260 89
imp 3259 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
= 2916 112
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 2080 3271
imp 2915 3272
imp 3273 89
imp 3266 3274
imp 3275 89
imp 3276 89
imp 3224 3277
imp 3278 89
imp 3279 89
imp 3223 3280
imp 3281 89
imp 2071 925
imp 2950 2074
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 2080 2921
imp 2915 3289
imp 3290 89
imp 3288 3291
imp 3292 89
imp 3293 89
imp 3283 3294
imp 3295 89
imp 3296 89
imp 2936 3297
imp 3298 89
= 606 5
imp 3299 3300
imp 3282 3301
all 3302
all 3303
+ 1351 1
= 3305 51
imp 3306 89
all 3307
imp 3308 89
imp 3309 1034
= 779 0
imp 3311 1034
v n15
* 5 3313
s 3314
+ 3315 1
= 3316 276
imp 3317 89
all 3318
imp 3319 89
+ 281 3314
= 127 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3320 3326
imp 3327 89
imp 269 3328
imp 1393 3329
all 3330
all 3331
imp 3332 1413
imp 3333 89
imp 3334 89
imp 250 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
= 1192 812
imp 3344 89
imp 3343 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
= 235 1351
imp 3351 89
all 3352
imp 3353 89
imp 3311 89
* 1351 1
= 3356 112
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3355 3361
imp 3354 3362
imp 3363 89
imp 3350 3364
imp 3365 89
imp 3366 89
imp 3312 3367
imp 3368 89
imp 3369 89
imp 3310 3370
imp 3371 89
imp 3309 925
imp 3311 925
imp 932 3329
all 3375
all 3376
imp 3377 967
imp 3378 89
imp 3379 89
imp 250 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
= 64 812
imp 3389 89
imp 3388 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
= 3356 5
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3355 3400
imp 3354 3401
imp 3402 89
imp 3395 3403
imp 3404 89
imp 3405 89
imp 3374 3406
imp 3407 89
imp 3408 89
imp 3373 3409
imp 3410 89
imp 3411 1699
imp 3372 3412
all 3413
all 3414
all 3415
+ 1600 1
= 3417 51
imp 3418 89
all 3419
imp 3420 89
imp 3421 1034
v n16
* 5 3423
s 3424
+ 3425 1
= 3426 276
imp 3427 89
all 3428
imp 3429 89
+ 281 3424
= 127 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3430 3436
imp 3437 89
imp 269 3438
imp 1393 3439
all 3440
all 3441
imp 3442 1413
imp 3443 89
imp 3444 89
imp 250 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 1632
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
= 235 1600
imp 3459 89
all 3460
imp 3461 89
* 1600 1
= 3463 112
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 1642 3468
imp 3462 3469
imp 3470 89
imp 3458 3471
imp 3472 89
imp 3473 89
imp 1599 3474
imp 3475 89
imp 3476 89
imp 3422 3477
imp 3478 89
imp 3421 925
imp 932 3439
all 3481
all 3482
imp 3483 967
imp 3484 89
imp 3485 89
imp 250 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 1677
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
= 3463 5
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 1642 3504
imp 3462 3505
imp 3506 89
imp 3499 3507
imp 3508 89
imp 3509 89
imp 1661 3510
imp 3511 89
imp 3512 89
imp 3480 3513
imp 3514 89
imp 3515 1699
imp 3479 3516
all 3517
all 3518
all 3519
all 3520
spec 1706 270 1902
spec 3521 127 3522
spec 3416 112 3523
spec 3304 5 3524
spec 3222 17 3525
spec 3141 1 3526
mp 3048 3527 1902
mp 3022 3528 1902
mp 3025 1902 3529
intro 3530
gen 3531
mp 3024 1902 3532
intro 3533
dne 3534
mp 37 1902 3535
intro 3536
gen 3537
mp 1725 1902 3538
intro 3539
dne 3540
intro 3541
intro 3542
gen 3543
gen 3544
gen 3545
gen 3546
mp 1748 3009 3547
intro 3548
imp 1596 89
= 25 127
imp 3551 89
all 3552
imp 3553 89
= 8 270
imp 3555 89
all 3556
imp 3557 89
= 127 1
imp 3558 3559
imp 2700 3560
spec 214 112 1902
spec 3561 5 3562
imp 1630 2000
all 3564
imp 3565 1430
imp 1430 3565
imp 3567 89
imp 3566 3568
imp 1675 1676
all 3570
imp 2731 1930
all 3572
imp 3084 2101
all 3574
= 1445 112
imp 3576 89
all 3577
imp 3578 89
imp 3575 3579
imp 3579 3575
imp 3581 89
imp 3580 3582
imp 3583 89
imp 2352 3584
imp 3573 3585
imp 1937 3586
imp 2346 3587
imp 2850 2025
all 3589
= 59 779
imp 3591 89
all 3592
imp 3593 89
imp 3177 3594
all 3595
= 1592 17
imp 3597 89
all 3598
imp 3599 89
imp 3596 3600
imp 3600 3596
imp 3602 89
imp 3601 3603
imp 3604 89
imp 2821 3605
imp 3590 3606
imp 2032 3607
imp 2815 3608
all 3609
imp 2950 979
all 3611
imp 3259 591
all 3613
= 2301 17
imp 3615 89
all 3616
imp 3617 89
imp 3614 3618
imp 3618 3614
imp 3620 89
imp 3619 3621
imp 3622 89
imp 2921 3623
imp 3612 3624
imp 990 3625
imp 2915 3626
all 3627
all 3628
imp 3388 979
all 3630
imp 3343 591
all 3632
imp 3633 1430
imp 1430 3633
imp 3635 89
imp 3634 3636
imp 3637 89
imp 3400 3638
imp 3631 3639
imp 990 3640
imp 3354 3641
all 3642
all 3643
all 3644
spec 1443 270 1902
spec 3645 112 3646
spec 3629 127 3647
spec 3610 5 3648
spec 3588 1 3649
= 2301 5
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
= 7 613
imp 3656 89
all 3657
imp 3658 89
imp 3655 3659
spec 336 270 1902
spec 3660 51 3661
mp 3550 3662 1902
mp 1641 3650 3663
mp 1642 3664 1902
imp 2731 1931
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 3130
imp 3671 89
imp 3672 89
imp 2775 3673
imp 3674 89
imp 3675 89
imp 2717 3676
imp 3677 89
imp 3678 3573
imp 3218 3590
all 3680
imp 2950 980
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 990 2921
imp 2915 3687
imp 3688 89
imp 3686 3689
imp 3690 89
imp 3691 89
imp 928 3692
imp 3693 89
imp 3694 89
imp 2936 3695
imp 3696 89
imp 3697 3612
all 3698
all 3699
spec 1514 270 1902
spec 3700 127 3701
spec 3681 5 3702
spec 3679 1 3703
mp 1698 3704 1902
mp 3571 3665 3705
imp 3678 3129
imp 3218 3209
all 3708
imp 3697 3688
all 3710
all 3711
spec 1519 270 1902
spec 3712 127 3713
spec 3709 5 3714
spec 3707 1 3715
mp 1698 3716 1902
mp 1641 3717 3663
mp 1642 3718 1902
mp 1687 3706 3719
mp 3566 1902 1902
intro 3721
intro 3722
mp 3569 3720 3723
intro 3724
dne 3725
imp 3084 1931
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 3130
imp 3732 89
imp 3733 89
imp 3050 3734
imp 3735 89
imp 3736 89
imp 3049 3737
imp 3738 89
imp 3739 3575
imp 2850 3594
all 3741
imp 3218 3742
all 3743
imp 2950 591
all 3745
imp 3697 3746
all 3747
all 3748
spec 1560 270 1902
spec 3749 127 3750
spec 3744 112 3751
spec 3740 17 3752
mp 1659 3753 1902
mp 3565 3726 3754
mp 1430 3563 3755
imp 1675 2000
all 3757
imp 3758 3554
imp 3554 3758
imp 3760 89
imp 3759 3761
imp 1630 1631
all 3763
imp 3084 1930
all 3765
imp 2731 2101
all 3767
= 113 270
imp 3769 89
all 3770
imp 3771 89
imp 3768 3772
imp 3772 3768
imp 3774 89
imp 3773 3775
imp 3776 89
imp 2352 3777
imp 3766 3778
imp 1937 3779
imp 2346 3780
imp 1393 2792
all 3782
all 3783
imp 3784 1413
imp 3785 89
imp 3786 89
imp 250 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 3594
all 3796
imp 3797 1430
imp 1430 3797
imp 3799 89
imp 3798 3800
imp 3801 89
imp 2821 3802
imp 3590 3803
imp 2032 3804
imp 2815 3805
all 3806
imp 3054 2892
all 3808
all 3809
imp 3810 3073
imp 3811 89
imp 3812 89
imp 250 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 591
all 3822
= 1445 17
imp 3824 89
all 3825
imp 3826 89
imp 3823 3827
imp 3827 3823
imp 3829 89
imp 3828 3830
imp 3831 89
imp 2921 3832
imp 3612 3833
imp 990 3834
imp 2915 3835
all 3836
all 3837
spec 3645 5 3646
spec 3838 127 3839
spec 3807 112 3840
spec 3781 17 3841
mp 1641 3842 3663
mp 1642 3843 1902
imp 3739 3766
spec 3681 112 3702
spec 3845 17 3846
mp 1659 3847 1902
mp 3764 3844 3848
imp 3739 3129
spec 3709 112 3714
spec 3850 17 3851
mp 1659 3852 1902
mp 1641 3853 3663
mp 1642 3854 1902
mp 1648 3849 3855
mp 3759 1902 1902
intro 3857
intro 3858
mp 3762 3856 3859
intro 3860
dne 3861
imp 3678 3768
spec 3744 5 3751
spec 3863 1 3864
mp 1698 3865 1902
mp 3758 3862 3866
mp 3554 3756 3867
mp 1699 1902 3868
intro 3869
imp 1675 1565
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 1571 1687
imp 1641 3876
imp 3877 89
imp 3875 3878
imp 3879 89
imp 3880 89
imp 1563 3881
imp 3882 89
imp 3883 89
imp 1660 3884
imp 3885 89
imp 1562 927
imp 2731 1565
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 1571 2352
imp 2346 3893
imp 3894 89
imp 3892 3895
imp 3896 89
imp 3897 89
imp 3887 3898
imp 3899 89
imp 3900 89
imp 2717 3901
imp 3902 89
imp 3903 927
imp 2850 1565
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 1571 2821
imp 2815 3910
imp 3911 89
imp 3909 3912
imp 3913 89
imp 3914 89
imp 1563 3915
imp 3916 89
imp 3917 89
imp 2836 3918
imp 3919 89
imp 3920 925
all 3921
spec 1585 270 1902
spec 3922 5 3923
spec 3904 1 3924
imp 191 927
= 1479 5
imp 3927 89
imp 2731 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
= 2347 17
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 192 3938
imp 2346 3939
imp 3940 89
imp 3933 3941
imp 3942 89
imp 3943 89
imp 3926 3944
imp 3945 89
imp 3946 89
imp 2717 3947
imp 3948 89
subst 3949 127 0 1902 1902
mp 3886 3925 3950
refl 5
law 3952
subst 1022 5 0 3951 3953
imp 1562 1034
= 1192 0
imp 3956 89
imp 1630 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 1571 1648
imp 1641 3963
imp 3964 89
imp 3962 3965
imp 3966 89
imp 3967 89
imp 3955 3968
imp 3969 89
imp 3970 89
imp 1597 3971
imp 3972 89
imp 1562 1598
imp 3084 1565
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 3895
imp 3980 89
imp 3981 89
imp 3974 3982
imp 3983 89
imp 3984 89
imp 3049 3985
imp 3986 89
imp 3987 1598
spec 3922 112 3923
spec 3988 17 3989
imp 191 1598
= 3178 5
imp 3992 89
imp 3084 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
= 2347 127
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 192 4003
imp 2346 4004
imp 4005 89
imp 3998 4006
imp 4007 89
imp 4008 89
imp 3991 4009
imp 4010 89
imp 4011 89
imp 3049 4012
imp 4013 89
subst 4014 127 0 1902 1902
mp 3973 3990 4015
subst 3559 0 5 3954 4016
mp 1699 1902 4017
intro 4018
mp 1642 3870 4019
intro 4020
dne 4021
mp 1699 1902 4022
intro 4023
imp 3678 2717
imp 3218 2836
all 4026
imp 3697 2936
all 4028
all 4029
spec 1590 270 1902
spec 4030 127 4031
spec 4027 5 4032
spec 4025 1 4033
mp 1698 4034 1902
mp 1596 4035 1902
subst 1022 5 0 4036 3953
imp 3739 3049
spec 4027 112 4032
spec 4038 17 4039
mp 1659 4040 1902
mp 1596 4041 1902
subst 3559 0 5 4037 4042
mp 1699 1902 4043
intro 4044
mp 3550 4024 4045
intro 4046
dne 4047
intro 4048
intro 4049
gen 4050
gen 4051
gen 4052
gen 4053
gen 4054
gen 4055
mp 1707 3549 4056
intro 4057
mp 924 1902 1902
intro 4059
mp 998 1902 1902
intro 4061
intro 4062
mp 1000 1902 4063
intro 4064
dne 4065
mp 998 4060 4066
intro 4067
mp 985 1902 1902
intro 4069
intro 4070
mp 1000 1902 4071
intro 4072
dne 4073
mp 985 4068 4074
intro 4075
mp 1001 1902 1902
intro 4077
intro 4078
mp 1003 1902 4079
intro 4080
dne 4081
mp 1001 4076 4082
intro 4083
mp 928 1902 1902
intro 4085
intro 4086
mp 1003 1902 4087
intro 4088
dne 4089
mp 928 4084 4090
intro 4091
mp 1004 1902 1902
intro 4093
intro 4094
mp 1006 1902 4095
intro 4096
dne 4097
mp 1004 4092 4098
intro 4099
mp 926 1902 1902
intro 4101
intro 4102
mp 1006 1902 4103
intro 4104
dne 4105
mp 926 4100 4106
intro 4107
mp 1007 4108 1902
intro 4109
intro 4110
gen 4111
gen 4112
gen 4113
gen 4114
mp 1591 4058 4115
intro 4116
refl 0
law 4118
mp 1562 1902 4119
intro 4120
mp 1573 1902 1902
intro 4122
intro 4123
mp 1575 1902 4124
intro 4125
dne 4126
mp 1573 4121 4127
intro 4128
mp 1570 1902 1902
intro 4130
intro 4131
mp 1575 1902 4132
intro 4133
dne 4134
mp 1570 4129 4135
intro 4136
mp 1576 1902 1902
intro 4138
intro 4139
mp 1578 1902 4140
intro 4141
dne 4142
mp 1576 4137 4143
intro 4144
mp 1563 1902 1902
intro 4146
intro 4147
mp 1578 1902 4148
intro 4149
dne 4150
mp 1563 4145 4151
intro 4152
mp 1579 1902 1902
intro 4154
intro 4155
mp 1581 1902 4156
intro 4157
dne 4158
mp 1579 4153 4159
intro 4160
mp 1033 1902 1902
intro 4162
intro 4163
mp 1581 1902 4164
intro 4165
dne 4166
mp 1033 4161 4167
intro 4168
mp 1582 4169 1902
intro 4170
gen 4171
gen 4172
gen 4173
mp 1586 4117 4174
intro 4175
spec 589 5 1902
imp 1478 1480
imp 1659 4178
= 1479 606
imp 4180 89
imp 3084 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 1937 3938
imp 2346 4187
imp 4188 89
imp 4186 4189
imp 4190 89
imp 4191 89
imp 3050 4192
imp 4193 89
imp 4194 89
imp 3049 4195
imp 4196 89
imp 1630 1676
imp 4197 4198
all 4199
= 1479 613
imp 4201 89
imp 2806 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
= 2816 17
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 2032 4212
imp 2815 4213
imp 4214 89
imp 4207 4215
imp 4216 89
imp 4217 89
imp 2010 4218
imp 4219 89
imp 4220 89
imp 2774 4221
imp 4222 89
imp 2337 1930
imp 4223 4224
all 4225
all 4226
imp 2906 1481
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
= 2916 17
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 1077 4237
imp 2915 4238
imp 4239 89
imp 4232 4240
imp 4241 89
imp 4242 89
imp 1451 4243
imp 4244 89
imp 4245 89
imp 2875 4246
imp 4247 89
imp 2850 979
imp 4248 4249
all 4250
all 4251
all 4252
spec 1508 127 1902
spec 4253 112 4254
spec 4227 17 4255
spec 4200 5 4256
spec 4179 1 4257
mp 1502 4258 1902
mp 978 4259 1902
mp 979 4177 4260
intro 4261
intro 4262
gen 4263
intro 4264
gen 4265
gen 4266
gen 4267
gen 4268
mp 1561 4176 4269
intro 4270
imp 2024 1066
all 4272
imp 3054 1616
all 4274
all 4275
imp 4276 3073
imp 4277 89
imp 4278 89
imp 250 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 466
all 4288
imp 4289 3579
imp 3579 4289
imp 4291 89
imp 4290 4292
imp 4293 89
imp 1687 4294
imp 4273 4295
imp 1077 4296
imp 1641 4297
imp 2337 1676
all 4299
imp 3147 2323
all 4301
all 4302
imp 4303 3166
imp 4304 89
imp 4305 89
imp 250 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 2000
all 4315
imp 4316 3600
imp 3600 4316
imp 4318 89
imp 4317 4319
imp 4320 89
imp 2352 4321
imp 4300 4322
imp 1642 4323
imp 2346 4324
all 4325
all 4249
imp 3228 2792
all 4328
all 4329
imp 4330 3248
imp 4331 89
imp 4332 89
imp 250 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 591
all 4342
imp 4343 3618
imp 3618 4343
imp 4345 89
imp 4344 4346
imp 4347 89
imp 2821 4348
imp 4327 4349
imp 990 4350
imp 2815 4351
all 4352
all 4353
imp 1393 2892
all 4355
all 4356
imp 4357 1413
imp 4358 89
imp 4359 89
imp 250 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 591
all 4369
imp 4370 1430
imp 1430 4370
imp 4372 89
imp 4371 4373
imp 4374 89
imp 2921 4375
imp 3612 4376
imp 990 4377
imp 2915 4378
all 4379
all 4380
all 4381
spec 1443 127 1902
spec 4382 112 4383
spec 4354 17 4384
spec 4326 5 4385
spec 4298 1 4386
mp 1350 4387 1902
mp 990 4388 1902
imp 2713 4273
imp 2763 4300
all 4391
imp 2850 980
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 990 2821
imp 2815 4398
imp 4399 89
imp 4397 4400
imp 4401 89
imp 4402 89
imp 928 4403
imp 4404 89
imp 4405 89
imp 2836 4406
imp 4407 89
imp 4408 4327
all 4409
all 4410
spec 1514 127 1902
spec 4411 17 4412
spec 4392 5 4413
spec 4390 1 4414
mp 1539 4415 1902
mp 1383 4389 4416
imp 2713 2617
imp 2763 2738
all 4419
imp 4408 4399
all 4421
all 4422
spec 1519 127 1902
spec 4423 17 4424
spec 4420 5 4425
spec 4418 1 4426
mp 1539 4427 1902
mp 1350 4428 1902
mp 990 4429 1902
mp 1389 4417 4430
mp 1431 1902 1902
intro 4432
intro 4433
mp 1434 4431 4434
intro 4435
dne 4436
mp 1426 4437 1902
mp 1430 1902 4438
intro 4439
gen 4440
mp 1541 1902 4441
intro 4442
dne 4443
intro 4444
gen 4445
intro 4446
mp 1545 1902 4447
imp 1542 89
all 4449
imp 2273 89
all 4451
imp 4452 89
spec 1014 17 1902
spec 4453 1 4454
imp 1805 510
all 4456
mp 1432 1902 1902
intro 4458
intro 4459
mp 1434 4431 4460
intro 4461
dne 4462
imp 2766 2700
spec 4464 5 1902
spec 2714 1 1902
mp 1539 4466 1902
intro 4467
mp 2716 4465 4468
mp 1430 4463 4469
mp 1426 1902 4470
intro 4471
gen 4472
mp 1541 1902 4473
intro 4474
dne 4475
mp 4457 1902 4476
intro 4477
gen 4478
mp 4450 4455 4479
intro 4480
dne 4481
intro 4482
mp 1546 4448 4483
intro 4484
intro 4485
intro 4486
gen 4487
gen 4488
gen 4489
mp 1554 4271 4490
intro 4491
mp 989 1902 1902
mp 990 4493 1902
intro 4494
mp 998 4495 4066
intro 4496
mp 985 4497 4074
intro 4498
mp 1001 4499 4082
intro 4500
mp 928 4501 4090
intro 4502
mp 1004 4503 4098
intro 4504
mp 926 4505 4106
intro 4506
mp 1007 4507 1902
intro 4508
intro 4509
intro 4510
gen 4511
gen 4512
gen 4513
gen 4514
mp 1520 4492 4515
intro 4516
intro 4260
gen 4518
intro 4519
gen 4520
gen 4521
gen 4522
gen 4523
mp 1515 4517 4524
intro 4525
* 5 17
= 4527 127
imp 1454 1317
imp 4529 89
imp 4530 89
imp 250 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
= 308 1399
imp 4540 89
all 4541
imp 4542 89
+ 1404 127
= 17 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4543 4549
imp 4550 89
imp 4551 89
imp 1619 4552
imp 4553 89
imp 4554 89
imp 250 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 1630 104
imp 4563 4564
= 308 3059
imp 4566 89
all 4567
imp 4568 89
+ 3064 127
= 17 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4569 4575
imp 4576 89
imp 4577 89
imp 3057 4578
imp 4579 89
imp 4580 89
imp 250 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 3084 104
imp 4589 4590
all 4591
imp 2839 1216
imp 4593 89
imp 4594 89
imp 250 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 2850 104
imp 4603 4604
all 4605
all 4606
spec 1232 270 1902
spec 4607 112 4608
spec 4592 1 4609
spec 4565 5 4610
mp 1478 4611 1902
mp 4539 4612 1902
subst 1631 1 5 4613 1902
intro 4614
mp 1480 1902 1902
intro 4616
intro 4617
mp 1482 1902 4618
intro 4619
dne 4620
mp 1480 4615 4621
intro 4622
mp 1478 1902 1902
intro 4624
intro 4625
mp 1482 1902 4626
intro 4627
dne 4628
mp 1478 4623 4629
intro 4630
mp 1483 4631 1902
mp 4528 1902 4632
intro 4633
gen 4634
mp 1485 1902 4635
intro 4636
dne 4637
intro 4638
mp 1493 1902 1902
intro 4640
intro 4641
mp 1495 1902 4642
intro 4643
dne 4644
mp 1493 4639 4645
intro 4646
mp 1486 1902 1902
intro 4648
intro 4649
mp 1495 1902 4650
intro 4651
dne 4652
mp 1486 4647 4653
intro 4654
mp 1496 1902 1902
intro 4656
intro 4657
mp 1498 1902 4658
intro 4659
dne 4660
mp 1496 4655 4661
intro 4662
mp 1451 1902 1902
intro 4664
intro 4665
mp 1498 1902 4666
intro 4667
dne 4668
mp 1451 4663 4669
intro 4670
mp 1499 1902 1902
intro 4672
intro 4673
mp 1501 1902 4674
intro 4675
dne 4676
mp 1499 4671 4677
intro 4678
mp 1450 1902 1902
intro 4680
intro 4681
mp 1501 1902 4682
intro 4683
dne 4684
mp 1450 4679 4685
intro 4686
mp 1502 4687 1902
intro 4688
intro 4689
gen 4690
gen 4691
gen 4692
gen 4693
gen 4694
mp 1509 4526 4695
intro 4696
imp 1381 89
all 4698
imp 772 1616
all 4700
all 4701
imp 4702 866
imp 4703 89
imp 4704 89
imp 250 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
spec 1111 127 1902
spec 4716 5 4717
imp 4287 89
all 4719
imp 772 2323
all 4721
all 4722
imp 4723 866
imp 4724 89
imp 4725 89
imp 250 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
spec 1111 270 1902
spec 4737 127 4738
* 17 613
* 4740 1
= 4741 270
imp 4742 89
all 4743
imp 4744 89
* 17 112
= 4741 4746
imp 4747 89
all 4748
imp 4749 89
* 112 779
* 4751 1
= 4752 148
imp 4753 89
all 4754
imp 4755 89
imp 4756 2820
imp 990 4757
* 146 1
* 127 5
= 4759 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 1116
imp 1077 4765
all 4766
spec 1345 5 1902
spec 4767 606 4768
spec 4758 17 4769
= 270 1
subst 1022 5 0 1902 3953
spec 49 17 1902
subst 3956 0 5 4772 4773
= 1 4746
refl 4527
law 4776
subst 4775 4527 127 1902 4777
subst 4771 4527 0 4774 4778
mp 1598 1902 4779
intro 4780
mp 1781 4770 4781
= 4752 5
imp 4783 89
all 4784
imp 4785 89
subst 4786 127 4527 4778 1902
mp 4750 4782 4787
mp 3095 1902 4788
intro 4789
= 4741 5
imp 4791 89
all 4792
imp 4793 89
= 4752 17
imp 4795 89
all 4796
imp 4797 89
imp 1116 4786
imp 4798 4799
* 127 812
* 4801 1
= 4802 17
imp 4803 89
all 4804
imp 4805 89
= 4802 5
imp 4807 89
all 4808
imp 4809 89
imp 1116 4810
imp 4806 4811
all 4812
spec 1120 1122 1902
spec 4813 1 4814
spec 4800 127 4815
imp 2221 1616
all 4817
all 4818
s 4801
+ 4820 1
= 4821 2227
imp 4822 89
all 4823
imp 4824 89
+ 2232 4801
= 17 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4825 4831
imp 4832 89
imp 4833 89
imp 4819 4834
imp 4835 89
imp 4836 89
imp 250 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
= 308 606
imp 4846 89
all 4847
imp 4848 89
= 2418 613
imp 4850 89
all 4851
imp 4852 89
imp 2450 2323
all 4854
all 4855
* 270 1351
s 4857
+ 4858 1
= 4859 2456
imp 4860 89
all 4861
imp 4862 89
+ 2461 4857
= 17 4864
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 4863 4869
imp 4870 89
imp 4871 89
imp 4856 4872
imp 4873 89
imp 4874 89
imp 250 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4314 4786
imp 4883 4884
imp 4853 4885
+ 878 1
= 4887 779
imp 4888 89
all 4889
imp 4890 89
= 169 3232
imp 4892 89
all 4893
imp 4894 89
imp 4895 2792
all 4896
all 4897
s 2217
* 4899 5
s 4900
= 308 4901
imp 4902 89
all 4903
imp 4904 89
* 1 4901
+ 4906 127
= 17 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 4905 4912
imp 4913 89
imp 4914 89
imp 4898 4915
imp 4916 89
imp 4917 89
imp 250 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4341 1116
imp 4926 4927
imp 4891 4928
all 4929
+ 1397 1
= 4931 112
imp 4932 89
all 4933
imp 4934 89
s 1600
= 169 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 2892
all 4941
all 4942
s 2446
* 4944 5
s 4945
= 308 4946
imp 4947 89
all 4948
imp 4949 89
* 1 4946
+ 4951 127
= 17 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4950 4957
imp 4958 89
imp 4959 89
imp 4943 4960
imp 4961 89
imp 4962 89
imp 250 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 2950 1116
imp 4971 4972
imp 4935 4973
all 4974
all 4975
imp 1298 3329
all 4977
all 4978
imp 4979 1317
imp 4980 89
imp 4981 89
imp 250 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 3388 1116
imp 4990 4991
imp 132 4992
all 4993
all 4994
all 4995
spec 1335 606 1902
spec 4996 397 4997
spec 4976 270 4998
spec 4930 1122 4999
spec 4886 1 5000
= 1592 127
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
spec 3660 112 3661
mp 5006 5007 1902
mp 4849 5001 5008
imp 2013 1317
imp 5010 89
imp 5011 89
imp 250 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
* 112 1351
s 5021
+ 5022 1
= 5023 2456
imp 5024 89
all 5025
imp 5026 89
+ 2461 5021
= 17 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5027 5033
imp 5034 89
imp 5035 89
imp 4856 5036
imp 5037 89
imp 5038 89
imp 250 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 3122 5047
imp 772 2792
all 5049
all 5050
imp 5051 866
imp 5052 89
imp 5053 89
imp 250 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 882 2792
all 5063
all 5064
* 112 1600
s 5066
+ 5067 1
= 5068 891
imp 5069 89
all 5070
imp 5071 89
+ 896 5066
= 17 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5072 5078
imp 5079 89
imp 5080 89
imp 5065 5081
imp 5082 89
imp 5083 89
imp 250 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5062 5092
all 5093
spec 919 606 1902
spec 5094 112 5095
spec 5048 5 5096
mp 5020 5097 1902
mp 4845 5009 5098
mp 4287 5099 1902
mp 4794 4816 5100
spec 4315 1 1902
mp 4287 5102 1902
mp 466 5101 5103
mp 4745 4790 5104
intro 5105
imp 3122 1631
spec 5107 5 1902
mp 5020 5108 1902
mp 4528 5106 5109
mp 89 1902 5110
intro 5111
gen 5112
mp 4720 4739 5113
intro 5114
dne 5115
mp 89 1902 5116
intro 5117
gen 5118
mp 4699 4718 5119
intro 5120
dne 5121
intro 5122
dne 5123
intro 5124
mp 1431 1902 5125
imp 2024 89
all 5127
spec 4737 17 4738
= 70 270
imp 5130 89
all 5131
imp 5132 89
= 991 17
imp 5134 89
all 5135
imp 5136 89
imp 1116 995
imp 5137 5138
all 5139
spec 1120 5 1902
spec 5140 1 5141
spec 1118 127 5142
imp 4276 4578
imp 5144 89
imp 5145 89
imp 250 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
= 2301 270
imp 5155 89
all 5156
imp 5157 89
= 2418 3152
imp 5159 89
all 5160
imp 5161 89
+ 3157 270
= 17 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5162 5168
imp 5169 89
imp 5170 89
imp 4303 5171
imp 5172 89
imp 5173 89
imp 250 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 3122 1081
imp 5182 5183
imp 5158 5184
= 2769 606
imp 5186 89
all 5187
imp 5188 89
= 308 3234
imp 5190 89
all 5191
imp 5192 89
+ 3239 127
= 17 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5193 5199
imp 5200 89
imp 5201 89
imp 4330 5202
imp 5203 89
imp 5204 89
imp 250 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 3054 2792
all 5214
all 5215
imp 5216 3073
imp 5217 89
imp 5218 89
imp 250 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 1116
imp 5213 5228
imp 5189 5229
all 5230
= 2870 112
imp 5232 89
all 5233
imp 5234 89
= 169 2776
imp 5236 89
all 5237
imp 5238 89
imp 5239 2892
all 5240
all 5241
* 4936 5
s 5243
= 308 5244
imp 5245 89
all 5246
imp 5247 89
* 1 5244
+ 5249 127
= 17 5250
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
imp 5248 5255
imp 5256 89
imp 5257 89
imp 5242 5258
imp 5259 89
imp 5260 89
imp 250 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 4972
imp 5235 5270
all 5271
all 5272
spec 4996 270 4997
spec 5273 112 5274
spec 5231 5 5275
spec 5185 1 5276
mp 5005 5277 1902
mp 5154 5278 1902
mp 2024 5279 1902
mp 1116 5143 5280
spec 464 17 1902
spec 5107 1 1902
mp 2024 5283 1902
mp 1480 5282 5284
intro 5285
mp 466 5281 5286
mp 5133 1902 5287
intro 5288
gen 5289
mp 5128 5129 5290
intro 5291
dne 5292
intro 5293
gen 5294
intro 5295
mp 1432 5126 5296
intro 5297
intro 5298
intro 5299
intro 5300
intro 5301
gen 5302
gen 5303
gen 5304
gen 5305
gen 5306
mp 1444 4697 5307
intro 5308
spec 357 1 1902
= 127 193
imp 5311 89
all 5312
spec 198 112 1902
mp 1077 5314 1902
= 148 17
* 148 193
= 5317 220
* 146 193
* 112 193
= 5319 5320
= 146 112
imp 5321 5322
* 1256 193
= 5324 221
= 1256 5
imp 5325 5326
all 5327
spec 229 148 1902
spec 5328 17 5329
spec 5323 1 5330
= 4759 355
* 146 270
= 5333 1
* 127 112
* 5335 5
* 17 127
* 270 127
* 5338 17
= 5339 1
* 1 270
= 1384 5341
spec 66 127 1902
spec 5342 17 5343
subst 5340 146 5337 5344 1902
* 112 127
* 5 5346
= 1 5339
* 5346 5
* 127 270
* 5350 17
= 5351 1
* 5 127
* 112 5353
* 17 270
* 127 5355
= 5356 1
* 5 112
* 5358 127
* 5337 1
* 17 991
= 5360 5361
* 148 1
* 112 59
= 5363 5364
all 5365
spec 86 5 1902
spec 5366 112 5367
spec 5362 127 5368
* 148 127
= 5333 5341
= 991 3178
spec 66 112 1902
spec 5372 5 5373
refl 5370
law 5375
subst 5371 148 5358 5374 5376
= 1 5333
* 127 70
= 4759 5379
* 270 5
* 5381 1
* 270 59
= 5382 5383
all 5384
spec 86 112 1902
spec 5385 5 5386
spec 5380 127 5387
subst 5378 5370 5354 5388 5376
subst 5357 5370 5359 5377 5389
subst 5357 5359 5347 5369 5390
* 112 4760
* 270 17
* 127 5393
= 5394 991
spec 5342 5 5343
refl 5392
law 5397
subst 5395 4760 5353 5396 5398
* 5350 1
* 127 1384
= 5400 5401
spec 5385 127 5386
spec 5402 5 5403
subst 5352 5392 5354 5399 5404
subst 5352 5354 5347 5391 5405
= 5339 1479
spec 5342 112 5343
refl 5336
law 5409
subst 5407 5335 5346 5408 5410
subst 5340 5349 5347 5406 5411
subst 5348 5336 5347 5412 5410
subst 5334 5359 5347 5369 5377
subst 5334 5347 5336 5413 5414
subst 5334 5336 5337 5345 5415
subst 5332 127 193 1902 5416
mp 5318 5331 5417
mp 5316 1902 5418
intro 5419
gen 5420
mp 5313 5315 5421
intro 5422
dne 5423
mp 1113 5310 5424
intro 5425
mp 359 1902 5426
intro 5427
gen 5428
mp 1340 1902 5429
intro 5430
dne 5431
intro 5432
intro 5433
gen 5434
gen 5435
gen 5436
mp 1346 5309 5437
intro 5438
spec 4737 1 4738
= 991 112
imp 5441 89
all 5442
imp 5443 89
= 2418 1399
imp 5445 89
all 5446
imp 5447 89
+ 1404 270
= 17 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 5448 5454
imp 5455 89
imp 5456 89
imp 1619 5457
imp 5458 89
imp 5459 89
imp 250 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
* 606 112
s 5469
+ 5470 1
= 5471 1399
imp 5472 89
all 5473
imp 5474 89
+ 1404 5469
= 17 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5475 5481
imp 5482 89
imp 5483 89
imp 1619 5484
imp 5485 89
imp 5486 89
imp 250 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
* 613 127
s 5496
+ 5497 1
= 5498 3059
imp 5499 89
all 5500
imp 5501 89
+ 3064 5496
= 17 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5502 5508
imp 5509 89
imp 5510 89
imp 3057 5511
imp 5512 89
imp 5513 89
imp 250 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
= 4760 1
imp 3084 5523
imp 5522 5524
= 308 3152
imp 5526 89
all 5527
imp 5528 89
+ 3157 127
= 17 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5529 5535
imp 5536 89
imp 5537 89
imp 3150 5538
imp 5539 89
imp 5540 89
imp 250 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 3177 104
imp 5549 5550
all 5551
imp 2939 1216
imp 5553 89
imp 5554 89
imp 250 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 2950 104
imp 5563 5564
all 5565
all 5566
spec 1232 606 1902
spec 5567 127 5568
spec 5552 355 5569
spec 5525 17 5570
imp 605 2323
all 5572
all 5573
= 5498 2532
imp 5575 89
all 5576
imp 5577 89
+ 2537 5496
= 17 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5578 5584
imp 5585 89
imp 5586 89
imp 5574 5587
imp 5588 89
imp 5589 89
imp 250 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
+ 1600 613
= 169 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 2323
all 5604
all 5605
* 613 112
s 5607
+ 5608 1
+ 812 270
s 5610
* 5611 5
s 5612
= 5609 5613
imp 5614 89
all 5615
imp 5616 89
* 1 5613
+ 5618 5607
= 17 5619
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
imp 5617 5624
imp 5625 89
imp 5626 89
imp 5606 5627
imp 5628 89
imp 5629 89
imp 250 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 2337 5638
+ 2307 606
= 169 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 2792
all 5645
all 5646
* 779 112
s 5648
+ 5649 1
+ 1351 127
s 5651
* 5652 5
s 5653
= 5650 5654
imp 5655 89
all 5656
imp 5657 89
* 1 5654
+ 5659 5648
= 17 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5658 5665
imp 5666 89
imp 5667 89
imp 5647 5668
imp 5669 89
imp 5670 89
imp 250 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5062 5679
all 5680
= 4887 3059
imp 5682 89
all 5683
imp 5684 89
+ 3064 606
= 17 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5685 5691
imp 5692 89
imp 5693 89
imp 4276 5694
imp 5695 89
imp 5696 89
imp 250 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 772 2892
all 5706
all 5707
imp 5708 866
imp 5709 89
imp 5710 89
imp 250 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
+ 2776 606
= 169 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 2892
all 5725
all 5726
+ 1600 127
s 5728
* 5729 5
s 5730
= 1258 5731
imp 5732 89
all 5733
imp 5734 89
* 1 5731
+ 5736 1256
= 17 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5735 5742
imp 5743 89
imp 5744 89
imp 5727 5745
imp 5746 89
imp 5747 89
imp 250 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5719 5756
all 5757
all 5758
imp 4314 5759
imp 772 3329
all 5761
all 5762
imp 5763 866
imp 5764 89
imp 5765 89
imp 250 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 1252 3329
all 5775
all 5776
imp 5777 1276
imp 5778 89
imp 5779 89
imp 250 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5774 5788
all 5789
all 5790
imp 5062 5791
all 5792
spec 1293 606 1902
spec 5793 270 5794
spec 5760 112 5795
mp 5705 5796 1902
spec 5681 5 5797
spec 5639 1 5798
mp 4713 5799 1902
subst 5598 569 127 1902 5800
mp 5495 5571 5801
mp 5468 5802 1902
= 355 355
= 991 4760
imp 5805 89
spec 5806 1 1902
refl 355
law 5808
mp 5804 5807 5809
intro 5810
subst 1388 355 17 5803 5811
mp 5444 1902 5812
intro 5813
gen 5814
mp 4715 5440 5815
intro 5816
dne 5817
mp 359 1902 5818
intro 5819
gen 5820
mp 131 1902 5821
intro 5822
dne 5823
intro 5824
intro 5825
intro 5826
gen 5827
gen 5828
gen 5829
gen 5830
gen 5831
mp 1336 5439 5832
intro 5833
imp 882 948
all 5835
all 5836
imp 5837 1180
imp 5838 89
imp 5839 89
imp 250 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
+ 779 878
= 169 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 948
all 5854
all 5855
+ 606 307
s 5857
* 5858 5
s 5859
= 1258 5860
imp 5861 89
all 5862
imp 5863 89
* 1 5860
+ 5865 1256
= 17 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5864 5871
imp 5872 89
imp 5873 89
imp 5856 5874
imp 5875 89
imp 5876 89
imp 250 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5848 5885
all 5886
imp 1289 5887
all 5888
imp 254 1051
all 5890
all 5891
imp 5892 1153
imp 5893 89
imp 5894 89
imp 250 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
+ 613 0
= 169 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 1051
all 5909
all 5910
s 5335
+ 5912 1
+ 270 0
s 5914
* 5915 5
s 5916
= 5913 5917
imp 5918 89
all 5919
imp 5920 89
* 1 5917
+ 5922 5335
= 17 5923
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
imp 5921 5928
imp 5929 89
imp 5930 89
imp 5911 5931
imp 5932 89
imp 5933 89
imp 250 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5903 5942
all 5943
ind 1289
+ 779 0
= 169 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 948
all 5951
all 5952
+ 606 0
s 5954
* 5955 5
s 5956
= 754 5957
imp 5958 89
all 5959
imp 5960 89
* 1 5957
+ 5962 112
= 17 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 5961 5968
imp 5969 89
imp 5970 89
imp 5953 5971
imp 5972 89
imp 5973 89
imp 250 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
= 1 69
= 70 17
imp 254 948
all 5985
all 5986
imp 5987 1153
imp 5988 89
imp 5989 89
imp 250 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 1020
spec 1166 112 1902
spec 5999 1 6000
mp 5903 6001 1902
refl 1
law 6003
subst 1786 1 51 6002 6004
spec 53 5 1902
subst 5984 51 1 6005 6006
refl 59
law 6008
subst 5983 59 5 6007 6009
= 1 2571
refl 2569
law 6012
subst 6011 2569 17 2575 6013
subst 2557 17 2569 6014 1902
subst 5982 5 59 6010 6015
intro 6016
gen 6017
mp 5944 5945 6018
= 5 5341
imp 6020 89
imp 1381 6021
imp 6022 89
imp 6023 89
all 6024
imp 2178 1367
all 6026
all 6027
imp 6028 2198
imp 6029 89
imp 6030 89
imp 250 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
* 1 606
= 5 6040
imp 6041 89
imp 2024 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6039 6047
imp 882 1616
all 6049
all 6050
imp 6051 1180
imp 6052 89
imp 6053 89
imp 250 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
* 1 613
= 5 6063
imp 6064 89
imp 2337 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6062 6070
all 6071
spec 1202 127 1902
spec 6072 5 6073
spec 6048 1 6074
mp 5848 6075 1902
+ 812 1397
= 169 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 1367
all 6082
all 6083
* 606 127
s 6085
+ 6086 1
+ 613 652
s 6088
* 6089 5
s 6090
= 6087 6091
imp 6092 89
all 6093
imp 6094 89
* 1 6091
+ 6096 6085
= 17 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6095 6102
imp 6103 89
imp 6104 89
imp 6084 6105
imp 6106 89
imp 6107 89
imp 250 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
+ 1351 2217
= 169 6117
imp 6118 89
all 6119
imp 6120 89
imp 6121 1616
all 6122
all 6123
s 5849
* 6125 5
s 6126
= 754 6127
imp 6128 89
all 6129
imp 6130 89
* 1 6127
+ 6132 112
= 17 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6131 6138
imp 6139 89
imp 6140 89
imp 6124 6141
imp 6142 89
imp 6143 89
imp 250 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
* 355 270
* 4760 606
= 6154 1
* 112 5341
* 127 1122
= 6157 991
subst 1022 5 5341 1902 3953
refl 6156
law 6160
subst 6158 5341 5 6159 6161
* 1 886
= 1 6157
= 6157 1
* 1192 270
* 5353 1
* 5 991
= 6167 6168
spec 86 1 1902
spec 85 112 6170
spec 6169 270 6171
= 6154 6040
spec 5372 1 5373
refl 6153
law 6175
subst 6173 355 1192 6174 6176
= 1 6154
* 4760 1
* 127 59
= 6179 6180
spec 5385 1 5386
spec 6181 270 6182
subst 6178 6153 6156 6183 6176
subst 6165 6153 6166 6177 6184
subst 6165 6166 6163 6172 6185
subst 6164 6156 6163 6186 6161
subst 6155 6166 6163 6172 6177
subst 6155 6163 6156 6187 6188
subst 6155 6156 148 6162 6189
imp 605 1616
all 6191
all 6192
* 5496 812
s 6194
+ 6195 1
= 6196 2532
imp 6197 89
all 6198
imp 6199 89
+ 2537 6194
= 17 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6200 6206
imp 6207 89
imp 6208 89
imp 6193 6209
imp 6210 89
imp 6211 89
imp 250 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
s 133
+ 127 168
+ 270 112
s 6223
= 6224 1
+ 17 127
+ 51 6226
+ 270 397
= 1 6228
= 6228 1
+ 127 2561
+ 51 112
+ 270 6232
= 6233 1
+ 51 133
+ 51 6223
= 6236 313
+ 1 270
= 1445 6238
spec 15 127 1902
spec 6239 17 6240
refl 6235
law 6242
subst 6237 133 6226 6241 6243
+ 270 313
+ 51 1445
= 6245 6246
+ 606 8
+ 5 1592
= 6248 6249
all 6250
spec 34 127 1902
spec 6251 51 6252
spec 6247 17 6253
subst 6234 6235 6227 6244 6254
= 6228 1445
refl 6222
law 6257
subst 6256 168 2561 2585 6258
subst 6230 6231 6227 6255 6259
subst 6229 6222 6227 6260 6258
+ 6226 51
+ 112 270
+ 6263 51
= 6264 1
+ 51 127
+ 17 6266
+ 112 313
+ 51 113
= 6268 6269
+ 127 8
+ 5 128
= 6271 6272
all 6273
spec 34 17 1902
spec 6274 51 6275
spec 6270 127 6276
+ 17 1839
+ 112 1965
= 6279 113
spec 6239 51 6240
refl 6278
law 6282
subst 6280 1839 6266 6281 6283
+ 6263 1
+ 112 1445
= 6285 6286
+ 127 5
+ 6288 1
= 6289 6271
all 6290
spec 23 17 1902
spec 6291 127 6292
spec 6287 51 6293
subst 6265 6278 6267 6284 6294
subst 6265 6267 6227 6277 6295
s 6226
= 1 6264
+ 6226 0
s 6299
+ 6263 0
s 6301
= 6302 193
add0 6226
law 6304
refl 6300
law 6306
subst 6303 6299 6226 6305 6307
addS 6226 0
law 6309
subst 6265 6300 6297 6308 6310
refl 6262
law 6312
subst 6298 6262 6297 6311 6313
= 6224 193
refl 6221
law 6316
subst 6315 133 6226 6241 6317
subst 6225 6297 6262 6314 6318
subst 6225 6262 6227 6296 6319
subst 6225 6227 6222 6261 6320
+ 812 613
= 169 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 1367
all 6327
all 6328
+ 613 270
s 6330
* 6331 5
s 6332
= 5471 6333
imp 6334 89
all 6335
imp 6336 89
* 1 6333
+ 6338 5469
= 17 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 6337 6344
imp 6345 89
imp 6346 89
imp 6329 6347
imp 6348 89
imp 6349 89
imp 250 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
+ 1351 779
= 169 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 1616
all 6364
all 6365
s 1248
* 6367 5
s 6368
= 754 6369
imp 6370 89
all 6371
imp 6372 89
* 1 6369
+ 6374 112
= 17 6375
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 6373 6380
imp 6381 89
imp 6382 89
imp 6366 6383
imp 6384 89
imp 6385 89
imp 250 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
s 6359
= 169 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 1616
all 6400
all 6401
* 112 812
s 6403
+ 6404 1
s 6367
* 6406 5
s 6407
= 6405 6408
imp 6409 89
all 6410
imp 6411 89
* 1 6408
+ 6413 6403
= 17 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
imp 6421 89
imp 6402 6422
imp 6423 89
imp 6424 89
imp 250 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6394 6433
imp 882 2323
all 6435
all 6436
= 5023 891
imp 6438 89
all 6439
imp 6440 89
+ 896 5021
= 17 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6441 6447
imp 6448 89
imp 6449 89
imp 6437 6450
imp 6451 89
imp 6452 89
imp 250 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 4734 6461
all 6462
spec 919 270 1902
spec 6463 133 6464
spec 6434 355 6465
= 5609 6369
imp 6467 89
all 6468
imp 6469 89
+ 6374 5607
= 17 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6470 6476
imp 6477 89
imp 6478 89
imp 6366 6479
imp 6480 89
imp 6481 89
imp 250 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 2024 6490
spec 6491 1 1902
mp 1381 6492 1902
mp 6358 6466 6493
subst 6220 6221 6222 6321 6494
subst 6152 6153 148 6190 6495
intro 6496
mp 6020 1902 1902
intro 6498
intro 6499
mp 6022 1902 6500
intro 6501
dne 6502
mp 6020 6497 6503
intro 6504
mp 1381 1902 1902
intro 6506
intro 6507
mp 6022 1902 6508
intro 6509
dne 6510
mp 1381 6505 6511
intro 6512
mp 6023 6513 1902
mp 6116 1902 6514
intro 6515
gen 6516
mp 6025 6076 6517
intro 6518
dne 6519
intro 6520
gen 6521
intro 6522
gen 6523
mp 5889 6019 6524
intro 6525
gen 6526
gen 6527
gen 6528
mp 1294 5834 6529
intro 6530
imp 2209 104
imp 2417 6532
all 6533
all 6534
imp 1231 6535
all 6536
imp 254 862
all 6538
all 6539
= 308 237
imp 6541 89
all 6542
imp 6543 89
+ 242 127
= 17 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 6544 6550
imp 6551 89
imp 6552 89
imp 6540 6553
imp 6554 89
imp 6555 89
imp 250 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6540 1153
imp 6565 89
imp 6566 89
imp 250 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 104
imp 6564 6576
all 6577
all 6578
ind 1231
imp 5903 1020
spec 1166 17 1902
spec 6581 1 6582
mp 6575 6583 1902
subst 1786 1 51 6584 6004
spec 6581 5 6582
mp 6564 6586 1902
subst 2443 51 1 6585 6587
intro 6588
intro 6589
gen 6590
gen 6591
mp 6579 6580 6592
= 17 3178
imp 6594 89
imp 1805 6595
imp 6596 89
imp 6597 89
all 6598
imp 1424 6021
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 2252 6604
imp 882 1367
all 6606
all 6607
imp 6608 1180
imp 6609 89
imp 6610 89
imp 250 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 1675 6042
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6619 6624
all 6625
spec 1202 112 1902
spec 6626 17 6627
spec 6605 5 6628
mp 2417 6629 1902
= 17 5341
imp 6631 89
imp 1424 6632
imp 6633 89
imp 6634 89
all 6635
= 308 2227
imp 6637 89
all 6638
imp 6639 89
+ 2232 127
= 17 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6640 6646
imp 6647 89
imp 6648 89
imp 2224 6649
imp 6650 89
imp 6651 89
imp 250 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 4287 6042
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 2505 6665
spec 6072 112 6073
spec 6666 5 6667
mp 6660 6668 1902
* 17 606
= 6670 1
mp 6631 1902 1902
intro 6672
intro 6673
mp 6633 1902 6674
intro 6675
dne 6676
refl 17
law 6678
subst 1749 17 5341 6677 6679
= 6670 6040
imp 1396 4552
imp 6682 89
imp 6683 89
imp 250 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
= 2418 3059
imp 6693 89
all 6694
imp 6695 89
+ 3064 270
= 17 6697
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 6696 6702
imp 6703 89
imp 6704 89
imp 4276 6705
imp 6706 89
imp 6707 89
imp 250 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 4287 2443
imp 6716 6717
imp 4303 5538
imp 6719 89
imp 6720 89
imp 250 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 4314 104
imp 6729 6730
all 6731
spec 6732 5 1902
spec 6718 1 6733
= 112 271
imp 6735 89
imp 6692 6736
mp 6692 1902 1902
intro 6738
intro 6739
mp 6737 1902 6740
intro 6741
dne 6742
mp 6692 6734 6743
mp 1424 1902 1902
intro 6745
intro 6746
mp 6633 1902 6747
intro 6748
dne 6749
mp 1424 6744 6750
refl 271
law 6752
subst 6681 5 1 6751 6753
subst 6671 5341 17 6680 6754
mp 6735 1902 1902
intro 6756
intro 6757
mp 6737 1902 6758
intro 6759
dne 6760
subst 3559 271 17 6755 6761
mp 3025 1902 6762
intro 6763
gen 6764
mp 6636 6669 6765
intro 6766
dne 6767
mp 37 1902 6768
intro 6769
gen 6770
mp 6599 6630 6771
intro 6772
dne 6773
intro 6774
intro 6775
gen 6776
gen 6777
intro 6778
gen 6779
mp 6537 6593 6780
gen 6781
mp 1233 6531 6782
intro 6783
imp 6599 89
= 112 5341
imp 6786 89
imp 1424 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
* 652 17
s 6793
= 7 6794
imp 6795 89
all 6796
imp 6797 89
* 1 6794
+ 6799 5
= 112 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6798 6805
imp 6806 89
imp 6807 89
all 6808
= 270 262
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 260 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
all 6819
spec 434 5 1902
spec 6820 1 6821
spec 432 112 6822
= 127 6040
imp 6824 89
imp 4287 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
spec 6828 1 1902
= 127 243
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 241 6836
imp 6837 89
= 606 262
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 260 6843
imp 6844 89
= 606 940
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 939 6850
imp 6851 89
imp 6845 6852
imp 1298 6853
all 6854
all 6855
= 169 1303
imp 6857 89
all 6858
imp 6859 89
+ 1308 17
= 127 6861
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 6860 6866
imp 6867 89
imp 6868 89
imp 6856 6869
imp 6870 89
imp 6871 89
imp 6838 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
spec 1422 17 1902
* 51 17
s 6879
= 235 6880
imp 6881 89
all 6882
imp 6883 89
* 1 6880
+ 6885 51
= 112 6886
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 6884 6891
imp 6892 89
* 274 127
s 6894
= 1038 6895
imp 6896 89
all 6897
imp 6898 89
* 1 6895
+ 6900 1036
= 270 6901
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
imp 6899 6906
imp 6907 89
imp 836 6908
imp 932 6909
all 6910
all 6911
imp 6912 6808
imp 6913 89
imp 6914 89
imp 6893 6915
imp 6916 89
spec 6875 5 1902
mp 6893 1902 1902
= 754 2217
imp 6920 89
all 6921
imp 6922 89
= 7 478
imp 6924 89
all 6925
imp 6926 89
* 1 478
+ 6928 5
= 606 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6927 6934
imp 6935 89
s 397
* 6937 270
s 6938
= 935 6939
imp 6940 89
all 6941
imp 6942 89
* 1 6939
+ 6944 933
= 606 6945
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 6943 6950
imp 6951 89
imp 6936 6952
imp 6923 6953
* 274 606
s 6955
= 1354 6956
imp 6957 89
all 6958
imp 6959 89
* 1 6956
+ 6961 1352
= 613 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6960 6967
imp 6968 89
imp 622 6969
imp 2450 6970
all 6971
spec 6972 5 1902
spec 6954 1 6973
= 2301 1397
imp 6975 89
all 6976
imp 6977 89
= 754 779
imp 6979 89
all 6980
imp 6981 89
= 2769 5
imp 6983 89
all 6984
imp 6985 89
imp 6986 2173
imp 6982 6987
= 308 17
imp 6989 89
all 6990
imp 6991 89
imp 108 2282
imp 6992 6993
all 6994
spec 125 6 1902
spec 6995 606 6996
spec 6988 878 6997
mp 932 6998 1902
spec 102 606 1902
mp 6978 6999 7000
mp 2178 6974 7001
mp 836 7002 1902
intro 7003
intro 7004
gen 7005
gen 7006
mp 6912 1902 7007
mp 6807 7008 1902
intro 7009
mp 6914 6919 7010
intro 7011
mp 6917 6918 7012
intro 7013
mp 6877 6878 7014
intro 7015
mp 1424 1902 7016
* 2182 17
s 7018
= 1124 7019
imp 7020 89
all 7021
imp 7022 89
* 1 7019
+ 7024 1122
= 112 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7023 7030
imp 7031 89
= 308 7019
imp 7033 89
all 7034
imp 7035 89
+ 7024 127
= 112 7037
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 7036 7042
imp 7043 89
* 2225 112
s 7045
= 2418 7046
imp 7047 89
all 7048
imp 7049 89
* 1 7046
+ 7051 270
= 127 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
imp 7050 7057
imp 7058 89
= 7 7046
imp 7060 89
all 7061
imp 7062 89
+ 7051 5
= 127 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 7063 7069
imp 7070 89
imp 7071 3559
imp 7059 7072
* 2454 127
s 7074
= 169 7075
imp 7076 89
all 7077
imp 7078 89
* 1 7075
+ 7080 17
= 270 7081
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 7079 7086
imp 7087 89
= 7 7075
imp 7089 89
all 7090
imp 7091 89
+ 7080 5
= 270 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7092 7098
imp 7099 89
imp 7100 104
imp 7088 7101
all 7102
= 169 478
imp 7104 89
all 7105
imp 7106 89
+ 6928 17
= 606 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7107 7113
imp 7114 89
imp 6936 104
imp 7115 7116
all 7117
all 7118
= 613 556
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 554 7124
imp 7125 89
= 613 706
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 705 7131
imp 7132 89
imp 7133 104
imp 7126 7134
all 7135
all 7136
all 7137
spec 719 17 1902
spec 7138 5 7139
spec 7119 307 7140
spec 7103 112 7141
spec 7073 5341 7142
mp 7044 7143 1902
= 2418 652
imp 7145 89
all 7146
imp 7147 89
= 4887 878
imp 7149 89
all 7150
imp 7151 89
* 878 112
s 7153
= 7 7154
imp 7155 89
all 7156
imp 7157 89
* 1 7154
+ 7159 5
= 127 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7158 7165
imp 7166 89
= 849 7046
imp 7168 89
all 7169
imp 7170 89
+ 7051 847
= 127 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 7171 7177
imp 7178 89
imp 7167 7179
imp 7152 7180
imp 2178 6909
all 7182
spec 7183 127 1902
spec 7181 1 7184
spec 92 307 1902
mp 7148 7185 7186
mp 6807 7187 1902
mp 7032 7144 7188
mp 6786 7017 7189
intro 7190
mp 6789 6831 7191
intro 7192
mp 6830 1902 7193
intro 7194
gen 7195
mp 6809 6823 7196
intro 7197
dne 7198
intro 7199
mp 1179 1902 1902
intro 7201
intro 7202
mp 1181 1902 7203
intro 7204
dne 7205
mp 1179 7200 7206
intro 7207
mp 885 1902 1902
intro 7209
intro 7210
mp 1181 1902 7211
intro 7212
dne 7213
mp 885 7208 7214
intro 7215
mp 1182 1902 1902
intro 7217
intro 7218
mp 1184 1902 7219
intro 7220
dne 7221
mp 1182 7216 7222
intro 7223
mp 250 1902 1902
intro 7225
intro 7226
mp 1184 1902 7227
intro 7228
dne 7229
mp 250 7224 7230
intro 7231
mp 1185 7232 1902
mp 6792 1902 7233
intro 7234
gen 7235
mp 1187 1902 7236
intro 7237
dne 7238
mp 6785 1902 7239
intro 7240
gen 7241
mp 1190 1902 7242
intro 7243
dne 7244
intro 7245
gen 7246
gen 7247
gen 7248
mp 1203 6784 7249
intro 7250
= 5 51
= 17 51
= 308 6880
imp 7254 89
all 7255
imp 7256 89
+ 6885 127
= 112 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 7257 7263
imp 7264 89
= 7 6880
imp 7266 89
all 7267
imp 7268 89
+ 6885 5
= 112 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 7269 7275
imp 7276 89
= 112 1
imp 7277 7278
imp 7265 7279
* 51 112
s 7281
= 169 7282
imp 7283 89
all 7284
imp 7285 89
* 1 7282
+ 7287 17
= 127 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7286 7293
imp 7294 89
= 7 7282
imp 7296 89
all 7297
imp 7298 89
+ 7287 5
= 127 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7299 7305
imp 7306 89
imp 7307 104
imp 7295 7308
all 7309
= 606 556
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
imp 554 7315
imp 7316 89
= 606 706
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 705 7322
imp 7323 89
imp 7324 104
imp 7317 7325
all 7326
all 7327
all 7328
spec 719 5 1902
spec 7329 1 7330
spec 717 0 7331
spec 7310 17 7332
spec 7280 51 7333
mp 1152 7334 1902
mp 250 7335 1902
intro 7336
mp 1152 1902 1902
intro 7338
intro 7339
mp 1154 1902 7340
intro 7341
dne 7342
mp 1152 7337 7343
intro 7344
mp 1140 1902 1902
intro 7346
intro 7347
mp 1154 1902 7348
intro 7349
dne 7350
mp 1140 7345 7351
intro 7352
mp 1155 1902 1902
intro 7354
intro 7355
mp 1157 1902 7356
intro 7357
dne 7358
mp 1155 7353 7359
intro 7360
mp 1157 1902 7227
intro 7362
dne 7363
mp 250 7361 7364
intro 7365
mp 1158 7366 1902
mp 7253 1902 7367
intro 7368
gen 7369
mp 1160 1902 7370
intro 7371
dne 7372
mp 7252 1902 7373
intro 7374
gen 7375
mp 1163 1902 7376
intro 7377
dne 7378
intro 7379
gen 7380
gen 7381
mp 1167 7251 7382
intro 7383
= 1384 112
imp 7385 89
all 7386
imp 7387 89
= 6180 17
spec 7386 59 1902
* 270 69
= 7391 1
* 5393 5
= 7393 1
= 7393 64
refl 6179
law 7396
subst 7395 4760 112 1902 7397
subst 7394 355 17 1902 7398
= 1 7393
* 5393 1
* 270 70
= 7401 7402
* 606 5
* 7404 1
* 606 59
= 7405 7406
all 7407
spec 86 127 1902
spec 7408 5 7409
spec 7403 1 7410
subst 7400 6179 6180 7411 7397
subst 7392 6179 17 7399 7412
mp 7389 7390 7413
intro 7414
mp 7388 1902 7415
intro 7416
gen 7417
mp 358 1902 7418
intro 7419
dne 7420
mp 5137 1902 7421
intro 7422
gen 7423
mp 358 1902 7424
intro 7425
dne 7426
intro 7427
intro 7428
gen 7429
gen 7430
gen 7431
mp 1121 7384 7432
intro 7433
imp 1191 89
all 7435
imp 7436 89
imp 1110 7437
all 7438
imp 1164 89
all 7440
imp 7441 89
ind 1110
spec 7440 51 1902
spec 305 1 1902
mp 305 7444 7445
intro 7446
mp 7442 7443 7447
imp 2209 89
all 7449
imp 7450 89
spec 7449 1479 1902
* 112 606
s 7453
+ 7454 1
= 7455 2184
imp 7456 89
all 7457
imp 7458 89
+ 2189 7453
= 17 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7459 7465
imp 7466 89
imp 7467 89
imp 2181 7468
imp 7469 89
imp 7470 89
imp 250 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 1065 7479
* 112 613
s 7481
+ 7482 1
= 7483 891
imp 7484 89
all 7485
imp 7486 89
+ 896 7481
= 17 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7487 7493
imp 7494 89
imp 7495 89
imp 5837 7496
imp 7497 89
imp 7498 89
imp 250 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 1247 7507
all 7508
spec 919 17 1902
spec 7509 5 7510
spec 7480 1 7511
mp 877 7512 1902
mp 916 7452 7513
intro 7514
mp 7451 1902 7515
intro 7516
gen 7517
mp 1109 1902 7518
intro 7519
dne 7520
intro 7521
gen 7522
mp 7439 7448 7523
gen 7524
mp 1112 7434 7525
intro 7526
imp 1792 89
= 25 51
imp 7529 89
all 7530
imp 7531 89
imp 7532 1562
imp 927 1562
imp 6575 980
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 1116 89
imp 990 7540
imp 1019 7541
imp 7542 89
imp 7539 7543
imp 7544 89
imp 7545 89
imp 7534 7546
imp 7547 89
imp 7548 89
imp 7533 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 1792 7554
imp 7528 1562
imp 7556 89
imp 7555 7557
imp 7558 89
spec 1103 0 1902
mp 1792 1902 1902
intro 7561
dne 7562
intro 7563
mp 7555 1902 7564
intro 4119
mp 7556 7565 7566
intro 7567
mp 7559 7560 7568
intro 7569
mp 1105 1902 7570
intro 7571
imp 1096 89
all 7573
spec 1014 1 1902
spec 1013 5 7575
imp 978 1677
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
imp 7581 1813
imp 7582 89
imp 7583 89
imp 1661 7584
imp 7585 89
imp 7586 89
imp 926 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 1755 7592
imp 1826 191
imp 7594 89
imp 7593 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
spec 7598 1 1902
intro 1902
mp 1097 1902 7602
mp 1028 1902 1902
intro 7604
dne 7605
intro 7606
mp 1099 7603 7607
intro 7608
mp 1102 7601 7609
intro 7610
mp 7600 1902 7611
intro 7612
gen 7613
mp 7574 7576 7614
intro 7615
dne 7616
mp 1105 1902 7617
intro 7618
mp 7528 7572 7619
intro 7620
dne 7621
gen 7622
gen 7623
mp 1107 7527 7624
intro 7625
imp 4450 89
spec 1014 5 1902
spec 7627 1 7628
imp 1742 89
all 7630
imp 7631 89
imp 1698 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
spec 7636 5 1902
spec 1724 1 1902
mp 1007 7640 1902
intro 7641
mp 1726 7639 7642
intro 7643
mp 7638 1902 7644
intro 7645
gen 7646
mp 1009 1902 7647
intro 7648
dne 7649
mp 7632 1902 7650
intro 7651
gen 7652
mp 1012 7629 7653
intro 7654
dne 7655
gen 7656
gen 7657
mp 1015 7626 7658
intro 7659
imp 334 7627
all 7661
all 7662
= 7 6
imp 7664 89
all 7665
imp 7666 89
= 7 168
imp 7668 89
all 7669
imp 7670 89
imp 7671 7627
imp 334 4453
all 7673
spec 7674 193 1902
spec 7672 1 7675
spec 92 193 1902
mp 7667 7676 7677
gen 7678
intro 7679
all 7672
imp 7662 7681
all 7682
= 7 0
imp 7684 89
all 7685
imp 7686 89
imp 7687 1013
all 7688
ind 7662
spec 181 1 1902
imp 97 186
imp 254 7692
= 754 17
imp 7694 89
all 7695
imp 7696 89
imp 108 2173
imp 7697 7698
all 7699
spec 125 193 1902
spec 7700 0 7701
spec 7693 1 7702
mp 7687 7703 1902
spec 97 1 1902
mp 97 7704 7705
mp 180 7691 7706
intro 7707
dne 7708
intro 7709
gen 7710
mp 7689 7690 7711
imp 1032 89
imp 924 1562
imp 925 1562
= 64 17
imp 7716 89
imp 5998 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 1781 996
imp 989 7723
imp 7724 89
imp 7722 7725
imp 7726 89
imp 7727 89
imp 7715 7728
imp 7729 89
imp 7730 89
imp 7714 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
spec 4449 0 1902
imp 1032 1562
imp 191 1562
= 64 5
imp 7740 89
imp 5903 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 192 1082
imp 1076 7747
imp 7748 89
imp 7746 7749
imp 7750 89
imp 7751 89
imp 7739 7752
imp 7753 89
imp 7754 89
imp 7738 7755
imp 7756 89
spec 7734 1 1902
mp 7738 1902 7566
mp 7739 1902 7566
imp 6540 294
imp 7761 89
imp 7762 89
imp 250 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 56 89
imp 7771 7772
imp 7773 89
spec 7744 51 1902
spec 305 17 1902
mp 7771 1902 7776
spec 56 1 1902
mp 56 7777 7778
intro 7779
mp 7774 7775 7780
intro 7781
mp 7746 1902 7782
intro 7602
mp 7748 7783 7784
intro 7785
mp 7751 7760 7786
intro 7787
mp 7754 7759 7788
intro 7789
mp 7757 7758 7790
intro 7791
mp 7736 7737 7792
intro 7793
mp 7627 1902 7794
intro 7795
imp 2629 89
all 7797
imp 7798 89
imp 2366 89
all 7800
imp 7801 89
imp 517 7802
spec 7803 1 1902
+ 237 1
= 7805 17
imp 7806 89
all 7807
imp 7808 89
= 7 237
imp 7810 89
all 7811
imp 7812 89
= 169 6880
imp 7814 89
all 7815
imp 7816 89
+ 6880 1
= 7818 5
imp 7819 89
all 7820
imp 7821 89
imp 7822 186
imp 7817 7823
s 55
spec 7700 7825 7701
spec 7824 5 7826
= 193 7825
= 6 1
imp 7829 186
spec 110 193 1902
spec 7830 7825 7831
= 1 237
= 237 1
spec 15 1 1902
spec 14 51 7835
+ 5 51
= 1 7837
= 7837 1
+ 1 0
s 7840
+ 5 0
s 7842
= 7843 193
add0 1
law 7845
refl 7841
law 7847
subst 7844 7840 1 7846 7848
addS 1 0
law 7850
subst 7839 7841 193 7849 7851
refl 1924
law 7853
subst 7838 1924 193 7852 7854
= 237 193
refl 7825
law 7857
subst 7856 55 1 7778 7858
subst 7834 193 1924 7855 7859
subst 7834 1924 313 7836 7860
subst 7833 7825 313 7861 7858
subst 7829 1924 313 7836 7855
subst 7829 313 7825 7862 7863
mp 7828 7832 7864
mp 7813 7827 7865
+ 4760 1
= 7867 17
imp 7868 89
all 7869
imp 7870 89
= 7805 4760
imp 7872 89
all 7873
imp 7874 89
= 7818 5393
imp 7876 89
all 7877
imp 7878 89
+ 5393 1
= 7880 5
imp 7881 89
all 7882
imp 7883 89
imp 7884 7822
imp 7879 7885
+ 7282 1
= 7887 17
imp 7888 89
all 7889
imp 7890 89
= 7887 5
imp 7892 89
all 7893
imp 7894 89
imp 108 7895
imp 7891 7896
all 7897
spec 125 7825 1902
spec 7898 355 7899
spec 7886 5 7900
= 7818 5381
imp 7902 89
all 7903
imp 7904 89
imp 108 7905
imp 317 7906
imp 1350 7907
= 7818 7404
imp 7909 89
all 7910
imp 7911 89
imp 108 7912
imp 317 7913
imp 1641 7914
all 7915
= 7818 148
imp 7917 89
all 7918
imp 7919 89
imp 108 7920
imp 317 7921
imp 1076 7922
all 7923
all 7924
spec 329 51 1902
spec 7925 112 7926
spec 7916 1 7927
spec 7908 1 7928
imp 924 89
imp 2700 89
= 7 270
imp 7932 89
all 7933
imp 7934 89
imp 7931 7935
spec 336 112 1902
spec 7936 51 7937
mp 7930 7938 1902
mp 989 7929 7939
= 0 1
imp 7941 89
imp 7942 346
imp 97 7943
spec 210 0 1902
spec 7944 1 7945
mp 97 7946 7705
= 991 0
subst 1786 1 0 1902 6004
mul0 112
law 7950
subst 7948 0 1 7949 7951
= 1 4760
subst 7953 355 5 1902 5809
subst 2443 355 0 7952 7954
mp 925 1902 7955
intro 7956
subst 191 0 1 1902 4119
mp 191 7957 7958
intro 7959
mp 7942 7947 7960
mp 346 7940 7961
spec 92 1 1902
mp 92 7962 7963
mp 7875 7901 7964
imp 5523 7884
spec 110 355 1902
spec 7966 5 7967
mp 1078 7968 1902
mp 7871 7965 7969
mp 7809 7866 7970
mp 334 7804 7971
imp 2766 89
all 7973
imp 7974 89
imp 2866 89
all 7976
imp 7977 89
imp 2950 2026
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 2032 2921
imp 2915 7984
imp 7985 89
imp 7983 7986
imp 7987 89
imp 7988 89
imp 3202 7989
imp 7990 89
imp 7991 89
imp 2936 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 7997 89
all 7998
imp 7999 89
= 397 0
imp 2773 8001
imp 1928 8001
imp 2450 2792
all 8004
all 8005
imp 8006 2494
imp 8007 89
imp 8008 89
imp 250 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 1931
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 2824
imp 8023 89
imp 8024 89
imp 8003 8025
imp 8026 89
imp 8027 89
imp 8002 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
spec 7998 168 1902
= 168 0
imp 2305 8035
imp 1598 8035
imp 2221 2323
all 8038
all 8039
imp 8040 2241
imp 8041 89
imp 8042 89
imp 250 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 3027
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 1642 3938
imp 2346 8057
imp 8058 89
imp 8056 8059
imp 8060 89
imp 8061 89
imp 8037 8062
imp 8063 89
imp 8064 89
imp 8036 8065
imp 8066 89
spec 8031 5 1902
mp 2305 1902 1902
intro 8069
dne 8070
intro 8071
mp 8036 1902 8072
mp 1598 1902 1902
intro 8074
dne 8075
intro 8076
mp 8037 1902 8077
imp 2178 1616
all 8079
all 8080
= 6405 2184
imp 8082 89
all 8083
imp 8084 89
+ 2189 6403
= 17 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8085 8091
imp 8092 89
imp 8093 89
imp 8081 8094
imp 8095 89
imp 8096 89
imp 250 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
* 6040 5
= 8106 127
imp 8107 89
imp 8105 8108
imp 8109 89
spec 8054 6040 1902
= 5023 2227
imp 8112 89
all 8113
imp 8114 89
+ 2232 5021
= 17 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 8115 8121
imp 8122 89
imp 8123 89
imp 8040 8124
imp 8125 89
imp 8126 89
imp 250 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 2731 8135
spec 5094 17 5095
spec 8136 1 8137
mp 1675 8138 1902
mp 8105 1902 8139
* 847 17
= 8141 1
* 606 64
* 613 4527
= 8144 1
= 8144 2347
refl 8143
law 8147
subst 8146 64 112 1902 8148
subst 8145 5469 127 1902 8149
* 1 1122
= 1 8144
* 1 7404
* 613 17
* 5 8154
= 8155 59
= 2347 6063
spec 66 606 1902
spec 8157 5 8158
refl 8153
law 8160
subst 8156 7404 1122 8159 8161
* 847 1
* 5 2347
= 8163 8164
spec 85 606 6170
spec 8165 5 8166
* 1643 5
* 613 5
* 8169 17
= 8170 1479
spec 8157 1 8158
refl 8168
law 8173
subst 8171 1643 6040 8172 8174
= 1 8170
* 8169 1
* 613 59
= 8177 8178
* 779 5
* 8180 1
* 779 59
= 8181 8182
all 8183
spec 86 606 1902
spec 8184 1 8185
spec 8179 5 8186
subst 8176 8168 8143 8187 8174
subst 8145 8168 8106 8175 8188
subst 8145 8106 8153 8167 8189
subst 8145 8153 8151 8162 8190
subst 8152 8143 8151 8191 8148
subst 8142 8153 8151 8162 8167
subst 8142 8151 8143 8192 8193
subst 8142 8143 127 8150 8194
mp 8107 8140 8195
intro 8196
mp 8110 8111 8197
intro 8198
mp 8056 1902 8199
mp 2346 1902 1902
= 2347 0
refl 112
law 8203
subst 1756 112 0 1902 8204
mul0 606
law 8206
subst 8202 0 112 8205 8207
= 1 5496
refl 5469
law 8210
subst 8209 5469 127 1902 8211
subst 4771 5469 0 8208 8212
mp 1598 1902 8213
intro 8214
mp 1077 8201 8215
intro 8216
intro 8217
mp 8058 8200 8218
intro 8219
mp 8061 8078 8220
intro 8221
mp 8064 8073 8222
intro 8223
mp 8067 8068 8224
intro 8225
mp 8033 8034 8226
intro 8227
intro 8228
mp 979 1902 1902
intro 8230
intro 8231
mp 2255 1902 8232
intro 8233
dne 8234
mp 979 8229 8235
intro 8236
mp 1675 1902 1902
intro 8238
intro 8239
mp 2255 1902 8240
intro 8241
dne 8242
mp 1675 8237 8243
intro 8244
mp 2256 8245 1902
mp 8000 1902 8246
intro 8247
gen 8248
mp 2258 1902 8249
intro 8250
dne 8251
intro 8252
mp 2261 1902 1902
intro 8254
intro 8255
mp 2263 1902 8256
intro 8257
dne 8258
mp 2261 8253 8259
intro 8260
mp 2259 1902 1902
intro 8262
intro 8263
mp 2263 1902 8264
intro 8265
dne 8266
mp 2259 8261 8267
intro 8268
mp 2264 1902 1902
intro 8270
intro 8271
mp 2266 1902 8272
intro 8273
dne 8274
mp 2264 8269 8275
intro 8276
mp 2266 1902 4087
intro 8278
dne 8279
mp 928 8277 8280
intro 8281
mp 2267 1902 1902
intro 8283
intro 8284
mp 2269 1902 8285
intro 8286
dne 8287
mp 2267 8282 8288
intro 8289
mp 1660 1902 1902
intro 8291
intro 8292
mp 2269 1902 8293
intro 8294
dne 8295
mp 1660 8290 8296
intro 8297
mp 2270 8298 1902
mp 7978 1902 8299
intro 8300
gen 8301
mp 2272 1902 8302
intro 8303
dne 8304
mp 7975 1902 8305
intro 8306
gen 8307
mp 4452 7972 8308
intro 8309
dne 8310
mp 7799 1902 8311
intro 8312
gen 8313
mp 1080 1902 8314
intro 8315
dne 8316
mp 7627 1902 8317
intro 8318
mp 1082 7796 8319
intro 8320
dne 8321
mp 7627 1902 8322
intro 8323
mp 191 1902 1902
intro 8325
dne 8326
intro 8327
intro 8328
mp 7748 7783 8329
intro 8330
mp 7751 7760 8331
intro 8332
mp 7754 7759 8333
intro 8334
mp 7757 7758 8335
intro 8336
mp 7736 7737 8337
intro 8338
mp 7627 1902 8339
intro 8340
mp 192 8324 8341
intro 8342
dne 8343
mp 7627 1902 8344
intro 8345
= 235 51
imp 8347 89
all 8348
imp 8349 89
spec 181 51 1902
imp 724 1785
imp 989 8352
imp 108 1785
imp 1019 8354
all 8355
spec 125 234 1902
spec 8356 17 8357
spec 8353 51 8358
mp 1076 8359 1902
mp 1032 8360 1902
mp 8350 8351 8361
intro 8362
dne 8363
intro 8364
intro 8365
mp 7748 7783 8366
intro 8367
mp 7751 7760 8368
intro 8369
mp 7754 7759 8370
intro 8371
mp 7757 7758 8372
intro 8373
mp 7736 7737 8374
intro 8375
mp 7627 1902 8376
intro 8377
mp 7713 8346 8378
intro 8379
dne 8380
intro 8381
= 7 127
imp 8383 89
all 8384
imp 8385 89
imp 8386 7802
spec 8387 1 1902
imp 121 186
imp 829 8389
spec 7700 5 7701
spec 8390 17 8391
mp 334 8392 1902
= 754 6
imp 8394 89
all 8395
imp 8396 89
imp 8397 121
spec 232 5 1902
spec 8398 17 8399
mp 675 8400 1902
mp 473 8393 8401
mp 517 8388 8402
intro 8403
gen 8404
mp 7674 8382 8405
intro 8406
gen 8407
intro 8408
gen 8409
mp 7683 7712 8410
mp 7663 7680 8411
gen 8412
mp 1015 7660 8413
intro 8414
* 127 606
s 8416
+ 8417 1
= 8418 2184
imp 8419 89
all 8420
imp 8421 89
+ 2189 8416
= 17 8423
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 8422 8428
imp 8429 89
imp 8430 89
imp 2181 8431
imp 8432 89
imp 8433 89
imp 250 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
* 270 613
s 8443
+ 8444 1
= 8445 2227
imp 8446 89
all 8447
imp 8448 89
+ 2232 8443
= 17 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 8449 8455
imp 8456 89
imp 8457 89
imp 2224 8458
imp 8459 89
imp 8460 89
imp 250 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
all 8467
imp 8468 89
= 7 475
imp 8470 89
all 8471
imp 8472 89
* 1 475
+ 8474 5
= 606 8475
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 8473 8480
imp 8481 89
imp 8482 269
imp 2221 8483
all 8484
all 8485
imp 8486 89
imp 8457 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
all 8493
imp 622 269
imp 2450 8495
all 8496
all 8497
imp 8498 89
imp 2493 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
= 812 781
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 778 8512
imp 8513 89
imp 8514 269
imp 772 8515
all 8516
all 8517
imp 8518 89
imp 768 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
all 8527
all 8528
spec 804 5 1902
spec 8529 1 8530
spec 802 397 8531
spec 8507 5337 8532
* 606 779
s 8534
+ 8535 1
= 8536 2456
imp 8537 89
all 8538
imp 8539 89
+ 2461 8534
= 17 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8540 8546
imp 8547 89
imp 8548 89
imp 2453 8549
imp 8550 89
imp 8551 89
imp 250 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 4895 1616
all 8561
all 8562
* 613 812
s 8564
+ 8565 1
= 8566 4901
imp 8567 89
all 8568
imp 8569 89
+ 4906 8564
= 17 8571
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
imp 8570 8576
imp 8577 89
imp 8578 89
imp 8563 8579
imp 8580 89
imp 8581 89
imp 250 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
= 112 243
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 241 8595
imp 8596 89
= 270 1359
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
imp 1358 8602
imp 8603 89
imp 6816 8604
imp 2450 8605
all 8606
all 8607
= 112 8541
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
imp 8540 8613
imp 8614 89
imp 8615 89
imp 8608 8616
imp 8617 89
imp 8618 89
imp 8597 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
spec 8588 5 1902
spec 8622 1 1902
= 235 7282
imp 8627 89
all 8628
imp 8629 89
+ 7287 51
= 127 8631
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 8630 8636
imp 8637 89
= 313 878
imp 8639 89
all 8640
imp 8641 89
= 313 1397
imp 8643 89
all 8644
imp 8645 89
* 51 127
s 8647
= 7 8648
imp 8649 89
all 8650
imp 8651 89
* 1 8648
+ 8653 5
= 270 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 8652 8659
imp 8660 89
imp 8661 7277
imp 8646 8662
spec 8485 0 1902
spec 8663 51 8664
spec 341 270 1902
mp 8642 8665 8666
mp 8638 8667 1902
mp 250 1902 8668
= 5 613
imp 8670 89
* 274 270
s 8672
= 935 8673
imp 8674 89
all 8675
imp 8676 89
* 1 8673
+ 8678 933
= 606 8679
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 8677 8684
imp 8685 89
+ 274 1
= 8687 2217
imp 8688 89
all 8689
imp 8690 89
+ 6937 1
= 8692 2446
imp 8693 89
all 8694
imp 8695 89
* 6937 606
s 8697
= 7 8698
imp 8699 89
all 8700
imp 8701 89
* 1 8698
+ 8703 5
= 613 8704
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
imp 8702 8709
imp 8710 89
* 6937 127
s 8712
= 7 8713
imp 8714 89
all 8715
imp 8716 89
* 1 8713
+ 8718 5
= 270 8719
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
imp 8717 8724
imp 8725 89
imp 8711 8726
imp 8696 8727
* 1 779
imp 788 8482
imp 4895 8730
all 8731
spec 8732 6 1902
spec 8728 8729 8733
= 8692 6
imp 8735 89
all 8736
imp 8737 89
imp 2173 8738
spec 175 6 1902
spec 8739 613 8740
mp 1298 8741 1902
mp 8691 8734 8742
= 754 812
imp 8744 89
all 8745
imp 8746 89
* 397 606
s 8748
= 7 8749
imp 8750 89
all 8751
imp 8752 89
* 1 8749
+ 8754 5
= 613 8755
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 8753 8760
imp 8761 89
= 1354 8698
imp 8763 89
all 8764
imp 8765 89
+ 8703 1352
= 613 8767
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8766 8772
imp 8773 89
imp 8762 8774
imp 8747 8775
* 274 613
s 8777
= 1603 8778
imp 8779 89
all 8780
imp 8781 89
* 1 8778
+ 8783 1601
= 779 8784
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 8782 8789
imp 8790 89
imp 788 8791
imp 3054 8792
all 8793
spec 8794 5 1902
spec 8776 1 8795
mp 1298 8796 1902
all 8732
imp 4940 822
all 8799
all 8800
= 754 2446
imp 8802 89
all 8803
imp 8804 89
imp 713 8762
imp 8805 8806
imp 8801 8807
s 2307
= 169 8809
imp 8810 89
all 8811
imp 8812 89
* 168 812
s 8814
= 7 8815
imp 8816 89
all 8817
imp 8818 89
* 1 8815
+ 8820 5
= 1351 8821
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
imp 8819 8826
imp 8827 89
imp 8828 788
imp 8813 8829
all 8830
all 8831
imp 8482 788
imp 4895 8833
imp 8832 8834
all 8835
* 168 1351
s 8837
= 7 8838
imp 8839 89
all 8840
imp 8841 89
* 1 8838
+ 8843 5
= 1600 8844
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 8842 8849
imp 8850 89
imp 8851 821
imp 605 8852
all 8853
all 8854
imp 622 821
imp 829 8856
imp 8855 8857
all 8858
all 8859
* 168 1600
s 8861
= 7 8862
imp 8863 89
all 8864
imp 8865 89
* 1 8862
+ 8867 5
= 2307 8868
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 8866 8873
imp 8874 89
= 1351 615
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 612 8880
imp 8881 89
imp 8875 8882
imp 605 8883
all 8884
all 8885
= 779 732
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
imp 730 8891
imp 8892 89
imp 8893 8828
imp 829 8894
imp 8886 8895
all 8896
all 8897
all 8898
* 168 2307
s 8900
= 7 8901
imp 8902 89
all 8903
imp 8904 89
* 1 8901
+ 8906 5
= 2776 8907
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 8905 8912
imp 8913 89
imp 8914 622
imp 605 8915
all 8916
all 8917
imp 836 8851
imp 829 8919
imp 8918 8920
all 8921
all 8922
all 8923
all 8924
= 2876 814
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 811 8930
imp 8931 89
imp 8932 622
imp 605 8933
all 8934
all 8935
= 2307 615
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 612 8941
imp 8942 89
imp 836 8943
imp 829 8944
imp 8936 8945
all 8946
all 8947
all 8948
all 8949
all 8950
spec 845 270 1902
spec 8951 127 8952
spec 8925 112 8953
spec 8899 17 8954
spec 8860 1397 8955
spec 8836 5 8956
spec 8808 1 8957
mp 8798 8958 1902
mp 2221 8959 1902
mp 269 8960 1902
mp 8482 8797 8961
mp 8686 8743 8962
intro 8963
= 25 779
imp 8965 89
all 8966
imp 8967 89
imp 2443 89
imp 8969 2173
imp 121 8970
spec 210 5 1902
spec 8971 613 8972
spec 8398 613 8399
mp 2221 8974 1902
mp 8968 8973 8975
mp 8671 8976 1902
mp 1298 8964 8977
mp 947 1902 8978
intro 8979
* 17 1351
s 8981
+ 8982 1
s 6
* 8984 127
s 8985
= 8983 8986
imp 8987 89
all 8988
imp 8989 89
* 1 8986
+ 8991 8981
= 270 8992
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 8990 8997
imp 8998 89
subst 1022 5 613 1902 3953
* 4944 127
s 9001
= 1354 9002
imp 9003 89
all 9004
imp 9005 89
* 1 9002
+ 9007 1352
= 270 9008
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 9006 9013
imp 9014 89
* 2217 112
s 9016
= 7 9017
imp 9018 89
all 9019
imp 9020 89
* 1 9017
+ 9022 5
= 127 9023
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 9021 9028
imp 9029 89
= 4931 9017
imp 9031 89
all 9032
imp 9033 89
+ 9022 613
= 127 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 9034 9040
imp 9041 89
+ 2217 1
* 2446 127
s 9044
= 9043 9045
imp 9046 89
all 9047
imp 9048 89
* 1 9045
+ 9050 779
= 270 9051
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
imp 9049 9056
imp 9057 89
= 7 9045
imp 9059 89
all 9060
imp 9061 89
+ 9050 5
= 270 9063
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 9062 9068
imp 9069 89
= 613 1
imp 9070 9071
imp 9058 9072
* 3232 270
s 9074
= 169 9075
imp 9076 89
all 9077
imp 9078 89
* 1 9075
+ 9080 17
= 606 9081
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 9079 9086
imp 9087 89
= 7 9075
imp 9089 89
all 9090
imp 9091 89
+ 9080 5
= 606 9093
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 9092 9098
imp 9099 89
imp 9100 104
imp 9088 9101
all 9102
= 169 8749
imp 9104 89
all 9105
imp 9106 89
+ 8754 17
= 613 9108
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
imp 9107 9113
imp 9114 89
imp 8762 104
imp 9115 9116
all 9117
all 9118
= 779 556
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
imp 554 9124
imp 9125 89
= 779 706
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
imp 705 9131
imp 9132 89
imp 9133 104
imp 9126 9134
all 9135
all 9136
all 9137
spec 719 112 1902
spec 9138 17 9139
spec 9119 613 9140
spec 9103 606 9141
spec 9073 1 9142
* 2217 270
s 9144
= 4931 9145
imp 9146 89
all 9147
imp 9148 89
* 1 9145
+ 9150 613
= 606 9151
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
imp 9149 9156
imp 9157 89
= 9043 2217
imp 9159 89
all 9160
imp 9161 89
+ 2446 1
= 9163 2446
imp 9164 89
all 9165
imp 9166 89
* 2446 606
s 9168
= 7 9169
imp 9170 89
all 9171
imp 9172 89
* 1 9169
+ 9174 5
= 613 9175
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
imp 9173 9180
imp 9181 89
imp 9182 9070
imp 9167 9183
spec 8732 613 1902
spec 9184 606 9185
spec 92 1397 1902
mp 9162 9186 9187
mp 9158 9188 1902
mp 9042 9143 9189
= 169 519
imp 9191 89
all 9192
imp 9193 89
* 1 519
+ 9195 17
= 270 9196
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 9194 9201
imp 9202 89
subst 9203 5 613 1902 1902
mp 9030 9190 9204
subst 9015 606 1 9205 1902
subst 8999 613 5 9000 9206
mp 947 1902 9207
intro 9208
mp 8671 8980 9209
intro 9210
dne 9211
intro 9212
intro 9213
gen 9214
gen 9215
mp 2224 1902 9216
mp 8457 9217 1902
intro 9218
mp 8460 8669 9219
intro 9220
mp 8463 8626 9221
intro 9222
mp 8624 8625 9223
intro 9224
intro 9225
mp 8486 1902 1902
intro 9227
intro 9228
mp 8488 1902 9229
intro 9230
dne 9231
mp 8486 9226 9232
intro 9233
mp 8457 1902 1902
intro 9235
intro 9236
mp 8488 1902 9237
intro 9238
dne 9239
mp 8457 9234 9240
intro 9241
mp 8489 9242 1902
mp 8590 1902 9243
intro 9244
gen 9245
mp 8491 1902 9246
intro 9247
dne 9248
mp 8560 1902 9249
intro 9250
gen 9251
mp 8494 8533 9252
intro 9253
dne 9254
intro 9255
mp 768 1902 1902
intro 9257
intro 9258
mp 867 1902 9259
intro 9260
dne 9261
mp 768 9256 9262
intro 9263
mp 865 1902 1902
intro 9265
intro 9266
mp 867 1902 9267
intro 9268
dne 9269
mp 865 9264 9270
intro 9271
mp 868 1902 1902
intro 9273
intro 9274
mp 870 1902 9275
intro 9276
dne 9277
mp 868 9272 9278
intro 9279
mp 870 1902 7227
intro 9281
dne 9282
mp 250 9280 9283
intro 9284
mp 871 9285 1902
mp 8469 1902 9286
intro 9287
gen 9288
mp 873 1902 9289
intro 9290
dne 9291
mp 8442 1902 9292
intro 9293
gen 9294
mp 876 1902 9295
intro 9296
dne 9297
intro 9298
gen 9299
gen 9300
gen 9301
mp 920 8415 9302
intro 9303
* 397 613
s 9305
= 7 9306
imp 9307 89
all 9308
imp 9309 89
* 1 9306
+ 9311 5
= 779 9312
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
imp 9310 9317
imp 9318 89
imp 9319 89
all 9320
imp 821 89
all 9322
imp 9323 89
= 1351 262
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
imp 260 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
all 9334
spec 434 606 1902
spec 9335 270 9336
spec 9324 5 9337
= 169 9306
imp 9339 89
all 9340
imp 9341 89
+ 9311 17
= 779 9343
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
imp 9342 9348
imp 9349 89
* 307 779
s 9351
= 7 9352
imp 9353 89
all 9354
imp 9355 89
* 1 9352
+ 9357 5
= 812 9358
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
imp 9356 9363
imp 9364 89
* 307 606
s 9366
= 169 9367
imp 9368 89
all 9369
imp 9370 89
* 1 9367
+ 9372 17
= 613 9373
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 9371 9378
imp 9379 89
= 7 9367
imp 9381 89
all 9382
imp 9383 89
+ 9372 5
= 613 9385
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
imp 9384 9390
imp 9391 89
imp 9392 104
imp 9380 9393
* 652 613
s 9395
= 169 9396
imp 9397 89
all 9398
imp 9399 89
* 1 9396
+ 9401 17
= 779 9402
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 9400 9407
imp 9408 89
= 7 9396
imp 9410 89
all 9411
imp 9412 89
+ 9401 5
= 779 9414
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
imp 9413 9419
imp 9420 89
imp 9421 104
imp 9409 9422
all 9423
* 397 779
s 9425
= 169 9426
imp 9427 89
all 9428
imp 9429 89
* 1 9426
+ 9431 17
= 812 9432
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
imp 9430 9437
imp 9438 89
= 7 9426
imp 9440 89
all 9441
imp 9442 89
+ 9431 5
= 812 9444
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 9443 9449
imp 9450 89
imp 9451 104
imp 9439 9452
all 9453
all 9454
= 1351 556
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
imp 554 9460
imp 9461 89
= 1351 706
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
imp 705 9467
imp 9468 89
imp 9469 104
imp 9462 9470
all 9471
all 9472
all 9473
spec 719 270 1902
spec 9474 127 9475
spec 9455 17 9476
spec 9424 1 9477
spec 9394 5 9478
= 754 127
imp 9480 89
all 9481
imp 9482 89
= 308 270
imp 9484 89
all 9485
imp 9486 89
imp 9365 9392
imp 9487 9488
imp 772 8829
all 9490
spec 9491 17 1902
spec 9489 1 9492
mp 9483 9493 1902
mp 9319 9494 1902
mp 6936 9479 9495
mp 7115 9496 1902
subst 9365 1 5 9497 1902
mp 9350 1902 9498
intro 9499
gen 9500
mp 9321 9338 9501
intro 9502
dne 9503
intro 9504
intro 9505
intro 9506
gen 9507
gen 9508
gen 9509
gen 9510
gen 9511
gen 9512
gen 9513
mp 846 9304 9514
intro 9515
imp 462 382
imp 346 9517
all 9518
+ 270 17
+ 9520 1
= 9521 5
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
imp 9519 9526
imp 9527 89
imp 9528 89
imp 346 9529
imp 9530 89
imp 9531 89
all 9532
+ 606 112
+ 9534 1
= 9535 5
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 385 9540
imp 9541 89
imp 9542 89
imp 346 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
spec 395 113 1902
spec 9548 5 9549
imp 821 269
imp 932 9551
all 9552
all 9553
imp 9554 89
imp 1215 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 788 739
imp 772 9564
all 9565
all 9566
imp 9567 89
all 9568
imp 3558 382
imp 346 9570
all 9571
= 1592 5
imp 9573 89
all 9574
imp 9575 89
imp 821 739
imp 932 9577
all 9578
all 9579
imp 9580 89
all 9581
imp 9582 89
imp 9576 9583
imp 9572 9584
imp 346 9585
imp 8828 739
imp 605 9587
all 9588
all 9589
imp 9590 89
all 9591
imp 9592 89
imp 3654 9593
imp 385 9594
imp 346 9595
all 9596
= 1600 615
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 612 9602
imp 9603 89
imp 9604 739
imp 605 9605
all 9606
all 9607
imp 9608 89
all 9609
imp 9610 89
imp 6986 9611
imp 385 9612
imp 346 9613
all 9614
all 9615
spec 752 127 1902
spec 9616 112 9617
spec 9597 17 9618
spec 9586 1 9619
mp 346 9620 1902
mp 9519 9621 1902
= 1445 9520
imp 9623 89
all 9624
imp 9625 89
= 1592 9534
imp 9627 89
all 9628
imp 9629 89
imp 9539 9576
imp 9630 9631
imp 108 3654
imp 3618 9633
all 9634
spec 125 127 1902
spec 9635 6288 9636
spec 9632 1 9637
= 6288 6288
spec 9624 5 1902
refl 6288
law 9641
mp 9639 9640 9642
intro 9643
mp 9626 9638 9644
mp 9525 9645 1902
mp 2700 9622 9646
= 2418 1303
imp 9648 89
all 9649
imp 9650 89
+ 1308 270
= 17 9652
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
imp 9651 9657
imp 9658 89
imp 8828 269
imp 1298 9660
all 9661
all 9662
imp 9663 89
imp 9659 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
* 652 112
s 9673
= 308 9674
imp 9675 89
all 9676
imp 9677 89
* 1 9674
+ 9679 127
= 5 9680
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
imp 9678 9685
imp 9686 89
= 127 8475
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
imp 8473 9692
imp 9693 89
= 112 8475
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
imp 8473 9699
imp 9700 89
imp 9694 9701
imp 932 9702
all 9703
all 9704
imp 9705 89
imp 9687 9706
imp 9707 89
imp 9708 89
all 9709
imp 3558 510
imp 346 9711
all 9712
= 8 606
imp 9714 89
all 9715
imp 9716 89
imp 9717 591
imp 346 9718
all 9719
* 878 127
s 9721
= 169 9722
imp 9723 89
all 9724
imp 9725 89
* 1 9722
+ 9727 17
= 5 9728
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
imp 9726 9733
imp 9734 89
= 270 615
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
imp 612 9740
imp 9741 89
imp 9742 629
imp 1298 9743
all 9744
all 9745
imp 9746 89
imp 9735 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 378 9752
imp 9720 9753
imp 587 9754
imp 378 466
imp 346 9756
all 9757
= 5 7108
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 7107 9763
imp 9764 89
= 606 781
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 778 9770
imp 9771 89
= 112 781
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
imp 778 9777
imp 9778 89
imp 9772 9779
imp 605 9780
all 9781
all 9782
imp 9783 89
imp 9765 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 462 9789
imp 9758 9790
imp 458 9791
all 9792
spec 645 1 1902
spec 644 5 9794
spec 9793 112 9795
spec 9755 17 9796
mp 317 9797 1902
mp 9713 9798 1902
= 9535 17
imp 9800 89
all 9801
imp 9802 89
= 113 9534
imp 9804 89
all 9805
imp 9806 89
+ 613 127
= 128 9808
imp 9809 89
all 9810
imp 9811 89
+ 9808 1
= 9813 5
imp 9814 89
all 9815
imp 9816 89
imp 9817 724
imp 9812 9818
imp 108 2700
imp 3827 9820
all 9821
spec 125 17 1902
spec 9822 9520 9823
spec 9819 5 9824
+ 17 270
= 9826 9520
spec 9805 270 1902
spec 2565 270 2566
mp 9827 9828 9829
intro 9830
mp 9807 9825 9831
mp 9803 9832 1902
mp 117 9799 9833
= 4887 1399
imp 9835 89
all 9836
imp 9837 89
+ 1404 606
= 17 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9838 9844
imp 9845 89
imp 8851 269
imp 1393 9847
all 9848
all 9849
imp 9850 89
imp 9846 9851
imp 9852 89
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
spec 9857 1 1902
imp 821 9701
imp 932 9861
all 9862
all 9863
imp 9864 89
imp 9687 9865
imp 9866 89
spec 9667 17 1902
mp 9687 1902 1902
= 270 8755
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
imp 8753 9874
imp 9875 89
= 127 8755
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
imp 8753 9881
imp 9882 89
imp 9876 9883
imp 6982 9884
= 270 781
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
imp 778 9890
imp 9891 89
imp 9772 9892
imp 1393 9893
all 9894
spec 9895 5 1902
spec 9885 1 9896
mp 932 9897 1902
* 397 812
s 9899
= 7 9900
imp 9901 89
all 9902
imp 9903 89
* 1 9900
+ 9905 5
= 1351 9906
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
imp 9904 9911
imp 9912 89
imp 9913 9876
imp 6982 9914
imp 8851 9772
imp 1393 9916
all 9917
spec 9918 5 1902
spec 9915 1 9919
mp 932 9920 1902
mp 821 9921 1902
mp 9694 9898 9922
intro 9923
intro 9924
gen 9925
gen 9926
mp 9864 9869 9927
intro 9928
mp 9867 9868 9929
intro 9930
mp 9669 9860 9931
intro 9932
intro 9933
mp 9705 1902 1902
intro 9935
intro 9936
mp 9707 1902 9937
intro 9938
dne 9939
mp 9705 9934 9940
intro 9941
intro 9869
intro 9943
mp 9707 1902 9944
intro 9945
dne 9946
mp 9687 9942 9947
intro 9948
mp 9708 9949 1902
mp 9859 1902 9950
intro 9951
gen 9952
mp 9710 9834 9953
intro 9954
dne 9955
mp 9672 1902 9956
intro 9957
gen 9958
mp 9569 9647 9959
intro 9960
dne 9961
intro 9962
mp 9525 1902 1902
intro 9964
intro 9965
mp 9527 1902 9966
intro 9967
dne 9968
mp 9525 9963 9969
intro 9970
mp 9519 1902 1902
intro 9972
intro 9973
mp 9527 1902 9974
intro 9975
dne 9976
mp 9519 9971 9977
intro 9978
mp 9528 1902 1902
intro 9980
intro 9981
mp 9530 1902 9982
intro 9983
dne 9984
mp 9528 9979 9985
intro 9986
mp 346 1902 1902
intro 9988
intro 9989
mp 9530 1902 9990
intro 9991
dne 9992
mp 346 9987 9993
intro 9994
mp 9531 9995 1902
mp 9563 1902 9996
intro 9997
gen 9998
mp 9533 9550 9999
intro 10000
dne 10001
gen 10002
gen 10003
gen 10004
gen 10005
mp 805 9516 10006
intro 10007
= 169 127
imp 10009 89
all 10010
imp 10011 89
imp 788 9701
imp 10012 10013
all 10014
all 10015
imp 10016 89
all 10017
imp 10018 89
imp 378 10019
all 10020
= 25 17
imp 10022 89
all 10023
imp 10024 89
spec 10020 5 1902
spec 92 5 1902
mp 10025 10026 10027
intro 10028
= 169 307
imp 10030 89
all 10031
imp 10032 89
imp 10033 10013
all 10034
all 10035
imp 10036 89
all 10037
imp 10038 89
imp 517 10039
imp 10020 10040
all 10041
= 2 17
imp 10043 89
all 10044
imp 10045 89
imp 254 740
all 10047
all 10048
imp 10049 89
all 10050
imp 10051 89
imp 10046 10052
ind 10020
= 0 262
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
imp 260 10059
imp 10060 89
imp 8482 10061
imp 254 10062
all 10063
all 10064
spec 10050 0 1902
= 754 0
imp 10067 89
all 10068
imp 10069 89
imp 97 2173
imp 10070 10071
spec 6995 0 6996
spec 10072 5 10073
mp 254 10074 1902
spec 97 5 1902
mp 10046 10075 10076
mp 2148 2149 10077
intro 10078
dne 10079
intro 10080
intro 10081
gen 10082
gen 10083
mp 10065 10066 10084
intro 10085
intro 10086
mp 10053 10054 10087
mp 378 1902 1902
= 169 652
imp 10090 89
all 10091
imp 10092 89
imp 821 629
imp 10093 10094
all 10095
all 10096
imp 10097 89
all 10098
imp 10099 89
imp 8762 89
all 10101
imp 788 89
all 10103
imp 10104 89
= 812 262
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
imp 260 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
all 10115
spec 434 270 1902
spec 10116 127 10117
spec 10105 5 10118
imp 8828 9779
imp 882 10120
all 10121
all 10122
imp 10123 89
all 10124
imp 10125 89
* 307 270
s 10127
= 169 10128
imp 10129 89
all 10130
imp 10131 89
* 1 10128
+ 10133 17
= 5 10134
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 10132 10139
imp 10140 89
imp 9892 9779
imp 772 10142
all 10143
all 10144
imp 10145 89
imp 10141 10146
imp 10147 89
imp 10148 89
all 10149
= 313 270
imp 10151 89
all 10152
imp 10153 89
imp 3558 2000
imp 346 10155
all 10156
* 652 606
s 10158
= 169 10159
imp 10160 89
all 10161
imp 10162 89
* 1 10159
+ 10164 17
= 5 10165
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 10163 10170
imp 10171 89
= 606 814
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
imp 811 10177
imp 10178 89
= 112 814
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
imp 811 10184
imp 10185 89
imp 10179 10186
imp 932 10187
all 10188
all 10189
imp 10190 89
imp 10172 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 3558 10196
imp 10157 10197
imp 10154 10198
= 313 606
imp 10200 89
all 10201
imp 10202 89
imp 378 2101
imp 346 10204
all 10205
= 5 9343
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
imp 9342 10211
imp 10212 89
= 613 8821
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
imp 8819 10218
imp 10219 89
= 112 8821
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
imp 8819 10225
imp 10226 89
imp 10220 10227
imp 605 10228
all 10229
all 10230
imp 10231 89
imp 10213 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 9717 10237
imp 10206 10238
imp 10203 10239
all 10240
= 779 615
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
imp 612 10246
imp 10247 89
imp 10248 629
imp 605 10249
all 10250
all 10251
imp 10252 89
imp 601 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
imp 378 10258
imp 594 10259
imp 587 10260
all 10261
all 10262
spec 645 5 1902
spec 10263 112 10264
spec 10241 17 10265
spec 10199 1 10266
mp 458 10267 1902
= 8 613
imp 10269 89
all 10270
imp 10271 89
imp 10272 2000
imp 346 10273
spec 10274 1 1902
mp 346 10275 1902
= 128 606
imp 10277 89
all 10278
imp 10279 89
= 25 270
imp 10281 89
all 10282
imp 10283 89
imp 2700 108
imp 10284 10285
spec 125 1 1902
spec 124 112 10287
spec 10286 270 10288
mp 462 10289 1902
mp 10280 10290 1902
mp 9717 10276 10291
intro 10292
intro 10293
gen 10294
mp 469 10268 10295
= 2301 127
imp 10297 89
all 10298
imp 10299 89
imp 6986 108
imp 8968 10301
spec 124 606 10287
spec 10302 112 10303
* 307 613
s 10305
= 7 10306
imp 10307 89
all 10308
imp 10309 89
* 1 10306
+ 10311 5
= 779 10312
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 10310 10317
imp 10318 89
= 8 779
imp 10320 89
all 10321
imp 10322 89
imp 10319 10323
= 8 812
imp 10325 89
all 10326
imp 10327 89
imp 821 10328
all 10329
= 8 1351
imp 10331 89
all 10332
imp 10333 89
imp 9331 10334
all 10335
all 10336
spec 650 606 1902
spec 10337 270 10338
spec 10330 17 10339
spec 10324 1 10340
mp 8762 10341 1902
mp 10272 10304 10342
mp 10300 10343 1902
mp 462 10296 10344
imp 8851 10186
imp 2178 10346
all 10347
all 10348
imp 10349 89
all 10350
imp 10351 89
spec 10350 1 1902
= 5 270
imp 10354 89
= 754 613
imp 10356 89
all 10357
imp 10358 89
= 606 9444
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
imp 9443 10364
imp 10365 89
= 127 9444
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
imp 9443 10371
imp 10372 89
imp 10366 10373
imp 10359 10374
= 270 8821
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
imp 8819 10380
imp 10381 89
imp 10220 10382
imp 1298 10383
all 10384
spec 10385 5 1902
spec 10375 1 10386
mp 772 10387 1902
* 397 1351
s 10389
= 7 10390
imp 10391 89
all 10392
imp 10393 89
* 1 10390
+ 10395 5
= 1600 10396
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
imp 10394 10401
imp 10402 89
imp 10403 10366
imp 10359 10404
imp 8875 10220
imp 1298 10406
all 10407
spec 10408 5 1902
spec 10405 1 10409
mp 772 10410 1902
mp 8828 10411 1902
mp 9892 10388 10412
intro 10413
= 25 606
imp 10415 89
all 10416
imp 10417 89
spec 8971 270 8972
spec 8398 270 8399
mp 882 10420 1902
mp 10418 10419 10421
mp 10355 10422 1902
mp 772 10414 10423
mp 9779 1902 10424
intro 10425
* 6 779
s 10427
= 169 10428
imp 10429 89
all 10430
imp 10431 89
* 1 10428
+ 10433 17
= 127 10434
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
imp 10432 10439
imp 10440 89
subst 1022 5 270 1902 3953
* 878 812
s 10443
= 7 10444
imp 10445 89
all 10446
imp 10447 89
* 1 10444
+ 10449 5
= 1351 10450
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
imp 10448 10455
imp 10456 89
* 1397 779
s 10458
= 7 10459
imp 10460 89
all 10461
imp 10462 89
* 1 10459
+ 10464 5
= 127 10465
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 10463 10470
imp 10471 89
= 308 10444
imp 10473 89
all 10474
imp 10475 89
+ 10449 127
= 1351 10477
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
imp 10476 10482
imp 10483 89
* 1397 1351
s 10485
= 2418 10486
imp 10487 89
all 10488
imp 10489 89
* 1 10486
+ 10491 270
= 1600 10492
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 10490 10497
imp 10498 89
= 7 10486
imp 10500 89
all 10501
imp 10502 89
+ 10491 5
= 1600 10504
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 10503 10509
imp 10510 89
imp 10511 3559
imp 10499 10512
* 2217 1600
s 10514
= 169 10515
imp 10516 89
all 10517
imp 10518 89
* 1 10515
+ 10520 17
= 2307 10521
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 10519 10526
imp 10527 89
= 7 10515
imp 10529 89
all 10530
imp 10531 89
+ 10520 5
= 2307 10533
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
imp 10532 10538
imp 10539 89
imp 10540 104
imp 10528 10541
all 10542
* 397 2307
s 10544
= 169 10545
imp 10546 89
all 10547
imp 10548 89
* 1 10545
+ 10550 17
= 2776 10551
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
imp 10549 10556
imp 10557 89
= 7 10545
imp 10559 89
all 10560
imp 10561 89
+ 10550 5
= 2776 10563
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
imp 10562 10568
imp 10569 89
imp 10570 104
imp 10558 10571
all 10572
all 10573
= 2876 556
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
imp 554 10579
imp 10580 89
= 2876 706
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
imp 705 10586
imp 10587 89
imp 10588 104
imp 10581 10589
all 10590
all 10591
all 10592
spec 719 812 1902
spec 10593 779 10594
spec 10574 270 10595
spec 10543 112 10596
spec 10513 1 10597
mp 10484 10598 1902
mp 10457 10599 1902
subst 10472 112 1 10600 1902
intro 10601
* 6 1351
s 10603
= 169 10604
imp 10605 89
all 10606
imp 10607 89
* 1 10604
+ 10609 17
= 1600 10610
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
imp 10608 10615
imp 10616 89
refl 270
law 10618
subst 2294 270 5 10442 10619
subst 10617 5 270 10620 1902
mp 10457 10602 10621
subst 10441 270 5 10442 10622
mp 9779 1902 10623
intro 10624
mp 10355 10426 10625
intro 10626
dne 10627
intro 10628
intro 10629
gen 10630
gen 10631
mp 10123 10353 10632
intro 10633
intro 10634
mp 10145 1902 1902
intro 10636
intro 10637
mp 10147 1902 10638
intro 10639
dne 10640
mp 10145 10635 10641
intro 10642
mp 10141 1902 1902
intro 10644
intro 10645
mp 10147 1902 10646
intro 10647
dne 10648
mp 10141 10643 10649
intro 10650
mp 10148 10651 1902
mp 10352 1902 10652
intro 10653
gen 10654
mp 10150 10345 10655
intro 10656
dne 10657
mp 10126 1902 10658
intro 10659
gen 10660
mp 10102 10119 10661
intro 10662
dne 10663
mp 10100 1902 10664
intro 10665
gen 10666
mp 10018 10089 10667
intro 10668
dne 10669
intro 10670
= 25 168
imp 10672 89
all 10673
imp 10674 89
imp 186 108
imp 10675 10676
spec 124 193 10287
spec 10677 17 10678
spec 102 1 1902
mp 102 10679 10680
mp 517 10681 1902
mp 378 10671 10682
intro 10683
intro 10684
gen 10685
mp 10042 10088 10686
mp 10021 10029 10687
intro 10688
intro 10689
intro 10690
gen 10691
gen 10692
gen 10693
gen 10694
mp 753 10008 10695
intro 10696
+ 564 5
= 10698 270
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
imp 705 10703
imp 10704 89
+ 564 17
= 10706 270
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
imp 554 10711
imp 10712 89
= 754 10128
imp 10714 89
all 10715
imp 10716 89
* 10128 1
+ 10718 112
= 10719 606
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 10717 10724
imp 10725 89
= 7 10128
imp 10727 89
all 10728
imp 10729 89
+ 10718 5
= 10731 606
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
imp 10730 10736
imp 10737 89
imp 10738 2443
imp 10726 10739
* 10159 1
+ 10741 17
= 10742 613
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
imp 10163 10747
imp 10748 89
= 7 10159
imp 10750 89
all 10751
imp 10752 89
+ 10741 5
= 10754 613
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 10753 10759
imp 10760 89
imp 10761 104
imp 10749 10762
all 10763
= 676 779
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
imp 675 10769
imp 10770 89
= 403 779
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 401 10776
imp 10777 89
imp 10778 104
imp 10771 10779
all 10780
all 10781
spec 695 127 1902
spec 10782 255 10783
spec 10764 5 10784
spec 10740 1 10785
+ 10133 5
= 606 10787
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
imp 10730 10792
imp 10793 89
imp 10794 10738
* 608 1
+ 10796 5
= 10797 613
imp 10798 89
all 10799
imp 10800 89
imp 10801 89
imp 612 10802
imp 10803 89
imp 622 10804
all 10805
= 779 262
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 260 10811
imp 10812 89
= 417 779
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
imp 260 10818
imp 10819 89
imp 10813 10820
all 10821
all 10822
spec 700 127 1902
spec 10823 112 10824
spec 10806 17 10825
spec 10795 5 10826
mp 563 10827 1902
mp 10713 10786 10828
spec 10795 1 10826
mp 713 10830 1902
mp 10705 10829 10831
intro 10832
intro 10833
gen 10834
gen 10835
gen 10836
gen 10837
gen 10838
mp 720 10697 10839
intro 10840
mp 260 1902 1902
intro 10842
intro 10843
mp 268 1902 10844
intro 10845
dne 10846
mp 260 1902 10847
mp 266 1902 1902
intro 10849
intro 10850
mp 268 1902 10851
intro 10852
dne 10853
spec 10708 1 1902
* 522 5
+ 10856 17
= 10857 1
refl 127
law 10859
subst 2001 127 262 1902 10860
= 10857 42
= 564 555
spec 66 256 1902
spec 10863 1 10864
refl 417
law 10866
subst 10862 416 261 10865 10867
subst 10858 262 127 10861 10868
mp 418 10855 10869
intro 10870
mp 10710 1902 10871
intro 10872
gen 10873
mp 265 10854 10874
intro 10875
dne 10876
mp 421 10848 10877
intro 10878
intro 10879
gen 10880
gen 10881
gen 10882
gen 10883
mp 701 10841 10884
intro 10885
imp 662 89
all 10887
+ 657 17
= 658 10889
+ 1 127
= 10891 2564
imp 10892 3139
= 6238 13
imp 10894 3219
all 10895
spec 46 112 1902
spec 10896 17 10897
spec 10893 657 10898
+ 6793 127
= 10900 1
= 606 1
* 652 1
+ 10903 112
+ 6793 112
= 10904 10905
imp 378 2443
imp 121 10907
spec 214 5 1902
spec 10908 1 10909
= 754 652
imp 10911 89
all 10912
imp 10913 89
= 308 878
imp 10915 89
all 10916
imp 10917 89
+ 952 112
= 10919 606
+ 10903 127
= 10921 606
imp 10922 204
imp 10920 10923
imp 10918 10924
= 2418 1397
imp 10926 89
all 10927
imp 10928 89
+ 1302 127
= 10930 613
* 878 1
+ 10932 270
= 10933 613
imp 10934 204
imp 10931 10935
imp 10929 10936
all 10937
= 4887 2217
imp 10939 89
all 10940
imp 10941 89
+ 1398 270
= 10943 779
* 1397 1
+ 10945 17
= 10946 779
imp 10947 204
imp 10944 10948
imp 10942 10949
all 10950
all 10951
= 308 2446
imp 10953 89
all 10954
imp 10955 89
+ 3058 112
= 10957 812
* 2217 1
+ 10959 17
= 10960 812
imp 10961 204
imp 10958 10962
imp 10956 10963
all 10964
all 10965
all 10966
= 658 1351
= 661 1351
imp 10969 204
imp 10968 10970
imp 656 10971
all 10972
all 10973
all 10974
all 10975
spec 670 270 1902
spec 10976 127 10977
spec 10967 17 10978
spec 10952 112 10979
spec 10938 1 10980
spec 10925 5 10981
mp 10914 10982 1902
mp 662 10983 1902
mp 659 10984 1902
mp 108 10910 10985
= 2418 878
imp 10987 89
all 10988
imp 10989 89
= 10900 606
= 10904 606
imp 10992 378
imp 10991 10993
imp 10990 10994
= 4887 1397
imp 10996 89
all 10997
imp 10998 89
+ 1302 270
= 11000 613
+ 10932 127
= 11002 613
imp 11003 204
imp 11001 11004
imp 10999 11005
all 11006
= 4931 2217
imp 11008 89
all 11009
imp 11010 89
+ 1398 606
= 11012 779
imp 11013 10948
imp 11011 11014
all 11015
all 11016
spec 10967 112 10978
spec 11017 17 11018
spec 11007 5 11019
spec 10995 1 11020
mp 656 11021 1902
mp 659 11022 1902
mp 662 11023 1902
mp 204 10986 11024
subst 1022 5 1 11025 3953
subst 1786 1 5 11026 6004
refl 10889
law 11028
subst 10906 5 1 11027 11029
= 1 10919
refl 661
law 11032
subst 11031 661 270 1902 11033
subst 10902 661 10889 11030 11034
subst 10901 270 10889 11035 1902
mp 10890 10899 11036
mp 3025 1902 11037
intro 11038
gen 11039
mp 10888 1902 11040
intro 11041
dne 11042
mp 37 1902 11043
intro 11044
gen 11045
mp 679 1902 11046
intro 11047
dne 11048
intro 11049
mp 687 1902 1902
intro 11051
intro 11052
mp 689 1902 11053
intro 11054
dne 11055
mp 687 11050 11056
intro 11057
mp 401 1902 1902
intro 11059
intro 11060
mp 689 1902 11061
intro 11062
dne 11063
mp 401 11058 11064
intro 11065
mp 690 11066 1902
intro 11067
mp 680 1902 1902
intro 11069
intro 11070
mp 682 1902 11071
intro 11072
dne 11073
mp 680 11068 11074
intro 11075
mp 675 1902 1902
intro 11077
intro 11078
mp 682 1902 11079
intro 11080
dne 11081
mp 675 11076 11082
intro 11083
mp 683 11084 1902
intro 11085
intro 11086
gen 11087
gen 11088
gen 11089
gen 11090
mp 696 10886 11091
intro 11092
s 10900
+ 11094 1
= 11095 10900
imp 11096 89
all 11097
imp 11098 89
spec 181 658 1902
+ 10919 1
= 11101 10900
imp 11102 89
all 11103
imp 11104 89
= 11095 10919
imp 11106 89
all 11107
imp 11108 89
+ 7153 270
s 11110
+ 11111 1
* 878 17
+ 11113 127
= 11112 11114
imp 11115 89
all 11116
imp 11117 89
+ 11114 1
= 11119 5
imp 11120 89
all 11121
imp 11122 89
= 11112 5
imp 11124 89
all 11125
imp 11126 89
imp 11123 11127
imp 11118 11128
* 1397 127
+ 11130 606
s 11131
+ 11132 1
= 11133 17
imp 11134 89
all 11135
imp 11136 89
= 11133 5
imp 11138 89
all 11139
imp 11140 89
imp 108 11141
imp 11137 11142
all 11143
s 658
spec 125 11145 1902
spec 11144 661 11146
spec 11129 658 11147
+ 6793 652
+ 11149 1
= 11150 10919
imp 11151 89
all 11152
imp 11153 89
= 11095 11149
imp 11155 89
all 11156
imp 11157 89
+ 7153 878
= 11112 11159
imp 11160 89
all 11161
imp 11162 89
+ 11159 1
= 11164 5
imp 11165 89
all 11166
imp 11167 89
imp 11168 11127
imp 11163 11169
+ 657 307
spec 11144 11171 11146
spec 11170 661 11172
+ 6793 307
+ 11174 1
= 11175 11149
imp 11176 89
all 11177
imp 11178 89
= 11095 11174
imp 11180 89
all 11181
imp 11182 89
+ 7153 652
= 11112 11184
imp 11185 89
all 11186
imp 11187 89
+ 11184 1
= 11189 5
imp 11190 89
all 11191
imp 11192 89
imp 11193 11127
imp 11188 11194
+ 657 397
spec 11144 11196 11146
spec 11195 11171 11197
= 11145 11196
= 11094 1
imp 11200 11127
spec 110 11145 1902
spec 11201 11196 11202
= 1 11174
addS 657 112
law 11205
refl 11196
law 11207
subst 11204 11196 11145 11206 11208
mp 11199 11203 11209
mp 11183 11198 11210
+ 6793 1
= 11212 6793
imp 11213 89
all 11214
imp 11215 89
+ 7153 1
= 11217 7153
imp 11218 89
all 11219
imp 11220 89
= 2418 5
imp 11222 89
all 11223
imp 11224 89
+ 7153 5
= 11189 11226
imp 11227 89
all 11228
imp 11229 89
imp 11225 11230
imp 11221 11231
+ 11130 1
= 11233 11130
imp 11234 89
all 11235
imp 11236 89
+ 11130 17
+ 11238 1
+ 11130 5
= 11239 11240
imp 11241 89
all 11242
imp 11243 89
imp 108 11244
imp 11237 11245
all 11246
+ 9144 1
= 11248 112
imp 11249 89
all 11250
imp 11251 89
+ 9144 17
+ 11253 1
= 11254 135
imp 11255 89
all 11256
imp 11257 89
imp 108 11258
imp 11252 11259
all 11260
all 11261
spec 144 657 1902
spec 11262 657 11263
spec 11247 397 11264
spec 11232 307 11265
spec 92 657 1902
mp 11216 11266 11267
mp 656 11268 1902
mp 11179 11211 11269
mp 11158 11173 11270
+ 952 1
= 11272 10919
imp 11273 89
all 11274
imp 11275 89
= 11150 952
imp 11277 89
all 11278
imp 11279 89
= 11164 11113
imp 11281 89
all 11282
imp 11283 89
+ 11113 1
= 11285 5
imp 11286 89
all 11287
imp 11288 89
imp 11289 11168
imp 11284 11290
+ 11130 1397
+ 11292 1
= 11293 17
imp 11294 89
all 11295
imp 11296 89
= 11293 5
imp 11298 89
all 11299
imp 11300 89
imp 108 11301
imp 11297 11302
all 11303
spec 125 11171 1902
spec 11304 660 11305
spec 11291 661 11306
* 652 168
+ 11308 1
= 11309 952
imp 11310 89
all 11311
imp 11312 89
= 11150 11308
imp 11314 89
all 11315
imp 11316 89
* 878 397
= 11164 11318
imp 11319 89
all 11320
imp 11321 89
+ 11318 1
= 11323 5
imp 11324 89
all 11325
imp 11326 89
imp 11327 11168
imp 11322 11328
* 307 6
spec 11304 11330 11305
spec 11329 660 11331
= 11171 11330
= 11149 1
imp 11334 11168
spec 110 11171 1902
spec 11335 11330 11336
= 1 11308
mulS 307 5
law 11339
refl 11330
law 11341
subst 11338 11330 11171 11340 11342
mp 11333 11337 11343
mp 11317 11332 11344
= 11323 1302
imp 11346 89
all 11347
imp 11348 89
imp 2173 11349
imp 7152 11350
= 4931 1397
imp 11352 89
all 11353
imp 11354 89
* 1397 17
+ 11356 1
= 11357 1398
imp 11358 89
all 11359
imp 11360 89
imp 108 11361
imp 11355 11362
all 11363
= 9043 112
imp 11365 89
all 11366
imp 11367 89
* 2217 17
+ 11369 1
= 11370 148
imp 11371 89
all 11372
imp 11373 89
imp 108 11374
imp 11368 11375
all 11376
all 11377
spec 157 307 1902
spec 11378 307 11379
spec 11364 6 11380
spec 11351 1 11381
mp 7148 11382 7186
mp 186 11383 1902
mp 11313 11345 11384
mp 11280 11307 11385
= 661 661
spec 11274 17 1902
mp 11387 11388 11033
intro 11389
mp 11276 11386 11390
mp 11154 11271 11391
mp 11109 11148 11392
= 661 658
= 10919 1
imp 11395 11123
spec 110 661 1902
spec 11396 658 11397
= 1 10900
refl 658
law 11400
subst 11399 658 270 1902 11401
subst 11395 270 658 11402 1902
mp 11394 11398 11403
mp 11105 11393 11404
mp 11099 11100 11405
intro 11406
imp 204 89
spec 336 1 1902
spec 335 5 11409
mp 11408 11410 1902
mp 186 11407 11411
intro 11412
dne 11413
intro 11414
intro 11415
intro 11416
gen 11417
gen 11418
gen 11419
gen 11420
gen 11421
gen 11422
mp 671 11093 11423
intro 11424
+ 5 261
= 11426 127
spec 10282 261 1902
* 5 522
+ 17 11429
= 11430 1
= 25 42
spec 15 5 1902
spec 11432 261 11433
subst 11431 262 127 10861 11434
mp 11427 11428 11435
intro 11436
mp 10284 1902 11437
intro 11438
gen 11439
mp 265 10854 11440
intro 11441
dne 11442
intro 11443
gen 11444
gen 11445
gen 11446
gen 11447
mp 651 11425 11448
intro 11449
* 6 270
s 11451
* 11452 1
* 10128 17
s 11454
= 11453 11455
imp 11456 89
all 11457
imp 11458 89
imp 8386 11459
all 11460
imp 11461 89
all 11462
imp 204 466
imp 346 11464
all 11465
* 6 606
s 11467
* 11468 1
* 8749 17
s 11470
= 11469 11471
imp 11472 89
all 11473
imp 11474 89
imp 517 11475
all 11476
imp 11477 89
all 11478
imp 11479 89
imp 11466 11480
imp 458 11481
spec 536 17 1902
spec 11482 5 11483
mp 587 11484 1902
mp 594 11485 1902
+ 10133 112
= 5 11487
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
imp 10717 11492
imp 11493 89
imp 788 9779
imp 772 11495
all 11496
all 11497
imp 11498 89
imp 11494 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
s 10856
* 521 270
+ 11506 17
* 11505 11507
+ 270 11508
= 11509 556
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 554 11514
imp 11515 89
* 10159 112
s 11517
* 10158 613
+ 11519 127
* 11518 11520
+ 613 11521
= 11522 615
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 612 11527
imp 11528 89
imp 622 11529
imp 605 11530
all 11531
all 11532
imp 11533 89
imp 11516 11534
imp 11535 89
s 416
* 255 127
+ 11538 5
* 11537 11539
+ 127 11540
spec 11502 11541 1902
= 25 521
imp 11543 89
all 11544
imp 11545 89
imp 121 8397
spec 175 5 1902
spec 11547 255 11548
= 128 521
imp 11550 89
all 11551
imp 11552 89
imp 2700 121
imp 3772 11554
imp 108 724
imp 1430 11556
all 11557
spec 125 5 1902
spec 11558 112 11559
spec 11555 255 11560
mp 3554 11561 1902
+ 8647 1
= 11563 521
imp 11564 89
all 11565
imp 11566 89
= 128 8647
imp 11568 89
all 11569
imp 11570 89
* 51 270
= 1445 11572
imp 11573 89
all 11574
imp 11575 89
+ 11572 1
= 11577 5
imp 11578 89
all 11579
imp 11580 89
imp 11581 2700
imp 11576 11582
imp 108 9576
imp 3600 11584
all 11585
spec 125 112 1902
spec 11586 7281 11587
spec 11583 255 11588
= 112 7281
imp 3559 2700
spec 110 112 1902
spec 11591 7281 11592
= 1 8647
spec 56 112 1902
refl 7281
law 11596
subst 11594 7281 112 11595 11597
mp 11590 11593 11598
mp 11571 11589 11599
= 128 127
imp 11601 89
all 11602
imp 11603 89
= 313 397
imp 11605 89
all 11606
imp 11607 89
= 313 307
imp 11609 89
all 11610
imp 11611 89
= 11577 657
imp 11613 89
all 11614
imp 11615 89
imp 2700 11616
imp 11612 11617
= 313 652
imp 11619 89
all 11620
imp 11621 89
+ 6879 1
= 11623 952
imp 11624 89
all 11625
imp 11626 89
imp 108 11627
imp 11622 11628
all 11629
= 11623 148
imp 11631 89
all 11632
imp 11633 89
imp 108 11634
imp 587 11635
all 11636
all 11637
spec 157 51 1902
spec 11638 168 11639
spec 11630 112 11640
spec 11618 112 11641
spec 341 17 1902
mp 11608 11642 11643
spec 92 112 1902
mp 11604 11644 11645
mp 11567 11600 11646
mp 11553 11562 11647
mp 11546 11549 11648
mp 554 1902 11649
* 1 11539
+ 11651 127
* 11652 256
+ 11653 5
= 11541 11654
spec 11511 11652 1902
s 564
* 11657 11507
+ 270 11658
* 1 11507
+ 11660 270
* 11661 522
+ 11662 17
= 11659 11663
s 10718
* 10127 606
+ 11666 5
* 11665 11667
+ 606 11668
* 1 11667
+ 11670 606
* 11671 10128
+ 11672 5
= 11669 11673
all 11674
s 10741
* 10158 17
+ 11677 5
* 11676 11678
+ 17 11679
* 1 11678
+ 11681 17
* 11682 10159
+ 11683 5
= 11680 11684
all 11685
all 11686
spec 549 255 1902
spec 11687 127 11688
spec 11675 5 11689
spec 11664 1 11690
mp 11655 11656 11691
intro 11692
mp 11513 11650 11693
intro 11694
mp 11516 1902 11695
= 10796 11521
imp 11697 89
all 11698
imp 11699 89
* 9306 1
= 11701 5
imp 11702 89
all 11703
imp 11704 89
+ 779 5
= 11706 9343
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
imp 9342 11711
imp 11712 89
imp 11705 11713
imp 9350 11714
+ 11666 112
* 11455 11716
= 169 9352
imp 11718 89
all 11719
imp 11720 89
+ 9357 17
= 812 11722
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
imp 11721 11727
imp 11728 89
* 9352 1
= 11730 5
imp 11731 89
all 11732
imp 11733 89
+ 812 5
= 11735 11722
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
imp 11721 11740
imp 11741 89
imp 11734 11742
imp 11729 11743
all 11744
= 169 9900
imp 11746 89
all 11747
imp 11748 89
+ 9905 17
= 1351 11750
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 11749 11755
imp 11756 89
* 9900 1
= 11758 5
imp 11759 89
all 11760
imp 11761 89
+ 1351 5
= 11763 11750
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
imp 11749 11768
imp 11769 89
imp 11762 11770
imp 11757 11771
all 11772
all 11773
= 1600 556
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 554 11779
imp 11780 89
+ 1600 5
= 11782 556
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 554 11787
imp 11788 89
imp 568 11789
imp 11781 11790
all 11791
all 11792
all 11793
spec 582 606 1902
spec 11794 270 11795
spec 11774 5 11796
spec 11745 1 11797
spec 11715 11717 11798
mp 622 11799 1902
= 10796 11518
imp 11801 89
all 11802
imp 11803 89
* 878 613
s 11805
* 11806 127
s 11807
= 11701 11808
imp 11809 89
all 11810
imp 11811 89
* 11808 5
= 11701 11813
imp 11814 89
all 11815
imp 11816 89
imp 11812 11817
= 11730 17
imp 11819 89
all 11820
imp 11821 89
= 11730 69
imp 11823 89
all 11824
imp 11825 89
imp 11822 11826
all 11827
spec 366 11452 1902
spec 11828 11455 11829
spec 11818 11716 11830
= 7 606
imp 11832 89
all 11833
imp 11834 89
* 6 613
s 11836
* 11837 1
= 11838 11808
imp 11839 89
all 11840
imp 11841 89
imp 11835 11842
spec 11843 5 1902
mp 605 11844 1902
mp 11804 11831 11845
mp 11700 11800 11846
intro 11847
intro 11848
gen 11849
gen 11850
mp 11533 11696 11851
intro 11852
mp 11536 11542 11853
intro 11854
mp 11504 1902 11855
intro 11856
gen 11857
mp 11463 11486 11858
intro 11859
dne 11860
intro 11861
intro 11862
intro 11863
gen 11864
gen 11865
gen 11866
gen 11867
mp 646 11450 11868
intro 11869
mp 554 1902 1902
intro 11871
intro 11872
mp 562 1902 11873
intro 11874
dne 11875
mp 554 1902 11876
mp 560 1902 1902
intro 11878
intro 11879
mp 562 1902 11880
intro 11881
dne 11882
+ 606 17
= 11884 11487
imp 11885 89
all 11886
imp 11887 89
= 10718 17
imp 11889 89
all 11890
+ 613 112
+ 10164 127
= 11892 11893
imp 11894 89
all 11895
imp 11896 89
* 8 10128
+ 11898 112
= 11884 11899
spec 11895 8 1902
* 18 10159
+ 11902 127
= 2564 11903
* 5 10128
+ 11905 112
= 1 613
refl 606
law 11908
subst 11907 606 11906 1902 11909
* 17 10159
+ 11911 127
+ 11912 1
= 11913 11903
* 10159 5
= 1 11915
refl 10718
law 11917
subst 11916 10718 17 1902 11918
subst 1749 17 10718 11919 6679
+ 11912 11915
= 11921 1
* 1 5350
* 5 5350
+ 271 112
+ 11924 11925
+ 5 11926
+ 5341 11927
+ 11923 11928
+ 1 11929
= 1 11903
= 11903 1
+ 11924 271
+ 5 11933
+ 5341 11934
+ 11923 11935
+ 1 11936
+ 11937 112
* 270 606
* 5 11939
* 17 11939
+ 11941 6670
+ 17 11942
+ 1122 11943
+ 11940 11944
+ 5 11945
+ 11946 127
= 11947 1
+ 11936 112
+ 1 11949
+ 11945 127
+ 5 11951
= 11952 8
= 11951 1
+ 11935 112
+ 11923 11955
+ 11944 127
+ 11940 11957
+ 11940 1
= 11958 11959
= 11957 1
+ 11934 112
+ 5341 11962
+ 11943 127
+ 1122 11964
+ 1122 1
= 11965 11966
= 11964 1
+ 11933 112
+ 5 11969
+ 11942 127
+ 17 11971
= 11972 25
+ 11942 1
+ 6670 1
+ 11941 11975
= 11974 11976
* 606 613
* 112 11978
+ 11979 5
+ 11980 1
+ 11979 8
= 11981 11982
all 11983
spec 23 11924 1902
spec 11984 271 11985
spec 11977 112 11986
refl 11970
law 11988
subst 11973 11969 11926 11987 11989
+ 11943 1
+ 17 11974
= 11991 11992
+ 112 8
= 159 11994
all 11995
spec 23 5 1902
spec 11996 11933 11997
spec 11993 112 11998
subst 11968 11970 11927 11990 11999
refl 11963
law 12001
subst 11967 11962 11927 12000 12002
+ 11944 1
+ 1122 11991
= 12004 12005
+ 4740 5
+ 12007 1
+ 4740 8
= 12008 12009
all 12010
spec 23 5341 1902
spec 12011 11934 12012
spec 12006 112 12013
subst 11961 11963 11928 12003 12014
refl 11956
law 12016
subst 11960 11955 11928 12015 12017
+ 11945 1
+ 11940 12004
= 12019 12020
* 17 11978
+ 12022 5
+ 12023 1
+ 12022 8
= 12024 12025
all 12026
spec 23 11923 1902
spec 12027 11935 12028
spec 12021 112 12029
subst 11954 11956 11929 12018 12030
refl 11950
law 12032
subst 11953 11949 11929 12031 12033
+ 11946 1
+ 5 12019
= 12035 12036
spec 23 1 1902
spec 22 11936 12038
spec 12037 112 12039
subst 11948 11950 11930 12034 12040
= 11903 10891
= 11902 1
+ 5350 270
+ 51 12044
* 13 12045
+ 5 17
+ 11939 606
+ 51 12048
* 12047 12049
= 12050 1
+ 11923 5341
+ 1 12052
+ 12053 11934
+ 11940 1122
+ 5 12055
+ 12056 11943
= 12057 1
+ 12052 11934
+ 1 12059
+ 12055 11943
+ 5 12061
= 12062 8
+ 12055 1
+ 11940 11966
= 12064 12065
spec 12027 5341 12028
spec 12066 11934 12067
refl 12060
law 12069
subst 12063 12059 11936 12068 12070
+ 12056 1
+ 5 12064
= 12072 12073
spec 22 12052 12038
spec 12074 11934 12075
subst 12058 12060 11937 12071 12076
* 1 12045
* 5 12045
+ 12078 12079
* 5 12049
* 17 12049
+ 12081 12082
= 12083 1
+ 12053 12079
+ 12056 12082
= 12086 12072
= 12082 1
* 5 51
* 5 12044
+ 12089 12090
* 17 51
* 17 12048
+ 12092 12093
= 12094 1
+ 5 12090
+ 17 12093
= 12097 25
+ 11939 1
* 17 12099
+ 11941 70
= 12100 12101
* 112 8
+ 148 355
= 12103 12104
all 12105
spec 74 5 1902
spec 12106 5350 12107
spec 12102 270 12108
refl 12096
law 12110
subst 12098 12090 11933 12109 12111
+ 1 12093
= 12094 12113
refl 12091
law 12115
subst 12114 12089 5 6006 12116
subst 12095 12096 11934 12112 12117
* 17 313
+ 12092 70
= 12119 12120
spec 12106 51 12107
spec 12121 12044 12122
subst 12088 12091 11934 12118 12123
refl 12085
law 12125
subst 12087 12079 11934 12124 12126
+ 1 12082
= 12083 12128
= 12081 1
* 1 12044
+ 52 12131
* 5 12048
+ 12089 12133
= 12134 1
+ 1 12131
+ 5 12133
= 12137 8
* 5 12099
+ 11940 59
= 12139 12140
spec 74 1 1902
spec 73 5350 12142
spec 12141 270 12143
refl 12136
law 12145
subst 12138 12131 12052 12144 12146
+ 1 12133
= 12134 12148
spec 53 1 1902
refl 12132
law 12151
subst 12149 52 1 12150 12152
subst 12135 12136 12053 12147 12153
* 5 313
+ 12089 59
= 12155 12156
spec 73 51 12142
spec 12157 12044 12158
subst 12130 12132 12053 12154 12159
refl 12080
law 12161
subst 12129 12078 12053 12160 12162
subst 12084 12085 12054 12127 12163
* 12047 1
+ 59 70
= 12165 12166
spec 80 1 1902
spec 79 5 12168
spec 12167 12045 12169
subst 12051 12080 12054 12164 12170
subst 12051 12054 11937 12077 12171
* 13 10128
* 12047 10159
= 12174 12165
= 10159 1
+ 12044 51
+ 12048 51
= 12178 1
+ 51 270
+ 5350 12180
+ 11939 313
+ 51 12099
= 12182 12183
+ 11978 8
+ 11978 1
+ 5 12186
= 12185 12187
all 12188
spec 34 5350 1902
spec 12189 51 12190
spec 12184 270 12191
+ 5350 1965
+ 11939 1831
= 12194 12099
+ 1 606
= 1592 12196
spec 15 270 1902
spec 12197 51 12198
refl 12193
law 12200
subst 12195 1965 12180 12199 12201
+ 12048 1
+ 11939 1592
= 12203 12204
+ 11978 5
+ 12206 1
= 12207 12185
all 12208
spec 23 5350 1902
spec 12209 270 12210
spec 12205 51 12211
subst 12179 12193 12181 12202 12212
subst 12179 12181 12045 12192 12213
s 12044
= 1 12178
+ 12044 0
s 12217
+ 12048 0
s 12219
= 12220 193
add0 12044
law 12222
refl 12218
law 12224
subst 12221 12217 12044 12223 12225
addS 12044 0
law 12227
subst 12179 12218 12215 12226 12228
refl 12177
law 12230
subst 12216 12177 12215 12229 12231
= 10159 193
= 10158 1
* 6266 270
* 12180 606
= 12236 1
+ 270 5350
spec 12197 5350 12198
+ 11572 5350
* 51 606
+ 12241 11939
+ 1 11939
= 12242 12243
spec 56 270 1902
refl 12240
law 12246
subst 12244 11572 270 12245 12247
* 12180 1
+ 55 1384
= 12249 12250
+ 51 5
* 12252 1
+ 55 59
= 12253 12254
all 12255
spec 80 51 1902
spec 12256 127 12257
spec 12251 270 12258
subst 12237 12240 12238 12248 12259
subst 12237 12238 12044 12239 12260
= 10158 6040
= 652 1
= 1 1965
= 1965 1
+ 127 0
s 12266
= 5915 193
add0 127
law 12269
refl 12267
law 12271
subst 12268 12266 127 12270 12272
addS 127 0
law 12274
subst 12265 12267 307 12273 12275
refl 1839
law 12277
subst 12264 1839 307 12276 12278
subst 12263 1839 6266 6281 12279
refl 10127
law 12281
subst 12262 307 6266 12280 12282
subst 12234 12235 12044 12261 12283
refl 10128
law 12285
subst 12233 10127 12044 12284 12286
subst 12176 12215 12177 12232 12287
subst 12176 12177 12045 12214 12288
refl 12173
law 12290
subst 12175 10128 12045 12289 12291
= 11902 10164
spec 11432 1 11433
refl 11898
law 12295
subst 12293 8 13 12294 12296
subst 12043 12173 12046 12292 12297
subst 12043 12046 11937 12172 12298
refl 11899
law 12300
subst 12042 11898 11937 12299 12301
subst 11932 11938 11930 12041 12302
subst 11931 11899 11930 12303 12301
+ 11927 12053
+ 6670 127
+ 11941 12306
+ 17 12307
+ 12308 12056
= 12309 1
+ 5341 11926
+ 11923 12311
+ 1 12312
+ 5 12313
+ 1122 12307
+ 11940 12315
+ 5 12316
+ 17 12317
= 12318 1
+ 5 12312
+ 1 12320
+ 17 12316
+ 5 12322
= 12323 8
= 12322 1
+ 5 12311
+ 11923 12326
+ 17 12315
+ 11940 12328
= 12329 11959
+ 17 11966
+ 1122 25
= 12331 12332
+ 5 113
= 11994 12334
all 12335
spec 34 5 1902
spec 12336 5341 12337
spec 12333 11926 12338
refl 12327
law 12340
subst 12330 12326 11928 12339 12341
+ 17 11959
+ 11940 25
= 12343 12344
spec 12336 11923 12337
spec 12345 12311 12346
subst 12325 12327 11929 12342 12347
refl 12321
law 12349
subst 12324 12320 11929 12348 12350
spec 12336 1 12337
spec 32 12312 12352
subst 12319 12321 11930 12351 12353
+ 11926 12053
+ 5 12355
+ 12307 12056
+ 17 12357
= 12358 25
= 12357 1
+ 5341 11925
+ 11923 12361
+ 1 12362
+ 11924 12363
+ 1122 12306
+ 11940 12365
+ 5 12366
+ 11941 12367
= 12368 1
+ 11924 12362
+ 1 12370
+ 11941 12366
+ 5 12372
= 12373 8
= 12372 1
+ 11924 12361
+ 11923 12376
+ 11941 12365
+ 11940 12378
= 12379 11959
+ 11941 11966
+ 11941 1
+ 1122 12382
= 12381 12383
+ 11979 1
+ 5 12385
= 11982 12386
all 12387
spec 34 11924 1902
spec 12388 5341 12389
spec 12384 11925 12390
refl 12377
law 12392
subst 12380 12376 12311 12391 12393
+ 11941 11959
+ 11940 12382
= 12395 12396
spec 12388 11923 12389
spec 12397 12361 12398
subst 12375 12377 12312 12394 12399
refl 12371
law 12401
subst 12374 12370 12312 12400 12402
+ 11941 8
+ 5 12382
= 12404 12405
spec 12388 1 12389
spec 12406 12362 12407
subst 12369 12371 12313 12403 12408
+ 11925 12053
+ 11924 12410
+ 12306 12056
+ 11941 12412
= 12413 12382
= 12412 1
+ 5341 112
+ 11923 12416
+ 1 12417
+ 271 12418
+ 1122 127
+ 11940 12420
+ 5 12421
+ 6670 12422
= 12423 1
+ 271 12417
+ 1 12425
+ 6670 12421
+ 5 12427
= 12428 8
= 12427 1
+ 271 12416
+ 11923 12431
+ 6670 12420
+ 11940 12433
= 12434 11959
+ 6670 11966
+ 1122 11975
= 12436 12437
+ 7481 8
+ 7481 1
+ 5 12440
= 12439 12441
all 12442
spec 34 271 1902
spec 12443 5341 12444
spec 12438 112 12445
refl 12432
law 12447
subst 12435 12431 12361 12446 12448
+ 6670 11959
+ 11940 11975
= 12450 12451
spec 12443 11923 12444
spec 12452 12416 12453
subst 12430 12432 12362 12449 12454
refl 12426
law 12456
subst 12429 12425 12362 12455 12457
+ 6670 8
+ 5 11975
= 12459 12460
spec 12443 1 12444
spec 12461 12417 12462
subst 12424 12426 12363 12458 12463
+ 112 12053
+ 271 12465
+ 127 12056
+ 6670 12467
= 12468 11975
= 12467 1
+ 112 12052
+ 1 12471
+ 127 12055
+ 5 12473
= 12474 8
= 12473 1
+ 112 5341
+ 11923 12477
+ 127 1122
+ 11940 12479
= 12480 11959
= 128 10891
spec 15 112 1902
spec 12482 5341 12483
refl 12478
law 12485
subst 12481 12477 12416 12484 12486
+ 127 11959
+ 11940 128
= 12488 12489
+ 270 8
+ 5 1445
= 12491 12492
all 12493
spec 34 112 1902
spec 12494 11923 12495
spec 12490 5341 12496
subst 12476 12478 12417 12487 12497
refl 12472
law 12499
subst 12475 12471 12417 12498 12500
spec 12494 1 12495
spec 6273 12052 12502
subst 12470 12472 12418 12501 12503
refl 12466
law 12505
subst 12469 12465 12418 12504 12506
+ 12306 1
+ 6670 128
= 12508 12509
+ 7481 5
+ 12511 1
= 12512 12439
all 12513
spec 23 271 1902
spec 12514 112 12515
spec 12510 12053 12516
subst 12415 12466 12419 12507 12517
subst 12415 12419 12363 12464 12518
refl 12411
law 12520
subst 12414 12410 12363 12519 12521
+ 12307 1
+ 11941 12508
= 12523 12524
spec 11984 11925 11985
spec 12525 12053 12526
subst 12360 12411 12364 12522 12527
subst 12360 12364 12313 12409 12528
refl 12356
law 12530
subst 12359 12355 12313 12529 12531
+ 12308 1
+ 17 12523
= 12533 12534
spec 11996 11926 11997
spec 12535 12053 12536
subst 12310 12356 12314 12532 12537
subst 12310 12314 11930 12354 12538
+ 11927 10718
+ 12308 11915
= 12541 12533
= 11915 1
* 12045 1
* 12049 5
= 12545 1
* 12044 1
+ 55 12547
* 12048 5
+ 236 12549
= 12550 1
+ 1 12547
+ 5 12549
= 12553 8
= 12549 1
+ 5400 1384
* 11939 5
+ 12557 7404
= 12558 1
+ 11923 1384
+ 11940 7404
= 12561 11959
= 1643 6040
spec 66 270 1902
spec 12563 1 12564
refl 12560
law 12566
subst 12562 1384 5341 12565 12567
+ 1 7404
= 12558 12569
= 12557 1
* 127 5341
* 270 1122
= 12573 1
* 3178 270
* 271 1
* 5 1384
= 12576 12577
spec 85 127 6170
spec 12578 270 12579
* 991 270
* 5381 606
= 12582 6040
spec 5342 1 5343
refl 12581
law 12585
subst 12583 991 3178 12584 12586
= 1 12582
spec 7408 1 7409
spec 5384 270 12589
subst 12588 12581 12572 12590 12586
subst 12574 12581 12575 12587 12591
subst 12574 12575 11923 12580 12592
* 270 7404
= 12594 1384
refl 5401
law 12596
subst 12595 1384 5341 12565 12597
* 11939 1
* 270 1643
= 12599 12600
spec 7408 270 7409
spec 12601 1 12602
subst 12571 5401 12572 12598 12603
subst 12571 12572 11923 12593 12604
refl 12556
law 12606
subst 12570 5400 11923 12605 12607
subst 12559 12560 12052 12568 12608
* 12048 1
+ 12599 1643
= 12610 12611
* 12206 1
* 11978 1
+ 12614 59
= 12613 12615
all 12616
spec 80 5350 1902
spec 12617 270 12618
spec 12612 1 12619
subst 12555 12556 12052 12609 12620
refl 12552
law 12622
subst 12554 12547 12052 12621 12623
+ 1 12549
= 12550 12625
refl 12548
law 12627
subst 12626 55 1 7778 12628
subst 12551 12552 12053 12624 12629
* 12049 1
+ 55 12610
= 12631 12632
spec 12256 12044 12257
spec 12633 1 12634
subst 12546 12548 12053 12630 12635
= 11915 64
subst 12637 10128 12045 12289 11918
subst 12543 12544 12053 12636 12638
refl 12540
law 12640
subst 12542 10718 12053 12639 12641
+ 1 11915
= 11921 12643
= 11912 1
= 11912 10891
= 11911 1
= 11911 70
refl 11905
law 12649
subst 12648 10128 12045 12289 12650
subst 12647 12079 11934 12124 12651
refl 11906
law 12653
subst 12646 11905 11934 12652 12654
subst 12645 11962 11927 12000 12655
+ 11906 10718
refl 12657
law 12658
subst 12644 11906 11927 12656 12659
subst 11922 12540 12305 12642 12660
subst 11922 12305 11930 12539 12661
subst 11922 11930 11899 12304 12662
subst 11914 10718 17 11920 12663
subst 11904 11906 606 11910 12664
mp 11900 11901 12665
intro 12666
mp 11897 1902 12667
intro 12668
gen 12669
mp 11891 1902 12670
intro 12671
dne 12672
mp 11888 1902 12673
intro 12674
gen 12675
mp 559 11883 12676
intro 12677
dne 12678
mp 573 11877 12679
intro 12680
intro 12681
intro 12682
gen 12683
gen 12684
gen 12685
gen 12686
gen 12687
mp 583 11870 12688
intro 12689
+ 5335 17
* 755 12691
+ 112 12692
= 12693 1
* 1 5358
* 1 4746
* 112 112
* 17 12697
* 1 12698
+ 17 4746
+ 5 12700
+ 12699 12701
+ 12696 12702
+ 12695 12703
+ 64 12704
* 5 12691
+ 12706 112
* 12707 307
+ 12708 17
= 1 12709
= 12709 1
+ 12699 12700
+ 12696 12712
+ 12695 12713
+ 64 12714
+ 12715 5
* 5 5337
* 127 127
* 112 12718
* 5 12719
+ 112 5346
+ 12720 12721
+ 5347 12722
+ 12717 12723
+ 4527 12724
+ 12725 17
= 12726 1
+ 12714 5
+ 64 12728
+ 12724 17
+ 4527 12730
+ 4527 1
= 12731 12732
= 12730 1
+ 12713 5
+ 12695 12735
+ 12723 17
+ 12717 12737
+ 12717 1
= 12738 12739
= 12737 1
+ 12712 5
+ 12696 12742
+ 12722 17
+ 5347 12744
+ 5347 1
= 12745 12746
= 12744 1
+ 12700 5
+ 12699 12749
+ 12721 17
+ 12720 12751
+ 12720 1
= 12752 12753
= 12751 1
+ 5 4746
+ 17 12756
+ 112 25
+ 17 113
= 12758 12759
spec 6274 5 6275
spec 12760 4746 12761
+ 4746 5
+ 17 12763
+ 5346 17
+ 112 12765
= 12766 113
+ 5346 1
+ 1 5346
= 12768 12769
spec 15 4746 1902
spec 12770 5 12771
refl 12764
law 12773
subst 12767 12763 12756 12772 12774
+ 12721 1
+ 112 12768
= 12776 12777
spec 6291 4746 6292
spec 12778 5 12779
subst 12755 12764 12757 12775 12780
subst 12755 12757 12701 12762 12781
refl 12750
law 12783
subst 12754 12749 12701 12782 12784
+ 12722 1
+ 12720 12776
= 12786 12787
* 270 270
* 127 12789
* 17 12790
+ 12791 5
+ 12792 1
+ 12791 8
= 12793 12794
all 12795
spec 23 12699 1902
spec 12796 12700 12797
spec 12788 5 12798
subst 12748 12750 12702 12785 12799
refl 12743
law 12801
subst 12747 12742 12702 12800 12802
+ 12723 1
+ 5347 12786
= 12804 12805
* 17 5350
+ 12807 5
+ 12808 1
+ 12807 8
= 12809 12810
all 12811
spec 23 12696 1902
spec 12812 12712 12813
spec 12806 5 12814
subst 12741 12743 12703 12803 12815
refl 12736
law 12817
subst 12740 12735 12703 12816 12818
+ 12724 1
+ 12717 12804
= 12820 12821
* 17 886
+ 12823 5
+ 12824 1
+ 12823 8
= 12825 12826
all 12827
spec 23 12695 1902
spec 12828 12713 12829
spec 12822 5 12830
subst 12734 12736 12704 12819 12831
refl 12729
law 12833
subst 12733 12728 12704 12832 12834
+ 12725 1
+ 4527 12820
= 12836 12837
+ 12763 1
+ 4746 8
= 12839 12840
all 12841
spec 23 64 1902
spec 12842 12714 12843
spec 12838 5 12844
subst 12727 12729 12705 12835 12845
= 12709 42
= 12708 1
+ 12696 17
+ 64 12849
* 12850 6232
+ 5347 112
+ 4527 12852
* 12853 6266
= 12854 1
+ 64 12695
+ 12856 12713
+ 4527 12717
+ 12858 1
+ 4527 12739
= 12859 12860
spec 12842 12695 12843
spec 12861 12713 12862
* 64 6232
* 12849 6232
+ 12864 12865
* 4527 6266
* 12852 6266
+ 12867 12868
= 12869 1
+ 12856 12865
+ 12858 12868
= 12872 12859
= 12868 1
+ 12696 12699
+ 12875 12700
+ 5347 12720
+ 12877 1
+ 5347 12753
= 12878 12879
spec 12812 12699 12813
spec 12880 12700 12881
* 12696 6232
* 17 6232
+ 12883 12884
* 5347 6266
* 112 6266
+ 12886 12887
= 12888 1
+ 12875 12884
+ 12877 12887
= 12891 12878
= 12887 1
+ 12092 4746
* 112 51
+ 12895 5346
= 12896 12769
spec 53 17 1902
refl 12894
law 12899
subst 12897 12092 17 12898 12900
* 112 313
+ 12895 355
= 12902 12903
* 127 8
+ 4760 991
= 12905 12906
all 12907
spec 74 17 1902
spec 12908 51 12909
spec 12904 112 12910
subst 12893 12894 12700 12901 12911
refl 12890
law 12913
subst 12892 12884 12700 12912 12914
+ 1 12887
= 12888 12916
= 12886 1
* 12696 51
* 12696 112
+ 12919 12920
* 5347 51
* 5347 127
+ 12922 12923
= 12924 1
+ 12696 12920
+ 5347 12923
= 12927 12746
= 12923 1
* 4746 112
* 1 12930
* 5346 127
* 5 12932
= 12933 59
* 5346 1
* 112 991
= 12935 12936
all 6181
spec 86 17 1902
spec 12938 112 12939
spec 12937 112 12940
refl 12931
law 12942
subst 12934 12930 12698 12941 12943
* 5347 1
* 5 12935
= 12945 12946
spec 85 4746 6170
spec 12947 112 12948
subst 12929 12931 12699 12944 12949
refl 12926
law 12951
subst 12928 12920 12699 12950 12952
+ 1 12923
= 12924 12954
spec 53 12696 1902
refl 12921
law 12957
subst 12955 12919 12696 12956 12958
subst 12925 12926 12875 12953 12959
* 5347 313
+ 12922 12945
= 12961 12962
* 12807 8
* 12807 5
* 12807 1
+ 12965 12966
= 12964 12967
all 12968
spec 74 12696 1902
spec 12969 51 12970
spec 12963 112 12971
subst 12918 12921 12875 12960 12972
refl 12885
law 12974
subst 12917 12883 12875 12973 12975
subst 12889 12890 12876 12915 12976
* 12852 1
+ 12945 355
= 12978 12979
* 12808 1
+ 12966 59
= 12981 12982
all 12983
spec 80 12696 1902
spec 12984 17 12985
spec 12980 6232 12986
subst 12874 12885 12876 12977 12987
subst 12874 12876 12713 12882 12988
refl 12871
law 12990
subst 12873 12865 12713 12989 12991
+ 1 12868
= 12869 12993
= 12867 1
* 64 51
* 64 112
+ 12996 12997
* 4527 51
* 4527 127
+ 12999 13000
= 13001 1
+ 64 12997
+ 4527 13000
= 13004 12732
* 4527 1
* 5 70
= 13006 13007
spec 85 5 6170
spec 13008 112 13009
refl 13003
law 13011
subst 13005 12997 12695 13010 13012
+ 1 13000
= 13001 13014
spec 53 64 1902
refl 12998
law 13017
subst 13015 12996 64 13016 13018
subst 13002 13003 12856 13013 13019
* 4527 313
+ 12999 13006
= 13021 13022
* 4746 8
* 4746 5
* 4746 1
+ 13025 13026
= 13024 13027
all 13028
spec 74 64 1902
spec 13029 51 13030
spec 13023 112 13031
subst 12995 12998 12856 13020 13032
refl 12866
law 13034
subst 12994 12864 12856 13033 13035
subst 12870 12871 12857 12992 13036
* 12853 1
+ 13006 12978
= 13038 13039
* 12763 1
+ 13026 59
= 13041 13042
all 13043
spec 80 64 1902
spec 13044 12849 13045
spec 13040 6232 13046
subst 12855 12866 12857 13037 13047
subst 12855 12857 12715 12863 13048
* 12850 397
* 12853 307
= 13051 13038
= 307 1
spec 12482 51 12483
= 1 1839
= 1839 1
= 12267 193
add0 112
law 13058
refl 2572
law 13060
subst 13057 2571 112 13059 13061
addS 112 0
law 13063
subst 13056 2572 397 13062 13064
refl 2559
law 13066
subst 13055 2559 397 13065 13067
subst 13053 2559 6232 13054 13068
refl 13050
law 13070
subst 13052 397 6232 13069 13071
* 1 307
= 12708 13073
= 12707 1
+ 64 12696
+ 13076 17
+ 4527 5347
+ 13078 1
+ 4527 12746
= 13079 13080
spec 12842 12696 12843
spec 13081 17 13082
= 12707 2564
= 12706 1
* 1 12756
* 5 25
+ 4527 59
= 13087 13088
spec 73 5 12142
spec 13089 4746 13090
= 12706 59
= 12691 1
= 12691 42
spec 5372 17 5373
refl 539
law 13096
subst 13094 447 4746 13095 13097
subst 13093 12763 12756 12772 13098
refl 542
law 13100
subst 13092 539 12756 13099 13101
subst 13085 13086 13076 13091 13102
refl 543
law 13104
subst 13084 542 13076 13103 13105
subst 13075 13077 12850 13083 13106
refl 544
law 13108
subst 13074 543 12850 13107 13109
subst 12848 13050 12851 13072 13110
subst 12848 12851 12715 13049 13111
refl 545
law 13113
subst 12847 544 12715 13112 13114
subst 12711 12716 12705 12846 13115
subst 12710 545 12705 13116 13114
+ 12699 12756
+ 12696 13118
+ 12695 13119
+ 64 13120
+ 17 13121
+ 17 5346
+ 12720 13123
+ 5347 13124
+ 12717 13125
+ 4527 13126
+ 112 13127
= 13128 1
+ 17 13120
+ 64 13130
+ 112 13126
+ 4527 13132
= 13133 12732
= 13132 1
+ 17 13119
+ 12695 13136
+ 112 13125
+ 12717 13138
= 13139 12739
= 13138 1
+ 17 13118
+ 12696 13142
+ 112 13124
+ 5347 13144
= 13145 12746
= 13144 1
+ 12699 12757
+ 112 13123
+ 12720 13149
= 13150 12753
refl 13148
law 13152
subst 13151 12757 12701 12762 13153
+ 112 12753
+ 12720 113
= 13155 13156
spec 6274 12699 6275
spec 13157 12756 13158
subst 13147 13148 12702 13154 13159
refl 13143
law 13161
subst 13146 13142 12702 13160 13162
+ 112 12746
+ 5347 113
= 13164 13165
spec 6274 12696 6275
spec 13166 13118 13167
subst 13141 13143 12703 13163 13168
refl 13137
law 13170
subst 13140 13136 12703 13169 13171
+ 112 12739
+ 12717 113
= 13173 13174
spec 6274 12695 6275
spec 13175 13119 13176
subst 13135 13137 12704 13172 13177
refl 13131
law 13179
subst 13134 13130 12704 13178 13180
+ 112 12732
+ 4527 113
= 13182 13183
spec 6274 64 6275
spec 13184 13120 13185
subst 13129 13131 12705 13181 13186
= 12693 113
= 12692 1
+ 1 1192
+ 51 13190
* 13191 12756
+ 5 5353
+ 51 13193
* 13194 13123
= 13195 1
+ 12695 12875
+ 64 13197
+ 12756 13198
+ 12717 12877
+ 4527 13200
+ 13123 13201
= 13202 1
+ 12699 4746
+ 12696 13204
+ 12695 13205
+ 64 13206
+ 5 13207
+ 12720 5346
+ 5347 13209
+ 12717 13210
+ 4527 13211
+ 17 13212
= 13213 1
+ 5 13206
+ 64 13215
+ 17 13211
+ 4527 13217
= 13218 12732
= 13217 1
+ 5 13205
+ 12695 13221
+ 17 13210
+ 12717 13223
= 13224 12739
= 13223 1
+ 5 13204
+ 12696 13227
+ 17 13209
+ 5347 13229
= 13230 12746
+ 17 12753
+ 12720 25
= 13232 13233
spec 12336 12699 12337
spec 13234 4746 13235
refl 13228
law 13237
subst 13231 13227 13118 13236 13238
+ 17 12746
+ 5347 25
= 13240 13241
spec 12336 12696 12337
spec 13242 13204 13243
subst 13226 13228 13119 13239 13244
refl 13222
law 13246
subst 13225 13221 13119 13245 13247
+ 17 12739
+ 12717 25
= 13249 13250
spec 12336 12695 12337
spec 13251 13205 13252
subst 13220 13222 13120 13248 13253
refl 13216
law 13255
subst 13219 13215 13120 13254 13256
+ 17 12732
+ 4527 25
= 13258 13259
spec 12336 64 12337
spec 13260 13206 13261
subst 13214 13216 13121 13257 13262
+ 4746 13198
+ 5 13264
+ 5346 13201
+ 17 13266
= 13267 25
= 13266 1
+ 4746 13197
+ 64 13270
+ 5346 13200
+ 4527 13272
= 13273 12732
= 13272 1
+ 4746 12875
+ 12695 13276
+ 5346 12877
+ 12717 13278
= 13279 12739
= 13278 1
+ 4746 12699
+ 12696 13282
+ 5346 12720
+ 5347 13284
= 13285 12746
spec 12770 12699 12771
refl 13283
law 13288
subst 13286 13282 13204 13287 13289
+ 5346 12746
+ 5347 12768
= 13291 13292
+ 5350 8
+ 5350 1
+ 5 13295
= 13294 13296
all 13297
spec 34 4746 1902
spec 13298 12696 13299
spec 13293 12699 13300
subst 13281 13283 13205 13290 13301
refl 13277
law 13303
subst 13280 13276 13205 13302 13304
+ 5346 12739
+ 12717 12768
= 13306 13307
spec 13298 12695 13299
spec 13308 12875 13309
subst 13275 13277 13206 13305 13310
refl 13271
law 13312
subst 13274 13270 13206 13311 13313
+ 5346 12732
+ 4527 12768
= 13315 13316
spec 13298 64 13299
spec 13317 13197 13318
subst 13269 13271 13207 13314 13319
refl 13265
law 13321
subst 13268 13264 13207 13320 13322
+ 13123 1
+ 17 12768
= 13324 13325
spec 11996 4746 11997
spec 13326 13198 13327
subst 13203 13265 13208 13323 13328
subst 13203 13208 13121 13263 13329
* 51 12756
* 13190 12756
+ 13331 13332
* 51 13123
* 13193 13123
+ 13334 13335
= 13336 1
+ 12756 13332
+ 13123 13335
= 13339 13324
= 13335 1
+ 12695 12699
+ 13076 13342
+ 12717 12720
+ 13078 13344
= 13345 1
+ 12696 13342
+ 64 13347
+ 5347 13344
+ 4527 13349
= 13350 12732
+ 5347 12739
+ 12717 12746
= 13352 13353
+ 12807 1
+ 5 13355
= 12810 13356
all 13357
spec 34 12696 1902
spec 13358 12695 13359
spec 13354 12699 13360
refl 13348
law 13362
subst 13351 13347 13197 13361 13363
spec 13081 13342 13082
subst 13346 13348 13198 13364 13365
* 1192 12756
+ 13086 13367
* 5 13123
* 5353 13123
+ 13369 13370
= 13371 1
+ 13076 13367
+ 13078 13370
= 13374 13079
= 13370 1
* 1192 5
* 1192 4746
+ 13377 13378
* 5353 17
* 5353 5346
+ 13380 13381
= 13382 1
+ 12695 13378
+ 12717 13381
= 13385 12739
= 13381 1
* 112 4746
* 1 13388
* 127 5346
* 5 13390
= 13391 59
= 13390 1
* 447 112
* 5335 127
= 13395 3178
refl 13394
law 13397
subst 13396 447 4746 13095 13398
= 1 13395
* 5335 1
* 127 355
= 13401 13402
spec 5385 17 5386
spec 13403 112 13404
subst 13400 13394 13388 13405 13398
subst 13393 13394 12930 13399 13406
subst 13393 12930 12698 12941 13407
refl 13389
law 13409
subst 13392 13388 12698 13408 13410
spec 6169 4746 6171
subst 13387 13389 12699 13411 13412
refl 13384
law 13414
subst 13386 13378 12699 13413 13415
+ 1 13381
= 13382 13417
= 13380 1
* 1 148
* 5 146
= 13421 59
refl 13420
law 13423
subst 13422 148 5358 5374 13424
spec 6169 5 6171
subst 13419 13420 12695 13425 13426
refl 13379
law 13428
subst 13418 13377 12695 13427 13429
subst 13383 13384 13342 13416 13430
* 5353 25
+ 13380 6167
= 13432 13433
* 5355 8
* 5355 5
* 5355 1
+ 13436 13437
= 13435 13438
all 13439
spec 74 1192 1902
spec 13440 5 13441
spec 13434 4746 13442
subst 13376 13379 13342 13431 13443
refl 13373
law 13445
subst 13375 13367 13342 13444 13446
+ 1 13370
= 13371 13448
refl 13368
law 13450
subst 13449 13086 13076 13091 13451
subst 13372 13373 13343 13447 13452
* 13193 1
+ 59 6167
= 13454 13455
spec 79 1192 12168
spec 13456 12756 13457
subst 13341 13368 13343 13453 13458
subst 13341 13343 13198 13366 13459
refl 13338
law 13461
subst 13340 13332 13198 13460 13462
+ 1 13335
= 13336 13464
= 13334 1
* 51 4746
+ 236 13467
* 51 5346
+ 6879 13469
= 13470 1
+ 5 13467
+ 17 13469
= 13473 25
spec 56 4746 1902
refl 13472
law 13476
subst 13474 13467 4746 13475 13477
+ 1 13469
= 13470 13479
spec 56 5 1902
refl 13468
law 13482
subst 13480 236 5 13481 13483
subst 13471 13472 12756 13478 13484
* 51 25
+ 6879 55
= 13486 13487
* 51 8
+ 236 55
= 13489 13490
all 13491
spec 74 51 1902
spec 13492 5 13493
spec 13488 4746 13494
subst 13466 13468 12756 13485 13495
refl 13333
law 13497
subst 13465 13331 12756 13496 13498
subst 13337 13338 13199 13463 13499
* 13194 1
+ 55 13454
= 13501 13502
spec 12256 13190 12257
spec 13503 12756 13504
subst 13196 13333 13199 13500 13505
subst 13196 13199 13121 13330 13506
* 13191 539
* 13194 12691
= 13509 13501
refl 13508
law 13511
subst 13510 539 12756 13099 13512
* 1 12691
= 12692 13514
= 755 1
+ 13190 51
+ 13193 51
= 13518 1
+ 51 1192
+ 1 13520
+ 5 313
+ 51 8
= 13522 13523
spec 34 1 1902
spec 33 51 13525
spec 13524 1192 13526
+ 1192 51
+ 1 13528
+ 5353 51
+ 5 13530
= 13531 8
+ 5353 1
+ 1 5353
= 13533 13534
spec 15 1192 1902
spec 13535 51 13536
refl 13529
law 13538
subst 13532 13528 13520 13537 13539
+ 13193 1
+ 5 13533
= 13541 13542
spec 22 1192 12038
spec 13543 51 13544
subst 13519 13529 13521 13540 13545
subst 13519 13521 13191 13527 13546
s 13190
= 1 13518
+ 13190 0
s 13550
+ 13193 0
s 13552
= 13553 193
add0 13190
law 13555
refl 13551
law 13557
subst 13554 13550 13190 13556 13558
addS 13190 0
law 13560
subst 13519 13551 13548 13559 13561
refl 13517
law 13563
subst 13549 13517 13548 13562 13564
= 755 193
= 657 1
* 6232 1
* 6266 5
= 13569 1
+ 55 355
+ 236 4760
= 13572 1
+ 1 355
+ 5 4760
= 13575 8
refl 13574
law 13577
subst 13576 355 1192 6174 13578
+ 1 4760
= 13572 13580
refl 13571
law 13582
subst 13581 55 1 7778 13583
subst 13573 13574 13190 13579 13584
* 6266 1
+ 55 991
= 13586 13587
spec 12256 112 12257
spec 13588 1 13589
subst 13570 13571 13190 13585 13590
= 657 64
refl 402
law 13593
subst 13592 397 6232 13069 13594
subst 13567 13568 13190 13591 13595
refl 538
law 13597
subst 13566 402 13190 13596 13598
subst 13516 13548 13517 13565 13599
subst 13516 13517 13191 13547 13600
refl 540
law 13602
subst 13515 538 13191 13601 13603
subst 13189 13508 13192 13513 13604
subst 13189 13192 13121 13507 13605
refl 541
law 13607
subst 13188 540 13121 13606 13608
subst 12694 13122 12705 13187 13609
subst 12694 12705 545 13117 13610
gen 13611
gen 13612
gen 13613
gen 13614
mp 550 12690 13615
intro 13616
imp 517 11459
all 13618
imp 13619 89
all 13620
imp 13621 89
imp 204 13622
all 13623
spec 13623 1 1902
mp 92 13625 7963
intro 13626
imp 401 11459
all 13628
imp 13629 89
all 13630
imp 13631 89
imp 334 13632
imp 13623 13633
all 13634
imp 7687 528
all 13636
imp 13637 89
all 13638
imp 13639 89
imp 97 13640
ind 13623
* 6 112
s 13643
* 13644 1
* 256 0
s 13646
= 13645 13647
imp 13648 89
all 13649
imp 13650 89
imp 7687 13651
all 13652
spec 13638 0 1902
mp 13653 13654 7711
intro 13655
intro 13656
mp 13641 13642 13657
spec 10677 5 10678
mp 102 13659 10680
mp 334 13660 1902
mp 204 1902 13661
= 7 307
imp 13663 89
all 13664
imp 13665 89
* 10159 17
s 13667
= 11469 13668
imp 13669 89
all 13670
imp 13671 89
imp 13666 13672
all 13673
imp 13674 89
all 13675
imp 13676 89
* 478 5
= 13678 11665
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
all 13683
= 113 112
imp 13685 89
all 13686
imp 13687 89
* 608 5
= 13689 11676
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
imp 8386 13696
imp 11604 13697
imp 10157 13698
imp 10154 13699
imp 9717 2101
imp 346 13701
all 13702
* 774 5
s 11701
= 13704 13705
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 334 13712
imp 10284 13713
imp 13703 13714
imp 10203 13715
all 13716
= 313 613
imp 13718 89
all 13719
imp 13720 89
imp 462 3594
imp 346 13722
all 13723
* 807 5
* 9426 1
s 13726
= 13725 13727
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
imp 334 13734
imp 473 13735
imp 13724 13736
imp 13721 13737
all 13738
all 13739
spec 494 112 1902
spec 13740 17 13741
spec 13717 17 13742
spec 13700 5 13743
mp 458 13744 1902
mp 469 13745 1902
spec 92 17 1902
mp 13688 13746 13747
mp 829 13748 1902
= 7 652
imp 13750 89
all 13751
imp 13752 89
* 11806 17
s 13754
= 11838 13755
imp 13756 89
all 13757
imp 13758 89
imp 13753 13759
all 13760
imp 13761 89
all 13762
imp 13763 89
= 7 878
imp 13765 89
all 13766
imp 13767 89
* 10428 1
* 10459 17
s 13770
= 13769 13771
imp 13772 89
all 13773
imp 13774 89
imp 13768 13775
all 13776
imp 13777 89
all 13778
imp 13779 89
* 127 13755
+ 13781 17
* 11806 13782
s 13783
= 11838 13784
imp 13785 89
all 13786
imp 13787 89
imp 13753 13788
all 13789
* 17 11665
+ 13791 1
spec 13778 13792 1902
* 807 1
= 13794 5
imp 13795 89
all 13796
imp 13797 89
s 11915
* 11518 13799
* 112 13799
+ 13801 5
* 10159 13802
s 13803
= 1 13784
* 11806 1
s 13806
* 127 13807
+ 13808 1
* 11806 13809
s 13810
* 11808 13807
= 13811 13812
* 10459 1
s 13814
* 5 13815
+ 13816 1
* 10459 13817
s 13818
* 10459 5
s 13820
* 13821 13815
= 13819 13822
all 13823
spec 505 10159 1902
spec 13824 112 13825
spec 13813 5 13826
refl 13804
law 13828
subst 13805 13804 13800 13827 13829
imp 1756 89
* 11808 13755
= 11838 13832
imp 13833 89
all 13834
imp 13835 89
* 10459 270
s 13837
= 13794 13838
imp 13839 89
all 13840
imp 13841 89
* 13838 5
= 13794 13843
imp 13844 89
all 13845
imp 13846 89
imp 13842 13847
= 11758 17
imp 13849 89
all 13850
imp 13851 89
= 11758 69
imp 13853 89
all 13854
imp 13855 89
imp 13852 13856
all 13857
* 193 606
s 13859
spec 366 13860 1902
spec 13858 11518 13861
spec 13848 13799 13862
= 13769 13838
imp 13864 89
all 13865
imp 13866 89
imp 11835 13867
spec 13868 1 1902
spec 210 1 1902
spec 209 127 13870
spec 232 1 1902
spec 231 127 13872
mp 13753 13873 1902
mp 3558 13871 13874
mp 13831 13875 1902
mp 7935 13869 13876
mp 11842 13863 13877
mp 13836 1902 13878
intro 13879
* 10459 112
s 13881
* 13838 13882
= 13769 13883
imp 13884 89
all 13885
imp 13886 89
subst 1786 1 127 1902 6004
* 878 779
s 13889
* 13890 1
= 13891 5
imp 13892 89
all 13893
imp 13894 89
* 13799 11518
= 1 13832
* 11808 1
* 1 11808
= 13898 13899
spec 66 11518 1902
spec 13900 13799 13901
refl 13800
law 13903
subst 13897 13800 13896 13902 13904
* 9396 1
= 13906 13755
imp 13907 89
all 13908
imp 13909 89
= 13891 13882
imp 13911 89
all 13912
imp 13913 89
* 13882 5
= 13891 13915
imp 13916 89
all 13917
imp 13918 89
imp 13914 13919
* 1397 812
s 13921
* 13922 1
= 13923 17
imp 13924 89
all 13925
imp 13926 89
= 13923 69
imp 13928 89
all 13929
imp 13930 89
imp 13927 13931
all 13932
spec 366 9367 1902
spec 13933 13799 13934
spec 13920 11518 13935
* 9367 17
= 13937 13799
spec 13908 17 1902
mp 13938 13939 1902
intro 13940
mp 13910 13936 13941
subst 13895 13896 13800 13905 13942
subst 13887 127 1 13888 13943
mp 13836 1902 13944
intro 13945
mp 13831 13880 13946
intro 13947
dne 13948
subst 13798 13800 13804 13830 13949
intro 13950
gen 13951
mp 13790 13793 13952
intro 13953
mp 13780 1902 13954
intro 13955
gen 13956
mp 13681 1902 13957
intro 13958
dne 13959
mp 13764 1902 13960
intro 13961
gen 13962
mp 13684 13749 13963
intro 13964
dne 13965
mp 13677 1902 13966
intro 13967
gen 13968
mp 13621 13662 13969
intro 13970
dne 13971
intro 13972
intro 13973
gen 13974
mp 13635 13658 13975
mp 13624 13627 13976
intro 13977
intro 13978
gen 13979
gen 13980
mp 537 13617 13981
intro 13982
s 148
* 17 13984
+ 13985 5
* 112 13986
s 13987
= 13988 1
* 17 17
* 5 13990
* 1 13991
+ 1479 4527
+ 13992 13993
+ 51 13994
s 447
* 13996 13984
= 1 13997
= 13997 1
+ 51 4527
+ 51 1479
* 14000 14001
+ 51 4746
+ 51 5358
* 14003 14004
= 14005 1
+ 13992 4527
+ 14001 14007
* 5 12698
+ 14009 4746
+ 14004 14010
= 14011 1
+ 1479 14007
+ 51 14013
+ 5358 14010
+ 51 14015
= 14016 313
+ 14009 1
+ 5358 14018
+ 5358 1
+ 14009 14020
= 14019 14021
+ 5337 8
+ 5337 1
+ 5 14024
= 14023 14025
all 14026
spec 34 1479 1902
spec 14027 13992 14028
spec 14022 4527 14029
refl 14014
law 14031
subst 14017 14013 13994 14030 14032
+ 14004 1
+ 51 14020
= 14034 14035
+ 12252 1
= 14037 13523
all 14038
spec 23 51 1902
spec 14039 1479 14040
spec 14036 14007 14041
subst 14012 14014 13995 14033 14042
* 51 14001
* 4527 14001
+ 14044 14045
* 51 14004
* 4746 14004
+ 14047 14048
= 14049 1
+ 14001 14045
+ 14004 14048
= 14052 14034
= 14048 1
+ 4527 13992
+ 4746 1
+ 1 4746
= 14056 14057
spec 15 4527 1902
spec 14058 13992 14059
* 4527 1479
+ 12999 14061
* 4746 51
* 4746 5358
+ 14063 14064
= 14065 1
+ 4527 14061
+ 4746 14064
= 14068 14056
= 14064 1
* 1 13990
* 5 14071
* 5 12697
* 17 14073
= 14074 1
* 64 13990
spec 13008 13990 13009
* 59 13990
* 69 12697
* 1 12697
= 14079 14080
= 70 1479
spec 66 5 1902
spec 14082 1 14083
refl 14078
law 14085
subst 14081 59 64 14084 14086
= 1 14079
spec 5366 1 5367
spec 84 13990 14089
subst 14088 14078 14072 14090 14086
subst 14075 14078 14076 14087 14091
subst 14075 14076 13992 14077 14092
* 17 1479
* 5 14094
* 112 5358
* 17 14096
= 14097 70
= 14096 1
* 1479 17
* 5358 1
* 5 355
= 14101 14102
spec 85 17 6170
spec 14103 17 14104
* 70 17
* 148 112
= 14107 1192
= 355 1192
spec 66 17 1902
spec 14109 1 14110
refl 14106
law 14112
subst 14108 70 1479 14111 14113
= 1 14107
spec 12938 1 12939
spec 5365 17 14116
subst 14115 14106 14094 14117 14113
subst 14099 14106 14100 14114 14118
subst 14099 14100 14071 14105 14119
refl 14095
law 14121
subst 14098 14094 14071 14120 14122
* 17 355
= 13026 14124
spec 5366 17 5367
spec 14125 1479 14126
subst 14070 14095 14072 14123 14127
subst 14070 14072 13992 14093 14128
refl 14067
law 14130
subst 14069 14061 13992 14129 14131
+ 1 14064
= 14065 14133
spec 53 4527 1902
refl 14062
law 14136
subst 14134 12999 4527 14135 14137
subst 14066 14067 14055 14132 14138
* 4746 313
+ 14063 13026
= 14140 14141
* 5346 8
+ 5349 12935
= 14143 14144
all 14145
spec 74 4527 1902
spec 14146 51 14147
spec 14142 1479 14148
subst 14054 14062 14055 14139 14149
subst 14054 14055 14007 14060 14150
refl 14051
law 14152
subst 14053 14045 14007 14151 14153
+ 1 14048
= 14049 14155
= 14047 1
* 51 51
* 51 1479
+ 14158 14159
* 51 5358
+ 14158 14161
= 14162 1
+ 51 14159
+ 51 14161
= 14165 313
spec 56 1479 1902
refl 14164
law 14168
subst 14166 14159 1479 14167 14169
+ 1 14161
= 14162 14171
spec 56 51 1902
refl 14160
law 14174
subst 14172 14158 51 14173 14175
subst 14163 14164 14001 14170 14176
* 51 313
+ 14158 55
= 14178 14179
spec 13492 51 13493
spec 14180 1479 14181
subst 14157 14160 14001 14177 14182
refl 14046
law 14184
subst 14156 14044 14001 14183 14185
subst 14050 14051 14008 14154 14186
* 14003 1
+ 55 13026
= 14188 14189
spec 12256 4527 12257
spec 14190 14001 14191
subst 14006 14046 14008 14187 14192
subst 14006 14008 13995 14043 14193
* 14000 496
* 14003 13984
= 14196 14188
= 13984 1
+ 1479 51
+ 1 5358
= 14020 14200
spec 15 1479 1902
spec 14201 51 14202
s 1479
+ 5358 51
= 1 14205
= 14205 1
+ 1479 0
s 14208
+ 5358 0
s 14210
= 14211 193
add0 1479
law 14213
refl 14209
law 14215
subst 14212 14208 1479 14214 14216
addS 1479 0
law 14218
subst 14207 14209 14204 14217 14219
refl 14199
law 14221
subst 14206 14199 14204 14220 14222
= 13984 193
refl 496
law 14225
subst 14224 70 1479 14111 14226
subst 14198 14204 14199 14223 14227
subst 14198 14199 14001 14203 14228
refl 14195
law 14230
subst 14197 496 14001 14229 14231
* 1 13984
= 13997 14233
= 13996 1
+ 4527 51
spec 14058 51 14059
s 4527
+ 4746 51
= 1 14239
= 14239 1
+ 4527 0
s 14242
+ 4746 0
s 14244
= 14245 193
add0 4527
law 14247
refl 14243
law 14249
subst 14246 14242 4527 14248 14250
addS 4527 0
law 14252
subst 14241 14243 14238 14251 14253
refl 14236
law 14255
subst 14240 14236 14238 14254 14256
= 13996 193
spec 14109 5 14110
refl 501
law 14260
subst 14258 69 4527 14259 14261
subst 14235 14238 14236 14257 14262
subst 14235 14236 14000 14237 14263
refl 502
law 14265
subst 14234 501 14000 14264 14266
subst 13999 14195 14002 14232 14267
subst 13999 14002 13995 14194 14268
subst 13998 502 13995 14269 14266
+ 13994 51
+ 5358 4746
+ 14009 14272
+ 14273 51
= 14274 1
+ 51 13993
+ 13992 14276
+ 14009 313
+ 51 14018
= 14278 14279
* 17 12719
+ 14281 8
+ 14281 1
+ 5 14283
= 14282 14284
all 14285
spec 34 13992 1902
spec 14286 51 14287
spec 14280 13993 14288
+ 13993 51
+ 13992 14290
+ 14272 51
+ 14009 14292
= 14293 14018
= 14292 1
+ 1479 14000
+ 5358 313
= 14297 14035
spec 14027 51 14028
spec 14298 4527 14299
+ 1479 14236
+ 5358 14239
= 14302 14020
refl 14301
law 14304
subst 14303 14236 14000 14237 14305
+ 14272 1
+ 5358 14056
= 14307 14308
+ 5337 5
+ 14310 1
= 14311 14023
all 14312
spec 23 1479 1902
spec 14313 4527 14314
spec 14309 51 14315
subst 14295 14301 14296 14306 14316
subst 14295 14296 14276 14300 14317
refl 14291
law 14319
subst 14294 14290 14276 14318 14320
+ 14273 1
+ 14009 14307
= 14322 14323
+ 14281 5
+ 14325 1
= 14326 14282
all 14327
spec 23 13992 1902
spec 14328 13993 14329
spec 14324 51 14330
subst 14275 14291 14277 14321 14331
subst 14275 14277 13995 14289 14332
s 13994
= 1 14274
+ 13994 0
s 14336
+ 14273 0
s 14338
= 14339 193
add0 13994
law 14341
refl 14337
law 14343
subst 14340 14336 13994 14342 14344
addS 13994 0
law 14346
subst 14275 14337 14334 14345 14347
refl 14271
law 14349
subst 14335 14271 14334 14348 14350
= 13988 193
= 13987 1
* 1 4527
+ 14354 5
+ 1 14355
* 17 14356
* 5 4746
+ 14358 17
+ 5 14359
* 112 14360
= 14361 1
* 17 14355
+ 70 14363
* 112 14359
+ 148 14365
= 14366 1
+ 1479 14363
+ 5358 14365
= 14369 14020
= 14365 1
* 17 14354
+ 14372 69
* 112 14358
+ 14374 447
= 14375 1
+ 13992 69
+ 14009 447
= 14378 14018
refl 14377
law 14380
subst 14379 69 4527 14259 14381
+ 1 447
= 14375 14383
= 14374 1
* 17 4527
* 1 14386
* 5 13388
= 14388 59
= 13388 1
* 4527 17
spec 14125 17 14126
* 69 17
= 13394 1192
refl 14393
law 14395
subst 14394 69 4527 14259 14396
= 1 13394
* 112 70
= 1337 14399
spec 12938 5 12939
spec 14400 17 14401
subst 14398 14393 14386 14402 14396
subst 14390 14393 14391 14397 14403
subst 14390 14391 13991 14392 14404
refl 14387
law 14406
subst 14389 14386 13991 14405 14407
* 1479 4527
spec 14103 4527 14104
* 70 4527
* 148 4746
= 14412 12696
refl 14411
law 14414
subst 14413 70 1479 14111 14415
= 1 14412
spec 5365 4527 14116
subst 14417 14411 14372 14418 14415
subst 14385 14411 14409 14416 14419
subst 14385 14409 14387 14410 14420
subst 14385 14387 13992 14408 14421
refl 14373
law 14423
subst 14384 14372 13992 14422 14424
subst 14376 14377 14007 14382 14425
+ 14358 1
* 112 14427
+ 14374 355
= 14428 14429
spec 12908 14354 12909
spec 14430 5 14431
subst 14371 14373 14007 14426 14432
refl 14368
law 14434
subst 14370 14363 14007 14433 14435
+ 1 14365
= 14366 14437
refl 14364
law 14439
subst 14438 70 1479 14111 14440
subst 14367 14368 14013 14436 14441
spec 12908 1 12909
spec 12105 14355 14443
subst 14362 14364 14013 14442 14444
subst 14362 14013 13994 14030 14445
= 13987 355
= 13986 1
+ 14355 1
+ 14359 5
= 14450 1
+ 14354 13
+ 14358 8
+ 5 14427
= 14453 14454
* 17 5346
+ 14456 8
+ 14456 1
+ 5 14458
= 14457 14459
all 14460
spec 34 14354 1902
spec 14461 1 14462
spec 14455 5 14463
+ 14354 8
+ 14358 18
= 14466 14427
refl 14465
law 14468
subst 14467 8 13 12294 14469
+ 14359 1
+ 14358 25
= 14471 14472
+ 14456 5
+ 14474 1
= 14475 14457
all 14476
spec 23 14354 1902
spec 14477 5 14478
spec 14473 1 14479
subst 14451 14465 14452 14470 14480
subst 14451 14452 14356 14464 14481
= 13986 13
= 13985 1
* 5 14001
* 17 14004
= 14486 1
+ 5 14354
spec 11432 14354 11433
* 5 1479
+ 12089 14490
* 17 5358
+ 12092 14492
= 14493 1
+ 5 14490
+ 17 14492
= 14496 25
= 14492 1
* 64 17
spec 13008 17 13009
* 59 17
* 69 112
= 14502 1192
refl 14501
law 14504
subst 14503 59 64 14084 14505
= 1 14502
spec 84 17 14089
subst 14507 14501 14490 14508 14505
subst 14498 14501 14499 14506 14509
subst 14498 14499 14354 14500 14510
refl 14495
law 14512
subst 14497 14490 14354 14511 14513
+ 1 14492
= 14493 14515
refl 14491
law 14517
subst 14516 12089 5 6006 14518
subst 14494 14495 14488 14514 14519
spec 12121 1479 12122
subst 14487 14491 14488 14520 14521
subst 14487 14488 14355 14489 14522
= 13985 70
refl 497
law 14525
subst 14524 496 14001 14229 14526
subst 14484 14485 14355 14523 14527
refl 498
law 14529
subst 14483 497 14355 14528 14530
subst 14448 14449 14356 14482 14531
refl 499
law 14533
subst 14447 498 14356 14532 14534
subst 14353 14357 13994 14446 14535
refl 500
law 14537
subst 14352 499 13994 14536 14538
subst 13989 14334 14271 14351 14539
subst 13989 14271 13995 14333 14540
subst 13989 13995 502 14270 14541
gen 14542
gen 14543
gen 14544
mp 506 13983 14545
intro 14546
* 8749 5
* 9367 1
s 14549
= 14548 14550
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
= 58 270
imp 14558 89
all 14559
spec 10156 193 1902
spec 341 1 1902
mp 341 14561 14562
= 113 127
imp 14564 89
all 14565
imp 14566 89
imp 724 186
imp 10012 14568
spec 7700 17 7701
spec 14569 112 14570
+ 193 5
= 14572 17
spec 515 5 1902
+ 6 17
= 14575 1
+ 51 13
+ 168 5
= 1 14578
= 14578 1
+ 2561 5
= 14581 1
+ 51 18
= 14583 313
refl 13523
law 14585
subst 14584 8 13 12294 14586
+ 2561 1
+ 51 25
= 14588 14589
spec 14039 5 14040
spec 14590 1 14591
subst 14582 13523 14577 14587 14592
= 14578 13
= 168 1
spec 11432 51 11433
= 1 2558
= 2558 1
= 2570 193
add0 5
law 14600
refl 7843
law 14602
subst 14599 7842 5 14601 14603
addS 5 0
law 14605
subst 14598 7843 6 14604 14606
refl 7837
law 14608
subst 14597 7837 6 14607 14609
subst 14595 7837 12252 14596 14610
refl 7
law 14612
subst 14594 6 12252 14611 14613
subst 14580 14037 14577 14593 14614
subst 14579 7 14577 14615 14613
+ 313 5
spec 14039 1 14040
spec 14038 5 14618
= 14575 42
refl 14572
law 14621
subst 14620 193 313 7863 14622
subst 14576 14617 14577 14619 14623
subst 14576 14577 7 14616 14624
subst 14576 7 17 1902 14625
mp 14573 14574 14626
intro 14627
mp 517 14571 14628
mp 14567 14629 1902
mp 8386 14563 14630
* 10306 5
s 13906
= 14632 14633
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
* 8749 1
* 8748 8748
* 8748 14642
s 14643
= 14641 14644
imp 14645 89
all 14646
= 313 8748
imp 14648 89
all 14649
imp 14650 89
spec 445 474 1902
= 313 657
imp 14653 89
all 14654
imp 14655 89
imp 346 14656
imp 11612 14657
spec 353 168 1902
spec 14658 270 14659
mp 11608 14660 11643
mp 10203 14661 1902
mp 14651 14652 14662
* 652 779
s 14664
* 14665 5
s 13891
= 14666 14667
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
* 307 17
* 307 10305
* 14675 14676
+ 14677 5
* 10306 14678
= 14679 14633
imp 14680 89
all 14681
imp 14682 89
* 397 8748
* 2531 14684
+ 14685 1
spec 14672 14686 1902
* 8749 14686
* 9367 14685
s 14689
= 14688 14690
spec 14681 14685 1902
= 14679 1
* 8749 14685
+ 14694 14641
* 10306 14677
+ 14696 14632
= 14697 1
+ 14694 14644
* 10305 10305
* 10305 14700
s 14701
+ 14696 14702
= 14703 1
* 607 14685
s 14705
+ 14694 14706
* 9305 14677
s 14708
+ 14696 14709
= 14710 1
+ 8749 607
* 14712 14685
s 14713
+ 10306 9305
* 14715 14677
s 14716
* 1 14677
s 14718
= 14717 14719
= 1 9396
= 9396 1
+ 397 168
* 14723 606
s 14724
+ 307 397
* 14726 613
s 14727
= 14728 1
+ 8748 607
s 14730
= 1 14715
+ 10306 1
+ 10305 1
s 14734
= 14733 14735
spec 11 8748 1902
spec 14736 607 14737
refl 14712
law 14739
subst 14732 14712 14731 14738 14740
= 14728 193
* 14726 1
+ 660 402
= 14743 14744
+ 652 5
* 14746 1
+ 10903 59
= 14747 14748
all 14749
spec 80 397 1902
spec 14750 168 14751
spec 14745 606 14752
refl 14725
law 14754
subst 14742 14724 14730 14753 14755
subst 14729 14731 14712 14741 14756
s 6063
= 9396 14758
+ 397 17
s 14760
= 1 14726
addS 397 17
law 14763
refl 14723
law 14765
subst 14762 14723 14761 14764 14766
= 652 193
+ 307 112
= 1 14769
refl 14760
law 14771
subst 14770 14760 127 1902 14772
refl 307
law 14774
subst 14768 127 14760 14773 14775
subst 12263 14761 14723 14767 14776
refl 9367
law 14778
subst 14759 307 14723 14777 14779
subst 14722 14725 14712 14757 14780
subst 14721 9367 14712 14781 14779
refl 14714
law 14783
subst 14720 14712 9367 14782 14784
+ 14694 14705
s 14786
+ 14696 14708
s 14788
= 14789 193
= 1 14716
* 14715 1
* 10306 1
* 9305 1
+ 14793 14794
= 14792 14795
+ 14665 5
* 14797 1
* 14665 1
+ 14799 59
= 14798 14800
all 14801
spec 80 8749 1902
spec 14802 607 14803
spec 14796 14685 14804
refl 14713
law 14806
subst 14791 14713 14786 14805 14807
refl 14787
law 14809
subst 14790 14786 14713 14808 14810
addS 14694 14705
law 14812
subst 14711 14787 14714 14811 14813
subst 14711 14714 14690 14785 14814
+ 14696 193
= 14703 14816
= 1 14708
= 14708 1
* 168 2531
* 606 14684
* 14820 14821
* 613 14676
* 1 14823
= 14824 14701
* 397 14675
= 1 14826
= 14826 1
* 168 5
* 397 14829
* 397 17
* 307 14831
= 14832 660
refl 14830
law 14834
subst 14833 14829 606 1902 14835
+ 14358 5358
+ 4527 14837
+ 5 14838
= 1 14832
= 14832 1
+ 5 4527
* 6232 14842
* 6266 12700
= 14844 1
+ 14842 14837
+ 12700 1
+ 17 14056
= 14847 14848
spec 11996 4527 11997
spec 14849 14837 14850
* 51 14842
* 112 14842
+ 14852 14853
* 51 12700
* 127 12700
+ 14855 14856
= 14857 1
+ 14842 14853
+ 12700 14856
= 14860 14847
= 14856 1
+ 5358 14358
+ 1 5337
= 14024 14864
spec 15 5358 1902
spec 14865 14358 14866
* 112 4527
+ 148 14868
* 127 4746
+ 146 14870
= 14871 1
+ 5358 14868
+ 5337 14870
= 14874 14024
= 14870 1
* 5 447
* 17 5335
= 14878 70
refl 14877
law 14880
subst 14879 447 4746 13095 14881
* 5358 17
spec 5362 17 5368
* 148 17
* 146 112
= 14886 1192
refl 14885
law 14888
subst 14887 148 5358 5374 14889
= 1 14886
spec 5380 17 5387
subst 14891 14885 14868 14892 14889
subst 14876 14885 14883 14890 14893
subst 14876 14883 14877 14884 14894
subst 14876 14877 14358 14882 14895
refl 14873
law 14897
subst 14875 14868 14358 14896 14898
+ 1 14870
= 14871 14900
refl 14869
law 14902
subst 14901 148 5358 5374 14903
subst 14872 14873 14863 14899 14904
* 127 25
+ 146 991
= 14906 14907
* 270 8
+ 5381 1384
= 14909 14910
all 14911
spec 74 112 1902
spec 14912 5 14913
spec 14908 4527 14914
subst 14862 14869 14863 14905 14915
subst 14862 14863 14837 14867 14916
refl 14859
law 14918
subst 14861 14853 14837 14917 14919
+ 1 14856
= 14857 14921
= 14855 1
* 51 4527
+ 236 14924
+ 6879 13467
= 14926 1
+ 5 14924
+ 17 13467
= 14929 25
spec 56 4527 1902
refl 14928
law 14932
subst 14930 14924 4527 14931 14933
+ 1 13467
= 14926 14935
refl 14925
law 14937
subst 14936 236 5 13481 14938
subst 14927 14928 14842 14934 14939
spec 13488 4527 13494
subst 14923 14925 14842 14940 14941
refl 14854
law 14943
subst 14922 14852 14842 14942 14944
subst 14858 14859 14846 14920 14945
spec 13588 14842 13589
subst 14845 14854 14846 14946 14947
subst 14845 14846 14839 14851 14948
* 6232 14829
* 6266 14831
= 14951 13586
= 14831 1
* 2561 5
* 6232 17
= 14955 1
+ 236 69
+ 6879 447
= 14958 1
+ 5 69
+ 17 447
= 14961 25
refl 14960
law 14963
subst 14962 69 4527 14259 14964
= 14958 14383
refl 14957
law 14967
subst 14966 236 5 13481 14968
subst 14959 14960 14842 14965 14969
= 13568 13571
spec 12256 17 12257
spec 14971 5 14972
subst 14956 14957 14842 14970 14973
= 14831 1479
refl 14829
law 14976
subst 14975 168 2561 2585 14977
subst 14953 14954 14842 14974 14978
refl 14950
law 14980
subst 14952 14829 14842 14979 14981
* 1 14831
= 14832 14983
subst 14984 397 6232 13069 14835
subst 14841 14950 14843 14982 14985
subst 14841 14843 14839 14949 14986
subst 14840 14830 14839 14987 14835
+ 5 5358
* 2561 14989
+ 17 5337
* 6232 14991
= 14992 1
+ 4527 14358
+ 14989 14994
+ 4746 14456
+ 14991 14996
= 14997 1
+ 5358 14994
+ 5 14999
+ 5337 14996
+ 17 15001
= 15002 25
= 15001 1
+ 4527 14863
+ 5337 14456
+ 4746 15006
= 15007 14056
refl 15005
law 15009
subst 15008 14863 14837 14867 15010
+ 5337 14056
+ 4746 14024
= 15012 15013
+ 886 8
+ 886 1
+ 5 15016
= 15015 15017
all 15018
spec 34 5358 1902
spec 15019 4527 15020
spec 15014 14358 15021
subst 15004 15005 14838 15011 15022
refl 15000
law 15024
subst 15003 14999 14838 15023 15025
+ 14991 1
+ 17 14024
= 15027 15028
spec 11996 5358 11997
spec 15029 14994 15030
subst 14998 15000 14839 15026 15031
* 51 14989
* 17 14989
+ 15033 15034
* 51 14991
* 112 14991
+ 15036 15037
= 15038 1
+ 14989 15034
+ 14991 15037
= 15041 15027
= 15037 1
+ 69 14492
* 112 5337
+ 447 15045
= 15046 1
+ 4527 14492
+ 4746 15045
= 15049 14056
= 15045 1
* 4527 112
spec 14125 112 14126
* 447 127
= 15054 3178
refl 14502
law 15056
subst 15055 69 4527 14259 15057
= 1 15054
spec 14400 112 14401
subst 15059 14502 14492 15060 15057
subst 15051 14502 15052 15058 15061
subst 15051 15052 14358 15053 15062
refl 15048
law 15064
subst 15050 14492 14358 15063 15065
+ 1 15045
= 15046 15067
refl 15044
law 15069
subst 15068 69 4527 14259 15070
subst 15047 15048 14994 15066 15071
* 112 25
+ 447 355
= 15073 15074
spec 12908 5 12909
spec 15075 5358 15076
subst 15043 15044 14994 15072 15077
refl 15040
law 15079
subst 15042 15034 14994 15078 15080
+ 1 15037
= 15038 15082
= 15036 1
+ 236 14161
* 51 5337
+ 6879 15086
= 15087 1
+ 5 14161
+ 17 15086
= 15090 25
spec 56 5358 1902
refl 15089
law 15093
subst 15091 14161 5358 15092 15094
+ 1 15086
= 15087 15096
refl 15085
law 15098
subst 15097 236 5 13481 15099
subst 15088 15089 14989 15095 15100
spec 13488 5358 13494
subst 15084 15085 14989 15101 15102
refl 15035
law 15104
subst 15083 15033 14989 15103 15105
subst 15039 15040 14995 15081 15106
spec 14971 14989 14972
subst 14993 15035 14995 15107 15108
subst 14993 14995 14839 15032 15109
* 2561 2531
* 6232 14675
= 15112 13568
= 14675 1
* 6232 5
* 6266 17
= 15116 1
+ 236 148
+ 6879 146
= 15119 1
+ 5 148
+ 17 146
= 15122 25
refl 15121
law 15124
subst 15123 148 5358 5374 15125
+ 1 146
= 15119 15127
refl 15118
law 15129
subst 15128 236 5 13481 15130
subst 15120 15121 14989 15126 15131
spec 13588 5 13589
subst 15117 15118 14989 15132 15133
= 14675 1479
refl 2531
law 15136
subst 15135 397 6232 13069 15137
subst 15114 15115 14989 15134 15138
refl 15111
law 15140
subst 15113 2531 14989 15139 15141
* 1 14675
= 14826 15143
refl 14820
law 15145
subst 15144 168 2561 2585 15146
subst 14828 15111 14990 15142 15147
subst 14828 14990 14839 15110 15148
subst 14828 14839 14830 14988 15149
subst 14828 14830 8748 14836 15150
subst 14827 14820 8748 15151 15146
* 10305 1
= 15153 14701
= 1 14823
= 14823 1
* 606 397
* 15157 8748
* 613 307
* 15159 10305
* 1 10305
= 15160 15161
spec 8157 397 8158
refl 15158
law 15164
subst 15162 15157 8748 15163 15165
= 1 15160
* 15159 1
* 613 660
= 15168 15169
spec 8184 397 8185
spec 15170 8748 15171
subst 15167 15158 14821 15172 15165
subst 15156 15158 14642 15166 15173
refl 14821
law 15175
subst 15155 14821 14642 15174 15176
refl 14643
law 15178
subst 15154 14642 14821 15177 15179
subst 14825 8748 14820 15152 15180
* 14675 1
* 9305 15182
* 14826 2347
= 15183 15184
* 9351 59
* 657 2816
= 15186 15187
all 15188
* 6793 59
* 952 70
= 15190 15191
all 15192
all 15193
spec 453 168 1902
spec 15194 606 15195
spec 15189 2531 15196
spec 15185 14684 15197
subst 14819 14822 14643 15181 15198
refl 14705
law 15200
subst 14818 14705 14643 15199 15201
refl 14699
law 15203
subst 14817 14643 14705 15202 15204
subst 14704 14707 14690 14815 15205
+ 14696 1
= 14697 15207
refl 14695
law 15209
subst 15208 14641 14644 1902 15210
subst 14698 14699 14690 15206 15211
+ 14677 1
* 10306 15213
+ 14696 14793
= 15214 15215
* 14665 8
+ 14666 14799
= 15217 15218
all 15219
spec 74 8749 1902
spec 15220 14685 15221
spec 15216 1 15222
subst 14693 14695 14690 15212 15223
mp 14691 14692 15224
intro 15225
mp 14683 14687 15226
intro 15227
mp 14674 1902 15228
intro 15229
gen 15230
mp 14647 14663 15231
intro 15232
dne 15233
mp 14640 1902 15234
intro 15235
gen 15236
mp 14560 14631 15237
intro 15238
dne 15239
mp 14557 1902 15240
intro 15241
gen 15242
mp 333 1902 15243
intro 15244
dne 15245
intro 15246
intro 15247
intro 15248
intro 15249
gen 15250
gen 15251
gen 15252
gen 15253
mp 495 14547 15254
intro 15255
* 5335 69
= 15257 1
* 112 83
* 112 69
* 127 15260
= 15261 1
* 112 13007
* 146 148
= 1 15264
spec 5380 70 5387
refl 449
law 15267
subst 15265 449 15263 15266 15268
= 15261 991
= 15260 1
* 17 148
= 1 15272
= 15272 1
= 15272 70
refl 13007
law 15276
subst 15275 70 1479 14111 15277
subst 15274 14490 14354 14511 15278
subst 15273 13007 14354 15279 15277
* 17 64
= 14868 1
* 1 69
= 14877 59
refl 15283
law 15285
subst 15284 69 4527 14259 15286
* 1479 5
spec 14103 5 14104
* 70 5
= 14885 1479
refl 15290
law 15292
subst 15291 70 1479 14111 15293
= 1 14885
spec 5365 5 14116
subst 15295 15290 15281 15296 15293
subst 15282 15290 15288 15294 15297
subst 15282 15288 15283 15289 15298
subst 15282 15283 14354 15287 15299
= 15260 355
refl 83
law 15302
subst 15301 59 64 14084 15303
subst 15271 15281 14354 15300 15304
subst 15271 14354 13007 15280 15305
refl 15259
law 15307
subst 15270 83 13007 15306 15308
subst 15262 15263 449 15269 15309
spec 13403 59 13404
subst 15258 15259 449 15310 15311
gen 15312
gen 15313
gen 15314
gen 15315
mp 454 15256 15316
intro 15317
spec 436 1 1902
mp 346 15319 1902
* 168 1
* 17 13990
s 15322
= 15321 15323
imp 15324 89
all 15325
imp 15326 89
s 59
* 6 15328
= 15329 440
spec 15325 15328 1902
s 64
* 193 15332
* 1 1
* 1 15334
s 15335
= 15333 15336
subst 1022 5 193 1902 3953
* 6 5
s 15339
* 8984 15340
= 15341 1
+ 15334 15335
+ 15334 15343
+ 15334 15344
+ 1 15345
+ 1 15346
+ 1 15347
+ 51 15348
+ 51 15349
* 193 193
* 193 15351
s 15352
* 6 6
* 6 15354
s 15355
= 1 15356
= 15356 1
+ 15349 51
+ 438 439
+ 438 15360
+ 438 15361
+ 5 15362
+ 5 15363
+ 5 15364
+ 51 15365
+ 15366 51
= 15367 1
+ 15348 51
+ 51 15369
+ 15365 51
+ 51 15371
= 15372 313
= 15371 1
+ 51 15347
+ 1 15375
spec 13524 15347 13526
+ 15347 51
+ 1 15378
+ 15364 51
+ 5 15380
= 15381 8
= 15380 1
+ 51 15346
+ 1 15384
spec 13524 15346 13526
+ 15346 51
+ 1 15387
+ 15363 51
+ 5 15389
= 15390 8
= 15389 1
+ 51 15345
+ 1 15393
spec 13524 15345 13526
+ 15345 51
+ 1 15396
+ 15362 51
+ 5 15398
= 15399 8
= 15398 1
+ 51 15344
+ 15334 15402
+ 438 313
+ 438 1
+ 51 15405
= 15404 15406
+ 13990 8
+ 13990 1
+ 5 15409
= 15408 15410
all 15411
spec 34 15334 1902
spec 15412 51 15413
spec 15407 15344 15414
+ 15344 51
+ 15334 15416
+ 15361 51
+ 438 15418
= 15419 15405
= 15418 1
+ 51 15343
+ 15334 15422
spec 15407 15343 15414
+ 15343 51
+ 15334 15425
+ 15360 51
+ 438 15427
= 15428 15405
= 15427 1
+ 51 15335
+ 15334 15431
spec 15407 15335 15414
+ 15335 51
+ 15334 15434
+ 439 51
+ 438 15436
= 15437 15405
+ 439 1
+ 1 439
= 15439 15440
spec 15 15335 1902
spec 15441 51 15442
refl 15435
law 15444
subst 15438 15434 15431 15443 15445
+ 15360 1
+ 438 15439
= 15447 15448
+ 13990 5
+ 15450 1
= 15451 15408
all 15452
spec 23 15334 1902
spec 15453 15335 15454
spec 15449 51 15455
subst 15430 15435 15432 15446 15456
subst 15430 15432 15422 15433 15457
refl 15426
law 15459
subst 15429 15425 15422 15458 15460
+ 15361 1
+ 438 15447
= 15462 15463
spec 15453 15343 15454
spec 15464 51 15465
subst 15421 15426 15423 15461 15466
subst 15421 15423 15402 15424 15467
refl 15417
law 15469
subst 15420 15416 15402 15468 15470
+ 15362 1
+ 438 15462
= 15472 15473
spec 15453 15344 15454
spec 15474 51 15475
subst 15401 15417 15403 15471 15476
subst 15401 15403 15393 15415 15477
refl 15397
law 15479
subst 15400 15396 15393 15478 15480
+ 15363 1
+ 5 15472
= 15482 15483
spec 22 15345 12038
spec 15484 51 15485
subst 15392 15397 15394 15481 15486
subst 15392 15394 15384 15395 15487
refl 15388
law 15489
subst 15391 15387 15384 15488 15490
+ 15364 1
+ 5 15482
= 15492 15493
spec 22 15346 12038
spec 15494 51 15495
subst 15383 15388 15385 15491 15496
subst 15383 15385 15375 15386 15497
refl 15379
law 15499
subst 15382 15378 15375 15498 15500
+ 15365 1
+ 5 15492
= 15502 15503
spec 22 15347 12038
spec 15504 51 15505
subst 15374 15379 15376 15501 15506
subst 15374 15376 15349 15377 15507
refl 15370
law 15509
subst 15373 15369 15349 15508 15510
+ 15366 1
+ 51 15502
= 15512 15513
spec 14039 15348 14040
spec 15514 51 15515
subst 15368 15370 15350 15511 15516
s 15349
= 1 15367
+ 15349 0
s 15520
+ 15366 0
s 15522
= 15523 193
add0 15349
law 15525
refl 15521
law 15527
subst 15524 15520 15349 15526 15528
addS 15349 0
law 15530
subst 15368 15521 15518 15529 15531
refl 15359
law 15533
subst 15519 15359 15518 15532 15534
= 15356 193
= 15355 1
+ 1 15334
+ 1 15538
+ 51 15539
* 313 15540
+ 5 438
+ 5 15542
+ 51 15543
* 12252 15544
= 15545 1
+ 1 15344
+ 15540 15547
+ 5 15361
+ 15544 15549
= 15550 1
+ 15539 15547
+ 51 15552
+ 15543 15549
+ 51 15554
= 15555 313
= 15554 1
+ 15538 15547
+ 1 15558
+ 15542 15549
+ 5 15560
= 15561 8
= 15560 1
+ 15334 15547
+ 1 15564
+ 438 15549
+ 5 15566
= 15567 8
+ 438 8
+ 5 15405
= 15569 15570
spec 15412 1 15413
spec 15571 15344 15572
refl 15565
law 15574
subst 15568 15564 15346 15573 15575
+ 15542 1
= 15577 15570
spec 22 15334 12038
spec 15578 15547 15579
subst 15563 15565 15347 15576 15580
refl 15559
law 15582
subst 15562 15558 15347 15581 15583
+ 15543 1
+ 5 15577
= 15585 15586
spec 22 15538 12038
spec 15587 15547 15588
subst 15557 15559 15348 15584 15589
refl 15553
law 15591
subst 15556 15552 15348 15590 15592
+ 15544 1
+ 51 15585
= 15594 15595
spec 14039 15539 14040
spec 15596 15547 15597
subst 15551 15553 15349 15593 15598
* 51 15540
* 1 15540
+ 15600 15601
* 51 15544
* 5 15544
+ 15603 15604
= 15605 1
+ 15540 15601
+ 15544 15604
= 15608 15594
= 15604 1
* 1 15539
+ 52 15611
* 5 15543
+ 12089 15613
= 15614 1
+ 1 15611
+ 5 15613
= 15617 8
= 15613 1
* 1 15538
+ 15334 15620
* 5 15542
+ 438 15622
= 15623 15405
* 5 8
+ 438 59
= 15625 15626
spec 73 1 12142
spec 15627 15334 15628
refl 15621
law 15630
subst 15624 15620 15343 15629 15631
spec 15627 15538 15628
subst 15619 15621 15344 15632 15633
refl 15616
law 15635
subst 15618 15611 15344 15634 15636
+ 1 15613
= 15614 15638
refl 15612
law 15640
subst 15639 52 1 12150 15641
subst 15615 15616 15547 15637 15642
spec 12157 15539 12158
subst 15610 15612 15547 15643 15644
refl 15607
law 15646
subst 15609 15601 15547 15645 15647
+ 1 15604
= 15605 15649
= 15603 1
* 51 15539
+ 14158 15652
* 51 15543
+ 14158 15654
= 15655 1
+ 51 15652
+ 51 15654
= 15658 313
= 15654 1
* 51 15538
+ 55 15661
* 51 15542
+ 236 15663
= 15664 1
+ 1 15661
+ 5 15663
= 15667 8
= 15663 1
* 51 15334
+ 55 15670
* 51 438
+ 236 15672
= 15673 1
+ 1 15670
+ 5 15672
= 15676 8
spec 56 15334 1902
refl 15675
law 15679
subst 15677 15670 15334 15678 15680
+ 1 15672
= 15673 15682
refl 15671
law 15684
subst 15683 55 1 7778 15685
subst 15674 15675 15538 15681 15686
spec 13492 1 13493
spec 13491 15334 15688
subst 15669 15671 15538 15687 15689
refl 15666
law 15691
subst 15668 15661 15538 15690 15692
+ 1 15663
= 15664 15694
refl 15662
law 15696
subst 15695 55 1 7778 15697
subst 15665 15666 15539 15693 15698
spec 13491 15538 15688
subst 15660 15662 15539 15699 15700
refl 15657
law 15702
subst 15659 15652 15539 15701 15703
+ 1 15654
= 15655 15705
refl 15653
law 15707
subst 15706 14158 51 14173 15708
subst 15656 15657 15540 15704 15709
spec 14180 15539 14181
subst 15651 15653 15540 15710 15711
refl 15602
law 15713
subst 15650 15600 15540 15712 15714
subst 15606 15607 15548 15648 15715
spec 12256 1 12257
spec 12255 15540 15717
subst 15546 15602 15548 15716 15718
subst 15546 15548 15349 15599 15719
* 313 15351
* 12252 15354
= 15722 12253
= 15354 1
* 313 313
* 12252 12252
= 15726 1
+ 313 15538
spec 14038 15538 14618
* 1 313
+ 14178 15730
* 51 12252
* 5 12252
+ 15732 15733
= 15734 1
+ 313 15730
+ 12252 15733
= 15737 14037
= 15733 1
+ 52 15334
+ 12089 438
+ 1 438
= 15741 15742
refl 15740
law 15744
subst 15743 52 1 12150 15745
spec 12157 1 12158
subst 15739 15740 15538 15746 15747
refl 15736
law 15749
subst 15738 15730 15538 15748 15750
+ 1 15733
= 15734 15752
= 15732 1
+ 14158 236
= 15755 1
+ 51 55
+ 51 236
= 15758 313
refl 15757
law 15760
subst 15759 55 1 7778 15761
+ 1 236
= 15755 15763
refl 14179
law 15765
subst 15764 14158 51 14173 15766
subst 15756 15757 313 15762 15767
spec 14180 1 14181
subst 15754 14179 313 15768 15769
refl 15731
law 15771
subst 15753 14178 313 15770 15772
subst 15735 15736 15728 15751 15773
spec 12255 313 15717
subst 15727 15731 15728 15774 15775
subst 15727 15728 15540 15729 15776
* 313 193
* 12252 6
= 15779 12253
refl 15778
law 15781
subst 15780 193 313 7863 15782
* 1 6
= 15354 15784
refl 15351
law 15786
subst 15785 193 313 7863 15787
subst 15724 15778 15725 15783 15788
subst 15724 15725 15540 15777 15789
refl 15721
law 15791
subst 15723 15351 15540 15790 15792
* 1 15354
= 15355 15794
refl 15352
law 15796
subst 15795 193 313 7863 15797
subst 15537 15721 15541 15793 15798
subst 15537 15541 15349 15720 15799
refl 15353
law 15801
subst 15536 15352 15349 15800 15802
subst 15358 15518 15359 15535 15803
subst 15358 15359 15350 15517 15804
subst 15357 15353 15350 15805 15802
+ 51 313
+ 51 15538
* 15807 15808
+ 51 12252
+ 51 15542
* 15810 15811
= 15812 1
+ 1 15547
+ 51 15814
+ 15808 15815
+ 5 15549
+ 51 15817
+ 15811 15818
= 15819 1
+ 15538 15815
+ 51 15821
+ 15542 15818
+ 51 15823
= 15824 313
= 15823 1
+ 15334 15815
+ 1 15827
+ 438 15818
+ 5 15829
= 15830 8
= 15829 1
+ 15334 15814
+ 51 15833
+ 438 15817
+ 51 15835
= 15836 313
= 15835 1
spec 15571 15547 15572
subst 15838 15565 15347 15576 15839
refl 15834
law 15841
subst 15837 15833 15347 15840 15842
spec 15407 15814 15414
subst 15832 15834 15375 15843 15844
refl 15828
law 15846
subst 15831 15827 15375 15845 15847
spec 15578 15815 15579
subst 15826 15828 15376 15848 15849
subst 15826 15376 15349 15377 15850
refl 15822
law 15852
subst 15825 15821 15349 15851 15853
+ 15811 1
+ 51 15577
= 15855 15856
spec 14039 15538 14040
spec 15857 15815 15858
subst 15820 15822 15350 15854 15859
* 51 15808
* 313 15808
+ 15861 15862
* 51 15811
* 12252 15811
+ 15864 15865
= 15866 1
+ 15808 15862
+ 15811 15865
= 15869 15855
= 15865 1
+ 1 15343
+ 15808 15872
+ 5 15360
+ 15811 15874
= 15875 1
+ 15538 15872
+ 51 15877
+ 15542 15874
+ 51 15879
= 15880 313
= 15879 1
+ 15334 15872
+ 1 15883
+ 438 15874
+ 5 15885
= 15886 8
spec 15571 15343 15572
refl 15884
law 15889
subst 15887 15883 15547 15888 15890
spec 15578 15872 15579
subst 15882 15884 15814 15891 15892
refl 15878
law 15894
subst 15881 15877 15814 15893 15895
spec 15857 15872 15858
subst 15876 15878 15815 15896 15897
* 1 15808
+ 15861 15899
* 5 15811
+ 15864 15901
= 15902 1
+ 15808 15899
+ 15811 15901
= 15905 15855
= 15901 1
+ 52 15620
+ 12089 15622
= 15909 1
+ 1 15620
+ 5 15622
= 15912 8
refl 15911
law 15914
subst 15913 15620 15343 15629 15915
+ 1 15622
= 15909 15917
refl 15908
law 15919
subst 15918 52 1 12150 15920
subst 15910 15911 15872 15916 15921
spec 12157 15538 12158
subst 15907 15908 15872 15922 15923
refl 15904
law 15925
subst 15906 15899 15872 15924 15926
+ 1 15901
= 15902 15928
= 15864 1
+ 14158 15661
+ 14158 15663
= 15932 1
+ 51 15661
+ 51 15663
= 15935 313
refl 15934
law 15937
subst 15936 15661 15538 15690 15938
= 15932 15694
refl 15931
law 15941
subst 15940 14158 51 14173 15942
subst 15933 15934 15808 15939 15943
spec 14180 15538 14181
subst 15930 15931 15808 15944 15945
refl 15900
law 15947
subst 15929 15861 15808 15946 15948
subst 15903 15904 15873 15927 15949
spec 12255 15808 15717
subst 15871 15900 15873 15950 15951
subst 15871 15873 15815 15898 15952
refl 15868
law 15954
subst 15870 15862 15815 15953 15955
+ 1 15865
= 15866 15957
refl 15863
law 15959
subst 15958 15861 15808 15946 15960
subst 15867 15868 15816 15956 15961
* 15810 1
+ 55 12253
= 15963 15964
spec 12256 313 12257
spec 15965 15808 15966
subst 15813 15863 15816 15962 15967
subst 15813 15816 15350 15860 15968
* 193 1
s 15970
* 15807 15971
* 15810 15340
= 15973 15963
= 15340 1
+ 15538 51
+ 15542 51
= 15977 1
+ 51 15334
+ 1 15979
spec 13524 15334 13526
+ 15334 51
+ 1 15982
+ 438 51
+ 5 15984
= 15985 8
= 15405 15742
spec 15 15334 1902
spec 15987 51 15988
refl 15983
law 15990
subst 15986 15982 15979 15989 15991
spec 15578 51 15579
subst 15978 15983 15980 15992 15993
subst 15978 15980 15808 15981 15994
s 15538
= 1 15977
+ 15538 0
s 15998
+ 15542 0
s 16000
= 16001 193
add0 15538
law 16003
refl 15999
law 16005
subst 16002 15998 15538 16004 16006
addS 15538 0
law 16008
subst 15978 15999 15996 16007 16009
refl 15976
law 16011
subst 15997 15976 15996 16010 16012
= 15340 193
= 15339 1
* 313 1
* 12252 5
= 16017 1
+ 55 15334
+ 236 438
= 16020 15742
refl 16019
law 16022
subst 16021 55 1 7778 16023
spec 12255 1 15717
subst 16018 16019 15538 16024 16025
= 15339 64
refl 15970
law 16028
subst 16027 193 313 7863 16029
subst 16015 16016 15538 16026 16030
refl 15971
law 16032
subst 16014 15970 15538 16031 16033
subst 15975 15996 15976 16013 16034
subst 15975 15976 15808 15995 16035
refl 15972
law 16037
subst 15974 15971 15808 16036 16038
* 1 15340
= 15341 16040
s 193
= 8984 1
+ 313 51
+ 12252 51
= 16045 1
+ 51 1924
+ 51 7837
= 16048 313
refl 16047
law 16050
subst 16049 1924 313 7836 16051
spec 14038 51 14618
subst 16046 16047 15807 16052 16053
s 313
= 1 16045
+ 313 0
s 16057
+ 12252 0
s 16059
= 16060 193
add0 313
law 16062
refl 16058
law 16064
subst 16061 16057 313 16063 16065
addS 313 0
law 16067
subst 16046 16058 16055 16066 16068
refl 16044
law 16070
subst 16056 16044 16055 16069 16071
= 8984 193
refl 16042
law 16074
subst 16073 193 313 7863 16075
subst 16043 16055 16044 16072 16076
subst 16043 16044 15807 16054 16077
* 16042 15971
refl 16079
law 16080
subst 16041 16042 15807 16078 16081
subst 15342 15972 15809 16039 16082
subst 15342 15809 15350 15969 16083
subst 15342 15350 15353 15806 16084
subst 15337 193 5 15338 16085
mp 15330 15331 16086
intro 16087
mp 15327 1902 16088
intro 16089
gen 16090
mp 196 15320 16091
intro 16092
dne 16093
intro 16094
gen 16095
mp 446 15318 16096
intro 16097
spec 198 1 1902
imp 346 7942
spec 189 0 1902
spec 16100 1 16101
mp 346 16102 1902
mp 7941 16103 7949
intro 16104
mp 192 16099 16105
intro 16106
gen 16107
mp 437 16098 16108
intro 16109
imp 424 89
all 16111
= 10698 17
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
imp 705 16117
imp 16118 89
imp 16119 89
all 16120
imp 16121 89
* 193 5
spec 414 16123 1902
spec 16122 17 16124
imp 713 89
all 16126
imp 16127 89
spec 16126 1 1902
imp 10705 713
* 475 1
+ 16131 5
= 16132 606
imp 16133 89
all 16134
imp 16135 89
imp 16136 89
imp 8473 16137
imp 16138 89
imp 16139 8482
all 16140
= 417 613
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
imp 260 16146
imp 16147 89
= 613 262
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
imp 260 16153
imp 16154 89
imp 16148 16155
all 16156
all 16157
spec 428 112 1902
spec 16158 17 16159
spec 16141 5 16160
spec 16130 1 16161
mp 424 16162 1902
mp 269 16129 16163
intro 16164
mp 16128 1902 16165
intro 16166
gen 16167
mp 16112 16125 16168
intro 16169
dne 16170
gen 16171
gen 16172
gen 16173
mp 435 16110 16174
intro 16175
mp 423 1902 10844
intro 16177
dne 16178
mp 260 1902 16179
mp 421 1902 1902
intro 16181
intro 16182
mp 423 1902 16183
intro 16184
dne 16185
spec 558 1 1902
= 1 10857
subst 16188 417 127 1902 10867
subst 4771 417 262 10868 16189
mp 263 16187 16190
intro 16191
mp 560 1902 16192
intro 16193
gen 16194
mp 420 16186 16195
intro 16196
dne 16197
mp 266 16180 16198
intro 16199
intro 16200
gen 16201
gen 16202
gen 16203
gen 16204
mp 429 16176 16205
intro 16206
= 403 168
imp 16208 89
all 16209
imp 16210 89
imp 16211 89
imp 401 16212
imp 16213 89
imp 16214 89
all 16215
imp 16216 89
imp 413 16217
all 16218
+ 15321 5
= 16220 0
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
imp 7671 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
ind 413
+ 58 0
= 16232 0
imp 16233 89
all 16234
imp 16235 89
imp 16236 89
imp 341 16237
imp 16238 89
spec 16228 0 1902
mp 341 1902 14562
* 193 0
+ 16242 0
= 16243 0
spec 16234 0 1902
* 6 0
+ 16246 0
= 16247 1
mul0 193
law 16249
add0 16242
law 16251
subst 16248 16242 0 16250 16252
mp 16244 16245 16253
intro 16254
mp 16236 16241 16255
intro 16256
mp 16239 16240 16257
intro 16258
mp 16230 16231 16259
+ 660 5
= 16261 397
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
imp 13666 16266
imp 16267 89
imp 16268 89
all 16269
imp 16270 89
mp 407 1902 1902
intro 16272
intro 16273
mp 409 1902 16274
intro 16275
dne 16276
+ 10903 5
= 16278 307
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
imp 13753 16283
imp 16284 89
imp 16285 89
all 16286
imp 16287 89
= 6 397
imp 16289 89
= 8687 307
imp 16291 89
all 16292
imp 16293 89
+ 660 168
= 16295 397
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
imp 16294 16300
imp 16301 89
spec 16286 6 1902
imp 14595 89
= 8692 5
imp 16305 89
all 16306
imp 16307 89
imp 16304 16308
imp 2173 16309
spec 210 6 1902
spec 16310 397 16311
mp 10033 16312 1902
mp 16290 16313 1902
mp 16294 1902 16314
+ 402 6
= 16316 168
spec 16297 1 1902
+ 657 168
= 16319 1
s 403
s 10889
= 16322 193
refl 16321
law 16324
subst 16323 403 17 1902 16325
addS 402 5
law 16327
subst 16320 16321 168 16326 16328
mp 16317 16318 16329
intro 16330
mp 16299 16315 16331
intro 16332
mp 16302 16303 16333
intro 16334
mp 16288 1902 16335
intro 16336
+ 660 0
= 16338 397
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
imp 11612 16343
imp 16344 89
spec 16286 0 1902
spec 341 112 1902
mp 11612 1902 16347
* 397 193
+ 16349 0
= 16350 168
spec 16340 193 1902
+ 11330 0
= 16353 1
+ 402 397
= 11171 1
+ 64 1
+ 64 168
= 16357 16358
= 1 307
= 1 168
refl 6
law 16362
subst 16361 6 397 1902 16363
refl 397
law 16365
subst 16360 397 6 16364 16366
+ 58 6
refl 16368
law 16369
subst 16359 6 397 16367 16370
subst 16356 16316 168 16329 16371
mulS 397 1
law 16373
add0 16349
law 16375
subst 16354 16349 16355 16374 16376
subst 16354 16355 168 16372 16377
mp 16351 16352 16378
intro 16379
mp 16342 16348 16380
intro 16381
mp 16345 16346 16382
intro 16383
mp 16288 1902 16384
intro 16385
mp 16290 16337 16386
intro 16387
dne 16388
mp 16288 1902 16389
intro 16390
gen 16391
mp 406 16277 16392
intro 16393
dne 16394
intro 16395
mp 409 1902 11061
intro 16397
dne 16398
mp 401 16396 16399
mp 16271 1902 16400
intro 16401
gen 16402
mp 412 1902 16403
intro 16404
dne 16405
intro 16406
gen 16407
mp 16219 16260 16408
gen 16409
mp 415 16207 16410
intro 16411
= 8 397
imp 16413 89
all 16414
imp 16415 89
imp 16416 382
imp 346 16417
all 16418
imp 16419 386
imp 16420 89
imp 16421 89
imp 346 16422
imp 16423 89
imp 16424 89
all 16425
imp 16426 89
imp 394 16427
all 16428
imp 216 89
all 16430
imp 16431 89
imp 16432 382
imp 346 16433
all 16434
imp 16435 200
imp 16436 89
imp 16437 89
imp 346 16438
imp 16439 89
imp 16440 89
all 16441
imp 16442 89
ind 394
= 59 168
imp 16445 89
all 16446
imp 16447 89
imp 16432 16448
imp 346 16449
all 16450
imp 102 89
imp 16451 16452
imp 16453 89
imp 16454 89
imp 341 16455
imp 16456 89
spec 16441 193 1902
= 313 0
imp 16459 89
all 16460
imp 16461 89
spec 181 0 1902
imp 108 346
imp 317 16464
all 16465
spec 125 51 1902
spec 16466 1 16467
spec 16465 0 16468
mp 346 16469 1902
mp 16432 16470 1902
mp 16462 16463 16471
intro 16472
dne 16473
intro 16474
intro 16475
gen 16476
mp 16451 1902 16477
mp 102 16478 10680
intro 16479
mp 16454 16241 16480
intro 16481
mp 16457 16458 16482
intro 16483
mp 16443 16444 16484
= 8 307
imp 16486 89
all 16487
imp 16488 89
imp 16489 382
imp 346 16490
all 16491
imp 724 89
imp 16492 16493
imp 16494 89
imp 16495 89
imp 346 16496
imp 16497 89
imp 16498 89
all 16499
imp 16500 89
* 5 168
= 313 16502
imp 16503 89
all 16504
imp 16505 89
* 17 397
= 59 16507
imp 16508 89
all 16509
imp 16510 89
imp 16416 16511
imp 346 16512
all 16513
= 113 16502
imp 16515 89
all 16516
imp 16517 89
imp 16518 89
imp 16514 16519
imp 16520 89
imp 16521 89
imp 16506 16522
imp 16523 89
spec 16499 15784 1902
= 313 168
imp 16526 89
all 16527
imp 16528 89
spec 353 1 1902
spec 352 6 16530
mp 346 16531 1902
spec 341 5 1902
mp 16529 16532 16533
mp 16506 1902 16534
imp 16361 89
= 70 112
imp 16537 89
all 16538
imp 16539 89
= 70 148
imp 16541 89
all 16542
imp 16543 89
imp 16540 16544
spec 366 1 1902
spec 365 5 16546
spec 16545 168 16547
imp 462 510
imp 346 16549
spec 16550 1 1902
mp 346 16551 1902
spec 231 17 13872
spec 209 168 13870
mp 16416 16554 1902
mp 16536 16555 1902
mp 401 16553 16556
mp 378 16552 16557
mp 382 16548 16558
mp 16511 1902 16559
intro 16560
= 64 16502
spec 16509 5 1902
= 1479 16507
subst 1786 1 168 1902 6004
* 1 397
= 402 16566
spec 66 168 1902
spec 16567 5 16568
subst 16564 168 1 16565 16569
mp 16562 16563 16570
intro 16571
mp 16511 1902 16572
intro 16573
mp 16536 16561 16574
intro 16575
dne 16576
intro 16577
intro 16578
gen 16579
mp 16514 1902 16580
= 8 16502
imp 16582 89
all 16583
imp 16584 89
spec 9822 1 9823
spec 11557 15784 16586
mp 121 16587 1902
spec 373 1 1902
spec 372 6 16589
mp 16529 16590 16533
mp 16585 16588 16591
mp 16518 16581 16592
intro 16593
mp 16521 16535 16594
intro 16595
mp 16524 16525 16596
intro 16597
intro 16598
mp 121 1902 1902
intro 16600
intro 16601
mp 387 1902 16602
intro 16603
dne 16604
mp 121 16599 16605
intro 16606
mp 385 1902 1902
intro 16608
intro 16609
mp 387 1902 16610
intro 16611
dne 16612
mp 385 16607 16613
intro 16614
mp 388 1902 1902
intro 16616
intro 16617
mp 390 1902 16618
intro 16619
dne 16620
mp 388 16615 16621
intro 16622
mp 390 1902 9990
intro 16624
dne 16625
mp 346 16623 16626
intro 16627
mp 391 16628 1902
mp 16501 1902 16629
intro 16630
gen 16631
mp 393 1902 16632
intro 16633
dne 16634
intro 16635
gen 16636
mp 16429 16485 16637
gen 16638
mp 396 16412 16639
intro 16640
+ 12092 1
= 16642 69
imp 16643 89
all 16644
imp 16645 89
= 25 12092
imp 16647 89
all 16648
imp 16649 89
= 113 12895
imp 16651 89
all 16652
imp 16653 89
+ 12895 1
= 16655 5
imp 16656 89
all 16657
imp 16658 89
imp 16659 121
imp 16654 16660
spec 11558 12089 11559
spec 16661 59 16662
= 5 12089
imp 2443 121
spec 110 5 1902
spec 16665 12089 16666
= 1 12092
refl 12089
law 16669
subst 16668 12089 5 6006 16670
mp 16664 16667 16671
mp 16650 16663 16672
= 16655 148
imp 16674 89
all 16675
imp 16676 89
imp 346 16677
imp 13688 16678
= 147 4760
imp 16680 89
all 16681
imp 16682 89
imp 108 16683
imp 11604 16684
all 16685
= 7880 148
imp 16687 89
all 16688
imp 16689 89
imp 108 16690
imp 3579 16691
all 16692
all 16693
spec 157 5 1902
spec 16694 5 16695
spec 16686 51 16696
spec 16679 1 16697
mp 10025 16698 10027
mp 346 16699 1902
mp 16646 16673 16700
intro 16701
gen 16702
gen 16703
mp 374 16641 16704
intro 16705
= 991 447
imp 16707 89
all 16708
imp 16709 89
* 112 64
= 16711 69
spec 16708 64 1902
* 127 4527
= 16714 1
* 355 5
* 4760 17
= 16717 1479
refl 16716
law 16719
subst 16718 355 17 1902 16720
= 1 16717
spec 6181 5 6182
subst 16722 16716 16711 16723 16720
subst 16715 16716 69 16721 16724
mp 16712 16713 16725
intro 16726
mp 16710 1902 16727
intro 16728
gen 16729
mp 358 1902 16730
intro 16731
dne 16732
intro 16733
gen 16734
gen 16735
gen 16736
mp 367 16706 16737
intro 16738
+ 14158 1
= 16740 69
imp 16741 89
all 16742
imp 16743 89
= 313 14158
imp 16745 89
all 16746
imp 16747 89
= 16740 5
imp 16749 89
all 16750
imp 16751 89
imp 16752 346
imp 16748 16753
spec 16466 14158 16467
spec 16754 59 16755
= 51 14158
= 51 1
imp 16758 346
spec 110 51 1902
spec 16759 14158 16760
= 1 14158
refl 14158
law 16763
subst 16762 14158 51 14173 16764
mp 16757 16761 16765
mp 16748 16756 16766
= 16740 148
imp 16768 89
all 16769
imp 16770 89
imp 346 16771
imp 587 16772
= 11623 4760
imp 16774 89
all 16775
imp 16776 89
imp 108 16777
imp 458 16778
all 16779
spec 11638 5 11639
spec 16780 51 16781
spec 16773 1 16782
mp 317 16783 1902
mp 346 16784 1902
mp 16744 16767 16785
intro 16786
intro 16787
gen 16788
gen 16789
mp 354 16739 16790
intro 16791
imp 97 341
spec 175 0 1902
spec 16793 1 16794
mp 97 16795 7705
gen 16796
mp 342 16792 16797
intro 16798
imp 1786 89
spec 209 5 13870
imp 386 378
spec 206 5 1902
spec 16802 1 16803
mp 200 16804 1902
mp 204 16801 16805
spec 16665 1 16666
subst 1786 1 5 1902 6004
mp 104 16807 16808
mp 108 1902 16809
intro 16810
mp 16800 16806 16811
intro 16812
gen 16813
gen 16814
mp 337 16799 16815
intro 16816
+ 14675 1
= 16818 148
imp 16819 89
all 16820
imp 16821 89
= 319 14675
imp 16823 89
all 16824
imp 16825 89
= 1258 9673
imp 16827 89
all 16828
imp 16829 89
+ 9673 1
= 16831 5
imp 16832 89
all 16833
imp 16834 89
= 1258 5
imp 16836 89
all 16837
imp 16838 89
imp 16835 16839
imp 16830 16840
= 6087 17
imp 16842 89
all 16843
imp 16844 89
= 6087 5
imp 16846 89
all 16847
imp 16848 89
imp 108 16849
imp 16845 16850
all 16851
spec 125 13984 1902
spec 16852 2531 16853
spec 16841 70 16854
+ 146 51
+ 16856 1
= 16857 14675
imp 16858 89
all 16859
imp 16860 89
= 319 16856
imp 16862 89
all 16863
imp 16864 89
+ 1256 51
= 1258 16866
imp 16867 89
all 16868
imp 16869 89
+ 16866 1
= 16871 5
imp 16872 89
all 16873
imp 16874 89
imp 16875 16839
imp 16870 16876
+ 148 51
spec 16852 16878 16853
spec 16877 2531 16879
= 13984 16878
= 318 1
imp 16882 16839
spec 110 13984 1902
spec 16883 16878 16884
= 1 16856
= 16856 1
spec 14865 51 14866
= 16856 1924
refl 16878
law 16890
subst 16889 148 5358 5374 16891
subst 16887 14205 14004 16888 16892
subst 16886 16878 14004 16893 16891
s 5358
+ 5337 51
= 1 16896
= 16896 1
+ 5337 0
s 16899
= 16900 193
add0 5358
law 16902
refl 14211
law 16904
subst 16901 14210 5358 16903 16905
addS 5358 0
law 16907
subst 16898 14211 16895 16906 16908
refl 14205
law 16910
subst 16897 14205 16895 16909 16911
= 318 193
refl 13984
law 16914
subst 16913 148 5358 5374 16915
subst 16882 16895 14205 16912 16916
subst 16882 14205 14004 16888 16917
subst 16882 14004 16878 16894 16918
mp 16881 16885 16919
mp 16865 16880 16920
+ 146 17
+ 16922 1
= 16923 14675
imp 16924 89
all 16925
imp 16926 89
= 16857 16922
imp 16928 89
all 16929
imp 16930 89
+ 1256 112
= 16871 16932
imp 16933 89
all 16934
imp 16935 89
+ 16932 1
= 16937 5
imp 16938 89
all 16939
imp 16940 89
imp 16941 16875
imp 16936 16942
+ 6085 51
+ 16944 1
= 16945 17
imp 16946 89
all 16947
imp 16948 89
= 16945 5
imp 16950 89
all 16951
imp 16952 89
imp 108 16953
imp 16949 16954
all 16955
+ 148 5
spec 125 16878 1902
spec 16956 16957 16958
spec 16943 2531 16959
= 147 146
imp 16961 89
all 16962
imp 16963 89
+ 1256 1
= 16965 1256
imp 16966 89
all 16967
imp 16968 89
+ 1256 5
= 16871 16970
imp 16971 89
all 16972
imp 16973 89
imp 346 16974
imp 16969 16975
+ 6085 1
= 16977 6085
imp 16978 89
all 16979
imp 16980 89
+ 6085 17
+ 16982 1
+ 6085 5
= 16983 16984
imp 16985 89
all 16986
imp 16987 89
imp 108 16988
imp 16981 16989
all 16990
* 613 270
+ 16992 1
= 16993 112
imp 16994 89
all 16995
imp 16996 89
+ 16992 17
+ 16998 1
= 16999 135
imp 17000 89
all 17001
imp 17002 89
imp 108 17003
imp 16997 17004
all 17005
all 17006
spec 144 148 1902
spec 17007 148 17008
spec 16991 51 17009
spec 16976 5 17010
spec 92 148 1902
mp 16964 17011 17012
mp 317 17013 1902
mp 16931 16960 17014
= 16957 2531
= 16922 1
imp 17017 16941
spec 110 16957 1902
spec 17018 2531 17019
= 1 14675
subst 17021 2531 14989 15139 15137
+ 5358 5
spec 14865 5 14866
= 16922 42
refl 16957
law 17026
subst 17025 148 5358 5374 17027
subst 17017 17023 14989 17024 17028
subst 17017 14989 2531 17022 17029
mp 17016 17020 17030
mp 16927 17015 17031
mp 16861 16921 17032
mp 16826 16855 17033
= 2418 127
imp 17035 89
all 17036
imp 17037 89
= 16831 4760
imp 17039 89
all 17040
imp 17041 89
imp 121 17042
imp 17038 17043
= 4887 270
imp 17045 89
all 17046
imp 17047 89
= 11285 5381
imp 17049 89
all 17050
imp 17051 89
imp 108 17052
imp 17048 17053
all 17054
= 11357 148
imp 17056 89
all 17057
imp 17058 89
imp 108 17059
imp 4935 17060
all 17061
all 17062
spec 157 397 1902
spec 17063 17 17064
spec 17055 5 17065
spec 17044 1 17066
mp 312 17067 1902
mp 108 17068 1902
mp 16822 17034 17069
intro 17070
intro 17071
intro 17072
gen 17073
gen 17074
gen 17075
gen 17076
mp 330 16817 17077
intro 17078
= 51 243
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
imp 241 17084
imp 17085 89
= 51 262
imp 17087 89
all 17088
imp 17089 89
imp 17090 89
imp 260 17091
imp 17092 89
s 5353
+ 17094 1
= 17095 276
imp 17096 89
all 17097
imp 17098 89
+ 281 5353
= 51 17100
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
imp 17099 17105
imp 17106 89
imp 17093 17107
imp 254 17108
all 17109
all 17110
imp 17086 89
imp 17111 17112
imp 17113 89
imp 17114 89
imp 17086 17115
imp 17116 89
imp 17117 89
all 17118
imp 17119 89
spec 303 51 1902
s 14158
= 235 17122
imp 17123 89
all 17124
imp 17125 89
* 1 17122
+ 17127 51
= 51 17128
imp 17129 89
all 17130
imp 17131 89
imp 17132 89
imp 17126 17133
imp 17134 89
* 168 51
s 17136
= 7 17137
imp 17138 89
all 17139
imp 17140 89
* 1 17137
+ 17142 5
= 51 17143
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
imp 17141 17148
imp 17149 89
+ 16895 1
* 274 51
s 17152
= 17151 17153
imp 17154 89
all 17155
imp 17156 89
* 1 17153
+ 17158 5358
= 51 17159
imp 17160 89
all 17161
imp 17162 89
imp 17163 89
imp 17157 17164
imp 17165 89
imp 17150 17166
imp 254 17167
all 17168
all 17169
imp 17135 89
imp 17170 17171
imp 17172 89
imp 17173 89
imp 17135 17174
imp 17175 89
spec 17118 51 1902
+ 234 0
= 17178 17122
spec 17124 0 1902
= 17178 1
+ 51 51
= 1 17122
= 17122 1
= 1 17182
= 17182 1
+ 51 0
s 17187
= 17188 193
add0 51
law 17190
refl 17188
law 17192
subst 17189 17187 51 17191 17193
addS 51 0
law 17195
subst 17186 17188 234 17194 17196
refl 17182
law 17198
subst 17185 17182 234 17197 17199
= 17122 193
refl 17122
law 17202
subst 17201 14158 51 14173 17203
subst 17184 234 17182 17200 17204
subst 17183 17122 17182 17205 17203
+ 17182 0
add0 17182
law 17208
= 17178 7840
refl 17178
law 17211
subst 17210 234 17182 17200 17212
subst 17181 17207 17182 17209 17213
subst 17181 17182 17122 17206 17214
mp 17179 17180 17215
intro 17216
mp 17126 1902 17217
* 0 17122
+ 17219 51
= 51 17220
spec 17130 0 1902
= 1 17220
= 17220 1
+ 0 51
spec 3 51 1902
= 17220 1924
= 17219 1
* 0 17182
spec 49 17182 1902
= 17219 48
refl 17219
law 17232
subst 17231 17122 17182 17205 17233
subst 17228 17229 0 17230 17234
refl 17220
law 17236
subst 17227 17219 0 17235 17237
subst 17224 17225 51 17226 17238
subst 17223 17220 51 17239 17237
mp 17221 17222 17240
intro 17241
mp 17132 17218 17242
intro 17243
mp 17135 1902 17244
mp 17170 1902 10084
mp 17135 17246 17244
intro 17247
mp 17173 17245 17248
intro 17249
mp 17176 17177 17250
intro 17251
mp 17120 17121 17252
intro 17253
gen 17254
mp 306 17079 17255
intro 17256
+ 2558 1
= 17258 7837
imp 17259 89
all 17260
imp 17261 89
= 6289 18
imp 17263 89
all 17264
imp 17265 89
imp 17266 1430
all 17267
spec 166 5 1902
spec 17268 1 17269
spec 164 51 17270
= 169 7837
imp 17272 89
all 17273
imp 17274 89
= 17258 168
imp 17276 89
all 17277
imp 17278 89
+ 2559 1
= 17280 397
imp 17281 89
all 17282
imp 17283 89
= 17280 5
imp 17285 89
all 17286
imp 17287 89
imp 2173 17288
imp 17284 17289
+ 1839 1
= 17291 17
imp 17292 89
all 17293
imp 17294 89
= 17291 5
imp 17296 89
all 17297
imp 17298 89
imp 108 17299
imp 17295 17300
all 17301
spec 125 7837 1902
spec 17302 6 17303
spec 17290 1924 17304
= 7837 6
imp 14598 17288
spec 110 7837 1902
spec 17307 6 17308
subst 16361 6 12252 14611 16363
subst 14598 12252 6 17310 14596
mp 17306 17309 17311
mp 17279 17305 17312
= 7 7837
imp 17314 89
all 17315
imp 17316 89
= 754 168
imp 17318 89
all 17319
imp 17320 89
imp 186 2173
imp 17321 17322
spec 6995 193 6996
spec 17323 1924 17324
mp 173 17325 1902
= 193 1924
spec 7830 1924 7831
subst 7838 1924 313 7836 7854
subst 7829 313 1924 17329 7863
mp 17327 17328 17330
mp 17317 17326 17331
mp 17275 17313 17332
mp 17262 17271 17333
intro 17334
gen 17335
gen 17336
mp 233 17257 17337
intro 17338
imp 117 89
= 221 220
= 220 5320
= 17 112
imp 17342 17343
imp 14567 17344
= 5320 221
imp 17346 1699
imp 1430 17347
all 17348
spec 226 5 1902
spec 17349 17 17350
spec 17345 1 17351
imp 16493 462
spec 206 17 1902
spec 17353 5 17354
mp 17340 17355 1902
mp 473 17352 17356
* 112 6
= 1 17358
refl 220
law 17360
subst 17359 220 221 1902 17361
mp 17341 17357 17362
subst 1022 5 17 17363 3953
mp 37 1902 17364
intro 17365
= 5320 220
imp 17367 3025
imp 132 17368
* 127 193
= 17370 221
= 127 5
imp 17371 17372
imp 3827 17373
all 17374
spec 226 17 1902
spec 17375 5 17376
spec 17369 1 17377
mp 117 17378 1902
mp 222 17379 1902
mp 37 1902 17380
intro 17381
mp 17340 17366 17382
intro 17383
dne 17384
intro 17385
gen 17386
gen 17387
gen 17388
mp 230 17339 17389
intro 17390
= 15784 0
= 127 128
= 1 12266
refl 2571
law 17395
subst 17394 2571 112 13059 17396
subst 17393 0 1 7949 17397
subst 3559 113 17 1902 17398
intro 17399
= 16357 0
= 12732 0
imp 17402 191
spec 218 64 1902
spec 17403 1 17404
+ 4527 5
= 17406 1
= 1 16502
mulS 1 5
law 17409
refl 15784
law 17411
subst 17408 15784 16357 17410 17412
subst 17407 15784 0 1902 17413
mp 17401 17405 17414
mp 191 17400 17415
intro 17416
+ 17358 15784
+ 17358 0
= 17418 17419
+ 1 16502
= 17421 7840
= 16502 0
imp 17422 17423
+ 1 16507
= 17425 13
= 16507 5
imp 17426 17427
all 17428
spec 46 15784 1902
spec 17429 0 17430
spec 17424 17358 17431
* 127 168
+ 17433 16502
= 17434 1
* 113 6
* 6288 168
= 17437 1
* 17 6
* 112 168
= 17440 1
+ 17433 0
= 1 17442
add0 17358
law 17444
refl 17419
law 17446
subst 17443 17419 17358 17445 17447
= 1 17433
refl 17358
law 17450
subst 17449 17358 17439 1902 17451
subst 17441 17358 17419 17448 17452
* 1 168
= 17437 17454
refl 17436
law 17456
subst 17455 113 17 1902 17457
subst 17438 17439 17419 17453 17458
+ 5358 112
+ 64 17460
+ 1 17461
= 1 17437
* 2564 12252
+ 5 127
* 17465 2561
= 17466 1
+ 1 64
+ 17468 17460
+ 14842 1
+ 5 12732
= 17470 17471
spec 22 64 12038
spec 17472 17460 17473
* 1 12252
* 112 12252
+ 17475 17476
* 5 2561
* 127 2561
+ 17478 17479
= 17480 1
+ 17468 17476
+ 14842 17479
= 17483 17470
= 17479 1
+ 112 5358
spec 12482 5358 12483
+ 12895 148
* 127 51
+ 17489 146
= 17490 1
+ 112 148
+ 127 146
= 17493 128
refl 17492
law 17495
subst 17494 148 5358 5374 17496
= 17490 15127
spec 53 112 1902
refl 17488
law 17500
subst 17498 12895 112 17499 17501
subst 17491 17492 17486 17497 17502
* 127 313
+ 17489 991
= 17504 17505
spec 14912 51 14913
spec 17506 5 17507
subst 17485 17488 17486 17503 17508
subst 17485 17486 17460 17487 17509
refl 17482
law 17511
subst 17484 17476 17460 17510 17512
+ 1 17479
= 17480 17514
= 17478 1
+ 52 64
+ 12089 4527
+ 1 4527
= 17518 17519
refl 17517
law 17521
subst 17520 52 1 12150 17522
spec 12157 5 12158
subst 17516 17517 17468 17523 17524
refl 17477
law 17526
subst 17515 17475 17468 17525 17527
subst 17481 17482 17469 17513 17528
* 17465 1
+ 59 991
= 17530 17531
spec 79 112 12168
spec 17532 12252 17533
subst 17467 17477 17469 17529 17534
subst 17467 17469 17462 17474 17535
* 2564 6
* 17465 168
= 17538 17530
refl 17537
law 17540
subst 17539 6 12252 14611 17541
spec 12482 1 12483
subst 17455 113 2564 17543 17457
subst 17438 17537 17464 17542 17544
subst 17438 17464 17462 17536 17545
subst 17463 17436 17462 17546 17457
+ 17460 17468
+ 5337 127
+ 17549 14842
= 17550 1
+ 64 112
+ 1 17552
+ 5358 17553
+ 4527 127
+ 5 17555
+ 5337 17556
= 17557 1
+ 5358 17552
+ 1 17559
+ 5337 17555
+ 5 17561
= 17562 8
+ 5337 12732
+ 4527 14024
= 17564 17565
spec 15019 64 15020
spec 17566 112 17567
refl 17560
law 17569
subst 17563 17559 17461 17568 17570
spec 15019 1 15020
spec 14026 17552 17572
subst 17558 17560 17462 17571 17573
+ 112 17468
+ 5358 17575
+ 127 14842
+ 5337 17577
= 17578 14024
= 17577 1
+ 112 64
+ 1 17581
+ 127 4527
+ 5 17583
= 17584 8
spec 12482 64 12483
refl 17582
law 17587
subst 17585 17581 17552 17586 17588
spec 6273 64 12502
subst 17580 17582 17553 17589 17590
refl 17576
law 17592
subst 17579 17575 17553 17591 17593
+ 17549 1
+ 5337 128
= 17595 17596
+ 886 5
+ 17598 1
= 17599 15015
all 17600
spec 23 5358 1902
spec 17601 112 17602
spec 17597 17468 17603
subst 17551 17576 17554 17594 17604
subst 17551 17554 17462 17574 17605
+ 17460 15784
+ 17549 16502
= 17608 17595
= 16502 1
= 16502 59
subst 17611 6 12252 14611 17412
subst 17610 17475 17468 17525 17612
refl 17607
law 17614
subst 17609 15784 17468 17613 17615
= 17434 17421
= 17433 1
= 17433 991
subst 17619 6 12252 14611 17451
subst 17618 17476 17460 17510 17620
refl 17418
law 17622
subst 17617 17358 17460 17621 17623
subst 17435 17607 17548 17616 17624
subst 17435 17548 17462 17606 17625
subst 17435 17462 17436 17547 17626
subst 17435 17436 17419 17459 17627
mp 17420 17432 17628
mp 17392 17417 17629
mp 3025 1902 17630
intro 17631
gen 17632
mp 116 1902 17633
intro 17634
dne 17635
intro 17636
intro 17637
gen 17638
gen 17639
gen 17640
mp 227 17391 17641
intro 17642
+ 5 193
= 17644 0
= 193 0
imp 17645 17646
imp 217 17647
all 17648
= 7840 0
imp 17650 1562
ind 217
mp 17651 17652 7566
= 9 0
nz 8
law 17655
s 18
= 17657 1
+ 17 6
= 1 17659
addS 5 1
law 17661
refl 17644
law 17663
subst 17660 17644 9 17662 17664
subst 17658 17644 0 1902 17665
mp 17654 17656 17666
intro 17667
dne 17668
intro 17669
intro 17670
gen 17671
mp 17649 17653 17672
gen 17673
mp 219 17643 17674
intro 17675
spec 6995 1 6996
spec 7699 5 17677
spec 8971 1 8972
mp 108 17679 1902
mp 187 17680 1902
mp 186 17678 17681
mp 204 17682 1902
mp 2148 2149 17683
intro 17684
dne 17685
intro 17686
intro 17687
gen 17688
gen 17689
mp 215 17676 17690
intro 17691
mp 192 16099 1902
spec 310 1 1902
+ 307 5
= 17695 1
= 1 133
refl 135
law 17698
subst 17697 135 17 1902 17699
subst 1749 17 135 17700 6679
= 17695 128
+ 51 2564
+ 112 193
+ 127 6
= 1 17705
= 17705 1
+ 127 12252
= 17708 1
+ 51 6288
= 17710 313
refl 6269
law 17712
subst 17711 113 2564 17543 17713
+ 127 313
+ 51 128
= 17715 17716
spec 12494 51 12495
spec 17717 1 17718
subst 17709 6269 17703 17714 17719
= 17705 128
refl 17704
law 17722
subst 17721 193 313 7863 17723
subst 17707 6268 17703 17720 17724
subst 17706 17704 17703 17725 17723
+ 6232 1
+ 6266 5
= 17728 1
+ 6266 1
= 17730 17716
spec 14039 112 14040
spec 17731 1 17732
subst 17729 6269 17703 17714 17733
= 17695 13
refl 754
law 17736
subst 17735 397 6232 13069 17737
subst 17696 17727 17703 17734 17738
subst 17696 17703 17704 17726 17739
subst 17702 193 5 15338 17740
subst 17696 135 17 17701 17741
mp 7694 17694 17742
intro 17743
mp 312 1902 17744
intro 17745
gen 17746
mp 196 17693 17747
intro 17748
dne 17749
mp 7697 1902 17750
intro 17751
= 112 113
subst 17753 0 1 7949 6014
subst 7278 25 5 1902 17754
mp 37 1902 17755
intro 17756
dne 17757
mp 7697 1902 17758
intro 17759
mp 192 17752 17760
intro 17761
dne 17762
mp 7697 1902 17763
intro 17764
gen 17765
mp 107 1902 17766
intro 17767
dne 17768
intro 17769
intro 17770
gen 17771
gen 17772
mp 211 17692 17773
intro 17774
imp 186 89
= 8 168
imp 17777 89
all 17778
imp 17779 89
imp 17776 17780
all 17781
imp 206 17782
all 17783
imp 97 89
imp 17785 16432
all 17786
ind 206
mp 97 1902 7705
intro 17789
dne 17790
intro 17791
gen 17792
mp 17787 17788 17793
= 25 397
imp 17795 89
all 17796
imp 17797 89
spec 175 1 1902
spec 174 17 17799
spec 17353 1 1902
= 308 6
imp 17802 89
all 17803
imp 17804 89
imp 724 17805
spec 175 17 1902
spec 17806 1 17807
mp 121 17808 1902
subst 2282 193 5 15338 17809
mp 7697 1902 17810
intro 17811
mp 386 17801 17812
mp 378 17800 17813
subst 16489 193 5 15338 17814
mp 17798 1902 17815
intro 17816
gen 17817
mp 196 17693 17818
intro 17819
dne 17820
mp 17780 1902 17821
intro 17822
spec 97 6 1902
subst 16416 0 1 7949 17824
mp 17780 1902 17825
intro 17826
mp 192 17823 17827
intro 17828
dne 17829
intro 17830
gen 17831
intro 17832
gen 17833
mp 17784 17794 17834
mp 207 17775 17835
intro 17836
imp 17646 89
= 6 193
imp 17839 89
all 17840
imp 17841 89
imp 17838 17842
imp 198 17843
all 17844
= 0 193
imp 17846 89
all 17847
imp 17848 89
imp 1571 17849
ind 198
dne 4121
intro 17852
mp 17850 17851 17853
= 193 193
spec 17840 1 1902
refl 193
law 17857
mp 17855 17856 17858
intro 17859
intro 17860
intro 17861
gen 17862
mp 17845 17854 17863
mp 199 17837 17864
intro 17865
mp 186 17678 1902
spec 110 1 1902
spec 109 5 17868
subst 1022 5 1 1902 3953
mp 1786 17869 17870
mp 204 17867 17871
mp 2148 2149 17872
intro 17873
intro 17874
gen 17875
gen 17876
mp 190 17866 17877
intro 17878
nz 1
law 17880
= 17644 7842
+ 1 6
= 17883 7840
= 6 0
imp 17884 17885
+ 1 168
= 17887 13
= 168 5
imp 17888 17889
all 17890
spec 46 193 1902
spec 17891 0 17892
spec 17886 5 17893
= 17659 1
= 1 2569
refl 7842
law 17897
subst 17896 7842 5 14601 17898
subst 14580 5 7842 17899 1902
+ 17 12252
= 17901 1
+ 17 313
= 17903 14589
spec 12336 51 12337
spec 17904 1 17905
subst 17902 13523 14577 14587 17906
= 17659 25
subst 17908 193 313 7863 17664
subst 17895 13522 14577 17907 17909
subst 17895 14577 7 14616 17910
subst 17895 7 7842 17900 17911
mp 17882 17894 17912
mp 17646 17881 17913
mp 89 1902 17914
intro 17915
gen 17916
mp 179 1902 17917
intro 17918
dne 17919
intro 17920
gen 17921
mp 182 17879 17922
intro 17923
spec 17319 1 1902
+ 397 5
= 17926 193
= 1 135
refl 25
law 17929
subst 17928 25 5 1902 17930
subst 1022 5 25 17931 3953
= 17926 1
+ 51 42
s 25
s 135
= 1 17936
= 17936 1
+ 42 51
+ 5 112
+ 17940 51
= 17941 1
+ 1 2561
spec 13524 17 13526
+ 1 2558
+ 5 2559
= 17946 8
refl 17945
law 17948
subst 17947 2558 2561 2567 17949
+ 17940 1
= 17951 12334
spec 22 17 12038
spec 17952 51 17953
subst 17942 17945 17943 17950 17954
subst 17942 17943 17934 17944 17955
s 42
= 1 17941
+ 42 0
s 17959
+ 17940 0
s 17961
= 17962 193
add0 42
law 17964
refl 17960
law 17966
subst 17963 17959 42 17965 17967
addS 42 0
law 17969
subst 17942 17960 17957 17968 17970
refl 17939
law 17972
subst 17958 17939 17957 17971 17973
= 17936 193
spec 2565 1 2566
refl 17935
law 17977
subst 17975 25 42 17976 17978
subst 17938 17957 17939 17974 17979
subst 17938 17939 17934 17956 17980
subst 17937 17935 17934 17981 17978
+ 6232 5
= 17983 1
+ 51 135
= 17985 313
refl 14589
law 17987
subst 17986 25 42 17976 17988
= 17727 6269
spec 14039 17 14040
spec 17990 1 17991
subst 17984 14589 17934 17989 17992
= 17926 13
refl 169
law 17995
subst 17994 168 2561 2585 17996
subst 17933 14588 17934 17993 17997
subst 17933 17934 17935 17982 17998
subst 17927 25 5 17932 17999
mp 170 17925 18000
intro 18001
mp 17321 1902 18002
intro 18003
gen 18004
mp 107 1902 18005
intro 18006
dne 18007
intro 18008
gen 18009
gen 18010
mp 176 17924 18011
intro 18012
spec 130 1 1902
+ 113 5
= 18015 18
= 6289 113
= 6288 112
imp 18017 18018
= 9521 8
= 9520 5
imp 18020 18021
all 18022
spec 40 113 1902
spec 18023 17 18024
spec 18019 5 18025
+ 6288 17
= 18027 1
+ 1 17940
+ 133 5
= 1 18030
= 18030 1
+ 6226 5
= 18033 1
+ 5 2564
spec 32 112 12352
+ 17 6288
= 18037 25
refl 12334
law 18039
subst 18038 113 2564 17543 18040
+ 6226 1
+ 17 128
= 18042 18043
spec 11996 112 11997
spec 18044 1 18045
subst 18034 12334 18035 18041 18046
subst 18034 18035 18029 18036 18047
= 18030 13
spec 12482 5 12483
refl 159
law 18051
subst 18049 135 17940 18050 18052
subst 18032 17951 18029 18048 18053
subst 18031 159 18029 18054 18052
+ 2564 5
+ 17465 17
= 18057 1
+ 1 135
+ 5 133
= 18060 8
refl 18059
law 18062
subst 18061 135 17940 18050 18063
+ 17465 1
= 18065 6272
spec 22 112 12038
spec 18066 5 18067
subst 18058 18059 18029 18064 18068
= 18027 42
refl 18015
law 18071
subst 18070 113 2564 17543 18072
subst 18028 18056 18029 18069 18073
subst 18028 18029 159 18055 18074
subst 18028 159 18 1902 18075
mp 18016 18026 18076
mp 114 18014 18077
intro 18078
mp 132 1902 18079
intro 18080
gen 18081
mp 162 1902 18082
intro 18083
dne 18084
intro 18085
gen 18086
gen 18087
gen 18088
mp 167 18013 18089
intro 18090
= 16965 146
imp 18092 89
all 18093
imp 18094 89
= 16977 1256
imp 18096 89
all 18097
imp 18098 89
+ 5358 991
+ 1256 18100
= 18101 146
spec 18097 18100 1902
+ 5337 64
+ 6085 18104
= 18105 1192
= 1 11884
refl 569
law 18108
subst 18107 569 127 1902 18109
subst 2001 127 569 18110 10860
* 11884 5
+ 5337 18112
+ 6085 18113
* 11884 1
= 18114 18115
= 1 6288
refl 113
law 18118
subst 18117 113 17 1902 18119
subst 1749 17 113 18120 6679
= 18114 1
+ 5358 886
+ 5341 18123
+ 64 18124
* 569 113
* 11884 6288
= 1 18127
= 18127 1
+ 5 270
* 18130 2564
+ 17 606
* 18132 17465
= 18133 1
+ 64 5358
+ 5341 886
+ 18135 18136
+ 4527 5337
+ 1122 8416
+ 18138 18139
= 18140 1
+ 5358 18136
+ 64 18142
+ 5337 18139
+ 4527 18144
= 18145 12732
+ 5337 11966
+ 1122 14024
= 18147 18148
spec 15019 5341 15020
spec 18149 886 18150
refl 18143
law 18152
subst 18146 18142 18124 18151 18153
+ 18138 1
= 18155 17565
spec 12842 5358 12843
spec 18156 18136 18157
subst 18141 18143 18125 18154 18158
* 5 2564
* 270 2564
+ 18160 18161
* 17 17465
* 606 17465
+ 18163 18164
= 18165 1
+ 18135 18161
+ 18138 18164
= 18168 18155
= 18164 1
+ 1384 1256
+ 7404 6085
= 18172 1
+ 5341 1256
+ 1122 6085
= 18175 11966
spec 12563 112 12564
refl 18174
law 18178
subst 18176 1256 886 18177 18179
+ 1 6085
= 18172 18181
refl 18171
law 18183
subst 18182 1384 5341 12565 18184
subst 18173 18174 18136 18180 18185
* 606 8
+ 7404 1643
= 18187 18188
* 613 8
+ 8169 2347
= 18190 18191
all 18192
spec 74 270 1902
spec 18193 1 18194
spec 18189 112 18195
subst 18170 18171 18136 18186 18196
refl 18167
law 18198
subst 18169 18161 18136 18197 18199
+ 1 18164
= 18165 18201
= 18163 1
+ 59 5358
+ 69 5337
= 18205 14864
refl 18204
law 18207
subst 18206 59 64 14084 18208
spec 12106 1 12107
spec 72 112 18210
subst 18203 18204 18135 18209 18211
refl 18162
law 18213
subst 18202 18160 18135 18212 18214
subst 18166 18167 18137 18200 18215
* 18132 1
+ 70 1643
= 18217 18218
* 135 1
+ 355 59
= 18220 18221
all 18222
spec 80 5 1902
spec 18223 270 18224
spec 18219 2564 18225
subst 18134 18162 18137 18216 18226
subst 18134 18137 18125 18159 18227
* 18130 113
* 18132 6288
= 18230 18217
refl 18229
law 18232
subst 18231 113 2564 17543 18233
* 1 6288
= 18127 18235
spec 12197 5 12198
refl 18126
law 18238
subst 18236 569 18130 18237 18239
subst 18129 18229 18131 18234 18240
subst 18129 18131 18125 18228 18241
subst 18128 18126 18125 18242 18239
+ 5341 5358
+ 64 18244
+ 886 18245
+ 1122 5337
+ 4527 18247
+ 8416 18248
= 18249 1
+ 886 18244
+ 64 18251
+ 8416 18247
+ 4527 18253
= 18254 12732
= 18253 1
+ 886 5358
+ 5341 18257
+ 8416 5337
+ 1122 18259
= 18260 11966
+ 8416 1
+ 1 8416
= 18262 18263
spec 15 886 1902
spec 18264 5358 18265
refl 18258
law 18267
subst 18261 18257 18123 18266 18268
+ 8416 11966
+ 1122 18262
= 18270 18271
+ 8443 8
+ 8443 1
+ 5 18274
= 18273 18275
all 18276
spec 34 886 1902
spec 18277 5341 18278
spec 18272 5358 18279
subst 18256 18258 18124 18269 18280
refl 18252
law 18282
subst 18255 18251 18124 18281 18283
+ 8416 12732
+ 4527 18262
= 18285 18286
spec 18277 64 18278
spec 18287 18244 18288
subst 18250 18252 18125 18284 18289
* 569 1
+ 5358 18291
+ 886 18292
+ 8416 18113
= 18294 18262
= 18113 1
+ 64 5341
+ 5358 18297
+ 4527 1122
+ 5337 18299
= 18300 1
+ 5358 5341
+ 64 18302
+ 5337 1122
+ 4527 18304
= 18305 12732
spec 14865 5341 14866
refl 18303
law 18308
subst 18306 18302 18244 18307 18309
spec 17566 5341 17567
subst 18301 18303 18245 18310 18311
= 18113 14024
= 18112 1
* 18130 1
* 18132 5
= 18316 1
+ 59 1384
+ 69 7404
= 18319 1
+ 64 1384
+ 4527 7404
= 18322 12732
refl 18321
law 18324
subst 18323 1384 5341 12565 18325
= 18319 12569
refl 18318
law 18328
subst 18327 59 64 14084 18329
subst 18320 18321 18297 18326 18330
spec 18219 1 18225
subst 18317 18318 18297 18331 18332
= 18112 64
refl 18291
law 18335
subst 18334 569 18130 18237 18336
subst 18314 18315 18297 18333 18337
refl 18292
law 18339
subst 18313 18291 18297 18338 18340
subst 18296 18298 18245 18312 18341
refl 18293
law 18343
subst 18295 18292 18245 18342 18344
+ 1 18113
= 18114 18346
+ 1256 18292
refl 18348
law 18349
subst 18347 1256 886 18177 18350
subst 18122 18293 18246 18345 18351
subst 18122 18246 18125 18290 18352
subst 18122 18125 18126 18243 18353
subst 18116 113 17 18121 18354
subst 18106 569 127 18111 18355
mp 18102 18103 18356
intro 18357
mp 18099 1902 18358
intro 18359
gen 18360
mp 116 1902 18361
intro 18362
dne 18363
mp 18095 1902 18364
intro 18365
gen 18366
mp 131 1902 18367
intro 18368
dne 18369
intro 18370
intro 18371
gen 18372
gen 18373
gen 18374
gen 18375
mp 158 18091 18376
intro 18377
+ 6223 1
= 18379 133
imp 18380 89
all 18381
imp 18382 89
+ 1259 1
= 18384 6223
imp 18385 89
all 18386
imp 18387 89
+ 6223 8
= 18389 133
spec 18386 8 1902
+ 1259 18
= 18392 2564
+ 11884 1
= 18392 18394
= 18392 1
+ 5 6263
+ 1 18397
+ 569 113
+ 11884 6288
= 1 18400
= 18400 1
+ 18130 2564
+ 18132 17465
= 18404 1
+ 1 6263
+ 5 18406
spec 32 6263 12352
+ 270 2564
+ 5 18409
+ 606 17465
+ 17 18411
= 18412 25
= 18411 1
+ 1 6223
+ 5 1259
= 18416 8
spec 12197 112 12198
refl 18415
law 18419
subst 18417 6223 6263 18418 18420
+ 613 8
+ 5 2301
= 18422 18423
all 18424
spec 34 270 1902
spec 18425 1 18426
spec 6250 112 18427
subst 18414 18415 18406 18421 18428
refl 18410
law 18430
subst 18413 18409 18406 18429 18431
+ 18132 1
+ 17 1592
= 18433 18434
spec 11996 270 11997
spec 18435 2564 18436
subst 18405 18410 18407 18432 18437
subst 18405 18407 18398 18408 18438
+ 18130 113
+ 18132 6288
= 18441 18433
refl 18440
law 18443
subst 18442 113 2564 17543 18444
+ 1 6288
= 18400 18446
refl 18399
law 18448
subst 18447 569 18130 18237 18449
subst 18402 18440 18403 18445 18450
subst 18402 18403 18398 18439 18451
subst 18401 18399 18398 18452 18449
+ 6263 13
+ 127 606
+ 18455 12047
= 18456 1
+ 1 18130
+ 112 18458
+ 5 18132
+ 127 18460
= 18461 1
+ 112 18130
+ 1 18463
+ 127 18132
+ 5 18465
= 18466 8
+ 127 25
= 18468 18043
spec 12494 5 12495
spec 18469 270 18470
refl 18464
law 18472
subst 18467 18463 18397 18471 18473
spec 6273 18130 12502
subst 18462 18464 18398 18474 18475
+ 270 13
+ 112 18477
+ 606 12047
+ 127 18479
= 18480 128
= 18479 1
+ 1 569
+ 5 11884
= 18484 8
refl 18483
law 18486
subst 18485 569 18130 18237 18487
spec 6250 5 18427
subst 18482 18483 18458 18488 18489
refl 18478
law 18491
subst 18481 18477 18458 18490 18492
+ 18455 1
+ 127 1592
= 18494 18495
+ 569 1
= 18497 12491
all 18498
spec 23 112 1902
spec 18499 270 18500
spec 18496 13 18501
subst 18457 18478 18459 18493 18502
subst 18457 18459 18398 18476 18503
+ 6263 8
+ 18455 18
= 18506 18494
refl 18505
law 18508
subst 18507 8 13 12294 18509
+ 1 18
= 18392 18511
refl 18389
law 18513
subst 18512 6223 6263 18418 18514
subst 18396 18505 18454 18510 18515
subst 18396 18454 18398 18504 18516
subst 18396 18398 18399 18453 18517
subst 18395 113 17 18121 18518
subst 18393 569 127 18111 18519
mp 18390 18391 18520
intro 18521
mp 18388 1902 18522
intro 18523
gen 18524
mp 116 1902 18525
intro 18526
dne 18527
mp 18383 1902 18528
intro 18529
gen 18530
mp 131 1902 18531
intro 18532
dne 18533
intro 18534
intro 18535
gen 18536
gen 18537
gen 18538
gen 18539
mp 145 18378 18540
intro 18541
= 6271 17
spec 3577 8 1902
+ 270 18
= 18545 1
= 18545 13
= 1 9520
subst 18548 6288 112 1902 9642
subst 1756 112 6288 18549 8204
+ 1 17465
+ 9520 5
= 1 18552
= 18552 1
+ 9826 5
= 18555 1
+ 5 10891
spec 32 127 12352
+ 17 569
= 18559 25
spec 6239 1 6240
refl 6272
law 18562
subst 18560 128 10891 18561 18563
+ 9826 1
+ 17 1445
= 18565 18566
spec 11996 127 11997
spec 18567 1 18568
subst 18556 6272 18557 18564 18569
subst 18556 18557 18551 18558 18570
= 18552 13
spec 6239 5 6240
refl 6289
law 18574
subst 18572 6288 17465 18573 18575
subst 18554 18065 18551 18571 18576
subst 18553 6289 18551 18577 18575
+ 127 13
+ 270 12047
= 18580 1
+ 5 9520
= 18582 8
refl 18446
law 18584
subst 18583 6288 17465 18573 18585
spec 6251 1 6252
spec 12493 5 18587
subst 18581 18446 18551 18586 18588
= 18545 1445
refl 6271
law 18591
subst 18590 8 13 12294 18592
subst 18546 18579 18551 18589 18593
subst 18546 18551 6289 18578 18594
subst 18547 6288 112 18550 18595
subst 18546 113 17 18121 18596
mp 18543 18544 18597
intro 18598
mp 3579 1902 18599
intro 18600
gen 18601
mp 116 1902 18602
intro 18603
dne 18604
mp 1430 1902 18605
intro 18606
gen 18607
mp 116 1902 18608
intro 18609
dne 18610
intro 18611
intro 18612
gen 18613
gen 18614
gen 18615
mp 126 18542 18616
intro 18617
= 7842 1
spec 106 0 1902
= 2569 1
subst 18621 5 1 1902 14601
mp 18619 18620 18622
intro 18623
intro 18624
gen 18625
gen 18626
mp 111 18618 18627
intro 18628
= 1924 193
spec 100 51 1902
= 1 6
subst 18632 193 313 7863 17858
subst 7839 313 193 18633 7836
mp 18630 18631 18634
intro 18635
gen 18636
mp 103 18629 18637
intro 18638
spec 95 1 1902
spec 3 1 1902
mp 3 18640 18641
intro 18642
gen 18643
mp 98 18639 18644
intro 18645
= 7840 1
spec 90 0 1902
mp 18647 18648 7846
intro 18649
gen 18650
mp 93 18646 18651
intro 18652
* 69 193
* 17 221
= 18654 18655
imp 84 18656
all 18657
* 59 0
* 1 0
* 5 18660
= 18659 18661
ind 84
* 69 0
= 18664 1
* 5 0
* 17 0
= 18667 70
= 1 18666
mul0 1
law 18670
refl 18660
law 18672
subst 18669 18660 0 18671 18673
refl 18666
law 18675
subst 18668 0 18660 18674 18676
= 1 18667
mul0 5
law 18679
subst 18678 18666 0 18680 18676
subst 7941 18666 18661 18677 18681
mul0 59
law 18683
subst 18665 0 18661 18682 18684
mp 18662 18663 18685
* 447 6
= 18687 1
+ 82 69
* 447 5
+ 18690 447
= 18691 1
+ 83 69
+ 15260 447
= 18694 1
+ 59 5
* 17 18696
+ 69 17
* 112 18698
= 18699 355
= 1 17439
mulS 5 1
law 18702
refl 221
law 18704
subst 18701 221 18696 18703 18705
refl 18697
law 18707
subst 18700 18696 221 18706 18708
= 1 18699
+ 69 1
* 112 18711
+ 15260 355
= 18712 18713
spec 12908 59 12909
spec 18714 5 18715
subst 18710 18697 18693 18716 18708
subst 18695 18697 18655 18709 18717
= 18691 14383
refl 18689
law 18720
subst 18719 82 83 1902 18721
subst 18692 18693 18655 18718 18722
mulS 69 1
law 18724
subst 18688 18689 18655 18723 18725
intro 18726
gen 18727
mp 18658 18686 18728
gen 18729
gen 18730
mp 87 18653 18731
intro 18732
+ 112 17
* 18734 5
= 18735 1
* 1 18
* 5 18734
= 18738 1
+ 1479 64
+ 5358 4527
= 18741 1
+ 70 64
+ 148 4527
+ 148 1
= 18744 18745
spec 66 1 1902
spec 65 5 18747
refl 18743
law 18749
subst 18746 64 59 18748 18750
= 18741 17519
spec 65 17 18747
refl 18740
law 18754
subst 18752 1479 70 18753 18755
subst 18742 18743 77 18751 18756
* 5 113
+ 5358 59
= 18758 18759
spec 73 17 12142
spec 18760 5 18761
subst 18739 18740 77 18757 18762
* 18734 1
* 1 18734
= 18764 18765
spec 66 18 1902
spec 18766 1 18767
subst 18736 18737 77 18763 18768
gen 18769
gen 18770
gen 18771
mp 81 18733 18772
intro 18773
* 17 17644
+ 69 220
= 18775 18776
imp 72 18777
all 18778
* 5 7840
+ 59 18666
= 18780 18781
ind 72
* 17 7842
= 18784 1
= 69 1
+ 59 0
+ 69 0
= 18788 18711
refl 18787
law 18790
subst 18789 0 18666 18681 18791
= 1 18788
add0 59
law 18794
subst 18793 18787 59 18795 18791
subst 18786 18787 18781 18792 18796
= 18784 70
refl 18780
law 18799
subst 18798 7840 1 7846 18800
subst 18785 59 18781 18797 18801
mp 18782 18783 18802
* 112 17659
= 18804 1
* 17 9
* 112 17657
= 18807 1
+ 68 17
* 112 18
+ 18810 112
= 18811 1
+ 71 17
+ 447 148
+ 18814 112
= 18815 1
+ 70 17
+ 69 18817
+ 148 112
+ 447 18819
+ 447 1
= 18820 18821
mulS 17 1
law 18823
subst 17359 220 18817 18824 17361
refl 18818
law 18826
subst 18822 18817 220 18825 18827
+ 18814 1
+ 447 18745
= 18829 18830
+ 5335 5
+ 18832 1
+ 5335 8
= 18833 18834
all 18835
spec 23 69 1902
spec 18836 70 18837
spec 18831 17 18838
subst 18816 18818 18776 18828 18839
= 18811 2564
refl 18809
law 18842
subst 18841 68 71 1902 18843
subst 18812 18813 18776 18840 18844
mulS 17 8
law 18846
subst 18808 18809 18776 18845 18847
= 18804 355
refl 18775
law 18850
subst 18849 17644 9 17662 18851
subst 18805 18806 18776 18848 18852
intro 18853
gen 18854
mp 18779 18803 18855
gen 18856
gen 18857
mp 75 18774 18858
intro 18859
= 221 16123
imp 65 18861
all 18862
= 18660 48
ind 65
= 18666 1
* 0 5
= 1 18867
spec 49 1 1902
refl 48
law 18870
subst 18868 48 0 18869 18871
subst 18866 0 48 18872 18671
mp 18864 18865 18873
= 17439 1
= 18698 1
+ 64 5
* 6 17
= 1 18878
spec 62 1 1902
spec 61 5 18880
refl 16123
law 18882
subst 18879 16123 18877 18881 18883
= 18698 42
refl 18696
law 18886
subst 18885 59 64 1902 18887
subst 18876 18877 16123 18884 18888
subst 18875 18696 16123 18889 18703
intro 18890
gen 18891
mp 18863 18874 18892
gen 18893
mp 67 18860 18894
intro 18895
* 6 193
+ 221 193
= 18897 18898
imp 61 18899
all 18900
+ 18660 0
= 16242 18902
ind 61
= 16246 1
+ 18666 0
= 1 18906
add0 18660
law 18908
refl 18902
law 18910
subst 18907 18902 18660 18909 18911
subst 7941 18660 18902 18912 18674
subst 18905 0 18902 18913 16250
mp 18903 18904 18914
* 168 6
= 18916 1
+ 14829 168
= 18918 1
+ 60 6
+ 69 5
+ 18921 168
= 18922 1
+ 60 5
s 18924
+ 18921 17
s 18926
= 18927 1
+ 18696 1
s 18929
+ 18698 5
s 18931
= 18932 1
+ 18696 193
+ 18698 6
= 18935 17883
refl 18934
law 18937
subst 18936 18696 221 18706 18938
= 1 18935
addS 18696 1
law 18941
subst 18940 18934 18930 18942 18938
subst 18933 18934 18898 18939 18943
= 18927 193
+ 18921 1
+ 18711 5
= 18946 18947
+ 539 1
+ 18821 5
= 18949 18950
all 18951
spec 29 59 1902
spec 18952 1 18953
spec 18948 5 18954
refl 18925
law 18956
subst 18945 18924 18929 18955 18957
subst 18928 18930 18898 18944 18958
addS 60 5
law 18960
subst 18923 18925 18898 18959 18961
= 18918 17887
subst 18963 58 60 1902 16370
subst 18919 18920 18898 18962 18964
mulS 6 1
law 18966
subst 18917 16368 18898 18965 18967
intro 18968
gen 18969
mp 18901 18915 18970
gen 18971
mp 63 18896 18972
intro 18973
* 51 193
= 18975 193
imp 56 18976
all 18977
* 51 0
= 18979 0
ind 56
mul0 51
law 18982
mp 18980 18981 18983
* 51 6
= 18985 1
+ 55 51
+ 236 51
= 18988 1
+ 55 0
s 18990
+ 236 0
s 18992
= 18993 1
subst 7856 55 1 1902 7858
= 18993 193
add0 55
law 18997
refl 18991
law 18999
subst 18996 18990 55 18998 19000
subst 18994 7825 193 18995 19001
addS 55 0
law 19003
subst 18989 18991 193 19002 19004
mulS 51 1
law 19006
subst 18986 18987 193 19005 19007
intro 19008
gen 19009
mp 18978 18984 19010
mp 57 18974 19011
intro 19012
= 12089 1
+ 18660 1
+ 18666 5
= 19016 1
= 19016 13
refl 19015
law 19019
subst 19018 18660 0 18671 19020
subst 19017 2 1 18641 19021
mulS 1 0
law 19023
subst 19014 19015 1 19022 19024
gen 19025
mp 54 19013 19026
intro 19027
* 0 193
= 19029 0
imp 49 19030
all 19031
* 0 0
= 19033 0
ind 49
mul0 0
law 19036
mp 19034 19035 19037
* 0 6
= 19039 1
+ 48 0
+ 18867 0
= 19042 1
add0 48
law 19044
subst 19043 48 0 1902 19045
mulS 0 1
law 19047
subst 19040 19041 0 19046 19048
intro 19049
gen 19050
mp 19032 19038 19051
mp 50 19028 19052
intro 19053
= 113 25
imp 19055 3025
= 128 8
imp 19057 17372
all 19058
spec 40 17 1902
spec 19059 5 19060
spec 19056 1 19061
= 135 1
= 17940 1
spec 14 5 7835
subst 19064 13 8 19065 1902
subst 19063 42 8 19066 17976
mp 36 19062 19067
intro 19068
gen 19069
gen 19070
gen 19071
mp 47 19054 19072
intro 19073
+ 17 193
= 19075 17644
imp 19076 37
imp 38 19077
all 19078
= 7842 7840
imp 19080 104
ind 38
subst 18621 7840 1 7846 1902
subst 2443 7842 1 19083 17899
intro 19084
mp 19081 19082 19085
= 17935 9
inj 25 8
law 19088
+ 112 6
= 19090 1
subst 19091 17644 9 17662 1902
= 1 19090
addS 17 1
law 19094
refl 19075
law 19096
subst 19093 19075 17935 19095 19097
subst 17938 19075 9 19092 19098
mp 19087 19089 19099
mp 36 1902 19100
intro 19101
intro 19102
gen 19103
mp 19079 19086 19104
gen 19105
gen 19106
mp 41 19074 19107
intro 19108
+ 112 18
= 19110 1
+ 18734 5
= 19112 1
+ 12047 1
+ 17 112
+ 19115 1
= 19116 12759
spec 11996 17 11997
spec 19117 1 19118
= 19112 13
spec 2565 5 2566
refl 19
law 19122
subst 19120 18 12047 19121 19123
subst 19113 19114 31 19119 19124
= 1 19112
+ 18734 1
= 19127 12758
spec 6291 5 6292
spec 19128 1 19129
subst 19126 19 20 19130 19123
subst 19111 19 31 19125 19131
gen 19132
gen 19133
gen 19134
mp 35 19109 19135
intro 19136
+ 17 13
+ 135 17
= 1 19139
spec 6291 1 6292
spec 11995 5 19141
refl 26
law 19143
subst 19140 26 19138 19142 19144
= 19110 113
refl 20
law 19147
subst 19146 8 13 12294 19148
subst 19111 19138 26 19145 19149
subst 19113 20 26 19150 19130
gen 19151
gen 19152
gen 19153
mp 30 19137 19154
intro 19155
+ 18 193
+ 17 17644
= 19157 19158
imp 21 19159
all 19160
+ 8 0
+ 5 7840
= 19162 19163
ind 21
+ 18 0
= 19166 1
= 18 25
= 1 7842
refl 7840
law 19170
subst 19169 7840 1 7846 19171
refl 8
law 19173
subst 19168 1 7840 19172 19174
add0 8
law 19176
subst 19167 8 19163 19175 19177
mp 19164 19165 19178
+ 18734 6
= 19180 1
s 19
s 19112
= 19183 1
s 20
s 19110
= 19186 1
+ 17 9
+ 112 17657
= 19189 113
refl 19188
law 19191
subst 19190 9 17644 17665 19192
= 1 19189
addS 17 8
law 19195
subst 19194 19188 19185 19196 19192
subst 19187 19188 19158 19193 19197
= 19183 193
refl 19182
law 19200
subst 19199 19 20 1902 19201
subst 19184 19185 19158 19198 19202
addS 18 1
law 19204
subst 19181 19182 19158 19203 19205
intro 19206
gen 19207
mp 19161 19179 19208
gen 19209
gen 19210
mp 24 19156 19211
intro 19212
= 17644 14572
imp 14 19214
all 19215
= 7840 2
ind 14
+ 0 5
= 1 19219
refl 2
law 19221
subst 19220 2 1 18641 19222
subst 18619 1 2 19223 7846
mp 19217 19218 19224
s 13
= 1 14575
spec 11 1 1902
spec 10 5 19228
subst 19227 14572 19226 19229 14622
= 17657 193
refl 9
law 19232
subst 19231 8 13 1902 19233
subst 17658 19226 14572 19230 19234
subst 17895 9 14572 19235 17662
intro 19236
gen 19237
mp 19216 19225 19238
gen 19239
mp 16 19213 19240
intro 19241
+ 6 193
s 17644
= 19243 19244
imp 10 19245
all 19246
+ 193 0
= 19248 7841
ind 10
+ 6 0
= 19251 1
subst 17839 1 7840 19172 17858
add0 193
law 19254
subst 19252 193 7841 19253 19255
mp 19249 19250 19256
+ 168 6
= 19258 1
s 7
s 14578
= 19261 1
s 9
s 17657
= 19264 193
refl 19263
law 19266
subst 19265 9 17644 17665 19267
= 19261 193
refl 19260
law 19270
subst 19269 7 9 1902 19271
subst 19262 19263 19244 19268 19272
addS 6 1
law 19274
subst 19259 19260 19244 19273 19275
intro 19276
gen 19277
mp 19247 19257 19278
gen 19279
mp 12 19242 19280
intro 19281
+ 0 193
= 19283 193
imp 3 19284
all 19285
+ 0 0
= 19287 0
ind 3
add0 0
law 19290
mp 19288 19289 19291
+ 0 6
= 19293 1
s 2
s 19219
= 19296 193
refl 19295
law 19298
subst 19297 2 1 1902 19299
addS 0 1
law 19301
subst 19294 19295 193 19300 19302
intro 19303
gen 19304
mp 19286 19292 19305
mp 4 19282 19306"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n0 = 0) → (n2 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n0) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((n0 = 0) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n2 + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False))))) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∀ n2 : Nat, (∀ n3 : Nat, (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n0 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ ((n5 * n4) = n0))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (((n0 = 0) → False) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → False) → (n2 = 0))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n2 + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n0)))))) → False))))) :=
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
