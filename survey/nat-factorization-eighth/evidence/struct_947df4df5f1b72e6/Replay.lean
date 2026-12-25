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
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n5
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 1 11
s 27
= 4 28
imp 29 7
all 30
imp 31 7
v n2
* 3 28
+ 34 1
= 33 35
imp 36 7
all 37
imp 38 7
imp 39 7
imp 32 40
imp 41 7
s 33
+ 43 3
v n8
= 44 45
imp 46 7
all 47
imp 48 7
s 11
+ 50 3
v n3
* 43 52
s 53
= 51 54
imp 55 7
all 56
imp 57 7
* 3 54
+ 59 11
= 5 60
imp 61 7
all 62
imp 63 7
imp 64 7
imp 58 65
imp 66 7
v n10
* 11 68
s 69
+ 70 3
s 43
* 72 52
s 73
= 71 74
imp 75 7
all 76
imp 77 7
* 3 74
+ 79 69
= 5 80
imp 81 7
all 82
imp 83 7
imp 84 7
imp 78 85
imp 86 7
imp 67 87
imp 49 88
all 89
all 90
s 5
+ 92 3
v n6
s 94
* 95 11
s 96
= 93 97
imp 98 7
all 99
imp 100 7
* 3 97
+ 102 5
= 33 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 101 108
imp 109 7
imp 110 7
imp 91 111
imp 112 7
imp 113 7
imp 42 114
imp 115 7
imp 116 7
all 117
imp 118 7
imp 119 7
all 120
imp 121 7
v n7
= 44 123
imp 124 7
all 125
imp 126 7
v n9
* 11 128
s 129
+ 130 3
= 131 74
imp 132 7
all 133
imp 134 7
+ 79 129
= 5 136
imp 137 7
all 138
imp 139 7
imp 140 7
imp 135 141
imp 142 7
imp 67 143
imp 127 144
all 145
all 146
s 52
+ 148 3
s 13
* 150 11
s 151
= 149 152
imp 153 7
all 154
imp 155 7
* 3 152
+ 157 52
= 33 158
imp 159 7
all 160
imp 161 7
imp 162 7
imp 156 163
imp 164 7
imp 165 7
imp 147 166
imp 167 7
imp 168 7
imp 42 169
imp 170 7
imp 171 7
all 172
imp 173 7
imp 174 7
all 175
imp 176 7
= 11 3
imp 177 178
imp 122 179
all 180
all 181
= 12 33
imp 183 7
all 184
imp 185 7
imp 182 186
imp 26 187
all 188
all 189
all 190
all 191"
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
imp 188 123
all 246
all 247
s 51
+ 249 1
* 51 5
s 251
= 250 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 51
= 17 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
= 184 0
imp 266 89
all 267
imp 268 89
* 183 127
s 270
= 7 271
imp 272 89
all 273
imp 274 89
* 1 271
+ 276 5
= 142 277
imp 278 89
all 279
imp 280 89
imp 281 89
imp 275 282
imp 283 89
v n5
* 5 285
s 286
+ 287 1
s 183
* 289 127
s 290
= 288 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 286
= 142 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 284 304
imp 269 305
all 306
all 307
imp 265 89
imp 308 309
imp 310 89
imp 311 89
imp 265 312
imp 313 89
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
s 142
+ 322 1
= 323 127
imp 324 89
all 325
imp 326 89
+ 51 1
= 328 17
imp 329 89
all 330
imp 331 89
s 161
+ 333 1
= 334 163
imp 335 89
all 336
imp 337 89
imp 123 338
imp 332 339
imp 327 340
all 341
all 342
all 343
all 344
= 7 17
imp 346 89
all 347
imp 348 89
imp 215 349
all 350
all 351
= 328 6
imp 353 89
all 354
imp 355 89
all 356
= 328 5
imp 358 89
all 359
imp 360 89
= 328 69
imp 362 89
all 363
imp 364 89
imp 361 365
imp 332 366
all 367
all 368
* 127 1
= 370 17
imp 371 89
all 372
imp 373 89
= 370 69
imp 375 89
all 376
imp 377 89
imp 374 378
all 379
all 380
all 381
= 25 69
imp 383 89
all 384
imp 385 89
imp 361 386
all 387
all 388
= 8 127
imp 390 89
all 391
imp 392 89
= 59 17
imp 394 89
all 395
imp 396 89
imp 393 397
imp 361 398
all 399
imp 136 89
imp 400 401
imp 402 89
imp 403 89
imp 361 404
imp 405 89
imp 406 89
all 407
imp 408 89
all 409
all 410
s 127
= 7 412
imp 413 89
all 414
imp 415 89
* 412 1
+ 417 5
= 418 17
imp 419 89
all 420
imp 421 89
imp 422 89
imp 416 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
* 271 1
+ 431 5
= 432 142
imp 433 89
all 434
imp 435 89
imp 436 89
imp 275 437
imp 438 89
imp 439 284
all 440
all 441
all 442
all 443
imp 284 89
all 445
imp 446 89
all 447
all 448
all 449
imp 361 212
all 451
* 5 5
* 5 453
s 454
= 58 455
imp 456 89
all 457
imp 458 89
imp 361 459
all 460
* 127 17
* 462 59
* 163 70
= 463 464
all 465
all 466
all 467
all 468
= 328 142
imp 470 89
all 471
imp 472 89
= 8 142
imp 474 89
all 475
imp 476 89
= 59 285
imp 478 89
all 479
imp 480 89
imp 477 481
imp 361 482
all 483
= 25 127
imp 485 89
all 486
imp 487 89
* 183 285
s 489
* 490 5
* 412 285
s 492
* 493 1
s 494
= 491 495
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
imp 349 502
imp 488 503
imp 484 504
imp 473 505
all 506
all 507
all 508
all 509
s 70
* 5 511
+ 512 1
* 17 513
s 514
s 69
* 516 511
= 515 517
all 518
all 519
all 520
= 59 127
imp 522 89
all 523
imp 524 89
imp 219 525
imp 361 526
all 527
= 7 127
imp 529 89
all 530
imp 531 89
* 6 142
s 533
* 534 1
* 412 142
s 536
* 537 17
s 538
= 535 539
imp 540 89
all 541
imp 542 89
imp 532 543
all 544
imp 545 89
all 546
imp 547 89
imp 528 548
imp 332 549
all 550
all 551
s 417
+ 462 5
* 553 554
+ 17 555
* 1 554
+ 557 17
* 558 412
+ 559 5
= 556 560
all 561
all 562
all 563
all 564
= 184 537
imp 566 89
all 567
imp 568 89
* 1 537
+ 570 17
= 285 571
imp 572 89
all 573
imp 574 89
imp 575 89
imp 569 576
imp 577 89
* 537 1
= 579 5
imp 580 89
all 581
imp 582 89
+ 285 5
= 584 571
imp 585 89
all 586
imp 587 89
imp 588 89
imp 569 589
imp 590 89
imp 583 591
imp 578 592
all 593
all 594
all 595
all 596
all 597
= 328 127
imp 599 89
all 600
imp 601 89
= 59 142
imp 603 89
all 604
imp 605 89
imp 393 606
imp 361 607
all 608
= 5 571
imp 610 89
all 611
imp 612 89
imp 613 89
imp 569 614
imp 615 89
= 184 285
imp 617 89
all 618
imp 619 89
v n6
* 183 621
s 622
= 7 623
imp 624 89
all 625
imp 626 89
v n7
* 1 623
+ 629 5
= 628 630
imp 631 89
all 632
imp 633 89
imp 634 89
imp 627 635
imp 636 89
= 127 630
imp 638 89
all 639
imp 640 89
imp 641 89
imp 627 642
imp 643 89
imp 637 644
imp 620 645
all 646
all 647
imp 648 89
imp 616 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 393 654
imp 609 655
imp 602 656
all 657
all 658
all 659
all 660
imp 284 477
all 662
all 663
all 664
all 665
s 285
= 323 667
imp 668 89
all 669
imp 670 89
* 322 5
+ 672 127
= 673 285
* 322 1
+ 675 17
= 676 285
imp 677 219
imp 674 678
imp 671 679
all 680
all 681
all 682
all 683
all 684
all 685
= 184 412
imp 687 89
all 688
imp 689 89
+ 417 17
= 691 142
imp 692 89
all 693
imp 694 89
imp 695 89
imp 690 696
imp 697 89
= 418 142
imp 699 89
all 700
imp 701 89
imp 702 89
imp 416 703
imp 704 89
imp 705 119
imp 698 706
all 707
all 708
all 709
all 710
imp 284 439
all 712
all 713
all 714
all 715
= 7 537
imp 717 89
all 718
imp 719 89
+ 570 5
= 285 721
imp 722 89
all 723
imp 724 89
imp 725 89
imp 720 726
imp 727 89
imp 728 119
imp 578 729
all 730
all 731
all 732
all 733
all 734
= 143 5
imp 736 89
all 737
imp 738 89
* 183 142
s 740
= 7 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 5
= 127 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
imp 637 754
imp 620 755
all 756
all 757
imp 758 89
all 759
imp 760 89
imp 739 761
imp 400 762
imp 361 763
all 764
all 765
all 766
all 767
+ 412 1
s 672
= 769 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 127
= 17 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
= 184 621
imp 784 89
all 785
imp 786 89
* 183 628
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n8
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 284
imp 787 804
all 805
all 806
imp 807 89
imp 783 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
all 816
all 817
all 818
all 819
* 183 794
s 821
= 7 822
imp 823 89
all 824
imp 825 89
v n9
* 1 822
+ 828 5
= 827 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 826 834
imp 835 89
imp 836 637
imp 620 837
all 838
all 839
= 184 127
imp 841 89
all 842
imp 843 89
= 285 747
imp 845 89
all 846
imp 847 89
imp 848 89
imp 745 849
imp 850 89
imp 851 637
imp 844 852
imp 840 853
all 854
all 855
all 856
all 857
all 858
all 859
all 860
* 5 628
s 862
+ 863 1
= 864 291
imp 865 89
all 866
imp 867 89
+ 296 862
= 142 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 868 874
imp 875 89
imp 284 876
imp 787 877
all 878
all 879
imp 783 89
imp 880 881
imp 882 89
imp 883 89
imp 265 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
s 621
= 184 893
imp 894 89
all 895
imp 896 89
imp 897 877
all 898
all 899
* 127 285
s 901
+ 902 1
s 322
* 904 5
s 905
= 903 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 901
= 17 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
imp 919 89
imp 900 920
imp 921 89
imp 922 89
imp 265 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 892 931
all 932
all 933
all 934
= 143 51
imp 936 89
all 937
imp 938 89
= 5 0
imp 939 940
= 17 0
imp 942 940
= 184 628
imp 944 89
all 945
imp 946 89
* 5 827
s 948
+ 949 1
= 950 291
imp 951 89
all 952
imp 953 89
+ 296 948
= 142 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 954 960
imp 961 89
imp 284 962
imp 947 963
all 964
all 965
* 667 5
s 967
= 769 968
imp 969 89
all 970
imp 971 89
* 1 968
+ 973 127
= 17 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 972 979
imp 980 89
imp 981 89
imp 966 982
imp 983 89
imp 984 89
imp 265 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 990 89
all 991
imp 992 89
= 64 127
imp 994 89
imp 993 995
imp 996 89
imp 997 89
all 998
imp 999 89
= 250 142
imp 1001 89
all 1002
imp 1003 89
imp 942 89
* 142 1
= 1006 5
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1005 1011
imp 1004 1012
imp 1013 89
imp 1000 1014
imp 1015 89
imp 1016 89
imp 943 1017
imp 1018 89
imp 1019 89
imp 941 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
all 1028
all 1029
= 250 17
imp 1031 89
all 1032
imp 1033 89
= 1 51
imp 1035 89
= 1 17
imp 1036 1037
imp 525 1038
all 1039
imp 1040 89
imp 1034 1041
imp 1042 89
= 128 51
imp 1044 89
all 1045
imp 1046 89
imp 1047 940
= 127 0
imp 1049 940
* 5 794
s 1051
+ 1052 1
= 1053 291
imp 1054 89
all 1055
imp 1056 89
+ 296 1051
= 142 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 1057 1063
imp 1064 89
imp 284 1065
imp 947 1066
all 1067
all 1068
imp 1069 982
imp 1070 89
imp 1071 89
imp 265 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
= 64 142
imp 1081 89
imp 1080 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
= 250 127
imp 1088 89
all 1089
imp 1090 89
imp 1049 89
= 370 5
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1092 1097
imp 1091 1098
imp 1099 89
imp 1087 1100
imp 1101 89
imp 1102 89
imp 1050 1103
imp 1104 89
imp 1105 89
imp 1048 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1043 1111
imp 1043 89
imp 1113 206
imp 1114 89
imp 1112 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
all 1120
all 1121
imp 892 89
all 1123
imp 1124 89
all 1125
all 1126
= 70 5
imp 1128 89
all 1129
imp 1130 89
imp 1131 1096
imp 374 1132
all 1133
all 1134
all 1135
* 5 621
s 1137
+ 1138 1
= 1139 291
imp 1140 89
all 1141
imp 1142 89
+ 296 1137
= 142 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1143 1149
imp 1150 89
imp 284 1151
imp 269 1152
all 1153
all 1154
= 769 252
imp 1156 89
all 1157
imp 1158 89
+ 257 127
= 17 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1159 1165
imp 1166 89
imp 1167 89
imp 1155 1168
imp 1169 89
imp 1170 89
imp 265 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 1035
all 1180
all 1181
= 769 906
imp 1183 89
all 1184
imp 1185 89
+ 911 127
= 17 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1186 1192
imp 1193 89
imp 1194 89
imp 900 1195
imp 1196 89
imp 1197 89
imp 265 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
* 1 127
= 5 1207
imp 1208 89
imp 1080 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1206 1214
all 1215
all 1216
all 1217
= 323 968
imp 1219 89
all 1220
imp 1221 89
+ 973 142
= 17 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1222 1228
imp 1229 89
imp 1230 89
imp 1069 1231
imp 1232 89
imp 1233 89
imp 265 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1080 119
imp 1242 1243
all 1244
all 1245
all 1246
all 1247
imp 787 963
all 1249
all 1250
imp 1251 881
imp 1252 89
imp 1253 89
imp 265 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
+ 794 621
= 184 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 963
all 1268
all 1269
* 285 127
s 1271
+ 1272 1
+ 621 142
s 1274
* 1275 5
s 1276
= 1273 1277
imp 1278 89
all 1279
imp 1280 89
* 1 1277
+ 1282 1271
= 17 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 1281 1288
imp 1289 89
imp 1290 89
imp 1270 1291
imp 1292 89
imp 1293 89
imp 265 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1262 1302
all 1303
all 1304
imp 892 1305
all 1306
all 1307
all 1308
= 184 794
imp 1310 89
all 1311
imp 1312 89
imp 1313 963
all 1314
all 1315
* 893 5
s 1317
= 323 1318
imp 1319 89
all 1320
imp 1321 89
* 1 1318
+ 1323 142
= 17 1324
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
imp 1322 1329
imp 1330 89
imp 1331 89
imp 1316 1332
imp 1333 89
imp 1334 89
imp 265 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 993 1131
imp 1343 1344
imp 147 1345
all 1346
all 1347
all 1348
all 1349
all 1350
* 462 1
= 1352 163
imp 1353 89
all 1354
imp 1355 89
imp 1356 1131
imp 1005 1357
all 1358
all 1359
all 1360
= 250 285
imp 1362 89
all 1363
imp 1364 89
v n10
* 5 1366
s 1367
+ 1368 1
= 1369 291
imp 1370 89
all 1371
imp 1372 89
+ 296 1367
= 142 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 1373 1379
imp 1380 89
imp 284 1381
imp 947 1382
all 1383
all 1384
imp 1385 982
imp 1386 89
imp 1387 89
imp 265 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 994
all 1397
* 285 1
= 1399 5
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
= 184 827
imp 1405 89
all 1406
imp 1407 89
imp 1408 1382
all 1409
all 1410
s 628
* 1412 5
s 1413
= 769 1414
imp 1415 89
all 1416
imp 1417 89
* 1 1414
+ 1419 127
= 17 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1418 1425
imp 1426 89
imp 1427 89
imp 1411 1428
imp 1429 89
imp 1430 89
imp 265 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 606
all 1440
= 143 17
imp 1442 89
all 1443
imp 1444 89
imp 1441 1445
imp 1445 1441
imp 1447 89
imp 1446 1448
imp 1449 89
imp 1404 1450
imp 1398 1451
imp 1005 1452
imp 1365 1453
all 1454
all 1455
all 1456
all 1457
all 1458
+ 285 1
= 1460 51
imp 1461 89
all 1462
imp 1463 89
imp 1464 942
imp 1049 942
imp 1313 1382
all 1467
all 1468
= 769 1318
imp 1470 89
all 1471
imp 1472 89
+ 1323 127
= 17 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1473 1479
imp 1480 89
imp 1481 89
imp 1469 1482
imp 1483 89
imp 1484 89
imp 265 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
* 1 17
= 1494 142
imp 1495 89
imp 1493 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
= 1399 17
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1092 1506
imp 1365 1507
imp 1508 89
imp 1501 1509
imp 1510 89
imp 1511 89
imp 1466 1512
imp 1513 89
imp 1514 89
imp 1465 1515
imp 1516 89
imp 993 994
imp 1517 1518
all 1519
all 1520
all 1521
all 1522
all 1523
all 1518
imp 1022 1525
all 1526
all 1527
all 1528
all 1529
imp 1022 1013
all 1531
all 1532
all 1533
all 1534
imp 993 606
all 1536
imp 1022 1537
all 1538
all 1539
all 1540
all 1541
= 0 0
imp 1543 940
= 64 0
imp 1545 89
imp 1080 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1543 89
imp 1552 1097
imp 1091 1553
imp 1554 89
imp 1551 1555
imp 1556 89
imp 1557 89
imp 1544 1558
imp 1559 89
imp 1560 89
imp 1048 1561
imp 1562 89
imp 1563 940
all 1564
all 1565
all 1566
imp 1022 941
all 1568
all 1569
all 1570
all 1571
+ 621 1
= 1573 51
imp 1574 89
all 1575
imp 1576 89
imp 1577 1049
= 142 0
imp 1579 1049
v n11
* 5 1581
s 1582
+ 1583 1
= 1584 291
imp 1585 89
all 1586
imp 1587 89
+ 296 1582
= 142 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1588 1594
imp 1595 89
imp 284 1596
imp 1408 1597
all 1598
all 1599
imp 1600 1428
imp 1601 89
imp 1602 89
imp 265 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
= 1207 285
imp 1612 89
imp 1611 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
= 250 621
imp 1619 89
all 1620
imp 1621 89
imp 1579 89
* 621 1
= 1624 127
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1623 1629
imp 1622 1630
imp 1631 89
imp 1618 1632
imp 1633 89
imp 1634 89
imp 1580 1635
imp 1636 89
imp 1637 89
imp 1578 1638
imp 1639 89
imp 1577 940
imp 1579 940
imp 947 1597
all 1643
all 1644
imp 1645 982
imp 1646 89
imp 1647 89
imp 265 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
= 64 285
imp 1657 89
imp 1656 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
= 1624 5
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1623 1668
imp 1622 1669
imp 1670 89
imp 1663 1671
imp 1672 89
imp 1673 89
imp 1642 1674
imp 1675 89
imp 1676 89
imp 1641 1677
imp 1678 89
= 127 5
imp 1679 1680
imp 1640 1681
all 1682
all 1683
all 1684
all 1685
all 1686
all 1687
imp 1679 89
all 1689
imp 1690 89
imp 1691 1037
all 1692
imp 1022 1693
all 1694
all 1695
all 1696
all 1697
imp 892 361
all 1699
all 1700
imp 361 1701
all 1702
imp 207 123
imp 1131 1704
all 1705
all 1706
= 48 5
imp 1708 89
all 1709
imp 1710 89
imp 1711 206
all 1712
imp 397 119
imp 1131 1714
all 1715
all 1716
= 59 51
imp 1718 89
all 1719
imp 1720 89
imp 1721 1035
all 1722
imp 206 940
= 52 5
imp 1725 89
imp 1080 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
= 370 51
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 207 1736
imp 1091 1737
imp 1738 89
imp 1731 1739
imp 1740 89
imp 1741 89
imp 1724 1742
imp 1743 89
imp 1744 89
imp 1048 1745
imp 1746 89
imp 892 1747
imp 1091 1748
all 1749
all 1750
all 1751
imp 1464 940
imp 1396 995
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1005 1404
imp 1365 1759
imp 1760 89
imp 1758 1761
imp 1762 89
imp 1763 89
imp 943 1764
imp 1765 89
imp 1766 89
imp 1753 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 1037
imp 1242 1773
all 1774
all 1775
imp 1034 1776
all 1777
all 1778
imp 1131 89
imp 1025 206
all 1781
imp 1780 1782
all 1783
all 1784
= 25 51
imp 1786 89
all 1787
imp 1788 89
imp 1789 1782
all 1790
all 1791
= 51 0
imp 1793 940
= 64 51
imp 1795 89
imp 1080 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1793 89
imp 1802 1097
imp 1091 1803
imp 1804 89
imp 1801 1805
imp 1806 89
imp 1807 89
imp 1794 1808
imp 1809 89
imp 1810 89
imp 1048 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 206
all 1817
all 1818
imp 231 89
all 1820
imp 1821 89
imp 1822 206
all 1823
imp 397 397
imp 102 1825
all 1826
imp 1827 89
imp 92 1828
imp 1829 89
imp 1830 89
imp 102 1831
imp 1832 89
all 1833
+ 69 1
= 1835 127
imp 1836 89
imp 532 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 361 1845
all 1846
all 1847
= 1 127
imp 942 1849
+ 370 5
= 1851 142
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 532 1856
imp 1857 89
imp 602 1858
imp 1859 89
imp 1850 1860
imp 1861 89
imp 1839 1862
all 1863
all 1864
all 1865
all 1866
imp 940 1037
+ 70 5
= 1869 127
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 349 1874
imp 1875 89
imp 332 1876
imp 1877 89
imp 1868 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
all 1883
all 1884
imp 525 397
imp 606 1886
all 1887
imp 1888 89
imp 397 1889
imp 1890 89
imp 1891 89
imp 525 1892
imp 1893 89
imp 606 397
imp 525 1895
all 1896
imp 1897 89
imp 525 1898
imp 1899 89
imp 1900 89
imp 397 1901
imp 1902 89
imp 1894 1903
all 1904
all 1905
all 1906
= 370 18
imp 1908 89
all 1909
imp 1910 89
imp 1911 1096
imp 374 1912
all 1913
all 1914
all 1915
imp 1911 374
imp 1096 1917
all 1918
all 1919
all 1920
+ 17 163
+ 0 370
= 1922 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 1131
all 1931
all 1932
* 285 5
+ 142 1934
+ 127 1399
= 1935 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
+ 127 1934
+ 17 1399
= 1944 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
= 1935 1945
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1952 1959
imp 1943 1960
all 1961
all 1962
all 1963
all 1964
* 142 5
+ 127 1966
+ 17 1006
= 1967 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
+ 17 1966
+ 127 1006
= 1976 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1975 1984
all 1985
all 1986
all 1987
= 1006 127
imp 1989 89
all 1990
imp 1991 89
imp 1975 1952
imp 1992 1993
all 1994
all 1995
all 1996
all 1997
imp 1131 1930
all 1999
all 2000
imp 481 397
imp 606 2002
all 2003
imp 2004 89
imp 606 2005
imp 2006 89
imp 2007 89
imp 525 2008
imp 2009 89
imp 525 2002
all 2011
imp 2012 89
imp 606 2013
imp 2014 89
imp 2015 89
imp 397 2016
imp 2017 89
imp 2010 2018
imp 1943 2019
all 2020
all 2021
all 2022
all 2023
= 7 142
imp 2025 89
all 2026
imp 2027 89
+ 462 1
= 2029 142
imp 2030 89
imp 2028 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 602 2036
imp 2037 89
imp 943 2038
imp 2039 89
imp 1839 2040
all 2041
all 2042
all 2043
all 2044
imp 940 206
imp 332 1842
imp 2047 89
imp 2046 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
all 2053
all 2054
= 769 285
imp 2056 89
all 2057
imp 2058 89
* 142 127
+ 2060 17
= 2061 285
imp 2062 89
imp 2059 2063
imp 2064 89
= 7 285
imp 2066 89
all 2067
imp 2068 89
+ 1966 1
= 2070 285
imp 2071 89
imp 2069 2072
imp 2073 89
= 17 1
imp 2075 89
imp 1680 2076
imp 2077 89
imp 2074 2078
imp 2065 2079
all 2080
all 2081
all 2082
all 2083
all 2084
all 2085
imp 1862 1839
imp 2040 2087
imp 602 2088
all 2089
all 2090
all 2091
all 2092
imp 1862 1836
imp 2040 2094
all 2095
all 2096
all 2097
all 2098
+ 142 370
= 1922 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 1880 2107
all 2108
all 2109
all 2110
= 5 17
imp 1049 2112
= 184 142
imp 2114 89
all 2115
imp 2116 89
+ 1006 17
= 2118 127
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2117 2123
imp 2124 89
imp 473 2125
imp 2126 89
imp 2113 2127
imp 2128 89
imp 481 1895
all 2130
imp 2131 89
imp 525 2132
imp 2133 89
imp 2134 89
imp 606 2135
imp 2136 89
imp 2018 2137
imp 2129 2138
all 2139
all 2140
all 2141
all 2142
imp 1894 89
all 2144
imp 2145 89
imp 488 2146
all 2147
all 2148
all 2149
all 2146
all 2151
imp 1131 1356
all 2153
all 2154
all 2155
= 370 285
imp 2157 89
all 2158
imp 2159 89
= 370 142
imp 2161 89
all 2162
imp 2163 89
= 59 621
imp 2165 89
all 2166
imp 2167 89
imp 481 606
imp 2168 2169
all 2170
imp 2171 89
imp 2164 2172
imp 2173 89
imp 2174 89
imp 2160 2175
imp 2176 89
* 17 285
= 59 2178
imp 2179 89
all 2180
imp 2181 89
* 17 142
= 59 2183
imp 2184 89
all 2185
imp 2186 89
* 17 127
= 59 2188
imp 2189 89
all 2190
imp 2191 89
imp 2187 2192
imp 2182 2193
imp 2177 2194
all 2195
all 2196
all 2197
all 2198
all 2199
imp 119 1131
all 2201
all 2202
imp 397 1035
imp 525 2204
all 2205
= 55 17
imp 2207 89
all 2208
imp 2209 89
imp 397 1721
imp 525 2211
all 2212
imp 2213 89
imp 97 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
imp 2206 2219
all 2220
all 2221
imp 525 1035
imp 397 2223
all 2224
= 59 462
imp 2226 89
all 2227
imp 2228 89
imp 2229 525
imp 525 2229
imp 2231 89
imp 2230 2232
imp 2233 89
imp 2225 2234
all 2235
all 2236
all 2237
imp 606 1035
imp 397 2239
all 2240
imp 2229 397
imp 397 2229
imp 2243 89
imp 2242 2244
imp 2245 89
imp 2241 2246
all 2247
all 2248
all 2249
imp 1036 1849
imp 606 2251
all 2252
imp 2253 89
imp 1091 2254
imp 2255 89
imp 374 89
imp 378 89
imp 1097 2258
imp 2257 2259
imp 2256 2260
all 2261
all 2262
all 2263
= 250 628
imp 2265 89
all 2266
imp 2267 89
= 59 794
imp 2269 89
all 2270
imp 2271 89
= 1 628
imp 1036 2273
imp 2272 2274
all 2275
imp 2276 89
imp 2268 2277
imp 2278 89
= 285 0
imp 2280 89
+ 628 1
= 2282 51
imp 2283 89
all 2284
imp 2285 89
imp 2286 1049
imp 2280 1049
v n12
* 5 2289
s 2290
+ 2291 1
= 2292 291
imp 2293 89
all 2294
imp 2295 89
+ 296 2290
= 142 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2296 2302
imp 2303 89
imp 284 2304
imp 1408 2305
all 2306
all 2307
imp 2308 1428
imp 2309 89
imp 2310 89
imp 265 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
= 1494 621
imp 2320 89
imp 2319 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
* 628 1
= 2327 17
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2281 2332
imp 2268 2333
imp 2334 89
imp 2326 2335
imp 2336 89
imp 2337 89
imp 2288 2338
imp 2339 89
imp 2340 89
imp 2287 2341
imp 2342 89
imp 2286 942
imp 1579 942
imp 1313 2305
all 2346
all 2347
imp 2348 1482
imp 2349 89
imp 2350 89
imp 265 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 1658
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
= 2327 5
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 1623 2369
imp 2268 2370
imp 2371 89
imp 2364 2372
imp 2373 89
imp 2374 89
imp 2345 2375
imp 2376 89
imp 2377 89
imp 2344 2378
imp 2379 89
+ 127 17
= 2381 0
imp 2286 2382
* 285 142
= 2384 0
imp 2385 2382
+ 827 794
= 184 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 2305
all 2392
all 2393
+ 628 621
s 2395
* 2396 5
s 2397
= 769 2398
imp 2399 89
all 2400
imp 2401 89
* 1 2398
+ 2403 127
= 17 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2402 2409
imp 2410 89
imp 2411 89
imp 2394 2412
imp 2413 89
imp 2414 89
imp 265 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
* 1 69
* 621 285
= 2424 2425
imp 2426 89
imp 2423 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2385 89
= 2327 69
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2433 2438
imp 2268 2439
imp 2440 89
imp 2432 2441
imp 2442 89
imp 2443 89
imp 2386 2444
imp 2445 89
imp 2446 89
imp 2383 2447
imp 2448 89
imp 2380 2449
imp 2343 2450
imp 1623 2451
imp 2281 2452
imp 2279 2453
all 2454
all 2455
all 2456
all 2457
all 2458
all 2459
all 2460
imp 940 89
imp 2385 1049
= 64 2425
imp 2464 89
imp 2319 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2433 2369
imp 2268 2471
imp 2472 89
imp 2470 2473
imp 2474 89
imp 2475 89
imp 2463 2476
imp 2477 89
imp 2478 89
imp 2287 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2280 942
= 64 621
imp 2486 89
imp 2359 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2281 2369
imp 2268 2493
imp 2494 89
imp 2492 2495
imp 2496 89
imp 2497 89
imp 2485 2498
imp 2499 89
imp 2500 89
imp 2344 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2286 940
imp 947 2305
all 2508
all 2509
imp 2510 982
imp 2511 89
imp 2512 89
imp 265 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 1658
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 2372
imp 2527 89
imp 2528 89
imp 1642 2529
imp 2530 89
imp 2531 89
imp 2507 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
= 17 8
imp 2537 2538
imp 2506 2539
imp 2484 2540
all 2541
all 2542
all 2543
imp 207 2544
imp 2462 2545
imp 2256 2546
all 2547
all 2548
all 2549
= 184 1412
imp 2551 89
all 2552
imp 2553 89
imp 2554 1066
all 2555
all 2556
s 667
* 2558 5
s 2559
= 769 2560
imp 2561 89
all 2562
imp 2563 89
* 1 2560
+ 2565 127
= 17 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2564 2571
imp 2572 89
imp 2573 89
imp 2557 2574
imp 2575 89
imp 2576 89
imp 265 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
* 5 127
= 1 2586
imp 2585 2587
imp 1242 2588
all 2589
all 2590
all 2591
all 2592
imp 1563 89
all 2594
imp 2595 89
imp 2596 206
all 2597
all 2598
* 5 0
s 2600
+ 2601 1
= 2602 291
imp 2603 89
all 2604
imp 2605 89
+ 296 2600
= 142 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2606 2612
imp 2613 89
imp 284 2614
imp 897 2615
all 2616
all 2617
imp 2618 1195
imp 2619 89
imp 2620 89
imp 265 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 206
all 2630
all 2631
imp 966 1231
imp 2633 89
imp 2634 89
imp 265 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2521 995
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 1005 2369
imp 2268 2649
imp 2650 89
imp 2648 2651
imp 2652 89
imp 2653 89
imp 943 2654
imp 2655 89
imp 2656 89
imp 2507 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
= 1 2188
imp 2662 2663
imp 2643 2664
all 2665
all 2666
all 2667
imp 1025 2668
imp 2256 2669
all 2670
all 2671
all 2672
+ 667 1
= 2674 1318
imp 2675 89
all 2676
imp 2677 89
+ 1323 285
= 17 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2678 2684
imp 2685 89
imp 2686 89
imp 1316 2687
imp 2688 89
imp 2689 89
imp 265 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2359 1082
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 1092 2369
imp 2268 2704
imp 2705 89
imp 2703 2706
imp 2707 89
imp 2708 89
imp 1466 2709
imp 2710 89
imp 2711 89
imp 2344 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2280 940
imp 2521 2487
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 2495
imp 2724 89
imp 2725 89
imp 2718 2726
imp 2727 89
imp 2728 89
imp 2507 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
= 5 370
imp 2734 2735
imp 2717 2736
imp 2698 2737
all 2738
all 2739
all 2740
imp 2256 2741
all 2742
all 2743
all 2744
imp 1117 1111
imp 1043 2746
all 2747
all 2748
all 2749
= 1 142
imp 1036 2751
imp 481 2752
all 2753
imp 2754 89
imp 1004 2755
imp 2756 89
imp 1469 1332
imp 2758 89
imp 2759 89
imp 265 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 993 119
imp 2768 2769
all 2770
all 2771
= 1 285
imp 1036 2773
imp 2168 2774
all 2775
imp 2776 89
imp 1365 2777
imp 2778 89
imp 2779 1691
imp 2779 89
imp 2781 206
imp 2782 89
imp 2780 2783
imp 2784 89
= 17 59
imp 2785 2786
all 2787
imp 2772 2788
imp 2757 2789
all 2790
all 2791
all 2792
all 2793
imp 2785 89
all 2795
imp 1080 2487
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2281 1097
imp 1091 2802
imp 2803 89
imp 2801 2804
imp 2805 89
imp 2806 89
imp 2718 2807
imp 2808 89
imp 2809 89
imp 1048 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 1043 2815
imp 2816 1115
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
hyp
spec 1121 17 2822
spec 2821 127 2823
= 70 127
imp 2825 89
all 2826
imp 2827 89
spec 2826 1 2822
= 59 628
imp 2830 89
all 2831
imp 2832 89
= 1 621
imp 1036 2834
imp 2833 2835
all 2836
imp 2837 89
imp 1622 2838
imp 2839 89
imp 2840 2734
imp 2840 89
imp 2842 206
imp 2843 89
imp 2841 2844
imp 2845 89
= 127 70
imp 2846 2847
= 323 1414
imp 2849 89
all 2850
imp 2851 89
+ 1419 142
= 17 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2852 2858
imp 2859 89
imp 2860 89
imp 1600 2861
imp 2862 89
imp 2863 89
imp 265 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 1493 119
imp 2872 2873
all 2874
all 2875
= 184 1366
imp 2877 89
all 2878
imp 2879 89
imp 2880 2305
all 2881
all 2882
s 794
* 2884 5
s 2885
= 323 2886
imp 2887 89
all 2888
imp 2889 89
* 1 2886
+ 2891 142
= 17 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2890 2897
imp 2898 89
imp 2899 89
imp 2883 2900
imp 2901 89
imp 2902 89
imp 265 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 1656 119
imp 2911 2912
all 2913
all 2914
+ 794 1
= 2916 51
imp 2917 89
all 2918
imp 2919 89
imp 2920 940
= 621 0
imp 2922 940
v n13
* 5 2924
s 2925
+ 2926 1
= 2927 291
imp 2928 89
all 2929
imp 2930 89
+ 296 2925
= 142 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2931 2937
imp 2938 89
imp 284 2939
imp 947 2940
all 2941
all 2942
imp 2943 982
imp 2944 89
imp 2945 89
imp 265 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
= 64 628
imp 2955 89
imp 2954 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
= 250 794
imp 2962 89
all 2963
imp 2964 89
imp 2922 89
* 794 1
= 2967 5
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2966 2972
imp 2965 2973
imp 2974 89
imp 2961 2975
imp 2976 89
imp 2977 89
imp 2923 2978
imp 2979 89
imp 2980 89
imp 2921 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2279 2986
imp 2279 89
imp 2988 206
imp 2989 89
imp 2987 2990
imp 2991 89
= 142 59
imp 2992 2993
all 2994
imp 2915 2995
imp 2840 2996
imp 1313 2940
all 2998
all 2999
imp 3000 1332
imp 3001 89
imp 3002 89
imp 265 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 2521 119
imp 3011 3012
all 3013
all 3014
= 59 827
imp 3016 89
all 3017
imp 3018 89
= 1 794
imp 1036 3020
imp 3019 3021
all 3022
imp 3023 89
imp 2965 3024
imp 3025 89
+ 827 1
= 3027 51
imp 3028 89
all 3029
imp 3030 89
imp 3031 940
= 628 0
imp 3033 940
v n14
* 5 3035
s 3036
+ 3037 1
= 3038 291
imp 3039 89
all 3040
imp 3041 89
+ 296 3036
= 142 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
imp 284 3050
imp 947 3051
all 3052
all 3053
imp 3054 982
imp 3055 89
imp 3056 89
imp 265 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
= 64 794
imp 3066 89
imp 3065 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
= 250 827
imp 3073 89
all 3074
imp 3075 89
imp 3033 89
* 827 1
= 3078 5
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3077 3083
imp 3076 3084
imp 3085 89
imp 3072 3086
imp 3087 89
imp 3088 89
imp 3034 3089
imp 3090 89
imp 3091 89
imp 3032 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3026 3097
imp 3026 89
imp 3099 206
imp 3100 89
imp 3098 3101
imp 3102 89
imp 3103 2786
all 3104
imp 3015 3105
imp 2279 3106
all 3107
imp 1313 3051
all 3109
all 3110
imp 3111 1332
imp 3112 89
imp 3113 89
imp 265 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 2769
all 3123
all 3124
= 59 1366
imp 3126 89
all 3127
imp 3128 89
= 1 827
imp 1036 3130
imp 3129 3131
all 3132
imp 3133 89
imp 3076 3134
imp 3135 89
+ 1366 1
= 3137 51
imp 3138 89
all 3139
imp 3140 89
imp 3141 940
v n15
* 5 3143
s 3144
+ 3145 1
= 3146 291
imp 3147 89
all 3148
imp 3149 89
+ 296 3144
= 142 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
imp 284 3158
imp 947 3159
all 3160
all 3161
imp 3162 982
imp 3163 89
imp 3164 89
imp 265 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 1658
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
= 250 1366
imp 3179 89
all 3180
imp 3181 89
* 1366 1
= 3183 5
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 1623 3188
imp 3182 3189
imp 3190 89
imp 3178 3191
imp 3192 89
imp 3193 89
imp 1642 3194
imp 3195 89
imp 3196 89
imp 3142 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3136 3202
imp 3136 89
imp 3204 206
imp 3205 89
imp 3203 3206
imp 3207 89
imp 3208 2786
all 3209
imp 3125 3210
imp 3026 3211
all 3212
all 3213
spec 2793 142 2822
spec 3214 127 3215
spec 3108 17 3216
spec 2997 5 3217
mp 2779 3218 2822
mp 2876 3219 2822
spec 2848 1 3220
mp 2785 3221 2822
refl 17
law 3223
subst 1849 17 59 3222 3224
mp 394 2829 3225
intro 3226
mp 2828 2822 3227
intro 3228
gen 3229
mp 2796 2824 3230
intro 3231
dne 3232
intro 3233
intro 3234
gen 3235
gen 3236
gen 3237
gen 3238
intro 3239
imp 1493 89
all 3241
imp 787 1597
all 3243
all 3244
imp 3245 881
imp 3246 89
imp 3247 89
imp 265 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
spec 1126 142 2822
spec 3259 17 3260
= 127 69
= 142 462
imp 3065 1082
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 1092 3083
imp 3076 3269
imp 3270 89
imp 3268 3271
imp 3272 89
imp 3273 89
imp 1050 3274
imp 3275 89
imp 3276 89
imp 3032 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3173 995
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 1005 3188
imp 3182 3290
imp 3291 89
imp 3289 3292
imp 3293 89
imp 3294 89
imp 943 3295
imp 3296 89
imp 3297 89
imp 3142 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
spec 1029 621 2822
spec 3306 5 3307
= 285 2060
= 621 1
imp 3031 1579
imp 3033 1579
imp 2880 3051
all 3313
all 3314
= 769 2886
imp 3316 89
all 3317
imp 3318 89
+ 2891 127
= 17 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3319 3325
imp 3326 89
imp 3327 89
imp 3315 3328
imp 3329 89
imp 3330 89
imp 265 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 3067
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 3086
imp 3345 89
imp 3346 89
imp 3312 3347
imp 3348 89
imp 3349 89
imp 3311 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3065 995
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 1005 3083
imp 3076 3361
imp 3362 89
imp 3360 3363
imp 3364 89
imp 3365 89
imp 943 3366
imp 3367 89
imp 3368 89
imp 3032 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
= 2674 2886
imp 3375 89
all 3376
imp 3377 89
+ 2891 285
= 17 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3378 3384
imp 3385 89
imp 3386 89
imp 2883 3387
imp 3388 89
imp 3389 89
imp 265 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3141 942
imp 1313 3159
all 3400
all 3401
imp 3402 1482
imp 3403 89
imp 3404 89
imp 265 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 1082
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 1092 3188
imp 3182 3419
imp 3420 89
imp 3418 3421
imp 3422 89
imp 3423 89
imp 1466 3424
imp 3425 89
imp 3426 89
imp 3399 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
= 794 0
imp 3433 940
= 64 827
imp 3435 89
imp 3173 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3433 89
imp 3442 3188
imp 3182 3443
imp 3444 89
imp 3441 3445
imp 3446 89
imp 3447 89
imp 3434 3448
imp 3449 89
imp 3450 89
imp 3142 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
= 5 1399
imp 3456 3457
imp 3432 3458
imp 3398 3459
= 184 1581
imp 3461 89
all 3462
imp 3463 89
imp 3464 2940
all 3465
all 3466
+ 893 1
s 827
* 3469 5
s 3470
= 3468 3471
imp 3472 89
all 3473
imp 3474 89
* 1 3471
+ 3476 621
= 17 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3475 3482
imp 3483 89
imp 3484 89
imp 3467 3485
imp 3486 89
imp 3487 89
imp 265 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
+ 1581 1
= 3497 51
imp 3498 89
all 3499
imp 3500 89
imp 3501 942
v n16
* 5 3503
s 3504
+ 3505 1
= 3506 291
imp 3507 89
all 3508
imp 3509 89
+ 296 3504
= 142 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3510 3516
imp 3517 89
imp 284 3518
imp 1313 3519
all 3520
all 3521
imp 3522 1482
imp 3523 89
imp 3524 89
imp 265 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 1658
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
= 250 1581
imp 3539 89
all 3540
imp 3541 89
* 1581 1
= 3543 5
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 1623 3548
imp 3542 3549
imp 3550 89
imp 3538 3551
imp 3552 89
imp 3553 89
imp 2345 3554
imp 3555 89
imp 3556 89
imp 3502 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3501 940
= 827 0
imp 3564 940
imp 947 3519
all 3566
all 3567
imp 3568 982
imp 3569 89
imp 3570 89
imp 265 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
= 64 1366
imp 3580 89
imp 3579 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3564 89
imp 3587 3548
imp 3542 3588
imp 3589 89
imp 3586 3590
imp 3591 89
imp 3592 89
imp 3565 3593
imp 3594 89
imp 3595 89
imp 3563 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
= 5 1624
imp 3601 3602
imp 3562 3603
imp 3496 3604
all 3605
= 184 2289
imp 3607 89
all 3608
imp 3609 89
imp 3610 3051
all 3611
all 3612
s 1366
* 3614 5
s 3615
= 2674 3616
imp 3617 89
all 3618
imp 3619 89
* 1 3616
+ 3621 285
= 17 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
imp 3629 89
imp 3613 3630
imp 3631 89
imp 3632 89
imp 265 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
+ 2289 1
= 3642 51
imp 3643 89
all 3644
imp 3645 89
imp 3646 942
v n17
* 5 3648
s 3649
+ 3650 1
= 3651 291
imp 3652 89
all 3653
imp 3654 89
+ 296 3649
= 142 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3655 3661
imp 3662 89
imp 284 3663
imp 1313 3664
all 3665
all 3666
imp 3667 1482
imp 3668 89
imp 3669 89
imp 265 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 1082
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
= 250 2289
imp 3684 89
all 3685
imp 3686 89
* 2289 1
= 3688 5
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 1092 3693
imp 3687 3694
imp 3695 89
imp 3683 3696
imp 3697 89
imp 3698 89
imp 1466 3699
imp 3700 89
imp 3701 89
imp 3647 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3646 940
= 1366 0
imp 3709 940
imp 947 3664
all 3711
all 3712
imp 3713 982
imp 3714 89
imp 3715 89
imp 265 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
= 64 1581
imp 3725 89
imp 3724 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3709 89
imp 3732 3693
imp 3687 3733
imp 3734 89
imp 3731 3735
imp 3736 89
imp 3737 89
imp 3710 3738
imp 3739 89
imp 3740 89
imp 3708 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
= 5 2327
imp 3746 3747
imp 3707 3748
imp 3641 3749
all 3750
all 3751
imp 3402 2687
imp 3753 89
imp 3754 89
imp 265 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
+ 2924 1
= 3764 51
imp 3765 89
all 3766
imp 3767 89
imp 3768 942
v n18
* 5 3770
s 3771
+ 3772 1
= 3773 291
imp 3774 89
all 3775
imp 3776 89
+ 296 3771
= 142 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3777 3783
imp 3784 89
imp 284 3785
imp 1313 3786
all 3787
all 3788
imp 3789 1482
imp 3790 89
imp 3791 89
imp 265 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 1082
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
= 250 2924
imp 3806 89
all 3807
imp 3808 89
* 2924 1
= 3810 5
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 1092 3815
imp 3809 3816
imp 3817 89
imp 3805 3818
imp 3819 89
imp 3820 89
imp 1466 3821
imp 3822 89
imp 3823 89
imp 3769 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3768 940
= 1581 0
imp 3831 940
imp 947 3786
all 3833
all 3834
imp 3835 982
imp 3836 89
imp 3837 89
imp 265 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
= 64 2289
imp 3847 89
imp 3846 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3831 89
imp 3854 3815
imp 3809 3855
imp 3856 89
imp 3853 3857
imp 3858 89
imp 3859 89
imp 3832 3860
imp 3861 89
imp 3862 89
imp 3830 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 2735
imp 3829 3869
imp 3763 3870
all 3871
all 3872
all 3873
imp 3136 3874
= 59 1581
imp 3876 89
all 3877
imp 3878 89
= 1 1366
imp 1036 3880
imp 3879 3881
all 3882
imp 3883 89
imp 3182 3884
imp 3885 89
+ 3035 1
= 3887 51
imp 3888 89
all 3889
imp 3890 89
imp 3891 942
v n19
* 5 3893
s 3894
+ 3895 1
= 3896 291
imp 3897 89
all 3898
imp 3899 89
+ 296 3894
= 142 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3900 3906
imp 3907 89
imp 284 3908
imp 1313 3909
all 3910
all 3911
imp 3912 1482
imp 3913 89
imp 3914 89
imp 265 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 1082
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
= 250 3035
imp 3929 89
all 3930
imp 3931 89
* 3035 1
= 3933 5
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 1092 3938
imp 3932 3939
imp 3940 89
imp 3928 3941
imp 3942 89
imp 3943 89
imp 1466 3944
imp 3945 89
imp 3946 89
imp 3892 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3891 940
imp 947 3909
all 3954
all 3955
imp 3956 982
imp 3957 89
imp 3958 89
imp 265 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 2487
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 2281 3938
imp 3932 3973
imp 3974 89
imp 3972 3975
imp 3976 89
imp 3977 89
imp 2718 3978
imp 3979 89
imp 3980 89
imp 3953 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 2735
imp 3952 3987
imp 2698 3988
all 3989
all 3990
all 3991
imp 3886 3992
all 3993
spec 2744 628 2822
spec 3994 621 3995
spec 3875 142 3996
mp 3026 3997 2822
spec 3752 5 3998
spec 3606 1 3999
spec 3460 127 4000
mp 2872 4001 2822
imp 940 942
= 64 17
imp 4004 89
imp 3413 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 2462 3188
imp 3182 4011
imp 4012 89
imp 4010 4013
imp 4014 89
imp 4015 89
imp 4003 4016
imp 4017 89
imp 4018 89
imp 3399 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 2883 3328
imp 4025 89
imp 4026 89
imp 265 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
= 127 1
imp 4035 4036
imp 3496 4037
= 323 3616
imp 4039 89
all 4040
imp 4041 89
+ 3621 142
= 17 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4042 4048
imp 4049 89
imp 4050 89
imp 3613 4051
imp 4052 89
imp 4053 89
imp 265 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
= 769 3471
imp 4063 89
all 4064
imp 4065 89
+ 3476 127
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4066 4072
imp 4073 89
imp 4074 89
imp 3467 4075
imp 4076 89
imp 4077 89
imp 265 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 119
imp 4062 4087
all 4088
spec 4089 17 2822
spec 4038 5 4090
mp 3398 4091 2822
mp 2872 4092 2822
subst 4024 17 5 4093 2822
mp 3374 4002 4094
imp 3026 3355
imp 3099 1049
imp 4097 89
imp 4096 4098
imp 4099 89
imp 3136 3456
imp 4101 3206
imp 4102 89
imp 4103 3456
imp 3136 4104
imp 1080 3581
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 3587 1097
imp 1091 4111
imp 4112 89
imp 4110 4113
imp 4114 89
imp 4115 89
imp 3565 4116
imp 4117 89
imp 4118 89
imp 1048 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 1043 4124
imp 4125 1115
imp 4126 89
imp 4127 4124
imp 1043 4128
all 4129
spec 2749 621 2822
spec 4130 628 4131
spec 4105 127 4132
mp 3026 4133 2822
mp 4100 4134 2822
mp 3355 4095 4135
= 1 5
imp 3202 2834
imp 3496 4138
imp 3579 995
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 1005 3548
imp 3542 4145
imp 4146 89
imp 4144 4147
imp 4148 89
imp 4149 89
imp 943 4150
imp 4151 89
imp 4152 89
imp 3563 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 2273
imp 4062 4159
all 4160
imp 3162 1231
imp 4162 89
imp 4163 89
imp 265 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 3724 995
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 1005 3693
imp 3687 4178
imp 4179 89
imp 4177 4180
imp 4181 89
imp 4182 89
imp 943 4183
imp 4184 89
imp 4185 89
imp 3708 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 1037
imp 4172 4192
all 4193
all 4194
imp 3076 4195
spec 1778 628 2822
spec 4196 285 4197
mp 2965 2822 2822
intro 4199
intro 4200
mp 3025 2822 4201
intro 4202
dne 4203
mp 2965 4198 4204
spec 4161 17 4205
spec 4139 1 4206
mp 3398 4207 2822
mp 3282 4208 2822
refl 1
law 4210
subst 4137 1 285 4209 4211
subst 3310 1 2060 4136 4212
mp 3309 2822 4213
intro 4214
gen 4215
mp 3284 3308 4216
intro 4217
dne 4218
mp 3263 2822 4219
intro 4220
gen 4221
mp 3242 3261 4222
intro 4223
dne 4224
mp 3262 2822 4225
intro 4226
gen 4227
mp 3242 3261 4228
intro 4229
dne 4230
intro 4231
gen 4232
intro 4233
intro 4234
gen 4235
gen 4236
gen 4237
gen 4238
mp 2794 3240 4239
intro 4240
mp 1112 2822 2822
intro 4242
intro 4243
mp 1116 2822 4244
intro 4245
dne 4246
mp 1043 4247 2822
intro 4248
intro 4249
gen 4250
gen 4251
gen 4252
mp 2750 4241 4253
intro 4254
= 3468 1414
imp 4256 89
all 4257
imp 4258 89
+ 1419 621
= 17 4260
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 4259 4265
imp 4266 89
imp 4267 89
imp 1411 4268
imp 4269 89
imp 4270 89
imp 265 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 2954 1658
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 1623 2972
imp 2965 4285
imp 4286 89
imp 4284 4287
imp 4288 89
imp 4289 89
imp 1642 4290
imp 4291 89
imp 4292 89
imp 2921 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
= 1 1966
imp 4298 4299
imp 4279 4300
imp 2880 1597
all 4302
all 4303
imp 4304 2900
imp 4305 89
imp 4306 89
imp 265 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
* 285 17
= 1 4316
imp 3374 4317
imp 4315 4318
all 4319
imp 2510 1231
imp 4321 89
imp 4322 89
imp 265 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 3303 2663
imp 4331 4332
all 4333
all 4334
imp 2943 1231
imp 4336 89
imp 4337 89
imp 265 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4158 2663
imp 4346 4347
all 4348
all 4349
all 4350
imp 2986 4351
imp 2279 4352
imp 4191 2663
imp 2643 4354
all 4355
all 4356
all 4357
imp 3374 4358
imp 3026 4359
all 4360
spec 2672 285 2822
spec 4361 142 4362
spec 4353 1 4363
mp 2840 4364 2822
mp 2734 4365 2822
spec 4335 127 4366
spec 4320 17 4367
spec 4301 5 4368
mp 2698 4369 2822
mp 2717 4370 2822
intro 4371
intro 4372
intro 4373
gen 4374
gen 4375
gen 4376
intro 4377
gen 4378
gen 4379
gen 4380
mp 2745 4255 4381
intro 4382
imp 2554 963
all 4384
all 4385
= 323 2560
imp 4387 89
all 4388
imp 4389 89
+ 2565 142
= 17 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 4390 4396
imp 4397 89
imp 4398 89
imp 4386 4399
imp 4400 89
imp 4401 89
imp 265 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
= 1 270
imp 2662 4411
imp 4410 4412
all 4413
all 4414
imp 2667 4415
all 4416
imp 269 1066
all 4418
all 4419
= 323 252
imp 4421 89
all 4422
imp 4423 89
+ 257 142
= 17 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4424 4430
imp 4431 89
imp 4432 89
imp 4420 4433
imp 4434 89
imp 4435 89
imp 265 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 1656 995
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 1005 1668
imp 1622 4450
imp 4451 89
imp 4449 4452
imp 4453 89
imp 4454 89
imp 943 4455
imp 4456 89
imp 4457 89
imp 1641 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
* 0 17
= 1 4464
imp 4463 4465
imp 4444 4466
all 4467
all 4468
ind 2667
* 0 127
= 1 4471
spec 49 17 2822
refl 4464
law 4474
subst 4472 4464 0 4473 4475
imp 1656 1796
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 1802 1668
imp 1622 4482
imp 4483 89
imp 4481 4484
imp 4485 89
imp 4486 89
imp 1794 4487
imp 4488 89
imp 4489 89
imp 1641 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 2521 1796
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 1802 2369
imp 2268 4501
imp 4502 89
imp 4500 4503
imp 4504 89
imp 4505 89
imp 1794 4506
imp 4507 89
imp 4508 89
imp 2507 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 206
spec 1818 142 2822
spec 4515 1 4516
imp 2359 4005
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 2462 2369
imp 2268 4523
imp 4524 89
imp 4522 4525
imp 4526 89
imp 4527 89
imp 4003 4528
imp 4529 89
imp 4530 89
imp 2344 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 269 963
all 4537
all 4538
imp 4539 1168
imp 4540 89
imp 4541 89
imp 265 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 1035
spec 1181 127 2822
spec 4551 5 4552
mp 4444 4553 2822
subst 4536 5 51 4554 2822
mp 4495 4517 4555
subst 119 0 4464 4476 4556
intro 4557
intro 4558
gen 4559
gen 4560
mp 4469 4470 4561
= 5 536
imp 3374 89
all 4564
spec 3306 1 3307
* 322 285
= 17 4567
+ 1 285
+ 5 621
= 4570 1
* 142 285
+ 4572 285
* 667 621
= 1 4574
= 4574 1
+ 51 142
* 4577 285
+ 51 285
* 4579 621
= 4580 1
+ 285 4572
+ 1 621
= 1573 4583
spec 15 285 2822
spec 4584 4572 4585
* 51 285
+ 4587 4572
* 51 621
* 285 621
+ 4589 4590
+ 1 4590
= 4591 4592
spec 56 285 2822
refl 4588
law 4595
subst 4593 4587 285 4594 4596
* 4579 1
+ 55 1399
= 4598 4599
+ 51 5
* 4601 1
+ 55 59
= 4602 4603
all 4604
spec 80 51 2822
spec 4605 142 4606
spec 4600 285 4607
subst 4581 4588 4582 4597 4608
subst 4581 4582 4573 4586 4609
* 1 621
= 4574 4611
= 667 1
+ 142 51
= 1460 4569
spec 15 142 2822
spec 4615 51 4616
+ 285 51
= 1 4618
= 4618 1
+ 142 0
s 4621
+ 285 0
s 4623
= 4624 208
add0 142
law 4626
refl 4622
law 4628
subst 4625 4621 142 4627 4629
addS 142 0
law 4631
subst 4620 4622 322 4630 4632
refl 4614
law 4634
subst 4619 4614 322 4633 4635
subst 4613 4614 4577 4617 4636
refl 4567
law 4638
subst 4612 322 4577 4637 4639
subst 4576 4578 4573 4610 4640
subst 4575 4567 4573 4641 4639
= 4570 4583
imp 3173 1082
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 3421
imp 4649 89
imp 4650 89
imp 1050 4651
imp 4652 89
imp 4653 89
imp 3142 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
= 1 4590
imp 4659 4660
imp 3398 4661
= 323 3471
imp 4663 89
all 4664
imp 4665 89
+ 3476 142
= 17 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4666 4672
imp 4673 89
imp 4674 89
imp 3467 4675
imp 4676 89
imp 4677 89
imp 265 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
* 621 628
= 1 4687
imp 4158 4688
imp 4686 4689
all 4690
spec 4691 5 2822
spec 4662 1 4692
mp 2872 4693 2822
mp 3374 4694 2822
refl 4569
law 4696
subst 4643 1 4572 4695 4697
subst 4571 4573 4567 4642 4698
imp 3031 2922
imp 3033 2922
= 769 3616
imp 4702 89
all 4703
imp 4704 89
+ 3621 127
= 17 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4705 4711
imp 4712 89
imp 4713 89
imp 3613 4714
imp 4715 89
imp 4716 89
imp 265 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 3067
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 3086
imp 4731 89
imp 4732 89
imp 4701 4733
imp 4734 89
imp 4735 89
imp 4700 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 3031 1049
* 17 628
= 4743 0
imp 4744 1049
imp 1408 3051
all 4746
all 4747
imp 4748 1428
imp 4749 89
imp 4750 89
imp 265 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
* 127 794
= 64 4760
imp 4761 89
imp 4759 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4744 89
imp 4768 3083
imp 3076 4769
imp 4770 89
imp 4767 4771
imp 4772 89
imp 4773 89
imp 4745 4774
imp 4775 89
imp 4776 89
imp 4742 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 3141 1579
= 4760 0
imp 4784 1579
imp 2880 3159
all 4786
all 4787
imp 4788 3328
imp 4789 89
imp 4790 89
imp 265 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
* 142 827
= 64 4800
imp 4801 89
imp 4799 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4784 89
imp 4808 3188
imp 3182 4809
imp 4810 89
imp 4807 4811
imp 4812 89
imp 4813 89
imp 4785 4814
imp 4815 89
imp 4816 89
imp 4783 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
= 127 8
imp 3456 4823
imp 3432 4824
imp 4822 4825
imp 3501 2280
= 4800 0
imp 4828 2280
imp 3464 3519
all 4830
all 4831
imp 4832 4075
imp 4833 89
imp 4834 89
imp 265 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
* 285 1366
= 64 4844
imp 4845 89
imp 4843 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4828 89
imp 4852 3548
imp 3542 4853
imp 4854 89
imp 4851 4855
imp 4856 89
imp 4857 89
imp 4829 4858
imp 4859 89
imp 4860 89
imp 4827 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
= 142 8
imp 3601 4867
imp 3562 4868
imp 4866 4869
all 4870
imp 3646 1049
= 4844 0
imp 4873 1049
imp 1408 3664
all 4875
all 4876
imp 4877 1428
imp 4878 89
imp 4879 89
imp 265 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
* 621 1581
= 64 4889
imp 4890 89
imp 4888 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4873 89
imp 4897 3693
imp 3687 4898
imp 4899 89
imp 4896 4900
imp 4901 89
imp 4902 89
imp 4874 4903
imp 4904 89
imp 4905 89
imp 4872 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 3678 2487
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 2281 3693
imp 3687 4917
imp 4918 89
imp 4916 4919
imp 4920 89
imp 4921 89
imp 2485 4922
imp 4923 89
imp 4924 89
imp 3647 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 3746 2538
imp 4930 4931
imp 4911 4932
all 4933
all 4934
imp 3768 1049
* 621 142
= 4937 0
imp 4938 1049
imp 1408 3786
all 4940
all 4941
imp 4942 1428
imp 4943 89
imp 4944 89
imp 265 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
* 628 285
= 64 4954
imp 4955 89
imp 4953 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4938 89
imp 4962 3815
imp 3809 4963
imp 4964 89
imp 4961 4965
imp 4966 89
imp 4967 89
imp 4939 4968
imp 4969 89
imp 4970 89
imp 4936 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 2922 942
imp 3800 2956
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 2966 3815
imp 3809 4983
imp 4984 89
imp 4982 4985
imp 4986 89
imp 4987 89
imp 4977 4988
imp 4989 89
imp 4990 89
imp 3769 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 3846 1658
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 1623 3815
imp 3809 5002
imp 5003 89
imp 5001 5004
imp 5005 89
imp 5006 89
imp 1642 5007
imp 5008 89
imp 5009 89
imp 3830 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 2538
imp 4996 5016
imp 4976 5017
all 5018
all 5019
all 5020
imp 207 5021
imp 1005 5022
imp 3136 5023
imp 3891 1049
imp 1408 3909
all 5026
all 5027
imp 5028 1428
imp 5029 89
imp 5030 89
imp 265 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 5039 2465
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 2433 3938
imp 3932 5045
imp 5046 89
imp 5044 5047
imp 5048 89
imp 5049 89
imp 2463 5050
imp 5051 89
imp 5052 89
imp 5025 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 3923 2487
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 3975
imp 5064 89
imp 5065 89
imp 2485 5066
imp 5067 89
imp 5068 89
imp 3892 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 3967 1658
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 1623 3938
imp 3932 5080
imp 5081 89
imp 5079 5082
imp 5083 89
imp 5084 89
imp 1642 5085
imp 5086 89
imp 5087 89
imp 3953 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 2538
imp 5074 5094
imp 5058 5095
all 5096
all 5097
all 5098
imp 207 5099
imp 2462 5100
imp 3886 5101
all 5102
spec 2549 628 2822
spec 5103 5 5104
spec 5024 621 5105
mp 3026 5106 2822
= 0 5
= 0 1
imp 5109 89
imp 361 5110
spec 204 0 2822
spec 5111 5 5112
imp 4035 361
imp 787 2940
all 5115
all 5116
imp 5117 881
imp 5118 89
imp 5119 89
imp 265 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 361
all 5129
= 328 628
imp 5131 89
all 5132
imp 5133 89
spec 1702 621 2822
= 0 621
imp 5136 89
= 2 628
imp 5138 89
all 5139
imp 5140 89
imp 5110 361
imp 112 5142
spec 225 0 2822
spec 5143 621 5144
spec 112 621 2822
mp 5141 5145 5146
refl 0
law 5148
subst 206 0 621 2822 5149
mp 2922 2822 5150
intro 5151
mp 5137 5147 5152
mp 5134 5135 5153
spec 5130 142 5154
spec 5114 5 5155
mp 2872 5156 2822
mp 332 5113 5157
refl 5
law 5159
subst 1037 5 0 2822 5160
mp 5108 5158 5161
intro 5162
mp 2462 5107 5163
mp 2966 5164 2822
spec 4935 17 5165
spec 4871 1 5166
spec 4826 285 5167
imp 940 1579
imp 4799 4005
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 4013
imp 5175 89
imp 5176 89
imp 5169 5177
imp 5178 89
imp 5179 89
imp 4783 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
= 184 3469
imp 5186 89
all 5187
imp 5188 89
imp 5189 1597
all 5190
all 5191
s 1412
* 5193 5
s 5194
= 3468 5195
imp 5196 89
all 5197
imp 5198 89
* 1 5195
+ 5200 621
= 17 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5199 5206
imp 5207 89
imp 5208 89
imp 5192 5209
imp 5210 89
imp 5211 89
imp 265 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
= 184 3614
imp 5221 89
all 5222
imp 5223 89
imp 5224 2305
all 5225
all 5226
s 2884
* 5228 5
s 5229
= 769 5230
imp 5231 89
all 5232
imp 5233 89
* 1 5230
+ 5235 127
= 17 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5234 5241
imp 5242 89
imp 5243 89
imp 5227 5244
imp 5245 89
imp 5246 89
imp 265 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
= 1 4743
imp 5255 5256
imp 3398 5257
s 1581
= 184 5259
imp 5260 89
all 5261
imp 5262 89
imp 5263 2940
all 5264
all 5265
s 3469
* 5267 5
s 5268
= 769 5269
imp 5270 89
all 5271
imp 5272 89
* 1 5269
+ 5274 127
= 17 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 5273 5280
imp 5281 89
imp 5282 89
imp 5266 5283
imp 5284 89
imp 5285 89
imp 265 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
= 1 1051
imp 5294 5295
imp 4686 5296
all 5297
imp 3054 1231
imp 5299 89
imp 5300 89
imp 265 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 2554 3051
all 5310
all 5311
imp 5312 2574
imp 5313 89
imp 5314 89
imp 265 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
= 1 948
imp 5323 5324
imp 5309 5325
all 5326
all 5327
spec 2592 621 2822
spec 5328 142 5329
spec 5298 5 5330
spec 5258 127 5331
mp 2872 5332 2822
mp 5220 5333 2822
subst 5185 127 1137 5334 2822
mp 4782 5168 5335
mp 3374 5336 2822
mp 4741 5337 2822
subst 4036 4569 4567 4699 5338
mp 4568 2822 5339
intro 5340
gen 5341
mp 4565 4566 5342
intro 5343
dne 5344
mp 4563 2822 5345
intro 5346
gen 5347
mp 3242 3261 5348
intro 5349
dne 5350
mp 4411 2822 5351
intro 5352
* 183 0
* 412 0
= 5355 417
imp 2286 1579
imp 1543 1579
imp 4035 1546
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 1552 2369
imp 2268 5364
imp 5365 89
imp 5363 5366
imp 5367 89
imp 5368 89
imp 5358 5369
imp 5370 89
imp 5371 89
imp 5357 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 2954 1546
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 1552 2972
imp 2965 5383
imp 5384 89
imp 5382 5385
imp 5386 89
imp 5387 89
imp 1544 5388
imp 5389 89
imp 5390 89
imp 2921 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 206
spec 2598 285 2822
spec 5397 127 5398
imp 2920 2280
imp 940 2280
imp 4086 4005
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 2462 2972
imp 2965 5407
imp 5408 89
imp 5406 5409
imp 5410 89
imp 5411 89
imp 5401 5412
imp 5413 89
imp 5414 89
imp 5400 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
subst 5420 142 0 2822 2822
mp 5377 5399 5421
refl 127
law 5423
subst 2751 127 0 5422 5424
refl 5354
law 5426
subst 5356 0 127 5425 5427
= 1 5355
= 5355 1
+ 51 17
* 5431 0
mul0 5431
law 5433
* 1 0
= 5355 5435
= 412 1
+ 17 51
+ 1 127
= 128 5439
spec 15 17 2822
spec 5440 51 5441
+ 127 51
= 1 5443
= 5443 1
+ 17 0
s 5446
+ 127 0
s 5448
= 5449 208
add0 17
law 5451
refl 5447
law 5453
subst 5450 5446 17 5452 5454
addS 17 0
law 5456
subst 5445 5447 183 5455 5457
refl 5438
law 5459
subst 5444 5438 183 5458 5460
subst 5437 5438 5431 5442 5461
subst 5436 183 5431 5462 5427
subst 5430 5432 0 5434 5463
subst 5429 5354 0 5464 5427
subst 5109 5354 270 5428 5465
imp 2521 1546
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 5366
imp 5472 89
imp 5473 89
imp 1544 5474
imp 5475 89
imp 5476 89
imp 2507 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
spec 5397 1 5398
imp 2920 942
imp 3000 1482
imp 5485 89
imp 5486 89
imp 265 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 4005
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 5409
imp 5501 89
imp 5502 89
imp 4003 5503
imp 5504 89
imp 5505 89
imp 5484 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 2554 2615
all 5512
all 5513
imp 5514 4399
imp 5515 89
imp 5516 89
imp 265 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
= 184 2884
imp 5526 89
all 5527
imp 5528 89
imp 5529 2615
all 5530
all 5531
s 893
* 5533 5
s 5534
= 769 5535
imp 5536 89
all 5537
imp 5538 89
* 1 5535
+ 5540 127
= 17 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5539 5546
imp 5547 89
imp 5548 89
imp 5532 5549
imp 5550 89
imp 5551 89
imp 265 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 206
spec 2631 17 2822
spec 5561 5 5562
imp 5529 305
all 5564
all 5565
= 2674 5535
imp 5567 89
all 5568
imp 5569 89
+ 5540 285
= 17 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5570 5576
imp 5577 89
imp 5578 89
imp 5566 5579
imp 5580 89
imp 5581 89
imp 265 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
subst 5590 142 0 2822 2822
mp 5525 5563 5591
subst 5511 5 0 5592 2822
mp 5482 5483 5593
subst 119 0 270 5466 5594
mp 4411 2822 5595
intro 5596
mp 1623 5353 5597
intro 5598
dne 5599
intro 5600
intro 5601
gen 5602
gen 5603
intro 5604
gen 5605
mp 4417 4562 5606
intro 5607
intro 5608
gen 5609
gen 5610
gen 5611
mp 2673 4383 5612
intro 5613
imp 947 2615
all 5615
all 5616
imp 5617 982
imp 5618 89
imp 5619 89
imp 265 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
= 5 5435
imp 5629 89
imp 5628 5630
imp 5631 89
imp 5632 89
all 5633
imp 5514 2574
imp 5635 89
imp 5636 89
imp 265 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 1313 2615
all 5646
all 5647
imp 5648 1482
imp 5649 89
imp 5650 89
imp 265 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5659 5630
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5645 5664
imp 5634 89
imp 2629 5666
all 5667
spec 1217 0 2822
spec 5668 5 5669
spec 5665 1 5670
mp 2629 5671 2822
mul0 1
law 5673
subst 2075 5435 0 5674 2822
intro 5675
mp 5629 2822 2822
intro 5677
intro 5678
mp 5631 2822 5679
intro 5680
dne 5681
mp 5629 5676 5682
intro 5683
mp 5628 2822 2822
intro 5685
intro 5686
mp 5631 2822 5687
intro 5688
dne 5689
mp 5628 5684 5690
intro 5691
mp 5632 5692 2822
mp 940 2822 5693
intro 5694
gen 5695
mp 5634 5672 5696
intro 5697
dne 5698
intro 5699
gen 5700
gen 5701
mp 2632 5614 5702
intro 5703
imp 939 942
imp 1543 942
imp 1316 1482
imp 5707 89
imp 5708 89
imp 265 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 1546
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 1552 1011
imp 1004 5723
imp 5724 89
imp 5722 5725
imp 5726 89
imp 5727 89
imp 5706 5728
imp 5729 89
imp 5730 89
imp 5705 5731
imp 5732 89
imp 5733 942
imp 1396 1546
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 1552 1404
imp 1365 5740
imp 5741 89
imp 5739 5742
imp 5743 89
imp 5744 89
imp 1544 5745
imp 5746 89
imp 5747 89
imp 1753 5748
imp 5749 89
imp 5750 940
all 5751
spec 1566 17 2822
spec 5752 5 5753
spec 5734 1 5754
mp 1563 5755 2822
mp 940 2822 5756
intro 5757
gen 5758
mp 2595 2822 5759
intro 5760
dne 5761
intro 5762
gen 5763
gen 5764
mp 2599 5704 5765
intro 5766
* 142 621
s 5768
+ 5769 1
= 5770 2560
imp 5771 89
all 5772
imp 5773 89
+ 2565 5768
= 17 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5774 5780
imp 5781 89
imp 5782 89
imp 2557 5783
imp 5784 89
imp 5785 89
imp 265 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5529 963
all 5795
all 5796
= 323 5535
imp 5798 89
all 5799
imp 5800 89
+ 5540 142
= 17 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5801 5807
imp 5808 89
imp 5809 89
imp 5797 5810
imp 5811 89
imp 5812 89
imp 265 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5797 5549
imp 5822 89
imp 5823 89
imp 265 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 119
imp 5821 5833
imp 5189 1382
all 5835
all 5836
= 323 5195
imp 5838 89
all 5839
imp 5840 89
+ 5200 142
= 17 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 5841 5847
imp 5848 89
imp 5849 89
imp 5837 5850
imp 5851 89
imp 5852 89
imp 265 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
= 769 5195
imp 5862 89
all 5863
imp 5864 89
+ 5200 127
= 17 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5865 5871
imp 5872 89
imp 5873 89
imp 5837 5874
imp 5875 89
imp 5876 89
imp 265 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 119
imp 5861 5886
all 5887
imp 1645 1231
imp 5889 89
imp 5890 89
imp 265 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 2912
all 5900
all 5901
spec 1247 127 2822
spec 5902 183 5903
spec 5888 1 5904
spec 5834 2586 5905
mp 2585 5906 2822
* 127 628
s 5908
+ 5909 1
= 5910 5535
imp 5911 89
all 5912
imp 5913 89
+ 5540 5908
= 17 5915
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5914 5920
imp 5921 89
imp 5922 89
imp 5797 5923
imp 5924 89
imp 5925 89
imp 265 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5717 5934
imp 787 1382
all 5936
all 5937
imp 5938 881
imp 5939 89
imp 5940 89
imp 265 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 897 1382
all 5950
all 5951
s 4760
+ 5953 1
= 5954 906
imp 5955 89
all 5956
imp 5957 89
+ 911 4760
= 17 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 5958 5964
imp 5965 89
imp 5966 89
imp 5952 5967
imp 5968 89
imp 5969 89
imp 265 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5949 5978
all 5979
spec 934 127 2822
spec 5980 17 5981
spec 5935 5 5982
mp 1242 5983 2822
mp 5794 5907 5984
intro 5985
intro 5986
gen 5987
gen 5988
gen 5989
gen 5990
mp 2593 5767 5991
intro 5992
= 127 18
imp 5495 2487
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 2281 2972
imp 2965 6000
imp 6001 89
imp 5999 6002
imp 6003 89
imp 6004 89
imp 2485 6005
imp 6006 89
imp 6007 89
imp 5484 6008
imp 6009 89
imp 6010 89
all 6011
= 142 2381
imp 3031 2280
* 628 621
= 6015 0
imp 6016 2280
imp 3464 3051
all 6018
all 6019
imp 6020 4075
imp 6021 89
imp 6022 89
imp 265 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
* 794 628
= 64 6032
imp 6033 89
imp 6031 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6016 89
imp 6040 3083
imp 3076 6041
imp 6042 89
imp 6039 6043
imp 6044 89
imp 6045 89
imp 6017 6046
imp 6047 89
imp 6048 89
imp 6014 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
= 6032 0
imp 6055 940
* 827 794
= 64 6057
imp 6058 89
imp 3173 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6055 89
imp 6065 3188
imp 3182 6066
imp 6067 89
imp 6064 6068
imp 6069 89
imp 6070 89
imp 6056 6071
imp 6072 89
imp 6073 89
imp 3142 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
+ 142 127
= 1 6080
imp 6079 6081
imp 2920 2382
= 2425 0
imp 6084 2382
imp 2391 2940
all 6086
all 6087
imp 6088 2412
imp 6089 89
imp 6090 89
imp 265 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
= 2424 6015
imp 6100 89
imp 6099 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6084 89
= 2967 69
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6107 6112
imp 2965 6113
imp 6114 89
imp 6106 6115
imp 6116 89
imp 6117 89
imp 6085 6118
imp 6119 89
imp 6120 89
imp 6083 6121
imp 6122 89
= 6080 0
imp 3031 6124
imp 6016 6124
+ 1366 827
= 184 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 3051
all 6132
all 6133
+ 794 628
s 6135
* 6136 5
s 6137
= 769 6138
imp 6139 89
all 6140
imp 6141 89
* 1 6138
+ 6143 127
= 17 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6142 6149
imp 6150 89
imp 6151 89
imp 6134 6152
imp 6153 89
imp 6154 89
imp 265 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 6034
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 6043
imp 6169 89
imp 6170 89
imp 6126 6171
imp 6172 89
imp 6173 89
imp 6125 6174
imp 6175 89
= 6057 0
imp 6177 940
* 1366 827
= 64 6179
imp 6180 89
imp 3579 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6177 89
imp 6187 3548
imp 3542 6188
imp 6189 89
imp 6186 6190
imp 6191 89
imp 6192 89
imp 6178 6193
imp 6194 89
imp 6195 89
imp 3563 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
+ 285 142
= 1 6202
imp 6201 6203
all 6204
imp 6176 6205
= 6179 0
imp 6207 940
* 1581 1366
= 64 6209
imp 6210 89
imp 3724 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6207 89
imp 6217 3693
imp 3687 6218
imp 6219 89
imp 6216 6220
imp 6221 89
imp 6222 89
imp 6208 6223
imp 6224 89
imp 6225 89
imp 3708 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 1037
all 6232
imp 6076 6233
all 6234
imp 5015 1037
all 6236
imp 4155 6237
all 6238
all 6239
spec 1697 628 2822
spec 6240 2425 6241
spec 6235 2381 6242
spec 6206 59 6243
imp 2920 1049
imp 2922 1049
imp 1408 2940
all 6247
all 6248
imp 6249 1428
imp 6250 89
imp 6251 89
imp 265 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
= 1494 628
imp 6261 89
imp 6260 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
= 2967 17
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 2966 6272
imp 2965 6273
imp 6274 89
imp 6267 6275
imp 6276 89
imp 6277 89
imp 6246 6278
imp 6279 89
imp 6280 89
imp 6245 6281
imp 6282 89
= 1207 794
imp 6284 89
imp 3339 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
= 3078 127
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 3077 6295
imp 3076 6296
imp 6297 89
imp 6290 6298
imp 6299 89
imp 6300 89
imp 3312 6301
imp 6302 89
imp 6303 89
imp 3311 6304
imp 6305 89
imp 4759 2956
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 2966 3083
imp 3076 6312
imp 6313 89
imp 6311 6314
imp 6315 89
imp 6316 89
imp 6246 6317
imp 6318 89
imp 6319 89
imp 4742 6320
imp 6321 89
* 1 163
= 6323 6032
imp 6324 89
imp 6163 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
= 3078 163
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6040 6335
imp 3076 6336
imp 6337 89
imp 6330 6338
imp 6339 89
imp 6340 89
imp 6126 6341
imp 6342 89
imp 6343 89
imp 6125 6344
imp 6345 89
imp 6322 6346
imp 6306 6347
imp 2966 6348
imp 3077 6349
imp 3136 6350
imp 3141 2280
imp 3433 2280
imp 3464 3159
all 6354
all 6355
imp 6356 4075
imp 6357 89
imp 6358 89
imp 265 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
= 1494 827
imp 6368 89
imp 6367 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
= 3183 17
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 3442 6379
imp 3182 6380
imp 6381 89
imp 6374 6382
imp 6383 89
imp 6384 89
imp 6353 6385
imp 6386 89
imp 6387 89
imp 6352 6388
imp 6389 89
imp 4799 3067
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 3077 3188
imp 3182 6396
imp 6397 89
imp 6395 6398
imp 6399 89
imp 6400 89
imp 3312 6401
imp 6402 89
imp 6403 89
imp 4783 6404
imp 6405 89
= 6202 0
imp 3141 6407
imp 6055 6407
+ 1581 1366
= 184 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 3159
all 6415
all 6416
s 2387
* 6418 5
s 6419
= 769 6420
imp 6421 89
all 6422
imp 6423 89
* 1 6420
+ 6425 127
= 17 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 6424 6431
imp 6432 89
imp 6433 89
imp 6417 6434
imp 6435 89
imp 6436 89
imp 265 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
= 2424 6057
imp 6446 89
imp 6445 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
= 3183 69
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 6065 6457
imp 3182 6458
imp 6459 89
imp 6452 6460
imp 6461 89
imp 6462 89
imp 6409 6463
imp 6464 89
imp 6465 89
imp 6408 6466
imp 6467 89
imp 6406 6468
imp 6390 6469
imp 3077 6470
imp 3442 6471
imp 3886 6472
all 6473
= 59 2289
imp 6475 89
all 6476
imp 6477 89
= 1 1581
imp 1036 6479
imp 6478 6480
all 6481
imp 6482 89
imp 3542 6483
imp 6484 89
imp 3501 2922
imp 3564 2922
imp 3610 3519
all 6488
all 6489
imp 6490 4714
imp 6491 89
imp 6492 89
imp 265 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
= 1494 1366
imp 6502 89
imp 6501 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
= 3543 17
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 3587 6513
imp 3542 6514
imp 6515 89
imp 6508 6516
imp 6517 89
imp 6518 89
imp 6487 6519
imp 6520 89
imp 6521 89
imp 6486 6522
imp 6523 89
imp 3433 942
imp 3533 3436
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 3442 3548
imp 3542 6531
imp 6532 89
imp 6530 6533
imp 6534 89
imp 6535 89
imp 6525 6536
imp 6537 89
imp 6538 89
imp 3502 6539
imp 6540 89
+ 621 17
= 6542 0
imp 3501 6543
imp 6177 6543
+ 2289 794
= 184 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 3519
all 6551
all 6552
+ 1366 621
s 6554
* 6555 5
s 6556
= 769 6557
imp 6558 89
all 6559
imp 6560 89
* 1 6557
+ 6562 127
= 17 6563
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 6561 6568
imp 6569 89
imp 6570 89
imp 6553 6571
imp 6572 89
imp 6573 89
imp 265 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
= 2424 6179
imp 6583 89
imp 6582 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
= 3543 69
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6187 6594
imp 3542 6595
imp 6596 89
imp 6589 6597
imp 6598 89
imp 6599 89
imp 6545 6600
imp 6601 89
imp 6602 89
imp 6544 6603
imp 6604 89
imp 6541 6605
imp 6524 6606
imp 3442 6607
imp 3587 6608
imp 6485 6609
all 6610
all 6611
= 59 2924
imp 6613 89
all 6614
imp 6615 89
= 1 2289
imp 1036 6617
imp 6616 6618
all 6619
imp 6620 89
imp 3687 6621
imp 6622 89
imp 3709 1049
= 1494 1581
imp 6625 89
imp 4888 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
= 3688 17
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 3732 6636
imp 3687 6637
imp 6638 89
imp 6631 6639
imp 6640 89
imp 6641 89
imp 6624 6642
imp 6643 89
imp 6644 89
imp 4872 6645
imp 6646 89
imp 3564 942
imp 3678 3581
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 3587 3693
imp 3687 6654
imp 6655 89
imp 6653 6656
imp 6657 89
imp 6658 89
imp 6648 6659
imp 6660 89
imp 6661 89
imp 3647 6662
imp 6663 89
imp 3646 2382
imp 6207 2382
imp 2391 3664
all 6667
all 6668
imp 6669 2412
imp 6670 89
imp 6671 89
imp 265 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
= 2424 6209
imp 6681 89
imp 6680 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
= 3688 69
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6217 6692
imp 3687 6693
imp 6694 89
imp 6687 6695
imp 6696 89
imp 6697 89
imp 6666 6698
imp 6699 89
imp 6700 89
imp 6665 6701
imp 6702 89
imp 6664 6703
imp 6647 6704
imp 3587 6705
imp 3732 6706
imp 6623 6707
all 6708
all 6709
all 6710
= 59 3035
imp 6712 89
all 6713
imp 6714 89
= 1 2924
imp 1036 6716
imp 6715 6717
all 6718
imp 6719 89
imp 3809 6720
imp 6721 89
imp 3831 1049
= 1494 2289
imp 6724 89
imp 4953 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
= 3810 17
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 3854 6735
imp 3809 6736
imp 6737 89
imp 6730 6738
imp 6739 89
imp 6740 89
imp 6723 6741
imp 6742 89
imp 6743 89
imp 4936 6744
imp 6745 89
imp 3800 1658
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 5004
imp 6752 89
imp 6753 89
imp 2345 6754
imp 6755 89
imp 6756 89
imp 3769 6757
imp 6758 89
imp 3768 2382
* 1581 142
= 6761 0
imp 6762 2382
imp 2391 3786
all 6764
all 6765
imp 6766 2412
imp 6767 89
imp 6768 89
imp 265 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
* 2289 285
= 2424 6778
imp 6779 89
imp 6777 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6762 89
= 3810 69
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 6786 6791
imp 3809 6792
imp 6793 89
imp 6785 6794
imp 6795 89
imp 6796 89
imp 6763 6797
imp 6798 89
imp 6799 89
imp 6760 6800
imp 6801 89
imp 6759 6802
imp 6746 6803
imp 1623 6804
imp 3854 6805
imp 6722 6806
all 6807
all 6808
all 6809
all 6810
= 59 3143
imp 6812 89
all 6813
imp 6814 89
= 1 3035
imp 1036 6816
imp 6815 6817
all 6818
imp 6819 89
imp 3932 6820
imp 6821 89
imp 5039 2321
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
= 3933 17
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 2281 6832
imp 3932 6833
imp 6834 89
imp 6827 6835
imp 6836 89
imp 6837 89
imp 2288 6838
imp 6839 89
imp 6840 89
imp 5025 6841
imp 6842 89
imp 3923 1658
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 5082
imp 6849 89
imp 6850 89
imp 2345 6851
imp 6852 89
imp 6853 89
imp 3892 6854
imp 6855 89
imp 3891 2382
imp 2391 3909
all 6858
all 6859
imp 6860 2412
imp 6861 89
imp 6862 89
imp 265 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6871 2427
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
= 3933 69
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 2433 6881
imp 3932 6882
imp 6883 89
imp 6876 6884
imp 6885 89
imp 6886 89
imp 2386 6887
imp 6888 89
imp 6889 89
imp 6857 6890
imp 6891 89
imp 6856 6892
imp 6843 6893
imp 1623 6894
imp 2281 6895
imp 6822 6896
all 6897
all 6898
all 6899
all 6900
all 6901
spec 2460 628 2822
spec 6902 621 6903
spec 6811 285 6904
spec 6711 127 6905
spec 6612 17 6906
spec 6474 5 6907
spec 6351 1 6908
mp 3026 6909 2822
mp 2966 6910 2822
mp 2281 6911 2822
mp 6283 6912 2822
mp 6010 6913 2822
mp 6123 6244 6914
spec 6082 142 6915
mp 6054 6916 2822
mp 6013 2822 6917
intro 6918
gen 6919
mp 6012 2822 6920
intro 6921
dne 6922
mp 5994 2822 6923
intro 6924
gen 6925
mp 2505 2822 6926
intro 6927
dne 6928
intro 6929
intro 6930
intro 6931
gen 6932
gen 6933
gen 6934
intro 6935
intro 6936
intro 6937
gen 6938
gen 6939
gen 6940
mp 2550 5993 6941
intro 6942
imp 2920 6124
imp 6084 6124
imp 6131 2940
all 6946
all 6947
imp 6948 6152
imp 6949 89
imp 6950 89
imp 265 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
* 1 462
= 6960 6015
imp 6961 89
imp 6959 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
= 2967 462
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 6107 6972
imp 2965 6973
imp 6974 89
imp 6967 6975
imp 6976 89
imp 6977 89
imp 6945 6978
imp 6979 89
imp 6980 89
imp 6944 6981
imp 6982 89
imp 6260 2321
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 2281 6272
imp 2965 6989
imp 6990 89
imp 6988 6991
imp 6992 89
imp 6993 89
imp 2288 6994
imp 6995 89
imp 6996 89
imp 6245 6997
imp 6998 89
imp 3031 6407
imp 6016 6407
imp 6414 3051
all 7002
all 7003
imp 7004 6434
imp 7005 89
imp 7006 89
imp 265 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
* 1 2060
= 7016 6032
imp 7017 89
imp 7015 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
= 3078 2060
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 6040 7028
imp 3076 7029
imp 7030 89
imp 7023 7031
imp 7032 89
imp 7033 89
imp 7001 7034
imp 7035 89
imp 7036 89
imp 7000 7037
imp 7038 89
= 250 51
imp 7040 89
all 7041
imp 7042 89
spec 196 51 2822
= 3137 5
imp 7045 89
all 7046
imp 7047 89
= 250 5
imp 7049 89
all 7050
imp 7051 89
imp 7048 7052
imp 3182 7053
imp 123 7052
imp 1034 7055
all 7056
spec 140 249 2822
spec 7057 794 7058
spec 7054 51 7059
mp 3076 2822 2822
intro 7061
intro 7062
mp 3135 2822 7063
intro 7064
dne 7065
mp 3076 7060 7066
mp 3031 7067 2822
mp 7043 7044 7068
intro 7069
dne 7070
intro 7071
mp 7000 2822 7072
= 0 6015
= 328 6032
imp 7075 89
all 7076
imp 7077 89
spec 5111 6015 5112
= 328 794
imp 7080 89
all 7081
imp 7082 89
= 328 827
imp 7084 89
all 7085
imp 7086 89
* 827 5
= 328 7088
imp 7089 89
all 7090
imp 7091 89
imp 361 7092
imp 7087 7093
spec 368 628 2822
spec 7094 621 7095
= 0 628
imp 7097 89
= 2 794
imp 7099 89
all 7100
imp 7101 89
spec 5143 628 5144
spec 112 628 2822
mp 7102 7103 7104
subst 206 0 628 2822 5149
mp 3033 2822 7106
intro 7107
mp 7098 7105 7108
mp 7083 7096 7109
mp 5134 7110 5153
mp 7078 7079 7111
= 1 6032
refl 6015
law 7114
subst 7113 6015 0 2822 7115
mp 7074 7112 7116
intro 7117
mp 6016 7118 2822
intro 7119
dne 7120
intro 7121
mp 7001 2822 7122
s 2060
+ 7124 1
= 7125 6138
imp 7126 89
all 7127
imp 7128 89
+ 6143 2060
= 17 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 7129 7135
imp 7136 89
imp 7137 89
imp 6948 7138
imp 7139 89
imp 7140 89
imp 265 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
* 59 462
= 7150 6015
imp 7151 89
imp 7149 7152
imp 7153 89
spec 7021 59 2822
= 1273 6420
imp 7156 89
all 7157
imp 7158 89
+ 6425 1271
= 17 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7159 7165
imp 7166 89
imp 7167 89
imp 7004 7168
imp 7169 89
imp 7170 89
imp 265 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 3339 7179
imp 787 3159
all 7181
all 7182
imp 7183 881
imp 7184 89
imp 7185 89
imp 265 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
+ 2289 621
= 184 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 3159
all 7200
all 7201
* 621 127
s 7203
+ 7204 1
+ 1366 142
s 7206
* 7207 5
s 7208
= 7205 7209
imp 7210 89
all 7211
imp 7212 89
* 1 7209
+ 7214 7203
= 17 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7213 7220
imp 7221 89
imp 7222 89
imp 7202 7223
imp 7224 89
imp 7225 89
imp 265 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7194 7234
all 7235
imp 2880 2940
all 7237
all 7238
imp 7239 2900
imp 7240 89
imp 7241 89
imp 265 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 787 3519
all 7251
all 7252
imp 7253 881
imp 7254 89
imp 7255 89
imp 265 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
+ 2924 621
= 184 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 3519
all 7270
all 7271
+ 1581 142
s 7273
* 7274 5
s 7275
= 1273 7276
imp 7277 89
all 7278
imp 7279 89
* 1 7276
+ 7281 1271
= 17 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7280 7287
imp 7288 89
imp 7289 89
imp 7272 7290
imp 7291 89
imp 7292 89
imp 265 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7264 7301
all 7302
all 7303
imp 6031 7304
imp 787 3664
all 7306
all 7307
imp 7308 881
imp 7309 89
imp 7310 89
imp 265 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 1267 3664
all 7320
all 7321
imp 7322 1291
imp 7323 89
imp 7324 89
imp 265 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7319 7333
all 7334
all 7335
imp 7194 7336
all 7337
spec 1308 794 2822
spec 7338 285 7339
spec 7305 5 7340
mp 7250 7341 2822
spec 7236 142 7342
spec 7180 1 7343
mp 6260 7344 2822
mp 7149 2822 7345
* 69 2060
= 7347 1
* 2586 1494
* 2183 2586
= 7350 1
* 628 1494
* 794 2586
= 7353 2967
refl 7352
law 7355
subst 7354 1494 621 2822 7356
* 1 2586
= 7350 7358
refl 7349
law 7360
subst 7359 2586 628 2822 7361
subst 7351 7352 6015 7357 7362
* 5 2188
* 1 7364
= 1 7350
* 1 2188
* 5 7367
* 127 142
* 5 7369
* 17 7370
= 7371 1
* 64 2188
* 5 17
* 7374 1
* 5 70
= 7375 7376
spec 86 1 2822
spec 85 5 7378
spec 7377 2188 7379
* 59 2188
* 69 7369
* 1 7369
= 7382 7383
= 70 1494
spec 66 5 2822
spec 7385 1 7386
refl 7381
law 7388
subst 7384 59 64 7387 7389
= 1 7382
* 163 1
* 127 59
= 7392 7393
all 7394
spec 86 5 2822
spec 7395 1 7396
spec 84 2188 7397
subst 7391 7381 7368 7398 7389
subst 7372 7381 7373 7390 7399
subst 7372 7373 7365 7380 7400
* 127 1494
* 5 7402
* 142 2586
* 17 7404
= 7405 70
= 7404 1
* 5 2060
= 7408 59
* 1 142
= 1006 7410
spec 66 127 2822
spec 7411 17 7412
refl 6960
law 7414
subst 7409 462 2188 7413 7415
* 1207 17
* 5 142
* 7418 1
* 5 1006
= 7419 7420
spec 85 127 7378
spec 7421 17 7422
* 370 17
* 1966 127
= 7425 1207
spec 7411 1 7412
refl 7424
law 7428
subst 7426 370 1207 7427 7429
= 1 7425
* 1966 1
* 142 59
= 7432 7433
* 1934 1
* 285 59
= 7435 7436
all 7437
spec 86 127 2822
spec 7438 1 7439
spec 7434 17 7440
subst 7431 7424 7402 7441 7429
subst 7407 7424 7417 7430 7442
subst 7407 7417 6960 7423 7443
subst 7407 6960 7367 7416 7444
refl 7403
law 7446
subst 7406 7402 7367 7445 7447
* 2183 1
* 17 1006
= 7449 7450
spec 7395 127 7396
spec 7451 1494 7452
subst 7351 7403 7368 7448 7453
subst 7351 7368 7365 7401 7454
subst 7366 7349 7365 7455 7361
* 64 462
* 7374 2060
= 7458 7375
refl 7457
law 7460
subst 7459 462 2188 7413 7461
= 7347 7016
refl 7150
law 7464
subst 7463 59 64 7387 7465
subst 7348 7457 7373 7462 7466
subst 7348 7373 7365 7380 7467
subst 7348 7365 7349 7456 7468
subst 7348 7349 6015 7363 7469
mp 7151 7346 7470
intro 7471
mp 7154 7155 7472
intro 7473
mp 7023 2822 7474
= 3078 142
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
= 3183 285
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
= 3183 1934
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 3188 7490
imp 7485 7491
imp 3886 7492
imp 3548 6594
imp 6513 7494
imp 6485 7495
all 7496
spec 2263 794 2822
spec 7497 127 7498
spec 7493 17 7499
mp 3136 7500 2822
imp 3033 2280
= 7410 794
imp 7503 89
imp 6031 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 3077 7480
imp 3076 7510
imp 7511 89
imp 7509 7512
imp 7513 89
imp 7514 89
imp 7502 7515
imp 7516 89
imp 7517 89
imp 6014 7518
imp 7519 89
imp 3141 2922
imp 3433 2922
imp 3610 3159
all 7523
all 7524
imp 7525 4714
imp 7526 89
imp 7527 89
imp 265 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 3436
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 7541 3445
imp 7542 89
imp 7543 89
imp 7522 7544
imp 7545 89
imp 7546 89
imp 7521 7547
imp 7548 89
imp 7549 3444
imp 3598 3589
all 7551
imp 4188 4179
all 7553
all 7554
spec 1534 794 2822
spec 7555 628 7556
spec 7552 285 7557
spec 7550 127 7558
mp 7520 7559 2822
mp 3076 7560 7066
mp 3077 7561 2822
mp 7480 7501 7562
imp 2922 1579
= 1207 628
imp 7565 89
imp 3339 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 2966 6295
imp 3076 7572
imp 7573 89
imp 7571 7574
imp 7575 89
imp 7576 89
imp 7564 7577
imp 7578 89
imp 7579 89
imp 3311 7580
imp 7581 89
imp 6367 3067
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 7587 6398
imp 7588 89
imp 7589 89
imp 7502 7590
imp 7591 89
imp 7592 89
imp 6352 7593
imp 7594 89
imp 7595 6397
imp 3579 3436
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7601 6533
imp 7602 89
imp 7603 89
imp 3434 7604
imp 7605 89
imp 7606 89
imp 3563 7607
imp 7608 89
imp 7609 6532
all 7610
spec 7555 621 7556
spec 7611 142 7612
spec 7596 17 7613
mp 7582 7614 2822
mp 3076 7615 7066
mp 2966 7616 2822
mp 6295 7563 7617
intro 7618
intro 7619
mp 7030 7475 7620
intro 7621
mp 7033 7123 7622
intro 7623
mp 7036 7073 7624
intro 7625
intro 7626
mp 2320 2822 2822
intro 7628
intro 7629
mp 6984 2822 7630
intro 7631
dne 7632
mp 2320 7627 7633
intro 7634
mp 6260 2822 2822
intro 7636
intro 7637
mp 6984 2822 7638
intro 7639
dne 7640
mp 6260 7635 7641
intro 7642
mp 6985 7643 2822
mp 7039 2822 7644
intro 7645
gen 7646
mp 6987 2822 7647
intro 7648
dne 7649
intro 7650
mp 6990 2822 2822
intro 7652
intro 7653
mp 6992 2822 7654
intro 7655
dne 7656
mp 6990 7651 7657
intro 7658
mp 6988 2822 2822
intro 7660
intro 7661
mp 6992 2822 7662
intro 7663
dne 7664
mp 6988 7659 7665
intro 7666
mp 6993 2822 2822
intro 7668
intro 7669
mp 6995 2822 7670
intro 7671
dne 7672
mp 6993 7667 7673
intro 7674
mp 2288 2822 2822
intro 7676
intro 7677
mp 6995 2822 7678
intro 7679
dne 7680
mp 2288 7675 7681
intro 7682
mp 6996 2822 2822
intro 7684
intro 7685
mp 6998 2822 7686
intro 7687
dne 7688
mp 6996 7683 7689
intro 7690
mp 6245 2822 2822
intro 7692
intro 7693
mp 6998 2822 7694
intro 7695
dne 7696
mp 6245 7691 7697
intro 7698
mp 6999 7699 2822
intro 7700
mp 2322 2822 7630
intro 7702
dne 7703
mp 2320 7701 7704
intro 7705
mp 2319 2822 2822
intro 7707
intro 7708
mp 2322 2822 7709
intro 7710
dne 7711
mp 2319 7706 7712
intro 7713
mp 2323 7714 2822
mp 6983 2822 7715
intro 7716
gen 7717
mp 2325 2822 7718
intro 7719
dne 7720
intro 7721
mp 2334 2822 2822
intro 7723
intro 7724
mp 2336 2822 7725
intro 7726
dne 7727
mp 2334 7722 7728
intro 7729
mp 2326 2822 2822
intro 7731
intro 7732
mp 2336 2822 7733
intro 7734
dne 7735
mp 2326 7730 7736
intro 7737
mp 2337 2822 2822
intro 7739
intro 7740
mp 2339 2822 7741
intro 7742
dne 7743
mp 2337 7738 7744
intro 7745
mp 2339 2822 7678
intro 7747
dne 7748
mp 2288 7746 7749
intro 7750
mp 2340 2822 2822
intro 7752
intro 7753
mp 2342 2822 7754
intro 7755
dne 7756
mp 2340 7751 7757
intro 7758
mp 2287 2822 2822
intro 7760
intro 7761
mp 2342 2822 7762
intro 7763
dne 7764
mp 2287 7759 7765
intro 7766
mp 2343 7767 2822
intro 7768
intro 7769
intro 7770
intro 7771
intro 7772
gen 7773
gen 7774
gen 7775
gen 7776
gen 7777
gen 7778
gen 7779
mp 2461 6943 7780
intro 7781
imp 378 1096
imp 1096 378
imp 7784 89
imp 7783 7785
imp 606 2223
all 7787
imp 481 1035
imp 397 7789
all 7790
= 59 161
imp 7792 89
all 7793
imp 7794 89
imp 7795 397
imp 397 7795
imp 7797 89
imp 7796 7798
imp 7799 89
imp 7791 7800
all 7801
spec 2249 5 2822
spec 7802 1 7803
spec 2247 17 7804
mp 2754 2822 2822
intro 7806
intro 7807
mp 2756 2822 7808
intro 7809
dne 7810
spec 2753 1 7811
mp 606 7812 2822
mp 1036 7813 2822
subst 606 1 127 7814 2822
mp 1992 2822 7815
intro 7816
dne 7817
intro 7818
intro 7819
gen 7820
mp 7788 7805 7821
mp 7783 2822 2822
intro 7823
intro 7824
mp 7786 7822 7825
intro 7826
dne 7827
mp 378 7828 2822
mp 1096 2822 7829
intro 7830
intro 7831
intro 7832
intro 7833
gen 7834
gen 7835
gen 7836
mp 2264 7782 7837
intro 7838
imp 2192 397
imp 397 2192
imp 7841 89
imp 7840 7842
= 59 7369
imp 7844 89
all 7845
imp 7846 89
imp 7847 525
imp 525 7847
imp 7849 89
imp 7848 7850
imp 7851 89
imp 7791 7852
imp 7795 606
imp 606 7795
imp 7855 89
imp 7854 7856
imp 7857 89
imp 2225 7858
all 7859
spec 2237 5 2822
spec 7860 17 7861
spec 7853 1 7862
mp 2241 7863 2822
mp 7840 2822 2822
intro 7865
intro 7866
mp 7843 7864 7867
intro 7868
dne 7869
= 370 1207
spec 66 17 2822
spec 7871 5 7872
subst 1131 69 7374 7873 2822
mp 2192 7870 7874
intro 7875
mp 2242 2822 7876
= 1 462
refl 69
law 7879
subst 7878 69 7374 7873 7880
= 70 163
imp 7882 89
all 7883
imp 7884 89
imp 2828 7885
spec 381 1 2822
spec 380 5 7887
spec 7886 17 7888
mp 397 7889 2822
subst 1131 7374 69 7881 7890
intro 7891
mp 2243 7877 7892
intro 7893
intro 7894
gen 7895
gen 7896
gen 7897
mp 2250 7839 7898
intro 7899
* 17 51
spec 53 17 2822
= 59 163
imp 7903 89
all 7904
imp 7905 89
imp 525 1721
imp 397 7907
all 7908
imp 7909 89
imp 2210 7910
imp 7911 89
imp 7912 89
imp 97 7913
imp 7914 89
= 55 127
imp 7916 89
all 7917
imp 7918 89
imp 606 1721
imp 525 7920
all 7921
imp 7922 89
imp 7919 7923
imp 7924 89
imp 7925 89
imp 2210 7926
imp 7927 89
= 59 2060
imp 7929 89
all 7930
imp 7931 89
* 142 51
= 59 7933
imp 7934 89
all 7935
imp 7936 89
imp 7932 7937
imp 7795 7938
imp 7928 7939
= 55 142
imp 7941 89
all 7942
imp 7943 89
imp 481 1721
imp 606 7945
all 7946
imp 7947 89
imp 7944 7948
imp 7949 89
imp 7950 89
imp 7919 7951
imp 7952 89
= 59 7901
imp 7954 89
all 7955
imp 7956 89
imp 2187 7957
imp 2192 7958
imp 7953 7959
all 7960
imp 2168 606
imp 481 7962
all 7963
imp 7964 89
imp 2160 7965
imp 7966 89
imp 7967 89
imp 2164 7968
imp 7969 89
imp 2182 2192
imp 2187 7971
imp 7970 7972
all 7973
all 7974
spec 2199 1 2822
spec 2198 5 7976
spec 7975 51 7977
spec 7961 17 7978
spec 7940 1 7979
spec 2221 1 2822
spec 2220 5 7981
mp 2225 7982 2822
mp 7915 7980 7983
= 1494 70
spec 7904 17 2822
= 1 163
spec 7871 1 7872
refl 70
law 7989
subst 7987 70 1494 7988 7990
mp 7985 7986 7991
intro 7992
mp 7906 7984 7993
mp 2229 7994 2822
subst 1131 7901 17 7902 7995
intro 7996
mp 2230 2822 7997
= 70 142
imp 7999 89
all 8000
imp 8001 89
= 70 1966
imp 8003 89
all 8004
imp 8005 89
imp 8002 8006
spec 380 17 7887
spec 8007 5 8008
mp 525 8009 2822
intro 8010
mp 2231 7998 8011
intro 8012
intro 8013
gen 8014
gen 8015
gen 8016
mp 2238 7900 8017
intro 8018
spec 97 5 2822
mp 2210 2822 8020
spec 97 1 2822
mp 97 2822 8022
spec 2202 1 2822
spec 2201 51 8024
spec 7787 1 2822
mp 525 8026 2822
mp 397 8027 2822
mp 1035 8025 8028
intro 8029
intro 8030
gen 8031
mp 2213 8023 8032
intro 8033
mp 2216 8021 8034
intro 8035
intro 8036
gen 8037
gen 8038
mp 2222 8019 8039
intro 8040
spec 92 5 2822
subst 1096 5 1 2822 8042
intro 8043
gen 8044
gen 8045
mp 2203 8041 8046
intro 8047
* 127 621
= 59 8049
imp 8050 89
all 8051
imp 8052 89
= 59 901
imp 8054 89
all 8055
imp 8056 89
* 142 628
= 59 8058
imp 8059 89
all 8060
imp 8061 89
= 59 5768
imp 8063 89
all 8064
imp 8065 89
imp 8066 397
imp 8062 8067
all 8068
imp 8069 89
imp 8057 8070
imp 8071 89
imp 8072 89
imp 8053 8073
imp 8074 89
imp 8075 89
all 8076
* 285 794
= 59 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 1886
all 8083
imp 8084 89
imp 397 8085
imp 8086 89
imp 8087 89
imp 8062 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
spec 2151 7418 2822
spec 8093 2586 8094
= 70 7369
imp 8096 89
all 8097
imp 8098 89
= 370 901
imp 8100 89
all 8101
imp 8102 89
= 370 8049
imp 8104 89
all 8105
imp 8106 89
mp 8072 2822 2822
intro 8108
intro 8109
mp 8074 2822 8110
intro 8111
dne 8112
mp 8069 2822 2822
intro 8114
intro 8115
mp 8071 8113 8116
intro 8117
dne 8118
spec 8068 17 8119
= 2178 2178
spec 8105 285 2822
refl 2178
law 8123
mp 8121 8122 8124
intro 8125
mp 8107 8120 8126
= 2183 2183
spec 8101 142 2822
refl 2183
law 8130
mp 8128 8129 8131
intro 8132
mp 8103 8127 8133
= 370 4572
imp 8135 89
all 8136
imp 8137 89
= 70 4572
imp 8139 89
all 8140
imp 8141 89
imp 1096 1010
imp 1992 8143
imp 1131 1403
imp 1505 8145
all 8146
spec 1135 17 2822
spec 8147 5 8148
spec 8144 7369 8149
= 370 5768
imp 8151 89
all 8152
imp 8153 89
= 370 8058
imp 8155 89
all 8156
imp 8157 89
* 285 628
= 59 8159
imp 8160 89
all 8161
imp 8162 89
imp 8163 525
imp 8082 8164
= 70 5768
imp 8166 89
all 8167
imp 8168 89
all 8165
imp 8170 89
imp 8169 8171
= 70 8058
imp 8173 89
all 8174
imp 8175 89
imp 8172 89
imp 8177 89
imp 8176 8178
mp 8177 2822 2822
intro 8180
intro 8181
mp 8179 2822 8182
intro 8183
dne 8184
mp 8170 2822 2822
intro 8186
intro 8187
mp 8172 8185 8188
intro 8189
dne 8190
spec 8165 17 8191
mp 8158 8192 2822
mp 8154 8193 2822
mp 374 8150 8194
= 59 4590
imp 8196 89
all 8197
imp 8198 89
* 4316 1
= 8200 1934
imp 8201 89
all 8202
imp 8203 89
imp 1131 8204
* 621 17
* 8206 1
* 621 5
= 8207 8208
imp 8209 89
all 8210
imp 8211 89
imp 1131 8212
all 8213
spec 2155 127 2822
spec 8214 1 8215
spec 8205 142 8216
imp 2833 2168
imp 2272 8218
= 1399 621
imp 8220 89
all 8221
imp 8222 89
all 8219
imp 8224 89
imp 8223 8225
= 1399 628
imp 8227 89
all 8228
imp 8229 89
imp 8226 89
imp 8231 89
imp 8230 8232
mp 8231 2822 2822
intro 8234
intro 8235
mp 8233 2822 8236
intro 8237
dne 8238
mp 8224 2822 2822
intro 8240
intro 8241
mp 8226 8239 8242
intro 8243
dne 8244
spec 8219 1 8245
= 7432 8058
imp 8247 89
all 8248
imp 8249 89
imp 8204 1131
imp 1623 8251
imp 8212 1131
imp 2281 8253
all 8254
spec 1360 127 2822
spec 8255 1 8256
spec 8252 621 8257
mp 1092 8258 2822
refl 370
law 8260
subst 4299 370 5 2822 8261
mp 8176 2822 2822
intro 8263
intro 8264
mp 8179 2822 8265
intro 8266
dne 8267
subst 8082 5 370 8262 8268
mp 8250 8259 8269
mp 2833 8246 8270
= 7432 5768
imp 8272 89
all 8273
imp 8274 89
spec 8252 285 8257
mp 1092 8276 2822
mp 8169 2822 2822
intro 8278
intro 8279
mp 8172 8185 8280
intro 8281
dne 8282
subst 8163 5 370 8262 8283
mp 8275 8277 8284
mp 2168 8271 8285
mp 481 8217 8286
subst 8199 370 5 2822 8287
mp 8142 8195 8288
mp 8138 2822 8289
intro 8290
gen 8291
mp 1095 8134 8292
intro 8293
dne 8294
mp 8099 2822 8295
intro 8296
gen 8297
mp 8077 8095 8298
intro 8299
dne 8300
mp 2192 2822 8301
intro 8302
= 1207 0
subst 8304 0 5 5161 4473
refl 7374
law 8306
subst 2663 7374 0 8305 8307
spec 102 1 2822
subst 1131 0 7374 8308 8309
mp 2192 2822 8310
intro 8311
mp 2462 8303 8312
intro 8313
dne 8314
intro 8315
intro 8316
intro 8317
gen 8318
gen 8319
gen 8320
gen 8321
gen 8322
mp 2200 8048 8323
intro 8324
* 2060 1
= 8326 161
imp 8327 89
all 8328
imp 8329 89
spec 8328 1 2822
* 2060 5
= 8332 1
* 127 70
* 142 163
= 8335 1006
refl 8334
law 8337
subst 8336 70 5 2822 8338
= 1 8335
= 8335 1
subst 8336 70 1494 7988 8338
subst 8341 7402 7367 7445 8342
subst 8340 8334 7367 8343 8338
* 2188 1
* 7369 5
= 8346 1
* 17 1207
* 127 7418
= 8349 1
* 1494 127
* 2586 1
* 5 370
= 8352 8353
spec 85 17 7378
spec 8354 127 8355
* 70 127
* 163 142
= 8358 7410
refl 8357
law 8360
subst 8359 70 1494 7988 8361
= 1 8358
all 7434
spec 86 17 2822
spec 8364 1 8365
spec 7394 127 8366
subst 8363 8357 8348 8367 8361
subst 8350 8357 8351 8362 8368
subst 8350 8351 7367 8356 8369
* 17 370
* 127 1966
= 8372 370
refl 8371
law 8374
subst 8373 370 1207 7427 8375
* 7369 1
* 127 1006
= 8377 8378
spec 8364 127 8365
spec 8379 1 8380
subst 8347 8371 8348 8376 8381
subst 8347 8348 7367 8370 8382
= 8332 64
refl 1352
law 8385
subst 8384 462 2188 7413 8386
subst 8333 8345 7367 8383 8387
subst 8333 7367 8334 8344 8388
subst 8333 8334 163 8339 8389
mp 1353 8331 8390
intro 8391
mp 8330 2822 8392
intro 8393
gen 8394
mp 1130 2822 8395
intro 8396
dne 8397
intro 8398
gen 8399
gen 8400
gen 8401
mp 2156 8325 8402
intro 8403
= 25 17
imp 8405 89
all 8406
imp 8407 89
= 128 127
imp 8409 89
all 8410
imp 8411 89
imp 481 1886
all 8413
imp 8414 89
imp 397 8415
imp 8416 89
imp 8417 89
imp 606 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8412 8423
= 25 142
imp 8425 89
all 8426
imp 8427 89
imp 8428 2146
all 8429
spec 2149 5 2822
spec 8430 5 8431
spec 8424 1 8432
spec 107 5 2822
mp 8408 8433 8434
gen 8435
gen 8436
mp 2152 8404 8437
intro 8438
= 25 412
imp 8440 89
all 8441
imp 8442 89
imp 8443 2146
all 8444
all 8445
imp 2149 8446
all 8447
= 25 0
imp 8449 89
all 8450
imp 8451 89
imp 8452 2146
all 8453
all 8454
ind 2149
imp 525 1825
all 8457
imp 8458 89
imp 92 8459
imp 8460 89
imp 8461 89
imp 397 8462
imp 8463 89
spec 2144 1 2822
= 70 17
imp 8466 89
all 8467
imp 8468 89
imp 525 525
imp 397 8470
all 8471
imp 8472 89
imp 8469 8473
imp 8474 89
imp 8475 89
imp 1131 8476
imp 8477 89
spec 1823 5 2822
mp 8452 8479 2822
subst 1037 5 0 8480 5160
spec 1833 1 2822
subst 8478 0 5 8481 8482
mp 8464 8465 8483
intro 8484
intro 8485
gen 8486
gen 8487
mp 8455 8456 8488
imp 942 4137
= 1851 17
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 532 8495
imp 8496 89
imp 602 8497
imp 8498 89
imp 8490 8499
imp 8500 89
imp 8501 89
all 8502
spec 1884 1 2822
spec 1883 5 8504
imp 2137 89
all 8506
imp 8507 89
imp 2018 89
all 8509
= 25 285
imp 8511 89
all 8512
imp 8513 89
imp 8514 2146
= 25 621
imp 8516 89
all 8517
imp 8518 89
imp 8519 2146
all 8520
spec 8521 1 2822
spec 8515 17 8522
= 7 322
imp 8524 89
all 8525
imp 8526 89
spec 247 1 2822
spec 246 127 8528
= 128 322
imp 8530 89
all 8531
imp 8532 89
imp 739 201
imp 2117 8534
= 769 17
imp 8536 89
all 8537
imp 8538 89
= 769 5
imp 8540 89
all 8541
imp 8542 89
imp 123 8543
imp 8539 8544
all 8545
spec 140 208 2822
spec 8546 17 8547
spec 8535 412 8548
mp 8498 2822 2822
intro 8550
intro 8551
mp 8500 2822 8552
intro 8553
dne 8554
= 0 17
imp 8556 89
= 2 127
imp 8558 89
all 8559
imp 8560 89
spec 5143 17 5144
spec 112 17 2822
mp 8561 8562 8563
subst 206 0 17 2822 5149
mp 942 2822 8565
intro 8566
mp 8557 8564 8567
mp 602 8555 8568
mp 532 2822 2822
intro 8570
intro 8571
mp 8496 8569 8572
intro 8573
dne 8574
mp 532 8549 8575
mp 8533 8576 2822
mp 8527 8529 8577
mp 477 8523 8578
imp 2168 2002
all 8580
imp 8581 89
imp 606 8582
imp 8583 89
imp 8584 89
imp 481 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
spec 8588 1 2822
= 17 127
imp 1579 8592
= 328 285
imp 8594 89
all 8595
imp 8596 89
+ 1399 127
= 8598 142
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 2059 8603
imp 8604 89
imp 8597 8605
imp 8606 89
imp 8593 8607
imp 8608 89
imp 2168 397
imp 606 8610
all 8611
imp 8612 89
imp 481 8613
imp 8614 89
imp 8615 89
imp 525 8616
imp 8617 89
imp 8618 8587
imp 8609 8619
= 5 142
imp 2280 8621
= 328 621
imp 8623 89
all 8624
imp 8625 89
+ 1624 17
= 8627 285
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 787 8632
imp 8633 89
imp 8626 8634
imp 8635 89
imp 8622 8636
imp 8637 89
imp 2833 397
imp 525 8639
all 8640
imp 8641 89
imp 2168 8642
imp 8643 89
imp 8644 89
imp 397 8645
imp 8646 89
imp 2833 8610
all 8648
imp 8649 89
imp 481 8650
imp 8651 89
imp 8652 89
imp 2168 8653
imp 8654 89
imp 8647 8655
imp 8638 8656
all 8657
imp 2922 2112
+ 2327 17
= 8660 127
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
imp 947 8665
imp 8666 89
imp 5134 8667
imp 8668 89
imp 8659 8669
imp 8670 89
imp 2272 397
imp 525 8672
all 8673
imp 8674 89
imp 2833 8675
imp 8676 89
imp 8677 89
imp 397 8678
imp 8679 89
imp 2272 1895
all 8681
imp 8682 89
imp 525 8683
imp 8684 89
imp 8685 89
imp 2833 8686
imp 8687 89
imp 8680 8688
imp 8671 8689
all 8690
all 8691
spec 2142 127 2822
spec 8692 17 8693
spec 8658 5 8694
spec 8620 1 8695
mp 2129 8696 2822
mp 2018 8697 2822
mp 2137 8591 8698
intro 8699
mp 8590 2822 8700
intro 8701
gen 8702
mp 8510 8579 8703
intro 8704
dne 8705
mp 8508 2822 8706
intro 8707
gen 8708
mp 8503 8505 8709
intro 8710
dne 8711
mp 2146 2822 8712
intro 8713
subst 8478 0 5 5161 8482
mp 8464 8465 8715
intro 8716
mp 2146 2822 8717
intro 8718
mp 2462 8714 8719
intro 8720
dne 8721
intro 8722
gen 8723
gen 8724
intro 8725
gen 8726
mp 8448 8489 8727
mp 2150 8439 8728
intro 8729
imp 481 8610
all 8731
imp 8732 89
imp 481 8733
imp 8734 89
imp 8735 89
imp 606 8736
imp 8737 89
imp 8738 8587
imp 2168 1886
all 8740
imp 8741 89
imp 397 8742
imp 8743 89
imp 8744 89
imp 481 8745
imp 8746 89
imp 525 8610
all 8748
imp 8749 89
imp 481 8750
imp 8751 89
imp 8752 89
imp 397 8753
imp 8754 89
imp 8747 8755
all 8756
spec 1906 17 2822
spec 8757 127 8758
spec 8739 1 8759
+ 142 1399
= 1944 8761
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
+ 142 8208
+ 285 1624
= 8769 8770
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8618 8738
imp 8777 8778
* 628 5
+ 285 8780
+ 127 2327
= 8781 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 481 8639
all 8790
imp 8791 89
imp 2168 8792
imp 8793 89
imp 8794 89
imp 606 8795
imp 8796 89
imp 8797 8647
imp 8789 8798
all 8799
* 794 5
+ 142 8801
+ 127 2967
= 8802 8803
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
imp 606 8672
all 8811
imp 8812 89
imp 2833 8813
imp 8814 89
imp 8815 89
imp 525 8816
imp 8817 89
imp 8818 8680
imp 8810 8819
all 8820
all 8821
spec 2023 127 2822
spec 8822 5 8823
spec 8800 17 8824
spec 8779 1 8825
imp 1579 1849
+ 1399 5
= 8828 142
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 2069 8833
imp 8834 89
imp 8597 8835
imp 8836 89
imp 8827 8837
imp 8838 89
+ 17 8208
= 8840 8770
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8839 8847
imp 940 2751
= 1869 285
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
imp 349 8854
imp 8855 89
imp 332 8856
imp 8857 89
imp 8849 8858
imp 8859 89
+ 621 370
= 1922 8861
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8860 8868
all 8869
spec 2110 17 2822
spec 8870 127 8871
spec 8848 5 8872
mp 2129 8873 2822
mp 8768 8826 8874
mp 2018 8875 2822
mp 2010 8760 8876
intro 8877
intro 8878
gen 8879
gen 8880
gen 8881
gen 8882
mp 2143 8730 8883
intro 8884
imp 942 206
+ 163 1
= 8887 142
imp 8888 89
imp 2028 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 602 8894
imp 8895 89
imp 8886 8896
imp 8897 89
imp 8898 89
all 8899
= 1835 285
imp 8901 89
imp 532 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 332 8907
imp 8908 89
imp 2046 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
spec 2054 17 2822
spec 8914 5 8915
+ 285 1006
= 1967 8917
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
spec 8922 1 2822
+ 5 70
* 17 0
+ 127 8927
= 8926 8928
spec 2102 0 2822
= 1922 1
+ 163 17
= 8932 1
* 127 0
+ 142 8934
= 1 8935
= 8935 1
add0 127
law 8938
= 8935 143
mul0 17
law 8941
refl 8928
law 8943
subst 8940 8927 0 8942 8944
subst 8937 5448 127 8939 8945
subst 8936 8928 127 8946 8944
= 5 127
imp 942 8948
+ 370 17
= 8950 142
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
imp 844 8955
imp 8956 89
imp 602 8957
imp 8958 89
imp 8949 8959
imp 8960 89
= 162 285
imp 8962 89
imp 2069 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 473 8968
imp 8969 89
imp 1050 8970
imp 8971 89
imp 1049 2751
+ 1006 5
= 8974 285
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 2028 8979
imp 8980 89
imp 473 8981
imp 8982 89
imp 8973 8983
imp 8984 89
imp 8985 8888
imp 8972 8986
= 7 621
imp 8988 89
all 8989
imp 8990 89
+ 4316 1
= 8992 621
imp 8993 89
imp 8991 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
imp 8597 8999
imp 9000 89
imp 1642 9001
imp 9002 89
imp 1579 2773
= 8828 621
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 2069 9009
imp 9010 89
imp 8597 9011
imp 9012 89
imp 9004 9013
imp 9014 89
imp 9015 2071
imp 9003 9016
all 9017
= 2029 628
imp 9019 89
imp 2028 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 602 9025
imp 9026 89
imp 943 9027
imp 9028 89
imp 942 2834
= 1851 628
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 532 9035
imp 9036 89
imp 602 9037
imp 9038 89
imp 9030 9039
imp 9040 89
= 1835 621
imp 9041 9042
imp 9029 9043
all 9044
all 9045
spec 2098 127 2822
spec 9046 17 9047
spec 9018 1 9048
spec 8987 5 9049
mp 8898 9050 2822
mp 8961 9051 2822
subst 8933 127 8928 8947 9052
+ 1494 5
= 1 8932
= 8932 42
refl 1869
law 9057
subst 9056 70 1494 7988 9058
subst 9055 1869 9054 9059 9058
+ 5 1494
= 25 42
spec 15 5 2822
spec 9062 1494 9063
= 1922 25
refl 8926
law 9066
subst 9065 70 1494 7988 9067
subst 8931 9061 9054 9064 9068
subst 8931 9054 1869 9060 9069
subst 8931 1869 8928 9053 9070
mp 8929 8930 9071
intro 9072
mp 2104 8925 9073
intro 9074
mp 8924 2822 9075
intro 9076
gen 9077
mp 8900 8916 9078
intro 9079
dne 9080
intro 9081
gen 9082
gen 9083
gen 9084
mp 2111 8885 9085
intro 9086
+ 2060 1
= 9088 285
imp 9089 89
imp 2069 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 473 9095
imp 9096 89
imp 1466 9097
imp 9098 89
imp 8985 2033
imp 9099 9100
imp 473 9101
imp 9015 2074
imp 9003 9103
imp 8597 9104
all 9105
imp 9042 89
imp 532 9107
imp 9108 89
imp 9041 9109
imp 9029 9110
imp 602 9111
all 9112
all 9113
spec 2092 127 2822
spec 9114 17 9115
spec 9106 5 9116
spec 9102 1 9117
mp 602 9118 8568
mp 2040 9119 2822
mp 1862 9120 2822
mp 1836 2822 2822
intro 9122
intro 9123
mp 1838 9121 9124
intro 9125
dne 9126
mp 1836 2822 9127
intro 9128
= 554 1
mp 1850 2822 2822
intro 9131
intro 9132
mp 1861 2822 9133
intro 9134
dne 9135
mp 942 9136 2822
spec 3 1 2822
= 554 13
= 462 1
* 0 5
spec 49 5 2822
= 462 1494
subst 9143 17 0 2822 7880
subst 9140 9141 0 9142 9144
refl 1835
law 9146
subst 9139 69 0 9145 9147
subst 9130 2 1 9138 9148
subst 9130 1 127 9137 9149
mp 1836 2822 9150
intro 9151
mp 1005 9129 9152
intro 9153
dne 9154
intro 9155
intro 9156
gen 9157
gen 9158
gen 9159
gen 9160
mp 2099 9087 9161
intro 9162
mp 2037 2822 2822
intro 9164
intro 9165
mp 2039 2822 9166
intro 9167
dne 9168
mp 602 9169 2822
= 554 142
imp 9171 89
imp 2117 9172
imp 9173 89
= 2118 285
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
imp 2117 9179
imp 9180 89
imp 2059 9176
imp 9182 89
+ 2384 1
= 9184 621
imp 9185 89
imp 8991 9186
imp 9187 89
imp 2112 89
imp 4036 9189
+ 2060 5
= 9191 285
imp 9192 89
imp 620 9193
imp 9194 89
= 769 621
imp 9196 89
all 9197
imp 9198 89
+ 2384 17
= 9200 621
imp 9201 89
imp 9199 9202
imp 9203 89
+ 1934 1
= 9205 621
imp 9206 89
imp 8991 9207
imp 9208 89
= 142 5
imp 9210 2076
imp 9211 89
imp 9209 9212
imp 9204 9213
= 323 628
imp 9215 89
all 9216
imp 9217 89
+ 2425 127
= 9219 628
imp 9220 89
imp 9218 9221
imp 9222 89
= 7 628
imp 9224 89
all 9225
imp 9226 89
+ 8208 1
= 9228 628
imp 9229 89
imp 9227 9230
imp 9231 89
= 285 5
imp 4036 89
imp 9233 9234
imp 9235 89
imp 9232 9236
imp 9223 9237
all 9238
= 769 794
imp 9240 89
all 9241
imp 9242 89
+ 6015 17
= 9244 794
imp 9245 89
imp 9243 9246
imp 9247 89
= 7 794
imp 9249 89
all 9250
imp 9251 89
+ 8780 1
= 9253 794
imp 9254 89
imp 9252 9255
imp 9256 89
= 621 5
imp 9258 2076
imp 9259 89
imp 9257 9260
imp 9248 9261
all 9262
all 9263
= 769 827
imp 9265 89
all 9266
imp 9267 89
* 794 127
+ 9269 17
= 9270 827
imp 9271 89
imp 9268 9272
imp 9273 89
= 7 827
imp 9275 89
all 9276
imp 9277 89
+ 8801 1
= 9279 827
imp 9280 89
imp 9278 9281
imp 9282 89
imp 9283 2078
imp 9274 9284
all 9285
all 9286
all 9287
= 2061 1366
imp 9289 89
imp 2059 9290
imp 9291 89
= 2070 1366
imp 9293 89
imp 2069 9294
imp 9295 89
imp 9296 2078
imp 9292 9297
all 9298
all 9299
all 9300
all 9301
spec 2085 285 2822
spec 9302 142 9303
spec 9288 127 9304
spec 9264 5 9305
spec 9239 1 9306
spec 9214 17 9307
mp 9195 9308 2822
mp 9183 9309 2822
mp 2112 2822 2822
intro 9311
intro 9312
mp 9190 9310 9313
intro 9314
dne 9315
subst 9188 5 17 9316 2822
intro 9317
mp 2059 2822 2822
mp 9175 9319 2822
intro 9320
mp 9183 9318 9321
mp 2065 2822 9322
intro 9323
gen 9324
mp 9177 2822 9325
intro 9326
dne 9327
intro 9328
mp 9178 2822 2822
intro 9330
intro 9331
mp 9180 2822 9332
intro 9333
dne 9334
mp 9178 9329 9335
intro 9336
mp 2117 2822 2822
intro 9338
intro 9339
mp 9180 2822 9340
intro 9341
dne 9342
mp 2117 9337 9343
intro 9344
imp 1049 8621
imp 473 9181
imp 9347 89
imp 9346 9348
mp 9347 2822 2822
intro 9350
intro 9351
mp 9349 2822 9352
intro 9353
dne 9354
mp 473 9355 2822
mp 9181 9345 9356
intro 9357
mp 2030 2822 2822
intro 9359
intro 9360
mp 2032 2822 9361
intro 9362
dne 9363
mp 2030 9358 9364
intro 9365
mp 2028 2822 2822
intro 9367
intro 9368
mp 2032 2822 9369
intro 9370
dne 9371
mp 2028 9366 9372
intro 9373
mp 2033 9374 2822
mp 9174 2822 9375
intro 9376
gen 9377
mp 2035 9170 9378
intro 9379
dne 9380
intro 9381
intro 9382
intro 9383
gen 9384
gen 9385
gen 9386
gen 9387
mp 2093 9163 9388
intro 9389
= 285 208
imp 9391 89
all 9392
spec 451 142 2822
= 328 412
imp 9395 89
all 9396
imp 9397 89
= 328 322
imp 9399 89
all 9400
imp 9401 89
= 323 5
imp 9403 89
all 9404
imp 9405 89
imp 9406 361
imp 9402 9407
imp 123 361
imp 332 9409
all 9410
spec 140 51 2822
spec 9411 183 9412
spec 9408 142 9413
imp 112 356
spec 190 0 2822
spec 9415 17 9416
mp 8561 9417 8563
mp 9398 9414 9418
intro 9319
intro 9420
mp 2064 2822 9421
intro 9422
dne 9423
mp 2059 9419 9424
mp 8597 9394 9425
= 142 17
imp 1680 89
imp 9427 9428
imp 9429 89
= 323 6
imp 9431 89
all 9432
imp 9433 89
* 208 142
+ 9435 127
= 9436 621
imp 9437 89
imp 9434 9438
imp 9439 89
* 208 17
+ 9441 5
= 9442 621
imp 9443 89
imp 188 9444
imp 9445 89
= 128 285
imp 9447 89
all 9448
imp 9449 89
= 1460 127
imp 9451 89
all 9452
imp 9453 89
= 1573 5
imp 9455 89
all 9456
imp 9457 89
= 8 621
imp 9459 89
all 9460
imp 9461 89
= 285 1
imp 9462 9463
imp 9458 9464
spec 229 142 2822
spec 9465 17 9466
= 769 183
imp 9468 89
all 9469
imp 9470 89
* 6 127
+ 9472 17
= 9473 628
+ 58 142
= 9475 628
imp 9476 477
imp 9474 9477
imp 9471 9478
= 323 412
imp 9480 89
all 9481
imp 9482 89
* 183 5
+ 9484 127
= 9485 794
* 183 1
+ 9487 285
= 9488 794
imp 9489 219
imp 9486 9490
imp 9483 9491
all 9492
= 2674 322
imp 9494 89
all 9495
imp 9496 89
* 412 5
+ 9498 142
= 9499 827
= 691 827
imp 9501 219
imp 9500 9502
imp 9497 9503
all 9504
all 9505
= 673 1366
= 676 1366
imp 9508 219
imp 9507 9509
imp 671 9510
all 9511
all 9512
all 9513
= 673 1581
= 676 1581
imp 9516 219
imp 9515 9517
imp 671 9518
all 9519
all 9520
all 9521
all 9522
spec 685 621 2822
spec 9523 1 9524
spec 9514 5 9525
spec 9506 127 9526
spec 9493 17 9527
spec 9479 142 9528
mp 188 9529 2822
mp 9443 9530 2822
mp 9437 9531 2822
mp 9454 9467 9532
= 2674 183
imp 9534 89
all 9535
imp 9536 89
* 6 285
+ 9538 142
= 9539 628
+ 58 17
= 9541 628
imp 9542 9462
imp 9540 9543
imp 9537 9544
= 3468 412
imp 9546 89
all 9547
imp 9548 89
+ 9484 285
= 9550 794
+ 9487 127
= 9552 794
imp 9553 219
imp 9551 9554
imp 9549 9555
all 9556
+ 1412 1
= 9558 322
imp 9559 89
all 9560
imp 9561 89
+ 9498 621
= 9563 827
imp 9564 9502
imp 9562 9565
all 9566
all 9567
spec 9514 127 9525
spec 9568 5 9569
spec 9557 142 9570
spec 9545 17 9571
mp 9434 9572 2822
mp 9437 9573 2822
mp 9443 9574 2822
mp 9450 9533 9575
mp 9427 2822 9576
+ 9435 5
= 9436 9578
+ 1 142
= 9580 42
imp 9581 9427
= 4569 13
imp 9583 9233
all 9584
spec 46 127 2822
spec 9585 5 9586
spec 9582 9435 9587
= 9539 1
= 628 1
= 9473 9541
refl 142
law 9592
subst 2773 142 17 9576 9593
refl 9442
law 9595
subst 9591 17 142 9594 9596
= 1 9473
subst 9598 9442 621 2822 9596
subst 9590 9442 9578 9597 9599
subst 9589 621 9578 9600 2822
mp 9579 9588 9601
mp 1680 9577 9602
intro 9603
intro 9604
mp 9443 2822 2822
intro 9606
intro 9607
mp 9445 2822 9608
intro 9609
dne 9610
mp 9443 9605 9611
intro 9612
mp 188 2822 2822
intro 9614
intro 9615
mp 9445 2822 9616
intro 9617
dne 9618
mp 188 9613 9619
intro 9620
+ 1207 17
= 9622 628
imp 9623 89
imp 8543 9624
imp 9625 89
subst 9626 285 208 2822 2822
mp 9446 9621 9627
intro 9628
mp 9437 2822 2822
intro 9630
intro 9631
mp 9439 2822 9632
intro 9633
dne 9634
mp 9437 9629 9635
intro 9636
mp 9434 2822 2822
intro 9638
intro 9639
mp 9439 2822 9640
intro 9641
dne 9642
mp 9434 9637 9643
intro 9644
= 2674 5
imp 9646 89
all 9647
imp 9648 89
* 1 285
+ 9650 142
= 9651 628
imp 9652 89
imp 9649 9653
imp 9654 89
subst 9655 285 208 2822 2822
mp 9440 9645 9656
mp 9430 2822 9657
intro 9658
gen 9659
mp 9393 9426 9660
intro 9661
dne 9662
intro 9663
intro 9664
gen 9665
gen 9666
gen 9667
gen 9668
gen 9669
gen 9670
mp 2086 9390 9671
intro 9672
= 1835 142
imp 9674 89
imp 532 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 361 9683
spec 1847 5 2822
spec 9684 1 9685
spec 5143 1 5144
spec 112 1 2822
mp 112 9687 9688
subst 206 0 1 2822 5149
mp 206 2822 9690
intro 9691
mp 5110 9689 9692
mp 361 9686 9693
imp 8900 89
imp 1049 206
imp 2074 89
all 9697
imp 9698 89
imp 473 9699
imp 9700 89
imp 9696 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
spec 9704 5 2822
imp 2033 9099
imp 2074 9003
all 9709
imp 9109 9029
all 9711
all 9712
spec 2044 127 2822
spec 9713 17 9714
spec 9710 5 9715
spec 9708 1 9716
mp 1839 9717 2822
mp 2040 9707 9718
intro 9719
mp 9706 2822 9720
intro 9721
gen 9722
mp 1841 2822 9723
intro 9724
dne 9725
mp 9695 2822 9726
intro 9727
gen 9728
mp 1844 9694 9729
intro 9730
dne 9731
mp 2053 2822 9732
intro 9733
imp 206 1543
+ 2600 1
= 9736 17
imp 9737 89
imp 349 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 361 9743
imp 9744 89
imp 9735 9745
imp 9746 89
spec 2051 0 2822
intro 5149
mp 9735 2822 9749
spec 5111 1 5112
mp 361 9751 2822
subst 4137 1 0 2822 4211
mp 5109 9752 9753
intro 9754
dne 9755
intro 9756
mp 9744 9750 9757
intro 9758
mp 9747 9748 9759
intro 9760
mp 2053 2822 9761
intro 9762
mp 207 9734 9763
intro 9764
dne 9765
gen 9766
gen 9767
mp 2055 9673 9768
intro 9769
spec 5111 17 5112
= 328 183
imp 9772 89
all 9773
imp 9774 89
imp 201 361
imp 9775 9776
spec 9411 208 9412
spec 9777 17 9778
spec 9415 1 9416
mp 112 9780 9688
mp 356 9779 9781
mp 1838 2822 8572
intro 9783
dne 9784
mp 532 9782 9785
mp 602 9771 9786
subst 1849 17 0 2822 3224
mp 8556 9787 9788
intro 9789
dne 9790
intro 9791
mp 943 2822 9792
spec 2034 1 2822
mp 1839 9794 2822
intro 9795
intro 9796
mp 2037 9793 9797
intro 9798
intro 9799
gen 9800
gen 9801
gen 9802
gen 9803
mp 2045 9770 9804
intro 9805
+ 127 69
+ 0 70
= 9807 9808
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
spec 1932 1 2822
spec 1931 5 9816
+ 142 69
= 9818 9808
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
+ 142 70
= 9807 9826
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
+ 142 163
+ 285 370
= 9834 9835
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
+ 285 163
+ 17 370
= 9843 9844
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
= 9834 9844
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9851 9858
imp 9842 9859
+ 285 1966
= 9861 1977
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
= 9861 1968
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 1975 9875
imp 9868 9876
all 9877
spec 1964 1 2822
spec 1963 5 9879
spec 9878 17 9880
spec 9860 0 9881
+ 127 70
= 9818 9883
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
= 1922 9835
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9851 9897
spec 1987 1 2822
spec 1986 17 9899
spec 9898 5 9900
= 70 285
imp 9902 89
all 9903
imp 9904 89
+ 285 8208
+ 17 1624
= 9906 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 9914 9851
imp 9905 9915
= 370 621
imp 9917 89
all 9918
imp 9919 89
+ 127 8780
+ 17 2327
= 9921 9922
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9929 1975
imp 9920 9930
all 9931
spec 1997 1 2822
spec 1996 127 9933
spec 9932 17 9934
spec 9916 5 9935
mp 2007 2822 2822
intro 9937
intro 9938
mp 2009 2822 9939
intro 9940
dne 9941
mp 606 2822 2822
intro 9943
intro 9944
mp 2006 9942 9945
intro 9946
dne 9947
mp 606 9936 9948
mp 1943 9949 2822
mp 9890 9901 9950
mp 9833 9882 9951
spec 2000 1 2822
spec 1999 17 9953
mp 525 2822 2822
intro 9955
intro 9956
mp 2009 2822 9957
intro 9958
dne 9959
mp 525 9954 9960
mp 9825 9952 9961
mp 9815 9817 9962
mp 397 2822 9963
mp 606 2822 9948
imp 2168 525
imp 481 9966
all 9967
imp 9968 89
imp 9905 9969
imp 9970 89
imp 9971 89
imp 8002 9972
mp 9971 2822 2822
intro 9974
intro 9975
mp 9973 2822 9976
intro 9977
dne 9978
mp 9968 2822 2822
intro 9980
intro 9981
mp 9970 9979 9982
intro 9983
dne 9984
spec 9967 1 9985
+ 285 69
= 9987 9808
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
spec 1931 127 9816
= 9987 9826
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
+ 621 163
= 10003 9835
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
= 10003 9844
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 9851 10017
imp 10010 10018
+ 628 1966
= 10020 1977
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
= 10020 1968
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 1975 10034
imp 10027 10035
all 10036
spec 1963 127 9879
spec 10037 17 10038
spec 10019 0 10039
+ 285 70
= 9818 10041
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
spec 9898 127 9900
= 70 621
imp 10050 89
all 10051
imp 10052 89
= 8781 9922
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
imp 10060 9851
imp 10053 10061
= 370 628
imp 10063 89
all 10064
imp 10065 89
+ 127 8801
+ 17 2967
= 10067 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 10075 1975
imp 10066 10076
all 10077
spec 1996 142 9933
spec 10078 17 10079
spec 10062 127 10080
mp 481 10081 2822
+ 142 1624
= 9906 10083
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
+ 621 8780
= 10091 9922
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
+ 17 8780
+ 621 2327
= 10099 10100
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
imp 10098 10107
+ 17 8801
= 10109 8803
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10075 10116
all 10117
spec 1987 142 2822
spec 10118 127 10119
spec 10108 17 10120
mp 10090 10121 2822
mp 8777 10082 10122
mp 10048 10049 10123
mp 10002 10040 10124
mp 525 9954 2822
mp 9825 10125 10126
mp 9994 9995 10127
mp 606 9986 10128
mp 481 10129 2822
intro 10130
intro 10131
gen 10132
mp 2012 9965 10133
intro 10134
mp 2015 9964 10135
intro 10136
intro 10137
intro 10138
gen 10139
gen 10140
gen 10141
gen 10142
mp 2024 9806 10143
intro 10144
+ 0 1006
= 1967 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
+ 17 8934
= 10154 1923
imp 10155 89
all 10156
imp 10157 89
spec 10151 0 2822
+ 5 8927
= 10160 9808
spec 10156 1 2822
= 10154 1
= 163 1
+ 0 163
= 1 10165
= 10165 1
+ 0 1494
spec 3 1494 2822
= 10165 2
refl 9808
law 10171
subst 10170 70 1494 7988 10172
subst 10167 10168 1494 10169 10173
subst 10166 9808 1494 10174 10172
subst 10164 1494 9808 10175 7988
subst 7987 70 5 2822 7990
subst 2075 70 9808 10176 10177
+ 5 0
add0 5
law 10180
= 10154 25
refl 10160
law 10183
subst 10182 8927 0 8942 10184
subst 10163 10179 5 10181 10185
subst 10163 5 9808 10178 10186
mp 10161 10162 10187
intro 10188
mp 10158 10159 10189
intro 10190
mp 10153 2822 10191
intro 10192
gen 10193
mp 1130 2822 10194
intro 10195
dne 10196
intro 10197
gen 10198
gen 10199
mp 2001 10145 10200
intro 10201
+ 127 1624
= 8769 10203
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
+ 142 2327
= 8781 10211
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
+ 621 8801
+ 285 2967
= 10219 10220
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
* 628 462
+ 285 10228
= 10229 10211
imp 10230 89
all 10231
imp 10232 89
spec 10225 69 2822
* 621 69
+ 142 10235
* 621 70
+ 127 10237
= 10236 10238
spec 10231 70 2822
= 10229 1
* 8206 5
+ 142 10242
* 628 127
* 10244 17
+ 285 10245
= 10246 1
+ 285 8206
= 10248 1
= 8769 1
+ 127 8207
* 10244 5
+ 142 10252
= 10253 1
* 17 621
* 1 10255
+ 10256 127
* 628 163
+ 142 10258
= 1 10259
= 10259 1
+ 127 10256
= 143 9580
spec 15 127 2822
spec 10263 10256 10264
= 10259 143
= 10258 1
* 621 1494
* 628 2586
= 10269 1
* 1 8206
* 5 10244
= 10272 59
* 1 628
= 2327 10274
spec 66 621 2822
spec 10275 17 10276
refl 10271
law 10278
subst 10273 8206 10255 10277 10279
* 4611 17
* 862 1
* 5 2327
= 10282 10283
spec 85 621 7378
spec 10284 17 10285
* 1624 17
* 8780 127
= 10288 1207
spec 10275 1 10276
refl 10287
law 10291
subst 10289 1624 4611 10290 10292
= 1 10288
* 8780 1
* 628 59
= 10295 10296
* 8801 1
* 794 59
= 10298 10299
all 10300
spec 86 621 2822
spec 10301 1 10302
spec 10297 17 10303
subst 10294 10287 10268 10304 10292
subst 10270 10287 10281 10293 10305
subst 10270 10281 10271 10286 10306
subst 10270 10271 10256 10280 10307
= 10258 2327
refl 10237
law 10310
subst 10309 70 1494 7988 10311
subst 10267 10268 10256 10308 10312
refl 10238
law 10314
subst 10266 10237 10256 10313 10315
subst 10261 10262 10257 10265 10316
subst 10260 10238 10257 10317 10315
= 10253 143
= 10252 1
* 10255 1
* 5908 5
= 10322 1
* 17 4611
* 127 862
= 10325 1
* 1494 621
spec 8354 621 8355
* 70 621
* 163 628
= 10330 10274
refl 10329
law 10332
subst 10331 70 1494 7988 10333
= 1 10330
spec 7394 621 8366
subst 10335 10329 10324 10336 10333
subst 10326 10329 10327 10334 10337
subst 10326 10327 10256 10328 10338
* 17 1624
* 127 8780
= 10341 370
refl 10340
law 10343
subst 10342 1624 4611 10290 10344
* 5908 1
* 127 2327
= 10346 10347
spec 8364 621 8365
spec 10348 1 10349
subst 10323 10340 10324 10345 10350
subst 10323 10324 10256 10339 10351
= 10252 64
refl 8207
law 10354
subst 10353 8206 10255 10277 10355
subst 10320 10321 10256 10352 10356
refl 10251
law 10358
subst 10319 8207 10256 10357 10359
subst 10254 10262 10257 10265 10360
subst 10254 10257 10238 10318 10361
+ 142 64
= 8769 10363
= 1 10244
refl 8206
law 10366
subst 10365 8206 285 2822 10367
refl 1936
law 10369
subst 10364 285 8206 10368 10370
subst 10250 10251 10238 10362 10371
subst 10249 1936 10238 10372 2822
+ 285 1494
= 10246 10374
refl 10243
law 10376
subst 10375 8206 285 2822 10377
subst 10247 1935 10238 10373 10378
* 5 10255
+ 10380 142
= 1 10246
+ 142 10380
spec 4615 10380 4616
= 10246 1460
= 10245 1
* 10255 5
* 5908 17
= 10388 1
* 17 1137
* 127 4743
= 10391 1
* 7374 621
= 8345 8371
spec 7395 17 7396
spec 10394 621 10395
* 69 621
* 462 628
= 10398 10274
refl 10397
law 10400
subst 10399 69 7374 7873 10401
= 1 10398
= 1352 8334
spec 8364 5 8365
spec 10404 621 10405
subst 10403 10397 10390 10406 10401
subst 10392 10397 10393 10402 10407
subst 10392 10393 10380 10396 10408
* 17 8208
* 628 17
* 127 10411
= 10412 370
spec 10275 5 10276
refl 10410
law 10415
subst 10413 8208 1137 10414 10416
spec 10348 5 10349
subst 10389 10410 10390 10417 10418
subst 10389 10390 10380 10409 10419
= 10245 1494
refl 10242
law 10422
subst 10421 8206 10255 10277 10423
subst 10386 10387 10380 10420 10424
subst 10385 10242 10380 10425 10377
subst 10247 10383 10381 10384 10426
subst 10382 10243 10381 10427 10377
= 10229 1460
= 10228 1
* 621 7374
* 628 2188
= 10432 1
* 5 8206
* 17 10244
= 10435 70
refl 10434
law 10437
subst 10436 8206 10255 10277 10438
* 1137 17
* 4743 1
* 17 2327
= 10441 10442
spec 7395 621 7396
spec 10443 17 10444
* 8208 17
* 10411 127
= 10447 1207
refl 10446
law 10449
subst 10448 8208 1137 10414 10450
= 1 10447
* 10411 1
* 628 70
= 10453 10454
spec 10301 5 10302
spec 10455 17 10456
subst 10452 10446 10431 10457 10450
subst 10433 10446 10440 10451 10458
subst 10433 10440 10434 10445 10459
subst 10433 10434 10380 10439 10460
= 10228 2327
refl 10235
law 10463
subst 10462 69 7374 7873 10464
subst 10430 10431 10380 10461 10465
refl 10236
law 10467
subst 10429 10235 10380 10466 10468
subst 10241 10383 10381 10384 10469
subst 10241 10381 10243 10428 10470
subst 10241 10243 10238 10379 10471
mp 10239 10240 10472
intro 10473
mp 10233 10234 10474
intro 10475
mp 10227 2822 10476
intro 10477
gen 10478
mp 1939 2822 10479
intro 10480
dne 10481
mp 10218 2822 10482
intro 10483
gen 10484
mp 1942 2822 10485
intro 10486
dne 10487
mp 10210 2822 10488
intro 10489
gen 10490
mp 1991 2822 10491
intro 10492
dne 10493
intro 10494
intro 10495
gen 10496
gen 10497
gen 10498
gen 10499
mp 1998 10202 10500
intro 10501
spec 8775 1 2822
= 1968 1967
spec 8763 5 2822
+ 142 4316
= 1 10506
refl 1967
law 10508
subst 10507 1967 1968 2822 10509
mp 10504 10505 10510
intro 10511
mp 8765 10503 10512
intro 10513
mp 8777 2822 10514
intro 10515
gen 10516
mp 1971 2822 10517
intro 10518
dne 10519
mp 8768 2822 10520
intro 10521
gen 10522
mp 1974 2822 10523
intro 10524
dne 10525
intro 10526
gen 10527
gen 10528
gen 10529
mp 1988 10502 10530
intro 10531
= 9906 10203
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
= 10091 10211
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
+ 628 8801
= 10547 10220
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
+ 794 7088
+ 621 3078
= 10555 10556
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
* 794 148
+ 628 10564
= 10565 10220
imp 10566 89
all 10567
imp 10568 89
spec 10561 150 2822
* 628 150
+ 621 10571
* 628 25
+ 142 10573
= 10572 10574
spec 10567 25 2822
= 10565 1
+ 621 10244
+ 10578 8780
* 794 142
+ 628 10580
* 794 17
+ 10581 10582
= 10583 1
+ 285 10411
+ 10585 8780
+ 621 9269
+ 10587 10582
= 10588 1
+ 8781 10411
+ 621 10582
+ 10591 9269
= 10592 1
+ 10211 10411
+ 285 8801
+ 10595 9269
= 10596 1
+ 4743 142
+ 10274 10598
* 794 150
+ 285 10600
= 1 10601
= 10601 1
+ 10274 4743
+ 142 10604
+ 1051 4760
+ 285 10606
= 10607 1
+ 142 4743
+ 10274 10609
+ 285 4760
+ 1051 10611
+ 1051 1
= 10612 10613
spec 4615 4743 4616
refl 10610
law 10616
subst 10614 10609 10598 10615 10617
+ 285 10613
+ 1051 1460
= 10619 10620
+ 621 8
+ 5 1573
= 10622 10623
all 10624
spec 34 142 2822
spec 10625 10274 10626
spec 10621 4743 10627
subst 10608 10610 10599 10618 10628
= 10601 1460
= 10600 1
* 628 42
+ 5 127
* 794 10633
= 10634 1
+ 2327 10411
+ 8801 9269
= 10637 1
+ 10274 10411
+ 1051 9269
= 10640 10613
* 1 794
= 2967 10642
spec 66 628 2822
spec 10643 17 10644
refl 10639
law 10646
subst 10641 10411 4743 10645 10647
+ 1 9269
= 10637 10649
spec 10643 1 10644
refl 10636
law 10652
subst 10650 2327 10274 10651 10653
subst 10638 10639 10604 10648 10654
* 794 8
+ 8801 2967
= 10656 10657
* 827 8
+ 7088 3078
= 10659 10660
all 10661
spec 74 628 2822
spec 10662 1 10663
spec 10658 17 10664
subst 10635 10636 10604 10655 10665
= 10600 2967
spec 5440 1 5441
refl 10573
law 10669
subst 10667 25 42 10668 10670
subst 10631 10632 10604 10666 10671
refl 10574
law 10673
subst 10630 10573 10604 10672 10674
subst 10603 10605 10599 10629 10675
subst 10602 10574 10599 10676 10674
+ 10274 142
+ 10678 4743
+ 1051 285
+ 10680 4760
= 10681 1
+ 10680 1
= 10683 10620
* 17 827
+ 10685 5
+ 10686 1
+ 10685 8
= 10687 10688
all 10689
spec 23 10274 2822
spec 10690 142 10691
spec 10684 4743 10692
subst 10682 10610 10599 10618 10693
+ 10678 10411
+ 10680 9269
= 10696 10683
refl 10695
law 10698
subst 10697 10411 4743 10645 10699
= 10596 10649
= 10595 1
+ 142 10274
spec 4615 10274 4616
= 10595 1460
refl 10211
law 10706
subst 10705 2327 10274 10651 10707
subst 10702 10703 10678 10704 10708
refl 10594
law 10710
subst 10701 10211 10678 10709 10711
subst 10597 10695 10679 10700 10712
subst 10597 10679 10599 10694 10713
subst 10597 10599 10574 10677 10714
= 10592 10649
refl 10590
law 10717
subst 10716 8781 10211 2822 10718
subst 10593 10594 10574 10715 10719
+ 4743 285
+ 862 10721
= 1 10592
+ 862 285
+ 10724 4743
* 17 794
+ 10726 621
+ 10727 4760
= 10728 1
+ 285 4743
+ 862 10730
+ 621 4760
+ 10726 10732
+ 10726 1
= 10733 10734
spec 4584 4743 4585
refl 10731
law 10737
subst 10735 10730 10721 10736 10738
+ 10727 1
+ 10726 1573
= 10740 10741
* 127 827
+ 10743 5
+ 10744 1
+ 10743 8
= 10745 10746
all 10747
spec 23 862 2822
spec 10748 285 10749
spec 10742 4743 10750
subst 10729 10731 10722 10739 10751
+ 10724 10411
+ 10727 9269
= 10754 10740
refl 10753
law 10756
subst 10755 10411 4743 10645 10757
= 10591 1
+ 285 862
spec 4584 862 4585
= 10591 1573
spec 10643 5 10644
refl 8781
law 10764
subst 10762 8780 862 10763 10765
subst 10759 10760 10724 10761 10766
subst 10716 8781 10724 10767 10718
subst 10593 10753 10725 10758 10768
subst 10593 10725 10722 10752 10769
subst 10723 10590 10722 10770 10718
+ 10721 862
+ 4760 621
+ 10773 10726
= 10774 1
+ 4743 10724
+ 4760 10734
+ 4760 1
+ 10726 10778
= 10777 10779
+ 4800 8
+ 4800 1
+ 5 10782
= 10781 10783
all 10784
spec 34 4743 2822
spec 10785 862 10786
spec 10780 285 10787
+ 4743 10760
+ 621 10726
+ 4760 10790
= 10791 10778
refl 10789
law 10793
subst 10792 10760 10724 10761 10794
+ 10773 1
+ 4760 1573
= 10796 10797
+ 4800 5
+ 10799 1
= 10800 10781
all 10801
spec 23 4743 2822
spec 10802 285 10803
spec 10798 862 10804
subst 10775 10789 10776 10795 10805
subst 10775 10776 10722 10788 10806
+ 10721 8780
+ 10773 10582
= 10809 10796
refl 10808
law 10811
subst 10810 8780 862 10763 10812
+ 1 10582
= 10588 10814
= 10587 1
= 10587 1573
refl 10585
law 10818
subst 10817 10411 4743 10645 10819
subst 10816 10730 10721 10736 10820
refl 10586
law 10822
subst 10815 10585 10721 10821 10823
subst 10589 10808 10772 10813 10824
subst 10589 10772 10722 10807 10825
subst 10589 10722 10590 10771 10826
subst 10589 10590 10574 10720 10827
= 10583 10814
refl 10579
law 10830
subst 10829 10578 10585 2822 10831
subst 10584 10586 10574 10828 10832
+ 5908 621
+ 862 10834
= 1 10583
+ 10834 862
* 142 794
+ 10838 628
+ 10839 10726
= 10840 1
+ 862 621
+ 5908 10842
+ 10838 10734
+ 10838 1
+ 10726 10845
= 10844 10846
* 285 827
+ 10848 8
+ 10848 1
+ 5 10850
= 10849 10851
all 10852
spec 34 5908 2822
spec 10853 862 10854
spec 10847 621 10855
+ 621 862
+ 5908 10857
+ 628 10726
+ 10838 10859
= 10860 10845
+ 1 628
= 2282 10862
spec 15 621 2822
spec 10863 862 10864
refl 10858
law 10866
subst 10861 10857 10842 10865 10867
+ 10839 1
+ 10838 2282
= 10869 10870
+ 10848 5
+ 10872 1
= 10873 10849
all 10874
spec 23 5908 2822
spec 10875 621 10876
spec 10871 862 10877
subst 10841 10858 10843 10868 10878
subst 10841 10843 10835 10856 10879
+ 10834 8780
+ 10839 10582
= 10882 10869
refl 10881
law 10884
subst 10883 8780 862 10763 10885
= 10581 1
+ 621 5908
spec 10863 5908 10864
= 10581 2282
spec 10643 127 10644
refl 10578
law 10892
subst 10890 10244 5908 10891 10893
subst 10887 10888 10834 10889 10894
subst 10829 10578 10834 10895 10831
subst 10584 10881 10837 10886 10896
subst 10584 10837 10835 10880 10897
subst 10836 10579 10835 10898 10831
+ 862 5908
+ 621 10900
+ 10726 10838
+ 628 10902
= 10903 1
+ 862 10888
+ 628 10838
+ 10726 10906
= 10907 10734
refl 10905
law 10909
subst 10908 10888 10834 10889 10910
+ 628 10734
+ 10726 2282
= 10912 10913
+ 794 8
+ 5 2916
= 10915 10916
all 10917
spec 34 621 2822
spec 10918 862 10919
spec 10914 5908 10920
subst 10904 10905 10835 10911 10921
= 10565 2282
= 10564 1
* 628 10633
+ 17 142
* 794 10926
= 10927 1
+ 8780 10244
+ 10582 10580
= 10930 1
+ 862 10244
+ 10726 10580
= 10933 10734
refl 10932
law 10935
subst 10934 10244 5908 10891 10936
+ 1 10580
= 10930 10938
refl 10929
law 10940
subst 10939 8780 862 10763 10941
subst 10931 10932 10900 10937 10942
* 794 25
+ 10582 2967
= 10944 10945
spec 10662 5 10663
spec 10946 127 10947
subst 10928 10929 10900 10943 10948
= 10564 2967
spec 10263 5 10264
refl 10571
law 10952
subst 10950 150 10633 10951 10953
subst 10924 10925 10900 10949 10954
refl 10572
law 10956
subst 10923 10571 10900 10955 10957
subst 10577 10901 10835 10922 10958
subst 10577 10835 10579 10899 10959
subst 10577 10579 10574 10833 10960
mp 10575 10576 10961
intro 10962
mp 10569 10570 10963
intro 10964
mp 10563 2822 10965
intro 10966
gen 10967
mp 10214 2822 10968
intro 10969
dne 10970
mp 10554 2822 10971
intro 10972
gen 10973
mp 10217 2822 10974
intro 10975
dne 10976
mp 10546 2822 10977
intro 10978
gen 10979
mp 1939 2822 10980
intro 10981
dne 10982
mp 10539 2822 10983
intro 10984
gen 10985
mp 1942 2822 10986
intro 10987
dne 10988
intro 10989
intro 10990
gen 10991
gen 10992
gen 10993
gen 10994
mp 1965 10532 10995
intro 10996
+ 127 161
= 1006 10998
imp 10999 89
all 11000
imp 11001 89
= 1006 161
imp 11003 89
all 11004
imp 11005 89
+ 142 5
= 1399 11007
imp 11008 89
all 11009
imp 11010 89
= 1399 142
imp 11012 89
all 11013
imp 11014 89
imp 11011 11015
imp 1403 11016
= 1624 18
imp 11018 89
all 11019
imp 11020 89
= 1624 17
imp 11022 89
all 11023
imp 11024 89
imp 11021 11025
imp 1667 11026
all 11027
spec 1920 127 2822
spec 11028 17 11029
spec 11017 163 11030
= 163 163
spec 11004 5 2822
refl 163
law 11034
mp 11032 11033 11035
intro 11036
mp 11006 11031 11037
= 370 1922
spec 11000 1 2822
= 1966 1
= 1 10998
refl 1922
law 11043
subst 11042 1922 1923 2822 11044
+ 0 1966
= 1 11046
= 11046 1
+ 0 1207
spec 3 1207 2822
= 11046 2
refl 1923
law 11052
subst 11051 370 1207 7427 11053
subst 11048 11049 1207 11050 11054
subst 11047 1923 1207 11055 11053
subst 11041 1207 1923 11056 7427
subst 11041 1923 1922 11045 11057
mp 11039 11040 11058
intro 11059
mp 11002 11038 11060
mp 1992 2822 11061
intro 11062
gen 11063
mp 1926 2822 11064
intro 11065
dne 11066
mp 374 2822 11067
intro 11068
gen 11069
mp 1929 2822 11070
intro 11071
dne 11072
intro 11073
gen 11074
gen 11075
mp 1933 10997 11076
intro 11077
+ 5 17
= 370 11079
imp 11080 89
all 11081
imp 11082 89
= 1006 17
imp 11084 89
all 11085
imp 11086 89
= 1006 18
imp 11088 89
all 11089
imp 11090 89
imp 11091 1010
imp 11087 11092
= 1399 18
imp 11094 89
all 11095
imp 11096 89
imp 11097 1403
imp 1505 11098
all 11099
spec 1915 17 2822
spec 11100 1 11101
spec 11093 5 11102
mp 1096 11103 2822
spec 9062 1 9063
subst 1010 8 13 11105 2822
mp 11083 11104 11106
intro 11107
intro 11108
gen 11109
gen 11110
gen 11111
mp 1921 11078 11112
intro 11113
= 1006 2381
imp 11115 89
all 11116
= 1399 127
imp 11118 89
all 11119
imp 11120 89
+ 6080 1
= 11122 142
imp 11123 89
all 11124
imp 11125 89
spec 102 142 2822
subst 1667 0 17 9788 11127
intro 11128
= 128 0
imp 11130 89
all 11131
imp 11132 89
spec 1823 17 2822
+ 127 142
+ 11135 1
+ 0 142
= 11136 11137
imp 11138 89
all 11139
imp 11140 89
+ 11007 1
+ 0 5
= 11142 11143
imp 11144 89
all 11145
imp 11146 89
= 143 0
imp 11148 89
all 11149
imp 11150 89
imp 11147 11151
+ 584 1
= 11153 18
imp 11154 89
all 11155
imp 11156 89
= 1460 17
imp 11158 89
all 11159
imp 11160 89
imp 11157 11161
all 11162
spec 181 17 2822
spec 11163 0 11164
spec 11152 127 11165
= 11122 11137
imp 11167 89
all 11168
imp 11169 89
= 11136 6080
imp 11171 89
all 11172
imp 11173 89
+ 142 285
+ 11175 1
= 11176 6202
imp 11177 89
all 11178
imp 11179 89
+ 6202 1
= 11181 5
imp 11182 89
all 11183
imp 11184 89
= 11176 5
imp 11186 89
all 11187
imp 11188 89
imp 11185 11189
imp 11180 11190
+ 0 127
+ 285 621
+ 11193 1
= 11194 17
imp 11195 89
all 11196
imp 11197 89
= 11194 5
imp 11199 89
all 11200
imp 11201 89
imp 123 11202
imp 11198 11203
all 11204
+ 17 127
spec 140 11206 2822
spec 11205 2381 11207
spec 11191 11192 11208
= 11206 2381
= 11135 1
imp 11211 11189
spec 125 11206 2822
spec 11212 2381 11213
spec 10263 17 10264
refl 2381
law 11216
subst 6081 2381 11206 11215 11217
mp 11210 11214 11218
mp 11174 11209 11219
= 143 11137
imp 11221 89
all 11222
imp 11223 89
= 11181 285
imp 11225 89
all 11226
imp 11227 89
= 1460 5
imp 11229 89
all 11230
imp 11231 89
imp 11232 11185
imp 11228 11233
+ 621 285
+ 11235 1
= 11236 17
imp 11237 89
all 11238
imp 11239 89
= 11236 5
imp 11241 89
all 11242
imp 11243 89
imp 123 11244
imp 11240 11245
all 11246
spec 140 2381 2822
spec 11247 127 11248
spec 11234 11192 11249
mp 11126 11250 2822
= 127 11192
= 142 1
imp 11253 11232
spec 125 127 2822
spec 11254 11192 11255
= 1 11137
spec 3 127 2822
refl 11192
law 11259
subst 11257 11192 127 11258 11260
mp 11252 11256 11261
mp 11224 11251 11262
mp 11170 11220 11263
mp 11141 11166 11264
mp 11133 11134 11265
mp 942 11129 11266
intro 11267
= 9205 142
imp 11269 89
all 11270
imp 11271 89
= 11122 1934
imp 11273 89
all 11274
imp 11275 89
= 11181 8206
imp 11277 89
all 11278
imp 11279 89
+ 8206 1
= 11281 5
imp 11282 89
all 11283
imp 11284 89
imp 11285 11185
imp 11280 11286
spec 11247 1006 11248
spec 11287 127 11288
= 2381 1006
= 6080 1
imp 11291 11185
spec 125 2381 2822
spec 11292 1006 11293
= 1 1934
refl 1006
law 11296
subst 11295 1006 2381 2822 11297
mp 11290 11294 11298
mp 11276 11289 11299
= 8992 142
imp 11301 89
all 11302
imp 11303 89
= 9205 4316
imp 11305 89
all 11306
imp 11307 89
= 11281 7203
imp 11309 89
all 11310
imp 11311 89
+ 7203 1
= 11313 5
imp 11314 89
all 11315
imp 11316 89
imp 11317 11285
imp 11312 11318
+ 10244 1
= 11320 17
imp 11321 89
all 11322
imp 11323 89
= 11320 5
imp 11325 89
all 11326
imp 11327 89
imp 123 11328
imp 11324 11329
all 11330
spec 140 1006 2822
spec 11331 1966 11332
spec 11319 127 11333
= 1460 285
imp 11335 89
all 11336
imp 11337 89
= 1573 621
imp 11339 89
all 11340
imp 11341 89
= 11281 8208
imp 11343 89
all 11344
imp 11345 89
imp 123 11346
imp 11342 11347
= 2282 628
imp 11349 89
all 11350
imp 11351 89
+ 10411 1
= 11353 8780
imp 11354 89
all 11355
imp 11356 89
imp 123 11357
imp 11352 11358
all 11359
= 2916 127
imp 11361 89
all 11362
imp 11363 89
+ 10582 1
= 11365 163
imp 11366 89
all 11367
imp 11368 89
imp 123 11369
imp 11364 11370
all 11371
all 11372
spec 172 142 2822
spec 11373 142 11374
spec 11360 1 11375
spec 11348 5 11376
spec 107 142 2822
mp 11338 11377 11378
imp 401 393
spec 221 5 2822
spec 11380 1 11381
mp 215 11382 2822
mp 219 11379 11383
mp 11308 11334 11384
= 1966 127
= 4316 1
imp 11387 11317
spec 125 1966 2822
spec 11388 127 11389
mp 11386 11390 2822
mp 11304 11385 11391
mp 11272 11300 11392
mp 11126 11268 11393
mp 11121 2822 11394
intro 11395
= 1624 142
imp 11397 89
all 11398
imp 11399 89
spec 11398 1 2822
= 8761 6080
+ 1 8208
= 11403 9580
= 8208 142
imp 11404 11405
+ 1 10411
= 11407 13
= 10411 5
imp 11408 11409
all 11410
spec 46 1399 2822
spec 11411 127 11412
spec 11406 142 11413
= 9906 1
+ 4316 1399
+ 7203 8208
= 11417 1
* 285 25
* 621 150
= 11420 1
= 11420 1624
refl 11419
law 11423
subst 11422 25 5 2822 11424
subst 11421 1934 6080 2822 11425
= 1 11420
* 621 128
+ 7203 1624
= 11428 11429
* 628 8
+ 8780 2327
= 11431 11432
all 11433
spec 74 285 2822
spec 11434 17 11435
spec 11430 1 11436
subst 11427 11419 11416 11437 11424
subst 11418 11419 6080 11426 11438
= 9906 11403
= 1 7203
refl 4316
law 11442
subst 11441 4316 142 2822 11443
refl 8761
law 11445
subst 11440 142 4316 11444 11446
subst 11415 11416 6080 11439 11447
mp 11402 11414 11448
mp 11118 11401 11449
intro 11450
mp 11400 2822 11451
intro 11452
gen 11453
mp 122 2822 11454
intro 11455
dne 11456
mp 11121 2822 11457
intro 11458
mp 215 11396 11459
intro 11460
dne 11461
mp 11121 2822 11462
intro 11463
gen 11464
mp 11117 2822 11465
intro 11466
dne 11467
mp 11087 2822 11468
intro 11469
gen 11470
mp 373 2822 11471
intro 11472
dne 11473
intro 11474
intro 11475
gen 11476
gen 11477
gen 11478
mp 1916 11114 11479
intro 11480
mp 1891 2822 2822
intro 11482
intro 11483
mp 1893 2822 11484
intro 11485
dne 11486
mp 397 2822 2822
intro 11488
intro 11489
mp 1890 11487 11490
intro 11491
dne 11492
mp 397 2822 11493
mp 1893 2822 9957
intro 11495
dne 11496
mp 525 2822 11497
imp 606 525
imp 481 11499
all 11500
imp 11501 89
imp 2828 11502
imp 11503 89
imp 11504 89
imp 8002 11505
mp 11504 2822 2822
intro 11507
intro 11508
mp 11506 2822 11509
intro 11510
dne 11511
mp 11501 2822 2822
intro 11513
intro 11514
mp 11503 11512 11515
intro 11516
dne 11517
spec 11500 1 11518
mp 606 11519 2822
mp 525 11520 2822
intro 11521
intro 11522
gen 11523
mp 1897 11498 11524
intro 11525
mp 1900 11494 11526
intro 11527
intro 11528
gen 11529
gen 11530
gen 11531
mp 1907 11481 11532
intro 11533
imp 1862 89
all 11535
imp 11536 89
imp 8985 89
all 11538
imp 11539 89
spec 11538 1 2822
imp 2033 8985
imp 2074 9015
all 11543
imp 9109 9041
all 11545
all 11546
spec 1866 127 2822
spec 11547 17 11548
spec 11544 5 11549
spec 11542 1 11550
mp 1839 11551 2822
mp 1862 11541 11552
intro 11553
mp 11540 2822 11554
intro 11555
gen 11556
mp 1841 2822 11557
intro 11558
dne 11559
mp 11537 2822 11560
intro 11561
gen 11562
mp 1844 9694 11563
intro 11564
dne 11565
mp 1883 2822 11566
intro 11567
= 5 5
imp 206 11569
+ 59 17
= 11571 17
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 201 11576
imp 11577 89
imp 361 11578
imp 11579 89
imp 11570 11580
imp 11581 89
spec 1881 5 2822
intro 5160
mp 11570 2822 11584
mp 11579 11585 9757
intro 11586
mp 11582 11583 11587
intro 11588
mp 1883 2822 11589
intro 11590
mp 207 11568 11591
intro 11592
dne 11593
gen 11594
gen 11595
mp 1885 11534 11596
intro 11597
mp 1850 2822 9792
mp 532 2822 9785
spec 1853 5 2822
mp 1838 2822 9124
intro 11602
dne 11603
mp 1836 11601 11604
intro 11605
mp 1855 11600 11606
intro 11607
intro 11608
mp 1859 11599 11609
intro 11610
intro 11611
gen 11612
gen 11613
gen 11614
gen 11615
mp 1867 11598 11616
intro 11617
spec 451 1 2822
mp 361 11619 2822
imp 8894 89
all 11621
imp 11622 89
imp 8907 89
all 11624
imp 11625 89
subst 1037 5 208 2822 5160
= 7 183
imp 11628 89
all 11629
imp 11630 89
+ 9487 5
= 11632 142
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
imp 11631 11637
imp 11638 89
imp 11639 89
all 11640
spec 429 1 2822
spec 428 17 11642
+ 9498 1
= 11644 285
imp 11645 89
imp 8527 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
= 7 667
imp 11655 89
all 11656
imp 11657 89
+ 672 1
= 11659 621
imp 11660 89
imp 11658 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
spec 11667 1 2822
imp 690 11634
imp 11671 89
spec 11649 5 2822
mp 690 2822 2822
mp 11633 11674 2822
intro 11675
mp 11672 11673 11676
intro 11677
mp 11651 11670 11678
intro 11679
mp 11669 2822 11680
intro 11681
gen 11682
mp 11635 2822 11683
intro 11684
dne 11685
intro 11686
mp 11636 2822 2822
intro 11688
intro 11689
mp 11638 2822 11690
intro 11691
dne 11692
mp 11636 11687 11693
intro 11694
mp 11631 2822 2822
intro 11696
intro 11697
mp 11638 2822 11698
intro 11699
dne 11700
mp 11631 11695 11701
intro 11702
mp 11639 11703 2822
mp 11654 2822 11704
intro 11705
gen 11706
mp 11641 11643 11707
intro 11708
dne 11709
subst 11626 208 5 11627 11710
mp 11623 2822 11711
intro 11712
gen 11713
mp 211 11620 11714
intro 11715
dne 11716
intro 11717
gen 11718
gen 11719
mp 1848 11618 11720
intro 11721
mp 102 2822 8309
spec 92 1 2822
mp 92 2822 11724
intro 2822
intro 11726
gen 11727
mp 1827 11725 11728
intro 11729
mp 1830 11723 11730
intro 11731
gen 11732
mp 1834 11722 11733
intro 11734
spec 229 1 2822
spec 228 0 11736
mp 1822 11737 2822
mp 112 11738 9688
intro 11739
gen 11740
mp 1824 11735 11741
intro 11742
= 8 51
imp 11744 89
all 11745
imp 11746 89
imp 11747 89
imp 1721 89
spec 1784 1 2822
spec 1783 51 11750
spec 125 1 2822
spec 124 51 11752
spec 1722 1 2822
mp 1721 11754 2822
mp 1035 11753 11755
mp 11747 2822 11756
intro 11757
mp 11749 11751 11758
mp 1818 2822 11759
intro 11760
spec 1791 1 2822
spec 1790 51 11762
mp 11747 11763 2822
mp 1818 2822 11764
intro 11765
mp 11748 11761 11766
intro 11767
dne 11768
gen 11769
mp 1819 11743 11770
intro 11771
imp 1493 1082
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 1092 1404
imp 1365 11778
imp 11779 89
imp 11777 11780
imp 11781 89
imp 11782 89
imp 1466 11783
imp 11784 89
imp 11785 89
imp 1465 11786
imp 11787 89
imp 11788 1465
imp 1679 1641
all 11790
imp 2659 2507
all 11792
all 11793
spec 1571 127 2822
spec 11794 17 11795
spec 11791 5 11796
spec 11789 1 11797
mp 1022 11798 2822
mp 939 11799 2822
mp 940 2822 11800
intro 11801
gen 11802
mp 1024 2822 11803
intro 11804
dne 11805
intro 11806
gen 11807
intro 11808
gen 11809
gen 11810
mp 1792 11772 11811
intro 11812
imp 939 1543
imp 942 1543
= 1207 127
imp 11816 89
imp 4550 11817
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
imp 1992 89
imp 1005 11823
imp 1004 11824
imp 11825 89
imp 11822 11826
imp 11827 89
imp 11828 89
imp 11815 11829
imp 11830 89
imp 11831 89
imp 11814 11832
imp 11833 89
imp 1464 1543
imp 1049 1543
imp 269 1382
all 11837
all 11838
imp 11839 1168
imp 11840 89
imp 11841 89
imp 265 11842
imp 11843 89
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11850 1082
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
imp 11855 11780
imp 11856 89
imp 11857 89
imp 11836 11858
imp 11859 89
imp 11860 89
imp 11835 11861
imp 11862 89
imp 11863 942
imp 1517 11864
imp 2280 1579
= 1207 621
imp 11867 89
imp 4035 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
= 2327 127
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 2281 11878
imp 2268 11879
imp 11880 89
imp 11873 11881
imp 11882 89
imp 11883 89
imp 11866 11884
imp 11885 89
imp 11886 89
imp 5357 11887
imp 11888 89
imp 2731 9210
imp 11889 11890
all 11891
all 11892
imp 6260 7566
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
= 2967 127
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
imp 2966 11903
imp 2965 11904
imp 11905 89
imp 11898 11906
imp 11907 89
imp 11908 89
imp 6246 11909
imp 11910 89
imp 11911 89
imp 6245 11912
imp 11913 89
imp 2983 1680
imp 11914 11915
all 11916
all 11917
all 11918
imp 4759 1613
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
imp 1623 6295
imp 3076 11925
imp 11926 89
imp 11924 11927
imp 11928 89
imp 11929 89
imp 1580 11930
imp 11931 89
imp 11932 89
imp 4742 11933
imp 11934 89
imp 3065 1658
imp 11936 89
imp 11937 89
all 11938
imp 11939 89
imp 1623 3083
imp 3076 11941
imp 11942 89
imp 11940 11943
imp 11944 89
imp 11945 89
imp 1642 11946
imp 11947 89
imp 11948 89
imp 3032 11949
imp 11950 89
imp 11951 1680
imp 11935 11952
all 11953
all 11954
all 11955
all 11956
spec 1687 127 2822
spec 11957 17 11958
spec 11919 5 11959
spec 11893 1 11960
spec 1683 0 11961
spec 11865 17 11962
mp 1022 11963 2822
mp 11814 2822 9749
mp 11815 2822 9749
imp 4420 309
imp 11967 89
imp 11968 89
imp 265 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
* 51 17
= 11978 17
imp 11979 89
imp 11977 11980
imp 11981 89
spec 11820 51 2822
spec 320 127 2822
mp 11977 2822 11984
spec 56 17 2822
mp 11979 11985 11986
intro 11987
mp 11982 11983 11988
intro 11989
mp 11822 2822 11990
mp 11825 11991 11727
intro 11992
mp 11828 11966 11993
intro 11994
mp 11831 11965 11995
intro 11996
mp 11834 11964 11997
mp 940 2822 11998
intro 11999
gen 12000
mp 1024 2822 12001
intro 12002
dne 12003
intro 12004
gen 12005
intro 12006
gen 12007
gen 12008
mp 1785 11813 12009
intro 12010
imp 1656 1082
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 1092 1668
imp 1622 12017
imp 12018 89
imp 12016 12019
imp 12020 89
imp 12021 89
imp 1050 12022
imp 12023 89
imp 12024 89
imp 1641 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 1849
= 52 17
imp 12032 89
imp 5717 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
= 1006 51
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 2462 12043
imp 1004 12044
imp 12045 89
imp 12038 12046
imp 12047 89
imp 12048 89
imp 4003 12049
imp 12050 89
imp 12051 89
imp 5705 12052
imp 12053 89
imp 1464 1049
imp 942 1049
imp 1439 995
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
imp 12061 1761
imp 12062 89
imp 12063 89
imp 12056 12064
imp 12065 89
imp 12066 89
imp 12055 12067
imp 12068 89
imp 2537 2751
all 12070
imp 12069 12071
imp 2954 2487
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 12077 6002
imp 12078 89
imp 12079 89
imp 2718 12080
imp 12081 89
imp 12082 89
imp 2921 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 12088 1037
all 12089
imp 12027 12090
all 12091
imp 11951 89
all 12093
imp 12094 89
imp 12095 1037
all 12096
imp 2659 12097
all 12098
all 12099
spec 1697 127 2822
spec 12100 5 12101
spec 12092 17 12102
spec 12072 51 12103
imp 206 1049
imp 1439 1726
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
= 1399 51
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
imp 207 12115
imp 1365 12116
imp 12117 89
imp 12110 12118
imp 12119 89
imp 12120 89
imp 12105 12121
imp 12122 89
imp 12123 89
imp 12055 12124
imp 12125 89
imp 5717 12126
imp 1365 12127
imp 1656 1726
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
= 1624 51
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
imp 207 12138
imp 1622 12139
imp 12140 89
imp 12133 12141
imp 12142 89
imp 12143 89
imp 1724 12144
imp 12145 89
imp 12146 89
imp 1641 12147
imp 12148 89
imp 5949 12149
imp 1622 12150
all 12151
spec 1751 127 2822
spec 12152 17 12153
spec 12128 5 12154
mp 1004 12155 2822
mp 1242 12156 2822
mp 12054 12104 12157
spec 12031 1 12158
mp 1772 12159 2822
intro 12160
intro 12161
gen 12162
gen 12163
intro 12164
gen 12165
gen 12166
mp 1779 12011 12167
intro 12168
imp 739 7052
imp 1004 12170
spec 7057 17 7058
spec 12171 51 12172
mp 1091 12173 2822
mp 1047 12174 2822
mp 7043 7044 12175
intro 12176
dne 12177
intro 12178
mp 1048 2822 12179
imp 1080 361
imp 1262 361
all 12182
spec 1702 17 2822
= 328 249
imp 12185 89
all 12186
imp 12187 89
imp 7052 361
imp 12188 12189
spec 9411 249 9412
spec 12190 17 12191
spec 117 51 2822
mp 12188 12192 12193
mp 1091 12194 2822
mp 602 12184 12195
spec 12183 5 12196
spec 12181 1 12197
mp 892 12198 2822
mp 361 9751 12199
mp 5109 12200 9753
intro 12201
mp 206 12202 2822
intro 12203
dne 12204
intro 12205
mp 1724 2822 12206
imp 53 89
imp 892 12208
imp 12209 89
spec 1729 1 2822
mp 892 2822 2822
spec 53 1 2822
mp 53 12212 12213
intro 12214
mp 12210 12211 12215
intro 12216
mp 1731 2822 12217
= 17 51
= 51 17
= 51 1
imp 12221 89
imp 7052 12222
spec 204 51 2822
spec 12223 17 12224
mp 1091 12225 2822
subst 1849 17 51 2822 3224
mp 12220 12226 12227
intro 12228
spec 1722 17 2822
mp 1735 12230 2822
mp 12219 12229 12231
intro 12232
intro 12233
intro 12234
mp 1738 12218 12235
intro 12236
mp 1741 12207 12237
intro 12238
mp 1744 12180 12239
intro 12240
intro 12241
intro 12242
gen 12243
gen 12244
gen 12245
mp 1752 12169 12246
intro 12247
spec 1716 1 2822
spec 1715 51 12249
mp 1721 12250 2822
mp 97 12251 8022
intro 12252
gen 12253
mp 1723 12248 12254
intro 12255
imp 393 2075
imp 136 12257
spec 229 5 2822
spec 12258 1 12259
imp 207 136
imp 1096 12261
spec 1706 5 2822
spec 12262 1 12263
mp 1131 12264 2822
mp 207 12265 2822
mp 123 12260 12266
spec 1706 1 2822
spec 1705 5 12268
mp 397 12269 2822
mp 2462 12270 2822
mp 219 12267 12271
mp 119 2822 12272
intro 12273
subst 119 0 5 5161 2822
intro 12275
= 48 17
imp 12277 89
all 12278
imp 12279 89
spec 1712 5 2822
subst 525 1 0 2822 2822
mp 12280 12281 12282
mp 940 12276 12283
subst 4137 1 5 12284 4211
mp 119 2822 12285
intro 12286
mp 207 12274 12287
intro 12288
dne 12289
mp 119 2822 12290
intro 12291
subst 2075 0 1 9753 2822
intro 12293
spec 1712 1 2822
subst 397 5 0 2822 2822
mp 1711 12295 12296
mp 206 12294 12297
mp 119 2822 12298
intro 12299
mp 2462 12292 12300
intro 12301
dne 12302
intro 12303
intro 12304
gen 12305
gen 12306
mp 1717 12256 12307
intro 12308
spec 49 1 2822
= 1 9141
refl 48
law 12312
subst 12311 48 5 2822 12313
subst 2075 48 0 12310 12314
mp 940 2822 12315
intro 12316
gen 12317
mp 1710 2822 12318
intro 12319
dne 12320
intro 12321
gen 12322
mp 1713 12309 12323
intro 12324
= 8887 17
imp 12326 89
all 12327
imp 12328 89
= 128 163
imp 12330 89
all 12331
imp 12332 89
= 143 161
imp 12334 89
all 12335
imp 12336 89
= 162 5
imp 12338 89
all 12339
imp 12340 89
imp 12341 739
imp 12337 12342
imp 123 11232
imp 11161 12344
all 12345
spec 140 17 2822
spec 12346 70 12347
spec 12343 5 12348
= 143 1966
imp 12350 89
all 12351
imp 12352 89
imp 361 12353
spec 388 17 2822
spec 12354 1 12355
mp 361 12356 9693
mp 12333 12349 12357
imp 10164 12341
spec 125 70 2822
spec 12359 5 12360
mp 1128 12361 2822
mp 12329 12358 12362
intro 12363
= 163 370
subst 12365 1 0 2822 7990
subst 10164 8927 0 8942 12366
subst 2075 70 0 12367 10177
mp 940 2822 12368
intro 12369
mp 207 12364 12370
mp 132 2822 12371
intro 12372
gen 12373
mp 1130 2822 12374
intro 12375
dne 12376
intro 12377
intro 12378
gen 12379
gen 12380
mp 1707 12325 12381
intro 12382
imp 1206 361
all 12384
imp 1700 12385
all 12386
imp 1179 361
all 12388
ind 1700
imp 269 877
all 12391
all 12392
imp 12393 1168
imp 12394 89
imp 12395 89
imp 265 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 12404 1035
spec 1181 5 2822
spec 12405 1 12406
mp 1179 12407 2822
subst 4137 1 51 12408 4211
spec 107 51 2822
subst 361 51 1 12409 12410
intro 12411
gen 12412
mp 12389 12390 12413
= 5 7410
imp 12415 89
imp 5717 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 2585 12421
imp 897 963
all 12423
all 12424
imp 12425 1195
imp 12426 89
imp 12427 89
imp 265 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
all 12434
imp 12435 89
= 5 9650
imp 12437 89
imp 1396 12438
imp 12439 89
imp 12440 89
all 12441
imp 12442 89
imp 12436 12443
all 12444
spec 1217 17 2822
spec 12445 5 12446
spec 12422 1 12447
mp 1206 12448 2822
mp 1208 2822 2822
intro 12450
intro 12451
mp 1210 2822 12452
intro 12453
dne 12454
subst 1037 5 1207 12455 5160
spec 368 1 2822
spec 367 127 12457
imp 5717 361
spec 12459 1 2822
mp 1080 2822 2822
intro 12461
intro 12462
mp 1210 2822 12463
intro 12464
dne 12465
mp 1080 12460 12466
mp 361 12458 12467
mp 473 12468 2822
subst 361 1207 5 12456 12469
mp 332 2822 12470
intro 12471
gen 12472
mp 1213 12449 12473
intro 12474
dne 12475
intro 12476
gen 12477
intro 12478
gen 12479
mp 12387 12414 12480
intro 12481
gen 12482
mp 1703 12383 12483
intro 12484
imp 2359 2321
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 12490 2335
imp 12491 89
imp 12492 89
imp 2485 12493
imp 12494 89
imp 12495 89
imp 2344 12496
imp 12497 89
imp 4035 2487
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
imp 12503 2495
imp 12504 89
imp 12505 89
imp 11866 12506
imp 12507 89
imp 12508 89
imp 5357 12509
imp 12510 89
= 17 142
imp 12511 12512
imp 12498 12513
imp 3094 9210
imp 6306 12515
all 12516
all 12517
imp 3141 1049
imp 3433 1049
imp 1408 3159
all 12521
all 12522
imp 12523 1428
imp 12524 89
imp 12525 89
imp 265 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
all 12532
imp 12533 89
= 1207 827
imp 12535 89
imp 12534 12536
imp 12537 89
imp 12538 89
all 12539
imp 12540 89
= 3183 127
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
imp 3442 12546
imp 3182 12547
imp 12548 89
imp 12541 12549
imp 12550 89
imp 12551 89
imp 12520 12552
imp 12553 89
imp 12554 89
imp 12519 12555
imp 12556 89
imp 3453 1680
imp 12557 12558
all 12559
all 12560
all 12561
imp 3501 1049
imp 1408 3519
all 12564
all 12565
imp 12566 1428
imp 12567 89
imp 12568 89
imp 265 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
imp 12574 89
all 12575
imp 12576 89
imp 12577 1613
imp 12578 89
imp 12579 89
all 12580
imp 12581 89
= 3543 127
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
imp 1623 12587
imp 3542 12588
imp 12589 89
imp 12582 12590
imp 12591 89
imp 12592 89
imp 1580 12593
imp 12594 89
imp 12595 89
imp 12563 12596
imp 12597 89
imp 3579 1658
imp 12599 89
imp 12600 89
all 12601
imp 12602 89
imp 12603 3551
imp 12604 89
imp 12605 89
imp 1642 12606
imp 12607 89
imp 12608 89
imp 3563 12609
imp 12610 89
imp 12611 1680
imp 12598 12612
all 12613
all 12614
all 12615
all 12616
spec 1687 285 2822
spec 12617 142 12618
spec 12562 5 12619
spec 12518 1 12620
spec 11917 127 12621
spec 12514 17 12622
mp 1679 12623 2822
mp 1640 12624 2822
mp 8948 2822 12625
intro 12626
gen 12627
mp 1690 2822 12628
intro 12629
dne 12630
intro 12631
gen 12632
intro 12633
gen 12634
gen 12635
gen 12636
gen 12637
mp 1698 12485 12638
intro 12639
imp 1577 89
= 8 285
imp 12642 89
all 12643
imp 12644 89
imp 12645 11253
imp 11232 12646
spec 229 127 2822
spec 12647 5 12648
imp 1611 2168
all 12650
imp 12651 1445
imp 1445 12651
imp 12653 89
imp 12652 12654
imp 1656 1657
all 12656
imp 2359 2486
all 12658
imp 4035 2833
all 12660
imp 12661 9454
imp 9454 12661
imp 12663 89
imp 12662 12664
imp 12665 89
imp 2369 12666
imp 12659 12667
imp 2281 12668
imp 2268 12669
imp 2954 2955
all 12671
imp 4086 2272
all 12673
= 1573 17
imp 12675 89
all 12676
imp 12677 89
imp 12674 12678
imp 12678 12674
imp 12680 89
imp 12679 12681
imp 12682 89
imp 2972 12683
imp 12672 12684
imp 2966 12685
imp 2965 12686
all 12687
imp 3065 994
all 12689
imp 4725 606
all 12691
= 2282 17
imp 12693 89
all 12694
imp 12695 89
imp 12692 12696
imp 12696 12692
imp 12698 89
imp 12697 12699
imp 12700 89
imp 3083 12701
imp 12690 12702
imp 1005 12703
imp 3076 12704
all 12705
all 12706
imp 3173 994
all 12708
imp 12534 606
all 12710
imp 12711 1445
imp 1445 12711
imp 12713 89
imp 12712 12714
imp 12715 89
imp 3188 12716
imp 12709 12717
imp 1005 12718
imp 3182 12719
all 12720
all 12721
all 12722
spec 1458 285 2822
spec 12723 127 12724
spec 12707 142 12725
spec 12688 5 12726
spec 12670 1 12727
= 2282 5
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
imp 12733 9227
spec 351 285 2822
spec 12734 51 12735
mp 12641 12736 2822
mp 1622 12728 12737
mp 1623 12738 2822
imp 2503 12659
imp 2983 12672
all 12741
imp 3371 12690
all 12743
all 12744
spec 1529 285 2822
spec 12745 142 12746
spec 12742 5 12747
spec 12740 1 12748
mp 1679 12749 2822
mp 12657 12739 12750
imp 2503 2494
imp 2983 2974
all 12753
imp 3371 3362
all 12755
all 12756
spec 1534 285 2822
spec 12757 142 12758
spec 12754 5 12759
spec 12752 1 12760
mp 1679 12761 2822
mp 1622 12762 12737
mp 1623 12763 2822
mp 1668 12751 12764
mp 12652 2822 2822
intro 12766
intro 12767
mp 12655 12765 12768
intro 12769
dne 12770
imp 12511 12661
imp 2954 2272
all 12773
imp 2983 12774
all 12775
imp 3065 606
all 12777
imp 3371 12778
all 12779
all 12780
spec 1541 285 2822
spec 12781 142 12782
spec 12776 127 12783
spec 12772 17 12784
mp 1640 12785 2822
mp 12651 12771 12786
mp 1445 12649 12787
imp 1656 2168
all 12789
imp 12790 8428
imp 8428 12790
imp 12792 89
imp 12791 12793
imp 1611 1612
all 12795
imp 4035 2486
all 12797
imp 2359 2833
all 12799
imp 12800 9450
imp 9450 12800
imp 12802 89
imp 12801 12803
imp 12804 89
imp 2369 12805
imp 12798 12806
imp 2281 12807
imp 2268 12808
imp 6260 2272
all 12810
imp 12811 1445
imp 1445 12811
imp 12813 89
imp 12812 12814
imp 12815 89
imp 2972 12816
imp 12672 12817
imp 2966 12818
imp 2965 12819
all 12820
imp 3339 606
all 12822
imp 12823 11161
imp 11161 12823
imp 12825 89
imp 12824 12826
imp 12827 89
imp 3083 12828
imp 12690 12829
imp 1005 12830
imp 3076 12831
all 12832
all 12833
spec 12723 5 12724
spec 12834 142 12835
spec 12821 127 12836
spec 12809 17 12837
mp 1622 12838 12737
mp 1623 12839 2822
imp 12511 12798
spec 12742 127 12747
spec 12841 17 12842
mp 1640 12843 2822
mp 12796 12840 12844
imp 12511 2494
spec 12754 127 12759
spec 12846 17 12847
mp 1640 12848 2822
mp 1622 12849 12737
mp 1623 12850 2822
mp 1629 12845 12851
mp 12791 2822 2822
intro 12853
intro 12854
mp 12794 12852 12855
intro 12856
dne 12857
imp 2503 12800
spec 12776 5 12783
spec 12859 1 12860
mp 1679 12861 2822
mp 12790 12858 12862
mp 8428 12788 12863
mp 1680 2822 12864
intro 12865
imp 1656 1546
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
imp 1552 1668
imp 1622 12872
imp 12873 89
imp 12871 12874
imp 12875 89
imp 12876 89
imp 1544 12877
imp 12878 89
imp 12879 89
imp 1641 12880
imp 12881 89
imp 2359 1546
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 12887 5366
imp 12888 89
imp 12889 89
imp 5706 12890
imp 12891 89
imp 12892 89
imp 2344 12893
imp 12894 89
imp 12895 942
imp 5393 940
all 12897
spec 1566 285 2822
spec 12898 5 12899
spec 12896 1 12900
imp 206 942
= 1494 5
imp 12903 89
imp 2359 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 207 2332
imp 2268 12910
imp 12911 89
imp 12909 12912
imp 12913 89
imp 12914 89
imp 12902 12915
imp 12916 89
imp 12917 89
imp 2344 12918
imp 12919 89
subst 12920 142 0 2822 2822
mp 12882 12901 12921
subst 1037 5 0 12922 5160
imp 1543 1049
imp 8304 89
imp 1611 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
imp 1552 1629
imp 1622 12931
imp 12932 89
imp 12930 12933
imp 12934 89
imp 12935 89
imp 12924 12936
imp 12937 89
imp 12938 89
imp 1578 12939
imp 12940 89
imp 5374 1579
spec 12898 127 12899
spec 12942 17 12943
imp 206 1579
= 7410 5
imp 12946 89
imp 4035 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
= 2327 142
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
imp 207 12957
imp 2268 12958
imp 12959 89
imp 12952 12960
imp 12961 89
imp 12962 89
imp 12945 12963
imp 12964 89
imp 12965 89
imp 5357 12966
imp 12967 89
subst 12968 142 0 2822 2822
mp 12941 12944 12969
subst 11253 0 5 12923 12970
mp 1680 2822 12971
intro 12972
mp 1623 12866 12973
intro 12974
dne 12975
mp 1680 2822 12976
intro 12977
imp 2503 2344
imp 2983 2921
all 12980
imp 3371 3032
all 12982
all 12983
spec 1571 285 2822
spec 12984 142 12985
spec 12981 5 12986
spec 12979 1 12987
mp 1679 12988 2822
mp 1577 12989 2822
subst 1037 5 0 12990 5160
imp 12511 5357
spec 12981 127 12986
spec 12992 17 12993
mp 1640 12994 2822
mp 1577 12995 2822
subst 11253 0 5 12991 12996
mp 1680 2822 12997
intro 12998
mp 12641 12978 12999
intro 13000
dne 13001
intro 13002
intro 13003
gen 13004
gen 13005
gen 13006
gen 13007
gen 13008
gen 13009
mp 1688 12640 13010
intro 13011
mp 939 2822 2822
intro 13013
mp 1013 2822 2822
intro 13015
intro 13016
mp 1015 2822 13017
intro 13018
dne 13019
mp 1013 13014 13020
intro 13021
mp 1000 2822 2822
intro 13023
intro 13024
mp 1015 2822 13025
intro 13026
dne 13027
mp 1000 13022 13028
intro 13029
mp 1016 2822 2822
intro 13031
intro 13032
mp 1018 2822 13033
intro 13034
dne 13035
mp 1016 13030 13036
intro 13037
mp 943 2822 2822
intro 13039
intro 13040
mp 1018 2822 13041
intro 13042
dne 13043
mp 943 13038 13044
intro 13045
mp 1019 2822 2822
intro 13047
intro 13048
mp 1021 2822 13049
intro 13050
dne 13051
mp 1019 13046 13052
intro 13053
mp 941 2822 2822
intro 13055
intro 13056
mp 1021 2822 13057
intro 13058
dne 13059
mp 941 13054 13060
intro 13061
mp 1022 13062 2822
intro 13063
intro 13064
gen 13065
gen 13066
gen 13067
gen 13068
mp 1572 13012 13069
intro 13070
mp 1543 2822 5149
intro 13072
mp 1554 2822 2822
intro 13074
intro 13075
mp 1556 2822 13076
intro 13077
dne 13078
mp 1554 13073 13079
intro 13080
mp 1551 2822 2822
intro 13082
intro 13083
mp 1556 2822 13084
intro 13085
dne 13086
mp 1551 13081 13087
intro 13088
mp 1557 2822 2822
intro 13090
intro 13091
mp 1559 2822 13092
intro 13093
dne 13094
mp 1557 13089 13095
intro 13096
mp 1544 2822 2822
intro 13098
intro 13099
mp 1559 2822 13100
intro 13101
dne 13102
mp 1544 13097 13103
intro 13104
mp 1560 2822 2822
intro 13106
intro 13107
mp 1562 2822 13108
intro 13109
dne 13110
mp 1560 13105 13111
intro 13112
mp 1048 2822 2822
intro 13114
intro 13115
mp 1562 2822 13116
intro 13117
dne 13118
mp 1048 13113 13119
intro 13120
mp 1563 13121 2822
intro 13122
gen 13123
gen 13124
gen 13125
mp 1567 13071 13126
intro 13127
spec 604 5 2822
imp 1493 1495
imp 1640 13130
imp 4035 2321
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
imp 13136 2335
imp 13137 89
imp 13138 89
imp 11866 13139
imp 13140 89
imp 13141 89
imp 5357 13142
imp 13143 89
imp 1611 1657
imp 13144 13145
all 13146
imp 5495 6262
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 13152 6275
imp 13153 89
imp 13154 89
imp 4977 13155
imp 13156 89
imp 13157 89
imp 5484 13158
imp 13159 89
imp 2521 2486
imp 13160 13161
all 13162
all 13163
imp 3031 942
imp 3111 1482
imp 13166 89
imp 13167 89
imp 265 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
imp 13176 1496
imp 13177 89
imp 13178 89
all 13179
imp 13180 89
= 3078 17
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
imp 1092 13186
imp 3076 13187
imp 13188 89
imp 13181 13189
imp 13190 89
imp 13191 89
imp 1466 13192
imp 13193 89
imp 13194 89
imp 13165 13195
imp 13196 89
imp 2954 994
imp 13197 13198
all 13199
all 13200
all 13201
spec 1523 142 2822
spec 13202 127 13203
spec 13164 17 13204
spec 13147 5 13205
spec 13131 1 13206
mp 1517 13207 2822
mp 993 13208 2822
mp 994 13129 13209
intro 13210
intro 13211
gen 13212
intro 13213
gen 13214
gen 13215
gen 13216
gen 13217
mp 1542 13128 13218
intro 13219
mp 1004 2822 2822
mp 1005 13221 2822
intro 13222
mp 1013 13223 13020
intro 13224
mp 1000 13225 13028
intro 13226
mp 1016 13227 13036
intro 13228
mp 943 13229 13044
intro 13230
mp 1019 13231 13052
intro 13232
mp 941 13233 13060
intro 13234
mp 1022 13235 2822
intro 13236
intro 13237
intro 13238
gen 13239
gen 13240
gen 13241
gen 13242
mp 1535 13220 13243
intro 13244
intro 13209
gen 13246
intro 13247
gen 13248
gen 13249
gen 13250
gen 13251
mp 1530 13245 13252
intro 13253
= 7374 142
imp 1611 119
imp 2872 13256
imp 4035 119
imp 2911 13258
all 13259
imp 2954 119
imp 4346 13261
all 13262
all 13263
spec 1247 285 2822
spec 13264 127 13265
spec 13260 1 13266
spec 13257 5 13267
mp 1493 13268 2822
mp 2768 13269 2822
subst 1612 1 5 13270 2822
intro 13271
mp 1495 2822 2822
intro 13273
intro 13274
mp 1497 2822 13275
intro 13276
dne 13277
mp 1495 13272 13278
intro 13279
mp 1493 2822 2822
intro 13281
intro 13282
mp 1497 2822 13283
intro 13284
dne 13285
mp 1493 13280 13286
intro 13287
mp 1498 13288 2822
mp 13255 2822 13289
intro 13290
gen 13291
mp 1500 2822 13292
intro 13293
dne 13294
intro 13295
mp 1508 2822 2822
intro 13297
intro 13298
mp 1510 2822 13299
intro 13300
dne 13301
mp 1508 13296 13302
intro 13303
mp 1501 2822 2822
intro 13305
intro 13306
mp 1510 2822 13307
intro 13308
dne 13309
mp 1501 13304 13310
intro 13311
mp 1511 2822 2822
intro 13313
intro 13314
mp 1513 2822 13315
intro 13316
dne 13317
mp 1511 13312 13318
intro 13319
mp 1466 2822 2822
intro 13321
intro 13322
mp 1513 2822 13323
intro 13324
dne 13325
mp 1466 13320 13326
intro 13327
mp 1514 2822 2822
intro 13329
intro 13330
mp 1516 2822 13331
intro 13332
dne 13333
mp 1514 13328 13334
intro 13335
mp 1465 2822 2822
intro 13337
intro 13338
mp 1516 2822 13339
intro 13340
dne 13341
mp 1465 13336 13342
intro 13343
mp 1517 13344 2822
intro 13345
intro 13346
gen 13347
gen 13348
gen 13349
gen 13350
gen 13351
mp 1524 13254 13352
intro 13353
imp 1396 89
all 13355
spec 3259 5 3260
imp 4304 3328
imp 13358 89
imp 13359 89
imp 265 13360
imp 13361 89
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
all 13369
imp 787 2305
all 13371
all 13372
imp 13373 881
imp 13374 89
imp 13375 89
imp 265 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
spec 1126 285 2822
spec 13387 142 13388
= 10441 285
imp 13390 89
all 13391
imp 13392 89
= 10441 2188
imp 13394 89
all 13395
imp 13396 89
* 4760 1
= 13398 163
imp 13399 89
all 13400
imp 13401 89
imp 13402 2971
imp 1005 13403
* 161 1
= 13405 1966
imp 13406 89
all 13407
imp 13408 89
imp 13409 1131
imp 1092 13410
all 13411
spec 1360 5 2822
spec 13412 621 13413
spec 13404 17 13414
subst 2663 7374 142 2822 8307
subst 9463 7374 0 8305 13416
mp 1579 2822 13417
intro 13418
mp 2462 13415 13419
= 13398 5
imp 13421 89
all 13422
imp 13423 89
subst 13424 142 7374 13416 2822
mp 13397 13420 13425
mp 11877 2822 13426
intro 13427
= 10441 5
imp 13429 89
all 13430
imp 13431 89
= 13398 17
imp 13433 89
all 13434
imp 13435 89
imp 1131 13424
imp 13436 13437
* 4800 1
= 13439 17
imp 13440 89
all 13441
imp 13442 89
= 13439 5
imp 13444 89
all 13445
imp 13446 89
imp 1131 13447
imp 13443 13448
all 13449
spec 1135 1137 2822
spec 13450 1 13451
spec 13438 142 13452
imp 5529 1597
all 13454
all 13455
s 4800
+ 13457 1
= 13458 5535
imp 13459 89
all 13460
imp 13461 89
+ 5540 4800
= 17 13463
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
imp 13462 13468
imp 13469 89
imp 13470 89
imp 13456 13471
imp 13472 89
imp 13473 89
imp 265 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
= 323 621
imp 13483 89
all 13484
imp 13485 89
= 2674 628
imp 13487 89
all 13488
imp 13489 89
imp 5189 2305
all 13491
all 13492
s 4844
+ 13494 1
= 13495 5195
imp 13496 89
all 13497
imp 13498 89
+ 5200 4844
= 17 13500
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
imp 13499 13505
imp 13506 89
imp 13507 89
imp 13493 13508
imp 13509 89
imp 13510 89
imp 265 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 3464 2305
all 13520
all 13521
imp 13522 4075
imp 13523 89
imp 13524 89
imp 265 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
imp 13533 13424
imp 13519 13534
imp 13490 13535
= 3468 794
imp 13537 89
all 13538
imp 13539 89
imp 5224 2940
all 13541
all 13542
= 323 5230
imp 13544 89
all 13545
imp 13546 89
+ 5235 142
= 17 13548
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
imp 13547 13553
imp 13554 89
imp 13555 89
imp 13543 13556
imp 13557 89
imp 13558 89
imp 265 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
all 13565
imp 13566 89
imp 3610 2940
all 13568
all 13569
imp 13570 4714
imp 13571 89
imp 13572 89
imp 265 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
imp 13581 1131
imp 13567 13582
imp 13540 13583
all 13584
= 9558 127
imp 13586 89
all 13587
imp 13588 89
imp 5263 3051
all 13590
all 13591
= 323 5269
imp 13593 89
all 13594
imp 13595 89
+ 5274 142
= 17 13597
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 13596 13602
imp 13603 89
imp 13604 89
imp 13592 13605
imp 13606 89
imp 13607 89
imp 265 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
all 13614
imp 13615 89
imp 3065 1131
imp 13616 13617
imp 13589 13618
all 13619
all 13620
imp 3402 1332
imp 13622 89
imp 13623 89
imp 265 13624
imp 13625 89
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 3173 1131
imp 13632 13633
imp 147 13634
all 13635
all 13636
all 13637
spec 1350 621 2822
spec 13638 412 13639
spec 13621 285 13640
spec 13585 1137 13641
spec 13536 1 13642
= 1573 142
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
spec 12734 127 12735
mp 13648 13649 2822
mp 13486 13643 13650
imp 1313 1597
all 13652
all 13653
imp 13654 1332
imp 13655 89
imp 13656 89
imp 265 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
* 127 1366
s 13666
+ 13667 1
= 13668 5195
imp 13669 89
all 13670
imp 13671 89
+ 5200 13666
= 17 13673
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
imp 13672 13678
imp 13679 89
imp 13680 89
imp 13493 13681
imp 13682 89
imp 13683 89
imp 265 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 2319 13692
imp 897 2940
all 13694
all 13695
* 127 1581
s 13697
+ 13698 1
= 13699 906
imp 13700 89
all 13701
imp 13702 89
+ 911 13697
= 17 13704
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
imp 13703 13709
imp 13710 89
imp 13711 89
imp 13696 13712
imp 13713 89
imp 13714 89
imp 265 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
imp 13720 89
all 13721
imp 13722 89
imp 5128 13723
all 13724
spec 934 621 2822
spec 13725 127 13726
spec 13693 5 13727
mp 13665 13728 2822
mp 13482 13651 13729
mp 13368 13730 2822
mp 13432 13453 13731
imp 13533 2168
spec 13733 1 2822
mp 13368 13734 2822
mp 481 13732 13735
mp 13393 13428 13736
intro 13737
imp 2319 1612
spec 13739 5 2822
mp 13665 13740 2822
mp 13255 13738 13741
mp 89 2822 13742
intro 13743
gen 13744
mp 13370 13389 13745
intro 13746
dne 13747
mp 89 2822 13748
intro 13749
gen 13750
mp 13356 13357 13751
intro 13752
dne 13753
intro 13754
dne 13755
intro 13756
mp 1446 2822 13757
imp 13654 1482
imp 13759 89
imp 13760 89
imp 265 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
all 13770
spec 13387 17 13388
imp 1131 1010
imp 11087 13773
all 13774
spec 1135 5 2822
spec 13775 1 13776
spec 1133 142 13777
= 2282 285
imp 13779 89
all 13780
imp 13781 89
= 2674 3471
imp 13783 89
all 13784
imp 13785 89
+ 3476 285
= 17 13787
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
imp 13786 13792
imp 13793 89
imp 13794 89
imp 13522 13795
imp 13796 89
imp 13797 89
imp 265 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 2319 1096
imp 13806 13807
imp 13782 13808
= 2916 621
imp 13810 89
all 13811
imp 13812 89
imp 13570 4051
imp 13814 89
imp 13815 89
imp 265 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
imp 7239 3328
imp 13825 89
imp 13826 89
imp 265 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
imp 13835 1131
imp 13824 13836
imp 13813 13837
all 13838
= 3027 127
imp 13840 89
all 13841
imp 13842 89
= 184 2924
imp 13844 89
all 13845
imp 13846 89
imp 13847 3051
all 13848
all 13849
* 5259 5
s 13851
= 323 13852
imp 13853 89
all 13854
imp 13855 89
* 1 13852
+ 13857 142
= 17 13858
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
imp 13856 13863
imp 13864 89
imp 13865 89
imp 13850 13866
imp 13867 89
imp 13868 89
imp 265 13869
imp 13870 89
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
all 13875
imp 13876 89
imp 13877 13617
imp 13843 13878
all 13879
all 13880
spec 13638 285 13639
spec 13881 127 13882
spec 13839 5 13883
spec 13809 1 13884
mp 13647 13885 2822
mp 4315 13886 2822
mp 13769 13887 2822
mp 1131 13778 13888
spec 479 17 2822
spec 13739 1 2822
mp 13769 13891 2822
mp 1495 13890 13892
intro 13893
mp 481 13889 13894
mp 9905 2822 13895
intro 13896
gen 13897
mp 13771 13772 13898
intro 13899
dne 13900
intro 13901
gen 13902
intro 13903
mp 1447 13758 13904
intro 13905
intro 13906
intro 13907
intro 13908
intro 13909
gen 13910
gen 13911
gen 13912
gen 13913
gen 13914
mp 1459 13354 13915
intro 13916
spec 372 1 2822
= 142 208
imp 13919 89
all 13920
spec 213 127 2822
mp 1092 13922 2822
= 163 17
* 163 208
= 13925 235
* 161 208
* 127 208
= 13927 13928
= 161 127
imp 13929 13930
* 1271 208
= 13932 236
= 1271 5
imp 13933 13934
all 13935
spec 244 163 2822
spec 13936 17 13937
spec 13931 1 13938
= 13405 370
* 161 285
= 13941 1
* 2384 17
= 13943 1
= 1399 9650
spec 66 142 2822
spec 13945 17 13946
subst 13944 161 2183 13947 2822
= 1 13943
* 4572 17
= 13950 1
* 142 2178
= 13952 1
* 2586 142
spec 7451 142 7452
= 13941 9650
spec 7411 5 7412
refl 8358
law 13958
subst 13956 163 2586 13957 13959
= 1 13941
* 142 70
= 13405 13962
spec 7438 5 7439
spec 13963 142 13964
subst 13961 8358 8349 13965 13959
subst 13953 8358 13954 13960 13966
subst 13953 13954 7370 13955 13967
* 142 4316
= 13969 1006
spec 13945 5 13946
refl 8372
law 13972
subst 13970 1966 7418 13971 13973
* 4572 1
* 142 1399
= 13975 13976
spec 7438 142 7439
spec 13977 5 13978
subst 13951 8372 8349 13974 13979
subst 13951 8349 7370 13968 13980
= 13943 1494
spec 13945 127 13946
refl 8332
law 13984
subst 13982 2060 7369 13983 13985
subst 13944 8346 7370 13981 13986
subst 13949 8332 7370 13987 13985
subst 13942 13954 7370 13955 13960
subst 13942 7370 8332 13988 13989
subst 13942 8332 2183 13948 13990
subst 13940 142 208 2822 13991
mp 13926 13939 13992
mp 13924 2822 13993
intro 13994
gen 13995
mp 13921 13923 13996
intro 13997
dne 13998
mp 1128 13918 13999
intro 14000
mp 374 2822 14001
intro 14002
gen 14003
mp 1355 2822 14004
intro 14005
dne 14006
intro 14007
intro 14008
gen 14009
gen 14010
gen 14011
mp 1361 13917 14012
intro 14013
spec 13387 1 13388
= 2674 1414
imp 14016 89
all 14017
imp 14018 89
+ 1419 285
= 17 14020
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
imp 14019 14025
imp 14026 89
imp 14027 89
imp 1600 14028
imp 14029 89
imp 14030 89
imp 265 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
all 14037
imp 14038 89
= 7205 1414
imp 14040 89
all 14041
imp 14042 89
+ 1419 7203
= 17 14044
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
imp 14043 14049
imp 14050 89
imp 14051 89
imp 1600 14052
imp 14053 89
imp 14054 89
imp 265 14055
imp 14056 89
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
* 628 142
s 14064
+ 14065 1
= 14066 2886
imp 14067 89
all 14068
imp 14069 89
+ 2891 14064
= 17 14071
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 14070 14076
imp 14077 89
imp 14078 89
imp 2883 14079
imp 14080 89
imp 14081 89
imp 265 14082
imp 14083 89
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 4035 11041
imp 14090 14091
imp 4686 4087
all 14093
imp 3065 119
imp 5309 14095
all 14096
all 14097
spec 1247 621 2822
spec 14098 142 14099
spec 14094 370 14100
spec 14092 17 14101
imp 620 2305
all 14103
all 14104
s 9498
= 14066 14106
imp 14107 89
all 14108
imp 14109 89
* 1 14106
+ 14111 14064
= 17 14112
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
imp 14110 14117
imp 14118 89
imp 14119 89
imp 14105 14120
imp 14121 89
imp 14122 89
imp 265 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
+ 1581 628
= 184 14132
imp 14133 89
all 14134
imp 14135 89
imp 14136 2305
all 14137
all 14138
s 10244
+ 14140 1
+ 827 285
s 14142
* 14143 5
s 14144
= 14141 14145
imp 14146 89
all 14147
imp 14148 89
* 1 14145
+ 14150 10244
= 17 14151
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
imp 14149 14156
imp 14157 89
imp 14158 89
imp 14139 14159
imp 14160 89
imp 14161 89
imp 265 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
imp 2521 14170
imp 7199 2940
all 14172
all 14173
s 9269
+ 14175 1
= 14176 7209
imp 14177 89
all 14178
imp 14179 89
+ 7214 9269
= 17 14181
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
imp 14180 14186
imp 14187 89
imp 14188 89
imp 14174 14189
imp 14190 89
imp 14191 89
imp 265 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
all 14198
imp 14199 89
imp 5128 14200
all 14201
= 3468 2886
imp 14203 89
all 14204
imp 14205 89
+ 2891 621
= 17 14207
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 14206 14212
imp 14213 89
imp 14214 89
imp 4304 14215
imp 14216 89
imp 14217 89
imp 265 14218
imp 14219 89
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 787 3051
all 14227
all 14228
imp 14229 881
imp 14230 89
imp 14231 89
imp 265 14232
imp 14233 89
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
all 14238
imp 14239 89
imp 7269 3051
all 14241
all 14242
imp 14243 7290
imp 14244 89
imp 14245 89
imp 265 14246
imp 14247 89
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 14240 14254
all 14255
all 14256
imp 13533 14257
imp 1267 3159
all 14259
all 14260
imp 14261 1291
imp 14262 89
imp 14263 89
imp 265 14264
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
imp 14269 89
all 14270
imp 14271 89
imp 7194 14272
all 14273
all 14274
imp 5128 14275
all 14276
spec 1308 621 2822
spec 14277 285 14278
spec 14258 127 14279
mp 14226 14280 2822
spec 14202 5 14281
spec 14171 1 14282
mp 3256 14283 2822
subst 14131 584 142 2822 14284
mp 14063 14102 14285
mp 14039 14286 2822
= 370 370
= 1006 1966
imp 14289 89
spec 14290 1 2822
mp 14288 14291 8261
intro 14292
subst 1403 370 17 14287 14293
mp 1992 2822 14294
intro 14295
gen 14296
mp 3258 14015 14297
intro 14298
dne 14299
mp 374 2822 14300
intro 14301
gen 14302
mp 146 2822 14303
intro 14304
dne 14305
intro 14306
intro 14307
intro 14308
gen 14309
gen 14310
gen 14311
gen 14312
gen 14313
mp 1351 14014 14314
intro 14315
+ 794 893
= 184 14317
imp 14318 89
all 14319
imp 14320 89
imp 14321 963
all 14322
all 14323
+ 621 322
s 14325
* 14326 5
s 14327
= 1273 14328
imp 14329 89
all 14330
imp 14331 89
* 1 14328
+ 14333 1271
= 17 14334
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
imp 14332 14339
imp 14340 89
imp 14341 89
imp 14324 14342
imp 14343 89
imp 14344 89
imp 265 14345
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
imp 12436 14353
all 14354
imp 1304 14355
all 14356
imp 4420 1168
imp 14358 89
imp 14359 89
imp 265 14360
imp 14361 89
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
all 14366
imp 14367 89
+ 628 0
= 184 14369
imp 14370 89
all 14371
imp 14372 89
imp 14373 1066
all 14374
all 14375
* 4624 5
s 14377
= 7125 14378
imp 14379 89
all 14380
imp 14381 89
* 1 14378
+ 14383 2060
= 17 14384
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
imp 14382 14389
imp 14390 89
imp 14391 89
imp 14376 14392
imp 14393 89
imp 14394 89
imp 265 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
imp 14400 89
all 14401
imp 14402 89
imp 14368 14403
all 14404
ind 1304
+ 794 0
= 184 14407
imp 14408 89
all 14409
imp 14410 89
imp 14411 963
all 14412
all 14413
+ 621 0
s 14415
* 14416 5
s 14417
= 769 14418
imp 14419 89
all 14420
imp 14421 89
* 1 14418
+ 14423 127
= 17 14424
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
imp 14422 14429
imp 14430 89
imp 14431 89
imp 14414 14432
imp 14433 89
imp 14434 89
imp 265 14435
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
= 1 69
spec 4551 1 4552
mp 14368 14445 2822
subst 4137 1 51 14446 4211
spec 53 5 2822
subst 8466 51 1 14447 14448
refl 59
law 14450
subst 14444 59 5 14449 14451
imp 620 963
all 14453
all 14454
= 2674 14106
imp 14456 89
all 14457
imp 14458 89
+ 14111 285
= 17 14460
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 14459 14465
imp 14466 89
imp 14467 89
imp 14455 14468
imp 14469 89
imp 14470 89
imp 265 14471
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
= 1 5448
refl 5446
law 14481
subst 14480 5446 17 5452 14482
subst 14479 17 5446 14483 2822
subst 14443 5 59 14452 14484
intro 14485
gen 14486
mp 14405 14406 14487
imp 2554 1382
all 14489
all 14490
imp 14491 2574
imp 14492 89
imp 14493 89
imp 265 14494
imp 14495 89
imp 14496 89
all 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
= 5 4611
imp 14503 89
imp 13769 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
imp 14502 14509
imp 897 1597
all 14511
all 14512
imp 14513 1195
imp 14514 89
imp 14515 89
imp 265 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
= 5 10274
imp 14525 89
imp 2521 14526
imp 14527 89
imp 14528 89
all 14529
imp 14530 89
imp 14524 14531
all 14532
spec 1217 142 2822
spec 14533 5 14534
spec 14510 1 14535
mp 12436 14536 2822
+ 827 1412
= 184 14538
imp 14539 89
all 14540
imp 14541 89
imp 14542 1382
all 14543
all 14544
s 4937
+ 14546 1
+ 628 667
s 14548
* 14549 5
s 14550
= 14547 14551
imp 14552 89
all 14553
imp 14554 89
* 1 14551
+ 14556 4937
= 17 14557
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
imp 14555 14562
imp 14563 89
imp 14564 89
imp 14545 14565
imp 14566 89
imp 14567 89
imp 265 14568
imp 14569 89
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
all 14574
imp 14575 89
+ 1366 2884
= 184 14577
imp 14578 89
all 14579
imp 14580 89
imp 14581 1597
all 14582
all 14583
s 14317
* 14585 5
s 14586
= 769 14587
imp 14588 89
all 14589
imp 14590 89
* 1 14587
+ 14592 127
= 17 14593
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
imp 14591 14598
imp 14599 89
imp 14600 89
imp 14584 14601
imp 14602 89
imp 14603 89
imp 265 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
* 370 285
* 1966 621
= 14614 1
* 127 9650
* 142 1137
= 14617 1006
subst 1037 5 9650 2822 5160
refl 14616
law 14620
subst 14618 9650 5 14619 14621
* 1 901
= 1 14617
= 14617 1
* 1207 285
spec 7421 285 7422
= 14614 4611
refl 14613
law 14629
subst 14628 370 1207 7427 14630
= 1 14614
spec 7434 285 7440
subst 14632 14613 14616 14633 14630
subst 14625 14613 14626 14631 14634
subst 14625 14626 14623 14627 14635
subst 14624 14616 14623 14636 14621
subst 14615 14626 14623 14627 14631
subst 14615 14623 14616 14637 14638
subst 14615 14616 163 14622 14639
imp 620 1597
all 14641
all 14642
* 14064 827
s 14644
+ 14645 1
= 14646 14106
imp 14647 89
all 14648
imp 14649 89
+ 14111 14644
= 17 14651
imp 14652 89
all 14653
imp 14654 89
imp 14655 89
imp 14650 14656
imp 14657 89
imp 14658 89
imp 14643 14659
imp 14660 89
imp 14661 89
imp 265 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
s 148
+ 142 183
+ 285 127
s 14673
= 14674 1
+ 51 10926
+ 285 412
= 1 14677
= 14677 1
+ 142 5431
+ 51 127
+ 285 14681
= 14682 1
+ 51 148
+ 51 14673
= 14685 328
spec 4615 17 4616
refl 14684
law 14688
subst 14686 148 10926 14687 14689
+ 285 328
+ 51 1460
= 14691 14692
spec 10625 51 10626
spec 14693 17 14694
subst 14683 14684 14676 14690 14695
= 14677 1460
refl 14672
law 14698
subst 14697 183 5431 5462 14699
subst 14679 14680 14676 14696 14700
subst 14678 14672 14676 14701 14699
+ 10926 51
+ 127 285
+ 14704 51
= 14705 1
+ 17 4577
+ 127 328
+ 51 128
= 14708 14709
+ 142 8
+ 5 143
= 14711 14712
all 14713
spec 34 17 2822
spec 14714 51 14715
spec 14710 142 14716
+ 17 4614
+ 127 4618
= 14719 128
refl 14718
law 14721
subst 14720 4614 4577 4617 14722
+ 14704 1
+ 127 1460
= 14724 14725
= 11142 14711
all 14727
spec 23 17 2822
spec 14728 142 14729
spec 14726 51 14730
subst 14706 14718 14707 14723 14731
subst 14706 14707 14676 14717 14732
s 10926
= 1 14705
+ 10926 0
s 14736
+ 14704 0
s 14738
= 14739 208
add0 10926
law 14741
refl 14737
law 14743
subst 14740 14736 10926 14742 14744
addS 10926 0
law 14746
subst 14706 14737 14734 14745 14747
refl 14703
law 14749
subst 14735 14703 14734 14748 14750
= 14674 208
refl 14671
law 14753
subst 14752 148 10926 14687 14754
subst 14675 14734 14703 14751 14755
subst 14675 14703 14676 14733 14756
subst 14675 14676 14672 14702 14757
+ 827 628
= 184 14759
imp 14760 89
all 14761
imp 14762 89
imp 14763 1382
all 14764
all 14765
+ 628 285
s 14767
* 14768 5
s 14769
= 7205 14770
imp 14771 89
all 14772
imp 14773 89
* 1 14770
+ 14775 7203
= 17 14776
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
imp 14774 14781
imp 14782 89
imp 14783 89
imp 14766 14784
imp 14785 89
imp 14786 89
imp 265 14787
imp 14788 89
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
all 14793
imp 14794 89
+ 1366 794
= 184 14796
imp 14797 89
all 14798
imp 14799 89
imp 14800 1597
all 14801
all 14802
s 1263
* 14804 5
s 14805
= 769 14806
imp 14807 89
all 14808
imp 14809 89
* 1 14806
+ 14811 127
= 17 14812
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
imp 14810 14817
imp 14818 89
imp 14819 89
imp 14803 14820
imp 14821 89
imp 14822 89
imp 265 14823
imp 14824 89
imp 14825 89
all 14826
imp 14827 89
imp 14828 89
all 14829
imp 14830 89
s 14796
= 184 14832
imp 14833 89
all 14834
imp 14835 89
imp 14836 1597
all 14837
all 14838
s 10743
+ 14840 1
s 14804
* 14842 5
s 14843
= 14841 14844
imp 14845 89
all 14846
imp 14847 89
* 1 14844
+ 14849 10743
= 17 14850
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 14848 14855
imp 14856 89
imp 14857 89
imp 14839 14858
imp 14859 89
imp 14860 89
imp 265 14861
imp 14862 89
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
all 14867
imp 14868 89
imp 14831 14869
imp 897 2305
all 14871
all 14872
= 13668 906
imp 14874 89
all 14875
imp 14876 89
+ 911 13666
= 17 14878
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
imp 14877 14883
imp 14884 89
imp 14885 89
imp 14873 14886
imp 14887 89
imp 14888 89
imp 265 14889
imp 14890 89
imp 14891 89
all 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
imp 13384 14897
all 14898
spec 934 285 2822
spec 14899 148 14900
spec 14870 370 14901
= 14141 14806
imp 14903 89
all 14904
imp 14905 89
+ 14811 10244
= 17 14907
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
imp 14906 14912
imp 14913 89
imp 14914 89
imp 14803 14915
imp 14916 89
imp 14917 89
imp 265 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
all 14924
imp 14925 89
imp 13769 14926
spec 14927 1 2822
mp 1396 14928 2822
mp 14795 14902 14929
subst 14670 14671 14672 14758 14930
subst 14612 14613 163 14640 14931
intro 14932
mp 12437 2822 2822
intro 14934
intro 14935
mp 12439 2822 14936
intro 14937
dne 14938
mp 12437 14933 14939
intro 14940
mp 1396 2822 2822
intro 14942
intro 14943
mp 12439 2822 14944
intro 14945
dne 14946
mp 1396 14941 14947
intro 14948
mp 12440 14949 2822
mp 14576 2822 14950
intro 14951
gen 14952
mp 12442 14537 14953
intro 14954
dne 14955
intro 14956
gen 14957
intro 14958
gen 14959
mp 14357 14488 14960
intro 14961
gen 14962
gen 14963
gen 14964
mp 1309 14316 14965
intro 14966
imp 2557 4399
imp 14968 89
imp 14969 89
imp 265 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
all 14976
imp 14977 89
imp 2585 119
imp 14978 14979
all 14980
all 14981
imp 1246 14982
all 14983
imp 12393 4433
imp 14985 89
imp 14986 89
imp 265 14987
imp 14988 89
imp 14989 89
all 14990
imp 14991 89
imp 14992 89
all 14993
imp 14994 89
imp 12404 119
imp 14995 14996
all 14997
all 14998
ind 1246
imp 14368 1035
spec 1181 17 2822
spec 15001 1 15002
mp 12404 15003 2822
subst 4137 1 51 15004 4211
spec 15001 5 15002
mp 14995 15006 2822
subst 2075 51 1 15005 15007
intro 15008
intro 15009
gen 15010
gen 15011
mp 14999 15000 15012
= 17 7410
imp 15014 89
imp 5717 15015
imp 15016 89
imp 15017 89
all 15018
imp 1439 12438
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
imp 5832 15024
imp 5952 1195
imp 15026 89
imp 15027 89
imp 265 15028
imp 15029 89
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
imp 1656 14504
imp 15037 89
imp 15038 89
all 15039
imp 15040 89
imp 15036 15041
all 15042
spec 1217 127 2822
spec 15043 17 15044
spec 15025 5 15045
mp 14978 15046 2822
= 17 9650
imp 15048 89
imp 1439 15049
imp 15050 89
imp 15051 89
all 15052
imp 13368 14504
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 5885 15058
spec 14533 127 14534
spec 15059 5 15060
mp 5821 15061 2822
= 127 17
= 10255 1
mp 15048 2822 2822
intro 15065
intro 15066
mp 15050 2822 15067
intro 15068
dne 15069
subst 1849 17 9650 15070 3224
= 10255 4611
imp 1411 2861
imp 15073 89
imp 15074 89
imp 265 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 4304 3387
imp 15084 89
imp 15085 89
imp 265 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
all 15092
imp 15093 89
imp 13368 2075
imp 15094 15095
imp 13522 4675
imp 15097 89
imp 15098 89
imp 265 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 15104 89
all 15105
imp 15106 89
imp 13533 119
imp 15107 15108
all 15109
spec 15110 5 2822
spec 15096 1 15111
= 127 286
imp 15113 89
imp 15083 15114
mp 15083 2822 2822
intro 15116
intro 15117
mp 15115 2822 15118
intro 15119
dne 15120
mp 15083 15112 15121
mp 1439 2822 2822
intro 15123
intro 15124
mp 15050 2822 15125
intro 15126
dne 15127
mp 1439 15122 15128
refl 286
law 15130
subst 15072 5 1 15129 15131
subst 15064 9650 17 15071 15132
mp 15113 2822 2822
intro 15134
intro 15135
mp 15115 2822 15136
intro 15137
dne 15138
subst 11253 286 17 15133 15139
mp 15063 2822 15140
intro 15141
gen 15142
mp 15053 15062 15143
intro 15144
dne 15145
mp 37 2822 15146
intro 15147
gen 15148
mp 15019 15047 15149
intro 15150
dne 15151
intro 15152
intro 15153
gen 15154
gen 15155
intro 15156
gen 15157
mp 14984 15013 15158
gen 15159
mp 1248 14967 15160
intro 15161
imp 15019 89
= 127 9650
imp 15164 89
imp 1439 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
* 667 17
s 15171
= 7 15172
imp 15173 89
all 15174
imp 15175 89
* 1 15172
+ 15177 5
= 127 15178
imp 15179 89
all 15180
imp 15181 89
imp 15182 89
imp 15176 15183
imp 15184 89
imp 15185 89
all 15186
= 285 277
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
imp 275 15192
imp 15193 89
imp 15194 89
all 15195
imp 15196 89
all 15197
spec 449 5 2822
spec 15198 1 15199
spec 447 127 15200
= 142 4611
imp 15202 89
imp 13368 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
spec 15206 1 2822
= 142 258
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 256 15214
imp 15215 89
= 621 277
imp 15217 89
all 15218
imp 15219 89
imp 15220 89
imp 275 15221
imp 15222 89
= 621 955
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
imp 954 15228
imp 15229 89
imp 15223 15230
imp 1313 15231
all 15232
all 15233
= 184 1318
imp 15235 89
all 15236
imp 15237 89
+ 1323 17
= 142 15239
imp 15240 89
all 15241
imp 15242 89
imp 15243 89
imp 15238 15244
imp 15245 89
imp 15246 89
imp 15234 15247
imp 15248 89
imp 15249 89
imp 15216 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
spec 1437 17 2822
s 11978
= 250 15257
imp 15258 89
all 15259
imp 15260 89
* 1 15257
+ 15262 51
= 127 15263
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
imp 15261 15268
imp 15269 89
* 289 142
s 15271
= 1053 15272
imp 15273 89
all 15274
imp 15275 89
* 1 15272
+ 15277 1051
= 285 15278
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
imp 15276 15283
imp 15284 89
imp 851 15285
imp 947 15286
all 15287
all 15288
imp 15289 15186
imp 15290 89
imp 15291 89
imp 15270 15292
imp 15293 89
spec 15253 5 2822
mp 15270 2822 2822
= 769 2884
imp 15297 89
all 15298
imp 15299 89
= 7 493
imp 15301 89
all 15302
imp 15303 89
* 1 493
+ 15305 5
= 621 15306
imp 15307 89
all 15308
imp 15309 89
imp 15310 89
imp 15304 15311
imp 15312 89
s 412
* 15314 285
s 15315
= 950 15316
imp 15317 89
all 15318
imp 15319 89
* 1 15316
+ 15321 948
= 621 15322
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
imp 15320 15327
imp 15328 89
imp 15313 15329
imp 15300 15330
* 289 621
s 15332
= 1369 15333
imp 15334 89
all 15335
imp 15336 89
* 1 15333
+ 15338 1367
= 628 15339
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
imp 15337 15344
imp 15345 89
imp 637 15346
imp 5189 15347
all 15348
spec 15349 5 2822
spec 15331 1 15350
= 2282 1412
imp 15352 89
all 15353
imp 15354 89
= 2916 5
imp 15356 89
all 15357
imp 15358 89
imp 15359 8543
imp 9243 15360
= 323 17
imp 15362 89
all 15363
imp 15364 89
imp 123 9406
imp 15365 15366
all 15367
spec 140 6 2822
spec 15368 621 15369
spec 15361 893 15370
mp 947 15371 2822
spec 117 621 2822
mp 15355 15372 15373
mp 2554 15351 15374
mp 851 15375 2822
intro 15376
intro 15377
gen 15378
gen 15379
mp 15289 2822 15380
mp 15185 15381 2822
intro 15382
mp 15291 15296 15383
intro 15384
mp 15294 15295 15385
intro 15386
mp 15255 15256 15387
intro 15388
mp 1439 2822 15389
* 2558 17
s 15391
= 1139 15392
imp 15393 89
all 15394
imp 15395 89
* 1 15392
+ 15397 1137
= 127 15398
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
imp 15396 15403
imp 15404 89
= 323 15392
imp 15406 89
all 15407
imp 15408 89
+ 15397 142
= 127 15410
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
imp 15409 15415
imp 15416 89
* 5533 127
s 15418
= 2674 15419
imp 15420 89
all 15421
imp 15422 89
* 1 15419
+ 15424 285
= 142 15425
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
imp 15423 15430
imp 15431 89
= 7 15419
imp 15433 89
all 15434
imp 15435 89
+ 15424 5
= 142 15437
imp 15438 89
all 15439
imp 15440 89
imp 15441 89
imp 15436 15442
imp 15443 89
imp 15444 11253
imp 15432 15445
* 5193 142
s 15447
= 184 15448
imp 15449 89
all 15450
imp 15451 89
* 1 15448
+ 15453 17
= 285 15454
imp 15455 89
all 15456
imp 15457 89
imp 15458 89
imp 15452 15459
imp 15460 89
= 7 15448
imp 15462 89
all 15463
imp 15464 89
+ 15453 5
= 285 15466
imp 15467 89
all 15468
imp 15469 89
imp 15470 89
imp 15465 15471
imp 15472 89
imp 15473 119
imp 15461 15474
all 15475
= 184 493
imp 15477 89
all 15478
imp 15479 89
+ 15305 17
= 621 15481
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
imp 15480 15486
imp 15487 89
imp 15313 119
imp 15488 15489
all 15490
all 15491
= 628 571
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
imp 569 15497
imp 15498 89
= 628 721
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
imp 720 15504
imp 15505 89
imp 15506 119
imp 15499 15507
all 15508
all 15509
all 15510
spec 734 17 2822
spec 15511 5 15512
spec 15492 322 15513
spec 15476 127 15514
spec 15446 9650 15515
mp 15417 15516 2822
= 2674 667
imp 15518 89
all 15519
imp 15520 89
= 3468 893
imp 15522 89
all 15523
imp 15524 89
* 893 127
s 15526
= 7 15527
imp 15528 89
all 15529
imp 15530 89
* 1 15527
+ 15532 5
= 142 15533
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
imp 15531 15538
imp 15539 89
= 864 15419
imp 15541 89
all 15542
imp 15543 89
+ 15424 862
= 142 15545
imp 15546 89
all 15547
imp 15548 89
imp 15549 89
imp 15544 15550
imp 15551 89
imp 15540 15552
imp 15525 15553
imp 2554 15286
all 15555
spec 15556 142 2822
spec 15554 1 15557
spec 107 322 2822
mp 15521 15558 15559
mp 15185 15560 2822
mp 15405 15517 15561
mp 15164 15390 15562
intro 15563
mp 15167 15209 15564
intro 15565
mp 15208 2822 15566
intro 15567
gen 15568
mp 15187 15201 15569
intro 15570
dne 15571
intro 15572
mp 1194 2822 2822
intro 15574
intro 15575
mp 1196 2822 15576
intro 15577
dne 15578
mp 1194 15573 15579
intro 15580
mp 900 2822 2822
intro 15582
intro 15583
mp 1196 2822 15584
intro 15585
dne 15586
mp 900 15581 15587
intro 15588
mp 1197 2822 2822
intro 15590
intro 15591
mp 1199 2822 15592
intro 15593
dne 15594
mp 1197 15589 15595
intro 15596
mp 265 2822 2822
intro 15598
intro 15599
mp 1199 2822 15600
intro 15601
dne 15602
mp 265 15597 15603
intro 15604
mp 1200 15605 2822
mp 15170 2822 15606
intro 15607
gen 15608
mp 1202 2822 15609
intro 15610
dne 15611
mp 15163 2822 15612
intro 15613
gen 15614
mp 1205 2822 15615
intro 15616
dne 15617
intro 15618
gen 15619
gen 15620
gen 15621
mp 1218 15162 15622
intro 15623
= 5 51
= 323 15257
imp 15626 89
all 15627
imp 15628 89
+ 15262 142
= 127 15630
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 15629 15635
imp 15636 89
= 7 15257
imp 15638 89
all 15639
imp 15640 89
+ 15262 5
= 127 15642
imp 15643 89
all 15644
imp 15645 89
imp 15646 89
imp 15641 15647
imp 15648 89
imp 15649 4036
imp 15637 15650
* 51 127
s 15652
= 184 15653
imp 15654 89
all 15655
imp 15656 89
* 1 15653
+ 15658 17
= 142 15659
imp 15660 89
all 15661
imp 15662 89
imp 15663 89
imp 15657 15664
imp 15665 89
= 7 15653
imp 15667 89
all 15668
imp 15669 89
+ 15658 5
= 142 15671
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
imp 15670 15676
imp 15677 89
imp 15678 119
imp 15666 15679
all 15680
= 621 571
imp 15682 89
all 15683
imp 15684 89
imp 15685 89
imp 569 15686
imp 15687 89
= 621 721
imp 15689 89
all 15690
imp 15691 89
imp 15692 89
imp 720 15693
imp 15694 89
imp 15695 119
imp 15688 15696
all 15697
all 15698
all 15699
spec 734 5 2822
spec 15700 1 15701
spec 732 0 15702
spec 15681 17 15703
spec 15651 51 15704
mp 1167 15705 2822
mp 265 15706 2822
intro 15707
mp 1167 2822 2822
intro 15709
intro 15710
mp 1169 2822 15711
intro 15712
dne 15713
mp 1167 15708 15714
intro 15715
mp 1155 2822 2822
intro 15717
intro 15718
mp 1169 2822 15719
intro 15720
dne 15721
mp 1155 15716 15722
intro 15723
mp 1170 2822 2822
intro 15725
intro 15726
mp 1172 2822 15727
intro 15728
dne 15729
mp 1170 15724 15730
intro 15731
mp 1172 2822 15600
intro 15733
dne 15734
mp 265 15732 15735
intro 15736
mp 1173 15737 2822
mp 12219 2822 15738
intro 15739
gen 15740
mp 1175 2822 15741
intro 15742
dne 15743
mp 15625 2822 15744
intro 15745
gen 15746
mp 1178 2822 15747
intro 15748
dne 15749
intro 15750
gen 15751
gen 15752
mp 1182 15624 15753
intro 15754
= 7433 17
spec 11119 59 2822
* 285 69
= 15758 1
* 4316 5
= 15760 1
= 15760 64
refl 7432
law 15763
subst 15762 1966 127 2822 15764
subst 15761 370 17 2822 15765
= 1 15760
* 285 70
= 8200 15768
* 8208 1
* 621 59
= 15770 15771
all 15772
spec 86 142 2822
spec 15773 5 15774
spec 15769 1 15775
subst 15767 7432 7433 15776 15764
subst 15759 7432 17 15766 15777
mp 15756 15757 15778
intro 15779
mp 11121 2822 15780
intro 15781
gen 15782
mp 373 2822 15783
intro 15784
dne 15785
mp 11087 2822 15786
intro 15787
gen 15788
mp 373 2822 15789
intro 15790
dne 15791
intro 15792
intro 15793
gen 15794
gen 15795
gen 15796
mp 1136 15755 15797
intro 15798
imp 1206 89
all 15800
imp 15801 89
imp 1125 15802
all 15803
imp 1179 89
all 15805
imp 15806 89
ind 1125
spec 15805 51 2822
spec 320 1 2822
mp 320 15809 15810
intro 15811
mp 15807 15808 15812
imp 2585 89
all 15814
imp 15815 89
spec 15814 1494 2822
s 8049
+ 15818 1
= 15819 2560
imp 15820 89
all 15821
imp 15822 89
+ 2565 8049
= 17 15824
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
imp 15823 15829
imp 15830 89
imp 15831 89
imp 2557 15832
imp 15833 89
imp 15834 89
imp 265 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
imp 1080 15843
= 5910 906
imp 15845 89
all 15846
imp 15847 89
+ 911 5908
= 17 15849
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 15848 15854
imp 15855 89
imp 15856 89
imp 12425 15857
imp 15858 89
imp 15859 89
imp 265 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 1262 15868
all 15869
spec 934 17 2822
spec 15870 5 15871
spec 15844 1 15872
mp 892 15873 2822
mp 931 15817 15874
intro 15875
mp 15816 2822 15876
intro 15877
gen 15878
mp 1124 2822 15879
intro 15880
dne 15881
intro 15882
gen 15883
mp 15804 15813 15884
gen 15885
mp 1127 15799 15886
intro 15887
imp 1036 4137
imp 397 15889
all 15890
imp 15891 89
imp 7052 15892
imp 15893 89
imp 15894 89
imp 1789 1543
imp 12404 995
imp 15897 89
imp 15898 89
all 15899
imp 15900 89
imp 1005 1780
imp 1034 15902
imp 15903 89
imp 15901 15904
imp 15905 89
imp 15906 89
imp 11815 15907
imp 15908 89
imp 15909 89
imp 15896 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
imp 15894 15915
imp 15895 1543
imp 15917 89
imp 15916 15918
imp 15919 89
spec 1118 0 2822
mp 15894 2822 2822
intro 15922
dne 15923
intro 15924
mp 15916 2822 15925
mp 15917 15926 9749
intro 15927
mp 15920 15921 15928
intro 15929
mp 1120 2822 15930
intro 15931
imp 1111 89
all 15933
spec 1029 1 2822
spec 1028 5 15935
imp 993 1658
imp 15937 89
imp 15938 89
all 15939
imp 15940 89
imp 1623 1011
imp 1004 15942
imp 15943 89
imp 15941 15944
imp 15945 89
imp 15946 89
imp 1642 15947
imp 15948 89
imp 15949 89
imp 941 15950
imp 15951 89
imp 15952 89
all 15953
imp 15954 89
imp 2256 15955
imp 2256 89
imp 15957 206
imp 15958 89
imp 15956 15959
imp 15960 89
imp 15961 89
all 15962
imp 15963 89
spec 15962 1 2822
mp 1112 2822 11726
mp 1043 2822 2822
intro 15967
dne 15968
intro 15969
mp 1114 15966 15970
intro 15971
mp 1117 15965 15972
intro 15973
mp 15964 2822 15974
intro 15975
gen 15976
mp 15934 15936 15977
intro 15978
dne 15979
mp 1120 2822 15980
intro 15981
mp 15895 15932 15982
intro 15983
dne 15984
gen 15985
gen 15986
mp 1122 15888 15987
intro 15988
imp 1772 89
all 15990
imp 15991 89
spec 1029 5 2822
spec 15992 1 15993
imp 1396 1082
imp 15995 89
imp 15996 89
all 15997
imp 15998 89
imp 15999 11780
imp 16000 89
imp 16001 89
imp 1050 16002
imp 16003 89
imp 16004 89
imp 1753 16005
imp 16006 89
imp 16007 89
all 16008
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
imp 1691 89
all 16014
imp 16015 89
imp 11788 89
all 16017
imp 16018 89
spec 16014 5 2822
spec 16017 1 2822
mp 1022 16021 2822
intro 16022
mp 16019 16020 16023
intro 16024
mp 16016 2822 16025
intro 16026
gen 16027
mp 1024 2822 16028
intro 16029
dne 16030
mp 16013 2822 16031
intro 16032
gen 16033
mp 1027 15994 16034
intro 16035
dne 16036
gen 16037
gen 16038
mp 1030 15989 16039
intro 16040
imp 349 15992
all 16042
all 16043
= 7 6
imp 16045 89
all 16046
imp 16047 89
imp 11631 15992
imp 4463 89
all 16050
imp 16051 89
imp 349 16052
all 16053
spec 16054 208 2822
spec 16049 1 16055
spec 107 208 2822
mp 16048 16056 16057
gen 16058
intro 16059
all 16049
imp 16043 16061
all 16062
= 7 0
imp 16064 89
all 16065
imp 16066 89
imp 16067 1028
all 16068
ind 16043
spec 196 1 2822
imp 112 201
imp 269 16072
spec 8546 0 8547
spec 16073 1 16074
mp 16067 16075 2822
mp 112 16076 9688
mp 195 16071 16077
intro 16078
dne 16079
intro 16080
gen 16081
mp 16069 16070 16082
imp 1047 89
imp 940 1543
imp 4550 4005
imp 16086 89
imp 16087 89
all 16088
imp 16089 89
imp 2462 1011
imp 1004 16091
imp 16092 89
imp 16090 16093
imp 16094 89
imp 16095 89
imp 16085 16096
imp 16097 89
imp 16098 89
imp 11814 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
spec 15990 0 2822
imp 1047 1543
= 64 5
imp 16107 89
imp 14368 16108
imp 16109 89
imp 16110 89
all 16111
imp 16112 89
imp 207 1097
imp 1091 16114
imp 16115 89
imp 16113 16116
imp 16117 89
imp 16118 89
imp 9735 16119
imp 16120 89
imp 16121 89
imp 16106 16122
imp 16123 89
spec 16102 1 2822
mp 16106 2822 9749
imp 12393 309
imp 16127 89
imp 16128 89
imp 265 16129
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
imp 56 89
imp 16137 16138
imp 16139 89
spec 16111 51 2822
spec 320 17 2822
mp 16137 2822 16142
spec 56 1 2822
mp 56 16143 16144
intro 16145
mp 16140 16141 16146
intro 16147
mp 16113 2822 16148
mp 16115 16149 11727
intro 16150
mp 16118 9750 16151
intro 16152
mp 16121 16126 16153
intro 16154
mp 16124 16125 16155
intro 16156
mp 16104 16105 16157
intro 16158
mp 15992 2822 16159
intro 16160
imp 12030 89
all 16162
imp 16163 89
imp 2662 89
all 16165
imp 16166 89
imp 532 16167
spec 16168 1 2822
+ 252 1
= 16170 17
imp 16171 89
all 16172
imp 16173 89
= 7 252
imp 16175 89
all 16176
imp 16177 89
= 184 15257
imp 16179 89
all 16180
imp 16181 89
+ 15257 1
= 16183 5
imp 16184 89
all 16185
imp 16186 89
imp 16187 201
imp 16182 16188
s 55
spec 8546 16190 8547
spec 16189 5 16191
= 208 16190
= 6 1
imp 16194 201
spec 125 208 2822
spec 16195 16190 16196
= 1 252
= 252 1
+ 1 51
spec 15 1 2822
spec 14 51 16201
+ 5 51
= 1 16203
= 16203 1
+ 1 0
s 16206
s 10179
= 16208 208
add0 1
law 16210
refl 16207
law 16212
subst 16209 16206 1 16211 16213
addS 1 0
law 16215
subst 16205 16207 208 16214 16216
refl 16200
law 16218
subst 16204 16200 208 16217 16219
= 252 208
refl 16190
law 16222
subst 16221 55 1 16144 16223
subst 16199 208 16200 16220 16224
subst 16199 16200 328 16202 16225
subst 16198 16190 328 16226 16223
subst 16194 16200 328 16202 16220
subst 16194 328 16190 16227 16228
mp 16193 16197 16229
mp 16178 16192 16230
= 2070 17
imp 16232 89
all 16233
imp 16234 89
= 16170 1966
imp 16236 89
all 16237
imp 16238 89
= 16183 4316
imp 16240 89
all 16241
imp 16242 89
= 8992 5
imp 16244 89
all 16245
imp 16246 89
imp 16247 16187
imp 16243 16248
+ 15653 1
= 16250 17
imp 16251 89
all 16252
imp 16253 89
= 16250 5
imp 16255 89
all 16256
imp 16257 89
imp 123 16258
imp 16254 16259
all 16260
spec 140 16190 2822
spec 16261 370 16262
spec 16249 5 16263
= 16183 1934
imp 16265 89
all 16266
imp 16267 89
imp 123 16268
imp 332 16269
imp 1365 16270
= 16183 8208
imp 16272 89
all 16273
imp 16274 89
imp 123 16275
imp 332 16276
imp 1622 16277
all 16278
= 16183 163
imp 16280 89
all 16281
imp 16282 89
imp 123 16283
imp 332 16284
imp 1091 16285
all 16286
all 16287
spec 344 51 2822
spec 16288 127 16289
spec 16279 1 16290
spec 16271 1 16291
imp 939 89
imp 11232 89
imp 16294 2069
spec 351 127 2822
spec 16295 51 16296
mp 16293 16297 2822
mp 1004 16292 16298
= 1006 0
mul0 127
law 16301
subst 16300 0 1 9753 16302
subst 2075 370 0 16303 8262
mp 940 2822 16304
intro 16305
mp 206 16306 9690
intro 16307
mp 5110 9689 16308
mp 361 16299 16309
spec 107 1 2822
mp 107 16310 16311
mp 16239 16264 16312
imp 11041 16247
spec 125 370 2822
spec 16314 5 16315
mp 1093 16316 2822
mp 16235 16313 16317
mp 16174 16231 16318
mp 349 16169 16319
imp 2537 89
all 16321
imp 16322 89
imp 12088 89
all 16324
imp 16325 89
imp 3065 2956
imp 16327 89
imp 16328 89
all 16329
imp 16330 89
imp 16331 6314
imp 16332 89
imp 16333 89
imp 2923 16334
imp 16335 89
imp 16336 89
imp 3032 16337
imp 16338 89
imp 16339 89
all 16340
imp 16341 89
imp 16342 89
all 16343
imp 16344 89
= 412 0
imp 2920 16346
imp 2280 16346
imp 5189 2940
all 16349
all 16350
imp 16351 5874
imp 16352 89
imp 16353 89
imp 265 16354
imp 16355 89
imp 16356 89
all 16357
imp 16358 89
imp 16359 89
all 16360
imp 16361 89
imp 16362 2487
imp 16363 89
imp 16364 89
all 16365
imp 16366 89
imp 16367 6002
imp 16368 89
imp 16369 89
imp 16348 16370
imp 16371 89
imp 16372 89
imp 16347 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
spec 16343 183 2822
= 183 0
imp 2286 16380
imp 1579 16380
imp 5529 2305
all 16383
all 16384
imp 16385 5549
imp 16386 89
imp 16387 89
imp 265 16388
imp 16389 89
imp 16390 89
all 16391
imp 16392 89
imp 16393 89
all 16394
imp 16395 89
= 1494 285
imp 16397 89
imp 16396 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
imp 1623 2332
imp 2268 16404
imp 16405 89
imp 16403 16406
imp 16407 89
imp 16408 89
imp 16382 16409
imp 16410 89
imp 16411 89
imp 16381 16412
imp 16413 89
spec 16376 5 2822
mp 2286 2822 2822
intro 16416
dne 16417
intro 16418
mp 16381 2822 16419
mp 1579 2822 2822
intro 16421
dne 16422
intro 16423
mp 16382 2822 16424
imp 2554 1597
all 16426
all 16427
= 14841 2560
imp 16429 89
all 16430
imp 16431 89
+ 2565 10743
= 17 16433
imp 16434 89
all 16435
imp 16436 89
imp 16437 89
imp 16432 16438
imp 16439 89
imp 16440 89
imp 16428 16441
imp 16442 89
imp 16443 89
imp 265 16444
imp 16445 89
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
* 4611 5
= 16453 142
imp 16454 89
imp 16452 16455
imp 16456 89
spec 16401 4611 2822
= 13668 5535
imp 16459 89
all 16460
imp 16461 89
+ 5540 13666
= 17 16463
imp 16464 89
all 16465
imp 16466 89
imp 16467 89
imp 16462 16468
imp 16469 89
imp 16470 89
imp 16385 16471
imp 16472 89
imp 16473 89
imp 265 16474
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 2359 16482
spec 13725 17 13726
spec 16483 1 16484
mp 1656 16485 2822
mp 16452 2822 16486
* 862 17
= 16488 1
* 621 64
* 628 7374
= 16491 1
= 16491 2327
refl 16490
law 16494
subst 16493 64 127 2822 16495
subst 16492 7203 142 2822 16496
* 1 1137
= 1 16491
* 1 8208
* 5 10411
= 16501 59
refl 16500
law 16503
subst 16502 8208 1137 10414 16504
spec 10284 5 10285
* 1624 5
* 8780 17
= 16508 1494
refl 16507
law 16510
subst 16509 1624 4611 10290 16511
= 1 16508
spec 10297 5 10303
subst 16513 16507 16490 16514 16511
subst 16492 16507 16453 16512 16515
subst 16492 16453 16500 16506 16516
subst 16492 16500 16498 16505 16517
subst 16499 16490 16498 16518 16495
subst 16489 16500 16498 16505 16506
subst 16489 16498 16490 16519 16520
subst 16489 16490 142 16497 16521
mp 16454 16487 16522
intro 16523
mp 16457 16458 16524
intro 16525
mp 16403 2822 16526
mp 2268 2822 2822
= 2327 0
subst 2751 127 0 2822 5424
mul0 621
law 16531
subst 16529 0 127 16530 16532
= 1 14064
refl 7203
law 16535
subst 16534 7203 142 2822 16536
subst 9463 7203 0 16533 16537
mp 1579 2822 16538
intro 16539
mp 1092 16528 16540
intro 16541
intro 16542
mp 16405 16527 16543
intro 16544
mp 16408 16425 16545
intro 16546
mp 16411 16420 16547
intro 16548
mp 16414 16415 16549
intro 16550
mp 16378 16379 16551
intro 16552
intro 16553
mp 994 2822 2822
intro 16555
intro 16556
mp 4445 2822 16557
intro 16558
dne 16559
mp 994 16554 16560
intro 16561
mp 1656 2822 2822
intro 16563
intro 16564
mp 4445 2822 16565
intro 16566
dne 16567
mp 1656 16562 16568
intro 16569
mp 4446 16570 2822
mp 16345 2822 16571
intro 16572
gen 16573
mp 4448 2822 16574
intro 16575
dne 16576
intro 16577
mp 4451 2822 2822
intro 16579
intro 16580
mp 4453 2822 16581
intro 16582
dne 16583
mp 4451 16578 16584
intro 16585
mp 4449 2822 2822
intro 16587
intro 16588
mp 4453 2822 16589
intro 16590
dne 16591
mp 4449 16586 16592
intro 16593
mp 4454 2822 2822
intro 16595
intro 16596
mp 4456 2822 16597
intro 16598
dne 16599
mp 4454 16594 16600
intro 16601
mp 4456 2822 13041
intro 16603
dne 16604
mp 943 16602 16605
intro 16606
mp 4457 2822 2822
intro 16608
intro 16609
mp 4459 2822 16610
intro 16611
dne 16612
mp 4457 16607 16613
intro 16614
mp 1641 2822 2822
intro 16616
intro 16617
mp 4459 2822 16618
intro 16619
dne 16620
mp 1641 16615 16621
intro 16622
mp 4460 16623 2822
mp 16326 2822 16624
intro 16625
gen 16626
mp 4462 2822 16627
intro 16628
dne 16629
mp 16323 2822 16630
intro 16631
gen 16632
mp 16051 16320 16633
intro 16634
dne 16635
mp 16164 2822 16636
intro 16637
gen 16638
mp 1095 2822 16639
intro 16640
dne 16641
mp 15992 2822 16642
intro 16643
mp 1097 16161 16644
intro 16645
dne 16646
mp 15992 2822 16647
intro 16648
mp 206 2822 2822
intro 16650
dne 16651
intro 16652
intro 16653
mp 16115 16149 16654
intro 16655
mp 16118 9750 16656
intro 16657
mp 16121 16126 16658
intro 16659
mp 16124 16125 16660
intro 16661
mp 16104 16105 16662
intro 16663
mp 15992 2822 16664
intro 16665
mp 207 16649 16666
intro 16667
dne 16668
mp 15992 2822 16669
intro 16670
intro 12179
mp 16115 16149 16672
intro 16673
mp 16118 9750 16674
intro 16675
mp 16121 16126 16676
intro 16677
mp 16124 16125 16678
intro 16679
mp 16104 16105 16680
intro 16681
mp 15992 2822 16682
intro 16683
mp 16084 16671 16684
intro 16685
dne 16686
intro 16687
imp 2028 16167
spec 16689 1 2822
imp 136 201
imp 844 16691
spec 8546 5 8547
spec 16692 17 16693
mp 349 16694 2822
= 769 6
imp 16696 89
all 16697
imp 16698 89
imp 16699 136
spec 247 5 2822
spec 16700 17 16701
mp 690 16702 2822
mp 488 16695 16703
mp 532 16690 16704
intro 16705
gen 16706
mp 16054 16688 16707
intro 16708
gen 16709
intro 16710
gen 16711
mp 16063 16083 16712
mp 16044 16060 16713
gen 16714
mp 1030 16041 16715
intro 16716
s 8159
+ 16718 1
= 16719 5535
imp 16720 89
all 16721
imp 16722 89
+ 5540 8159
= 17 16724
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
imp 16723 16729
imp 16730 89
imp 16731 89
imp 5797 16732
imp 16733 89
imp 16734 89
imp 265 16735
imp 16736 89
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
all 16741
imp 16742 89
= 7 490
imp 16744 89
all 16745
imp 16746 89
* 1 490
+ 16748 5
= 621 16749
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
imp 16747 16754
imp 16755 89
imp 16756 284
imp 5529 16757
all 16758
all 16759
imp 16760 89
imp 16731 16761
imp 16762 89
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
all 16767
imp 637 284
imp 5189 16769
all 16770
all 16771
imp 16772 89
imp 5873 16773
imp 16774 89
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
= 827 796
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
imp 793 16786
imp 16787 89
imp 16788 284
imp 787 16789
all 16790
all 16791
imp 16792 89
imp 783 16793
imp 16794 89
imp 16795 89
all 16796
imp 16797 89
imp 16798 89
all 16799
imp 16800 89
all 16801
all 16802
spec 819 5 2822
spec 16803 1 16804
spec 817 412 16805
spec 16781 2183 16806
* 621 794
s 16808
+ 16809 1
= 16810 5195
imp 16811 89
all 16812
imp 16813 89
+ 5200 16808
= 17 16815
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
imp 16814 16820
imp 16821 89
imp 16822 89
imp 5837 16823
imp 16824 89
imp 16825 89
imp 265 16826
imp 16827 89
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
all 16832
imp 16833 89
imp 5224 1597
all 16835
all 16836
* 628 827
s 16838
+ 16839 1
= 16840 5230
imp 16841 89
all 16842
imp 16843 89
+ 5235 16838
= 17 16845
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
imp 16844 16850
imp 16851 89
imp 16852 89
imp 16837 16853
imp 16854 89
imp 16855 89
imp 265 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
all 16862
imp 16863 89
= 127 258
imp 16865 89
all 16866
imp 16867 89
imp 16868 89
imp 256 16869
imp 16870 89
= 285 1374
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
imp 1373 16876
imp 16877 89
imp 15194 16878
imp 5189 16879
all 16880
all 16881
= 127 16815
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
imp 16814 16887
imp 16888 89
imp 16889 89
imp 16882 16890
imp 16891 89
imp 16892 89
imp 16871 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
spec 16862 5 2822
spec 16896 1 2822
= 250 15653
imp 16901 89
all 16902
imp 16903 89
+ 15658 51
= 142 16905
imp 16906 89
all 16907
imp 16908 89
imp 16909 89
imp 16904 16910
imp 16911 89
= 328 893
imp 16913 89
all 16914
imp 16915 89
= 328 1412
imp 16917 89
all 16918
imp 16919 89
* 51 142
s 16921
= 7 16922
imp 16923 89
all 16924
imp 16925 89
* 1 16922
+ 16927 5
= 285 16928
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
imp 16926 16933
imp 16934 89
imp 16935 15649
imp 16920 16936
spec 16759 0 2822
spec 16937 51 16938
spec 356 285 2822
mp 16916 16939 16940
mp 16912 16941 2822
mp 265 2822 16942
= 5 628
imp 16944 89
* 289 285
s 16946
= 950 16947
imp 16948 89
all 16949
imp 16950 89
* 1 16947
+ 16952 948
= 621 16953
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
imp 16951 16958
imp 16959 89
+ 289 1
= 16961 2884
imp 16962 89
all 16963
imp 16964 89
+ 15314 1
= 16966 3469
imp 16967 89
all 16968
imp 16969 89
* 15314 621
s 16971
= 7 16972
imp 16973 89
all 16974
imp 16975 89
* 1 16972
+ 16977 5
= 628 16978
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
imp 16976 16983
imp 16984 89
* 15314 142
s 16986
= 7 16987
imp 16988 89
all 16989
imp 16990 89
* 1 16987
+ 16992 5
= 285 16993
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 16991 16998
imp 16999 89
imp 16985 17000
imp 16970 17001
imp 803 16756
imp 5224 17003
all 17004
spec 17005 6 2822
spec 17002 10642 17006
= 16966 6
imp 17008 89
all 17009
imp 17010 89
imp 8543 17011
spec 190 6 2822
spec 17012 628 17013
mp 1313 17014 2822
mp 16965 17007 17015
* 412 621
s 17017
= 7 17018
imp 17019 89
all 17020
imp 17021 89
* 1 17018
+ 17023 5
= 628 17024
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
imp 17022 17029
imp 17030 89
= 1369 16972
imp 17032 89
all 17033
imp 17034 89
+ 16977 1367
= 628 17036
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
imp 17035 17041
imp 17042 89
imp 17031 17043
imp 9268 17044
* 289 628
s 17046
= 1584 17047
imp 17048 89
all 17049
imp 17050 89
* 1 17047
+ 17052 1582
= 794 17053
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
imp 17051 17058
imp 17059 89
imp 803 17060
imp 2880 17061
all 17062
spec 17063 5 2822
spec 17045 1 17064
mp 1313 17065 2822
all 17005
imp 5263 837
all 17068
all 17069
= 769 3469
imp 17071 89
all 17072
imp 17073 89
imp 728 17031
imp 17074 17075
imp 17070 17076
s 2289
= 184 17078
imp 17079 89
all 17080
imp 17081 89
* 183 827
s 17083
= 7 17084
imp 17085 89
all 17086
imp 17087 89
* 1 17084
+ 17089 5
= 1366 17090
imp 17091 89
all 17092
imp 17093 89
imp 17094 89
imp 17088 17095
imp 17096 89
imp 17097 803
imp 17082 17098
all 17099
all 17100
imp 16756 803
imp 5224 17102
imp 17101 17103
all 17104
* 183 1366
s 17106
= 7 17107
imp 17108 89
all 17109
imp 17110 89
* 1 17107
+ 17112 5
= 1581 17113
imp 17114 89
all 17115
imp 17116 89
imp 17117 89
imp 17111 17118
imp 17119 89
imp 17120 836
imp 620 17121
all 17122
all 17123
imp 637 836
imp 844 17125
imp 17124 17126
all 17127
all 17128
* 183 1581
s 17130
= 7 17131
imp 17132 89
all 17133
imp 17134 89
* 1 17131
+ 17136 5
= 2289 17137
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
imp 17135 17142
imp 17143 89
= 1366 630
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
imp 627 17149
imp 17150 89
imp 17144 17151
imp 620 17152
all 17153
all 17154
= 794 747
imp 17156 89
all 17157
imp 17158 89
imp 17159 89
imp 745 17160
imp 17161 89
imp 17162 17097
imp 844 17163
imp 17155 17164
all 17165
all 17166
all 17167
* 183 2289
s 17169
= 7 17170
imp 17171 89
all 17172
imp 17173 89
* 1 17170
+ 17175 5
= 2924 17176
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
imp 17174 17181
imp 17182 89
imp 17183 637
imp 620 17184
all 17185
all 17186
imp 851 17120
imp 844 17188
imp 17187 17189
all 17190
all 17191
all 17192
all 17193
= 3035 829
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
imp 826 17199
imp 17200 89
imp 17201 637
imp 620 17202
all 17203
all 17204
= 2289 630
imp 17206 89
all 17207
imp 17208 89
imp 17209 89
imp 627 17210
imp 17211 89
imp 851 17212
imp 844 17213
imp 17205 17214
all 17215
all 17216
all 17217
all 17218
all 17219
spec 860 285 2822
spec 17220 142 17221
spec 17194 127 17222
spec 17168 17 17223
spec 17129 1412 17224
spec 17105 5 17225
spec 17077 1 17226
mp 17067 17227 2822
mp 5529 17228 2822
mp 284 17229 2822
mp 16756 17066 17230
mp 16960 17016 17231
intro 17232
= 25 794
imp 17234 89
all 17235
imp 17236 89
imp 2076 8543
imp 136 17238
spec 225 5 2822
spec 17239 628 17240
spec 16700 628 16701
mp 5529 17242 2822
mp 17237 17241 17243
mp 16945 17244 2822
mp 1313 17233 17245
mp 962 2822 17246
intro 17247
* 17 1366
s 17249
+ 17250 1
s 6
* 17252 142
s 17253
= 17251 17254
imp 17255 89
all 17256
imp 17257 89
* 1 17254
+ 17259 17249
= 285 17260
imp 17261 89
all 17262
imp 17263 89
imp 17264 89
imp 17258 17265
imp 17266 89
subst 1037 5 628 2822 5160
* 5267 142
s 17269
= 1369 17270
imp 17271 89
all 17272
imp 17273 89
* 1 17270
+ 17275 1367
= 285 17276
imp 17277 89
all 17278
imp 17279 89
imp 17280 89
imp 17274 17281
imp 17282 89
* 2884 127
s 17284
= 7 17285
imp 17286 89
all 17287
imp 17288 89
* 1 17285
+ 17290 5
= 142 17291
imp 17292 89
all 17293
imp 17294 89
imp 17295 89
imp 17289 17296
imp 17297 89
= 9558 17285
imp 17299 89
all 17300
imp 17301 89
+ 17290 628
= 142 17303
imp 17304 89
all 17305
imp 17306 89
imp 17307 89
imp 17302 17308
imp 17309 89
+ 2884 1
* 3469 142
s 17312
= 17311 17313
imp 17314 89
all 17315
imp 17316 89
* 1 17313
+ 17318 794
= 285 17319
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
imp 17317 17324
imp 17325 89
= 7 17313
imp 17327 89
all 17328
imp 17329 89
+ 17318 5
= 285 17331
imp 17332 89
all 17333
imp 17334 89
imp 17335 89
imp 17330 17336
imp 17337 89
imp 17338 9590
imp 17326 17339
* 3614 285
s 17341
= 184 17342
imp 17343 89
all 17344
imp 17345 89
* 1 17342
+ 17347 17
= 621 17348
imp 17349 89
all 17350
imp 17351 89
imp 17352 89
imp 17346 17353
imp 17354 89
= 7 17342
imp 17356 89
all 17357
imp 17358 89
+ 17347 5
= 621 17360
imp 17361 89
all 17362
imp 17363 89
imp 17364 89
imp 17359 17365
imp 17366 89
imp 17367 119
imp 17355 17368
all 17369
= 184 17018
imp 17371 89
all 17372
imp 17373 89
+ 17023 17
= 628 17375
imp 17376 89
all 17377
imp 17378 89
imp 17379 89
imp 17374 17380
imp 17381 89
imp 17031 119
imp 17382 17383
all 17384
all 17385
= 794 571
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
imp 569 17391
imp 17392 89
= 794 721
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
imp 720 17398
imp 17399 89
imp 17400 119
imp 17393 17401
all 17402
all 17403
all 17404
spec 734 127 2822
spec 17405 17 17406
spec 17386 628 17407
spec 17370 621 17408
spec 17340 1 17409
* 2884 285
s 17411
= 9558 17412
imp 17413 89
all 17414
imp 17415 89
* 1 17412
+ 17417 628
= 621 17418
imp 17419 89
all 17420
imp 17421 89
imp 17422 89
imp 17416 17423
imp 17424 89
= 17311 2884
imp 17426 89
all 17427
imp 17428 89
+ 3469 1
= 17430 3469
imp 17431 89
all 17432
imp 17433 89
* 3469 621
s 17435
= 7 17436
imp 17437 89
all 17438
imp 17439 89
* 1 17436
+ 17441 5
= 628 17442
imp 17443 89
all 17444
imp 17445 89
imp 17446 89
imp 17440 17447
imp 17448 89
imp 17449 17338
imp 17434 17450
spec 17005 628 2822
spec 17451 621 17452
spec 107 1412 2822
mp 17429 17453 17454
mp 17425 17455 2822
mp 17310 17410 17456
= 184 534
imp 17458 89
all 17459
imp 17460 89
* 1 534
+ 17462 17
= 285 17463
imp 17464 89
all 17465
imp 17466 89
imp 17467 89
imp 17461 17468
imp 17469 89
subst 17470 5 628 2822 2822
mp 17298 17457 17471
subst 17283 621 1 17472 2822
subst 17267 628 5 17268 17473
mp 962 2822 17474
intro 17475
mp 16945 17248 17476
intro 17477
dne 17478
intro 17479
intro 17480
gen 17481
gen 17482
mp 5797 2822 17483
mp 16731 17484 2822
intro 17485
mp 16734 16943 17486
intro 17487
mp 16737 16900 17488
intro 17489
mp 16898 16899 17490
intro 17491
intro 17492
mp 16760 2822 2822
intro 17494
intro 17495
mp 16762 2822 17496
intro 17497
dne 17498
mp 16760 17493 17499
intro 17500
mp 16731 2822 2822
intro 17502
intro 17503
mp 16762 2822 17504
intro 17505
dne 17506
mp 16731 17501 17507
intro 17508
mp 16763 17509 2822
mp 16864 2822 17510
intro 17511
gen 17512
mp 16765 2822 17513
intro 17514
dne 17515
mp 16834 2822 17516
intro 17517
gen 17518
mp 16768 16807 17519
intro 17520
dne 17521
intro 17522
mp 783 2822 2822
intro 17524
intro 17525
mp 882 2822 17526
intro 17527
dne 17528
mp 783 17523 17529
intro 17530
mp 880 2822 2822
intro 17532
intro 17533
mp 882 2822 17534
intro 17535
dne 17536
mp 880 17531 17537
intro 17538
mp 883 2822 2822
intro 17540
intro 17541
mp 885 2822 17542
intro 17543
dne 17544
mp 883 17539 17545
intro 17546
mp 885 2822 15600
intro 17548
dne 17549
mp 265 17547 17550
intro 17551
mp 886 17552 2822
mp 16743 2822 17553
intro 17554
gen 17555
mp 888 2822 17556
intro 17557
dne 17558
mp 5794 2822 17559
intro 17560
gen 17561
mp 891 2822 17562
intro 17563
dne 17564
intro 17565
gen 17566
gen 17567
gen 17568
mp 935 16717 17569
intro 17570
* 412 628
s 17572
= 7 17573
imp 17574 89
all 17575
imp 17576 89
* 1 17573
+ 17578 5
= 794 17579
imp 17580 89
all 17581
imp 17582 89
imp 17583 89
imp 17577 17584
imp 17585 89
imp 17586 89
all 17587
imp 836 89
all 17589
imp 17590 89
= 1366 277
imp 17592 89
all 17593
imp 17594 89
imp 17595 89
imp 275 17596
imp 17597 89
imp 17598 89
all 17599
imp 17600 89
all 17601
spec 449 621 2822
spec 17602 285 17603
spec 17591 5 17604
= 184 17573
imp 17606 89
all 17607
imp 17608 89
+ 17578 17
= 794 17610
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
imp 17609 17615
imp 17616 89
* 322 794
s 17618
= 7 17619
imp 17620 89
all 17621
imp 17622 89
* 1 17619
+ 17624 5
= 827 17625
imp 17626 89
all 17627
imp 17628 89
imp 17629 89
imp 17623 17630
imp 17631 89
* 322 621
s 17633
= 184 17634
imp 17635 89
all 17636
imp 17637 89
* 1 17634
+ 17639 17
= 628 17640
imp 17641 89
all 17642
imp 17643 89
imp 17644 89
imp 17638 17645
imp 17646 89
= 7 17634
imp 17648 89
all 17649
imp 17650 89
+ 17639 5
= 628 17652
imp 17653 89
all 17654
imp 17655 89
imp 17656 89
imp 17651 17657
imp 17658 89
imp 17659 119
imp 17647 17660
* 667 628
s 17662
= 184 17663
imp 17664 89
all 17665
imp 17666 89
* 1 17663
+ 17668 17
= 794 17669
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
imp 17667 17674
imp 17675 89
= 7 17663
imp 17677 89
all 17678
imp 17679 89
+ 17668 5
= 794 17681
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
imp 17680 17686
imp 17687 89
imp 17688 119
imp 17676 17689
all 17690
* 412 794
s 17692
= 184 17693
imp 17694 89
all 17695
imp 17696 89
* 1 17693
+ 17698 17
= 827 17699
imp 17700 89
all 17701
imp 17702 89
imp 17703 89
imp 17697 17704
imp 17705 89
= 7 17693
imp 17707 89
all 17708
imp 17709 89
+ 17698 5
= 827 17711
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
imp 17710 17716
imp 17717 89
imp 17718 119
imp 17706 17719
all 17720
all 17721
= 1366 571
imp 17723 89
all 17724
imp 17725 89
imp 17726 89
imp 569 17727
imp 17728 89
= 1366 721
imp 17730 89
all 17731
imp 17732 89
imp 17733 89
imp 720 17734
imp 17735 89
imp 17736 119
imp 17729 17737
all 17738
all 17739
all 17740
spec 734 285 2822
spec 17741 142 17742
spec 17722 17 17743
spec 17691 1 17744
spec 17661 5 17745
= 769 142
imp 17747 89
all 17748
imp 17749 89
= 323 285
imp 17751 89
all 17752
imp 17753 89
imp 17632 17659
imp 17754 17755
imp 787 17098
all 17757
spec 17758 17 2822
spec 17756 1 17759
mp 17750 17760 2822
mp 17586 17761 2822
mp 15313 17746 17762
mp 15488 17763 2822
subst 17632 1 5 17764 2822
mp 17617 2822 17765
intro 17766
gen 17767
mp 17588 17605 17768
intro 17769
dne 17770
intro 17771
intro 17772
intro 17773
gen 17774
gen 17775
gen 17776
gen 17777
gen 17778
gen 17779
gen 17780
mp 861 17571 17781
intro 17782
imp 477 397
imp 361 17784
all 17785
+ 285 17
+ 17787 1
= 17788 5
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
imp 17786 17793
imp 17794 89
imp 17795 89
imp 361 17796
imp 17797 89
imp 17798 89
all 17799
+ 621 127
+ 17801 1
= 17802 5
imp 17803 89
all 17804
imp 17805 89
imp 17806 89
imp 400 17807
imp 17808 89
imp 17809 89
imp 361 17810
imp 17811 89
imp 17812 89
all 17813
imp 17814 89
spec 410 128 2822
spec 17815 5 17816
imp 836 284
imp 947 17818
all 17819
all 17820
imp 17821 89
imp 1230 17822
imp 17823 89
imp 17824 89
all 17825
imp 17826 89
imp 17827 89
all 17828
imp 17829 89
imp 803 754
imp 787 17831
all 17832
all 17833
imp 17834 89
all 17835
imp 12645 397
imp 361 17837
all 17838
imp 836 754
imp 947 17840
all 17841
all 17842
imp 17843 89
all 17844
imp 17845 89
imp 9458 17846
imp 17839 17847
imp 361 17848
imp 17097 754
imp 620 17850
all 17851
all 17852
imp 17853 89
all 17854
imp 17855 89
imp 12732 17856
imp 400 17857
imp 361 17858
all 17859
= 1581 630
imp 17861 89
all 17862
imp 17863 89
imp 17864 89
imp 627 17865
imp 17866 89
imp 17867 754
imp 620 17868
all 17869
all 17870
imp 17871 89
all 17872
imp 17873 89
imp 15359 17874
imp 400 17875
imp 361 17876
all 17877
all 17878
spec 767 142 2822
spec 17879 127 17880
spec 17860 17 17881
spec 17849 1 17882
mp 361 17883 2822
mp 17786 17884 2822
= 1460 17787
imp 17886 89
all 17887
imp 17888 89
= 1573 17801
imp 17890 89
all 17891
imp 17892 89
imp 17806 9458
imp 17893 17894
imp 123 12732
imp 12696 17896
all 17897
spec 140 142 2822
spec 17898 11007 17899
spec 17895 1 17900
= 11007 11007
spec 17887 5 2822
refl 11007
law 17904
mp 17902 17903 17905
intro 17906
mp 17889 17901 17907
mp 17792 17908 2822
mp 11232 17885 17909
imp 17097 284
imp 1313 17911
all 17912
all 17913
imp 17914 89
imp 2686 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
all 17921
imp 17922 89
* 667 127
s 17924
= 323 17925
imp 17926 89
all 17927
imp 17928 89
* 1 17925
+ 17930 142
= 5 17931
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
imp 17929 17936
imp 17937 89
= 142 16749
imp 17939 89
all 17940
imp 17941 89
imp 17942 89
imp 16747 17943
imp 17944 89
= 127 16749
imp 17946 89
all 17947
imp 17948 89
imp 17949 89
imp 16747 17950
imp 17951 89
imp 17945 17952
imp 947 17953
all 17954
all 17955
imp 17956 89
imp 17938 17957
imp 17958 89
imp 17959 89
all 17960
imp 12645 525
imp 361 17962
all 17963
imp 9462 606
imp 361 17965
all 17966
* 893 142
s 17968
= 184 17969
imp 17970 89
all 17971
imp 17972 89
* 1 17969
+ 17974 17
= 5 17975
imp 17976 89
all 17977
imp 17978 89
imp 17979 89
imp 17973 17980
imp 17981 89
= 285 630
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
imp 627 17987
imp 17988 89
imp 17989 644
imp 1313 17990
all 17991
all 17992
imp 17993 89
imp 17982 17994
imp 17995 89
imp 17996 89
all 17997
imp 17998 89
imp 393 17999
imp 17967 18000
imp 602 18001
imp 393 481
imp 361 18003
all 18004
= 5 15481
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
imp 15480 18010
imp 18011 89
= 621 796
imp 18013 89
all 18014
imp 18015 89
imp 18016 89
imp 793 18017
imp 18018 89
= 127 796
imp 18020 89
all 18021
imp 18022 89
imp 18023 89
imp 793 18024
imp 18025 89
imp 18019 18026
imp 620 18027
all 18028
all 18029
imp 18030 89
imp 18012 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 477 18036
imp 18005 18037
imp 473 18038
all 18039
spec 660 1 2822
spec 659 5 18041
spec 18040 127 18042
spec 18002 17 18043
mp 332 18044 2822
mp 17964 18045 2822
= 17802 17
imp 18047 89
all 18048
imp 18049 89
= 128 17801
imp 18051 89
all 18052
imp 18053 89
+ 628 142
= 143 18055
imp 18056 89
all 18057
imp 18058 89
+ 18055 1
= 18060 5
imp 18061 89
all 18062
imp 18063 89
imp 18064 739
imp 18059 18065
spec 12346 17787 12347
spec 18066 5 18067
+ 17 285
= 18069 17787
spec 18052 285 2822
spec 5440 285 5441
mp 18070 18071 18072
intro 18073
mp 18054 18068 18074
mp 18050 18075 2822
mp 132 18046 18076
imp 17120 284
imp 1408 18078
all 18079
all 18080
imp 18081 89
imp 4267 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
imp 18087 89
all 18088
imp 18089 89
spec 18088 1 2822
imp 836 17952
imp 947 18092
all 18093
all 18094
imp 18095 89
imp 17938 18096
imp 18097 89
spec 17918 17 2822
mp 17938 2822 2822
= 285 17024
imp 18101 89
all 18102
imp 18103 89
imp 18104 89
imp 17022 18105
imp 18106 89
= 142 17024
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
imp 17022 18112
imp 18113 89
imp 18107 18114
imp 9243 18115
= 285 796
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
imp 793 18121
imp 18122 89
imp 18019 18123
imp 1408 18124
all 18125
spec 18126 5 2822
spec 18116 1 18127
mp 947 18128 2822
* 412 827
s 18130
= 7 18131
imp 18132 89
all 18133
imp 18134 89
* 1 18131
+ 18136 5
= 1366 18137
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
imp 18135 18142
imp 18143 89
imp 18144 18107
imp 9243 18145
imp 17120 18019
imp 1408 18147
all 18148
spec 18149 5 2822
spec 18146 1 18150
mp 947 18151 2822
mp 836 18152 2822
mp 17945 18129 18153
intro 18154
intro 18155
gen 18156
gen 18157
mp 18095 18100 18158
intro 18159
mp 18098 18099 18160
intro 18161
mp 17920 18091 18162
intro 18163
intro 18164
mp 17956 2822 2822
intro 18166
intro 18167
mp 17958 2822 18168
intro 18169
dne 18170
mp 17956 18165 18171
intro 18172
intro 18100
intro 18174
mp 17958 2822 18175
intro 18176
dne 18177
mp 17938 18173 18178
intro 18179
mp 17959 18180 2822
mp 18090 2822 18181
intro 18182
gen 18183
mp 17961 18077 18184
intro 18185
dne 18186
mp 17923 2822 18187
intro 18188
gen 18189
mp 17836 17910 18190
intro 18191
dne 18192
intro 18193
mp 17792 2822 2822
intro 18195
intro 18196
mp 17794 2822 18197
intro 18198
dne 18199
mp 17792 18194 18200
intro 18201
mp 17786 2822 2822
intro 18203
intro 18204
mp 17794 2822 18205
intro 18206
dne 18207
mp 17786 18202 18208
intro 18209
mp 17795 2822 2822
intro 18211
intro 18212
mp 17797 2822 18213
intro 18214
dne 18215
mp 17795 18210 18216
intro 18217
mp 361 2822 2822
intro 18219
intro 18220
mp 17797 2822 18221
intro 18222
dne 18223
mp 361 18218 18224
intro 18225
mp 17798 18226 2822
mp 17830 2822 18227
intro 18228
gen 18229
mp 17800 17817 18230
intro 18231
dne 18232
gen 18233
gen 18234
gen 18235
gen 18236
mp 820 17783 18237
intro 18238
imp 803 17952
imp 2117 18240
all 18241
all 18242
imp 18243 89
all 18244
imp 18245 89
imp 393 18246
all 18247
spec 18247 5 2822
mp 8408 18249 8434
intro 18250
= 184 322
imp 18252 89
all 18253
imp 18254 89
imp 18255 18240
all 18256
all 18257
imp 18258 89
all 18259
imp 18260 89
imp 532 18261
imp 18247 18262
all 18263
= 2 17
imp 18265 89
all 18266
imp 18267 89
imp 269 755
all 18269
all 18270
imp 18271 89
all 18272
imp 18273 89
imp 18268 18274
ind 18247
= 0 277
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
imp 275 18281
imp 18282 89
imp 16756 18283
imp 269 18284
all 18285
all 18286
spec 18272 0 2822
= 184 17
imp 18289 89
all 18290
imp 18291 89
spec 196 5 2822
= 769 0
imp 18294 89
all 18295
imp 18296 89
imp 112 8543
imp 18297 18298
spec 15368 0 15369
spec 18299 5 18300
mp 269 18301 2822
spec 112 5 2822
mp 18268 18302 18303
mp 18292 18293 18304
intro 18305
dne 18306
intro 18307
intro 18308
gen 18309
gen 18310
mp 18287 18288 18311
intro 18312
intro 18313
mp 18275 18276 18314
mp 393 2822 2822
= 184 667
imp 18317 89
all 18318
imp 18319 89
imp 836 644
imp 18320 18321
all 18322
all 18323
imp 18324 89
all 18325
imp 18326 89
imp 17031 89
all 18328
imp 803 89
all 18330
imp 18331 89
= 827 277
imp 18333 89
all 18334
imp 18335 89
imp 18336 89
imp 275 18337
imp 18338 89
imp 18339 89
all 18340
imp 18341 89
all 18342
spec 449 285 2822
spec 18343 142 18344
spec 18332 5 18345
imp 17097 18026
imp 897 18347
all 18348
all 18349
imp 18350 89
all 18351
imp 18352 89
s 4567
= 184 18354
imp 18355 89
all 18356
imp 18357 89
* 1 18354
+ 18359 17
= 5 18360
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
imp 18358 18365
imp 18366 89
imp 18123 18026
imp 787 18368
all 18369
all 18370
imp 18371 89
imp 18367 18372
imp 18373 89
imp 18374 89
all 18375
imp 12645 2168
imp 361 18377
all 18378
s 4574
= 184 18380
imp 18381 89
all 18382
imp 18383 89
* 1 18380
+ 18385 17
= 5 18386
imp 18387 89
all 18388
imp 18389 89
imp 18390 89
imp 18384 18391
imp 18392 89
= 621 829
imp 18394 89
all 18395
imp 18396 89
imp 18397 89
imp 826 18398
imp 18399 89
= 127 829
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 826 18405
imp 18406 89
imp 18400 18407
imp 947 18408
all 18409
all 18410
imp 18411 89
imp 18393 18412
imp 18413 89
imp 18414 89
all 18415
imp 18416 89
imp 12645 18417
imp 18379 18418
imp 8597 18419
imp 393 2833
imp 361 18421
all 18422
= 5 17610
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
imp 17609 18428
imp 18429 89
= 628 17090
imp 18431 89
all 18432
imp 18433 89
imp 18434 89
imp 17088 18435
imp 18436 89
= 127 17090
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
imp 17088 18442
imp 18443 89
imp 18437 18444
imp 620 18445
all 18446
all 18447
imp 18448 89
imp 18430 18449
imp 18450 89
imp 18451 89
all 18452
imp 18453 89
imp 9462 18454
imp 18423 18455
imp 8626 18456
all 18457
= 794 630
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
imp 627 18463
imp 18464 89
imp 18465 644
imp 620 18466
all 18467
all 18468
imp 18469 89
imp 616 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
imp 393 18475
imp 609 18476
imp 602 18477
all 18478
all 18479
spec 660 5 2822
spec 18480 127 18481
spec 18458 17 18482
spec 18420 1 18483
mp 473 18484 2822
= 8 628
imp 18486 89
all 18487
imp 18488 89
imp 18489 2168
imp 361 18490
spec 18491 1 2822
mp 361 18492 2822
= 143 621
imp 18494 89
all 18495
imp 18496 89
imp 11232 123
imp 8514 18498
spec 140 1 2822
spec 139 127 18500
spec 18499 285 18501
mp 477 18502 2822
mp 18497 18503 2822
mp 9462 18493 18504
intro 18505
intro 18506
gen 18507
mp 484 18485 18508
= 2282 142
imp 18510 89
all 18511
imp 18512 89
imp 15359 123
imp 17237 18514
spec 139 621 18500
spec 18515 127 18516
* 322 628
s 18518
= 7 18519
imp 18520 89
all 18521
imp 18522 89
* 1 18519
+ 18524 5
= 794 18525
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
imp 18523 18530
imp 18531 89
= 8 794
imp 18533 89
all 18534
imp 18535 89
imp 18532 18536
= 8 827
imp 18538 89
all 18539
imp 18540 89
imp 836 18541
all 18542
= 8 1366
imp 18544 89
all 18545
imp 18546 89
imp 17598 18547
all 18548
all 18549
spec 665 621 2822
spec 18550 285 18551
spec 18543 17 18552
spec 18537 1 18553
mp 17031 18554 2822
mp 18489 18517 18555
mp 18513 18556 2822
mp 477 18509 18557
imp 17120 18407
imp 2554 18559
all 18560
all 18561
imp 18562 89
all 18563
imp 18564 89
spec 18563 1 2822
= 5 285
imp 18567 89
= 769 628
imp 18569 89
all 18570
imp 18571 89
= 621 17711
imp 18573 89
all 18574
imp 18575 89
imp 18576 89
imp 17710 18577
imp 18578 89
= 142 17711
imp 18580 89
all 18581
imp 18582 89
imp 18583 89
imp 17710 18584
imp 18585 89
imp 18579 18586
imp 18572 18587
= 285 17090
imp 18589 89
all 18590
imp 18591 89
imp 18592 89
imp 17088 18593
imp 18594 89
imp 18437 18595
imp 1313 18596
all 18597
spec 18598 5 2822
spec 18588 1 18599
mp 787 18600 2822
* 412 1366
s 18602
= 7 18603
imp 18604 89
all 18605
imp 18606 89
* 1 18603
+ 18608 5
= 1581 18609
imp 18610 89
all 18611
imp 18612 89
imp 18613 89
imp 18607 18614
imp 18615 89
imp 18616 18579
imp 18572 18617
imp 17144 18437
imp 1313 18619
all 18620
spec 18621 5 2822
spec 18618 1 18622
mp 787 18623 2822
mp 17097 18624 2822
mp 18123 18601 18625
intro 18626
spec 17239 285 17240
spec 16700 285 16701
mp 897 18629 2822
mp 8519 18628 18630
mp 18568 18631 2822
mp 787 18627 18632
mp 18026 2822 18633
intro 18634
* 6 794
s 18636
= 184 18637
imp 18638 89
all 18639
imp 18640 89
* 1 18637
+ 18642 17
= 142 18643
imp 18644 89
all 18645
imp 18646 89
imp 18647 89
imp 18641 18648
imp 18649 89
subst 1037 5 285 2822 5160
* 893 827
s 18652
= 7 18653
imp 18654 89
all 18655
imp 18656 89
* 1 18653
+ 18658 5
= 1366 18659
imp 18660 89
all 18661
imp 18662 89
imp 18663 89
imp 18657 18664
imp 18665 89
* 1412 794
s 18667
= 7 18668
imp 18669 89
all 18670
imp 18671 89
* 1 18668
+ 18673 5
= 142 18674
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
imp 18672 18679
imp 18680 89
= 323 18653
imp 18682 89
all 18683
imp 18684 89
+ 18658 142
= 1366 18686
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
imp 18685 18691
imp 18692 89
* 1412 1366
s 18694
= 2674 18695
imp 18696 89
all 18697
imp 18698 89
* 1 18695
+ 18700 285
= 1581 18701
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
imp 18699 18706
imp 18707 89
= 7 18695
imp 18709 89
all 18710
imp 18711 89
+ 18700 5
= 1581 18713
imp 18714 89
all 18715
imp 18716 89
imp 18717 89
imp 18712 18718
imp 18719 89
imp 18720 11253
imp 18708 18721
* 2884 1581
s 18723
= 184 18724
imp 18725 89
all 18726
imp 18727 89
* 1 18724
+ 18729 17
= 2289 18730
imp 18731 89
all 18732
imp 18733 89
imp 18734 89
imp 18728 18735
imp 18736 89
= 7 18724
imp 18738 89
all 18739
imp 18740 89
+ 18729 5
= 2289 18742
imp 18743 89
all 18744
imp 18745 89
imp 18746 89
imp 18741 18747
imp 18748 89
imp 18749 119
imp 18737 18750
all 18751
* 412 2289
s 18753
= 184 18754
imp 18755 89
all 18756
imp 18757 89
* 1 18754
+ 18759 17
= 2924 18760
imp 18761 89
all 18762
imp 18763 89
imp 18764 89
imp 18758 18765
imp 18766 89
= 7 18754
imp 18768 89
all 18769
imp 18770 89
+ 18759 5
= 2924 18772
imp 18773 89
all 18774
imp 18775 89
imp 18776 89
imp 18771 18777
imp 18778 89
imp 18779 119
imp 18767 18780
all 18781
all 18782
= 3035 571
imp 18784 89
all 18785
imp 18786 89
imp 18787 89
imp 569 18788
imp 18789 89
= 3035 721
imp 18791 89
all 18792
imp 18793 89
imp 18794 89
imp 720 18795
imp 18796 89
imp 18797 119
imp 18790 18798
all 18799
all 18800
all 18801
spec 734 827 2822
spec 18802 794 18803
spec 18783 285 18804
spec 18752 127 18805
spec 18722 1 18806
mp 18693 18807 2822
mp 18666 18808 2822
subst 18681 127 1 18809 2822
intro 18810
* 6 1366
s 18812
= 184 18813
imp 18814 89
all 18815
imp 18816 89
* 1 18813
+ 18818 17
= 1581 18819
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
imp 18817 18824
imp 18825 89
refl 285
law 18827
subst 2834 285 5 18651 18828
subst 18826 5 285 18829 2822
mp 18666 18811 18830
subst 18650 285 5 18651 18831
mp 18026 2822 18832
intro 18833
mp 18568 18635 18834
intro 18835
dne 18836
intro 18837
intro 18838
gen 18839
gen 18840
mp 18350 18566 18841
intro 18842
intro 18843
mp 18371 2822 2822
intro 18845
intro 18846
mp 18373 2822 18847
intro 18848
dne 18849
mp 18371 18844 18850
intro 18851
mp 18367 2822 2822
intro 18853
intro 18854
mp 18373 2822 18855
intro 18856
dne 18857
mp 18367 18852 18858
intro 18859
mp 18374 18860 2822
mp 18565 2822 18861
intro 18862
gen 18863
mp 18376 18558 18864
intro 18865
dne 18866
mp 18353 2822 18867
intro 18868
gen 18869
mp 18329 18346 18870
intro 18871
dne 18872
mp 18327 2822 18873
intro 18874
gen 18875
mp 18245 18316 18876
intro 18877
dne 18878
intro 18879
= 25 183
imp 18881 89
all 18882
imp 18883 89
imp 201 123
imp 18884 18885
spec 139 208 18500
spec 18886 17 18887
spec 117 1 2822
mp 117 18888 18889
mp 532 18890 2822
mp 393 18880 18891
intro 18892
intro 18893
gen 18894
mp 18264 18315 18895
mp 18248 18251 18896
intro 18897
intro 18898
intro 18899
gen 18900
gen 18901
gen 18902
gen 18903
mp 768 18239 18904
intro 18905
+ 579 5
= 18907 285
imp 18908 89
all 18909
imp 18910 89
imp 18911 89
imp 720 18912
imp 18913 89
+ 579 17
= 18915 285
imp 18916 89
all 18917
imp 18918 89
imp 18919 89
imp 569 18920
imp 18921 89
= 769 18354
imp 18923 89
all 18924
imp 18925 89
* 18354 1
+ 18927 127
= 18928 621
imp 18929 89
all 18930
imp 18931 89
imp 18932 89
imp 18926 18933
imp 18934 89
= 7 18354
imp 18936 89
all 18937
imp 18938 89
+ 18927 5
= 18940 621
imp 18941 89
all 18942
imp 18943 89
imp 18944 89
imp 18939 18945
imp 18946 89
imp 18947 2075
imp 18935 18948
* 18380 1
+ 18950 17
= 18951 628
imp 18952 89
all 18953
imp 18954 89
imp 18955 89
imp 18384 18956
imp 18957 89
= 7 18380
imp 18959 89
all 18960
imp 18961 89
+ 18950 5
= 18963 628
imp 18964 89
all 18965
imp 18966 89
imp 18967 89
imp 18962 18968
imp 18969 89
imp 18970 119
imp 18958 18971
all 18972
= 691 794
imp 18974 89
all 18975
imp 18976 89
imp 18977 89
imp 690 18978
imp 18979 89
= 418 794
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
imp 416 18985
imp 18986 89
imp 18987 119
imp 18980 18988
all 18989
all 18990
spec 710 142 2822
spec 18991 270 18992
spec 18973 5 18993
spec 18949 1 18994
+ 18359 5
= 621 18996
imp 18997 89
all 18998
imp 18999 89
imp 19000 89
imp 18939 19001
imp 19002 89
imp 19003 18947
* 623 1
+ 19005 5
= 19006 628
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
imp 627 19011
imp 19012 89
imp 637 19013
all 19014
= 794 277
imp 19016 89
all 19017
imp 19018 89
imp 19019 89
imp 275 19020
imp 19021 89
= 432 794
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
imp 275 19027
imp 19028 89
imp 19022 19029
all 19030
all 19031
spec 715 142 2822
spec 19032 127 19033
spec 19015 17 19034
spec 19004 5 19035
mp 578 19036 2822
mp 18922 18995 19037
spec 19004 1 19035
mp 728 19039 2822
mp 18914 19038 19040
intro 19041
intro 19042
gen 19043
gen 19044
gen 19045
gen 19046
gen 19047
mp 735 18906 19048
intro 19049
mp 275 2822 2822
intro 19051
intro 19052
mp 283 2822 19053
intro 19054
dne 19055
mp 275 2822 19056
mp 281 2822 2822
intro 19058
intro 19059
mp 283 2822 19060
intro 19061
dne 19062
spec 18917 1 2822
* 537 5
+ 19065 17
= 19066 1
subst 2773 142 277 2822 9593
= 19066 42
= 579 570
spec 66 271 2822
spec 19070 1 19071
refl 432
law 19073
subst 19069 431 276 19072 19074
subst 19067 277 142 19068 19075
mp 433 19064 19076
intro 19077
mp 18919 2822 19078
intro 19079
gen 19080
mp 280 19063 19081
intro 19082
dne 19083
mp 436 19057 19084
intro 19085
intro 19086
gen 19087
gen 19088
gen 19089
gen 19090
mp 716 19050 19091
intro 19092
imp 677 89
all 19094
+ 672 17
= 673 19096
= 9580 5439
= 142 127
imp 19098 19099
spec 9585 17 9586
spec 19100 672 19101
+ 15171 142
= 19103 1
* 667 1
+ 19105 127
+ 15171 127
= 19106 19107
= 769 667
imp 19109 89
all 19110
imp 19111 89
= 323 893
imp 19113 89
all 19114
imp 19115 89
+ 967 127
= 19117 621
+ 19105 142
= 19119 621
imp 19120 219
imp 19118 19121
imp 19116 19122
= 2674 1412
imp 19124 89
all 19125
imp 19126 89
+ 1317 142
= 19128 628
* 893 1
+ 19130 285
= 19131 628
imp 19132 219
imp 19129 19133
imp 19127 19134
all 19135
= 3468 2884
imp 19137 89
all 19138
imp 19139 89
+ 1413 285
= 19141 794
* 1412 1
+ 19143 17
= 19144 794
imp 19145 219
imp 19142 19146
imp 19140 19147
all 19148
all 19149
= 323 3469
imp 19151 89
all 19152
imp 19153 89
+ 2885 127
= 19155 827
* 2884 1
+ 19157 17
= 19158 827
imp 19159 219
imp 19156 19160
imp 19154 19161
all 19162
all 19163
all 19164
all 9514
spec 685 285 2822
spec 19166 142 19167
spec 19165 17 19168
spec 19150 127 19169
spec 19136 1 19170
spec 19123 5 19171
mp 19112 19172 2822
mp 677 19173 2822
mp 674 19174 2822
mp 123 12260 19175
= 2674 893
imp 19177 89
all 19178
imp 19179 89
= 19103 621
= 19106 621
imp 19182 393
imp 19181 19183
imp 19180 19184
= 3468 1412
imp 19186 89
all 19187
imp 19188 89
+ 1317 285
= 19190 628
+ 19130 142
= 19192 628
imp 19193 219
imp 19191 19194
imp 19189 19195
all 19196
= 9558 2884
imp 19198 89
all 19199
imp 19200 89
+ 1413 621
= 19202 794
imp 19203 19146
imp 19201 19204
all 19205
all 19206
spec 19165 127 19168
spec 19207 17 19208
spec 19197 5 19209
spec 19185 1 19210
mp 671 19211 2822
mp 674 19212 2822
mp 677 19213 2822
mp 219 19176 19214
subst 1037 5 1 19215 5160
subst 4137 1 5 19216 4211
refl 19096
law 19218
subst 19108 5 1 19217 19219
= 1 19117
refl 676
law 19222
subst 19221 676 285 2822 19223
subst 3310 676 19096 19220 19224
subst 19104 285 19096 19225 2822
mp 19097 19102 19226
mp 15063 2822 19227
intro 19228
gen 19229
mp 19095 2822 19230
intro 19231
dne 19232
mp 37 2822 19233
intro 19234
gen 19235
mp 694 2822 19236
intro 19237
dne 19238
intro 19239
mp 702 2822 2822
intro 19241
intro 19242
mp 704 2822 19243
intro 19244
dne 19245
mp 702 19240 19246
intro 19247
mp 416 2822 2822
intro 19249
intro 19250
mp 704 2822 19251
intro 19252
dne 19253
mp 416 19248 19254
intro 19255
mp 705 19256 2822
intro 19257
mp 695 2822 2822
intro 19259
intro 19260
mp 697 2822 19261
intro 19262
dne 19263
mp 695 19258 19264
intro 19265
intro 11674
intro 19267
mp 697 2822 19268
intro 19269
dne 19270
mp 690 19266 19271
intro 19272
mp 698 19273 2822
intro 19274
intro 19275
gen 19276
gen 19277
gen 19278
gen 19279
mp 711 19093 19280
intro 19281
s 19103
+ 19283 1
= 19284 19103
imp 19285 89
all 19286
imp 19287 89
spec 196 673 2822
+ 19117 1
= 19290 19103
imp 19291 89
all 19292
imp 19293 89
= 19284 19117
imp 19295 89
all 19296
imp 19297 89
+ 15526 285
s 19299
+ 19300 1
* 893 17
+ 19302 142
= 19301 19303
imp 19304 89
all 19305
imp 19306 89
+ 19303 1
= 19308 5
imp 19309 89
all 19310
imp 19311 89
= 19301 5
imp 19313 89
all 19314
imp 19315 89
imp 19312 19316
imp 19307 19317
* 1412 142
+ 19319 621
s 19320
+ 19321 1
= 19322 17
imp 19323 89
all 19324
imp 19325 89
= 19322 5
imp 19327 89
all 19328
imp 19329 89
imp 123 19330
imp 19326 19331
all 19332
s 673
spec 140 19334 2822
spec 19333 676 19335
spec 19318 673 19336
+ 15171 667
+ 19338 1
= 19339 19117
imp 19340 89
all 19341
imp 19342 89
= 19284 19338
imp 19344 89
all 19345
imp 19346 89
+ 15526 893
= 19301 19348
imp 19349 89
all 19350
imp 19351 89
+ 19348 1
= 19353 5
imp 19354 89
all 19355
imp 19356 89
imp 19357 19316
imp 19352 19358
+ 672 322
spec 19333 19360 19335
spec 19359 676 19361
+ 15171 322
+ 19363 1
= 19364 19338
imp 19365 89
all 19366
imp 19367 89
= 19284 19363
imp 19369 89
all 19370
imp 19371 89
+ 15526 667
= 19301 19373
imp 19374 89
all 19375
imp 19376 89
+ 19373 1
= 19378 5
imp 19379 89
all 19380
imp 19381 89
imp 19382 19316
imp 19377 19383
+ 672 412
spec 19333 19385 19335
spec 19384 19360 19386
= 19334 19385
= 19283 1
imp 19389 19316
spec 125 19334 2822
spec 19390 19385 19391
= 1 19363
addS 672 127
law 19394
refl 19385
law 19396
subst 19393 19385 19334 19395 19397
mp 19388 19392 19398
mp 19372 19387 19399
+ 15171 1
= 19401 15171
imp 19402 89
all 19403
imp 19404 89
+ 15526 1
= 19406 15526
imp 19407 89
all 19408
imp 19409 89
+ 15526 5
= 19378 19411
imp 19412 89
all 19413
imp 19414 89
imp 9649 19415
imp 19410 19416
+ 19319 1
= 19418 19319
imp 19419 89
all 19420
imp 19421 89
+ 19319 17
+ 19423 1
+ 19319 5
= 19424 19425
imp 19426 89
all 19427
imp 19428 89
imp 123 19429
imp 19422 19430
all 19431
+ 17411 1
= 19433 127
imp 19434 89
all 19435
imp 19436 89
+ 17411 17
+ 19438 1
= 19439 150
imp 19440 89
all 19441
imp 19442 89
imp 123 19443
imp 19437 19444
all 19445
all 19446
spec 159 672 2822
spec 19447 672 19448
spec 19432 412 19449
spec 19417 322 19450
spec 107 672 2822
mp 19405 19451 19452
mp 671 19453 2822
mp 19368 19400 19454
mp 19347 19362 19455
+ 967 1
= 19457 19117
imp 19458 89
all 19459
imp 19460 89
= 19339 967
imp 19462 89
all 19463
imp 19464 89
= 19353 19302
imp 19466 89
all 19467
imp 19468 89
+ 19302 1
= 19470 5
imp 19471 89
all 19472
imp 19473 89
imp 19474 19357
imp 19469 19475
+ 19319 1412
+ 19477 1
= 19478 17
imp 19479 89
all 19480
imp 19481 89
= 19478 5
imp 19483 89
all 19484
imp 19485 89
imp 123 19486
imp 19482 19487
all 19488
spec 140 19360 2822
spec 19489 675 19490
spec 19476 676 19491
* 667 183
+ 19493 1
= 19494 967
imp 19495 89
all 19496
imp 19497 89
= 19339 19493
imp 19499 89
all 19500
imp 19501 89
* 893 412
= 19353 19503
imp 19504 89
all 19505
imp 19506 89
+ 19503 1
= 19508 5
imp 19509 89
all 19510
imp 19511 89
imp 19512 19357
imp 19507 19513
* 322 6
spec 19489 19515 19490
spec 19514 675 19516
= 19360 19515
= 19338 1
imp 19519 19357
spec 125 19360 2822
spec 19520 19515 19521
= 1 19493
mulS 322 5
law 19524
refl 19515
law 19526
subst 19523 19515 19360 19525 19527
mp 19518 19522 19528
mp 19502 19517 19529
= 19508 1317
imp 19531 89
all 19532
imp 19533 89
imp 8543 19534
imp 15525 19535
= 9558 1412
imp 19537 89
all 19538
imp 19539 89
* 1412 17
+ 19541 1
= 19542 1413
imp 19543 89
all 19544
imp 19545 89
imp 123 19546
imp 19540 19547
all 19548
= 17311 127
imp 19550 89
all 19551
imp 19552 89
* 2884 17
+ 19554 1
= 19555 163
imp 19556 89
all 19557
imp 19558 89
imp 123 19559
imp 19553 19560
all 19561
all 19562
spec 172 322 2822
spec 19563 322 19564
spec 19549 6 19565
spec 19536 1 19566
mp 15521 19567 15559
mp 201 19568 2822
mp 19498 19530 19569
mp 19465 19492 19570
= 676 676
spec 19459 17 2822
mp 19572 19573 19223
intro 19574
mp 19461 19571 19575
mp 19343 19456 19576
mp 19298 19337 19577
= 676 673
= 19117 1
imp 19580 19312
spec 125 676 2822
spec 19581 673 19582
= 1 19103
refl 673
law 19585
subst 19584 673 285 2822 19586
subst 19580 285 673 19587 2822
mp 19579 19583 19588
mp 19294 19578 19589
mp 19288 19289 19590
intro 19591
imp 219 89
spec 351 1 2822
spec 350 5 19594
mp 19593 19595 2822
mp 201 19592 19596
intro 19597
dne 19598
intro 19599
intro 19600
intro 19601
gen 19602
gen 19603
gen 19604
gen 19605
gen 19606
gen 19607
mp 686 19282 19608
intro 19609
+ 5 276
= 19611 142
spec 8512 276 2822
* 5 537
+ 17 19614
= 19615 1
spec 9062 276 9063
subst 19616 277 142 19068 19617
mp 19612 19613 19618
intro 19619
mp 8514 2822 19620
intro 19621
gen 19622
mp 280 19063 19623
intro 19624
dne 19625
intro 19626
gen 19627
gen 19628
gen 19629
gen 19630
mp 666 19610 19631
intro 19632
s 9538
* 19634 1
* 18354 17
s 19636
= 19635 19637
imp 19638 89
all 19639
imp 19640 89
imp 2028 19641
all 19642
imp 19643 89
all 19644
imp 219 481
imp 361 19646
all 19647
* 6 621
s 19649
* 19650 1
* 17018 17
s 19652
= 19651 19653
imp 19654 89
all 19655
imp 19656 89
imp 532 19657
all 19658
imp 19659 89
all 19660
imp 19661 89
imp 19648 19662
imp 473 19663
spec 551 17 2822
spec 19664 5 19665
mp 602 19666 2822
mp 609 19667 2822
+ 18359 127
= 5 19669
imp 19670 89
all 19671
imp 19672 89
imp 19673 89
imp 18926 19674
imp 19675 89
imp 803 18026
imp 787 19677
all 19678
all 19679
imp 19680 89
imp 19676 19681
imp 19682 89
imp 19683 89
all 19684
imp 19685 89
s 19065
* 536 285
+ 19688 17
* 19687 19689
+ 285 19690
= 19691 571
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
imp 569 19696
imp 19697 89
* 18380 127
s 19699
* 4574 628
+ 19701 142
* 19700 19702
+ 628 19703
= 19704 630
imp 19705 89
all 19706
imp 19707 89
imp 19708 89
imp 627 19709
imp 19710 89
imp 637 19711
imp 620 19712
all 19713
all 19714
imp 19715 89
imp 19698 19716
imp 19717 89
s 431
* 270 142
+ 19720 5
* 19719 19721
+ 142 19722
spec 19684 19723 2822
= 25 536
imp 19725 89
all 19726
imp 19727 89
imp 136 16699
spec 190 5 2822
spec 19729 270 19730
= 143 536
imp 19732 89
all 19733
imp 19734 89
imp 11232 136
imp 9450 19736
imp 123 739
imp 1445 19738
all 19739
spec 140 5 2822
spec 19740 127 19741
spec 19737 270 19742
mp 8428 19743 2822
+ 16921 1
= 19745 536
imp 19746 89
all 19747
imp 19748 89
= 143 16921
imp 19750 89
all 19751
imp 19752 89
= 1460 4587
imp 19754 89
all 19755
imp 19756 89
+ 4587 1
= 19758 5
imp 19759 89
all 19760
imp 19761 89
imp 19762 11232
imp 19757 19763
imp 123 9458
imp 12678 19765
all 19766
spec 140 127 2822
spec 19767 15652 19768
spec 19764 270 19769
= 127 15652
spec 11254 15652 11255
= 1 16921
spec 56 127 2822
refl 15652
law 19775
subst 19773 15652 127 19774 19776
mp 19771 19772 19777
mp 19753 19770 19778
= 143 142
imp 19780 89
all 19781
imp 19782 89
= 19758 672
imp 19784 89
all 19785
imp 19786 89
imp 11232 19787
imp 9402 19788
= 328 667
imp 19790 89
all 19791
imp 19792 89
+ 11978 1
= 19794 967
imp 19795 89
all 19796
imp 19797 89
imp 123 19798
imp 19793 19799
all 19800
= 19794 163
imp 19802 89
all 19803
imp 19804 89
imp 123 19805
imp 602 19806
all 19807
all 19808
spec 172 51 2822
spec 19809 183 19810
spec 19801 127 19811
spec 19789 127 19812
spec 356 17 2822
mp 9398 19813 19814
spec 107 127 2822
mp 19783 19815 19816
mp 19749 19779 19817
mp 19735 19744 19818
mp 19728 19731 19819
mp 569 2822 19820
* 1 19721
+ 19822 142
* 19823 271
+ 19824 5
= 19723 19825
spec 19693 19823 2822
s 579
* 19828 19689
+ 285 19829
* 1 19689
+ 19831 285
* 19832 537
+ 19833 17
= 19830 19834
s 18927
* 4567 621
+ 19837 5
* 19836 19838
+ 621 19839
* 1 19838
+ 19841 621
* 19842 18354
+ 19843 5
= 19840 19844
all 19845
s 18950
* 4574 17
+ 19848 5
* 19847 19849
+ 17 19850
* 1 19849
+ 19852 17
* 19853 18380
+ 19854 5
= 19851 19855
all 19856
all 19857
spec 564 270 2822
spec 19858 142 19859
spec 19846 5 19860
spec 19835 1 19861
mp 19826 19827 19862
intro 19863
mp 19695 19821 19864
intro 19865
mp 19698 2822 19866
= 19005 19703
imp 19868 89
all 19869
imp 19870 89
* 17573 1
= 19872 5
imp 19873 89
all 19874
imp 19875 89
+ 794 5
= 19877 17610
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
imp 17609 19882
imp 19883 89
imp 19876 19884
imp 17617 19885
+ 19837 127
* 19637 19887
= 184 17619
imp 19889 89
all 19890
imp 19891 89
+ 17624 17
= 827 19893
imp 19894 89
all 19895
imp 19896 89
imp 19897 89
imp 19892 19898
imp 19899 89
* 17619 1
= 19901 5
imp 19902 89
all 19903
imp 19904 89
+ 827 5
= 19906 19893
imp 19907 89
all 19908
imp 19909 89
imp 19910 89
imp 19892 19911
imp 19912 89
imp 19905 19913
imp 19900 19914
all 19915
= 184 18131
imp 19917 89
all 19918
imp 19919 89
+ 18136 17
= 1366 19921
imp 19922 89
all 19923
imp 19924 89
imp 19925 89
imp 19920 19926
imp 19927 89
* 18131 1
= 19929 5
imp 19930 89
all 19931
imp 19932 89
+ 1366 5
= 19934 19921
imp 19935 89
all 19936
imp 19937 89
imp 19938 89
imp 19920 19939
imp 19940 89
imp 19933 19941
imp 19928 19942
all 19943
all 19944
= 1581 571
imp 19946 89
all 19947
imp 19948 89
imp 19949 89
imp 569 19950
imp 19951 89
+ 1581 5
= 19953 571
imp 19954 89
all 19955
imp 19956 89
imp 19957 89
imp 569 19958
imp 19959 89
imp 583 19960
imp 19952 19961
all 19962
all 19963
all 19964
spec 597 621 2822
spec 19965 285 19966
spec 19945 5 19967
spec 19916 1 19968
spec 19886 19888 19969
mp 637 19970 2822
= 19005 19700
imp 19972 89
all 19973
imp 19974 89
* 893 628
s 19976
* 19977 142
s 19978
= 19872 19979
imp 19980 89
all 19981
imp 19982 89
* 19979 5
= 19872 19984
imp 19985 89
all 19986
imp 19987 89
imp 19983 19988
= 19901 17
imp 19990 89
all 19991
imp 19992 89
= 19901 69
imp 19994 89
all 19995
imp 19996 89
imp 19993 19997
all 19998
spec 381 19634 2822
spec 19999 19637 20000
spec 19989 19887 20001
* 6 628
s 20003
* 20004 1
= 20005 19979
imp 20006 89
all 20007
imp 20008 89
imp 8991 20009
spec 20010 5 2822
mp 620 20011 2822
mp 19975 20002 20012
mp 19871 19971 20013
intro 20014
intro 20015
gen 20016
gen 20017
mp 19715 19867 20018
intro 20019
mp 19718 19724 20020
intro 20021
mp 19686 2822 20022
intro 20023
gen 20024
mp 19645 19668 20025
intro 20026
dne 20027
intro 20028
intro 20029
intro 20030
gen 20031
gen 20032
gen 20033
gen 20034
mp 661 19633 20035
intro 20036
mp 569 2822 2822
intro 20038
intro 20039
mp 577 2822 20040
intro 20041
dne 20042
mp 569 2822 20043
mp 575 2822 2822
intro 20045
intro 20046
mp 577 2822 20047
intro 20048
dne 20049
= 6542 19669
imp 20051 89
all 20052
imp 20053 89
= 18927 17
imp 20055 89
all 20056
+ 628 127
+ 18385 142
= 20058 20059
imp 20060 89
all 20061
imp 20062 89
* 8 18354
+ 20064 127
= 6542 20065
spec 20061 8 2822
* 18 18380
+ 20068 142
= 5439 20069
* 5 18354
+ 20071 127
refl 621
law 20073
subst 2273 621 20072 2822 20074
* 17 18380
+ 20076 142
+ 20077 1
= 20078 20069
* 18380 5
= 1 20080
refl 18927
law 20082
subst 20081 18927 17 2822 20083
subst 1849 17 18927 20084 3224
+ 20077 20080
= 20086 1
* 1 4572
* 5 4572
+ 286 127
+ 20089 20090
+ 5 20091
+ 9650 20092
+ 20088 20093
+ 1 20094
= 1 20069
= 20069 1
+ 20089 286
+ 5 20098
+ 9650 20099
+ 20088 20100
+ 1 20101
+ 20102 127
* 5 4590
* 17 4590
+ 20105 10255
+ 17 20106
+ 1137 20107
+ 20104 20108
+ 5 20109
+ 20110 142
= 20111 1
+ 20101 127
+ 1 20113
+ 20109 142
+ 5 20115
= 20116 8
= 20115 1
+ 20100 127
+ 20088 20119
+ 20108 142
+ 20104 20121
+ 20104 1
= 20122 20123
= 20121 1
+ 20099 127
+ 9650 20126
+ 20107 142
+ 1137 20128
+ 1137 1
= 20129 20130
= 20128 1
+ 20098 127
+ 5 20133
+ 20106 142
+ 17 20135
= 20136 25
+ 20106 1
+ 10255 1
+ 20105 20139
= 20138 20140
* 127 4687
+ 20142 5
+ 20143 1
+ 20142 8
= 20144 20145
all 20146
spec 23 20089 2822
spec 20147 286 20148
spec 20141 127 20149
refl 20134
law 20151
subst 20137 20133 20091 20150 20152
+ 20107 1
+ 17 20138
= 20154 20155
+ 127 8
= 174 20157
all 20158
spec 23 5 2822
spec 20159 20098 20160
spec 20156 127 20161
subst 20132 20134 20092 20153 20162
refl 20127
law 20164
subst 20131 20126 20092 20163 20165
+ 20108 1
+ 1137 20154
= 20167 20168
+ 4743 5
+ 20170 1
+ 4743 8
= 20171 20172
all 20173
spec 23 9650 2822
spec 20174 20099 20175
spec 20169 127 20176
subst 20125 20127 20093 20166 20177
refl 20120
law 20179
subst 20124 20119 20093 20178 20180
+ 20109 1
+ 20104 20167
= 20182 20183
* 17 4687
+ 20185 5
+ 20186 1
+ 20185 8
= 20187 20188
all 20189
spec 23 20088 2822
spec 20190 20100 20191
spec 20184 127 20192
subst 20118 20120 20094 20181 20193
refl 20114
law 20195
subst 20117 20113 20094 20194 20196
+ 20110 1
+ 5 20182
= 20198 20199
spec 23 1 2822
spec 22 20101 20201
spec 20200 127 20202
subst 20112 20114 20095 20197 20203
= 20069 9580
= 20068 1
+ 51 4573
* 13 20207
+ 4590 621
+ 51 20209
* 11079 20210
= 20211 1
+ 20088 9650
+ 1 20213
+ 20214 20099
+ 20104 1137
+ 5 20216
+ 20217 20107
= 20218 1
+ 20213 20099
+ 1 20220
+ 20216 20107
+ 5 20222
= 20223 8
+ 20216 1
+ 20104 20130
= 20225 20226
spec 20190 9650 20191
spec 20227 20099 20228
refl 20221
law 20230
subst 20224 20220 20101 20229 20231
+ 20217 1
+ 5 20225
= 20233 20234
spec 22 20213 20201
spec 20235 20099 20236
subst 20219 20221 20102 20232 20237
* 1 20207
* 5 20207
+ 20239 20240
* 5 20210
* 17 20210
+ 20242 20243
= 20244 1
+ 20214 20240
+ 20217 20243
= 20247 20233
= 20243 1
* 5 51
* 5 4573
+ 20250 20251
* 17 20209
+ 7901 20253
= 20254 1
+ 5 20251
+ 17 20253
= 20257 25
+ 4590 1
* 17 20259
+ 20105 70
= 20260 20261
* 127 8
+ 163 370
= 20263 20264
all 20265
spec 74 5 2822
spec 20266 4572 20267
spec 20262 285 20268
refl 20256
law 20270
subst 20258 20251 20098 20269 20271
+ 1 20253
= 20254 20273
refl 20252
law 20275
subst 20274 20250 5 14448 20276
subst 20255 20256 20099 20272 20277
* 17 328
+ 7901 70
= 20279 20280
spec 20266 51 20267
spec 20281 4573 20282
subst 20249 20252 20099 20278 20283
refl 20246
law 20285
subst 20248 20240 20099 20284 20286
+ 1 20243
= 20244 20288
= 20242 1
* 1 4573
+ 52 20291
* 5 20209
+ 20250 20293
= 20294 1
+ 1 20291
+ 5 20293
= 20297 8
* 5 20259
+ 20104 59
= 20299 20300
spec 74 1 2822
spec 73 4572 20302
spec 20301 285 20303
refl 20296
law 20305
subst 20298 20291 20213 20304 20306
+ 1 20293
= 20294 20308
refl 20292
law 20310
subst 20309 52 1 12213 20311
subst 20295 20296 20214 20307 20312
* 5 328
+ 20250 59
= 20314 20315
spec 73 51 20302
spec 20316 4573 20317
subst 20290 20292 20214 20313 20318
refl 20241
law 20320
subst 20289 20239 20214 20319 20321
subst 20245 20246 20215 20287 20322
* 11079 1
+ 59 70
= 20324 20325
spec 80 1 2822
spec 79 5 20327
spec 20326 20207 20328
subst 20212 20241 20215 20323 20329
subst 20212 20215 20102 20238 20330
* 13 18354
* 11079 18380
= 20333 20324
= 18380 1
+ 4573 51
+ 20209 51
= 20337 1
+ 4572 4579
+ 4590 328
+ 51 20259
= 20340 20341
+ 4687 8
+ 4687 1
+ 5 20344
= 20343 20345
all 20346
spec 34 4572 2822
spec 20347 51 20348
spec 20342 285 20349
+ 4572 4618
+ 621 51
+ 4590 20352
= 20353 20259
spec 4584 51 4585
refl 20351
law 20356
subst 20354 4618 4579 20355 20357
+ 20209 1
+ 4590 1573
= 20359 20360
+ 4687 5
+ 20362 1
= 20363 20343
all 20364
spec 23 4572 2822
spec 20365 285 20366
spec 20361 51 20367
subst 20338 20351 20339 20358 20368
subst 20338 20339 20207 20350 20369
s 4573
= 1 20337
+ 4573 0
s 20373
+ 20209 0
s 20375
= 20376 208
add0 4573
law 20378
refl 20374
law 20380
subst 20377 20373 4573 20379 20381
addS 4573 0
law 20383
subst 20338 20374 20371 20382 20384
refl 20336
law 20386
subst 20372 20336 20371 20385 20387
= 18380 208
refl 18354
law 20390
subst 20389 4567 4573 4641 20391
subst 20335 20371 20336 20388 20392
subst 20335 20336 20207 20370 20393
refl 20332
law 20395
subst 20334 18354 20207 20394 20396
= 20068 18385
refl 20064
law 20399
subst 20398 8 13 11105 20400
subst 20206 20332 20208 20397 20401
subst 20206 20208 20102 20331 20402
refl 20065
law 20404
subst 20205 20064 20102 20403 20405
subst 20097 20103 20095 20204 20406
subst 20096 20065 20095 20407 20405
+ 20092 20214
+ 10255 142
+ 20105 20410
+ 17 20411
+ 20412 20217
= 20413 1
+ 9650 20091
+ 20088 20415
+ 1 20416
+ 5 20417
+ 1137 20411
+ 20104 20419
+ 5 20420
+ 17 20421
= 20422 1
+ 5 20416
+ 1 20424
+ 17 20420
+ 5 20426
= 20427 8
= 20426 1
+ 5 20415
+ 20088 20430
+ 17 20419
+ 20104 20432
= 20433 20123
+ 17 20130
+ 1137 25
= 20435 20436
+ 5 128
= 20157 20438
all 20439
spec 34 5 2822
spec 20440 9650 20441
spec 20437 20091 20442
refl 20431
law 20444
subst 20434 20430 20093 20443 20445
+ 17 20123
+ 20104 25
= 20447 20448
spec 20440 20088 20441
spec 20449 20415 20450
subst 20429 20431 20094 20446 20451
refl 20425
law 20453
subst 20428 20424 20094 20452 20454
spec 20440 1 20441
spec 32 20416 20456
subst 20423 20425 20095 20455 20457
+ 20091 20214
+ 5 20459
+ 20411 20217
+ 17 20461
= 20462 25
= 20461 1
+ 9650 20090
+ 20088 20465
+ 1 20466
+ 20089 20467
+ 1137 20410
+ 20104 20469
+ 5 20470
+ 20105 20471
= 20472 1
+ 20089 20466
+ 1 20474
+ 20105 20470
+ 5 20476
= 20477 8
= 20476 1
+ 20089 20465
+ 20088 20480
+ 20105 20469
+ 20104 20482
= 20483 20123
+ 20105 20130
+ 20105 1
+ 1137 20486
= 20485 20487
+ 20142 1
+ 5 20489
= 20145 20490
all 20491
spec 34 20089 2822
spec 20492 9650 20493
spec 20488 20090 20494
refl 20481
law 20496
subst 20484 20480 20415 20495 20497
+ 20105 20123
+ 20104 20486
= 20499 20500
spec 20492 20088 20493
spec 20501 20465 20502
subst 20479 20481 20416 20498 20503
refl 20475
law 20505
subst 20478 20474 20416 20504 20506
+ 20105 8
+ 5 20486
= 20508 20509
spec 20492 1 20493
spec 20510 20466 20511
subst 20473 20475 20417 20507 20512
+ 20090 20214
+ 20089 20514
+ 20410 20217
+ 20105 20516
= 20517 20486
= 20516 1
+ 9650 127
+ 20088 20520
+ 1 20521
+ 286 20522
+ 1137 142
+ 20104 20524
+ 5 20525
+ 10255 20526
= 20527 1
+ 286 20521
+ 1 20529
+ 10255 20525
+ 5 20531
= 20532 8
= 20531 1
+ 286 20520
+ 20088 20535
+ 10255 20524
+ 20104 20537
= 20538 20123
+ 10255 20130
+ 1137 20139
= 20540 20541
+ 5908 8
+ 5908 1
+ 5 20544
= 20543 20545
all 20546
spec 34 286 2822
spec 20547 9650 20548
spec 20542 127 20549
refl 20536
law 20551
subst 20539 20535 20465 20550 20552
+ 10255 20123
+ 20104 20139
= 20554 20555
spec 20547 20088 20548
spec 20556 20520 20557
subst 20534 20536 20466 20553 20558
refl 20530
law 20560
subst 20533 20529 20466 20559 20561
+ 10255 8
+ 5 20139
= 20563 20564
spec 20547 1 20548
spec 20565 20521 20566
subst 20528 20530 20467 20562 20567
+ 127 20214
+ 286 20569
+ 142 20217
+ 10255 20571
= 20572 20139
= 20571 1
+ 127 20213
+ 1 20575
+ 142 20216
+ 5 20577
= 20578 8
= 20577 1
+ 127 9650
+ 20088 20581
+ 142 1137
+ 20104 20583
= 20584 20123
spec 10263 9650 10264
refl 20582
law 20587
subst 20585 20581 20520 20586 20588
+ 142 20123
+ 20104 143
= 20590 20591
+ 285 8
+ 5 1460
= 20593 20594
all 20595
spec 34 127 2822
spec 20596 20088 20597
spec 20592 9650 20598
subst 20580 20582 20521 20589 20599
refl 20576
law 20601
subst 20579 20575 20521 20600 20602
spec 20596 1 20597
spec 14713 20213 20604
subst 20574 20576 20522 20603 20605
refl 20570
law 20607
subst 20573 20569 20522 20606 20608
+ 20410 1
+ 10255 143
= 20610 20611
+ 5908 5
+ 20613 1
= 20614 20543
all 20615
spec 23 286 2822
spec 20616 127 20617
spec 20612 20214 20618
subst 20519 20570 20523 20609 20619
subst 20519 20523 20467 20568 20620
refl 20515
law 20622
subst 20518 20514 20467 20621 20623
+ 20411 1
+ 20105 20610
= 20625 20626
spec 20147 20090 20148
spec 20627 20214 20628
subst 20464 20515 20468 20624 20629
subst 20464 20468 20417 20513 20630
refl 20460
law 20632
subst 20463 20459 20417 20631 20633
+ 20412 1
+ 17 20625
= 20635 20636
spec 20159 20091 20160
spec 20637 20214 20638
subst 20414 20460 20418 20634 20639
subst 20414 20418 20095 20458 20640
+ 20092 18927
+ 20412 20080
= 20643 20635
= 20080 1
* 20207 1
* 20210 5
= 20647 1
* 4573 1
+ 55 20649
* 20209 5
+ 251 20651
= 20652 1
+ 1 20649
+ 5 20651
= 20655 8
= 20651 1
+ 13975 1399
* 4590 5
+ 20659 8208
= 20660 1
+ 20088 1399
+ 20104 8208
= 20663 20123
= 1624 4611
spec 66 285 2822
spec 20665 1 20666
refl 20662
law 20668
subst 20664 1399 9650 20667 20669
= 20660 11403
= 20659 1
* 142 9650
* 285 1137
= 20674 1
* 7410 285
* 286 1
* 5 1399
= 20677 20678
spec 85 142 7378
spec 20679 285 20680
* 1006 285
* 1934 621
= 20683 4611
spec 13945 1 13946
refl 20682
law 20686
subst 20684 1006 7410 20685 20687
= 1 20683
spec 15773 1 15774
spec 7437 285 20690
subst 20689 20682 20673 20691 20687
subst 20675 20682 20676 20688 20692
subst 20675 20676 20088 20681 20693
* 285 8208
= 20695 1399
refl 13976
law 20697
subst 20696 1399 9650 20667 20698
* 4590 1
* 285 1624
= 20700 20701
spec 15773 285 15774
spec 20702 1 20703
subst 20672 13976 20673 20699 20704
subst 20672 20673 20088 20694 20705
refl 20658
law 20707
subst 20671 13975 20088 20706 20708
subst 20661 20662 20213 20670 20709
* 20209 1
+ 20700 1624
= 20711 20712
* 20362 1
* 4687 1
+ 20715 59
= 20714 20716
all 20717
spec 80 4572 2822
spec 20718 285 20719
spec 20713 1 20720
subst 20657 20658 20213 20710 20721
refl 20654
law 20723
subst 20656 20649 20213 20722 20724
+ 1 20651
= 20652 20726
refl 20650
law 20728
subst 20727 55 1 16144 20729
subst 20653 20654 20214 20725 20730
* 20210 1
+ 55 20711
= 20732 20733
spec 4605 4573 4606
spec 20734 1 20735
subst 20648 20650 20214 20731 20736
= 20080 64
subst 20738 18354 20207 20394 20083
subst 20645 20646 20214 20737 20739
refl 20642
law 20741
subst 20644 18927 20214 20740 20742
+ 1 20080
= 20086 20744
= 20077 1
= 20077 9580
= 20076 1
= 20076 70
refl 20071
law 20750
subst 20749 18354 20207 20394 20751
subst 20748 20240 20099 20284 20752
refl 20072
law 20754
subst 20747 20071 20099 20753 20755
subst 20746 20126 20092 20163 20756
+ 20072 18927
refl 20758
law 20759
subst 20745 20072 20092 20757 20760
subst 20087 20642 20409 20743 20761
subst 20087 20409 20095 20641 20762
subst 20087 20095 20065 20408 20763
subst 20079 18927 17 20085 20764
subst 20070 20072 621 20075 20765
mp 20066 20067 20766
intro 20767
mp 20063 2822 20768
intro 20769
gen 20770
mp 20057 2822 20771
intro 20772
dne 20773
mp 20054 2822 20774
intro 20775
gen 20776
mp 574 20050 20777
intro 20778
dne 20779
mp 588 20044 20780
intro 20781
intro 20782
intro 20783
gen 20784
gen 20785
gen 20786
gen 20787
gen 20788
mp 598 20037 20789
intro 20790
* 770 2061
+ 127 20792
= 20793 1
* 127 127
* 17 20795
* 1 20796
+ 17 2188
+ 5 20798
+ 20797 20799
+ 7367 20800
+ 7358 20801
+ 64 20802
* 5 2061
+ 20804 127
* 20805 322
+ 20806 17
= 1 20807
= 20807 1
+ 20797 20798
+ 7367 20810
+ 7358 20811
+ 64 20812
+ 20813 5
* 5 2183
* 142 142
* 127 20816
* 5 20817
+ 127 7369
+ 20818 20819
+ 7370 20820
+ 20815 20821
+ 7374 20822
+ 20823 17
= 20824 1
+ 20812 5
+ 64 20826
+ 20822 17
+ 7374 20828
+ 7374 1
= 20829 20830
= 20828 1
+ 20811 5
+ 7358 20833
+ 20821 17
+ 20815 20835
+ 20815 1
= 20836 20837
= 20835 1
+ 20810 5
+ 7367 20840
+ 20820 17
+ 7370 20842
+ 7370 1
= 20843 20844
= 20842 1
+ 20798 5
+ 20797 20847
+ 20819 17
+ 20818 20849
+ 20818 1
= 20850 20851
= 20849 1
+ 5 2188
+ 17 20854
+ 127 25
+ 17 128
= 20856 20857
spec 14714 5 14715
spec 20858 2188 20859
+ 2188 5
+ 17 20861
+ 7369 17
+ 127 20863
= 20864 128
+ 7369 1
+ 1 7369
= 20866 20867
spec 15 2188 2822
spec 20868 5 20869
refl 20862
law 20871
subst 20865 20861 20854 20870 20872
+ 20819 1
+ 127 20866
= 20874 20875
spec 14728 2188 14729
spec 20876 5 20877
subst 20853 20862 20855 20873 20878
subst 20853 20855 20799 20860 20879
refl 20848
law 20881
subst 20852 20847 20799 20880 20882
+ 20820 1
+ 20818 20874
= 20884 20885
* 285 285
* 142 20887
* 17 20888
+ 20889 5
+ 20890 1
+ 20889 8
= 20891 20892
all 20893
spec 23 20797 2822
spec 20894 20798 20895
spec 20886 5 20896
subst 20846 20848 20800 20883 20897
refl 20841
law 20899
subst 20845 20840 20800 20898 20900
+ 20821 1
+ 7370 20884
= 20902 20903
* 17 4572
+ 20905 5
+ 20906 1
+ 20905 8
= 20907 20908
all 20909
spec 23 7367 2822
spec 20910 20810 20911
spec 20904 5 20912
subst 20839 20841 20801 20901 20913
refl 20834
law 20915
subst 20838 20833 20801 20914 20916
+ 20822 1
+ 20815 20902
= 20918 20919
* 17 901
+ 20921 5
+ 20922 1
+ 20921 8
= 20923 20924
all 20925
spec 23 7358 2822
spec 20926 20811 20927
spec 20920 5 20928
subst 20832 20834 20802 20917 20929
refl 20827
law 20931
subst 20831 20826 20802 20930 20932
+ 20823 1
+ 7374 20918
= 20934 20935
+ 20861 1
+ 2188 8
= 20937 20938
all 20939
spec 23 64 2822
spec 20940 20812 20941
spec 20936 5 20942
subst 20825 20827 20803 20933 20943
= 20807 42
= 20806 1
+ 7367 17
+ 64 20947
* 20948 14681
+ 7370 127
+ 7374 20950
* 20951 4577
= 20952 1
+ 64 7358
+ 20954 20811
+ 7374 20815
+ 20956 1
+ 7374 20837
= 20957 20958
spec 20940 7358 20941
spec 20959 20811 20960
* 64 14681
* 20947 14681
+ 20962 20963
* 7374 4577
* 20950 4577
+ 20965 20966
= 20967 1
+ 20954 20963
+ 20956 20966
= 20970 20957
= 20966 1
+ 7367 20797
+ 20973 20798
+ 7370 20818
+ 20975 1
+ 7370 20851
= 20976 20977
spec 20910 20797 20911
spec 20978 20798 20979
* 7367 14681
* 17 14681
+ 20981 20982
* 7370 4577
* 127 4577
+ 20984 20985
= 20986 1
+ 20973 20982
+ 20975 20985
= 20989 20976
= 20985 1
+ 7901 2188
* 127 51
+ 20993 7369
= 20994 20867
refl 20992
law 20996
subst 20995 7901 17 7902 20997
* 127 328
+ 20993 370
= 20999 21000
* 142 8
+ 1966 1006
= 21002 21003
all 21004
spec 74 17 2822
spec 21005 51 21006
spec 21001 127 21007
subst 20991 20992 20798 20998 21008
refl 20988
law 21010
subst 20990 20982 20798 21009 21011
+ 1 20985
= 20986 21013
= 20984 1
* 7367 51
* 7367 127
+ 21016 21017
* 7370 51
* 7370 142
+ 21019 21020
= 21021 1
+ 7367 21017
+ 7370 21020
= 21024 20844
= 21020 1
* 2188 127
* 1 21027
* 7369 142
* 5 21029
= 21030 59
spec 8379 127 8380
refl 21028
law 21033
subst 21031 21027 20796 21032 21034
* 7370 1
* 5 8377
= 21036 21037
spec 85 2188 7378
spec 21038 127 21039
subst 21026 21028 20797 21035 21040
refl 21023
law 21042
subst 21025 21017 20797 21041 21043
+ 1 21020
= 21021 21045
spec 53 7367 2822
refl 21018
law 21048
subst 21046 21016 7367 21047 21049
subst 21022 21023 20973 21044 21050
* 7370 328
+ 21019 21036
= 21052 21053
* 20905 8
* 20905 5
* 20905 1
+ 21056 21057
= 21055 21058
all 21059
spec 74 7367 2822
spec 21060 51 21061
spec 21054 127 21062
subst 21015 21018 20973 21051 21063
refl 20983
law 21065
subst 21014 20981 20973 21064 21066
subst 20987 20988 20974 21012 21067
* 20950 1
+ 21036 370
= 21069 21070
* 20906 1
+ 21057 59
= 21072 21073
all 21074
spec 80 7367 2822
spec 21075 17 21076
spec 21071 14681 21077
subst 20972 20983 20974 21068 21078
subst 20972 20974 20811 20980 21079
refl 20969
law 21081
subst 20971 20963 20811 21080 21082
+ 1 20966
= 20967 21084
= 20965 1
* 64 51
* 64 127
+ 21087 21088
* 7374 51
* 7374 142
+ 21090 21091
= 21092 1
+ 64 21088
+ 7374 21091
= 21095 20830
spec 7377 127 7379
refl 21094
law 21098
subst 21096 21088 7358 21097 21099
+ 1 21091
= 21092 21101
spec 53 64 2822
refl 21089
law 21104
subst 21102 21087 64 21103 21105
subst 21093 21094 20954 21100 21106
* 7374 328
+ 21090 7375
= 21108 21109
* 2188 8
* 2188 5
+ 21112 8345
= 21111 21113
all 21114
spec 74 64 2822
spec 21115 51 21116
spec 21110 127 21117
subst 21086 21089 20954 21107 21118
refl 20964
law 21120
subst 21085 20962 20954 21119 21121
subst 20968 20969 20955 21083 21122
* 20951 1
+ 7375 21069
= 21124 21125
* 20861 1
+ 8345 59
= 21127 21128
all 21129
spec 80 64 2822
spec 21130 20947 21131
spec 21126 14681 21132
subst 20953 20964 20955 21123 21133
subst 20953 20955 20813 20961 21134
* 20948 412
* 20951 322
= 21137 21124
= 322 1
spec 10263 51 10264
= 1 4614
= 4614 1
= 4622 208
refl 5449
law 21144
subst 21143 5448 127 8939 21145
addS 127 0
law 21147
subst 21142 5449 412 21146 21148
refl 5443
law 21150
subst 21141 5443 412 21149 21151
subst 21139 5443 14681 21140 21152
refl 21136
law 21154
subst 21138 412 14681 21153 21155
* 1 322
= 20806 21157
= 20805 1
+ 64 7367
+ 21160 17
+ 7374 7370
+ 21162 1
+ 7374 20844
= 21163 21164
spec 20940 7367 20941
spec 21165 17 21166
= 20805 5439
= 20804 1
* 1 20854
* 5 25
+ 7374 59
= 21171 21172
spec 73 5 20302
spec 21173 2188 21174
= 20804 59
= 2061 1
= 2061 42
refl 554
law 21179
subst 21178 462 2188 7413 21180
subst 21177 20861 20854 20870 21181
refl 557
law 21183
subst 21176 554 20854 21182 21184
subst 21169 21170 21160 21175 21185
refl 558
law 21187
subst 21168 557 21160 21186 21188
subst 21159 21161 20948 21167 21189
refl 559
law 21191
subst 21158 558 20948 21190 21192
subst 20946 21136 20949 21156 21193
subst 20946 20949 20813 21135 21194
refl 560
law 21196
subst 20945 559 20813 21195 21197
subst 20809 20814 20803 20944 21198
subst 20808 560 20803 21199 21197
+ 20797 20854
+ 7367 21201
+ 7358 21202
+ 64 21203
+ 17 21204
+ 17 7369
+ 20818 21206
+ 7370 21207
+ 20815 21208
+ 7374 21209
+ 127 21210
= 21211 1
+ 17 21203
+ 64 21213
+ 127 21209
+ 7374 21215
= 21216 20830
= 21215 1
+ 17 21202
+ 7358 21219
+ 127 21208
+ 20815 21221
= 21222 20837
= 21221 1
+ 17 21201
+ 7367 21225
+ 127 21207
+ 7370 21227
= 21228 20844
= 21227 1
+ 20797 20855
+ 127 21206
+ 20818 21232
= 21233 20851
refl 21231
law 21235
subst 21234 20855 20799 20860 21236
+ 127 20851
+ 20818 128
= 21238 21239
spec 14714 20797 14715
spec 21240 20854 21241
subst 21230 21231 20800 21237 21242
refl 21226
law 21244
subst 21229 21225 20800 21243 21245
+ 127 20844
+ 7370 128
= 21247 21248
spec 14714 7367 14715
spec 21249 21201 21250
subst 21224 21226 20801 21246 21251
refl 21220
law 21253
subst 21223 21219 20801 21252 21254
+ 127 20837
+ 20815 128
= 21256 21257
spec 14714 7358 14715
spec 21258 21202 21259
subst 21218 21220 20802 21255 21260
refl 21214
law 21262
subst 21217 21213 20802 21261 21263
+ 127 20830
+ 7374 128
= 21265 21266
spec 14714 64 14715
spec 21267 21203 21268
subst 21212 21214 20803 21264 21269
= 20793 128
= 20792 1
+ 1 1207
+ 51 21273
* 21274 20854
+ 5 7418
+ 51 21276
* 21277 21206
= 21278 1
+ 7358 20973
+ 64 21280
+ 20854 21281
+ 20815 20975
+ 7374 21283
+ 21206 21284
= 21285 1
+ 20797 2188
+ 7367 21287
+ 7358 21288
+ 64 21289
+ 5 21290
+ 20818 7369
+ 7370 21292
+ 20815 21293
+ 7374 21294
+ 17 21295
= 21296 1
+ 5 21289
+ 64 21298
+ 17 21294
+ 7374 21300
= 21301 20830
= 21300 1
+ 5 21288
+ 7358 21304
+ 17 21293
+ 20815 21306
= 21307 20837
= 21306 1
+ 5 21287
+ 7367 21310
+ 17 21292
+ 7370 21312
= 21313 20844
+ 17 20851
+ 20818 25
= 21315 21316
spec 20440 20797 20441
spec 21317 2188 21318
refl 21311
law 21320
subst 21314 21310 21201 21319 21321
+ 17 20844
+ 7370 25
= 21323 21324
spec 20440 7367 20441
spec 21325 21287 21326
subst 21309 21311 21202 21322 21327
refl 21305
law 21329
subst 21308 21304 21202 21328 21330
+ 17 20837
+ 20815 25
= 21332 21333
spec 20440 7358 20441
spec 21334 21288 21335
subst 21303 21305 21203 21331 21336
refl 21299
law 21338
subst 21302 21298 21203 21337 21339
+ 17 20830
+ 7374 25
= 21341 21342
spec 20440 64 20441
spec 21343 21289 21344
subst 21297 21299 21204 21340 21345
+ 2188 21281
+ 5 21347
+ 7369 21284
+ 17 21349
= 21350 25
= 21349 1
+ 2188 21280
+ 64 21353
+ 7369 21283
+ 7374 21355
= 21356 20830
= 21355 1
+ 2188 20973
+ 7358 21359
+ 7369 20975
+ 20815 21361
= 21362 20837
= 21361 1
+ 2188 20797
+ 7367 21365
+ 7369 20818
+ 7370 21367
= 21368 20844
spec 20868 20797 20869
refl 21366
law 21371
subst 21369 21365 21287 21370 21372
+ 7369 20844
+ 7370 20866
= 21374 21375
+ 4572 8
+ 4572 1
+ 5 21378
= 21377 21379
all 21380
spec 34 2188 2822
spec 21381 7367 21382
spec 21376 20797 21383
subst 21364 21366 21288 21373 21384
refl 21360
law 21386
subst 21363 21359 21288 21385 21387
+ 7369 20837
+ 20815 20866
= 21389 21390
spec 21381 7358 21382
spec 21391 20973 21392
subst 21358 21360 21289 21388 21393
refl 21354
law 21395
subst 21357 21353 21289 21394 21396
+ 7369 20830
+ 7374 20866
= 21398 21399
spec 21381 64 21382
spec 21400 21280 21401
subst 21352 21354 21290 21397 21402
refl 21348
law 21404
subst 21351 21347 21290 21403 21405
+ 21206 1
+ 17 20866
= 21407 21408
spec 20159 2188 20160
spec 21409 21281 21410
subst 21286 21348 21291 21406 21411
subst 21286 21291 21204 21346 21412
* 51 20854
* 21273 20854
+ 21414 21415
* 51 21206
* 21276 21206
+ 21417 21418
= 21419 1
+ 20854 21415
+ 21206 21418
= 21422 21407
= 21418 1
+ 7358 20797
+ 21160 21425
+ 20815 20818
+ 21162 21427
= 21428 1
+ 7367 21425
+ 64 21430
+ 7370 21427
+ 7374 21432
= 21433 20830
+ 7370 20837
+ 20815 20844
= 21435 21436
+ 20905 1
+ 5 21438
= 20908 21439
all 21440
spec 34 7367 2822
spec 21441 7358 21442
spec 21437 20797 21443
refl 21431
law 21445
subst 21434 21430 21280 21444 21446
spec 21165 21425 21166
subst 21429 21431 21281 21447 21448
* 1207 20854
+ 21170 21450
* 5 21206
* 7418 21206
+ 21452 21453
= 21454 1
+ 21160 21450
+ 21162 21453
= 21457 21163
= 21453 1
* 1207 5
* 1207 2188
+ 21460 21461
* 7418 17
* 7418 7369
+ 21463 21464
= 21465 1
+ 7358 21461
+ 20815 21464
= 21468 20837
= 21464 1
* 127 2188
* 1 21471
* 142 7369
* 5 21473
= 21474 59
= 21473 1
* 462 127
* 2060 142
= 21478 7410
refl 21477
law 21480
subst 21479 462 2188 7413 21481
= 1 21478
* 142 370
= 8326 21484
spec 7438 17 7439
spec 21485 127 21486
subst 21483 21477 21471 21487 21481
subst 21476 21477 21027 21482 21488
subst 21476 21027 20796 21032 21489
refl 21472
law 21491
subst 21475 21471 20796 21490 21492
spec 7421 2188 7422
subst 21470 21472 20797 21493 21494
refl 21467
law 21496
subst 21469 21461 20797 21495 21497
+ 1 21464
= 21465 21499
= 21463 1
* 5 161
= 21502 59
refl 6323
law 21504
subst 21503 163 2586 13957 21505
spec 7421 5 7422
subst 21501 6323 7358 21506 21507
refl 21462
law 21509
subst 21500 21460 7358 21508 21510
subst 21466 21467 21425 21498 21511
* 7418 25
+ 21463 7419
= 21513 21514
* 2178 8
* 2178 5
* 2178 1
+ 21517 21518
= 21516 21519
all 21520
spec 74 1207 2822
spec 21521 5 21522
spec 21515 2188 21523
subst 21459 21462 21425 21512 21524
refl 21456
law 21526
subst 21458 21450 21425 21525 21527
+ 1 21453
= 21454 21529
refl 21451
law 21531
subst 21530 21170 21160 21175 21532
subst 21455 21456 21426 21528 21533
* 21276 1
+ 59 7419
= 21535 21536
spec 79 1207 20327
spec 21537 20854 21538
subst 21424 21451 21426 21534 21539
subst 21424 21426 21281 21449 21540
refl 21421
law 21542
subst 21423 21415 21281 21541 21543
+ 1 21418
= 21419 21545
= 21417 1
* 51 2188
+ 251 21548
* 51 7369
+ 11978 21550
= 21551 1
+ 5 21548
+ 17 21550
= 21554 25
spec 56 2188 2822
refl 21553
law 21557
subst 21555 21548 2188 21556 21558
+ 1 21550
= 21551 21560
spec 56 5 2822
refl 21549
law 21563
subst 21561 251 5 21562 21564
subst 21552 21553 20854 21559 21565
* 51 25
+ 11978 55
= 21567 21568
* 51 8
+ 251 55
= 21570 21571
all 21572
spec 74 51 2822
spec 21573 5 21574
spec 21569 2188 21575
subst 21547 21549 20854 21566 21576
refl 21416
law 21578
subst 21546 21414 20854 21577 21579
subst 21420 21421 21282 21544 21580
* 21277 1
+ 55 21535
= 21582 21583
spec 4605 21273 4606
spec 21584 20854 21585
subst 21279 21416 21282 21581 21586
subst 21279 21282 21204 21413 21587
* 21274 554
* 21277 2061
= 21590 21582
refl 21589
law 21592
subst 21591 554 20854 21182 21593
* 1 2061
= 20792 21595
= 770 1
+ 21273 51
+ 21276 51
= 21599 1
+ 51 1207
+ 1 21601
+ 5 328
+ 51 8
= 21603 21604
spec 34 1 2822
spec 33 51 21606
spec 21605 1207 21607
+ 1207 51
+ 1 21609
+ 7418 51
+ 5 21611
= 21612 8
+ 7418 1
+ 1 7418
= 21614 21615
spec 15 1207 2822
spec 21616 51 21617
refl 21610
law 21619
subst 21613 21609 21601 21618 21620
+ 21276 1
+ 5 21614
= 21622 21623
spec 22 1207 20201
spec 21624 51 21625
subst 21600 21610 21602 21621 21626
subst 21600 21602 21274 21608 21627
s 21273
= 1 21599
+ 21273 0
s 21631
+ 21276 0
s 21633
= 21634 208
add0 21273
law 21636
refl 21632
law 21638
subst 21635 21631 21273 21637 21639
addS 21273 0
law 21641
subst 21600 21632 21629 21640 21642
refl 21598
law 21644
subst 21630 21598 21629 21643 21645
= 770 208
= 672 1
* 14681 1
* 4577 5
= 21650 1
+ 55 370
+ 251 1966
= 21653 1
+ 1 370
+ 5 1966
= 21656 8
refl 21655
law 21658
subst 21657 370 1207 7427 21659
+ 1 1966
= 21653 21661
refl 21652
law 21663
subst 21662 55 1 16144 21664
subst 21654 21655 21273 21660 21665
* 4577 1
+ 55 1006
= 21667 21668
spec 4605 127 4606
spec 21669 1 21670
subst 21651 21652 21273 21666 21671
= 672 64
refl 417
law 21674
subst 21673 412 14681 21153 21675
subst 21648 21649 21273 21672 21676
refl 553
law 21678
subst 21647 417 21273 21677 21679
subst 21597 21629 21598 21646 21680
subst 21597 21598 21274 21628 21681
refl 555
law 21683
subst 21596 553 21274 21682 21684
subst 21272 21589 21275 21594 21685
subst 21272 21275 21204 21588 21686
refl 556
law 21688
subst 21271 555 21204 21687 21689
subst 20794 21205 20803 21270 21690
subst 20794 20803 560 21200 21691
gen 21692
gen 21693
gen 21694
gen 21695
mp 565 20791 21696
intro 21697
imp 532 19641
all 21699
imp 21700 89
all 21701
imp 21702 89
imp 219 21703
all 21704
spec 21704 1 2822
mp 107 21706 16311
intro 21707
imp 416 19641
all 21709
imp 21710 89
all 21711
imp 21712 89
imp 349 21713
imp 21704 21714
all 21715
imp 16067 543
all 21717
imp 21718 89
all 21719
imp 21720 89
imp 112 21721
ind 21704
s 9472
* 21724 1
* 271 0
s 21726
= 21725 21727
imp 21728 89
all 21729
imp 21730 89
imp 16067 21731
all 21732
spec 21719 0 2822
mp 21733 21734 16082
intro 21735
intro 21736
mp 21722 21723 21737
spec 18886 5 18887
mp 117 21739 18889
mp 349 21740 2822
mp 219 2822 21741
* 18380 17
s 21743
= 19651 21744
imp 21745 89
all 21746
imp 21747 89
imp 8527 21748
all 21749
imp 21750 89
all 21751
imp 21752 89
* 493 5
= 21754 19836
imp 21755 89
all 21756
imp 21757 89
imp 21758 89
all 21759
* 623 5
= 21761 19847
imp 21762 89
all 21763
imp 21764 89
imp 21765 89
all 21766
imp 21767 89
imp 2028 21768
imp 19783 21769
imp 18379 21770
imp 8597 21771
imp 9462 2833
imp 361 21773
all 21774
* 789 5
s 19872
= 21776 21777
imp 21778 89
all 21779
imp 21780 89
imp 21781 89
all 21782
imp 21783 89
imp 349 21784
imp 8514 21785
imp 21775 21786
imp 8626 21787
all 21788
imp 477 2272
imp 361 21790
all 21791
* 822 5
* 17693 1
s 21794
= 21793 21795
imp 21796 89
all 21797
imp 21798 89
imp 21799 89
all 21800
imp 21801 89
imp 349 21802
imp 488 21803
imp 21792 21804
imp 5134 21805
all 21806
all 21807
spec 509 127 2822
spec 21808 17 21809
spec 21789 17 21810
spec 21772 5 21811
mp 473 21812 2822
mp 484 21813 2822
spec 107 17 2822
mp 8412 21814 21815
mp 844 21816 2822
* 19977 17
s 21818
= 20005 21819
imp 21820 89
all 21821
imp 21822 89
imp 11658 21823
all 21824
imp 21825 89
all 21826
imp 21827 89
= 7 893
imp 21829 89
all 21830
imp 21831 89
* 18637 1
* 18668 17
s 21834
= 21833 21835
imp 21836 89
all 21837
imp 21838 89
imp 21832 21839
all 21840
imp 21841 89
all 21842
imp 21843 89
* 142 21819
+ 21845 17
* 19977 21846
s 21847
= 20005 21848
imp 21849 89
all 21850
imp 21851 89
imp 11658 21852
all 21853
* 17 19836
+ 21855 1
spec 21842 21856 2822
* 822 1
= 21858 5
imp 21859 89
all 21860
imp 21861 89
s 20080
* 19700 21863
* 127 21863
+ 21865 5
* 18380 21866
s 21867
= 1 21848
* 19977 1
s 21870
* 142 21871
+ 21872 1
* 19977 21873
s 21874
* 19979 21871
= 21875 21876
* 18668 1
s 21878
* 5 21879
+ 21880 1
* 18668 21881
s 21882
* 18668 5
s 21884
* 21885 21879
= 21883 21886
all 21887
spec 520 18380 2822
spec 21888 127 21889
spec 21877 5 21890
refl 21868
law 21892
subst 21869 21868 21864 21891 21893
imp 2751 89
* 19979 21819
= 20005 21896
imp 21897 89
all 21898
imp 21899 89
* 18668 285
s 21901
= 21858 21902
imp 21903 89
all 21904
imp 21905 89
* 21902 5
= 21858 21907
imp 21908 89
all 21909
imp 21910 89
imp 21906 21911
= 19929 17
imp 21913 89
all 21914
imp 21915 89
= 19929 69
imp 21917 89
all 21918
imp 21919 89
imp 21916 21920
all 21921
* 208 621
s 21923
spec 381 21924 2822
spec 21922 19700 21925
spec 21912 21863 21926
= 21833 21902
imp 21928 89
all 21929
imp 21930 89
imp 8991 21931
spec 21932 1 2822
spec 225 1 2822
spec 224 142 21934
spec 246 142 8528
mp 11658 21936 2822
mp 12645 21935 21937
mp 21895 21938 2822
mp 2069 21933 21939
mp 20009 21927 21940
mp 21900 2822 21941
intro 21942
* 18668 127
s 21944
* 21902 21945
= 21833 21946
imp 21947 89
all 21948
imp 21949 89
subst 4137 1 142 2822 4211
* 893 794
s 21952
* 21953 1
= 21954 5
imp 21955 89
all 21956
imp 21957 89
* 21863 19700
= 1 21896
* 19979 1
* 1 19979
= 21961 21962
spec 66 19700 2822
spec 21963 21863 21964
refl 21864
law 21966
subst 21960 21864 21959 21965 21967
* 17663 1
= 21969 21819
imp 21970 89
all 21971
imp 21972 89
= 21954 21945
imp 21974 89
all 21975
imp 21976 89
* 21945 5
= 21954 21978
imp 21979 89
all 21980
imp 21981 89
imp 21977 21982
* 1412 827
s 21984
* 21985 1
= 21986 17
imp 21987 89
all 21988
imp 21989 89
= 21986 69
imp 21991 89
all 21992
imp 21993 89
imp 21990 21994
all 21995
spec 381 17634 2822
spec 21996 21863 21997
spec 21983 19700 21998
* 17634 17
= 22000 21863
spec 21971 17 2822
mp 22001 22002 2822
intro 22003
mp 21973 21999 22004
subst 21958 21959 21864 21968 22005
subst 21950 142 1 21951 22006
mp 21900 2822 22007
intro 22008
mp 21895 21943 22009
intro 22010
dne 22011
subst 21862 21864 21868 21894 22012
intro 22013
gen 22014
mp 21854 21857 22015
intro 22016
mp 21844 2822 22017
intro 22018
gen 22019
mp 21757 2822 22020
intro 22021
dne 22022
mp 21828 2822 22023
intro 22024
gen 22025
mp 21760 21817 22026
intro 22027
dne 22028
mp 21753 2822 22029
intro 22030
gen 22031
mp 21702 21742 22032
intro 22033
dne 22034
intro 22035
intro 22036
gen 22037
mp 21716 21738 22038
mp 21705 21708 22039
intro 22040
intro 22041
gen 22042
gen 22043
mp 552 21698 22044
intro 22045
s 163
* 17 22047
+ 22048 5
* 127 22049
s 22050
= 22051 1
* 17 17
* 5 22053
* 1 22054
+ 1494 7374
+ 22055 22056
+ 51 22057
s 462
* 22059 22047
= 1 22060
= 22060 1
+ 51 7374
+ 51 1494
* 22063 22064
+ 51 2188
+ 51 2586
* 22066 22067
= 22068 1
+ 22055 7374
+ 22064 22070
* 5 20796
+ 22072 2188
+ 22067 22073
= 22074 1
+ 1494 22070
+ 51 22076
+ 2586 22073
+ 51 22078
= 22079 328
+ 22072 1
+ 2586 22081
+ 2586 1
+ 22072 22083
= 22082 22084
+ 2183 8
+ 2183 1
+ 5 22087
= 22086 22088
all 22089
spec 34 1494 2822
spec 22090 22055 22091
spec 22085 7374 22092
refl 22077
law 22094
subst 22080 22076 22057 22093 22095
+ 22067 1
+ 51 22083
= 22097 22098
+ 4601 1
= 22100 21604
all 22101
spec 23 51 2822
spec 22102 1494 22103
spec 22099 22070 22104
subst 22075 22077 22058 22096 22105
* 51 22064
* 7374 22064
+ 22107 22108
* 51 22067
* 2188 22067
+ 22110 22111
= 22112 1
+ 22064 22108
+ 22067 22111
= 22115 22097
= 22111 1
+ 7374 22055
+ 2188 1
+ 1 2188
= 22119 22120
spec 15 7374 2822
spec 22121 22055 22122
* 7374 1494
+ 21090 22124
* 2188 51
* 2188 2586
+ 22126 22127
= 22128 1
+ 7374 22124
+ 2188 22127
= 22131 22119
= 22127 1
* 1 22053
* 5 22134
* 5 20795
* 17 22136
= 22137 1
* 64 22053
spec 7377 22053 7379
* 59 22053
* 69 20795
* 1 20795
= 22142 22143
refl 22141
law 22145
subst 22144 59 64 7387 22146
= 1 22142
spec 84 22053 7397
subst 22148 22141 22135 22149 22146
subst 22138 22141 22139 22147 22150
subst 22138 22139 22055 22140 22151
* 17 1494
* 5 22153
* 127 2586
* 17 22155
= 22156 70
= 22155 1
* 1494 17
spec 8354 17 8355
* 70 17
* 163 127
= 22162 1207
refl 22161
law 22164
subst 22163 70 1494 7988 22165
= 1 22162
spec 7394 17 8366
subst 22167 22161 22153 22168 22165
subst 22158 22161 22159 22166 22169
subst 22158 22159 22134 22160 22170
refl 22154
law 22172
subst 22157 22153 22134 22171 22173
spec 10394 1494 10395
subst 22133 22154 22135 22174 22175
subst 22133 22135 22055 22152 22176
refl 22130
law 22178
subst 22132 22124 22055 22177 22179
+ 1 22127
= 22128 22181
spec 53 7374 2822
refl 22125
law 22184
subst 22182 21090 7374 22183 22185
subst 22129 22130 22118 22180 22186
* 2188 328
+ 22126 8345
= 22188 22189
* 7369 8
+ 8346 8377
= 22191 22192
all 22193
spec 74 7374 2822
spec 22194 51 22195
spec 22190 1494 22196
subst 22117 22125 22118 22187 22197
subst 22117 22118 22070 22123 22198
refl 22114
law 22200
subst 22116 22108 22070 22199 22201
+ 1 22111
= 22112 22203
= 22110 1
* 51 51
* 51 1494
+ 22206 22207
* 51 2586
+ 22206 22209
= 22210 1
+ 51 22207
+ 51 22209
= 22213 328
spec 56 1494 2822
refl 22212
law 22216
subst 22214 22207 1494 22215 22217
+ 1 22209
= 22210 22219
spec 56 51 2822
refl 22208
law 22222
subst 22220 22206 51 22221 22223
subst 22211 22212 22064 22218 22224
* 51 328
+ 22206 55
= 22226 22227
spec 21573 51 21574
spec 22228 1494 22229
subst 22205 22208 22064 22225 22230
refl 22109
law 22232
subst 22204 22107 22064 22231 22233
subst 22113 22114 22071 22202 22234
* 22066 1
+ 55 8345
= 22236 22237
spec 4605 7374 4606
spec 22238 22064 22239
subst 22069 22109 22071 22235 22240
subst 22069 22071 22058 22106 22241
* 22063 511
* 22066 22047
= 22244 22236
= 22047 1
+ 1494 51
+ 1 2586
= 22083 22248
spec 15 1494 2822
spec 22249 51 22250
s 1494
+ 2586 51
= 1 22253
= 22253 1
+ 1494 0
s 22256
+ 2586 0
s 22258
= 22259 208
add0 1494
law 22261
refl 22257
law 22263
subst 22260 22256 1494 22262 22264
addS 1494 0
law 22266
subst 22255 22257 22252 22265 22267
refl 22247
law 22269
subst 22254 22247 22252 22268 22270
= 22047 208
refl 511
law 22273
subst 22272 70 1494 7988 22274
subst 22246 22252 22247 22271 22275
subst 22246 22247 22064 22251 22276
refl 22243
law 22278
subst 22245 511 22064 22277 22279
* 1 22047
= 22060 22281
= 22059 1
+ 7374 51
spec 22121 51 22122
s 7374
+ 2188 51
= 1 22287
= 22287 1
+ 7374 0
s 22290
+ 2188 0
s 22292
= 22293 208
add0 7374
law 22295
refl 22291
law 22297
subst 22294 22290 7374 22296 22298
addS 7374 0
law 22300
subst 22289 22291 22286 22299 22301
refl 22284
law 22303
subst 22288 22284 22286 22302 22304
= 22059 208
refl 516
law 22307
subst 22306 69 7374 7873 22308
subst 22283 22286 22284 22305 22309
subst 22283 22284 22063 22285 22310
refl 517
law 22312
subst 22282 516 22063 22311 22313
subst 22062 22243 22065 22280 22314
subst 22062 22065 22058 22242 22315
subst 22061 517 22058 22316 22313
+ 22057 51
+ 2586 2188
+ 22072 22319
+ 22320 51
= 22321 1
+ 51 22056
+ 22055 22323
+ 22072 328
+ 51 22081
= 22325 22326
* 17 20817
+ 22328 8
+ 22328 1
+ 5 22330
= 22329 22331
all 22332
spec 34 22055 2822
spec 22333 51 22334
spec 22327 22056 22335
+ 22056 51
+ 22055 22337
+ 22319 51
+ 22072 22339
= 22340 22081
= 22339 1
+ 1494 22063
+ 2586 328
= 22344 22098
spec 22090 51 22091
spec 22345 7374 22346
+ 1494 22284
+ 2586 22287
= 22349 22083
refl 22348
law 22351
subst 22350 22284 22063 22285 22352
+ 22319 1
+ 2586 22119
= 22354 22355
+ 2183 5
+ 22357 1
= 22358 22086
all 22359
spec 23 1494 2822
spec 22360 7374 22361
spec 22356 51 22362
subst 22342 22348 22343 22353 22363
subst 22342 22343 22323 22347 22364
refl 22338
law 22366
subst 22341 22337 22323 22365 22367
+ 22320 1
+ 22072 22354
= 22369 22370
+ 22328 5
+ 22372 1
= 22373 22329
all 22374
spec 23 22055 2822
spec 22375 22056 22376
spec 22371 51 22377
subst 22322 22338 22324 22368 22378
subst 22322 22324 22058 22336 22379
s 22057
= 1 22321
+ 22057 0
s 22383
+ 22320 0
s 22385
= 22386 208
add0 22057
law 22388
refl 22384
law 22390
subst 22387 22383 22057 22389 22391
addS 22057 0
law 22393
subst 22322 22384 22381 22392 22394
refl 22318
law 22396
subst 22382 22318 22381 22395 22397
= 22051 208
= 22050 1
* 1 7374
+ 22401 5
+ 1 22402
* 17 22403
+ 7364 17
+ 5 22405
* 127 22406
= 22407 1
* 17 22402
+ 70 22409
* 127 22405
+ 163 22411
= 22412 1
+ 1494 22409
+ 2586 22411
= 22415 22083
= 22411 1
* 17 22401
+ 22418 69
* 127 7364
+ 22420 462
= 22421 1
+ 22055 69
+ 22072 462
= 22424 22081
refl 22423
law 22426
subst 22425 69 7374 7873 22427
+ 1 462
= 22421 22429
= 22420 1
* 17 7374
* 1 22432
* 5 21471
= 22434 59
= 21471 1
* 7374 17
spec 10394 17 10395
* 69 17
= 21477 1207
refl 22439
law 22441
subst 22440 69 7374 7873 22442
= 1 21477
spec 10404 17 10405
subst 22444 22439 22432 22445 22442
subst 22436 22439 22437 22443 22446
subst 22436 22437 22054 22438 22447
refl 22433
law 22449
subst 22435 22432 22054 22448 22450
* 1494 7374
spec 8354 7374 8355
* 70 7374
* 163 2188
= 22455 7367
refl 22454
law 22457
subst 22456 70 1494 7988 22458
= 1 22455
spec 7394 7374 8366
subst 22460 22454 22418 22461 22458
subst 22431 22454 22452 22459 22462
subst 22431 22452 22433 22453 22463
subst 22431 22433 22055 22451 22464
refl 22419
law 22466
subst 22430 22418 22055 22465 22467
subst 22422 22423 22070 22428 22468
+ 7364 1
* 127 22470
+ 22420 370
= 22471 22472
spec 21005 22401 21006
spec 22473 5 22474
subst 22417 22419 22070 22469 22475
refl 22414
law 22477
subst 22416 22409 22070 22476 22478
+ 1 22411
= 22412 22480
refl 22410
law 22482
subst 22481 70 1494 7988 22483
subst 22413 22414 22076 22479 22484
spec 21005 1 21006
spec 20265 22402 22486
subst 22408 22410 22076 22485 22487
subst 22408 22076 22057 22093 22488
= 22050 370
= 22049 1
+ 22402 1
+ 22405 5
= 22493 1
+ 22401 13
+ 7364 8
+ 5 22470
= 22496 22497
* 17 7369
+ 22499 8
+ 22499 1
+ 5 22501
= 22500 22502
all 22503
spec 34 22401 2822
spec 22504 1 22505
spec 22498 5 22506
+ 22401 8
+ 7364 18
= 22509 22470
refl 22508
law 22511
subst 22510 8 13 11105 22512
+ 22405 1
+ 7364 25
= 22514 22515
+ 22499 5
+ 22517 1
= 22518 22500
all 22519
spec 23 22401 2822
spec 22520 5 22521
spec 22516 1 22522
subst 22494 22508 22495 22513 22523
subst 22494 22495 22403 22507 22524
= 22049 13
= 22048 1
* 5 22064
* 17 22067
= 22529 1
+ 5 22401
spec 9062 22401 9063
* 5 1494
+ 20250 22533
* 17 2586
+ 7901 22535
= 22536 1
+ 5 22533
+ 17 22535
= 22539 25
= 22535 1
* 64 17
spec 7377 17 7379
* 59 17
* 69 127
= 22545 1207
refl 22544
law 22547
subst 22546 59 64 7387 22548
= 1 22545
spec 84 17 7397
subst 22550 22544 22533 22551 22548
subst 22541 22544 22542 22549 22552
subst 22541 22542 22401 22543 22553
refl 22538
law 22555
subst 22540 22533 22401 22554 22556
+ 1 22535
= 22536 22558
refl 22534
law 22560
subst 22559 20250 5 14448 22561
subst 22537 22538 22531 22557 22562
spec 20281 1494 20282
subst 22530 22534 22531 22563 22564
subst 22530 22531 22402 22532 22565
= 22048 70
refl 512
law 22568
subst 22567 511 22064 22277 22569
subst 22527 22528 22402 22566 22570
refl 513
law 22572
subst 22526 512 22402 22571 22573
subst 22491 22492 22403 22525 22574
refl 514
law 22576
subst 22490 513 22403 22575 22577
subst 22400 22404 22057 22489 22578
refl 515
law 22580
subst 22399 514 22057 22579 22581
subst 22052 22381 22318 22398 22582
subst 22052 22318 22058 22380 22583
subst 22052 22058 517 22317 22584
gen 22585
gen 22586
gen 22587
mp 521 22046 22588
intro 22589
* 17018 5
* 17634 1
s 22592
= 22591 22593
imp 22594 89
all 22595
imp 22596 89
imp 22597 89
all 22598
imp 22599 89
= 58 285
imp 22601 89
all 22602
spec 18378 208 2822
spec 356 1 2822
mp 356 22604 22605
= 128 142
imp 22607 89
all 22608
imp 22609 89
spec 8535 127 8548
+ 208 5
= 22612 17
spec 530 5 2822
+ 6 17
= 22615 1
+ 51 13
+ 183 5
= 1 22618
= 22618 1
+ 5431 5
= 22621 1
+ 51 18
= 22623 328
refl 21604
law 22625
subst 22624 8 13 11105 22626
+ 5431 1
+ 51 25
= 22628 22629
spec 22102 5 22103
spec 22630 1 22631
subst 22622 21604 22617 22627 22632
= 22618 13
= 183 1
spec 9062 51 9063
= 1 5438
= 5438 1
= 5447 208
refl 16208
law 22640
subst 22639 10179 5 10181 22641
addS 5 0
law 22643
subst 22638 16208 6 22642 22644
refl 16203
law 22646
subst 22637 16203 6 22645 22647
subst 22635 16203 4601 22636 22648
refl 7
law 22650
subst 22634 6 4601 22649 22651
subst 22620 22100 22617 22633 22652
subst 22619 7 22617 22653 22651
+ 328 5
spec 22102 1 22103
spec 22101 5 22656
= 22615 42
refl 22612
law 22659
subst 22658 208 328 16228 22660
subst 22616 22655 22617 22657 22661
subst 22616 22617 7 22654 22662
subst 22616 7 17 2822 22663
mp 22613 22614 22664
intro 22665
mp 532 22611 22666
mp 22610 22667 2822
mp 2028 22606 22668
* 18519 5
s 21969
= 22670 22671
imp 22672 89
all 22673
imp 22674 89
imp 22675 89
all 22676
imp 22677 89
* 17018 1
* 17017 17017
* 17017 22680
s 22681
= 22679 22682
imp 22683 89
all 22684
= 328 17017
imp 22686 89
all 22687
imp 22688 89
spec 460 489 2822
= 328 672
imp 22691 89
all 22692
imp 22693 89
imp 361 22694
imp 9402 22695
spec 368 183 2822
spec 22696 285 22697
mp 9398 22698 19814
mp 8626 22699 2822
mp 22689 22690 22700
* 667 794
s 22702
* 22703 5
s 21954
= 22704 22705
imp 22706 89
all 22707
imp 22708 89
imp 22709 89
all 22710
imp 22711 89
* 322 17
* 322 18518
* 22713 22714
+ 22715 5
* 18519 22716
= 22717 22671
imp 22718 89
all 22719
imp 22720 89
* 412 17017
* 9498 22722
+ 22723 1
spec 22710 22724 2822
* 17018 22724
* 17634 22723
s 22727
= 22726 22728
spec 22719 22723 2822
= 22717 1
* 17018 22723
+ 22732 22679
* 18519 22715
+ 22734 22670
= 22735 1
+ 22732 22682
* 18518 18518
* 18518 22738
s 22739
+ 22734 22740
= 22741 1
* 622 22723
s 22743
+ 22732 22744
* 17572 22715
s 22746
+ 22734 22747
= 22748 1
+ 17018 622
* 22750 22723
s 22751
+ 18519 17572
* 22753 22715
s 22754
* 1 22715
s 22756
= 22755 22757
= 1 17663
= 17663 1
+ 412 183
* 22761 621
s 22762
+ 322 412
* 22764 628
s 22765
= 22766 1
+ 17017 622
s 22768
= 1 22753
+ 18519 1
+ 18518 1
s 22772
= 22771 22773
spec 11 17017 2822
spec 22774 622 22775
refl 22750
law 22777
subst 22770 22750 22769 22776 22778
= 22766 208
* 22764 1
+ 675 417
= 22781 22782
+ 667 5
* 22784 1
+ 19105 59
= 22785 22786
all 22787
spec 80 412 2822
spec 22788 183 22789
spec 22783 621 22790
refl 22763
law 22792
subst 22780 22762 22768 22791 22793
subst 22767 22769 22750 22779 22794
s 10274
= 17663 22796
+ 412 17
s 22798
= 1 22764
addS 412 17
law 22801
refl 22761
law 22803
subst 22800 22761 22799 22802 22804
= 667 208
+ 322 127
= 1 22807
refl 22798
law 22809
subst 22808 22798 142 2822 22810
refl 322
law 22812
subst 22806 142 22798 22811 22813
subst 4613 22799 22761 22805 22814
refl 17634
law 22816
subst 22797 322 22761 22815 22817
subst 22760 22763 22750 22795 22818
subst 22759 17634 22750 22819 22817
refl 22752
law 22821
subst 22758 22750 17634 22820 22822
+ 22732 22743
s 22824
+ 22734 22746
s 22826
= 22827 208
= 1 22754
* 22753 1
* 18519 1
* 17572 1
+ 22831 22832
= 22830 22833
+ 22703 5
* 22835 1
* 22703 1
+ 22837 59
= 22836 22838
all 22839
spec 80 17018 2822
spec 22840 622 22841
spec 22834 22723 22842
refl 22751
law 22844
subst 22829 22751 22824 22843 22845
refl 22825
law 22847
subst 22828 22824 22751 22846 22848
addS 22732 22743
law 22850
subst 22749 22825 22752 22849 22851
subst 22749 22752 22728 22823 22852
+ 22734 208
= 22741 22854
= 1 22746
= 22746 1
* 183 9498
* 621 22722
* 22858 22859
* 628 22714
* 1 22861
= 22862 22739
* 412 22713
= 1 22864
= 22864 1
* 412 9484
* 412 17
* 322 22868
= 22869 675
refl 22867
law 22871
subst 22870 9484 621 2822 22872
+ 7364 2586
+ 7374 22874
+ 5 22875
= 1 22869
= 22869 1
+ 5 7374
* 14681 22879
* 4577 20798
= 22881 1
+ 22879 22874
+ 20798 1
+ 17 22119
= 22884 22885
spec 20159 7374 20160
spec 22886 22874 22887
* 51 22879
* 127 22879
+ 22889 22890
* 51 20798
* 142 20798
+ 22892 22893
= 22894 1
+ 22879 22890
+ 20798 22893
= 22897 22884
= 22893 1
+ 2586 7364
+ 1 2183
= 22087 22901
spec 15 2586 2822
spec 22902 7364 22903
* 127 7374
+ 163 22905
* 142 2188
+ 161 22907
= 22908 1
+ 2586 22905
+ 2183 22907
= 22911 22087
= 22907 1
* 5 462
* 17 2060
= 22915 70
refl 22914
law 22917
subst 22916 462 2188 7413 22918
* 2586 17
spec 7451 17 7452
* 163 17
* 161 127
= 22923 1207
refl 22922
law 22925
subst 22924 163 2586 13957 22926
= 1 22923
spec 13963 17 13964
subst 22928 22922 22905 22929 22926
subst 22913 22922 22920 22927 22930
subst 22913 22920 22914 22921 22931
subst 22913 22914 7364 22919 22932
refl 22910
law 22934
subst 22912 22905 7364 22933 22935
+ 1 22907
= 22908 22937
refl 22906
law 22939
subst 22938 163 2586 13957 22940
subst 22909 22910 22900 22936 22941
* 142 25
+ 161 1006
= 22943 22944
* 285 8
+ 1934 1399
= 22946 22947
all 22948
spec 74 127 2822
spec 22949 5 22950
spec 22945 7374 22951
subst 22899 22906 22900 22942 22952
subst 22899 22900 22874 22904 22953
refl 22896
law 22955
subst 22898 22890 22874 22954 22956
+ 1 22893
= 22894 22958
= 22892 1
* 51 7374
+ 251 22961
+ 11978 21548
= 22963 1
+ 5 22961
+ 17 21548
= 22966 25
spec 56 7374 2822
refl 22965
law 22969
subst 22967 22961 7374 22968 22970
+ 1 21548
= 22963 22972
refl 22962
law 22974
subst 22973 251 5 21562 22975
subst 22964 22965 22879 22971 22976
spec 21569 7374 21575
subst 22960 22962 22879 22977 22978
refl 22891
law 22980
subst 22959 22889 22879 22979 22981
subst 22895 22896 22883 22957 22982
spec 21669 22879 21670
subst 22882 22891 22883 22983 22984
subst 22882 22883 22876 22888 22985
* 14681 9484
* 4577 22868
= 22988 21667
= 22868 1
* 5431 5
* 14681 17
= 22992 1
+ 251 69
+ 11978 462
= 22995 1
+ 5 69
+ 17 462
= 22998 25
refl 22997
law 23000
subst 22999 69 7374 7873 23001
= 22995 22429
refl 22994
law 23004
subst 23003 251 5 21562 23005
subst 22996 22997 22879 23002 23006
= 21649 21652
spec 4605 17 4606
spec 23008 5 23009
subst 22993 22994 22879 23007 23010
= 22868 1494
refl 9484
law 23013
subst 23012 183 5431 5462 23014
subst 22990 22991 22879 23011 23015
refl 22987
law 23017
subst 22989 9484 22879 23016 23018
* 1 22868
= 22869 23020
subst 23021 412 14681 21153 22872
subst 22878 22987 22880 23019 23022
subst 22878 22880 22876 22986 23023
subst 22877 22867 22876 23024 22872
+ 5 2586
* 5431 23026
+ 17 2183
* 14681 23028
= 23029 1
+ 7374 7364
+ 23026 23031
+ 2188 22499
+ 23028 23033
= 23034 1
+ 2586 23031
+ 5 23036
+ 2183 23033
+ 17 23038
= 23039 25
= 23038 1
+ 7374 22900
+ 2183 22499
+ 2188 23043
= 23044 22119
refl 23042
law 23046
subst 23045 22900 22874 22904 23047
+ 2183 22119
+ 2188 22087
= 23049 23050
+ 901 8
+ 901 1
+ 5 23053
= 23052 23054
all 23055
spec 34 2586 2822
spec 23056 7374 23057
spec 23051 7364 23058
subst 23041 23042 22875 23048 23059
refl 23037
law 23061
subst 23040 23036 22875 23060 23062
+ 23028 1
+ 17 22087
= 23064 23065
spec 20159 2586 20160
spec 23066 23031 23067
subst 23035 23037 22876 23063 23068
* 51 23026
* 17 23026
+ 23070 23071
* 51 23028
* 127 23028
+ 23073 23074
= 23075 1
+ 23026 23071
+ 23028 23074
= 23078 23064
= 23074 1
+ 69 22535
* 127 2183
+ 462 23082
= 23083 1
+ 7374 22535
+ 2188 23082
= 23086 22119
= 23082 1
* 7374 127
spec 10394 127 10395
* 462 142
= 23091 7410
refl 22545
law 23093
subst 23092 69 7374 7873 23094
= 1 23091
spec 10404 127 10405
subst 23096 22545 22535 23097 23094
subst 23088 22545 23089 23095 23098
subst 23088 23089 7364 23090 23099
refl 23085
law 23101
subst 23087 22535 7364 23100 23102
+ 1 23082
= 23083 23104
refl 23081
law 23106
subst 23105 69 7374 7873 23107
subst 23084 23085 23031 23103 23108
* 127 25
+ 462 370
= 23110 23111
spec 21005 5 21006
spec 23112 2586 23113
subst 23080 23081 23031 23109 23114
refl 23077
law 23116
subst 23079 23071 23031 23115 23117
+ 1 23074
= 23075 23119
= 23073 1
+ 251 22209
* 51 2183
+ 11978 23123
= 23124 1
+ 5 22209
+ 17 23123
= 23127 25
spec 56 2586 2822
refl 23126
law 23130
subst 23128 22209 2586 23129 23131
+ 1 23123
= 23124 23133
refl 23122
law 23135
subst 23134 251 5 21562 23136
subst 23125 23126 23026 23132 23137
spec 21569 2586 21575
subst 23121 23122 23026 23138 23139
refl 23072
law 23141
subst 23120 23070 23026 23140 23142
subst 23076 23077 23032 23118 23143
spec 23008 23026 23009
subst 23030 23072 23032 23144 23145
subst 23030 23032 22876 23069 23146
* 5431 9498
* 14681 22713
= 23149 21649
= 22713 1
* 14681 5
* 4577 17
= 23153 1
+ 251 163
+ 11978 161
= 23156 1
+ 5 163
+ 17 161
= 23159 25
refl 23158
law 23161
subst 23160 163 2586 13957 23162
+ 1 161
= 23156 23164
refl 23155
law 23166
subst 23165 251 5 21562 23167
subst 23157 23158 23026 23163 23168
spec 21669 5 21670
subst 23154 23155 23026 23169 23170
= 22713 1494
refl 9498
law 23173
subst 23172 412 14681 21153 23174
subst 23151 23152 23026 23171 23175
refl 23148
law 23177
subst 23150 9498 23026 23176 23178
* 1 22713
= 22864 23180
refl 22858
law 23182
subst 23181 183 5431 5462 23183
subst 22866 23148 23027 23179 23184
subst 22866 23027 22876 23147 23185
subst 22866 22876 22867 23025 23186
subst 22866 22867 17017 22873 23187
subst 22865 22858 17017 23188 23183
* 18518 1
= 23190 22739
= 1 22861
= 22861 1
* 621 412
* 23194 17017
* 628 322
* 23196 18518
* 1 18518
= 23197 23198
spec 10275 412 10276
refl 23195
law 23201
subst 23199 23194 17017 23200 23202
= 1 23197
* 23196 1
* 628 675
= 23205 23206
spec 10301 412 10302
spec 23207 17017 23208
subst 23204 23195 22859 23209 23202
subst 23193 23195 22680 23203 23210
refl 22859
law 23212
subst 23192 22859 22680 23211 23213
refl 22681
law 23215
subst 23191 22680 22859 23214 23216
subst 22863 17017 22858 23189 23217
* 22713 1
* 17572 23219
* 22864 2327
= 23220 23221
* 17618 59
* 672 2967
= 23223 23224
all 23225
* 15171 59
* 967 70
= 23227 23228
all 23229
all 23230
spec 468 183 2822
spec 23231 621 23232
spec 23226 9498 23233
spec 23222 22722 23234
subst 22857 22860 22681 23218 23235
refl 22743
law 23237
subst 22856 22743 22681 23236 23238
refl 22737
law 23240
subst 22855 22681 22743 23239 23241
subst 22742 22745 22728 22853 23242
+ 22734 1
= 22735 23244
refl 22733
law 23246
subst 23245 22679 22682 2822 23247
subst 22736 22737 22728 23243 23248
+ 22715 1
* 18519 23250
+ 22734 22831
= 23251 23252
* 22703 8
+ 22704 22837
= 23254 23255
all 23256
spec 74 17018 2822
spec 23257 22723 23258
spec 23253 1 23259
subst 22731 22733 22728 23249 23260
mp 22729 22730 23261
intro 23262
mp 22721 22725 23263
intro 23264
mp 22712 2822 23265
intro 23266
gen 23267
mp 22685 22701 23268
intro 23269
dne 23270
mp 22678 2822 23271
intro 23272
gen 23273
mp 22603 22669 23274
intro 23275
dne 23276
mp 22600 2822 23277
intro 23278
gen 23279
mp 348 2822 23280
intro 23281
dne 23282
intro 23283
intro 23284
intro 23285
intro 23286
gen 23287
gen 23288
gen 23289
gen 23290
mp 510 22590 23291
intro 23292
* 2060 69
= 23294 1
* 127 83
* 127 69
* 142 23297
= 23298 1
* 127 7376
* 161 163
= 1 23301
spec 13963 70 13964
refl 464
law 23304
subst 23302 464 23300 23303 23305
= 23298 1006
= 23297 1
* 17 163
= 1 23309
= 23309 1
= 23309 70
refl 7376
law 23313
subst 23312 70 1494 7988 23314
subst 23311 22533 22401 22554 23315
subst 23310 7376 22401 23316 23314
* 17 64
= 22905 1
= 22914 59
refl 2424
law 23321
subst 23320 69 7374 7873 23322
* 1494 5
spec 8354 5 8355
* 70 5
= 22922 1494
refl 23326
law 23328
subst 23327 70 1494 7988 23329
= 1 22922
spec 7394 5 8366
subst 23331 23326 23318 23332 23329
subst 23319 23326 23324 23330 23333
subst 23319 23324 2424 23325 23334
subst 23319 2424 22401 23323 23335
= 23297 370
refl 83
law 23338
subst 23337 59 64 7387 23339
subst 23308 23318 22401 23336 23340
subst 23308 22401 7376 23317 23341
refl 23296
law 23343
subst 23307 83 7376 23342 23344
subst 23299 23300 464 23306 23345
spec 21485 59 21486
subst 23295 23296 464 23346 23347
gen 23348
gen 23349
gen 23350
gen 23351
mp 469 23293 23352
intro 23353
* 17 22053
s 23355
= 9487 23356
imp 23357 89
all 23358
imp 23359 89
s 59
* 6 23361
= 23362 455
spec 23358 23361 2822
s 64
* 208 23365
* 1 1
* 1 23367
s 23368
= 23366 23369
* 6 5
s 23371
* 17252 23372
= 23373 1
+ 23367 23368
+ 23367 23375
+ 23367 23376
+ 1 23377
+ 1 23378
+ 1 23379
+ 51 23380
+ 51 23381
* 208 208
* 208 23383
s 23384
* 6 6
* 6 23386
s 23387
= 1 23388
= 23388 1
+ 23381 51
+ 453 454
+ 453 23392
+ 453 23393
+ 5 23394
+ 5 23395
+ 5 23396
+ 51 23397
+ 23398 51
= 23399 1
+ 23380 51
+ 51 23401
+ 23397 51
+ 51 23403
= 23404 328
= 23403 1
+ 51 23379
+ 1 23407
spec 21605 23379 21607
+ 23379 51
+ 1 23410
+ 23396 51
+ 5 23412
= 23413 8
= 23412 1
+ 51 23378
+ 1 23416
spec 21605 23378 21607
+ 23378 51
+ 1 23419
+ 23395 51
+ 5 23421
= 23422 8
= 23421 1
+ 51 23377
+ 1 23425
spec 21605 23377 21607
+ 23377 51
+ 1 23428
+ 23394 51
+ 5 23430
= 23431 8
= 23430 1
+ 51 23376
+ 23367 23434
+ 453 328
+ 453 1
+ 51 23437
= 23436 23438
+ 22053 8
+ 22053 1
+ 5 23441
= 23440 23442
all 23443
spec 34 23367 2822
spec 23444 51 23445
spec 23439 23376 23446
+ 23376 51
+ 23367 23448
+ 23393 51
+ 453 23450
= 23451 23437
= 23450 1
+ 51 23375
+ 23367 23454
spec 23439 23375 23446
+ 23375 51
+ 23367 23457
+ 23392 51
+ 453 23459
= 23460 23437
= 23459 1
+ 51 23368
+ 23367 23463
spec 23439 23368 23446
+ 23368 51
+ 23367 23466
+ 454 51
+ 453 23468
= 23469 23437
+ 454 1
+ 1 454
= 23471 23472
spec 15 23368 2822
spec 23473 51 23474
refl 23467
law 23476
subst 23470 23466 23463 23475 23477
+ 23392 1
+ 453 23471
= 23479 23480
+ 22053 5
+ 23482 1
= 23483 23440
all 23484
spec 23 23367 2822
spec 23485 23368 23486
spec 23481 51 23487
subst 23462 23467 23464 23478 23488
subst 23462 23464 23454 23465 23489
refl 23458
law 23491
subst 23461 23457 23454 23490 23492
+ 23393 1
+ 453 23479
= 23494 23495
spec 23485 23375 23486
spec 23496 51 23497
subst 23453 23458 23455 23493 23498
subst 23453 23455 23434 23456 23499
refl 23449
law 23501
subst 23452 23448 23434 23500 23502
+ 23394 1
+ 453 23494
= 23504 23505
spec 23485 23376 23486
spec 23506 51 23507
subst 23433 23449 23435 23503 23508
subst 23433 23435 23425 23447 23509
refl 23429
law 23511
subst 23432 23428 23425 23510 23512
+ 23395 1
+ 5 23504
= 23514 23515
spec 22 23377 20201
spec 23516 51 23517
subst 23424 23429 23426 23513 23518
subst 23424 23426 23416 23427 23519
refl 23420
law 23521
subst 23423 23419 23416 23520 23522
+ 23396 1
+ 5 23514
= 23524 23525
spec 22 23378 20201
spec 23526 51 23527
subst 23415 23420 23417 23523 23528
subst 23415 23417 23407 23418 23529
refl 23411
law 23531
subst 23414 23410 23407 23530 23532
+ 23397 1
+ 5 23524
= 23534 23535
spec 22 23379 20201
spec 23536 51 23537
subst 23406 23411 23408 23533 23538
subst 23406 23408 23381 23409 23539
refl 23402
law 23541
subst 23405 23401 23381 23540 23542
+ 23398 1
+ 51 23534
= 23544 23545
spec 22102 23380 22103
spec 23546 51 23547
subst 23400 23402 23382 23543 23548
s 23381
= 1 23399
+ 23381 0
s 23552
+ 23398 0
s 23554
= 23555 208
add0 23381
law 23557
refl 23553
law 23559
subst 23556 23552 23381 23558 23560
addS 23381 0
law 23562
subst 23400 23553 23550 23561 23563
refl 23391
law 23565
subst 23551 23391 23550 23564 23566
= 23388 208
= 23387 1
+ 1 23367
+ 1 23570
+ 51 23571
* 328 23572
+ 5 453
+ 5 23574
+ 51 23575
* 4601 23576
= 23577 1
+ 1 23376
+ 23572 23579
+ 5 23393
+ 23576 23581
= 23582 1
+ 23571 23579
+ 51 23584
+ 23575 23581
+ 51 23586
= 23587 328
= 23586 1
+ 23570 23579
+ 1 23590
+ 23574 23581
+ 5 23592
= 23593 8
= 23592 1
+ 23367 23579
+ 1 23596
+ 453 23581
+ 5 23598
= 23599 8
+ 453 8
+ 5 23437
= 23601 23602
spec 23444 1 23445
spec 23603 23376 23604
refl 23597
law 23606
subst 23600 23596 23378 23605 23607
+ 23574 1
= 23609 23602
spec 22 23367 20201
spec 23610 23579 23611
subst 23595 23597 23379 23608 23612
refl 23591
law 23614
subst 23594 23590 23379 23613 23615
+ 23575 1
+ 5 23609
= 23617 23618
spec 22 23570 20201
spec 23619 23579 23620
subst 23589 23591 23380 23616 23621
refl 23585
law 23623
subst 23588 23584 23380 23622 23624
+ 23576 1
+ 51 23617
= 23626 23627
spec 22102 23571 22103
spec 23628 23579 23629
subst 23583 23585 23381 23625 23630
* 51 23572
* 1 23572
+ 23632 23633
* 51 23576
* 5 23576
+ 23635 23636
= 23637 1
+ 23572 23633
+ 23576 23636
= 23640 23626
= 23636 1
* 1 23571
+ 52 23643
* 5 23575
+ 20250 23645
= 23646 1
+ 1 23643
+ 5 23645
= 23649 8
= 23645 1
* 1 23570
+ 23367 23652
* 5 23574
+ 453 23654
= 23655 23437
* 5 8
+ 453 59
= 23657 23658
spec 73 1 20302
spec 23659 23367 23660
refl 23653
law 23662
subst 23656 23652 23375 23661 23663
spec 23659 23570 23660
subst 23651 23653 23376 23664 23665
refl 23648
law 23667
subst 23650 23643 23376 23666 23668
+ 1 23645
= 23646 23670
refl 23644
law 23672
subst 23671 52 1 12213 23673
subst 23647 23648 23579 23669 23674
spec 20316 23571 20317
subst 23642 23644 23579 23675 23676
refl 23639
law 23678
subst 23641 23633 23579 23677 23679
+ 1 23636
= 23637 23681
= 23635 1
* 51 23571
+ 22206 23684
* 51 23575
+ 22206 23686
= 23687 1
+ 51 23684
+ 51 23686
= 23690 328
= 23686 1
* 51 23570
+ 55 23693
* 51 23574
+ 251 23695
= 23696 1
+ 1 23693
+ 5 23695
= 23699 8
= 23695 1
* 51 23367
+ 55 23702
* 51 453
+ 251 23704
= 23705 1
+ 1 23702
+ 5 23704
= 23708 8
spec 56 23367 2822
refl 23707
law 23711
subst 23709 23702 23367 23710 23712
+ 1 23704
= 23705 23714
refl 23703
law 23716
subst 23715 55 1 16144 23717
subst 23706 23707 23570 23713 23718
spec 21573 1 21574
spec 21572 23367 23720
subst 23701 23703 23570 23719 23721
refl 23698
law 23723
subst 23700 23693 23570 23722 23724
+ 1 23695
= 23696 23726
refl 23694
law 23728
subst 23727 55 1 16144 23729
subst 23697 23698 23571 23725 23730
spec 21572 23570 23720
subst 23692 23694 23571 23731 23732
refl 23689
law 23734
subst 23691 23684 23571 23733 23735
+ 1 23686
= 23687 23737
refl 23685
law 23739
subst 23738 22206 51 22221 23740
subst 23688 23689 23572 23736 23741
spec 22228 23571 22229
subst 23683 23685 23572 23742 23743
refl 23634
law 23745
subst 23682 23632 23572 23744 23746
subst 23638 23639 23580 23680 23747
spec 4605 1 4606
spec 4604 23572 23749
subst 23578 23634 23580 23748 23750
subst 23578 23580 23381 23631 23751
* 328 23383
* 4601 23386
= 23754 4602
= 23386 1
* 328 328
* 4601 4601
= 23758 1
+ 328 23570
spec 22101 23570 22656
* 1 328
+ 22226 23762
* 51 4601
* 5 4601
+ 23764 23765
= 23766 1
+ 328 23762
+ 4601 23765
= 23769 22100
= 23765 1
+ 52 23367
+ 20250 453
+ 1 453
= 23773 23774
refl 23772
law 23776
subst 23775 52 1 12213 23777
spec 20316 1 20317
subst 23771 23772 23570 23778 23779
refl 23768
law 23781
subst 23770 23762 23570 23780 23782
+ 1 23765
= 23766 23784
= 23764 1
+ 22206 251
= 23787 1
+ 51 55
+ 51 251
= 23790 328
refl 23789
law 23792
subst 23791 55 1 16144 23793
+ 1 251
= 23787 23795
refl 22227
law 23797
subst 23796 22206 51 22221 23798
subst 23788 23789 328 23794 23799
spec 22228 1 22229
subst 23786 22227 328 23800 23801
refl 23763
law 23803
subst 23785 22226 328 23802 23804
subst 23767 23768 23760 23783 23805
spec 4604 328 23749
subst 23759 23763 23760 23806 23807
subst 23759 23760 23572 23761 23808
* 328 208
* 4601 6
= 23811 4602
refl 23810
law 23813
subst 23812 208 328 16228 23814
* 1 6
= 23386 23816
refl 23383
law 23818
subst 23817 208 328 16228 23819
subst 23756 23810 23757 23815 23820
subst 23756 23757 23572 23809 23821
refl 23753
law 23823
subst 23755 23383 23572 23822 23824
* 1 23386
= 23387 23826
refl 23384
law 23828
subst 23827 208 328 16228 23829
subst 23569 23753 23573 23825 23830
subst 23569 23573 23381 23752 23831
refl 23385
law 23833
subst 23568 23384 23381 23832 23834
subst 23390 23550 23391 23567 23835
subst 23390 23391 23382 23549 23836
subst 23389 23385 23382 23837 23834
+ 51 328
+ 51 23570
* 23839 23840
+ 51 4601
+ 51 23574
* 23842 23843
= 23844 1
+ 1 23579
+ 51 23846
+ 23840 23847
+ 5 23581
+ 51 23849
+ 23843 23850
= 23851 1
+ 23570 23847
+ 51 23853
+ 23574 23850
+ 51 23855
= 23856 328
= 23855 1
+ 23367 23847
+ 1 23859
+ 453 23850
+ 5 23861
= 23862 8
= 23861 1
+ 23367 23846
+ 51 23865
+ 453 23849
+ 51 23867
= 23868 328
= 23867 1
spec 23603 23579 23604
subst 23870 23597 23379 23608 23871
refl 23866
law 23873
subst 23869 23865 23379 23872 23874
spec 23439 23846 23446
subst 23864 23866 23407 23875 23876
refl 23860
law 23878
subst 23863 23859 23407 23877 23879
spec 23610 23847 23611
subst 23858 23860 23408 23880 23881
subst 23858 23408 23381 23409 23882
refl 23854
law 23884
subst 23857 23853 23381 23883 23885
+ 23843 1
+ 51 23609
= 23887 23888
spec 22102 23570 22103
spec 23889 23847 23890
subst 23852 23854 23382 23886 23891
* 51 23840
* 328 23840
+ 23893 23894
* 51 23843
* 4601 23843
+ 23896 23897
= 23898 1
+ 23840 23894
+ 23843 23897
= 23901 23887
= 23897 1
+ 1 23375
+ 23840 23904
+ 5 23392
+ 23843 23906
= 23907 1
+ 23570 23904
+ 51 23909
+ 23574 23906
+ 51 23911
= 23912 328
= 23911 1
+ 23367 23904
+ 1 23915
+ 453 23906
+ 5 23917
= 23918 8
spec 23603 23375 23604
refl 23916
law 23921
subst 23919 23915 23579 23920 23922
spec 23610 23904 23611
subst 23914 23916 23846 23923 23924
refl 23910
law 23926
subst 23913 23909 23846 23925 23927
spec 23889 23904 23890
subst 23908 23910 23847 23928 23929
* 1 23840
+ 23893 23931
* 5 23843
+ 23896 23933
= 23934 1
+ 23840 23931
+ 23843 23933
= 23937 23887
= 23933 1
+ 52 23652
+ 20250 23654
= 23941 1
+ 1 23652
+ 5 23654
= 23944 8
refl 23943
law 23946
subst 23945 23652 23375 23661 23947
+ 1 23654
= 23941 23949
refl 23940
law 23951
subst 23950 52 1 12213 23952
subst 23942 23943 23904 23948 23953
spec 20316 23570 20317
subst 23939 23940 23904 23954 23955
refl 23936
law 23957
subst 23938 23931 23904 23956 23958
+ 1 23933
= 23934 23960
= 23896 1
+ 22206 23693
+ 22206 23695
= 23964 1
+ 51 23693
+ 51 23695
= 23967 328
refl 23966
law 23969
subst 23968 23693 23570 23722 23970
= 23964 23726
refl 23963
law 23973
subst 23972 22206 51 22221 23974
subst 23965 23966 23840 23971 23975
spec 22228 23570 22229
subst 23962 23963 23840 23976 23977
refl 23932
law 23979
subst 23961 23893 23840 23978 23980
subst 23935 23936 23905 23959 23981
spec 4604 23840 23749
subst 23903 23932 23905 23982 23983
subst 23903 23905 23847 23930 23984
refl 23900
law 23986
subst 23902 23894 23847 23985 23987
+ 1 23897
= 23898 23989
refl 23895
law 23991
subst 23990 23893 23840 23978 23992
subst 23899 23900 23848 23988 23993
* 23842 1
+ 55 4602
= 23995 23996
spec 4605 328 4606
spec 23997 23840 23998
subst 23845 23895 23848 23994 23999
subst 23845 23848 23382 23892 24000
* 208 1
s 24002
* 23839 24003
* 23842 23372
= 24005 23995
= 23372 1
+ 23570 51
+ 23574 51
= 24009 1
+ 51 23367
+ 1 24011
spec 21605 23367 21607
+ 23367 51
+ 1 24014
+ 453 51
+ 5 24016
= 24017 8
= 23437 23774
spec 15 23367 2822
spec 24019 51 24020
refl 24015
law 24022
subst 24018 24014 24011 24021 24023
spec 23610 51 23611
subst 24010 24015 24012 24024 24025
subst 24010 24012 23840 24013 24026
s 23570
= 1 24009
+ 23570 0
s 24030
+ 23574 0
s 24032
= 24033 208
add0 23570
law 24035
refl 24031
law 24037
subst 24034 24030 23570 24036 24038
addS 23570 0
law 24040
subst 24010 24031 24028 24039 24041
refl 24008
law 24043
subst 24029 24008 24028 24042 24044
= 23372 208
= 23371 1
* 328 1
* 4601 5
= 24049 1
+ 55 23367
+ 251 453
= 24052 23774
refl 24051
law 24054
subst 24053 55 1 16144 24055
spec 4604 1 23749
subst 24050 24051 23570 24056 24057
= 23371 64
refl 24002
law 24060
subst 24059 208 328 16228 24061
subst 24047 24048 23570 24058 24062
refl 24003
law 24064
subst 24046 24002 23570 24063 24065
subst 24007 24028 24008 24045 24066
subst 24007 24008 23840 24027 24067
refl 24004
law 24069
subst 24006 24003 23840 24068 24070
* 1 23372
= 23373 24072
s 208
= 17252 1
+ 328 51
+ 4601 51
= 24077 1
+ 51 16200
+ 51 16203
= 24080 328
refl 24079
law 24082
subst 24081 16200 328 16202 24083
spec 22101 51 22656
subst 24078 24079 23839 24084 24085
s 328
= 1 24077
+ 328 0
s 24089
+ 4601 0
s 24091
= 24092 208
add0 328
law 24094
refl 24090
law 24096
subst 24093 24089 328 24095 24097
addS 328 0
law 24099
subst 24078 24090 24087 24098 24100
refl 24076
law 24102
subst 24088 24076 24087 24101 24103
= 17252 208
refl 24074
law 24106
subst 24105 208 328 16228 24107
subst 24075 24087 24076 24104 24108
subst 24075 24076 23839 24086 24109
* 24074 24003
refl 24111
law 24112
subst 24073 24074 23839 24110 24113
subst 23374 24004 23841 24071 24114
subst 23374 23841 23382 24001 24115
subst 23374 23382 23385 23838 24116
subst 23370 208 5 11627 24117
mp 23363 23364 24118
intro 24119
mp 23360 2822 24120
intro 24121
gen 24122
mp 211 11620 24123
intro 24124
dne 24125
intro 24126
gen 24127
mp 461 23354 24128
intro 24129
spec 213 1 2822
mp 207 24131 9755
intro 24132
gen 24133
mp 452 24130 24134
intro 24135
imp 439 89
all 24137
= 18907 17
imp 24139 89
all 24140
imp 24141 89
imp 24142 89
imp 720 24143
imp 24144 89
imp 24145 89
all 24146
imp 24147 89
* 208 5
spec 429 24149 2822
spec 24148 17 24150
imp 728 89
all 24152
imp 24153 89
spec 24152 1 2822
imp 18914 728
* 490 1
+ 24157 5
= 24158 621
imp 24159 89
all 24160
imp 24161 89
imp 24162 89
imp 16747 24163
imp 24164 89
imp 24165 16756
all 24166
= 432 628
imp 24168 89
all 24169
imp 24170 89
imp 24171 89
imp 275 24172
imp 24173 89
= 628 277
imp 24175 89
all 24176
imp 24177 89
imp 24178 89
imp 275 24179
imp 24180 89
imp 24174 24181
all 24182
all 24183
spec 443 127 2822
spec 24184 17 24185
spec 24167 5 24186
spec 24156 1 24187
mp 439 24188 2822
mp 284 24155 24189
intro 24190
mp 24154 2822 24191
intro 24192
gen 24193
mp 24138 24151 24194
intro 24195
dne 24196
gen 24197
gen 24198
gen 24199
mp 450 24136 24200
intro 24201
mp 438 2822 19053
intro 24203
dne 24204
mp 275 2822 24205
mp 436 2822 2822
intro 24207
intro 24208
mp 438 2822 24209
intro 24210
dne 24211
spec 573 1 2822
= 1 19066
subst 24214 432 142 2822 19074
subst 9463 432 277 19075 24215
mp 278 24213 24216
intro 24217
mp 575 2822 24218
intro 24219
gen 24220
mp 435 24212 24221
intro 24222
dne 24223
mp 281 24206 24224
intro 24225
intro 24226
gen 24227
gen 24228
gen 24229
gen 24230
mp 444 24202 24231
intro 24232
= 418 183
imp 24234 89
all 24235
imp 24236 89
imp 24237 89
imp 416 24238
imp 24239 89
imp 24240 89
all 24241
imp 24242 89
imp 428 24243
all 24244
= 11632 0
imp 24246 89
all 24247
imp 24248 89
imp 24249 89
imp 11631 24250
imp 24251 89
imp 24252 89
all 24253
imp 24254 89
ind 428
+ 58 0
= 24257 0
imp 24258 89
all 24259
imp 24260 89
imp 24261 89
imp 356 24262
imp 24263 89
spec 24253 0 2822
mp 356 2822 22605
* 208 0
+ 24267 0
= 24268 0
spec 24259 0 2822
* 6 0
+ 24271 0
= 24272 1
mul0 208
law 24274
add0 24267
law 24276
subst 24273 24267 0 24275 24277
mp 24269 24270 24278
intro 24279
mp 24261 24266 24280
intro 24281
mp 24264 24265 24282
intro 24283
mp 24255 24256 24284
+ 675 5
= 24286 412
imp 24287 89
all 24288
imp 24289 89
imp 24290 89
imp 8527 24291
imp 24292 89
imp 24293 89
all 24294
imp 24295 89
mp 422 2822 2822
intro 24297
intro 24298
mp 424 2822 24299
intro 24300
dne 24301
+ 19105 5
= 24303 322
imp 24304 89
all 24305
imp 24306 89
imp 24307 89
imp 11658 24308
imp 24309 89
imp 24310 89
all 24311
imp 24312 89
= 6 412
imp 24314 89
= 16961 322
imp 24316 89
all 24317
imp 24318 89
+ 675 183
= 24320 412
imp 24321 89
all 24322
imp 24323 89
imp 24324 89
imp 24319 24325
imp 24326 89
spec 24311 6 2822
imp 22635 89
= 16966 5
imp 24330 89
all 24331
imp 24332 89
imp 24329 24333
imp 8543 24334
spec 225 6 2822
spec 24335 412 24336
mp 18255 24337 2822
mp 24315 24338 2822
mp 24319 2822 24339
+ 417 6
= 24341 183
spec 24322 1 2822
+ 672 183
= 24344 1
s 418
s 19096
= 24347 208
refl 24346
law 24349
subst 24348 418 17 2822 24350
addS 417 5
law 24352
subst 24345 24346 183 24351 24353
mp 24342 24343 24354
intro 24355
mp 24324 24340 24356
intro 24357
mp 24327 24328 24358
intro 24359
mp 24313 2822 24360
intro 24361
+ 675 0
= 24363 412
imp 24364 89
all 24365
imp 24366 89
imp 24367 89
imp 9402 24368
imp 24369 89
spec 24311 0 2822
spec 356 127 2822
mp 9402 2822 24372
* 412 208
+ 24374 0
= 24375 183
spec 24365 208 2822
+ 19515 0
= 24378 1
+ 417 412
= 19360 1
+ 64 1
+ 64 183
= 24382 24383
= 1 322
= 1 183
refl 6
law 24387
subst 24386 6 412 2822 24388
refl 412
law 24390
subst 24385 412 6 24389 24391
+ 58 6
refl 24393
law 24394
subst 24384 6 412 24392 24395
subst 24381 24341 183 24354 24396
mulS 412 1
law 24398
add0 24374
law 24400
subst 24379 24374 24380 24399 24401
subst 24379 24380 183 24397 24402
mp 24376 24377 24403
intro 24404
mp 24367 24373 24405
intro 24406
mp 24370 24371 24407
intro 24408
mp 24313 2822 24409
intro 24410
mp 24315 24362 24411
intro 24412
dne 24413
mp 24313 2822 24414
intro 24415
gen 24416
mp 421 24302 24417
intro 24418
dne 24419
intro 24420
mp 424 2822 19251
intro 24422
dne 24423
mp 416 24421 24424
mp 24296 2822 24425
intro 24426
gen 24427
mp 427 2822 24428
intro 24429
dne 24430
intro 24431
gen 24432
mp 24245 24285 24433
gen 24434
mp 430 24233 24435
intro 24436
= 8 412
imp 24438 89
all 24439
imp 24440 89
imp 24441 397
imp 361 24442
all 24443
imp 24444 401
imp 24445 89
imp 24446 89
imp 361 24447
imp 24448 89
imp 24449 89
all 24450
imp 24451 89
imp 409 24452
all 24453
imp 1822 397
imp 361 24455
all 24456
imp 24457 215
imp 24458 89
imp 24459 89
imp 361 24460
imp 24461 89
imp 24462 89
all 24463
imp 24464 89
ind 409
= 59 183
imp 24467 89
all 24468
imp 24469 89
imp 1822 24470
imp 361 24471
all 24472
imp 117 89
imp 24473 24474
imp 24475 89
imp 24476 89
imp 356 24477
imp 24478 89
spec 24463 208 2822
= 328 0
imp 24481 89
all 24482
imp 24483 89
spec 196 0 2822
spec 9411 1 9412
spec 9410 0 24486
mp 361 24487 2822
mp 1822 24488 2822
mp 24484 24485 24489
intro 24490
dne 24491
intro 24492
intro 24493
gen 24494
mp 24473 2822 24495
mp 117 24496 18889
intro 24497
mp 24476 24266 24498
intro 24499
mp 24479 24480 24500
intro 24501
mp 24465 24466 24502
= 8 322
imp 24504 89
all 24505
imp 24506 89
imp 24507 397
imp 361 24508
all 24509
imp 739 89
imp 24510 24511
imp 24512 89
imp 24513 89
imp 361 24514
imp 24515 89
imp 24516 89
all 24517
imp 24518 89
* 5 183
= 328 24520
imp 24521 89
all 24522
imp 24523 89
* 17 412
= 59 24525
imp 24526 89
all 24527
imp 24528 89
imp 24441 24529
imp 361 24530
all 24531
= 128 24520
imp 24533 89
all 24534
imp 24535 89
imp 24536 89
imp 24532 24537
imp 24538 89
imp 24539 89
imp 24524 24540
imp 24541 89
spec 24517 23816 2822
spec 367 6 12457
mp 361 24544 2822
spec 356 5 2822
mp 9775 24545 24546
mp 24524 2822 24547
imp 24386 89
spec 7886 183 7888
imp 477 525
imp 361 24551
spec 24552 1 2822
mp 361 24553 2822
spec 246 17 8528
spec 224 183 21934
mp 24441 24556 2822
mp 24549 24557 2822
mp 416 24555 24558
mp 393 24554 24559
mp 397 24550 24560
mp 24529 2822 24561
intro 24562
= 64 24520
spec 24527 5 2822
= 1494 24525
subst 4137 1 183 2822 4211
* 1 412
= 417 24568
spec 66 183 2822
spec 24569 5 24570
subst 24566 183 1 24567 24571
mp 24564 24565 24572
intro 24573
mp 24529 2822 24574
intro 24575
mp 24549 24563 24576
intro 24577
dne 24578
intro 24579
intro 24580
gen 24581
mp 24532 2822 24582
= 8 24520
imp 24584 89
all 24585
imp 24586 89
spec 12346 1 12347
spec 19739 23816 24588
mp 136 24589 2822
spec 388 1 2822
spec 387 6 24591
mp 9775 24592 24546
mp 24587 24590 24593
mp 24536 24583 24594
intro 24595
mp 24539 24548 24596
intro 24597
mp 24542 24543 24598
intro 24599
intro 24600
mp 136 2822 2822
intro 24602
intro 24603
mp 402 2822 24604
intro 24605
dne 24606
mp 136 24601 24607
intro 24608
mp 400 2822 2822
intro 24610
intro 24611
mp 402 2822 24612
intro 24613
dne 24614
mp 400 24609 24615
intro 24616
mp 403 2822 2822
intro 24618
intro 24619
mp 405 2822 24620
intro 24621
dne 24622
mp 403 24617 24623
intro 24624
mp 405 2822 18221
intro 24626
dne 24627
mp 361 24625 24628
intro 24629
mp 406 24630 2822
mp 24519 2822 24631
intro 24632
gen 24633
mp 408 2822 24634
intro 24635
dne 24636
intro 24637
gen 24638
mp 24454 24503 24639
gen 24640
mp 411 24437 24641
intro 24642
+ 7901 1
= 24644 69
imp 24645 89
all 24646
imp 24647 89
= 25 7901
imp 24649 89
all 24650
imp 24651 89
= 128 20993
imp 24653 89
all 24654
imp 24655 89
+ 20993 1
= 24657 5
imp 24658 89
all 24659
imp 24660 89
imp 24661 136
imp 24656 24662
spec 19740 20250 19741
spec 24663 59 24664
= 5 20250
imp 2075 136
spec 125 5 2822
spec 24667 20250 24668
= 1 7901
refl 20250
law 24671
subst 24670 20250 5 14448 24672
mp 24666 24669 24673
mp 24652 24665 24674
= 24657 163
imp 24676 89
all 24677
imp 24678 89
imp 361 24679
imp 8412 24680
= 162 1966
imp 24682 89
all 24683
imp 24684 89
imp 123 24685
imp 19783 24686
all 24687
= 8992 163
imp 24689 89
all 24690
imp 24691 89
imp 123 24692
imp 9454 24693
all 24694
all 24695
spec 172 5 2822
spec 24696 5 24697
spec 24688 51 24698
spec 24681 1 24699
mp 8408 24700 8434
mp 361 24701 2822
mp 24648 24675 24702
intro 24703
gen 24704
gen 24705
mp 389 24643 24706
intro 24707
= 1006 462
imp 24709 89
all 24710
imp 24711 89
* 127 64
= 24713 69
spec 24710 64 2822
* 142 7374
= 24716 1
* 370 5
* 1966 17
= 24719 1494
refl 24718
law 24721
subst 24720 370 17 2822 24722
= 1 24719
spec 7434 5 7440
subst 24724 24718 24713 24725 24722
subst 24717 24718 69 24723 24726
mp 24714 24715 24727
intro 24728
mp 24712 2822 24729
intro 24730
gen 24731
mp 373 2822 24732
intro 24733
dne 24734
intro 24735
gen 24736
gen 24737
gen 24738
mp 382 24708 24739
intro 24740
+ 22206 1
= 24742 69
imp 24743 89
all 24744
imp 24745 89
= 328 22206
imp 24747 89
all 24748
imp 24749 89
= 24742 5
imp 24751 89
all 24752
imp 24753 89
imp 24754 361
imp 24750 24755
spec 9411 22206 9412
spec 24756 59 24757
= 51 22206
imp 12221 361
spec 125 51 2822
spec 24760 22206 24761
= 1 22206
refl 22206
law 24764
subst 24763 22206 51 22221 24765
mp 24759 24762 24766
mp 24750 24758 24767
= 24742 163
imp 24769 89
all 24770
imp 24771 89
imp 361 24772
imp 602 24773
= 19794 1966
imp 24775 89
all 24776
imp 24777 89
imp 123 24778
imp 473 24779
all 24780
spec 19809 5 19810
spec 24781 51 24782
spec 24774 1 24783
mp 332 24784 2822
mp 361 24785 2822
mp 24746 24768 24786
intro 24787
intro 24788
gen 24789
gen 24790
mp 369 24741 24791
intro 24792
gen 9781
mp 357 24793 24794
intro 24795
imp 4137 89
spec 224 5 21934
mp 219 24798 11383
spec 24667 1 24668
subst 4137 1 5 2822 4211
mp 119 24800 24801
mp 123 2822 24802
intro 24803
mp 24797 24799 24804
intro 24805
gen 24806
gen 24807
mp 352 24796 24808
intro 24809
+ 22713 1
= 24811 163
imp 24812 89
all 24813
imp 24814 89
= 334 22713
imp 24816 89
all 24817
imp 24818 89
= 1273 17924
imp 24820 89
all 24821
imp 24822 89
+ 17924 1
= 24824 5
imp 24825 89
all 24826
imp 24827 89
= 1273 5
imp 24829 89
all 24830
imp 24831 89
imp 24828 24832
imp 24823 24833
= 14547 17
imp 24835 89
all 24836
imp 24837 89
= 14547 5
imp 24839 89
all 24840
imp 24841 89
imp 123 24842
imp 24838 24843
all 24844
spec 140 22047 2822
spec 24845 9498 24846
spec 24834 70 24847
+ 161 51
+ 24849 1
= 24850 22713
imp 24851 89
all 24852
imp 24853 89
= 334 24849
imp 24855 89
all 24856
imp 24857 89
+ 1271 51
= 1273 24859
imp 24860 89
all 24861
imp 24862 89
+ 24859 1
= 24864 5
imp 24865 89
all 24866
imp 24867 89
imp 24868 24832
imp 24863 24869
+ 163 51
spec 24845 24871 24846
spec 24870 9498 24872
= 22047 24871
= 333 1
imp 24875 24832
spec 125 22047 2822
spec 24876 24871 24877
= 1 24849
= 24849 1
spec 22902 51 22903
= 24849 16200
refl 24871
law 24883
subst 24882 163 2586 13957 24884
subst 24880 22253 22067 24881 24885
subst 24879 24871 22067 24886 24884
s 2586
+ 2183 51
= 1 24889
= 24889 1
+ 2183 0
s 24892
= 24893 208
add0 2586
law 24895
refl 22259
law 24897
subst 24894 22258 2586 24896 24898
addS 2586 0
law 24900
subst 24891 22259 24888 24899 24901
refl 22253
law 24903
subst 24890 22253 24888 24902 24904
= 333 208
refl 22047
law 24907
subst 24906 163 2586 13957 24908
subst 24875 24888 22253 24905 24909
subst 24875 22253 22067 24881 24910
subst 24875 22067 24871 24887 24911
mp 24874 24878 24912
mp 24858 24873 24913
+ 161 17
+ 24915 1
= 24916 22713
imp 24917 89
all 24918
imp 24919 89
= 24850 24915
imp 24921 89
all 24922
imp 24923 89
+ 1271 127
= 24864 24925
imp 24926 89
all 24927
imp 24928 89
+ 24925 1
= 24930 5
imp 24931 89
all 24932
imp 24933 89
imp 24934 24868
imp 24929 24935
+ 4937 51
+ 24937 1
= 24938 17
imp 24939 89
all 24940
imp 24941 89
= 24938 5
imp 24943 89
all 24944
imp 24945 89
imp 123 24946
imp 24942 24947
all 24948
+ 163 5
spec 140 24871 2822
spec 24949 24950 24951
spec 24936 9498 24952
= 162 161
imp 24954 89
all 24955
imp 24956 89
+ 1271 1
= 24958 1271
imp 24959 89
all 24960
imp 24961 89
+ 1271 5
= 24864 24963
imp 24964 89
all 24965
imp 24966 89
imp 361 24967
imp 24962 24968
+ 4937 1
= 24970 4937
imp 24971 89
all 24972
imp 24973 89
+ 4937 17
+ 24975 1
+ 4937 5
= 24976 24977
imp 24978 89
all 24979
imp 24980 89
imp 123 24981
imp 24974 24982
all 24983
+ 4954 1
= 24985 127
imp 24986 89
all 24987
imp 24988 89
+ 4954 17
+ 24990 1
= 24991 150
imp 24992 89
all 24993
imp 24994 89
imp 123 24995
imp 24989 24996
all 24997
all 24998
spec 159 163 2822
spec 24999 163 25000
spec 24984 51 25001
spec 24969 5 25002
spec 107 163 2822
mp 24957 25003 25004
mp 332 25005 2822
mp 24924 24953 25006
= 24950 9498
= 24915 1
imp 25009 24934
spec 125 24950 2822
spec 25010 9498 25011
= 1 22713
subst 25013 9498 23026 23176 23174
+ 2586 5
spec 22902 5 22903
= 24915 42
refl 24950
law 25018
subst 25017 163 2586 13957 25019
subst 25009 25015 23026 25016 25020
subst 25009 23026 9498 25014 25021
mp 25008 25012 25022
mp 24920 25007 25023
mp 24854 24914 25024
mp 24819 24848 25025
= 2674 142
imp 25027 89
all 25028
imp 25029 89
= 24824 1966
imp 25031 89
all 25032
imp 25033 89
imp 136 25034
imp 25030 25035
= 3468 285
imp 25037 89
all 25038
imp 25039 89
= 19470 1934
imp 25041 89
all 25042
imp 25043 89
imp 123 25044
imp 25040 25045
all 25046
= 19542 163
imp 25048 89
all 25049
imp 25050 89
imp 123 25051
imp 13589 25052
all 25053
all 25054
spec 172 412 2822
spec 25055 17 25056
spec 25047 5 25057
spec 25036 1 25058
mp 327 25059 2822
mp 123 25060 2822
mp 24815 25026 25061
intro 25062
intro 25063
intro 25064
gen 25065
gen 25066
gen 25067
gen 25068
mp 345 24810 25069
intro 25070
= 51 258
imp 25072 89
all 25073
imp 25074 89
imp 25075 89
imp 256 25076
imp 25077 89
= 51 277
imp 25079 89
all 25080
imp 25081 89
imp 25082 89
imp 275 25083
imp 25084 89
s 7418
+ 25086 1
= 25087 291
imp 25088 89
all 25089
imp 25090 89
+ 296 7418
= 51 25092
imp 25093 89
all 25094
imp 25095 89
imp 25096 89
imp 25091 25097
imp 25098 89
imp 25085 25099
imp 269 25100
all 25101
all 25102
imp 25078 89
imp 25103 25104
imp 25105 89
imp 25106 89
imp 25078 25107
imp 25108 89
imp 25109 89
all 25110
imp 25111 89
spec 318 51 2822
s 22206
= 250 25114
imp 25115 89
all 25116
imp 25117 89
* 1 25114
+ 25119 51
= 51 25120
imp 25121 89
all 25122
imp 25123 89
imp 25124 89
imp 25118 25125
imp 25126 89
* 183 51
s 25128
= 7 25129
imp 25130 89
all 25131
imp 25132 89
* 1 25129
+ 25134 5
= 51 25135
imp 25136 89
all 25137
imp 25138 89
imp 25139 89
imp 25133 25140
imp 25141 89
+ 24888 1
* 289 51
s 25144
= 25143 25145
imp 25146 89
all 25147
imp 25148 89
* 1 25145
+ 25150 2586
= 51 25151
imp 25152 89
all 25153
imp 25154 89
imp 25155 89
imp 25149 25156
imp 25157 89
imp 25142 25158
imp 269 25159
all 25160
all 25161
imp 25127 89
imp 25162 25163
imp 25164 89
imp 25165 89
imp 25127 25166
imp 25167 89
spec 25110 51 2822
+ 249 0
= 25170 25114
spec 25116 0 2822
= 25170 1
+ 51 51
= 1 25114
= 25114 1
= 1 25174
= 25174 1
+ 51 0
s 25179
= 25180 208
add0 51
law 25182
refl 25180
law 25184
subst 25181 25179 51 25183 25185
addS 51 0
law 25187
subst 25178 25180 249 25186 25188
refl 25174
law 25190
subst 25177 25174 249 25189 25191
= 25114 208
refl 25114
law 25194
subst 25193 22206 51 22221 25195
subst 25176 249 25174 25192 25196
subst 25175 25114 25174 25197 25195
+ 25174 0
add0 25174
law 25200
= 25170 16206
refl 25170
law 25203
subst 25202 249 25174 25192 25204
subst 25173 25199 25174 25201 25205
subst 25173 25174 25114 25198 25206
mp 25171 25172 25207
intro 25208
mp 25118 2822 25209
* 0 25114
+ 25211 51
= 51 25212
spec 25122 0 2822
= 1 25212
= 25212 1
+ 0 51
spec 3 51 2822
= 25212 16200
= 25211 1
* 0 25174
spec 49 25174 2822
= 25211 48
refl 25211
law 25224
subst 25223 25114 25174 25197 25225
subst 25220 25221 0 25222 25226
refl 25212
law 25228
subst 25219 25211 0 25227 25229
subst 25216 25217 51 25218 25230
subst 25215 25212 51 25231 25229
mp 25213 25214 25232
intro 25233
mp 25124 25210 25234
intro 25235
mp 25127 2822 25236
mp 25162 2822 18311
mp 25127 25238 25236
intro 25239
mp 25165 25237 25240
intro 25241
mp 25168 25169 25242
intro 25243
mp 25112 25113 25244
intro 25245
gen 25246
mp 321 25071 25247
intro 25248
+ 5438 1
= 25250 16203
imp 25251 89
all 25252
imp 25253 89
= 11142 18
imp 25255 89
all 25256
imp 25257 89
imp 25258 1445
all 25259
spec 181 5 2822
spec 25260 1 25261
spec 179 51 25262
= 184 16203
imp 25264 89
all 25265
imp 25266 89
= 25250 183
imp 25268 89
all 25269
imp 25270 89
+ 5443 1
= 25272 412
imp 25273 89
all 25274
imp 25275 89
= 25272 5
imp 25277 89
all 25278
imp 25279 89
imp 8543 25280
imp 25276 25281
+ 4614 1
= 25283 17
imp 25284 89
all 25285
imp 25286 89
= 25283 5
imp 25288 89
all 25289
imp 25290 89
imp 123 25291
imp 25287 25292
all 25293
spec 140 16203 2822
spec 25294 6 25295
spec 25282 16200 25296
= 16203 6
imp 22638 25280
spec 125 16203 2822
spec 25299 6 25300
subst 24386 6 4601 22649 24388
subst 22638 4601 6 25302 22636
mp 25298 25301 25303
mp 25271 25297 25304
= 7 16203
imp 25306 89
all 25307
imp 25308 89
imp 201 8543
imp 9471 25310
spec 15368 208 15369
spec 25311 16200 25312
mp 188 25313 2822
= 208 16200
spec 16195 16200 16196
subst 16204 16200 328 16202 16219
subst 16194 328 16200 25317 16228
mp 25315 25316 25318
mp 25309 25314 25319
mp 25267 25305 25320
mp 25254 25263 25321
intro 25322
gen 25323
gen 25324
mp 248 25249 25325
intro 25326
imp 132 89
= 236 235
= 235 13928
imp 25330 8592
imp 22610 25331
= 13928 236
imp 25333 1680
imp 1445 25334
all 25335
spec 241 5 2822
spec 25336 17 25337
spec 25332 1 25338
imp 24511 477
spec 221 17 2822
spec 25340 5 25341
mp 25328 25342 2822
mp 488 25339 25343
* 127 6
= 1 25345
refl 235
law 25347
subst 25346 235 236 2822 25348
mp 25329 25344 25349
subst 1037 5 17 25350 5160
mp 37 2822 25351
intro 25352
= 13928 235
imp 25354 15063
imp 147 25355
* 142 208
= 25357 236
imp 25358 9210
imp 11161 25359
all 25360
spec 241 17 2822
spec 25361 5 25362
spec 25356 1 25363
mp 132 25364 2822
mp 237 25365 2822
mp 37 2822 25366
intro 25367
mp 25328 25353 25368
intro 25369
dne 25370
intro 25371
gen 25372
gen 25373
gen 25374
mp 245 25327 25375
intro 25376
= 23816 0
= 142 143
= 1 4621
refl 5448
law 25381
subst 25380 5448 127 8939 25382
subst 25379 0 1 9753 25383
subst 11253 128 17 2822 25384
intro 25385
= 24382 0
= 20830 0
imp 25388 206
spec 233 64 2822
spec 25389 1 25390
+ 7374 5
= 25392 1
= 1 24520
mulS 1 5
law 25395
refl 23816
law 25397
subst 25394 23816 24382 25396 25398
subst 25393 23816 0 2822 25399
mp 25387 25391 25400
mp 206 25386 25401
intro 25402
+ 25345 23816
+ 25345 0
= 25404 25405
+ 1 24520
= 25407 16206
= 24520 0
imp 25408 25409
+ 1 24525
= 25411 13
= 24525 5
imp 25412 25413
all 25414
spec 46 23816 2822
spec 25415 0 25416
spec 25410 25345 25417
* 142 183
+ 25419 24520
= 25420 1
* 128 6
* 11007 183
= 25423 1
* 17 6
* 127 183
= 25426 1
+ 25419 0
= 1 25428
add0 25345
law 25430
refl 25405
law 25432
subst 25429 25405 25345 25431 25433
= 1 25419
refl 25345
law 25436
subst 25435 25345 25425 2822 25437
subst 25427 25345 25405 25434 25438
* 1 183
= 25423 25440
refl 25422
law 25442
subst 25441 128 17 2822 25443
subst 25424 25425 25405 25439 25444
+ 2586 127
+ 64 25446
+ 1 25447
= 1 25423
* 5439 4601
+ 5 142
* 25451 5431
= 25452 1
+ 1 64
+ 25454 25446
+ 22879 1
+ 5 20830
= 25456 25457
spec 22 64 20201
spec 25458 25446 25459
* 1 4601
* 127 4601
+ 25461 25462
* 5 5431
* 142 5431
+ 25464 25465
= 25466 1
+ 25454 25462
+ 22879 25465
= 25469 25456
= 25465 1
+ 127 2586
spec 10263 2586 10264
+ 20993 163
+ 7933 161
= 25475 1
+ 127 163
+ 142 161
= 25478 143
refl 25477
law 25480
subst 25479 163 2586 13957 25481
= 25475 23164
spec 53 127 2822
refl 25474
law 25485
subst 25483 20993 127 25484 25486
subst 25476 25477 25472 25482 25487
* 142 328
+ 7933 1006
= 25489 25490
spec 22949 51 22950
spec 25491 5 25492
subst 25471 25474 25472 25488 25493
subst 25471 25472 25446 25473 25494
refl 25468
law 25496
subst 25470 25462 25446 25495 25497
+ 1 25465
= 25466 25499
= 25464 1
+ 52 64
+ 20250 7374
+ 1 7374
= 25503 25504
refl 25502
law 25506
subst 25505 52 1 12213 25507
spec 20316 5 20317
subst 25501 25502 25454 25508 25509
refl 25463
law 25511
subst 25500 25461 25454 25510 25512
subst 25467 25468 25455 25498 25513
* 25451 1
+ 59 1006
= 25515 25516
spec 79 127 20327
spec 25517 4601 25518
subst 25453 25463 25455 25514 25519
subst 25453 25455 25448 25460 25520
* 5439 6
* 25451 183
= 25523 25515
refl 25522
law 25525
subst 25524 6 4601 22649 25526
spec 10263 1 10264
subst 25441 128 5439 25528 25443
subst 25424 25522 25450 25527 25529
subst 25424 25450 25448 25521 25530
subst 25449 25422 25448 25531 25443
+ 25446 25454
+ 2183 142
+ 25534 22879
= 25535 1
+ 64 127
+ 1 25537
+ 2586 25538
+ 7374 142
+ 5 25540
+ 2183 25541
= 25542 1
+ 2586 25537
+ 1 25544
+ 2183 25540
+ 5 25546
= 25547 8
+ 2183 20830
+ 7374 22087
= 25549 25550
spec 23056 64 23057
spec 25551 127 25552
refl 25545
law 25554
subst 25548 25544 25447 25553 25555
spec 23056 1 23057
spec 22089 25537 25557
subst 25543 25545 25448 25556 25558
+ 127 25454
+ 2586 25560
+ 142 22879
+ 2183 25562
= 25563 22087
= 25562 1
+ 127 64
+ 1 25566
+ 142 7374
+ 5 25568
= 25569 8
spec 10263 64 10264
refl 25567
law 25572
subst 25570 25566 25537 25571 25573
spec 14713 64 20604
subst 25565 25567 25538 25574 25575
refl 25561
law 25577
subst 25564 25560 25538 25576 25578
+ 25534 1
+ 2183 143
= 25580 25581
+ 901 5
+ 25583 1
= 25584 23052
all 25585
spec 23 2586 2822
spec 25586 127 25587
spec 25582 25454 25588
subst 25536 25561 25539 25579 25589
subst 25536 25539 25448 25559 25590
+ 25446 23816
+ 25534 24520
= 25593 25580
= 24520 1
= 24520 59
subst 25596 6 4601 22649 25398
subst 25595 25461 25454 25510 25597
refl 25592
law 25599
subst 25594 23816 25454 25598 25600
= 25420 25407
= 25419 1
= 25419 1006
subst 25604 6 4601 22649 25437
subst 25603 25462 25446 25495 25605
refl 25404
law 25607
subst 25602 25345 25446 25606 25608
subst 25421 25592 25533 25601 25609
subst 25421 25533 25448 25591 25610
subst 25421 25448 25422 25532 25611
subst 25421 25422 25405 25445 25612
mp 25406 25418 25613
mp 25378 25403 25614
mp 15063 2822 25615
intro 25616
gen 25617
mp 131 2822 25618
intro 25619
dne 25620
intro 25621
intro 25622
gen 25623
gen 25624
gen 25625
mp 242 25377 25626
intro 25627
+ 5 208
= 25629 0
= 208 0
imp 25630 25631
imp 232 25632
all 25633
= 16206 0
imp 25635 1543
ind 232
mp 25636 25637 9749
= 9 0
nz 8
law 25640
s 18
= 25642 1
+ 17 6
= 1 25644
addS 5 1
law 25646
refl 25629
law 25648
subst 25645 25629 9 25647 25649
subst 25643 25629 0 2822 25650
mp 25639 25641 25651
intro 25652
dne 25653
intro 25654
intro 25655
gen 25656
mp 25634 25638 25657
gen 25658
mp 234 25628 25659
intro 25660
spec 15368 1 15369
spec 8545 5 25662
spec 17239 1 17240
mp 123 25664 2822
mp 202 25665 2822
mp 201 25663 25666
mp 219 25667 2822
mp 18292 18293 25668
intro 25669
dne 25670
intro 25671
intro 25672
gen 25673
gen 25674
mp 230 25661 25675
intro 25676
mp 207 24131 2822
spec 325 1 2822
+ 322 5
= 25680 1
= 1 148
refl 150
law 25683
subst 25682 150 17 2822 25684
subst 1849 17 150 25685 3224
= 25680 143
+ 51 5439
+ 127 208
+ 142 6
= 1 25690
= 25690 1
+ 142 4601
= 25693 1
+ 51 11007
= 25695 328
refl 14709
law 25697
subst 25696 128 5439 25528 25698
+ 142 328
+ 51 143
= 25700 25701
spec 20596 51 20597
spec 25702 1 25703
subst 25694 14709 25688 25699 25704
= 25690 143
refl 25689
law 25707
subst 25706 208 328 16228 25708
subst 25692 14708 25688 25705 25709
subst 25691 25689 25688 25710 25708
+ 14681 1
+ 4577 5
= 25713 1
+ 4577 1
= 25715 25701
spec 22102 127 22103
spec 25716 1 25717
subst 25714 14709 25688 25699 25718
= 25680 13
refl 769
law 25721
subst 25720 412 14681 21153 25722
subst 25681 25712 25688 25719 25723
subst 25681 25688 25689 25711 25724
subst 25687 208 5 11627 25725
subst 25681 150 17 25686 25726
mp 8536 25679 25727
intro 25728
mp 327 2822 25729
intro 25730
gen 25731
mp 211 25678 25732
intro 25733
dne 25734
mp 8539 2822 25735
intro 25736
= 127 128
subst 25738 0 1 9753 14483
subst 4036 25 5 2822 25739
mp 37 2822 25740
intro 25741
dne 25742
mp 8539 2822 25743
intro 25744
mp 207 25737 25745
intro 25746
dne 25747
mp 8539 2822 25748
intro 25749
gen 25750
mp 122 2822 25751
intro 25752
dne 25753
intro 25754
intro 25755
gen 25756
gen 25757
mp 226 25677 25758
intro 25759
imp 201 89
= 8 183
imp 25762 89
all 25763
imp 25764 89
imp 25761 25765
all 25766
imp 221 25767
all 25768
imp 112 89
imp 25770 1822
all 25771
ind 221
mp 112 2822 9688
intro 25774
dne 25775
intro 25776
gen 25777
mp 25772 25773 25778
spec 190 1 2822
spec 189 17 25780
spec 25340 1 2822
imp 739 9434
spec 190 17 2822
spec 25783 1 25784
mp 136 25785 2822
subst 9406 208 5 11627 25786
mp 8539 2822 25787
intro 25788
mp 401 25782 25789
mp 393 25781 25790
subst 24507 208 5 11627 25791
mp 8443 2822 25792
intro 25793
gen 25794
mp 211 25678 25795
intro 25796
dne 25797
mp 25765 2822 25798
intro 25799
spec 112 6 2822
subst 24441 0 1 9753 25801
mp 25765 2822 25802
intro 25803
mp 207 25800 25804
intro 25805
dne 25806
intro 25807
gen 25808
intro 25809
gen 25810
mp 25769 25779 25811
mp 222 25760 25812
intro 25813
imp 25631 89
= 6 208
imp 25816 89
all 25817
imp 25818 89
imp 25815 25819
imp 213 25820
all 25821
= 0 208
imp 25823 89
all 25824
imp 25825 89
imp 1552 25826
ind 213
dne 13073
intro 25829
mp 25827 25828 25830
= 208 208
spec 25817 1 2822
refl 208
law 25834
mp 25832 25833 25835
intro 25836
intro 25837
intro 25838
gen 25839
mp 25822 25831 25840
mp 214 25814 25841
intro 25842
mp 201 25663 2822
spec 124 5 11752
subst 1037 5 1 2822 5160
mp 4137 25845 25846
mp 219 25844 25847
mp 18292 18293 25848
intro 25849
intro 25850
gen 25851
gen 25852
mp 205 25843 25853
intro 25854
nz 1
law 25856
= 25629 10179
+ 1 6
= 25859 16206
= 6 0
imp 25860 25861
+ 1 183
= 25863 13
= 183 5
imp 25864 25865
all 25866
spec 46 208 2822
spec 25867 0 25868
spec 25862 5 25869
= 25644 1
= 1 5446
refl 10179
law 25873
subst 25872 10179 5 10181 25874
subst 22620 5 10179 25875 2822
+ 17 4601
= 25877 1
+ 17 328
= 25879 22629
spec 20440 51 20441
spec 25880 1 25881
subst 25878 21604 22617 22627 25882
= 25644 25
subst 25884 208 328 16228 25649
subst 25871 21603 22617 25883 25885
subst 25871 22617 7 22654 25886
subst 25871 7 10179 25876 25887
mp 25858 25870 25888
mp 25631 25857 25889
mp 89 2822 25890
intro 25891
gen 25892
mp 194 2822 25893
intro 25894
dne 25895
intro 25896
gen 25897
mp 197 25855 25898
intro 25899
spec 9469 1 2822
+ 412 5
= 25902 208
= 1 150
refl 25
law 25905
subst 25904 25 5 2822 25906
subst 1037 5 25 25907 5160
= 25902 1
+ 51 42
s 25
s 150
= 1 25912
= 25912 1
+ 42 51
+ 10633 51
= 25916 1
+ 1 5431
spec 21605 17 21607
+ 1 5438
+ 5 5443
= 25921 8
refl 25920
law 25923
subst 25922 5438 5431 5442 25924
+ 10633 1
= 25926 20438
spec 22 17 20201
spec 25927 51 25928
subst 25917 25920 25918 25925 25929
subst 25917 25918 25910 25919 25930
s 42
= 1 25916
+ 42 0
s 25934
+ 10633 0
s 25936
= 25937 208
add0 42
law 25939
refl 25935
law 25941
subst 25938 25934 42 25940 25942
addS 42 0
law 25944
subst 25917 25935 25932 25943 25945
refl 25915
law 25947
subst 25933 25915 25932 25946 25948
= 25912 208
refl 25911
law 25951
subst 25950 25 42 10668 25952
subst 25914 25932 25915 25949 25953
subst 25914 25915 25910 25931 25954
subst 25913 25911 25910 25955 25952
+ 14681 5
= 25957 1
+ 51 150
= 25959 328
refl 22629
law 25961
subst 25960 25 42 10668 25962
= 25712 14709
spec 22102 17 22103
spec 25964 1 25965
subst 25958 22629 25910 25963 25966
= 25902 13
refl 184
law 25969
subst 25968 183 5431 5462 25970
subst 25909 22628 25910 25967 25971
subst 25909 25910 25911 25956 25972
subst 25903 25 5 25908 25973
mp 185 25901 25974
intro 25975
mp 9471 2822 25976
intro 25977
gen 25978
mp 122 2822 25979
intro 25980
dne 25981
intro 25982
gen 25983
gen 25984
mp 191 25900 25985
intro 25986
spec 145 1 2822
+ 128 5
= 25989 18
= 11142 128
= 11007 127
imp 25991 25992
= 17788 8
= 17787 5
imp 25994 25995
all 25996
spec 40 128 2822
spec 25997 17 25998
spec 25993 5 25999
+ 11007 17
= 26001 1
+ 1 10633
+ 148 5
= 1 26004
= 26004 1
+ 10926 5
= 26007 1
+ 5 5439
spec 32 127 20456
+ 17 11007
= 26011 25
refl 20438
law 26013
subst 26012 128 5439 25528 26014
+ 10926 1
+ 17 143
= 26016 26017
spec 20159 127 20160
spec 26018 1 26019
subst 26008 20438 26009 26015 26020
subst 26008 26009 26003 26010 26021
= 26004 13
refl 174
law 26024
subst 26023 150 10633 10951 26025
subst 26006 25926 26003 26022 26026
subst 26005 174 26003 26027 26025
+ 5439 5
+ 25451 17
= 26030 1
+ 1 150
+ 5 148
= 26033 8
refl 26032
law 26035
subst 26034 150 10633 10951 26036
+ 25451 1
= 26038 14712
spec 22 127 20201
spec 26039 5 26040
subst 26031 26032 26003 26037 26041
= 26001 42
refl 25989
law 26044
subst 26043 128 5439 25528 26045
subst 26002 26029 26003 26042 26046
subst 26002 26003 174 26028 26047
subst 26002 174 18 2822 26048
mp 25990 26000 26049
mp 129 25988 26050
intro 26051
mp 147 2822 26052
intro 26053
gen 26054
mp 177 2822 26055
intro 26056
dne 26057
intro 26058
gen 26059
gen 26060
gen 26061
mp 182 25987 26062
intro 26063
= 24958 161
imp 26065 89
all 26066
imp 26067 89
= 24970 1271
imp 26069 89
all 26070
imp 26071 89
+ 2586 1006
+ 1271 26073
= 26074 161
spec 26070 26073 2822
+ 2183 64
+ 4937 26077
= 26078 1207
= 1 6542
refl 584
law 26081
subst 26080 584 142 2822 26082
subst 2773 142 584 26083 9593
* 6542 5
+ 2183 26085
+ 4937 26086
* 6542 1
= 26087 26088
= 1 11007
refl 128
law 26091
subst 26090 128 17 2822 26092
subst 1849 17 128 26093 3224
= 26087 1
+ 2586 901
+ 9650 26096
+ 64 26097
* 584 128
* 6542 11007
= 1 26100
= 26100 1
+ 5 285
* 26103 5439
+ 17 621
* 26105 25451
= 26106 1
+ 64 2586
+ 9650 901
+ 26108 26109
+ 7374 2183
+ 1137 5768
+ 26111 26112
= 26113 1
+ 2586 26109
+ 64 26115
+ 2183 26112
+ 7374 26117
= 26118 20830
+ 2183 20130
+ 1137 22087
= 26120 26121
spec 23056 9650 23057
spec 26122 901 26123
refl 26116
law 26125
subst 26119 26115 26097 26124 26126
+ 26111 1
= 26128 25550
spec 20940 2586 20941
spec 26129 26109 26130
subst 26114 26116 26098 26127 26131
* 5 5439
* 285 5439
+ 26133 26134
* 17 25451
* 621 25451
+ 26136 26137
= 26138 1
+ 26108 26134
+ 26111 26137
= 26141 26128
= 26137 1
+ 1399 1271
+ 8208 4937
= 26145 1
+ 9650 1271
+ 1137 4937
= 26148 20130
spec 20665 127 20666
refl 26147
law 26151
subst 26149 1271 901 26150 26152
+ 1 4937
= 26145 26154
refl 26144
law 26156
subst 26155 1399 9650 20667 26157
subst 26146 26147 26109 26153 26158
* 621 8
+ 8208 1624
= 26160 26161
spec 11434 1 11435
spec 26162 127 26163
subst 26143 26144 26109 26159 26164
refl 26140
law 26166
subst 26142 26134 26109 26165 26167
+ 1 26137
= 26138 26169
= 26136 1
+ 59 2586
+ 69 2183
= 26173 22901
refl 26172
law 26175
subst 26174 59 64 7387 26176
spec 20266 1 20267
spec 72 127 26178
subst 26171 26172 26108 26177 26179
refl 26135
law 26181
subst 26170 26133 26108 26180 26182
subst 26139 26140 26110 26168 26183
* 26105 1
+ 70 1624
= 26185 26186
* 150 1
+ 370 59
= 26188 26189
all 26190
spec 80 5 2822
spec 26191 285 26192
spec 26187 5439 26193
subst 26107 26135 26110 26184 26194
subst 26107 26110 26098 26132 26195
* 26103 128
* 26105 11007
= 26198 26185
refl 26197
law 26200
subst 26199 128 5439 25528 26201
* 1 11007
= 26100 26203
spec 4584 5 4585
refl 26099
law 26206
subst 26204 584 26103 26205 26207
subst 26102 26197 26104 26202 26208
subst 26102 26104 26098 26196 26209
subst 26101 26099 26098 26210 26207
+ 9650 2586
+ 64 26212
+ 901 26213
+ 1137 2183
+ 7374 26215
+ 5768 26216
= 26217 1
+ 901 26212
+ 64 26219
+ 5768 26215
+ 7374 26221
= 26222 20830
= 26221 1
+ 901 2586
+ 9650 26225
+ 5768 2183
+ 1137 26227
= 26228 20130
+ 5768 1
+ 1 5768
= 26230 26231
spec 15 901 2822
spec 26232 2586 26233
refl 26226
law 26235
subst 26229 26225 26096 26234 26236
+ 5768 20130
+ 1137 26230
= 26238 26239
+ 8159 8
+ 8159 1
+ 5 26242
= 26241 26243
all 26244
spec 34 901 2822
spec 26245 9650 26246
spec 26240 2586 26247
subst 26224 26226 26097 26237 26248
refl 26220
law 26250
subst 26223 26219 26097 26249 26251
+ 5768 20830
+ 7374 26230
= 26253 26254
spec 26245 64 26246
spec 26255 26212 26256
subst 26218 26220 26098 26252 26257
* 584 1
+ 2586 26259
+ 901 26260
+ 5768 26086
= 26262 26230
= 26086 1
+ 64 9650
+ 2586 26265
+ 7374 1137
+ 2183 26267
= 26268 1
+ 2586 9650
+ 64 26270
+ 2183 1137
+ 7374 26272
= 26273 20830
spec 22902 9650 22903
refl 26271
law 26276
subst 26274 26270 26212 26275 26277
spec 25551 9650 25552
subst 26269 26271 26213 26278 26279
= 26086 22087
= 26085 1
* 26103 1
* 26105 5
= 26284 1
+ 59 1399
+ 69 8208
= 26287 1
+ 64 1399
+ 7374 8208
= 26290 20830
refl 26289
law 26292
subst 26291 1399 9650 20667 26293
= 26287 11403
refl 26286
law 26296
subst 26295 59 64 7387 26297
subst 26288 26289 26265 26294 26298
spec 26187 1 26193
subst 26285 26286 26265 26299 26300
= 26085 64
refl 26259
law 26303
subst 26302 584 26103 26205 26304
subst 26282 26283 26265 26301 26305
refl 26260
law 26307
subst 26281 26259 26265 26306 26308
subst 26264 26266 26213 26280 26309
refl 26261
law 26311
subst 26263 26260 26213 26310 26312
+ 1 26086
= 26087 26314
+ 1271 26260
refl 26316
law 26317
subst 26315 1271 901 26150 26318
subst 26095 26261 26214 26313 26319
subst 26095 26214 26098 26258 26320
subst 26095 26098 26099 26211 26321
subst 26089 128 17 26094 26322
subst 26079 584 142 26084 26323
mp 26075 26076 26324
intro 26325
mp 26072 2822 26326
intro 26327
gen 26328
mp 131 2822 26329
intro 26330
dne 26331
mp 26068 2822 26332
intro 26333
gen 26334
mp 146 2822 26335
intro 26336
dne 26337
intro 26338
intro 26339
gen 26340
gen 26341
gen 26342
gen 26343
mp 173 26064 26344
intro 26345
+ 14673 1
= 26347 148
imp 26348 89
all 26349
imp 26350 89
+ 1274 1
= 26352 14673
imp 26353 89
all 26354
imp 26355 89
+ 14673 8
= 26357 148
spec 26354 8 2822
+ 1274 18
= 26360 5439
+ 6542 1
= 26360 26362
= 26360 1
+ 5 14704
+ 1 26365
+ 584 128
+ 6542 11007
= 1 26368
= 26368 1
+ 26103 5439
+ 26105 25451
= 26372 1
+ 1 14704
+ 5 26374
spec 32 14704 20456
+ 285 5439
+ 5 26377
+ 621 25451
+ 17 26379
= 26380 25
= 26379 1
+ 1 14673
+ 5 1274
= 26384 8
spec 4584 127 4585
refl 26383
law 26387
subst 26385 14673 14704 26386 26388
+ 628 8
+ 5 2282
= 26390 26391
all 26392
spec 34 285 2822
spec 26393 1 26394
spec 10624 127 26395
subst 26382 26383 26374 26389 26396
refl 26378
law 26398
subst 26381 26377 26374 26397 26399
+ 26105 1
+ 17 1573
= 26401 26402
spec 20159 285 20160
spec 26403 5439 26404
subst 26373 26378 26375 26400 26405
subst 26373 26375 26366 26376 26406
+ 26103 128
+ 26105 11007
= 26409 26401
refl 26408
law 26411
subst 26410 128 5439 25528 26412
+ 1 11007
= 26368 26414
refl 26367
law 26416
subst 26415 584 26103 26205 26417
subst 26370 26408 26371 26413 26418
subst 26370 26371 26366 26407 26419
subst 26369 26367 26366 26420 26417
+ 14704 13
+ 142 621
+ 26423 11079
= 26424 1
+ 1 26103
+ 127 26426
+ 5 26105
+ 142 26428
= 26429 1
+ 127 26103
+ 1 26431
+ 142 26105
+ 5 26433
= 26434 8
+ 142 25
= 26436 26017
spec 20596 5 20597
spec 26437 285 26438
refl 26432
law 26440
subst 26435 26431 26365 26439 26441
spec 14713 26103 20604
subst 26430 26432 26366 26442 26443
+ 285 13
+ 127 26445
+ 621 11079
+ 142 26447
= 26448 143
= 26447 1
+ 1 584
+ 5 6542
= 26452 8
refl 26451
law 26454
subst 26453 584 26103 26205 26455
spec 10624 5 26395
subst 26450 26451 26426 26456 26457
refl 26446
law 26459
subst 26449 26445 26426 26458 26460
+ 26423 1
+ 142 1573
= 26462 26463
= 11153 20593
all 26465
spec 23 127 2822
spec 26466 285 26467
spec 26464 13 26468
subst 26425 26446 26427 26461 26469
subst 26425 26427 26366 26444 26470
+ 14704 8
+ 26423 18
= 26473 26462
refl 26472
law 26475
subst 26474 8 13 11105 26476
+ 1 18
= 26360 26478
refl 26357
law 26480
subst 26479 14673 14704 26386 26481
subst 26364 26472 26422 26477 26482
subst 26364 26422 26366 26471 26483
subst 26364 26366 26367 26421 26484
subst 26363 128 17 26094 26485
subst 26361 584 142 26084 26486
mp 26358 26359 26487
intro 26488
mp 26356 2822 26489
intro 26490
gen 26491
mp 131 2822 26492
intro 26493
dne 26494
mp 26351 2822 26495
intro 26496
gen 26497
mp 146 2822 26498
intro 26499
dne 26500
intro 26501
intro 26502
gen 26503
gen 26504
gen 26505
gen 26506
mp 160 26346 26507
intro 26508
= 14711 17
spec 9452 8 2822
+ 285 18
= 26512 1
= 26512 13
= 1 17787
subst 26515 11007 127 2822 17905
subst 2751 127 11007 26516 5424
+ 1 25451
+ 17787 5
= 1 26519
= 26519 1
+ 18069 5
= 26522 1
+ 5 9580
spec 32 142 20456
+ 17 584
= 26526 25
spec 4615 1 4616
refl 14712
law 26529
subst 26527 143 9580 26528 26530
+ 18069 1
+ 17 1460
= 26532 26533
spec 20159 142 20160
spec 26534 1 26535
subst 26523 14712 26524 26531 26536
subst 26523 26524 26518 26525 26537
= 26519 13
spec 4615 5 4616
refl 11142
law 26541
subst 26539 11007 25451 26540 26542
subst 26521 26038 26518 26538 26543
subst 26520 11142 26518 26544 26542
+ 142 13
+ 285 11079
= 26547 1
+ 5 17787
= 26549 8
refl 26414
law 26551
subst 26550 11007 25451 26540 26552
spec 10625 1 10626
spec 20595 5 26554
subst 26548 26414 26518 26553 26555
= 26512 1460
refl 14711
law 26558
subst 26557 8 13 11105 26559
subst 26513 26546 26518 26556 26560
subst 26513 26518 11142 26545 26561
subst 26514 11007 127 26517 26562
subst 26513 128 17 26094 26563
mp 26510 26511 26564
intro 26565
mp 9454 2822 26566
intro 26567
gen 26568
mp 131 2822 26569
intro 26570
dne 26571
mp 1445 2822 26572
intro 26573
gen 26574
mp 131 2822 26575
intro 26576
dne 26577
intro 26578
intro 26579
gen 26580
gen 26581
gen 26582
mp 141 26509 26583
intro 26584
= 10179 1
spec 121 0 2822
= 5446 1
subst 26588 5 1 2822 10181
mp 26586 26587 26589
intro 26590
intro 26591
gen 26592
gen 26593
mp 126 26585 26594
intro 26595
= 16200 208
spec 115 51 2822
= 1 6
subst 26599 208 328 16228 25835
subst 16205 328 208 26600 16202
mp 26597 26598 26601
intro 26602
gen 26603
mp 118 26596 26604
intro 26605
spec 110 1 2822
mp 3 26607 9138
intro 26608
gen 26609
mp 113 26606 26610
intro 26611
= 16206 1
spec 105 0 2822
mp 26613 26614 16211
intro 26615
gen 26616
mp 108 26612 26617
intro 26618
= 5435 0
spec 100 0 2822
mp 26620 26621 5674
intro 26622
gen 26623
mp 103 26619 26624
intro 26625
spec 95 1 2822
mp 56 26627 16144
intro 26628
gen 26629
mp 98 26626 26630
intro 26631
spec 90 51 2822
mp 53 26633 12213
intro 26634
gen 26635
mp 93 26632 26636
intro 26637
* 69 208
* 17 236
= 26639 26640
imp 84 26641
all 26642
* 59 0
* 5 5435
= 26644 26645
ind 84
* 69 0
= 26648 1
= 8927 70
= 1 2600
refl 5435
law 26652
subst 26651 5435 0 5674 26653
refl 2600
law 26655
subst 26650 0 5435 26654 26656
= 1 8927
mul0 5
law 26659
subst 26658 2600 0 26660 26656
subst 5109 2600 26645 26657 26661
mul0 59
law 26663
subst 26649 0 26645 26662 26664
mp 26646 26647 26665
* 462 6
= 26667 1
+ 82 69
* 462 5
+ 26670 462
= 26671 1
+ 83 69
+ 23297 462
= 26674 1
+ 59 5
* 17 26676
+ 69 17
* 127 26678
= 26679 370
= 1 25425
mulS 5 1
law 26682
refl 236
law 26684
subst 26681 236 26676 26683 26685
refl 26677
law 26687
subst 26680 26676 236 26686 26688
= 1 26679
* 127 1835
+ 23297 370
= 26691 26692
spec 21005 59 21006
spec 26693 5 26694
subst 26690 26677 26673 26695 26688
subst 26675 26677 26640 26689 26696
= 26671 22429
refl 26669
law 26699
subst 26698 82 83 2822 26700
subst 26672 26673 26640 26697 26701
mulS 69 1
law 26703
subst 26668 26669 26640 26702 26704
intro 26705
gen 26706
mp 26643 26666 26707
gen 26708
gen 26709
mp 87 26638 26710
intro 26711
* 2381 5
= 26713 1
* 1 18
* 5 2381
= 26716 1
+ 1494 64
+ 2586 7374
= 26719 1
+ 70 64
+ 163 7374
= 26722 8887
spec 66 1 2822
spec 65 5 26724
refl 26721
law 26726
subst 26723 64 59 26725 26727
= 26719 25504
spec 65 17 26724
refl 26718
law 26731
subst 26729 1494 70 26730 26732
subst 26720 26721 77 26728 26733
* 5 128
+ 2586 59
= 26735 26736
spec 73 17 20302
spec 26737 5 26738
subst 26717 26718 77 26734 26739
* 2381 1
* 1 2381
= 26741 26742
spec 66 18 2822
spec 26743 1 26744
subst 26714 26715 77 26740 26745
gen 26746
gen 26747
gen 26748
mp 81 26712 26749
intro 26750
* 17 25629
+ 69 235
= 26752 26753
imp 72 26754
all 26755
* 5 16206
+ 59 2600
= 26757 26758
ind 72
* 17 10179
= 26761 1
= 69 1
+ 59 0
+ 69 0
= 26765 1835
refl 26764
law 26767
subst 26766 0 2600 26661 26768
= 1 26765
add0 59
law 26771
subst 26770 26764 59 26772 26768
subst 26763 26764 26758 26769 26773
= 26761 70
refl 26757
law 26776
subst 26775 16206 1 16211 26777
subst 26762 59 26758 26774 26778
mp 26759 26760 26779
* 127 25644
= 26781 1
* 17 9
* 127 25642
= 26784 1
+ 68 17
* 127 18
+ 26787 127
= 26788 1
+ 71 17
+ 462 163
+ 26791 127
= 26792 1
+ 70 17
+ 69 26794
+ 163 127
+ 462 26796
= 26797 2029
mulS 17 1
law 26799
subst 25346 235 26794 26800 25348
refl 26795
law 26802
subst 26798 26794 235 26801 26803
+ 26791 1
+ 462 8887
= 26805 26806
+ 9191 1
+ 2060 8
= 26808 26809
all 26810
spec 23 69 2822
spec 26811 70 26812
spec 26807 17 26813
subst 26793 26795 26753 26804 26814
= 26788 5439
refl 26786
law 26817
subst 26816 68 71 2822 26818
subst 26789 26790 26753 26815 26819
mulS 17 8
law 26821
subst 26785 26786 26753 26820 26822
= 26781 370
refl 26752
law 26825
subst 26824 25629 9 25647 26826
subst 26782 26783 26753 26823 26827
intro 26828
gen 26829
mp 26756 26780 26830
gen 26831
gen 26832
mp 75 26751 26833
intro 26834
= 236 24149
imp 65 26836
all 26837
= 5435 48
ind 65
= 2600 1
subst 12311 48 0 12310 12313
subst 26841 0 48 26842 5674
mp 26839 26840 26843
= 25425 1
= 26678 1
+ 64 5
* 6 17
= 1 26848
spec 62 1 2822
spec 61 5 26850
refl 24149
law 26852
subst 26849 24149 26847 26851 26853
= 26678 42
refl 26676
law 26856
subst 26855 59 64 2822 26857
subst 26846 26847 24149 26854 26858
subst 26845 26676 24149 26859 26683
intro 26860
gen 26861
mp 26838 26844 26862
gen 26863
mp 67 26835 26864
intro 26865
* 6 208
+ 236 208
= 26867 26868
imp 61 26869
all 26870
+ 5435 0
= 24267 26872
ind 61
= 24271 1
+ 2600 0
= 1 26876
add0 5435
law 26878
refl 26872
law 26880
subst 26877 26872 5435 26879 26881
subst 5109 5435 26872 26882 26654
subst 26875 0 26872 26883 24275
mp 26873 26874 26884
* 183 6
= 26886 1
+ 9484 183
= 26888 1
+ 60 6
+ 69 5
+ 26891 183
= 26892 1
+ 60 5
s 26894
+ 26891 17
s 26896
= 26897 1
+ 26676 1
s 26899
+ 26678 5
s 26901
= 26902 1
+ 26676 208
+ 26678 6
= 26905 25859
refl 26904
law 26907
subst 26906 26676 236 26686 26908
= 1 26905
addS 26676 1
law 26911
subst 26910 26904 26900 26912 26908
subst 26903 26904 26868 26909 26913
= 26897 208
+ 26891 1
+ 1835 5
= 26916 26917
+ 554 1
+ 2029 5
= 26919 26920
all 26921
spec 29 59 2822
spec 26922 1 26923
spec 26918 5 26924
refl 26895
law 26926
subst 26915 26894 26899 26925 26927
subst 26898 26900 26868 26914 26928
addS 60 5
law 26930
subst 26893 26895 26868 26929 26931
= 26888 25863
subst 26933 58 60 2822 24395
subst 26889 26890 26868 26932 26934
mulS 6 1
law 26936
subst 26887 24393 26868 26935 26937
intro 26938
gen 26939
mp 26871 26885 26940
gen 26941
mp 63 26866 26942
intro 26943
* 51 208
= 26945 208
imp 56 26946
all 26947
* 51 0
= 26949 0
ind 56
mul0 51
law 26952
mp 26950 26951 26953
* 51 6
= 26955 1
+ 55 51
+ 251 51
= 26958 1
+ 55 0
s 26960
+ 251 0
s 26962
= 26963 1
subst 16221 55 1 2822 16223
= 26963 208
add0 55
law 26967
refl 26961
law 26969
subst 26966 26960 55 26968 26970
subst 26964 16190 208 26965 26971
addS 55 0
law 26973
subst 26959 26961 208 26972 26974
mulS 51 1
law 26976
subst 26956 26957 208 26975 26977
intro 26978
gen 26979
mp 26948 26954 26980
mp 57 26944 26981
intro 26982
= 20250 1
+ 5435 1
+ 2600 5
= 26986 1
= 26986 13
refl 26985
law 26989
subst 26988 5435 0 5674 26990
subst 26987 2 1 9138 26991
mulS 1 0
law 26993
subst 26984 26985 1 26992 26994
gen 26995
mp 54 26983 26996
intro 26997
* 0 208
= 26999 0
imp 49 27000
all 27001
* 0 0
= 27003 0
ind 49
mul0 0
law 27006
mp 27004 27005 27007
* 0 6
= 27009 1
+ 48 0
+ 9141 0
= 27012 1
add0 48
law 27014
subst 27013 48 0 2822 27015
mulS 0 1
law 27017
subst 27010 27011 0 27016 27018
intro 27019
gen 27020
mp 27002 27008 27021
mp 50 26998 27022
intro 27023
= 128 25
imp 27025 15063
= 143 8
imp 27027 9210
all 27028
spec 40 17 2822
spec 27029 5 27030
spec 27026 1 27031
= 150 1
= 10633 1
spec 14 5 16201
subst 27034 13 8 27035 2822
subst 27033 42 8 27036 10668
mp 36 27032 27037
intro 27038
gen 27039
gen 27040
gen 27041
mp 47 27024 27042
intro 27043
+ 17 208
= 27045 25629
imp 27046 37
imp 38 27047
all 27048
= 10179 16206
imp 27050 119
ind 38
subst 26588 16206 1 16211 2822
subst 2075 10179 1 27053 25875
intro 27054
mp 27051 27052 27055
= 25911 9
inj 25 8
law 27058
+ 127 6
= 27060 1
subst 27061 25629 9 25647 2822
= 1 27060
addS 17 1
law 27064
refl 27045
law 27066
subst 27063 27045 25911 27065 27067
subst 25914 27045 9 27062 27068
mp 27057 27059 27069
mp 36 2822 27070
intro 27071
intro 27072
gen 27073
mp 27049 27056 27074
gen 27075
gen 27076
mp 41 27044 27077
intro 27078
+ 127 18
= 27080 1
+ 2381 5
= 27082 1
+ 11079 1
+ 11206 1
= 27085 20857
spec 20159 17 20160
spec 27086 1 27087
= 27082 13
spec 5440 5 5441
refl 19
law 27091
subst 27089 18 11079 27090 27092
subst 27083 27084 31 27088 27093
= 1 27082
+ 2381 1
= 27096 20856
spec 14728 5 14729
spec 27097 1 27098
subst 27095 19 20 27099 27092
subst 27081 19 31 27094 27100
gen 27101
gen 27102
gen 27103
mp 35 27079 27104
intro 27105
+ 17 13
+ 150 17
= 1 27108
spec 14728 1 14729
spec 20158 5 27110
refl 26
law 27112
subst 27109 26 27107 27111 27113
= 27080 128
refl 20
law 27116
subst 27115 8 13 11105 27117
subst 27081 27107 26 27114 27118
subst 27083 20 26 27119 27099
gen 27120
gen 27121
gen 27122
mp 30 27106 27123
intro 27124
+ 18 208
+ 17 25629
= 27126 27127
imp 21 27128
all 27129
+ 8 0
+ 5 16206
= 27131 27132
ind 21
+ 18 0
= 27135 1
= 18 25
= 1 10179
refl 16206
law 27139
subst 27138 16206 1 16211 27140
refl 8
law 27142
subst 27137 1 16206 27141 27143
add0 8
law 27145
subst 27136 8 27132 27144 27146
mp 27133 27134 27147
+ 2381 6
= 27149 1
s 19
s 27082
= 27152 1
s 20
s 27080
= 27155 1
+ 17 9
+ 127 25642
= 27158 128
refl 27157
law 27160
subst 27159 9 25629 25650 27161
= 1 27158
addS 17 8
law 27164
subst 27163 27157 27154 27165 27161
subst 27156 27157 27127 27162 27166
= 27152 208
refl 27151
law 27169
subst 27168 19 20 2822 27170
subst 27153 27154 27127 27167 27171
addS 18 1
law 27173
subst 27150 27151 27127 27172 27174
intro 27175
gen 27176
mp 27130 27148 27177
gen 27178
gen 27179
mp 24 27125 27180
intro 27181
= 25629 22612
imp 14 27183
all 27184
= 16206 2
ind 14
= 1 11143
refl 2
law 27189
subst 27188 2 1 9138 27190
subst 26586 1 2 27191 16211
mp 27186 27187 27192
s 13
= 1 22615
spec 11 1 2822
spec 10 5 27196
subst 27195 22612 27194 27197 22660
= 25642 208
refl 9
law 27200
subst 27199 8 13 2822 27201
subst 25643 27194 22612 27198 27202
subst 25871 9 22612 27203 25647
intro 27204
gen 27205
mp 27185 27193 27206
gen 27207
mp 16 27182 27208
intro 27209
+ 6 208
s 25629
= 27211 27212
imp 10 27213
all 27214
+ 208 0
= 27216 16207
ind 10
+ 6 0
= 27219 1
subst 25816 1 16206 27141 25835
add0 208
law 27222
subst 27220 208 16207 27221 27223
mp 27217 27218 27224
+ 183 6
= 27226 1
s 7
s 22618
= 27229 1
s 9
s 25642
= 27232 208
refl 27231
law 27234
subst 27233 9 25629 25650 27235
= 27229 208
refl 27228
law 27238
subst 27237 7 9 2822 27239
subst 27230 27231 27212 27236 27240
addS 6 1
law 27242
subst 27227 27228 27212 27241 27243
intro 27244
gen 27245
mp 27215 27225 27246
gen 27247
mp 12 27210 27248
intro 27249
+ 0 208
= 27251 208
imp 3 27252
all 27253
+ 0 0
= 27255 0
ind 3
add0 0
law 27258
mp 27256 27257 27259
+ 0 6
= 27261 1
s 2
s 11143
= 27264 208
refl 27263
law 27266
subst 27265 2 1 2822 27267
addS 0 1
law 27269
subst 27262 27263 208 27268 27270
intro 27271
gen 27272
mp 27254 27260 27273
mp 4 27250 27274"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 16
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 8
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 9
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 7
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 16 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 8 result14
    (link Peanis.Theory.pa target part14.rest 9 result15
    (link Peanis.Theory.pa target part15.rest 7 result16
    (link Peanis.Theory.pa target part16.rest 2 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5))))) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (n4 = n5))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))))))) :=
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
