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
* 11 3
v n3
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
* 3 28
+ 33 1
= 5 34
imp 35 7
all 36
imp 37 7
imp 38 7
imp 32 39
imp 40 7
s 5
+ 42 3
v n7
= 43 44
imp 45 7
all 46
imp 47 7
s 11
+ 49 3
* 42 13
s 51
= 50 52
imp 53 7
all 54
imp 55 7
v n4
* 3 52
+ 58 11
= 57 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 56 64
imp 65 7
* 42 11
s 67
+ 68 3
s 42
* 70 13
s 71
= 69 72
imp 73 7
all 74
imp 75 7
* 3 72
+ 77 67
= 57 78
imp 79 7
all 80
imp 81 7
imp 82 7
imp 76 83
imp 84 7
imp 66 85
imp 48 86
all 87
all 88
s 57
+ 90 3
v n5
s 92
* 93 11
s 94
= 91 95
imp 96 7
all 97
imp 98 7
* 3 95
+ 100 57
= 5 101
imp 102 7
all 103
imp 104 7
imp 105 7
imp 99 106
imp 107 7
imp 108 7
imp 89 109
imp 110 7
imp 111 7
imp 41 112
imp 113 7
imp 114 7
all 115
imp 116 7
imp 117 7
all 118
imp 119 7
+ 92 3
= 121 1
imp 122 7
all 123
imp 124 7
= 11 0
imp 125 126
= 5 0
imp 128 126
v n10
* 11 130
s 131
+ 132 3
= 133 72
imp 134 7
all 135
imp 136 7
+ 77 131
= 57 138
imp 139 7
all 140
imp 141 7
imp 142 7
imp 137 143
imp 144 7
imp 66 145
imp 48 146
all 147
all 148
s 13
+ 150 3
= 151 95
imp 152 7
all 153
imp 154 7
+ 100 13
= 5 156
imp 157 7
all 158
imp 159 7
imp 160 7
imp 155 161
imp 162 7
imp 163 7
imp 149 164
imp 165 7
imp 166 7
imp 41 167
imp 168 7
imp 169 7
all 170
imp 171 7
imp 172 7
all 173
imp 174 7
* 3 11
= 176 13
imp 177 7
imp 175 178
imp 179 7
imp 180 7
all 181
imp 182 7
= 4 92
imp 184 7
all 185
imp 186 7
imp 128 7
* 92 3
= 189 11
imp 190 7
all 191
imp 192 7
imp 193 7
imp 188 194
imp 187 195
imp 196 7
imp 183 197
imp 198 7
imp 199 7
imp 129 200
imp 201 7
imp 202 7
imp 127 203
imp 204 7
imp 205 7
all 206
imp 207 7
+ 11 3
= 209 13
imp 210 7
all 211
imp 212 7
imp 208 213
imp 120 214
all 215
all 216
imp 26 217
all 218
all 219"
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
+ 51 1
= 249 5
imp 250 89
all 251
imp 252 89
imp 253 212
all 254
= 249 6
imp 256 89
all 257
imp 258 89
all 259
s 127
= 7 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 5
= 267 17
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
imp 274 89
all 275
imp 276 89
all 277
all 278
= 7 127
imp 280 89
all 281
imp 282 89
+ 69 1
= 284 127
imp 285 89
imp 283 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 291 89
all 292
imp 293 89
imp 253 294
all 295
all 296
= 17 0
= 5 0
imp 298 299
= 249 127
imp 301 89
all 302
imp 303 89
= 7 142
imp 305 89
all 306
imp 307 89
* 127 17
+ 309 1
= 310 142
imp 311 89
imp 308 312
imp 313 89
imp 314 89
all 315
imp 316 89
imp 304 317
imp 318 89
imp 300 319
imp 320 89
imp 288 321
all 322
all 323
all 324
all 325
imp 299 206
= 249 17
imp 328 89
all 329
imp 330 89
imp 331 291
imp 332 89
imp 327 333
imp 334 89
imp 335 89
all 336
imp 337 89
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 184 0
imp 358 89
all 359
imp 360 89
* 183 127
s 362
= 7 363
imp 364 89
all 365
imp 366 89
* 1 363
+ 368 5
= 142 369
imp 370 89
all 371
imp 372 89
imp 373 89
imp 367 374
imp 375 89
* 183 5
s 377
+ 378 1
s 183
* 380 127
s 381
= 379 382
imp 383 89
all 384
imp 385 89
* 1 382
+ 387 377
= 142 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
imp 376 395
imp 361 396
all 397
all 398
imp 357 89
imp 399 400
imp 401 89
imp 402 89
imp 357 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 408 89
all 409
imp 410 89
= 249 69
imp 412 89
all 413
imp 414 89
imp 253 415
imp 331 416
all 417
all 418
* 127 1
= 420 17
imp 421 89
all 422
imp 423 89
= 420 69
imp 425 89
all 426
imp 427 89
imp 424 428
all 429
all 430
all 431
= 25 69
imp 433 89
all 434
imp 435 89
imp 253 436
all 437
all 438
= 8 127
imp 440 89
all 441
imp 442 89
= 59 17
imp 444 89
all 445
imp 446 89
imp 443 447
imp 253 448
all 449
imp 136 89
imp 450 451
imp 452 89
imp 453 89
imp 253 454
imp 455 89
imp 456 89
all 457
imp 458 89
all 459
all 460
* 363 1
+ 462 5
= 463 142
imp 464 89
all 465
imp 466 89
imp 467 89
imp 367 468
imp 469 89
imp 470 376
all 471
all 472
all 473
all 474
imp 376 89
all 476
imp 477 89
all 478
all 479
all 480
* 5 5
* 5 482
s 483
= 58 484
imp 485 89
all 486
imp 487 89
imp 253 488
all 489
* 309 59
* 163 70
= 491 492
all 493
all 494
all 495
all 496
= 249 142
imp 498 89
all 499
imp 500 89
= 8 142
imp 502 89
all 503
imp 504 89
v n5
= 59 506
imp 507 89
all 508
imp 509 89
imp 505 510
imp 253 511
all 512
= 25 127
imp 514 89
all 515
imp 516 89
= 7 17
imp 518 89
all 519
imp 520 89
* 183 506
s 522
* 523 5
* 261 506
s 525
* 526 1
s 527
= 524 528
imp 529 89
all 530
imp 531 89
imp 532 89
all 533
imp 534 89
imp 521 535
imp 517 536
imp 513 537
imp 501 538
all 539
all 540
all 541
all 542
s 70
* 5 544
+ 545 1
* 17 546
s 547
s 69
* 549 544
= 548 550
all 551
all 552
all 553
= 59 127
imp 555 89
all 556
imp 557 89
imp 219 558
imp 253 559
all 560
* 6 142
s 562
* 563 1
* 261 142
s 565
* 566 17
s 567
= 564 568
imp 569 89
all 570
imp 571 89
imp 283 572
all 573
imp 574 89
all 575
imp 576 89
imp 561 577
imp 331 578
all 579
all 580
s 266
+ 309 5
* 582 583
+ 17 584
* 1 583
+ 586 17
* 587 261
+ 588 5
= 585 589
all 590
all 591
all 592
all 593
= 184 566
imp 595 89
all 596
imp 597 89
* 1 566
+ 599 17
= 506 600
imp 601 89
all 602
imp 603 89
imp 604 89
imp 598 605
imp 606 89
* 566 1
= 608 5
imp 609 89
all 610
imp 611 89
+ 506 5
= 613 600
imp 614 89
all 615
imp 616 89
imp 617 89
imp 598 618
imp 619 89
imp 612 620
imp 607 621
all 622
all 623
all 624
all 625
all 626
= 59 142
imp 628 89
all 629
imp 630 89
imp 443 631
imp 253 632
all 633
= 5 600
imp 635 89
all 636
imp 637 89
imp 638 89
imp 598 639
imp 640 89
= 184 506
imp 642 89
all 643
imp 644 89
v n6
* 183 646
s 647
= 7 648
imp 649 89
all 650
imp 651 89
v n7
* 1 648
+ 654 5
= 653 655
imp 656 89
all 657
imp 658 89
imp 659 89
imp 652 660
imp 661 89
= 127 655
imp 663 89
all 664
imp 665 89
imp 666 89
imp 652 667
imp 668 89
imp 662 669
imp 645 670
all 671
all 672
imp 673 89
imp 641 674
imp 675 89
imp 676 89
all 677
imp 678 89
imp 443 679
imp 634 680
imp 304 681
all 682
all 683
all 684
all 685
imp 376 505
all 687
all 688
all 689
all 690
imp 215 521
all 692
all 693
s 142
+ 695 1
s 506
= 696 697
imp 698 89
all 699
imp 700 89
* 695 5
+ 702 127
= 703 506
* 695 1
+ 705 17
= 706 506
imp 707 219
imp 704 708
imp 701 709
all 710
all 711
all 712
all 713
all 714
all 715
= 184 261
imp 717 89
all 718
imp 719 89
+ 266 17
= 721 142
imp 722 89
all 723
imp 724 89
imp 725 89
imp 720 726
imp 727 89
= 267 142
imp 729 89
all 730
imp 731 89
imp 732 89
imp 265 733
imp 734 89
imp 735 119
imp 728 736
all 737
all 738
all 739
all 740
imp 376 470
all 742
all 743
all 744
all 745
= 7 566
imp 747 89
all 748
imp 749 89
+ 599 5
= 506 751
imp 752 89
all 753
imp 754 89
imp 755 89
imp 750 756
imp 757 89
imp 758 119
imp 607 759
all 760
all 761
all 762
all 763
all 764
= 143 5
imp 766 89
all 767
imp 768 89
* 183 142
s 770
= 7 771
imp 772 89
all 773
imp 774 89
* 1 771
+ 776 5
= 127 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 775 782
imp 783 89
imp 662 784
imp 645 785
all 786
all 787
imp 788 89
all 789
imp 790 89
imp 769 791
imp 450 792
imp 253 793
all 794
all 795
all 796
all 797
+ 261 1
s 702
= 799 800
imp 801 89
all 802
imp 803 89
* 1 800
+ 805 127
= 17 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 804 811
imp 812 89
= 184 646
imp 814 89
all 815
imp 816 89
* 183 653
s 818
= 7 819
imp 820 89
all 821
imp 822 89
v n8
* 1 819
+ 825 5
= 824 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 823 831
imp 832 89
imp 833 376
imp 817 834
all 835
all 836
imp 837 89
imp 813 838
imp 839 89
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
all 846
all 847
all 848
all 849
* 183 824
s 851
= 7 852
imp 853 89
all 854
imp 855 89
v n9
* 1 852
+ 858 5
= 857 859
imp 860 89
all 861
imp 862 89
imp 863 89
imp 856 864
imp 865 89
imp 866 662
imp 645 867
all 868
all 869
= 184 127
imp 871 89
all 872
imp 873 89
= 506 777
imp 875 89
all 876
imp 877 89
imp 878 89
imp 775 879
imp 880 89
imp 881 662
imp 874 882
imp 870 883
all 884
all 885
all 886
all 887
all 888
all 889
all 890
imp 817 396
all 892
all 893
imp 813 89
imp 894 895
imp 896 89
imp 897 89
imp 357 898
imp 899 89
imp 900 89
all 901
imp 902 89
imp 903 89
all 904
imp 905 89
s 646
= 184 907
imp 908 89
all 909
imp 910 89
imp 911 396
all 912
all 913
* 695 127
s 915
+ 916 1
s 695
* 918 5
s 919
= 917 920
imp 921 89
all 922
imp 923 89
* 1 920
+ 925 915
= 17 926
imp 927 89
all 928
imp 929 89
imp 930 89
imp 924 931
imp 932 89
imp 933 89
imp 914 934
imp 935 89
imp 936 89
imp 357 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 942 89
all 943
imp 944 89
imp 906 945
all 946
all 947
imp 906 89
all 949
imp 950 89
all 951
* 5 506
s 953
+ 954 1
= 955 382
imp 956 89
all 957
imp 958 89
+ 387 953
= 142 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 376 967
imp 361 968
all 969
all 970
imp 971 400
imp 972 89
imp 973 89
imp 357 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
all 982
= 696 127
imp 984 89
all 985
imp 986 89
s 161
+ 988 1
= 989 163
imp 990 89
all 991
imp 992 89
imp 123 993
imp 331 994
imp 987 995
all 996
all 997
all 998
all 999
* 5 653
s 1001
+ 1002 1
= 1003 382
imp 1004 89
all 1005
imp 1006 89
+ 387 1001
= 142 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1007 1013
imp 1014 89
imp 376 1015
imp 817 1016
all 1017
all 1018
imp 1019 895
imp 1020 89
imp 1021 89
imp 357 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 911 1016
all 1031
all 1032
* 127 506
s 1034
+ 1035 1
= 1036 920
imp 1037 89
all 1038
imp 1039 89
+ 925 1034
= 17 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1040 1046
imp 1047 89
imp 1048 89
imp 1033 1049
imp 1050 89
imp 1051 89
imp 357 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1030 1060
all 1061
all 1062
all 1063
= 143 51
imp 1065 89
all 1066
imp 1067 89
imp 1068 299
= 184 653
imp 1070 89
all 1071
imp 1072 89
* 5 857
s 1074
+ 1075 1
= 1076 382
imp 1077 89
all 1078
imp 1079 89
+ 387 1074
= 142 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
imp 1080 1086
imp 1087 89
imp 376 1088
imp 1073 1089
all 1090
all 1091
* 697 5
s 1093
= 799 1094
imp 1095 89
all 1096
imp 1097 89
* 1 1094
+ 1099 127
= 17 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1098 1105
imp 1106 89
imp 1107 89
imp 1092 1108
imp 1109 89
imp 1110 89
imp 357 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
= 64 127
imp 1120 89
imp 1119 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
= 342 142
imp 1127 89
all 1128
imp 1129 89
imp 298 89
* 142 1
= 1132 5
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1131 1137
imp 1130 1138
imp 1139 89
imp 1126 1140
imp 1141 89
imp 1142 89
imp 300 1143
imp 1144 89
imp 1145 89
imp 1069 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
all 1154
all 1155
= 342 17
imp 1157 89
all 1158
imp 1159 89
= 1 51
imp 1161 89
= 1 17
imp 1162 1163
imp 558 1164
all 1165
imp 1166 89
imp 1160 1167
imp 1168 89
= 128 51
imp 1170 89
all 1171
imp 1172 89
imp 1173 299
= 127 0
imp 1175 299
* 5 824
s 1177
+ 1178 1
= 1179 382
imp 1180 89
all 1181
imp 1182 89
+ 387 1177
= 142 1184
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
imp 1183 1189
imp 1190 89
imp 376 1191
imp 1073 1192
all 1193
all 1194
imp 1195 1108
imp 1196 89
imp 1197 89
imp 357 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
= 64 142
imp 1207 89
imp 1206 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
= 342 127
imp 1214 89
all 1215
imp 1216 89
imp 1175 89
= 420 5
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1218 1223
imp 1217 1224
imp 1225 89
imp 1213 1226
imp 1227 89
imp 1228 89
imp 1176 1229
imp 1230 89
imp 1231 89
imp 1174 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1169 1237
imp 1169 89
imp 1239 206
imp 1240 89
imp 1238 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
all 1246
all 1247
= 184 824
imp 1249 89
all 1250
imp 1251 89
imp 1252 396
all 1253
all 1254
* 907 5
s 1256
= 799 1257
imp 1258 89
all 1259
imp 1260 89
* 1 1257
+ 1262 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1261 1268
imp 1269 89
imp 1270 89
imp 1255 1271
imp 1272 89
imp 1273 89
imp 357 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
= 1 127
imp 1162 1283
imp 631 1284
all 1285
imp 1286 89
imp 1217 1287
imp 1288 89
imp 1068 298
imp 299 298
imp 1252 1089
all 1292
all 1293
imp 1294 1271
imp 1295 89
imp 1296 89
imp 357 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
= 64 17
imp 1306 89
imp 1305 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 299 89
imp 1313 1137
imp 1130 1314
imp 1315 89
imp 1312 1316
imp 1317 89
imp 1318 89
imp 1291 1319
imp 1320 89
imp 1321 89
imp 1290 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1289 1327
imp 1289 89
imp 1329 299
imp 1330 89
imp 1328 1331
imp 1332 89
imp 1333 89
imp 1282 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
all 1342
all 1343
imp 298 1283
+ 420 5
= 1346 142
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 283 1351
imp 1352 89
imp 304 1353
imp 1354 89
imp 1345 1355
imp 1356 89
imp 288 1357
all 1358
all 1359
all 1360
all 1361
imp 299 1163
+ 70 5
= 1364 127
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 521 1369
imp 1370 89
imp 331 1371
imp 1372 89
imp 1363 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
all 1378
all 1379
imp 1030 89
all 1381
imp 1382 89
all 1383
all 1384
= 70 5
imp 1386 89
all 1387
imp 1388 89
imp 1389 1222
imp 424 1390
all 1391
all 1392
all 1393
* 5 646
s 1395
+ 1396 1
= 1397 382
imp 1398 89
all 1399
imp 1400 89
+ 387 1395
= 142 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 376 1409
imp 361 1410
all 1411
all 1412
= 799 344
imp 1414 89
all 1415
imp 1416 89
+ 349 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 357 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 1161
all 1438
all 1439
= 799 920
imp 1441 89
all 1442
imp 1443 89
+ 925 127
= 17 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1444 1450
imp 1451 89
imp 1452 89
imp 1033 1453
imp 1454 89
imp 1455 89
imp 357 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
* 1 127
= 5 1465
imp 1466 89
imp 1206 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1464 1472
all 1473
all 1474
all 1475
= 696 1094
imp 1477 89
all 1478
imp 1479 89
+ 1099 142
= 17 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1480 1486
imp 1487 89
imp 1488 89
imp 1195 1489
imp 1490 89
imp 1491 89
imp 357 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1206 119
imp 1500 1501
all 1502
all 1503
all 1504
all 1505
imp 817 1089
all 1507
all 1508
imp 1509 895
imp 1510 89
imp 1511 89
imp 357 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
+ 824 646
= 184 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 1089
all 1526
all 1527
* 506 127
s 1529
+ 1530 1
+ 646 142
s 1532
* 1533 5
s 1534
= 1531 1535
imp 1536 89
all 1537
imp 1538 89
* 1 1535
+ 1540 1529
= 17 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
imp 1548 89
imp 1528 1549
imp 1550 89
imp 1551 89
imp 357 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1520 1560
all 1561
all 1562
imp 1030 1563
all 1564
all 1565
all 1566
= 696 1257
imp 1568 89
all 1569
imp 1570 89
+ 1262 142
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1571 1577
imp 1578 89
imp 1579 89
imp 1294 1580
imp 1581 89
imp 1582 89
imp 357 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1119 1389
imp 1591 1592
imp 147 1593
all 1594
all 1595
all 1596
all 1597
all 1598
* 309 1
= 1600 163
imp 1601 89
all 1602
imp 1603 89
imp 1604 1389
imp 1131 1605
all 1606
all 1607
all 1608
= 342 506
imp 1610 89
all 1611
imp 1612 89
v n10
* 5 1614
s 1615
+ 1616 1
= 1617 382
imp 1618 89
all 1619
imp 1620 89
+ 387 1615
= 142 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1621 1627
imp 1628 89
imp 376 1629
imp 1073 1630
all 1631
all 1632
imp 1633 1108
imp 1634 89
imp 1635 89
imp 357 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 1120
all 1645
* 506 1
= 1647 5
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
= 184 857
imp 1653 89
all 1654
imp 1655 89
imp 1656 1630
all 1657
all 1658
s 653
* 1660 5
s 1661
= 799 1662
imp 1663 89
all 1664
imp 1665 89
* 1 1662
+ 1667 127
= 17 1668
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1666 1673
imp 1674 89
imp 1675 89
imp 1659 1676
imp 1677 89
imp 1678 89
imp 357 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 631
all 1688
= 143 17
imp 1690 89
all 1691
imp 1692 89
imp 1689 1693
imp 1693 1689
imp 1695 89
imp 1694 1696
imp 1697 89
imp 1652 1698
imp 1646 1699
imp 1131 1700
imp 1613 1701
all 1702
all 1703
all 1704
all 1705
all 1706
+ 506 1
= 1708 51
imp 1709 89
all 1710
imp 1711 89
imp 1712 298
imp 1175 298
imp 1252 1630
all 1715
all 1716
imp 1717 1271
imp 1718 89
imp 1719 89
imp 357 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
* 1 17
= 1729 142
imp 1730 89
imp 1728 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
= 1647 17
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1218 1741
imp 1613 1742
imp 1743 89
imp 1736 1744
imp 1745 89
imp 1746 89
imp 1714 1747
imp 1748 89
imp 1749 89
imp 1713 1750
imp 1751 89
imp 1119 1120
imp 1752 1753
all 1754
all 1755
all 1756
all 1757
all 1758
all 1753
imp 1148 1760
all 1761
all 1762
all 1763
all 1764
imp 1148 1139
all 1766
all 1767
all 1768
all 1769
imp 1119 631
all 1771
imp 1148 1772
all 1773
all 1774
all 1775
all 1776
= 0 0
imp 1778 299
= 64 0
imp 1780 89
imp 1206 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1778 89
imp 1787 1223
imp 1217 1788
imp 1789 89
imp 1786 1790
imp 1791 89
imp 1792 89
imp 1779 1793
imp 1794 89
imp 1795 89
imp 1174 1796
imp 1797 89
imp 1798 299
all 1799
all 1800
all 1801
imp 1148 1069
all 1803
all 1804
all 1805
all 1806
+ 646 1
= 1808 51
imp 1809 89
all 1810
imp 1811 89
imp 1812 1175
= 142 0
imp 1814 1175
v n11
* 5 1816
s 1817
+ 1818 1
= 1819 382
imp 1820 89
all 1821
imp 1822 89
+ 387 1817
= 142 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1823 1829
imp 1830 89
imp 376 1831
imp 1656 1832
all 1833
all 1834
imp 1835 1676
imp 1836 89
imp 1837 89
imp 357 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
= 1465 506
imp 1847 89
imp 1846 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
= 342 646
imp 1854 89
all 1855
imp 1856 89
imp 1814 89
* 646 1
= 1859 127
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1858 1864
imp 1857 1865
imp 1866 89
imp 1853 1867
imp 1868 89
imp 1869 89
imp 1815 1870
imp 1871 89
imp 1872 89
imp 1813 1873
imp 1874 89
imp 1812 299
imp 1814 299
imp 1073 1832
all 1878
all 1879
imp 1880 1108
imp 1881 89
imp 1882 89
imp 357 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
= 64 506
imp 1892 89
imp 1891 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
= 1859 5
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1858 1903
imp 1857 1904
imp 1905 89
imp 1898 1906
imp 1907 89
imp 1908 89
imp 1877 1909
imp 1910 89
imp 1911 89
imp 1876 1912
imp 1913 89
= 127 5
imp 1914 1915
imp 1875 1916
all 1917
all 1918
all 1919
all 1920
all 1921
all 1922
imp 1728 1208
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1218 1652
imp 1613 1929
imp 1930 89
imp 1928 1931
imp 1932 89
imp 1933 89
imp 1714 1934
imp 1935 89
imp 1936 89
imp 1713 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1712 299
imp 1644 1208
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1931
imp 1949 89
imp 1950 89
imp 1176 1951
imp 1952 89
imp 1953 89
imp 1943 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 119
imp 1942 1960
all 1961
all 1962
all 1963
all 1964
imp 1814 298
imp 1305 1893
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1858 1137
imp 1130 1972
imp 1973 89
imp 1971 1974
imp 1975 89
imp 1976 89
imp 1966 1977
imp 1978 89
imp 1979 89
imp 1290 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1289 1985
imp 1986 1331
imp 1987 89
imp 1119 1893
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 1974
imp 1994 89
imp 1995 89
imp 1877 1996
imp 1997 89
imp 1998 89
imp 1069 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 1289 2004
imp 1329 206
imp 2006 89
imp 2005 2007
imp 2008 89
imp 2009 119
imp 1988 2010
all 2011
all 2012
all 2013
all 2014
imp 399 1426
imp 2016 89
imp 2017 89
imp 357 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 1161
all 2027
imp 914 1453
imp 2029 89
imp 2030 89
imp 357 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 1073 396
all 2040
all 2041
imp 2042 1108
imp 2043 89
imp 2044 89
imp 357 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
* 183 1
= 5 2054
imp 2055 89
imp 2053 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2039 2061
all 2062
all 2063
imp 2042 1489
imp 2065 89
imp 2066 89
imp 357 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2053 119
imp 2075 2076
all 2077
all 2078
all 2079
imp 1656 396
all 2081
all 2082
imp 2083 1676
imp 2084 89
imp 2085 89
imp 357 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
= 1 142
imp 1162 2095
imp 510 2096
all 2097
imp 2098 89
imp 1130 2099
imp 2100 89
imp 1712 1175
imp 299 1175
imp 1687 1307
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 1313 1652
imp 1613 2109
imp 2110 89
imp 2108 2111
imp 2112 89
imp 2113 89
imp 2103 2114
imp 2115 89
imp 2116 89
imp 2102 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2101 2122
imp 2101 89
imp 2124 298
imp 2125 89
imp 2123 2126
imp 2127 89
imp 2128 89
imp 2094 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 1728 1307
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 2111
imp 2140 89
imp 2141 89
imp 1291 2142
imp 2143 89
imp 2144 89
imp 1713 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2101 2150
imp 2124 299
imp 2152 89
imp 2151 2153
imp 2154 89
imp 2155 89
imp 2094 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 119
imp 2134 2162
all 2163
all 2164
all 2165
all 2166
imp 1914 89
all 2168
imp 2169 89
imp 2170 1163
all 2171
imp 1148 2172
all 2173
all 2174
all 2175
all 2176
imp 231 89
all 2178
imp 2179 89
imp 2180 206
all 2181
imp 447 447
imp 102 2183
all 2184
imp 2185 89
imp 92 2186
imp 2187 89
imp 2188 89
imp 102 2189
imp 2190 89
all 2191
imp 558 447
imp 631 2193
all 2194
imp 2195 89
imp 447 2196
imp 2197 89
imp 2198 89
imp 558 2199
imp 2200 89
imp 631 447
imp 558 2202
all 2203
imp 2204 89
imp 558 2205
imp 2206 89
imp 2207 89
imp 447 2208
imp 2209 89
imp 2201 2210
all 2211
all 2212
all 2213
= 420 18
imp 2215 89
all 2216
imp 2217 89
imp 2218 1222
imp 424 2219
all 2220
all 2221
all 2222
imp 2218 424
imp 1222 2224
all 2225
all 2226
all 2227
+ 17 163
+ 0 420
= 2229 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 1389
all 2238
all 2239
* 506 5
+ 142 2241
+ 127 1647
= 2242 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
+ 127 2241
+ 17 1647
= 2251 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
= 2242 2252
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2259 2266
imp 2250 2267
all 2268
all 2269
all 2270
all 2271
* 142 5
+ 127 2273
+ 17 1132
= 2274 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
+ 17 2273
+ 127 1132
= 2283 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2282 2291
all 2292
all 2293
all 2294
= 1132 127
imp 2296 89
all 2297
imp 2298 89
imp 2282 2259
imp 2299 2300
all 2301
all 2302
all 2303
all 2304
imp 1389 2237
all 2306
all 2307
imp 510 447
imp 631 2309
all 2310
imp 2311 89
imp 631 2312
imp 2313 89
imp 2314 89
imp 558 2315
imp 2316 89
imp 558 2309
all 2318
imp 2319 89
imp 631 2320
imp 2321 89
imp 2322 89
imp 447 2323
imp 2324 89
imp 2317 2325
imp 2250 2326
all 2327
all 2328
all 2329
all 2330
= 799 506
imp 2332 89
all 2333
imp 2334 89
* 142 127
+ 2336 17
= 2337 506
imp 2338 89
imp 2335 2339
imp 2340 89
= 7 506
imp 2342 89
all 2343
imp 2344 89
+ 2273 1
= 2346 506
imp 2347 89
imp 2345 2348
imp 2349 89
= 17 1
imp 2351 89
imp 1915 2352
imp 2353 89
imp 2350 2354
imp 2341 2355
all 2356
all 2357
all 2358
all 2359
all 2360
all 2361
imp 1357 288
imp 321 2363
imp 304 2364
all 2365
all 2366
all 2367
all 2368
imp 1357 285
imp 321 2370
all 2371
all 2372
all 2373
all 2374
+ 142 420
= 2229 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 1375 2383
all 2384
all 2385
all 2386
= 5 17
imp 1175 2388
= 184 142
imp 2390 89
all 2391
imp 2392 89
+ 1132 17
= 2394 127
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2393 2399
imp 2400 89
imp 501 2401
imp 2402 89
imp 2389 2403
imp 2404 89
imp 510 2202
all 2406
imp 2407 89
imp 558 2408
imp 2409 89
imp 2410 89
imp 631 2411
imp 2412 89
imp 2325 2413
imp 2405 2414
all 2415
all 2416
all 2417
all 2418
imp 2201 89
all 2420
imp 2421 89
imp 517 2422
all 2423
all 2424
all 2425
all 2422
all 2427
imp 1389 1604
all 2429
all 2430
all 2431
= 420 506
imp 2433 89
all 2434
imp 2435 89
= 420 142
imp 2437 89
all 2438
imp 2439 89
= 59 646
imp 2441 89
all 2442
imp 2443 89
imp 510 631
imp 2444 2445
all 2446
imp 2447 89
imp 2440 2448
imp 2449 89
imp 2450 89
imp 2436 2451
imp 2452 89
* 17 506
= 59 2454
imp 2455 89
all 2456
imp 2457 89
* 17 142
= 59 2459
imp 2460 89
all 2461
imp 2462 89
* 17 127
= 59 2464
imp 2465 89
all 2466
imp 2467 89
imp 2463 2468
imp 2458 2469
imp 2453 2470
all 2471
all 2472
all 2473
all 2474
all 2475
imp 119 1389
all 2477
all 2478
imp 447 1161
imp 558 2480
all 2481
= 55 17
imp 2483 89
all 2484
imp 2485 89
= 59 51
imp 2487 89
all 2488
imp 2489 89
imp 447 2490
imp 558 2491
all 2492
imp 2493 89
imp 97 2494
imp 2495 89
imp 2496 89
imp 2486 2497
imp 2498 89
imp 2482 2499
all 2500
all 2501
imp 558 1161
imp 447 2503
all 2504
= 59 309
imp 2506 89
all 2507
imp 2508 89
imp 2509 558
imp 558 2509
imp 2511 89
imp 2510 2512
imp 2513 89
imp 2505 2514
all 2515
all 2516
all 2517
imp 631 1161
imp 447 2519
all 2520
imp 2509 447
imp 447 2509
imp 2523 89
imp 2522 2524
imp 2525 89
imp 2521 2526
all 2527
all 2528
all 2529
imp 424 89
imp 428 89
imp 1223 2532
imp 2531 2533
imp 1289 2534
all 2535
all 2536
all 2537
= 342 653
imp 2539 89
all 2540
imp 2541 89
= 59 824
imp 2543 89
all 2544
imp 2545 89
= 1 653
imp 1162 2547
imp 2546 2548
all 2549
imp 2550 89
imp 2542 2551
imp 2552 89
= 506 0
imp 2554 89
+ 653 1
= 2556 51
imp 2557 89
all 2558
imp 2559 89
imp 2560 1175
imp 2554 1175
v n12
* 5 2563
s 2564
+ 2565 1
= 2566 382
imp 2567 89
all 2568
imp 2569 89
+ 387 2564
= 142 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2570 2576
imp 2577 89
imp 376 2578
imp 1656 2579
all 2580
all 2581
imp 2582 1676
imp 2583 89
imp 2584 89
imp 357 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
= 1729 646
imp 2594 89
imp 2593 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
* 653 1
= 2601 17
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2555 2606
imp 2542 2607
imp 2608 89
imp 2600 2609
imp 2610 89
imp 2611 89
imp 2562 2612
imp 2613 89
imp 2614 89
imp 2561 2615
imp 2616 89
imp 2560 298
imp 1252 2579
all 2619
all 2620
imp 2621 1271
imp 2622 89
imp 2623 89
imp 357 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 1893
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
= 2601 5
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 1858 2642
imp 2542 2643
imp 2644 89
imp 2637 2645
imp 2646 89
imp 2647 89
imp 1966 2648
imp 2649 89
imp 2650 89
imp 2618 2651
imp 2652 89
+ 127 17
= 2654 0
imp 2560 2655
* 506 142
= 2657 0
imp 2658 2655
+ 857 824
= 184 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 2579
all 2665
all 2666
+ 653 646
s 2668
* 2669 5
s 2670
= 799 2671
imp 2672 89
all 2673
imp 2674 89
* 1 2671
+ 2676 127
= 17 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2675 2682
imp 2683 89
imp 2684 89
imp 2667 2685
imp 2686 89
imp 2687 89
imp 357 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
* 1 69
* 646 506
= 2697 2698
imp 2699 89
imp 2696 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2658 89
= 2601 69
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2706 2711
imp 2542 2712
imp 2713 89
imp 2705 2714
imp 2715 89
imp 2716 89
imp 2659 2717
imp 2718 89
imp 2719 89
imp 2656 2720
imp 2721 89
imp 2653 2722
imp 2617 2723
imp 1858 2724
imp 2555 2725
imp 2553 2726
all 2727
all 2728
all 2729
all 2730
all 2731
all 2732
all 2733
imp 2658 1175
= 64 2698
imp 2736 89
imp 2593 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2706 2642
imp 2542 2743
imp 2744 89
imp 2742 2745
imp 2746 89
imp 2747 89
imp 2735 2748
imp 2749 89
imp 2750 89
imp 2561 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2554 298
= 64 646
imp 2758 89
imp 2632 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2555 2642
imp 2542 2765
imp 2766 89
imp 2764 2767
imp 2768 89
imp 2769 89
imp 2757 2770
imp 2771 89
imp 2772 89
imp 2618 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2560 299
imp 1073 2579
all 2780
all 2781
imp 2782 1108
imp 2783 89
imp 2784 89
imp 357 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 1893
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 2645
imp 2799 89
imp 2800 89
imp 1877 2801
imp 2802 89
imp 2803 89
imp 2779 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
= 17 8
imp 2809 2810
imp 2778 2811
imp 2756 2812
all 2813
all 2814
all 2815
imp 207 2816
imp 1313 2817
imp 1289 2818
all 2819
all 2820
all 2821
= 59 653
imp 2823 89
all 2824
imp 2825 89
= 1 646
imp 1162 2827
imp 2826 2828
all 2829
imp 2830 89
imp 1857 2831
imp 2832 89
imp 2833 2756
imp 2833 89
imp 2835 298
imp 2836 89
imp 2834 2837
imp 2838 89
imp 2833 2778
imp 2835 299
imp 2841 89
imp 2840 2842
imp 2843 89
imp 2833 2809
imp 2835 206
imp 2846 89
imp 2845 2847
imp 2848 89
imp 2849 2810
imp 2844 2850
imp 2839 2851
all 2852
all 2853
all 2854
imp 207 2855
imp 1313 2856
all 2857
all 2858
all 2859
imp 906 253
all 2861
all 2862
= 184 1614
imp 2864 89
all 2865
imp 2866 89
imp 2867 396
all 2868
all 2869
s 824
* 2871 5
s 2872
= 799 2873
imp 2874 89
all 2875
imp 2876 89
* 1 2873
+ 2878 127
= 17 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2877 2884
imp 2885 89
imp 2886 89
imp 2870 2887
imp 2888 89
imp 2889 89
imp 357 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
= 1 506
imp 1162 2899
imp 2444 2900
all 2901
imp 2902 89
imp 1613 2903
imp 2904 89
imp 1812 1814
imp 299 1814
imp 2867 1832
all 2908
all 2909
imp 2910 2887
imp 2911 89
imp 2912 89
imp 357 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 1307
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 1313 1903
imp 1857 2927
imp 2928 89
imp 2926 2929
imp 2930 89
imp 2931 89
imp 2907 2932
imp 2933 89
imp 2934 89
imp 2906 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2905 2940
imp 2905 89
imp 2942 1175
imp 2943 89
imp 2941 2944
imp 2945 89
imp 2946 89
imp 2898 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
s 1614
= 184 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 396
all 2958
all 2959
s 2871
* 2961 5
s 2962
= 799 2963
imp 2964 89
all 2965
imp 2966 89
* 1 2963
+ 2968 127
= 17 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2967 2974
imp 2975 89
imp 2976 89
imp 2960 2977
imp 2978 89
imp 2979 89
imp 357 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 1846 1307
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 2929
imp 2994 89
imp 2995 89
imp 2103 2996
imp 2997 89
imp 2998 89
imp 1813 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2905 3004
imp 2942 298
imp 3006 89
imp 3005 3007
imp 3008 89
imp 3009 89
imp 2988 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
= 697 0
imp 3016 299
= 64 907
imp 3018 89
imp 1644 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3016 89
imp 3025 1652
imp 1613 3026
imp 3027 89
imp 3024 3028
imp 3029 89
imp 3030 89
imp 3017 3031
imp 3032 89
imp 3033 89
imp 1943 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 2101 3039
imp 2124 206
imp 3041 89
imp 3040 3042
imp 3043 89
= 5 25
imp 3044 3045
imp 3015 3046
imp 2952 3047
all 3048
all 3049
all 3050
all 3051
all 3052
imp 1389 89
imp 1151 206
all 3055
imp 3054 3056
all 3057
all 3058
imp 447 89
imp 1243 206
all 3061
imp 3060 3062
all 3063
all 3064
imp 207 123
imp 1389 3066
all 3067
all 3068
= 2337 0
imp 3070 299
+ 2657 127
= 64 3072
imp 3073 89
imp 1644 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3070 89
imp 3080 1652
imp 1613 3081
imp 3082 89
imp 3079 3083
imp 3084 89
imp 3085 89
imp 3071 3086
imp 3087 89
imp 3088 89
imp 1943 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 2101 3094
imp 3095 3042
imp 3096 89
imp 3097 206
all 3098
imp 283 3099
imp 253 3100
all 3101
all 3102
all 3103
* 1614 857
+ 3105 824
= 184 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 396
all 3111
all 3112
* 824 653
+ 3114 646
s 3115
* 3116 5
s 3117
= 799 3118
imp 3119 89
all 3120
imp 3121 89
* 1 3118
+ 3123 127
= 17 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3122 3129
imp 3130 89
imp 3131 89
imp 3113 3132
imp 3133 89
imp 3134 89
imp 357 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 2593 1307
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 1313 2642
imp 2542 3149
imp 3150 89
imp 3148 3151
imp 3152 89
imp 3153 89
imp 2103 3154
imp 3155 89
imp 3156 89
imp 2561 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 2833 3162
imp 3163 2837
imp 3164 89
imp 3165 89
imp 3143 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
= 184 3105
imp 3172 89
all 3173
imp 3174 89
imp 3175 396
all 3176
all 3177
s 3114
* 3179 5
s 3180
= 799 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 127
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 3194 89
imp 3178 3195
imp 3196 89
imp 3197 89
imp 357 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 2632 1307
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 3151
imp 3212 89
imp 3213 89
imp 1291 3214
imp 3215 89
imp 3216 89
imp 2618 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 2833 3222
imp 3223 2842
imp 3224 89
imp 3225 89
imp 3206 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 119
imp 3171 3232
all 3233
all 3234
imp 283 3235
all 3236
all 3237
all 3238
imp 1030 253
all 3240
all 3241
imp 253 3242
all 3243
imp 817 1630
all 3245
all 3246
imp 3247 895
imp 3248 89
imp 3249 89
imp 357 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
= 150 0
imp 1812 3259
* 1 142
= 3261 0
imp 3262 3259
+ 857 653
= 184 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 1832
all 3269
all 3270
+ 653 506
s 3272
* 3273 5
s 3274
= 799 3275
imp 3276 89
all 3277
imp 3278 89
* 1 3275
+ 3280 127
= 17 3281
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 3279 3286
imp 3287 89
imp 3288 89
imp 3271 3289
imp 3290 89
imp 3291 89
imp 357 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
= 1465 953
imp 3301 89
imp 3300 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3262 89
imp 3308 1864
imp 1857 3309
imp 3310 89
imp 3307 3311
imp 3312 89
imp 3313 89
imp 3263 3314
imp 3315 89
imp 3316 89
imp 3260 3317
imp 3318 89
imp 3258 3319
imp 1875 3320
imp 1858 3321
imp 1857 3322
all 3323
all 3324
all 3325
all 3326
all 3327
all 3328
+ 697 1
= 3330 1257
imp 3331 89
all 3332
imp 3333 89
+ 1262 506
= 17 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3334 3340
imp 3341 89
imp 3342 89
imp 1717 3343
imp 3344 89
imp 3345 89
imp 357 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
= 1034 0
imp 3355 298
* 142 646
= 64 3357
imp 3358 89
imp 2632 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3355 89
imp 3365 2642
imp 2542 3366
imp 3367 89
imp 3364 3368
imp 3369 89
imp 3370 89
imp 3356 3371
imp 3372 89
imp 3373 89
imp 2618 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 2554 299
imp 2793 2759
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 2767
imp 3386 89
imp 3387 89
imp 3380 3388
imp 3389 89
imp 3390 89
imp 2779 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
+ 1 127
= 5 3397
imp 3396 3398
imp 3379 3399
imp 3354 3400
all 3401
all 3402
all 3403
imp 1313 3404
imp 1217 3405
all 3406
all 3407
all 3408
= 184 51
imp 3410 89
all 3411
imp 3412 89
imp 3413 968
all 3414
all 3415
* 341 5
s 3417
= 799 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 127
= 17 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
imp 3431 89
imp 3416 3432
imp 3433 89
imp 3434 89
imp 357 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
all 3443
= 2336 0
imp 3445 298
= 64 2657
imp 3447 89
imp 1728 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3445 89
imp 3454 1652
imp 1613 3455
imp 3456 89
imp 3453 3457
imp 3458 89
imp 3459 89
imp 3446 3460
imp 3461 89
imp 3462 89
imp 1713 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
+ 1 51
= 5 3469
imp 1959 3470
imp 3468 3471
all 3472
all 3473
imp 207 3474
imp 1160 3475
all 3476
all 3477
s 857
* 1614 3479
= 184 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 396
all 3485
all 3486
* 824 1660
s 3488
* 3489 5
s 3490
= 799 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 127
= 17 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
imp 3504 89
imp 3487 3505
imp 3506 89
imp 3507 89
imp 357 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 2560 1814
imp 2867 2579
all 3518
all 3519
imp 3520 2887
imp 3521 89
imp 3522 89
imp 357 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 1307
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 3151
imp 3537 89
imp 3538 89
imp 2907 3539
imp 3540 89
imp 3541 89
imp 3517 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 2833 3547
imp 2835 1175
imp 3549 89
imp 3548 3550
imp 3551 89
imp 3552 89
imp 3516 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3206 3166
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
= 695 0
imp 3564 299
= 64 697
imp 3566 89
imp 1891 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3564 89
imp 3573 1903
imp 1857 3574
imp 3575 89
imp 3572 3576
imp 3577 89
imp 3578 89
imp 3565 3579
imp 3580 89
imp 3581 89
imp 1876 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 2905 3587
imp 2942 206
imp 3589 89
imp 3588 3590
imp 3591 89
+ 8 51
= 17 3593
imp 3592 3594
imp 3563 3595
imp 3558 3596
all 3597
all 3598
all 3599
imp 1169 3600
all 3601
all 3602
= 342 5
imp 3604 89
all 3605
imp 3606 89
= 1 5
imp 1162 3608
imp 447 3609
all 3610
imp 3611 89
imp 3607 3612
imp 3613 89
* 857 824
= 184 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 396
all 3620
all 3621
* 653 646
s 3623
* 3624 5
s 3625
= 799 3626
imp 3627 89
all 3628
imp 3629 89
* 1 3626
+ 3631 127
= 17 3632
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 3630 3637
imp 3638 89
imp 3639 89
imp 3622 3640
imp 3641 89
imp 3642 89
imp 357 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 3010
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 1812 298
imp 1252 1832
all 3658
all 3659
imp 3660 1271
imp 3661 89
imp 3662 89
imp 357 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 1307
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 2929
imp 3677 89
imp 3678 89
imp 1291 3679
imp 3680 89
imp 3681 89
imp 3657 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 2905 3687
imp 2942 299
imp 3689 89
imp 3688 3690
imp 3691 89
imp 3692 89
imp 1282 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
= 5 42
imp 3698 3699
imp 3656 3700
all 3701
all 3702
all 3703
imp 3614 3704
all 3705
imp 298 206
+ 163 1
= 3708 17
imp 3709 89
imp 308 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 304 3715
imp 3716 89
imp 3707 3717
imp 3718 89
imp 2094 3166
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 1282 3226
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 3699
imp 3724 3730
all 3731
all 3732
imp 3719 3733
imp 1289 3734
all 3735
all 3736
all 3737
s 148
+ 3739 1
= 3740 150
imp 3741 89
all 3742
imp 3743 89
imp 123 3744
imp 987 3745
all 3746
all 3747
all 3748
all 3749
all 286
imp 3751 89
imp 335 3752
all 3753
all 3754
all 3755
= 48 5
imp 3757 89
all 3758
imp 3759 89
imp 3760 206
all 3761
imp 447 119
imp 1389 3763
all 3764
all 3765
imp 2490 1161
all 3767
= 25 51
imp 3769 89
all 3770
imp 3771 89
imp 3772 3056
all 3773
all 3774
= 51 0
imp 3776 299
= 64 51
imp 3778 89
imp 1206 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3776 89
imp 3785 1223
imp 1217 3786
imp 3787 89
imp 3784 3788
imp 3789 89
imp 3790 89
imp 3777 3791
imp 3792 89
imp 3793 89
imp 1174 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 206
all 3800
all 3801
imp 1169 3799
imp 3803 1241
imp 3804 89
imp 3805 206
all 3806
all 3807
imp 2026 1334
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 206
all 3814
all 3815
imp 2053 2156
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 1313 521
imp 3821 3822
all 3823
all 3824
imp 3614 3825
all 3826
imp 1644 1121
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 1131 1652
imp 1613 3833
imp 3834 89
imp 3832 3835
imp 3836 89
imp 3837 89
imp 300 3838
imp 3839 89
imp 3840 89
imp 1943 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 283
imp 2075 3847
all 3848
all 3849
imp 207 3850
imp 1169 3851
all 3852
all 3853
hyp
= 25 183
imp 3856 89
all 3857
imp 3858 89
imp 201 123
imp 3859 3860
spec 140 1 3855
spec 139 208 3862
spec 3861 17 3863
spec 117 1 3855
mp 117 3864 3865
imp 1255 3343
imp 3867 89
imp 3868 89
imp 357 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 1891 1208
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 1218 1903
imp 1857 3883
imp 3884 89
imp 3882 3885
imp 3886 89
imp 3887 89
imp 1176 3888
imp 3889 89
imp 3890 89
imp 1876 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 308
imp 3877 3897
= 696 1662
imp 3899 89
all 3900
imp 3901 89
+ 1667 142
= 17 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3902 3908
imp 3909 89
imp 3910 89
imp 2083 3911
imp 3912 89
imp 3913 89
imp 357 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 2793 1121
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 1131 2642
imp 2542 3928
imp 3929 89
imp 3927 3930
imp 3931 89
imp 3932 89
imp 300 3933
imp 3934 89
imp 3935 89
imp 2779 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 2345
imp 3922 3942
all 3943
+ 824 1
= 3945 51
imp 3946 89
all 3947
imp 3948 89
imp 3949 299
v n13
* 5 3951
s 3952
+ 3953 1
= 3954 382
imp 3955 89
all 3956
imp 3957 89
+ 387 3952
= 142 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3958 3964
imp 3965 89
imp 376 3966
imp 1073 3967
all 3968
all 3969
imp 3970 1108
imp 3971 89
imp 3972 89
imp 357 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 1121
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
= 342 824
imp 3987 89
all 3988
imp 3989 89
* 824 1
= 3991 5
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 1131 3996
imp 3990 3997
imp 3998 89
imp 3986 3999
imp 4000 89
imp 4001 89
imp 300 4002
imp 4003 89
imp 4004 89
imp 3950 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 283
imp 2075 4011
all 4012
all 4013
imp 207 4014
imp 2905 4015
spec 3853 127 3855
spec 4016 17 4017
mp 2101 4018 3855
mp 1131 4019 3855
spec 3944 5 4020
spec 3898 1 4021
mp 2075 4022 3855
mp 3846 4023 3855
mp 283 3866 4024
mp 443 3855 4025
intro 4026
spec 125 1 3855
spec 124 17 4028
refl 17
law 4030
subst 1283 17 0 3855 4031
imp 2026 3693
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 2026 3226
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 206
spec 3815 127 3855
spec 4043 1 4044
imp 906 3166
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 2101 3846
imp 4051 3042
imp 4052 89
imp 4053 89
imp 2075 4054
imp 4055 89
spec 3696 5 3855
mp 2075 3855 3855
intro 3855
mp 4051 3855 4059
mp 2101 3855 3855
intro 4061
dne 4062
intro 4063
mp 3041 4060 4064
intro 4065
mp 4053 4058 4066
intro 4067
mp 4056 4057 4068
intro 4069
subst 4050 17 0 3855 4070
mp 4037 4045 4071
subst 119 0 17 4032 4072
mp 1163 4029 4073
mp 443 3855 4074
intro 4075
mp 1131 4027 4076
intro 4077
dne 4078
intro 4079
intro 4080
gen 4081
gen 4082
intro 4083
gen 4084
gen 4085
intro 4086
imp 2094 3226
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 1218 308
imp 4092 4093
imp 3949 298
imp 1252 3967
all 4096
all 4097
imp 4098 1271
imp 4099 89
imp 4100 89
imp 357 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 1307
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 1313 3996
imp 3990 4115
imp 4116 89
imp 4114 4117
imp 4118 89
imp 4119 89
imp 1291 4120
imp 4121 89
imp 4122 89
imp 4095 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 2553 4128
imp 2553 89
imp 4130 299
imp 4131 89
imp 4129 4132
imp 4133 89
imp 4134 89
imp 2053 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 3822
all 4141
spec 3826 127 3855
mp 2101 4143 3855
spec 4142 17 4144
spec 4094 1 4145
mp 3698 4146 4070
mp 1131 4147 3855
intro 4148
intro 4149
gen 4150
gen 4151
intro 4152
intro 4153
gen 4154
gen 4155
mp 3854 4087 4156
intro 4157
imp 2053 3693
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 3822
all 4164
imp 521 4165
all 4166
all 4167
= 7 6
imp 4169 89
all 4170
imp 4171 89
= 7 183
imp 4173 89
all 4174
imp 4175 89
imp 4176 4165
imp 2053 3226
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 3822
all 4183
imp 521 4184
all 4185
spec 4186 208 3855
spec 4177 1 4187
spec 107 208 3855
mp 4172 4188 4189
gen 4190
intro 4191
all 4177
imp 4167 4193
all 4194
= 7 0
imp 4196 89
all 4197
imp 4198 89
imp 4199 3824
all 4200
ind 4167
spec 196 1 3855
imp 112 201
imp 361 4204
= 799 17
imp 4206 89
all 4207
imp 4208 89
= 799 5
imp 4210 89
all 4211
imp 4212 89
imp 123 4213
imp 4209 4214
all 4215
spec 140 208 3855
spec 4216 0 4217
spec 4205 1 4218
mp 4199 4219 3855
spec 112 1 3855
mp 112 4220 4221
mp 195 4203 4222
intro 4223
dne 4224
intro 4225
gen 4226
mp 4201 4202 4227
imp 1814 206
= 249 506
imp 4230 89
all 4231
imp 4232 89
= 7 646
imp 4234 89
all 4235
imp 4236 89
+ 2241 1
= 4238 127
imp 4239 89
imp 4237 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4233 4245
imp 4246 89
imp 4229 4247
imp 4248 89
imp 4249 89
all 4250
= 284 142
imp 4252 89
imp 283 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 331 4258
imp 4259 89
imp 327 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
spec 339 5 3855
spec 4265 127 4266
imp 4140 89
all 4268
spec 1343 1 3855
spec 1342 142 4270
= 799 142
imp 4272 89
all 4273
imp 4274 89
imp 3949 1814
imp 2867 3967
all 4277
all 4278
imp 4279 2887
imp 4280 89
imp 4281 89
imp 357 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 1307
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 4117
imp 4296 89
imp 4297 89
imp 2907 4298
imp 4299 89
imp 4300 89
imp 4276 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 2553 4306
imp 4130 1175
imp 4308 89
imp 4307 4309
imp 4310 89
imp 4311 89
imp 2094 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
= 59 857
imp 4318 89
all 4319
imp 4320 89
= 1 824
imp 1162 4322
imp 4321 4323
all 4324
imp 4325 89
imp 3990 4326
imp 4327 89
+ 857 1
= 4329 51
imp 4330 89
all 4331
imp 4332 89
imp 4333 2554
imp 299 2554
= 184 1816
imp 4336 89
all 4337
imp 4338 89
v n14
* 5 4340
s 4341
+ 4342 1
= 4343 382
imp 4344 89
all 4345
imp 4346 89
+ 387 4341
= 142 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4347 4353
imp 4354 89
imp 376 4355
imp 4339 4356
all 4357
all 4358
* 3479 5
s 4360
= 799 4361
imp 4362 89
all 4363
imp 4364 89
* 1 4361
+ 4366 127
= 17 4367
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 4365 4372
imp 4373 89
imp 4374 89
imp 4359 4375
imp 4376 89
imp 4377 89
imp 357 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 1307
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
= 342 857
imp 4392 89
all 4393
imp 4394 89
* 857 1
= 4396 5
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 1313 4401
imp 4395 4402
imp 4403 89
imp 4391 4404
imp 4405 89
imp 4406 89
imp 4335 4407
imp 4408 89
imp 4409 89
imp 4334 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4328 4415
imp 4328 89
imp 4417 1814
imp 4418 89
imp 4416 4419
imp 4420 89
imp 4421 89
imp 2898 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4333 298
imp 1252 4356
all 4429
all 4430
imp 4431 1271
imp 4432 89
imp 4433 89
imp 357 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 1307
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 4404
imp 4448 89
imp 4449 89
imp 1291 4450
imp 4451 89
imp 4452 89
imp 4428 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4328 4458
imp 4417 299
imp 4460 89
imp 4459 4461
imp 4462 89
imp 4463 89
imp 1282 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
= 127 42
imp 4469 4470
imp 4427 4471
imp 4339 396
all 4473
all 4474
imp 4475 4375
imp 4476 89
imp 4477 89
imp 357 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
= 59 1614
imp 4487 89
all 4488
imp 4489 89
= 1 857
imp 1162 4491
imp 4490 4492
all 4493
imp 4494 89
imp 4395 4495
imp 4496 89
+ 1614 1
= 4498 51
imp 4499 89
all 4500
imp 4501 89
imp 4502 1175
v n15
* 5 4504
s 4505
+ 4506 1
= 4507 382
imp 4508 89
all 4509
imp 4510 89
+ 387 4505
= 142 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4511 4517
imp 4518 89
imp 376 4519
imp 1656 4520
all 4521
all 4522
imp 4523 1676
imp 4524 89
imp 4525 89
imp 357 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 1307
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
= 342 1614
imp 4540 89
all 4541
imp 4542 89
* 1614 1
= 4544 5
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 1313 4549
imp 4543 4550
imp 4551 89
imp 4539 4552
imp 4553 89
imp 4554 89
imp 2103 4555
imp 4556 89
imp 4557 89
imp 4503 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4497 4563
imp 4497 89
imp 4565 298
imp 4566 89
imp 4564 4567
imp 4568 89
imp 4569 89
imp 4486 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4502 298
imp 1252 4520
all 4577
all 4578
imp 4579 1271
imp 4580 89
imp 4581 89
imp 357 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 1307
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 4552
imp 4596 89
imp 4597 89
imp 1291 4598
imp 4599 89
imp 4600 89
imp 4576 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4497 4606
imp 4565 299
imp 4608 89
imp 4607 4609
imp 4610 89
imp 4611 89
imp 2094 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 3398
imp 4575 4618
all 4619
= 249 646
imp 4621 89
all 4622
imp 4623 89
= 7 653
imp 4625 89
all 4626
imp 4627 89
* 646 17
+ 4629 1
= 4630 142
imp 4631 89
imp 4628 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4624 4637
imp 4638 89
imp 3380 4639
imp 4640 89
= 646 0
imp 4642 206
= 249 653
imp 4644 89
all 4645
imp 4646 89
= 7 824
imp 4648 89
all 4649
imp 4650 89
* 653 5
+ 4652 1
= 4653 506
imp 4654 89
imp 4651 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4647 4660
imp 4661 89
imp 4643 4662
imp 4663 89
= 184 2563
imp 4665 89
all 4666
imp 4667 89
imp 4668 396
all 4669
all 4670
* 2953 5
s 4672
= 799 4673
imp 4674 89
all 4675
imp 4676 89
* 1 4673
+ 4678 127
= 17 4679
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 4677 4684
imp 4685 89
imp 4686 89
imp 4671 4687
imp 4688 89
imp 4689 89
imp 357 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
= 59 1816
imp 4699 89
all 4700
imp 4701 89
= 1 1614
imp 1162 4703
imp 4702 4704
all 4705
imp 4706 89
imp 4543 4707
imp 4708 89
+ 1816 1
= 4710 51
imp 4711 89
all 4712
imp 4713 89
imp 4714 1175
v n16
* 5 4716
s 4717
+ 4718 1
= 4719 382
imp 4720 89
all 4721
imp 4722 89
+ 387 4717
= 142 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4723 4729
imp 4730 89
imp 376 4731
imp 1656 4732
all 4733
all 4734
imp 4735 1676
imp 4736 89
imp 4737 89
imp 357 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 1307
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
= 342 1816
imp 4752 89
all 4753
imp 4754 89
* 1816 1
= 4756 5
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 1313 4761
imp 4755 4762
imp 4763 89
imp 4751 4764
imp 4765 89
imp 4766 89
imp 2103 4767
imp 4768 89
imp 4769 89
imp 4715 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4709 4775
imp 4709 89
imp 4777 298
imp 4778 89
imp 4776 4779
imp 4780 89
imp 4781 89
imp 4698 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4714 298
imp 1252 4732
all 4789
all 4790
imp 4791 1271
imp 4792 89
imp 4793 89
imp 357 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 1307
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 4764
imp 4808 89
imp 4809 89
imp 1291 4810
imp 4811 89
imp 4812 89
imp 4788 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4709 4818
imp 4777 299
imp 4820 89
imp 4819 4821
imp 4822 89
imp 4823 89
imp 1282 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 3699
imp 4787 4830
all 4831
all 4832
imp 4664 4833
imp 2553 4834
= 653 0
imp 4836 206
= 249 824
imp 4838 89
all 4839
imp 4840 89
= 7 857
imp 4842 89
all 4843
imp 4844 89
* 824 5
+ 4846 1
= 4847 17
imp 4848 89
imp 4845 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4841 4854
imp 4855 89
imp 4837 4856
imp 4857 89
= 59 2563
imp 4859 89
all 4860
imp 4861 89
= 1 1816
imp 1162 4863
imp 4862 4864
all 4865
imp 4866 89
imp 4755 4867
imp 4868 89
+ 2563 1
= 4870 51
imp 4871 89
all 4872
imp 4873 89
imp 4874 1175
v n17
* 5 4876
s 4877
+ 4878 1
= 4879 382
imp 4880 89
all 4881
imp 4882 89
+ 387 4877
= 142 4884
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4883 4889
imp 4890 89
imp 376 4891
imp 1656 4892
all 4893
all 4894
imp 4895 1676
imp 4896 89
imp 4897 89
imp 357 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 1307
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
= 342 2563
imp 4912 89
all 4913
imp 4914 89
* 2563 1
= 4916 5
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 1313 4921
imp 4915 4922
imp 4923 89
imp 4911 4924
imp 4925 89
imp 4926 89
imp 2103 4927
imp 4928 89
imp 4929 89
imp 4875 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4869 4935
imp 4869 89
imp 4937 298
imp 4938 89
imp 4936 4939
imp 4940 89
imp 4941 89
imp 2094 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4874 298
imp 1252 4892
all 4949
all 4950
imp 4951 1271
imp 4952 89
imp 4953 89
imp 357 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 1307
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 4924
imp 4968 89
imp 4969 89
imp 1291 4970
imp 4971 89
imp 4972 89
imp 4948 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4869 4978
imp 4937 299
imp 4980 89
imp 4979 4981
imp 4982 89
imp 4983 89
imp 1282 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 3699
imp 4947 4990
all 4991
all 4992
imp 4858 4993
imp 4328 4994
all 4995
spec 3737 506 3855
spec 4996 127 4997
spec 4835 5 4998
mp 2833 4999 3855
mp 4641 5000 3855
spec 4620 17 5001
spec 4472 1 5002
mp 4317 5003 3855
mp 4140 5004 3855
subst 1283 17 13 5005 4031
+ 17 17
+ 5007 1
= 5008 142
imp 5009 89
all 5010
imp 5011 89
+ 5 17
s 5013
+ 5014 1
= 5015 5007
imp 5016 89
all 5017
imp 5018 89
+ 17 127
s 5020
+ 5021 1
+ 127 127
= 5022 5023
imp 5024 89
all 5025
imp 5026 89
+ 5023 1
= 5028 5
imp 5029 89
all 5030
imp 5031 89
= 5022 5
imp 5033 89
all 5034
imp 5035 89
imp 5032 5036
imp 5027 5037
+ 127 142
s 5039
+ 5040 1
= 5041 17
imp 5042 89
all 5043
imp 5044 89
= 5041 5
imp 5046 89
all 5047
imp 5048 89
imp 123 5049
imp 5045 5050
all 5051
+ 5 5
s 13
spec 140 5054 3855
spec 5052 5053 5055
spec 5038 127 5056
= 25 17
imp 5058 89
all 5059
imp 5060 89
= 5022 150
imp 5062 89
all 5063
imp 5064 89
imp 136 5065
imp 874 5066
s 2654
+ 5068 1
+ 142 5
= 5069 5070
imp 5071 89
all 5072
imp 5073 89
imp 123 5074
imp 4275 5075
all 5076
spec 3749 1 3855
spec 3748 5 5078
spec 5077 5 5079
spec 5067 5 5080
imp 1131 283
imp 4469 5082
imp 2053 4612
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 3822
all 5089
imp 2345 5090
spec 5091 5 3855
all 4632
imp 5093 89
= 184 4629
imp 5095 89
all 5096
imp 5097 89
* 653 127
= 799 5099
imp 5100 89
all 5101
imp 5102 89
+ 5099 1
= 5104 5
imp 5105 89
all 5106
imp 5107 89
imp 5108 4213
imp 5103 5109
= 696 17
imp 5111 89
all 5112
imp 5113 89
= 696 5
imp 5115 89
all 5116
imp 5117 89
imp 123 5118
imp 5114 5119
all 5120
spec 140 6 3855
spec 5121 2241 5122
spec 5110 127 5123
* 51 17
s 5125
+ 5126 1
= 5127 4629
imp 5128 89
all 5129
imp 5130 89
= 184 5126
imp 5132 89
all 5133
imp 5134 89
* 51 127
s 5136
= 799 5137
imp 5138 89
all 5139
imp 5140 89
+ 5137 1
= 5142 5
imp 5143 89
all 5144
imp 5145 89
imp 5146 4213
imp 5141 5147
spec 5121 344 5122
spec 5148 2241 5149
= 6 344
= 183 1
imp 5152 4213
spec 125 6 3855
spec 5153 344 5154
+ 51 5
= 1 5126
= 5126 1
+ 5 51
= 25 42
spec 15 5 3855
spec 5160 51 5161
+ 17 51
= 1 5163
= 5163 1
+ 5 0
s 5166
+ 17 0
s 5168
= 5169 208
add0 5
law 5171
refl 5167
law 5173
subst 5170 5166 5 5172 5174
addS 5 0
law 5176
subst 5165 5167 6 5175 5177
refl 5159
law 5179
subst 5164 5159 6 5178 5180
= 5126 208
spec 56 5 3855
refl 344
law 5184
subst 5182 343 5 5183 5185
subst 5158 6 5159 5181 5186
subst 5158 5159 5156 5162 5187
subst 5157 344 5156 5188 5185
subst 5152 5159 5156 5162 5181
subst 5152 5156 344 5189 5190
mp 5151 5155 5191
mp 5135 5150 5192
= 4630 4629
imp 5194 89
all 5195
imp 5196 89
= 5142 5099
imp 5198 89
all 5199
imp 5200 89
imp 5108 5146
imp 5201 5202
* 51 142
s 5204
+ 5205 1
= 5206 17
imp 5207 89
all 5208
imp 5209 89
= 5206 5
imp 5211 89
all 5212
imp 5213 89
imp 123 5214
imp 5210 5215
all 5216
spec 140 344 3855
spec 5217 2241 5218
spec 5203 2241 5219
= 5142 4652
imp 5221 89
all 5222
imp 5223 89
imp 136 5224
imp 304 5225
imp 2542 5226
= 5127 4846
imp 5228 89
all 5229
imp 5230 89
imp 123 5231
imp 331 5232
imp 3990 5233
all 5234
= 5127 163
imp 5236 89
all 5237
imp 5238 89
imp 123 5239
imp 331 5240
imp 1217 5241
all 5242
all 5243
spec 999 51 3855
spec 5244 506 5245
spec 5235 5 5246
spec 5227 5 5247
mp 1857 3855 3855
intro 5249
intro 5250
mp 2832 3855 5251
intro 5252
dne 5253
mp 1857 5248 5254
= 0 5
imp 5256 89
= 2 17
imp 5258 89
all 5259
imp 5260 89
= 0 1
imp 5262 89
imp 5263 253
imp 112 5264
spec 225 0 3855
spec 5265 5 5266
spec 112 5 3855
mp 5261 5267 5268
refl 0
law 5270
subst 206 0 5 3855 5271
mp 299 3855 5272
intro 5273
mp 5257 5269 5274
mp 331 5255 5275
spec 107 5 3855
mp 5061 5276 5277
mp 5131 5220 5278
= 2241 2241
= 4629 1
imp 5281 5108
spec 125 2241 3855
spec 5282 2241 5283
refl 2241
law 5285
mp 5280 5284 5286
mp 5197 5279 5287
mp 5131 5193 5288
mp 5098 5124 5289
all 4655
imp 5291 89
imp 4664 5292
= 284 646
imp 5294 89
imp 283 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 331 5300
imp 5301 89
imp 327 5302
imp 5303 89
all 5295
imp 5305 89
imp 5304 5306
all 5307
spec 3755 127 3855
spec 5308 506 5309
spec 5293 5 5310
mp 4641 5311 3855
mp 5094 5290 5312
mp 2393 3855 5313
intro 5314
refl 5
law 5316
subst 1163 5 0 3855 5317
= 0 127
imp 5319 89
= 2 142
imp 5321 89
all 5322
imp 5323 89
spec 5265 127 5266
spec 112 127 3855
mp 5324 5325 5326
subst 206 0 127 3855 5271
mp 1175 3855 5328
intro 5329
mp 5320 5327 5330
subst 2345 0 5 5318 5331
mp 2393 3855 5332
intro 5333
mp 1313 5315 5334
intro 5335
dne 5336
mp 2393 5092 5337
spec 5083 1 5338
mp 4140 5339 3855
mp 1313 5340 3855
mp 521 5081 5341
mp 5061 5342 5277
mp 5019 5057 5343
= 5008 4629
imp 5345 89
all 5346
imp 5347 89
= 5028 5099
imp 5349 89
all 5350
imp 5351 89
imp 5108 5032
imp 5352 5353
+ 142 142
+ 5355 1
= 5356 17
imp 5357 89
all 5358
imp 5359 89
= 5356 5
imp 5361 89
all 5362
imp 5363 89
imp 123 5364
imp 5360 5365
all 5366
spec 140 5053 3855
spec 5367 2241 5368
spec 5354 127 5369
* 341 17
+ 5371 1
= 5372 4629
imp 5373 89
all 5374
imp 5375 89
= 5008 5371
imp 5377 89
all 5378
imp 5379 89
* 341 127
= 5028 5381
imp 5382 89
all 5383
imp 5384 89
+ 5381 1
= 5386 5
imp 5387 89
all 5388
imp 5389 89
imp 5390 5032
imp 5385 5391
spec 5367 3417 5368
spec 5392 2241 5393
= 5053 3417
= 5007 1
imp 5396 5032
spec 125 5053 3855
spec 5397 3417 5398
= 1 5371
= 5371 1
+ 51 51
* 5402 5
* 5402 17
= 5404 1
+ 343 343
+ 5125 5125
= 5407 1
+ 5 343
+ 17 5125
= 5410 25
refl 5409
law 5412
subst 5411 343 5 5183 5413
+ 1 5125
= 5407 5415
refl 5406
law 5417
subst 5416 343 5 5183 5418
subst 5408 5409 5053 5414 5419
* 5402 1
+ 55 55
= 5421 5422
* 5156 1
+ 55 59
= 5424 5425
all 5426
spec 80 51 3855
spec 5427 51 5428
spec 5423 5 5429
subst 5405 5406 5053 5420 5430
= 5371 1729
= 1 5402
= 5402 1
+ 51 0
s 5435
= 5436 208
add0 51
law 5438
refl 5436
law 5440
subst 5437 5435 51 5439 5441
addS 51 0
law 5443
subst 5434 5436 341 5442 5444
refl 5402
law 5446
subst 5433 5402 341 5445 5447
refl 3417
law 5449
subst 5432 341 5402 5448 5450
subst 5401 5403 5053 5431 5451
subst 5400 3417 5053 5452 5450
mp 5395 5399 5453
mp 5380 5394 5454
= 5386 5099
imp 5456 89
all 5457
imp 5458 89
imp 5108 5390
imp 5459 5460
* 341 142
+ 5462 1
= 5463 17
imp 5464 89
all 5465
imp 5466 89
= 5463 5
imp 5468 89
all 5469
imp 5470 89
imp 123 5471
imp 5467 5472
all 5473
spec 140 3417 3855
spec 5474 2241 5475
spec 5461 2241 5476
= 5386 4652
imp 5478 89
all 5479
imp 5480 89
imp 136 5481
imp 2542 5482
= 5372 4846
imp 5484 89
all 5485
imp 5486 89
imp 123 5487
imp 3990 5488
all 5489
= 5372 163
imp 5491 89
all 5492
imp 5493 89
imp 123 5494
imp 1217 5495
all 5496
all 5497
spec 172 341 3855
spec 5498 506 5499
spec 5490 5 5500
spec 5483 5 5501
mp 1857 5502 5254
mp 5061 5503 5277
mp 5376 5477 5504
mp 5197 5505 5287
mp 5376 5455 5506
mp 5348 5370 5507
mp 5094 5508 5312
mp 5012 5344 5509
subst 2345 13 17 5006 5510
mp 4275 3855 5511
intro 5512
= 127 1
= 42 0
imp 2026 4135
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 2026 4464
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 206
spec 3815 506 3855
spec 5526 1 5527
imp 4333 1175
imp 1656 4356
all 5530
all 5531
imp 5532 1676
imp 5533 89
imp 5534 89
imp 357 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 1307
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 4404
imp 5549 89
imp 5550 89
imp 2103 5551
imp 5552 89
imp 5553 89
imp 5529 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 4328 5559
imp 4417 298
imp 5561 89
imp 5560 5562
imp 5563 89
imp 5564 89
imp 906 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
subst 5570 5 0 3855 3855
mp 5520 5528 5571
refl 1
law 5573
subst 3608 1 0 5572 5574
= 2 0
add0 0
law 5577
subst 5576 0 5 5318 5578
subst 5515 0 1 5575 5579
subst 5514 13 0 5580 5005
subst 1283 17 0 5581 4031
subst 2345 0 17 5582 5331
mp 4275 3855 5583
intro 5584
mp 1313 5513 5585
intro 5586
dne 5587
mp 4275 3855 5588
intro 5589
gen 5590
mp 4269 4271 5591
intro 5592
dne 5593
mp 874 3855 5594
intro 5595
gen 5596
mp 4251 4267 5597
intro 5598
dne 5599
intro 5600
intro 5601
gen 5602
intro 5603
imp 308 4142
spec 5605 1 3855
imp 136 201
imp 874 5607
spec 4216 5 4217
spec 5608 17 5609
mp 521 5610 3855
= 799 6
imp 5612 89
all 5613
imp 5614 89
imp 5615 136
spec 247 5 3855
spec 5616 17 5617
mp 720 5618 3855
mp 517 5611 5619
mp 283 5606 5620
intro 5621
gen 5622
mp 4186 5604 5623
intro 5624
gen 5625
intro 5626
gen 5627
mp 4195 4228 5628
mp 4168 4192 5629
intro 5630
gen 5631
mp 3827 4158 5632
intro 5633
imp 3776 298
imp 1305 3779
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 3785 1137
imp 1130 5641
imp 5642 89
imp 5640 5643
imp 5644 89
imp 5645 89
imp 5635 5646
imp 5647 89
imp 5648 89
imp 1290 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 1289 5654
imp 5655 1331
imp 5656 89
imp 1644 3779
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 3785 1652
imp 1613 5663
imp 5664 89
imp 5662 5665
imp 5666 89
imp 5667 89
imp 3777 5668
imp 5669 89
imp 5670 89
imp 1943 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 2101 5676
imp 5677 3042
imp 5678 89
imp 5679 206
spec 3807 17 3855
spec 5680 5 5681
= 696 344
imp 5683 89
all 5684
imp 5685 89
+ 349 142
= 17 5687
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
imp 5686 5692
imp 5693 89
imp 5694 89
imp 399 5695
imp 5696 89
imp 5697 89
imp 357 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 2026 119
imp 5706 5707
all 5708
spec 2079 0 3855
spec 5709 1 5710
spec 5708 51 5711
mp 2026 5712 3855
mp 411 5713 3855
subst 2128 1 51 5714 3855
mp 5657 5682 5715
intro 5716
mp 1333 3855 3855
intro 5718
intro 5719
mp 3809 3855 5720
intro 5721
dne 5722
mp 1333 5717 5723
intro 5724
mp 2026 3855 3855
intro 5726
intro 5727
mp 3809 3855 5728
intro 5729
dne 5730
mp 2026 5725 5731
intro 5732
mp 3810 5733 3855
mp 299 3855 5734
intro 5735
gen 5736
mp 3812 3855 5737
intro 5738
dne 5739
intro 5740
gen 5741
gen 5742
mp 3816 5634 5743
intro 5744
mp 1240 3855 3855
intro 5746
intro 5747
mp 3804 3855 5748
intro 5749
dne 5750
mp 1239 5751 3855
mp 206 3855 5752
intro 5753
imp 1119 3779
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 5643
imp 5760 89
imp 5761 89
imp 3777 5762
imp 5763 89
imp 5764 89
imp 1069 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 206
spec 3801 5 3855
spec 5771 1 5772
mp 3803 3855 3855
intro 5774
intro 5775
mp 3804 3855 5776
intro 5777
dne 5778
mp 1169 5779 3855
mp 3799 5773 5780
mp 206 3855 5781
intro 5782
mp 1239 5754 5783
intro 5784
dne 5785
intro 5786
gen 5787
gen 5788
mp 3808 5745 5789
intro 5790
= 8 51
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 2490 89
spec 3058 1 3855
spec 3057 51 5798
spec 124 51 4028
spec 3767 1 3855
mp 2490 5801 3855
mp 1161 5800 5802
mp 5795 3855 5803
intro 5804
mp 5797 5799 5805
mp 3801 3855 5806
intro 5807
spec 3774 1 3855
spec 3773 51 5809
mp 5795 5810 3855
mp 3801 3855 5811
intro 5812
mp 5796 5808 5813
intro 5814
dne 5815
gen 5816
mp 3802 5791 5817
intro 5818
imp 1939 1713
imp 1914 1876
all 5821
imp 3938 2779
all 5823
all 5824
spec 1806 127 3855
spec 5825 17 5826
spec 5822 5 5827
spec 5820 1 5828
mp 1148 5829 3855
mp 1068 5830 3855
mp 299 3855 5831
intro 5832
gen 5833
mp 1150 3855 5834
intro 5835
dne 5836
intro 5837
gen 5838
intro 5839
gen 5840
gen 5841
mp 3775 5819 5842
intro 5843
spec 3765 1 3855
spec 3764 51 5845
mp 2490 5846 3855
spec 97 1 3855
mp 97 5847 5848
intro 5849
gen 5850
mp 3768 5844 5851
intro 5852
imp 443 2351
imp 136 5854
spec 229 5 3855
spec 5855 1 5856
imp 207 136
imp 1222 5858
spec 3068 5 3855
spec 5859 1 5860
mp 1389 5861 3855
mp 207 5862 3855
mp 123 5857 5863
spec 3068 1 3855
spec 3067 5 5865
mp 447 5866 3855
mp 1313 5867 3855
mp 219 5864 5868
mp 119 3855 5869
intro 5870
subst 119 0 5 5318 3855
intro 5872
= 48 17
imp 5874 89
all 5875
imp 5876 89
spec 3761 5 3855
subst 558 1 0 3855 3855
mp 5877 5878 5879
mp 299 5873 5880
subst 3608 1 5 5881 5574
mp 119 3855 5882
intro 5883
mp 207 5871 5884
intro 5885
dne 5886
mp 119 3855 5887
intro 5888
subst 3608 1 0 3855 5574
subst 2351 0 1 5890 3855
intro 5891
spec 3761 1 3855
subst 447 5 0 3855 3855
mp 3760 5893 5894
mp 206 5892 5895
mp 119 3855 5896
intro 5897
mp 1313 5889 5898
intro 5899
dne 5900
intro 5901
intro 5902
gen 5903
gen 5904
mp 3766 5853 5905
intro 5906
spec 49 1 3855
* 0 5
= 1 5909
refl 48
law 5911
subst 5910 48 5 3855 5912
subst 2351 48 0 5908 5913
mp 299 3855 5914
intro 5915
gen 5916
mp 3759 3855 5917
intro 5918
dne 5919
intro 5920
gen 5921
mp 3762 5907 5922
intro 5923
imp 1357 89
all 5925
imp 299 2095
= 1364 506
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 521 5932
imp 5933 89
imp 331 5934
imp 5935 89
imp 5927 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
spec 1379 17 3855
spec 5941 5 5942
all 312
imp 5944 89
spec 312 1 3855
+ 2336 1
= 5947 506
imp 5948 89
imp 2345 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
imp 501 5954
imp 5955 89
imp 1714 5956
imp 5957 89
imp 1175 2095
+ 1132 5
= 5960 506
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
imp 308 5965
imp 5966 89
imp 501 5967
imp 5968 89
imp 5959 5969
imp 5970 89
imp 5971 311
imp 5958 5972
* 506 17
+ 5974 1
= 5975 646
imp 5976 89
imp 4237 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 4233 5982
imp 5983 89
imp 1877 5984
imp 5985 89
imp 1814 2899
+ 1647 5
= 5988 646
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 2345 5993
imp 5994 89
imp 4233 5995
imp 5996 89
imp 5987 5997
imp 5998 89
imp 5999 2347
imp 5986 6000
all 6001
= 310 653
imp 6003 89
imp 308 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 304 6009
imp 6010 89
imp 300 6011
imp 6012 89
imp 298 2827
= 1346 653
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 283 6019
imp 6020 89
imp 304 6021
imp 6022 89
imp 6014 6023
imp 6024 89
imp 6025 5294
imp 6013 6026
all 6027
all 6028
spec 2374 127 3855
spec 6029 17 6030
spec 6002 5 6031
spec 5973 1 6032
mp 321 6033 3855
mp 1357 6034 3855
mp 285 5946 6035
intro 6036
mp 5945 3855 6037
intro 6038
gen 6039
mp 5926 5943 6040
intro 6041
dne 6042
intro 6043
gen 6044
gen 6045
gen 6046
mp 3756 5924 6047
intro 6048
+ 695 17
+ 6050 1
= 6051 150
imp 6052 89
all 6053
imp 6054 89
= 3740 6050
imp 6056 89
all 6057
imp 6058 89
+ 506 127
s 6060
+ 6061 1
+ 697 127
= 6062 6063
imp 6064 89
all 6065
imp 6066 89
+ 6063 1
= 6068 5
imp 6069 89
all 6070
imp 6071 89
= 6062 5
imp 6073 89
all 6074
imp 6075 89
imp 6072 6076
imp 6067 6077
+ 1533 1
= 6079 17
imp 6080 89
all 6081
imp 6082 89
= 6079 5
imp 6084 89
all 6085
imp 6086 89
imp 123 6087
imp 6083 6088
all 6089
+ 261 5
s 150
spec 140 6092 3855
spec 6090 6091 6093
spec 6078 25 6094
= 6092 6091
= 3739 1
imp 6097 6076
spec 125 6092 3855
spec 6098 6091 6099
= 1 6050
s 143
= 696 6102
spec 11 127 3855
spec 6103 5 6104
refl 6091
law 6106
subst 6101 6091 6092 6105 6107
mp 6096 6100 6108
mp 6059 6095 6109
= 3330 142
imp 6111 89
all 6112
imp 6113 89
= 6068 5070
imp 6115 89
all 6116
imp 6117 89
imp 136 6118
imp 6114 6119
+ 907 1
= 6121 506
imp 6122 89
all 6123
imp 6124 89
+ 907 17
+ 6126 1
= 6127 613
imp 6128 89
all 6129
imp 6130 89
imp 123 6131
imp 6125 6132
all 6133
+ 1660 1
= 6135 127
imp 6136 89
all 6137
imp 6138 89
+ 1660 17
+ 6140 1
= 6141 150
imp 6142 89
all 6143
imp 6144 89
imp 123 6145
imp 6139 6146
all 6147
all 6148
spec 159 261 3855
spec 6149 17 6150
spec 6134 5 6151
spec 6120 1 6152
mp 987 6153 3855
mp 123 6154 3855
mp 6055 6110 6155
intro 6156
intro 6157
gen 6158
gen 6159
gen 6160
gen 6161
mp 3750 6049 6162
intro 6163
imp 2554 2095
+ 1859 5
= 6166 506
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 4237 6171
imp 6172 89
imp 4624 6173
imp 6174 89
imp 6165 6175
imp 6176 89
imp 6177 89
all 6178
imp 299 2899
= 1364 646
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 521 6185
imp 6186 89
imp 331 6187
imp 6188 89
imp 6180 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
spec 1379 127 3855
spec 6194 142 6195
+ 5 127
= 17 6197
* 2563 1614
= 184 6199
imp 6200 89
all 6201
imp 6202 89
imp 6203 396
all 6204
all 6205
* 1614 824
s 6207
* 6208 5
s 6209
= 799 6210
imp 6211 89
all 6212
imp 6213 89
* 1 6210
+ 6215 127
= 17 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6214 6221
imp 6222 89
imp 6223 89
imp 6206 6224
imp 6225 89
imp 6226 89
imp 357 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 4464
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
* 3951 1816
= 184 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 396
all 6248
all 6249
* 1816 857
s 6251
* 6252 5
s 6253
= 799 6254
imp 6255 89
all 6256
imp 6257 89
* 1 6254
+ 6259 127
= 17 6260
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 6258 6265
imp 6266 89
imp 6267 89
imp 6250 6268
imp 6269 89
imp 6270 89
imp 357 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 1334
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
spec 1343 1529 3855
spec 6287 506 6288
+ 17 142
= 127 6290
= 142 1
imp 4333 1814
imp 2867 4356
all 6294
all 6295
imp 6296 2887
imp 6297 89
imp 6298 89
imp 357 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 1307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 4404
imp 6313 89
imp 6314 89
imp 2907 6315
imp 6316 89
imp 6317 89
imp 6293 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 4328 6323
imp 4417 1175
imp 6325 89
imp 6324 6326
imp 6327 89
imp 6328 89
imp 2898 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6279 4570
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 4486 4612
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
+ 1 506
= 5 6345
imp 6344 6346
imp 6339 6347
* 4340 2563
= 184 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 396
all 6354
all 6355
s 6199
* 6357 5
s 6358
= 799 6359
imp 6360 89
all 6361
imp 6362 89
* 1 6359
+ 6364 127
= 17 6365
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 6363 6370
imp 6371 89
imp 6372 89
imp 6356 6373
imp 6374 89
imp 6375 89
imp 357 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 4782
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 4698 4824
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
+ 1 646
= 5 6395
imp 6394 6396
imp 6389 6397
all 6398
* 4504 824
= 184 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 396
all 6405
all 6406
* 3951 646
s 6408
* 6409 5
s 6410
= 799 6411
imp 6412 89
all 6413
imp 6414 89
* 1 6411
+ 6416 127
= 17 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6415 6422
imp 6423 89
imp 6424 89
imp 6407 6425
imp 6426 89
imp 6427 89
imp 357 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 4942
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 4990
all 6442
all 6443
spec 3705 646 3855
mp 2553 6445 3855
spec 6444 142 6446
spec 6399 1 6447
spec 6348 17 6448
mp 6240 6449 3855
mp 6334 6450 3855
+ 6199 653
= 184 6452
imp 6453 89
all 6454
imp 6455 89
imp 6456 396
all 6457
all 6458
+ 6207 506
s 6460
* 6461 5
s 6462
= 799 6463
imp 6464 89
all 6465
imp 6466 89
* 1 6463
+ 6468 127
= 17 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6467 6474
imp 6475 89
imp 6476 89
imp 6459 6477
imp 6478 89
imp 6479 89
imp 357 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 4422
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
+ 6243 824
= 184 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 396
all 6499
all 6500
+ 6251 646
s 6502
* 6503 5
s 6504
= 799 6505
imp 6506 89
all 6507
imp 6508 89
* 1 6505
+ 6510 127
= 17 6511
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 6509 6516
imp 6517 89
imp 6518 89
imp 6501 6519
imp 6520 89
imp 6521 89
imp 357 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 4502 4642
imp 299 4642
imp 4668 4520
all 6533
all 6534
imp 6535 4687
imp 6536 89
imp 6537 89
imp 357 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 1307
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 4552
imp 6552 89
imp 6553 89
imp 6532 6554
imp 6555 89
imp 6556 89
imp 6531 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 4497 6562
imp 4565 2554
imp 6564 89
imp 6563 6565
imp 6566 89
imp 6567 89
imp 6530 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6279 4612
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 6292
imp 6573 6579
+ 6349 857
= 184 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 396
all 6586
all 6587
s 6452
* 6589 5
s 6590
= 799 6591
imp 6592 89
all 6593
imp 6594 89
* 1 6591
+ 6596 127
= 17 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6595 6602
imp 6603 89
imp 6604 89
imp 6588 6605
imp 6606 89
imp 6607 89
imp 357 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 4782
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6384 4824
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 119
imp 6621 6627
all 6628
* 4504 3951
+ 6630 824
= 184 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 396
all 6636
all 6637
+ 6243 646
s 6639
* 6640 5
s 6641
= 799 6642
imp 6643 89
all 6644
imp 6645 89
* 1 6642
+ 6647 127
= 17 6648
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 6646 6653
imp 6654 89
imp 6655 89
imp 6638 6656
imp 6657 89
imp 6658 89
imp 357 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6667 4942
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
= 184 6630
imp 6673 89
all 6674
imp 6675 89
imp 6676 396
all 6677
all 6678
s 6243
* 6680 5
s 6681
= 799 6682
imp 6683 89
all 6684
imp 6685 89
* 1 6682
+ 6687 127
= 17 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6686 6693
imp 6694 89
imp 6695 89
imp 6679 6696
imp 6697 89
imp 6698 89
imp 357 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 4984
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 119
imp 6672 6713
all 6714
all 6715
imp 4651 6716
* 4716 857
+ 6718 824
= 184 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 396
all 6724
all 6725
* 4340 653
+ 6727 646
s 6728
* 6729 5
s 6730
= 799 6731
imp 6732 89
all 6733
imp 6734 89
* 1 6731
+ 6736 127
= 17 6737
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
imp 6735 6742
imp 6743 89
imp 6744 89
imp 6726 6745
imp 6746 89
imp 6747 89
imp 357 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
= 59 3951
imp 6757 89
all 6758
imp 6759 89
= 1 2563
imp 1162 6761
imp 6760 6762
all 6763
imp 6764 89
imp 4915 6765
imp 6766 89
+ 3951 1
= 6768 51
imp 6769 89
all 6770
imp 6771 89
imp 6772 1175
v n18
* 5 6774
s 6775
+ 6776 1
= 6777 382
imp 6778 89
all 6779
imp 6780 89
+ 387 6775
= 142 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6781 6787
imp 6788 89
imp 376 6789
imp 1656 6790
all 6791
all 6792
imp 6793 1676
imp 6794 89
imp 6795 89
imp 357 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 1307
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
= 342 3951
imp 6810 89
all 6811
imp 6812 89
* 3951 1
= 6814 5
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 1313 6819
imp 6813 6820
imp 6821 89
imp 6809 6822
imp 6823 89
imp 6824 89
imp 2103 6825
imp 6826 89
imp 6827 89
imp 6773 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6767 6833
imp 6767 89
imp 6835 298
imp 6836 89
imp 6834 6837
imp 6838 89
imp 6839 89
imp 6756 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
= 184 6718
imp 6846 89
all 6847
imp 6848 89
imp 6849 396
all 6850
all 6851
s 6727
* 6853 5
s 6854
= 799 6855
imp 6856 89
all 6857
imp 6858 89
* 1 6855
+ 6860 127
= 17 6861
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 6859 6866
imp 6867 89
imp 6868 89
imp 6852 6869
imp 6870 89
imp 6871 89
imp 357 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6772 298
imp 1252 6790
all 6882
all 6883
imp 6884 1271
imp 6885 89
imp 6886 89
imp 357 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 1307
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 6822
imp 6901 89
imp 6902 89
imp 1291 6903
imp 6904 89
imp 6905 89
imp 6881 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6767 6911
imp 6835 299
imp 6913 89
imp 6912 6914
imp 6915 89
imp 6916 89
imp 6880 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 119
imp 6845 6923
all 6924
all 6925
imp 4845 6926
all 6927
spec 3238 646 3855
spec 6928 142 6929
spec 6717 5 6930
+ 2601 17
= 6932 646
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 1073 6937
= 5 506
imp 4642 6939
imp 6938 89
imp 4647 6941
imp 6942 89
imp 6940 6943
mp 6942 3855 3855
intro 6945
intro 6946
mp 6944 3855 6947
intro 6948
dne 6949
= 249 341
imp 6951 89
all 6952
imp 6953 89
imp 3607 253
imp 6954 6955
imp 123 253
imp 331 6957
all 6958
spec 140 51 3855
spec 6959 341 6960
spec 6956 646 6961
spec 117 51 3855
mp 6954 6962 6963
mp 2542 3855 3855
intro 6965
intro 6966
mp 2552 3855 6967
intro 6968
dne 6969
mp 2542 6964 6970
mp 4647 6950 6971
mp 1073 3855 3855
intro 6973
intro 6974
mp 6938 6972 6975
intro 6976
dne 6977
mp 1073 6931 6978
spec 6629 127 6979
spec 6580 1 6980
imp 906 6568
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
* 646 142
+ 6987 5
* 653 506
+ 6989 17
= 1 6990
imp 6944 89
imp 4642 1814
+ 6989 1
= 6994 646
imp 6995 89
imp 4651 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 4647 7001
imp 7002 89
imp 6993 7003
imp 7004 89
imp 4836 2554
* 824 646
+ 7007 1
= 7008 653
imp 7009 89
imp 4845 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 4841 7015
imp 7016 89
imp 7006 7017
imp 7018 89
imp 4836 2827
+ 3991 5
= 7021 653
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 4651 7026
imp 7027 89
imp 4841 7028
imp 7029 89
imp 7020 7030
imp 7031 89
imp 7032 6995
imp 7019 7033
= 824 0
imp 7035 299
= 249 857
imp 7037 89
all 7038
imp 7039 89
= 7 1614
imp 7041 89
all 7042
imp 7043 89
* 857 17
+ 7045 1
= 7046 824
imp 7047 89
imp 7044 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7040 7053
imp 7054 89
imp 7036 7055
imp 7056 89
imp 7035 2547
+ 4396 5
= 7059 824
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 4845 7064
imp 7065 89
imp 7040 7066
imp 7067 89
imp 7058 7068
imp 7069 89
= 4847 653
imp 7070 7071
imp 7057 7072
all 7073
= 310 857
imp 7075 89
imp 308 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 304 7081
imp 7082 89
imp 300 7083
imp 7084 89
imp 298 4322
= 1346 857
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 283 7091
imp 7092 89
imp 304 7093
imp 7094 89
imp 7086 7095
imp 7096 89
= 284 824
imp 7097 7098
imp 7085 7099
all 7100
all 7101
spec 2374 506 3855
spec 7102 646 7103
spec 7074 142 7104
spec 7034 5 7105
mp 7005 7106 3855
mp 6992 7107 3855
refl 6988
law 7109
subst 6991 6988 506 7108 7110
subst 6986 506 6988 7111 3855
mp 6493 6981 7112
mp 6240 7113 3855
subst 6292 1 6290 6451 7114
mp 6291 3855 7115
intro 7116
gen 7117
mp 6242 6289 7118
intro 7119
dne 7120
mp 6198 3855 7121
intro 7122
gen 7123
mp 6179 6196 7124
intro 7125
dne 7126
intro 7127
intro 7128
gen 7129
gen 7130
intro 7131
intro 7132
gen 7133
gen 7134
gen 7135
mp 3738 6164 7136
intro 7137
* 857 2871
= 184 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 396
all 7144
all 7145
* 653 907
s 7147
* 7148 5
s 7149
= 799 7150
imp 7151 89
all 7152
imp 7153 89
* 1 7150
+ 7155 127
= 17 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7154 7161
imp 7162 89
imp 7163 89
imp 7146 7164
imp 7165 89
imp 7166 89
imp 357 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 7175 3010
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
= 184 2871
imp 7181 89
all 7182
imp 7183 89
imp 7184 396
all 7185
all 7186
s 907
* 7188 5
s 7189
= 799 7190
imp 7191 89
all 7192
imp 7193 89
* 1 7190
+ 7195 127
= 17 7196
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 7194 7201
imp 7202 89
imp 7203 89
imp 7187 7204
imp 7205 89
imp 7206 89
imp 357 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 3693
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
+ 1 183
= 5 7221
imp 7220 7222
imp 7180 7223
all 7224
all 7225
imp 3703 7226
all 7227
* 824 0
= 184 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 396
all 7234
all 7235
* 646 0
s 7237
* 7238 5
s 7239
= 799 7240
imp 7241 89
all 7242
imp 7243 89
* 1 7240
+ 7245 127
= 17 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7244 7251
imp 7252 89
imp 7253 89
imp 7236 7254
imp 7255 89
imp 7256 89
imp 357 7257
imp 7258 89
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
all 7263
imp 7264 89
imp 7265 2129
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 2026 2156
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
+ 1 0
= 5 7276
imp 7275 7277
imp 7270 7278
all 7279
all 7280
ind 3703
= 1 5166
add0 1
law 7284
refl 7276
law 7286
subst 7283 7276 1 7285 7287
imp 2026 2129
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 2026 2947
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 4037 2351
imp 7298 7299
imp 2026 3166
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 4042 119
imp 7305 7306
all 7307
imp 7275 119
imp 7293 7309
all 7310
all 7311
spec 2166 0 3855
spec 7312 17 7313
spec 7308 5 7314
spec 7300 1 7315
imp 906 2947
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
* 17 0
mul0 17
law 7323
subst 7321 7322 0 7324 3855
mp 7293 7316 7325
mp 7275 7326 3855
subst 2351 1 7276 7288 7327
intro 7328
intro 7329
gen 7330
gen 7331
mp 7281 7282 7332
imp 3231 89
all 7334
* 1816 1614
= 184 7336
imp 7337 89
all 7338
imp 7339 89
imp 7340 396
all 7341
all 7342
s 3615
* 7344 5
s 7345
= 799 7346
imp 7347 89
all 7348
imp 7349 89
* 1 7346
+ 7351 127
= 17 7352
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7350 7357
imp 7358 89
imp 7359 89
imp 7343 7360
imp 7361 89
imp 7362 89
imp 357 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 1334
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
spec 1343 309 3855
spec 7379 127 7380
+ 5 261
= 17 7382
imp 2898 4135
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 4486 1334
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
spec 1343 127 3855
spec 7398 142 7399
+ 17 695
= 127 7401
= 907 0
imp 7403 299
= 64 1660
imp 7405 89
imp 3981 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7403 89
imp 7412 3996
imp 3990 7413
imp 7414 89
imp 7411 7415
imp 7416 89
imp 7417 89
imp 7404 7418
imp 7419 89
imp 7420 89
imp 3950 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 2553 7426
imp 4130 206
imp 7428 89
imp 7427 7429
imp 7430 89
imp 7431 89
all 7432
= 1660 0
imp 7434 299
= 64 2871
imp 7436 89
imp 1206 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 7434 89
imp 7443 1223
imp 1217 7444
imp 7445 89
imp 7442 7446
imp 7447 89
imp 7448 89
imp 7435 7449
imp 7450 89
imp 7451 89
imp 1174 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 1169 7457
imp 7458 1241
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
spec 1247 695 3855
spec 7463 506 7464
+ 127 697
= 142 7466
= 506 1
+ 25 51
+ 13 51
+ 142 907
= 7470 7471
+ 5 506
imp 4486 5565
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
* 2563 1816
= 184 7479
imp 7480 89
all 7481
imp 7482 89
imp 7483 396
all 7484
all 7485
s 3105
* 7487 5
s 7488
= 799 7489
imp 7490 89
all 7491
imp 7492 89
* 1 7489
+ 7494 127
= 17 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 7493 7500
imp 7501 89
imp 7502 89
imp 7486 7503
imp 7504 89
imp 7505 89
imp 357 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 6329
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
* 3951 2563
= 184 7520
imp 7521 89
all 7522
imp 7523 89
imp 7524 396
all 7525
all 7526
s 7336
* 7528 5
s 7529
= 799 7530
imp 7531 89
all 7532
imp 7533 89
* 1 7530
+ 7535 127
= 17 7536
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 7534 7541
imp 7542 89
imp 7543 89
imp 7527 7544
imp 7545 89
imp 7546 89
imp 357 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 4502 2554
imp 4339 4520
all 7557
all 7558
imp 7559 4375
imp 7560 89
imp 7561 89
imp 357 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 1307
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 7575 4552
imp 7576 89
imp 7577 89
imp 4335 7578
imp 7579 89
imp 7580 89
imp 7556 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 4497 7586
imp 4565 1814
imp 7588 89
imp 7587 7589
imp 7590 89
imp 7591 89
imp 7555 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 4698 4612
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
= 127 6395
imp 7602 7603
imp 7597 7604
* 4340 3951
= 184 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 396
all 7611
all 7612
s 7479
* 7614 5
s 7615
= 799 7616
imp 7617 89
all 7618
imp 7619 89
* 1 7616
+ 7621 127
= 17 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 7620 7627
imp 7628 89
imp 7629 89
imp 7613 7630
imp 7631 89
imp 7632 89
imp 357 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 4782
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
= 184 3951
imp 7647 89
all 7648
imp 7649 89
imp 7650 396
all 7651
all 7652
s 1816
* 7654 5
s 7655
= 799 7656
imp 7657 89
all 7658
imp 7659 89
* 1 7656
+ 7661 127
= 17 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7660 7667
imp 7668 89
imp 7669 89
imp 7653 7670
imp 7671 89
imp 7672 89
imp 357 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 4824
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
+ 1 653
= 5 7687
imp 7686 7688
imp 7646 7689
all 7690
spec 7691 17 3855
spec 7605 5 7692
mp 7519 7693 3855
mp 7478 7694 3855
subst 1283 17 7473 7695 4031
+ 17 646
+ 7697 5
+ 7698 51
+ 1 907
= 7699 7700
= 184 7654
imp 7702 89
all 7703
imp 7704 89
imp 7705 396
all 7706
all 7707
s 3479
* 7709 5
s 7710
= 799 7711
imp 7712 89
all 7713
imp 7714 89
* 1 7711
+ 7716 127
= 17 7717
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 7715 7722
imp 7723 89
imp 7724 89
imp 7708 7725
imp 7726 89
imp 7727 89
imp 357 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 4422
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 4502 1814
imp 2867 4520
all 7743
all 7744
imp 7745 2887
imp 7746 89
imp 7747 89
imp 357 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 1307
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 4552
imp 7762 89
imp 7763 89
imp 2907 7764
imp 7765 89
imp 7766 89
imp 7742 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 4497 7772
imp 4565 1175
imp 7774 89
imp 7773 7775
imp 7776 89
imp 7777 89
imp 4698 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
s 2563
= 184 7784
imp 7785 89
all 7786
imp 7787 89
imp 7788 396
all 7789
all 7790
s 2953
* 7792 5
s 7793
= 799 7794
imp 7795 89
all 7796
imp 7797 89
* 1 7794
+ 7799 127
= 17 7800
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 7798 7805
imp 7806 89
imp 7807 89
imp 7791 7808
imp 7809 89
imp 7810 89
imp 357 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7819 6568
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 4333 299
imp 1073 4356
all 7826
all 7827
imp 7828 1108
imp 7829 89
imp 7830 89
imp 357 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 7437
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7443 4401
imp 4395 7845
imp 7846 89
imp 7844 7847
imp 7848 89
imp 7849 89
imp 7435 7850
imp 7851 89
imp 7852 89
imp 7825 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 4328 7858
imp 4417 206
imp 7860 89
imp 7859 7861
imp 7862 89
= 142 25
imp 7863 7864
imp 7824 7865
imp 7783 7866
imp 4714 2554
imp 4339 4732
all 7869
all 7870
imp 7871 4375
imp 7872 89
imp 7873 89
imp 357 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7882 1307
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 7887 4764
imp 7888 89
imp 7889 89
imp 4335 7890
imp 7891 89
imp 7892 89
imp 7868 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 4709 7898
imp 4777 1814
imp 7900 89
imp 7899 7901
imp 7902 89
imp 7903 89
imp 7681 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
s 3951
= 184 7910
imp 7911 89
all 7912
imp 7913 89
imp 7914 396
all 7915
all 7916
s 7654
* 7918 5
s 7919
= 799 7920
imp 7921 89
all 7922
imp 7923 89
* 1 7920
+ 7925 127
= 17 7926
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 7924 7931
imp 7932 89
imp 7933 89
imp 7917 7934
imp 7935 89
imp 7936 89
imp 357 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7945 4782
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
imp 4502 299
= 2871 0
imp 7952 299
imp 1073 4520
all 7954
all 7955
imp 7956 1108
imp 7957 89
imp 7958 89
imp 357 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
= 64 3479
imp 7968 89
imp 7967 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7952 89
imp 7975 4549
imp 4543 7976
imp 7977 89
imp 7974 7978
imp 7979 89
imp 7980 89
imp 7953 7981
imp 7982 89
imp 7983 89
imp 7951 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 4497 7989
imp 4565 206
imp 7991 89
imp 7990 7992
imp 7993 89
= 5 128
imp 7994 7995
imp 7950 7996
imp 7909 7997
all 7998
= 184 4340
imp 8000 89
all 8001
imp 8002 89
imp 8003 396
all 8004
all 8005
* 7784 5
s 8007
= 799 8008
imp 8009 89
all 8010
imp 8011 89
* 1 8008
+ 8013 127
= 17 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8012 8019
imp 8020 89
imp 8021 89
imp 8006 8022
imp 8023 89
imp 8024 89
imp 357 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
imp 4874 1814
imp 2867 4892
all 8035
all 8036
imp 8037 2887
imp 8038 89
imp 8039 89
imp 357 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 1307
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 4924
imp 8054 89
imp 8055 89
imp 2907 8056
imp 8057 89
imp 8058 89
imp 8034 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 4869 8064
imp 4937 1175
imp 8066 89
imp 8065 8067
imp 8068 89
imp 8069 89
imp 8033 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
s 4340
= 184 8076
imp 8077 89
all 8078
imp 8079 89
imp 8080 396
all 8081
all 8082
s 7784
* 8084 5
s 8085
= 799 8086
imp 8087 89
all 8088
imp 8089 89
* 1 8086
+ 8091 127
= 17 8092
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
imp 8090 8097
imp 8098 89
imp 8099 89
imp 8083 8100
imp 8101 89
imp 8102 89
imp 357 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 4942
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 4714 299
= 3479 0
imp 8118 299
imp 1073 4732
all 8120
all 8121
imp 8122 1108
imp 8123 89
imp 8124 89
imp 357 8125
imp 8126 89
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
= 64 2953
imp 8134 89
imp 8133 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8118 89
imp 8141 4761
imp 4755 8142
imp 8143 89
imp 8140 8144
imp 8145 89
imp 8146 89
imp 8119 8147
imp 8148 89
imp 8149 89
imp 8117 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 4709 8155
imp 4777 206
imp 8157 89
imp 8156 8158
imp 8159 89
imp 8160 3045
imp 8116 8161
imp 8075 8162
all 8163
all 8164
= 184 4504
imp 8166 89
all 8167
imp 8168 89
imp 8169 396
all 8170
all 8171
* 7910 5
s 8173
= 799 8174
imp 8175 89
all 8176
imp 8177 89
* 1 8174
+ 8179 127
= 17 8180
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
imp 8178 8185
imp 8186 89
imp 8187 89
imp 8172 8188
imp 8189 89
imp 8190 89
imp 357 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 8199 2947
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
s 4504
= 184 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 396
all 8210
all 8211
s 7910
* 8213 5
s 8214
= 799 8215
imp 8216 89
all 8217
imp 8218 89
* 1 8215
+ 8220 127
= 17 8221
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 8219 8226
imp 8227 89
imp 8228 89
imp 8212 8229
imp 8230 89
imp 8231 89
imp 357 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 3010
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
= 2953 0
imp 8246 299
= 64 7654
imp 8248 89
imp 1644 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8246 89
imp 8255 1652
imp 1613 8256
imp 8257 89
imp 8254 8258
imp 8259 89
imp 8260 89
imp 8247 8261
imp 8262 89
imp 8263 89
imp 1943 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 2101 8269
imp 8270 3042
imp 8271 89
imp 8272 3045
imp 8245 8273
imp 8204 8274
all 8275
all 8276
all 8277
spec 3052 506 3855
spec 8278 646 8279
spec 8165 5 8280
spec 7999 127 8281
spec 7867 1 8282
mp 7478 8283 3855
mp 7741 8284 3855
mp 7431 8285 3855
refl 127
law 8287
subst 2095 127 8 8286 8288
= 7699 1
+ 1 7473
+ 51 8291
+ 8 697
+ 18 907
= 1 8294
= 8294 1
+ 51 506
+ 13 8297
+ 51 646
+ 5013 8299
= 8300 1
+ 51 7473
+ 1 8302
+ 5 249
+ 51 8
= 8304 8305
spec 34 1 3855
spec 33 51 8307
spec 8306 7473 8308
+ 5 8297
+ 1 8310
+ 17 8299
+ 5 8312
= 8313 8
+ 17 249
+ 51 25
= 8315 8316
+ 127 8
+ 5 128
= 8318 8319
all 8320
spec 34 5 3855
spec 8321 51 8322
spec 8317 506 8323
refl 8311
law 8325
subst 8314 8310 8302 8324 8326
+ 5013 1
= 8328 31
spec 23 1 3855
spec 22 5 8330
spec 8329 8297 8331
subst 8301 8311 8303 8327 8332
subst 8301 8303 8292 8309 8333
+ 13 697
+ 5013 907
= 8336 8328
= 907 1
+ 506 51
= 1808 6395
spec 15 506 3855
spec 8340 51 8341
+ 646 51
= 1 8343
= 8343 1
+ 506 0
s 8346
+ 646 0
s 8348
= 8349 208
add0 506
law 8351
refl 8347
law 8353
subst 8350 8346 506 8352 8354
addS 506 0
law 8356
subst 8345 8347 697 8355 8357
refl 8339
law 8359
subst 8344 8339 697 8358 8360
subst 8338 8339 8297 8342 8361
refl 8335
law 8363
subst 8337 697 8297 8362 8364
= 8294 7700
spec 5160 1 5161
refl 8293
law 8368
subst 8366 8 13 8367 8369
subst 8296 8335 8298 8365 8370
subst 8296 8298 8292 8334 8371
subst 8295 8293 8292 8372 8369
+ 8291 51
+ 5 7697
+ 8375 51
= 8376 1
+ 7473 51
+ 1 8378
+ 7697 51
+ 5 8380
= 8381 8
= 8380 1
+ 5 8339
+ 17 8343
= 8385 25
refl 8384
law 8387
subst 8386 8339 8297 8342 8388
+ 7697 1
+ 17 1808
= 8390 8391
= 174 8318
all 8393
spec 23 5 3855
spec 8394 506 8395
spec 8392 51 8396
subst 8383 8384 8310 8389 8397
subst 8383 8310 8302 8324 8398
refl 8379
law 8400
subst 8382 8378 8302 8399 8401
+ 8375 1
+ 5 8390
= 8403 8404
spec 22 7473 8330
spec 8405 51 8406
subst 8377 8379 8303 8402 8407
subst 8377 8303 8292 8309 8408
= 7699 3469
+ 7473 1
= 7698 1
+ 5 6345
spec 8321 1 8322
spec 32 506 8414
+ 5 1708
+ 646 5
+ 17 8417
= 8418 25
spec 8340 1 8341
refl 8416
law 8421
subst 8419 1708 6345 8420 8422
spec 8392 1 8396
subst 8412 8416 8413 8423 8424
subst 8412 8413 8291 8415 8425
+ 8411 51
refl 8427
law 8428
subst 8410 8411 8291 8426 8429
subst 8290 8374 8292 8409 8430
subst 8290 8292 8293 8373 8431
subst 7701 8 127 8289 8432
subst 7472 7473 17 7696 8433
* 2563 7654
= 184 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 396
all 8440
all 8441
s 3480
* 8443 5
s 8444
= 799 8445
imp 8446 89
all 8447
imp 8448 89
* 1 8445
+ 8450 127
= 17 8451
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 8449 8456
imp 8457 89
imp 8458 89
imp 8442 8459
imp 8460 89
imp 8461 89
imp 357 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 4333 4642
imp 4668 4356
all 8472
all 8473
imp 8474 4687
imp 8475 89
imp 8476 89
imp 357 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 1307
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8490 4404
imp 8491 89
imp 8492 89
imp 6532 8493
imp 8494 89
imp 8495 89
imp 8471 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 4328 8501
imp 4417 2554
imp 8503 89
imp 8502 8504
imp 8505 89
imp 8506 89
imp 8470 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
* 3951 7784
= 184 8513
imp 8514 89
all 8515
imp 8516 89
imp 8517 396
all 8518
all 8519
* 1816 2953
s 8521
* 8522 5
s 8523
= 799 8524
imp 8525 89
all 8526
imp 8527 89
* 1 8524
+ 8529 127
= 17 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8528 8535
imp 8536 89
imp 8537 89
imp 8520 8538
imp 8539 89
imp 8540 89
imp 357 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 4502 4836
imp 299 4836
imp 7650 4520
all 8552
all 8553
imp 8554 7670
imp 8555 89
imp 8556 89
imp 357 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 1307
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 4552
imp 8571 89
imp 8572 89
imp 8551 8573
imp 8574 89
imp 8575 89
imp 8550 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 4497 8581
imp 4565 4642
imp 8583 89
imp 8582 8584
imp 8585 89
imp 8586 89
imp 8549 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
+ 128 51
= 506 8593
imp 7863 8594
imp 7597 8595
imp 8592 8596
* 4340 7910
= 184 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 396
all 8603
all 8604
s 8435
* 8606 5
s 8607
= 799 8608
imp 8609 89
all 8610
imp 8611 89
* 1 8608
+ 8613 127
= 17 8614
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 8612 8619
imp 8620 89
imp 8621 89
imp 8605 8622
imp 8623 89
imp 8624 89
imp 357 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 4714 7035
imp 299 7035
imp 8003 4732
all 8636
all 8637
imp 8638 8022
imp 8639 89
imp 8640 89
imp 357 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 1307
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 4764
imp 8655 89
imp 8656 89
imp 8635 8657
imp 8658 89
imp 8659 89
imp 8634 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 4709 8665
imp 4777 4836
imp 8667 89
imp 8666 8668
imp 8669 89
imp 8670 89
imp 8633 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
= 646 3593
imp 7994 8677
imp 7646 8678
imp 8676 8679
all 8680
* 4504 8076
= 184 8682
imp 8683 89
all 8684
imp 8685 89
imp 8686 396
all 8687
all 8688
s 8513
* 8690 5
s 8691
= 799 8692
imp 8693 89
all 8694
imp 8695 89
* 1 8692
+ 8697 127
= 17 8698
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 8696 8703
imp 8704 89
imp 8705 89
imp 8689 8706
imp 8707 89
imp 8708 89
imp 357 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 8070
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
* 4504 4340
= 184 8723
imp 8724 89
all 8725
imp 8726 89
imp 8727 396
all 8728
all 8729
s 7520
* 8731 5
s 8732
= 799 8733
imp 8734 89
all 8735
imp 8736 89
* 1 8733
+ 8738 127
= 17 8739
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 8737 8744
imp 8745 89
imp 8746 89
imp 8730 8747
imp 8748 89
imp 8749 89
imp 357 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8758 4942
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8160 3594
imp 8763 8764
imp 8722 8765
all 8766
all 8767
* 4716 3479
= 184 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 396
all 8774
all 8775
* 4340 1660
s 8777
* 8778 5
s 8779
= 799 8780
imp 8781 89
all 8782
imp 8783 89
* 1 8780
+ 8785 127
= 17 8786
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
imp 8784 8791
imp 8792 89
imp 8793 89
imp 8776 8794
imp 8795 89
imp 8796 89
imp 357 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 6772 1814
imp 2867 6790
all 8807
all 8808
imp 8809 2887
imp 8810 89
imp 8811 89
imp 357 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
imp 8820 1307
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 6822
imp 8826 89
imp 8827 89
imp 2907 8828
imp 8829 89
imp 8830 89
imp 8806 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 6767 8836
imp 6835 1175
imp 8838 89
imp 8837 8839
imp 8840 89
imp 8841 89
imp 8805 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 6880 6840
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
imp 4874 299
imp 1073 4892
all 8854
all 8855
imp 8856 1108
imp 8857 89
imp 8858 89
imp 357 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8867 3567
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 3573 4921
imp 4915 8873
imp 8874 89
imp 8872 8875
imp 8876 89
imp 8877 89
imp 3565 8878
imp 8879 89
imp 8880 89
imp 8853 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 4869 8886
imp 4937 206
imp 8888 89
imp 8887 8889
imp 8890 89
imp 8891 3594
imp 8852 8892
imp 8847 8893
all 8894
all 8895
all 8896
imp 4328 8897
spec 3602 646 3855
spec 8898 506 8899
mp 2553 8900 3855
spec 8768 142 8901
spec 8681 17 8902
spec 8597 1 8903
mp 8512 8904 3855
mp 7519 8905 3855
mp 7431 8906 3855
subst 7468 7469 7466 8434 8907
mp 7467 3855 8908
intro 8909
gen 8910
mp 7433 7465 8911
intro 8912
dne 8913
mp 7402 3855 8914
intro 8915
gen 8916
mp 7390 7400 8917
intro 8918
dne 8919
mp 7383 3855 8920
intro 8921
gen 8922
mp 7335 7381 8923
intro 8924
dne 8925
intro 8926
intro 8927
gen 8928
gen 8929
intro 8930
gen 8931
mp 7228 7333 8932
intro 8933
gen 8934
mp 3706 7138 8935
intro 8936
= 506 208
imp 8938 89
all 8939
spec 254 142 3855
spec 6956 142 6961
mp 6954 8942 6963
mp 1613 3855 3855
intro 8944
intro 8945
mp 2904 3855 8946
intro 8947
dne 8948
mp 1613 8943 8949
mp 4233 8941 8950
+ 18 51
= 127 8952
+ 7479 653
= 184 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 396
all 8959
all 8960
+ 3105 506
s 8962
* 8963 5
s 8964
= 799 8965
imp 8966 89
all 8967
imp 8968 89
* 1 8965
+ 8970 127
= 17 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 8969 8976
imp 8977 89
imp 8978 89
imp 8961 8979
imp 8980 89
imp 8981 89
imp 357 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 4464
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
+ 7520 824
= 184 8998
imp 8999 89
all 9000
imp 9001 89
imp 9002 396
all 9003
all 9004
+ 7336 646
s 9006
* 9007 5
s 9008
= 799 9009
imp 9010 89
all 9011
imp 9012 89
* 1 9009
+ 9014 127
= 17 9015
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 9013 9020
imp 9021 89
imp 9022 89
imp 9005 9023
imp 9024 89
imp 9025 89
imp 357 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 1334
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
+ 2657 1
spec 1343 9043 3855
spec 9042 506 9044
+ 2654 51
= 142 9046
= 3488 0
imp 9048 299
= 64 7139
imp 9050 89
imp 7839 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9048 89
imp 9057 4401
imp 4395 9058
imp 9059 89
imp 9056 9060
imp 9061 89
imp 9062 89
imp 9049 9063
imp 9064 89
imp 9065 89
imp 7825 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 4328 9071
imp 9072 7861
imp 9073 89
imp 9074 89
all 9075
= 7139 0
imp 9077 299
= 64 3480
imp 9079 89
imp 1206 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9077 89
imp 9086 1223
imp 1217 9087
imp 9088 89
imp 9085 9089
imp 9090 89
imp 9091 89
imp 9078 9092
imp 9093 89
imp 9094 89
imp 1174 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 1169 9100
imp 9101 1241
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
* 646 697
spec 1247 9107 3855
spec 9106 646 9108
+ 142 127
+ 9110 51
= 506 9111
= 646 1
+ 506 142
+ 9114 51
= 13 9115
imp 7555 6568
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9034 4570
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
+ 7606 857
= 184 9127
imp 9128 89
all 9129
imp 9130 89
imp 9131 396
all 9132
all 9133
s 8954
* 9135 5
s 9136
= 799 9137
imp 9138 89
all 9139
imp 9140 89
* 1 9137
+ 9142 127
= 17 9143
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
imp 9141 9148
imp 9149 89
imp 9150 89
imp 9134 9151
imp 9152 89
imp 9153 89
imp 357 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 4714 1814
imp 2867 4732
all 9164
all 9165
imp 9166 2887
imp 9167 89
imp 9168 89
imp 357 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 9177 1307
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 4764
imp 9183 89
imp 9184 89
imp 2907 9185
imp 9186 89
imp 9187 89
imp 9163 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 4709 9193
imp 4777 1175
imp 9195 89
imp 9194 9196
imp 9197 89
imp 9198 89
imp 9162 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 7641 4824
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 9209 2351
imp 9204 9210
+ 8723 1614
= 184 9212
imp 9213 89
all 9214
imp 9215 89
imp 9216 396
all 9217
all 9218
s 8998
* 9220 5
s 9221
= 799 9222
imp 9223 89
all 9224
imp 9225 89
* 1 9222
+ 9227 127
= 17 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 9226 9233
imp 9234 89
imp 9235 89
imp 9219 9236
imp 9237 89
imp 9238 89
imp 357 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 9247 4942
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 8758 4984
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 119
imp 9252 9258
all 9259
= 799 824
imp 9261 89
all 9262
imp 9263 89
* 4716 4504
+ 9265 824
= 184 9266
imp 9267 89
all 9268
imp 9269 89
imp 9270 396
all 9271
all 9272
+ 7606 646
s 9274
* 9275 5
s 9276
= 799 9277
imp 9278 89
all 9279
imp 9280 89
* 1 9277
+ 9282 127
= 17 9283
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
imp 9281 9288
imp 9289 89
imp 9290 89
imp 9273 9291
imp 9292 89
imp 9293 89
imp 357 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9302 6840
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
= 184 9265
imp 9308 89
all 9309
imp 9310 89
imp 9311 396
all 9312
all 9313
s 7606
* 9315 5
s 9316
= 799 9317
imp 9318 89
all 9319
imp 9320 89
* 1 9317
+ 9322 127
= 17 9323
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
imp 9321 9328
imp 9329 89
imp 9330 89
imp 9314 9331
imp 9332 89
imp 9333 89
imp 357 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 6917
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 119
imp 9307 9348
all 9349
all 9350
imp 4845 9351
* 4876 857
+ 9353 824
= 184 9354
imp 9355 89
all 9356
imp 9357 89
imp 9358 396
all 9359
all 9360
* 4504 653
+ 9362 646
s 9363
* 9364 5
s 9365
= 799 9366
imp 9367 89
all 9368
imp 9369 89
* 1 9366
+ 9371 127
= 17 9372
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 9370 9377
imp 9378 89
imp 9379 89
imp 9361 9380
imp 9381 89
imp 9382 89
imp 357 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
all 9389
imp 9390 89
= 59 4340
imp 9392 89
all 9393
imp 9394 89
= 1 3951
imp 1162 9396
imp 9395 9397
all 9398
imp 9399 89
imp 6813 9400
imp 9401 89
+ 4340 1
= 9403 51
imp 9404 89
all 9405
imp 9406 89
imp 9407 1175
v n19
* 5 9409
s 9410
+ 9411 1
= 9412 382
imp 9413 89
all 9414
imp 9415 89
+ 387 9410
= 142 9417
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 9416 9422
imp 9423 89
imp 376 9424
imp 1656 9425
all 9426
all 9427
imp 9428 1676
imp 9429 89
imp 9430 89
imp 357 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9439 1307
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
= 342 4340
imp 9445 89
all 9446
imp 9447 89
* 4340 1
= 9449 5
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
imp 1313 9454
imp 9448 9455
imp 9456 89
imp 9444 9457
imp 9458 89
imp 9459 89
imp 2103 9460
imp 9461 89
imp 9462 89
imp 9408 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9402 9468
imp 9402 89
imp 9470 298
imp 9471 89
imp 9469 9472
imp 9473 89
imp 9474 89
imp 9391 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
= 184 9353
imp 9481 89
all 9482
imp 9483 89
imp 9484 396
all 9485
all 9486
s 9362
* 9488 5
s 9489
= 799 9490
imp 9491 89
all 9492
imp 9493 89
* 1 9490
+ 9495 127
= 17 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 9494 9501
imp 9502 89
imp 9503 89
imp 9487 9504
imp 9505 89
imp 9506 89
imp 357 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9407 298
imp 1252 9425
all 9517
all 9518
imp 9519 1271
imp 9520 89
imp 9521 89
imp 357 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 9530 1307
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 9457
imp 9536 89
imp 9537 89
imp 1291 9538
imp 9539 89
imp 9540 89
imp 9516 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9402 9546
imp 9470 299
imp 9548 89
imp 9547 9549
imp 9550 89
imp 9551 89
imp 9515 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9557 119
imp 9480 9558
all 9559
all 9560
imp 7044 9561
all 9562
spec 3238 653 3855
spec 9563 646 9564
spec 9352 17 9565
refl 653
law 9567
subst 4322 653 183 3855 9568
spec 107 183 3855
subst 5118 183 653 9569 9570
mp 9264 9566 9571
spec 9260 5 9572
spec 9211 142 9573
mp 9126 9574 3855
mp 9121 9575 3855
subst 1163 5 142 9576 5317
= 1708 9115
+ 127 51
imp 7434 1814
imp 6307 7437
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 9585 7847
imp 9586 89
imp 9587 89
imp 9580 9588
imp 9589 89
imp 9590 89
imp 6293 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9077 298
imp 4590 9080
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9086 4549
imp 4543 9603
imp 9604 89
imp 9602 9605
imp 9606 89
imp 9607 89
imp 9597 9608
imp 9609 89
imp 9610 89
imp 4576 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 7989 3470
imp 9616 9617
= 3480 0
imp 9619 298
= 64 8521
imp 9621 89
imp 4802 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 9619 89
imp 9628 4761
imp 4755 9629
imp 9630 89
imp 9627 9631
imp 9632 89
imp 9633 89
imp 9620 9634
imp 9635 89
imp 9636 89
imp 4788 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 8155 3470
imp 9642 9643
all 9644
* 1816 127
= 9646 0
imp 9647 298
* 2563 142
= 64 9649
imp 9650 89
imp 4962 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 9647 89
imp 9657 4921
imp 4915 9658
imp 9659 89
imp 9656 9660
imp 9661 89
imp 9662 89
imp 9648 9663
imp 9664 89
imp 9665 89
imp 4948 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
imp 8867 1208
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
imp 1218 4921
imp 4915 9677
imp 9678 89
imp 9676 9679
imp 9680 89
imp 9681 89
imp 1176 9682
imp 9683 89
imp 9684 89
imp 8853 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 3470
imp 9671 9691
all 9692
all 9693
imp 207 9694
imp 4395 9695
spec 3477 653 3855
spec 9696 907 9697
mp 3990 3855 3855
intro 9699
intro 9700
mp 4327 3855 9701
intro 9702
dne 9703
mp 3990 9698 9704
= 0 907
= 249 1660
imp 9707 89
all 9708
imp 9709 89
imp 253 5263
spec 204 0 3855
spec 9711 907 9712
spec 259 646 3855
mp 9710 9713 9714
= 1 1660
refl 907
law 9717
subst 9716 907 0 3855 9718
mp 9706 9715 9719
intro 9720
mp 7412 9705 9721
spec 9645 1 9722
spec 9618 127 9723
mp 9072 3855 3855
intro 9725
intro 9726
mp 9073 3855 9727
intro 9728
dne 9729
mp 4328 9730 3855
mp 9071 9724 9731
imp 4328 9596
imp 9733 6326
mp 9733 3855 3855
intro 9735
intro 9736
mp 9734 3855 9737
intro 9738
dne 9739
mp 4328 9740 3855
mp 9596 9732 9741
subst 3608 1 9579 9742 5574
+ 142 51
+ 506 9744
= 9745 1
+ 51 5039
= 1 9115
= 9115 1
+ 5039 51
+ 142 506
+ 9751 51
= 9752 1
+ 51 142
+ 127 9754
+ 142 249
+ 51 143
= 9756 9757
+ 506 8
= 9759 8416
all 9760
spec 34 127 3855
spec 9761 51 9762
spec 9758 142 9763
+ 127 9744
+ 142 8339
= 9766 143
= 1708 6345
spec 15 142 3855
spec 9768 51 9769
refl 9765
law 9771
subst 9767 9744 9754 9770 9772
+ 9751 1
+ 142 1708
= 9774 9775
+ 613 1
= 9777 9759
all 9778
spec 23 127 3855
spec 9779 142 9780
spec 9776 51 9781
subst 9753 9765 9755 9773 9782
subst 9753 9755 9747 9764 9783
= 9115 3469
spec 9768 127 9769
refl 9111
law 9787
subst 9785 9110 5039 9786 9788
subst 9749 9750 9747 9784 9789
subst 9748 9111 9747 9790 9788
+ 51 127
+ 142 9792
+ 506 9754
= 9794 1
+ 51 9110
+ 51 9114
= 9797 249
refl 9796
law 9799
subst 9798 9110 5039 9786 9800
+ 506 249
+ 51 1708
= 9802 9803
+ 646 8
+ 5 1808
= 9805 9806
all 9807
spec 34 142 3855
spec 9808 51 9809
spec 9804 127 9810
subst 9795 9796 9747 9801 9811
= 9745 1708
+ 1 142
= 143 9814
spec 15 127 3855
spec 9815 51 9816
+ 142 9579
refl 9818
law 9819
subst 9813 9579 9792 9817 9820
subst 9746 9793 9747 9812 9821
subst 9746 9747 9111 9791 9822
subst 9578 9579 1 9743 9823
subst 9116 142 5 9577 9824
+ 3114 127
s 9826
= 9827 0
imp 9828 299
+ 3615 142
s 9830
= 64 9831
imp 9832 89
imp 7839 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9828 89
imp 9839 4401
imp 4395 9840
imp 9841 89
imp 9838 9842
imp 9843 89
imp 9844 89
imp 9829 9845
imp 9846 89
imp 9847 89
imp 7825 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 4328 9853
imp 9854 7861
imp 9855 89
= 184 9220
imp 9857 89
all 9858
imp 9859 89
imp 9860 396
all 9861
all 9862
s 9007
* 9864 5
s 9865
= 799 9866
imp 9867 89
all 9868
imp 9869 89
* 1 9866
+ 9871 127
= 17 9872
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
imp 9870 9877
imp 9878 89
imp 9879 89
imp 9863 9880
imp 9881 89
imp 9882 89
imp 357 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
imp 9891 8587
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
s 9127
= 184 9897
imp 9898 89
all 9899
imp 9900 89
imp 9901 396
all 9902
all 9903
s 9135
* 9905 5
s 9906
= 799 9907
imp 9908 89
all 9909
imp 9910 89
* 1 9907
+ 9912 127
= 17 9913
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
imp 9911 9918
imp 9919 89
imp 9920 89
imp 9904 9921
imp 9922 89
imp 9923 89
imp 357 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 9932 8671
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
= 9831 0
imp 9938 299
= 64 8963
imp 9940 89
imp 7967 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9938 89
imp 9947 4549
imp 4543 9948
imp 9949 89
imp 9946 9950
imp 9951 89
imp 9952 89
imp 9939 9953
imp 9954 89
imp 9955 89
imp 7951 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 4497 9961
imp 9962 7992
imp 9963 89
= 646 25
imp 9964 9965
imp 9937 9966
imp 9204 9967
imp 4874 2554
imp 4339 4892
all 9970
all 9971
imp 9972 4375
imp 9973 89
imp 9974 89
imp 357 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9983 1307
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 4924
imp 9989 89
imp 9990 89
imp 4335 9991
imp 9992 89
imp 9993 89
imp 9969 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 4869 9999
imp 4937 1814
imp 10001 89
imp 10000 10002
imp 10003 89
imp 10004 89
imp 9247 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
s 9212
= 184 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 396
all 10016
all 10017
s 9220
* 10019 5
s 10020
= 799 10021
imp 10022 89
all 10023
imp 10024 89
* 1 10021
+ 10026 127
= 17 10027
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 10025 10032
imp 10033 89
imp 10034 89
imp 10018 10035
imp 10036 89
imp 10037 89
imp 357 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 10046 4942
imp 10047 89
imp 10048 89
all 10049
imp 10050 89
= 8963 0
imp 10052 299
= 64 9007
imp 10054 89
imp 8133 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
imp 10052 89
imp 10061 4761
imp 4755 10062
imp 10063 89
imp 10060 10064
imp 10065 89
imp 10066 89
imp 10053 10067
imp 10068 89
imp 10069 89
imp 8117 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
imp 4709 10075
imp 10076 8158
imp 10077 89
imp 10078 7995
imp 10051 10079
imp 10010 10080
all 10081
+ 9265 1816
= 184 10083
imp 10084 89
all 10085
imp 10086 89
imp 10087 396
all 10088
all 10089
* 9897 5
s 10091
= 799 10092
imp 10093 89
all 10094
imp 10095 89
* 1 10092
+ 10097 127
= 17 10098
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
imp 10096 10103
imp 10104 89
imp 10105 89
imp 10090 10106
imp 10107 89
imp 10108 89
imp 357 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 10117 8842
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
s 10083
= 184 10123
imp 10124 89
all 10125
imp 10126 89
imp 10127 396
all 10128
all 10129
s 9897
* 10131 5
s 10132
= 799 10133
imp 10134 89
all 10135
imp 10136 89
* 1 10133
+ 10138 127
= 17 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 10137 10144
imp 10145 89
imp 10146 89
imp 10130 10147
imp 10148 89
imp 10149 89
imp 357 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 6840
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
= 9007 0
imp 10164 299
= 64 9135
imp 10166 89
imp 8867 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10164 89
imp 10173 4921
imp 4915 10174
imp 10175 89
imp 10172 10176
imp 10177 89
imp 10178 89
imp 10165 10179
imp 10180 89
imp 10181 89
imp 8853 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 4869 10187
imp 10188 8889
imp 10189 89
imp 10190 3045
imp 10163 10191
imp 10122 10192
all 10193
all 10194
* 4876 4716
+ 10196 2563
= 184 10197
imp 10198 89
all 10199
imp 10200 89
imp 10201 396
all 10202
all 10203
* 10011 5
s 10205
= 799 10206
imp 10207 89
all 10208
imp 10209 89
* 1 10206
+ 10211 127
= 17 10212
imp 10213 89
all 10214
imp 10215 89
imp 10216 89
imp 10210 10217
imp 10218 89
imp 10219 89
imp 10204 10220
imp 10221 89
imp 10222 89
imp 357 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10231 2947
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
s 10197
= 184 10237
imp 10238 89
all 10239
imp 10240 89
imp 10241 396
all 10242
all 10243
s 10011
* 10245 5
s 10246
= 799 10247
imp 10248 89
all 10249
imp 10250 89
* 1 10247
+ 10252 127
= 17 10253
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
imp 10251 10258
imp 10259 89
imp 10260 89
imp 10244 10261
imp 10262 89
imp 10263 89
imp 357 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
all 10270
imp 10271 89
imp 10272 3010
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
= 9135 0
imp 10278 299
= 64 9220
imp 10280 89
imp 1644 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10278 89
imp 10287 1652
imp 1613 10288
imp 10289 89
imp 10286 10290
imp 10291 89
imp 10292 89
imp 10279 10293
imp 10294 89
imp 10295 89
imp 1943 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 2101 10301
imp 10302 3042
imp 10303 89
imp 10304 3045
imp 10277 10305
imp 10236 10306
all 10307
all 10308
all 10309
+ 3623 17
spec 3052 10311 3855
spec 10310 653 10312
spec 10195 5 10313
spec 10082 506 10314
spec 9968 1 10315
mp 9126 10316 3855
imp 906 8671
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
s 10311
= 1 9827
* 1 653
+ 10325 127
s 10326
* 1 1660
= 10327 10328
* 261 653
+ 10330 127
s 10331
= 10332 1
* 17 646
+ 10334 646
+ 17 10335
+ 51 10336
* 183 907
* 261 1660
= 1 10339
= 10339 1
+ 51 17
* 10342 8299
+ 51 653
* 9792 10344
= 10345 1
+ 17 10334
+ 8299 10347
* 127 653
+ 127 10349
+ 10344 10350
= 10351 1
+ 646 10347
+ 51 10353
+ 653 10350
+ 51 10355
= 10356 249
= 10355 1
+ 646 10334
+ 17 10359
+ 653 10349
+ 127 10361
= 10362 128
= 2556 7687
spec 15 646 3855
spec 10364 10334 10365
refl 10360
law 10367
subst 10363 10359 10335 10366 10368
+ 653 128
+ 127 2556
= 10370 10371
+ 824 8
+ 5 3945
= 10373 10374
all 10375
spec 34 646 3855
spec 10376 17 10377
spec 10372 10334 10378
subst 10358 10360 10336 10369 10379
refl 10354
law 10381
subst 10357 10353 10336 10380 10382
+ 10344 1
+ 51 2556
= 10384 10385
+ 5156 1
= 10387 8305
all 10388
spec 23 51 3855
spec 10389 646 10390
spec 10386 10347 10391
subst 10352 10354 10337 10383 10392
* 51 8299
* 17 8299
+ 10394 10395
* 51 10344
* 127 10344
+ 10397 10398
= 10399 1
+ 8299 10395
+ 10344 10398
= 10402 10384
= 10398 1
* 17 51
+ 10405 10334
* 127 51
+ 10407 10349
+ 1 10349
= 10408 10409
spec 53 17 3855
refl 10406
law 10412
subst 10410 10405 17 10411 10413
* 127 249
+ 10407 420
= 10415 10416
* 142 8
+ 2273 1132
= 10418 10419
all 10420
spec 74 17 3855
spec 10421 51 10422
spec 10417 646 10423
subst 10404 10406 10347 10414 10424
refl 10401
law 10426
subst 10403 10395 10347 10425 10427
+ 1 10398
= 10399 10429
= 10397 1
* 51 51
* 51 646
+ 10432 10433
* 51 653
+ 10432 10435
= 10436 1
+ 51 10433
+ 51 10435
= 10439 249
spec 56 646 3855
refl 10438
law 10442
subst 10440 10433 646 10441 10443
+ 1 10435
= 10436 10445
spec 56 51 3855
refl 10434
law 10448
subst 10446 10432 51 10447 10449
subst 10437 10438 8299 10444 10450
* 51 249
+ 10432 55
= 10452 10453
* 51 8
+ 343 55
= 10455 10456
all 10457
spec 74 51 3855
spec 10458 51 10459
spec 10454 646 10460
subst 10431 10434 8299 10451 10461
refl 10396
law 10463
subst 10430 10394 8299 10462 10464
subst 10400 10401 10348 10428 10465
* 9792 1
+ 55 420
= 10467 10468
spec 5427 17 5428
spec 10469 8299 10470
subst 10346 10396 10348 10466 10471
subst 10346 10348 10337 10393 10472
* 10342 907
* 9792 1660
= 10475 10467
= 1660 1
spec 10364 51 10365
+ 653 51
= 1 10479
= 10479 1
+ 653 0
s 10482
= 10483 208
add0 646
law 10485
refl 8349
law 10487
subst 10484 8348 646 10486 10488
addS 646 0
law 10490
subst 10481 8349 907 10489 10491
refl 8343
law 10493
subst 10480 8343 907 10492 10494
subst 10477 8343 8299 10478 10495
refl 10474
law 10497
subst 10476 907 8299 10496 10498
= 10339 10328
= 261 1
= 128 3397
spec 15 17 3855
spec 10502 51 10503
= 1 9579
= 9579 1
+ 127 0
s 10507
= 10508 208
add0 17
law 10510
refl 5169
law 10512
subst 10509 5168 17 10511 10513
addS 17 0
law 10515
subst 10506 5169 183 10514 10516
refl 5163
law 10518
subst 10505 5163 183 10517 10519
subst 10501 5163 10342 10504 10520
refl 10338
law 10522
subst 10500 183 10342 10521 10523
subst 10341 10474 10343 10499 10524
subst 10341 10343 10337 10473 10525
subst 10340 10338 10337 10526 10523
+ 10336 51
+ 10349 653
+ 127 10529
+ 10530 51
= 10531 1
+ 51 10335
+ 17 10533
+ 127 249
+ 51 128
= 10535 10536
+ 142 8
+ 5 143
= 10538 10539
all 10540
spec 34 17 3855
spec 10541 51 10542
spec 10537 10335 10543
+ 10335 51
+ 17 10545
+ 10529 51
+ 127 10547
= 10548 128
= 10547 1
+ 10334 8299
+ 10349 249
+ 10349 1
+ 51 10553
= 10552 10554
* 142 824
+ 10556 8
+ 10556 1
+ 5 10558
= 10557 10559
all 10560
spec 34 10334 3855
spec 10561 51 10562
spec 10555 646 10563
+ 10334 8343
+ 10349 10479
= 10566 10553
refl 10565
law 10568
subst 10567 8343 8299 10478 10569
+ 10529 1
+ 10349 2556
= 10571 10572
+ 10556 5
+ 10574 1
= 10575 10557
all 10576
spec 23 10334 3855
spec 10577 646 10578
spec 10573 51 10579
subst 10550 10565 10551 10570 10580
subst 10550 10551 10533 10564 10581
refl 10546
law 10583
subst 10549 10545 10533 10582 10584
+ 10530 1
+ 127 10571
= 10586 10587
+ 5070 1
= 10589 10538
all 10590
spec 23 17 3855
spec 10591 10335 10592
spec 10588 51 10593
subst 10532 10546 10534 10585 10594
subst 10532 10534 10337 10544 10595
s 10336
= 1 10531
+ 10336 0
s 10599
+ 10530 0
s 10601
= 10602 208
add0 10336
law 10604
refl 10600
law 10606
subst 10603 10599 10336 10605 10607
addS 10336 0
law 10609
subst 10532 10600 10597 10608 10610
refl 10528
law 10612
subst 10598 10528 10597 10611 10613
= 10332 208
+ 647 17
= 10331 1
+ 10335 17
+ 10529 127
= 10619 1
+ 10334 7697
+ 10349 128
+ 127 10553
= 10622 10623
spec 10561 17 10562
spec 10624 646 10625
+ 646 17
+ 10334 10627
+ 653 127
+ 10349 10629
= 10630 10553
spec 10364 17 10365
refl 10628
law 10633
subst 10631 10627 7697 10632 10634
spec 10573 17 10579
subst 10620 10628 10621 10635 10636
subst 10620 10621 10336 10626 10637
= 10331 3397
= 10330 1
* 10342 646
* 9792 653
= 10642 1
+ 10433 10334
+ 10435 10349
= 10645 10409
refl 10644
law 10647
subst 10646 10433 646 10441 10648
spec 10469 646 10470
subst 10643 10644 10359 10649 10650
subst 10643 10359 10335 10366 10651
= 10330 10325
refl 647
law 10654
subst 10653 183 10342 10521 10655
subst 10640 10641 10335 10652 10656
refl 10616
law 10658
subst 10639 647 10335 10657 10659
subst 10617 10618 10336 10638 10660
s 10616
refl 10662
law 10663
subst 10615 10616 10336 10661 10664
subst 10333 10597 10528 10614 10665
subst 10333 10528 10337 10596 10666
subst 10333 10337 10338 10527 10667
subst 10329 183 653 9569 10668
refl 10323
law 10670
subst 10324 10323 7147 10669 10671
subst 10322 7147 10323 10672 3855
mp 9896 10317 10673
subst 4611 7147 10323 10672 3855
mp 9856 10674 10675
subst 9113 8 9111 9825 10676
mp 9112 3855 10677
intro 10678
gen 10679
mp 9076 9109 10680
intro 10681
dne 10682
mp 9047 3855 10683
intro 10684
gen 10685
mp 8997 9045 10686
intro 10687
dne 10688
mp 8953 3855 10689
intro 10690
gen 10691
mp 8940 8951 10692
intro 10693
dne 10694
intro 10695
intro 10696
intro 10697
gen 10698
gen 10699
gen 10700
intro 10701
gen 10702
gen 10703
mp 3603 8937 10704
intro 10705
imp 3413 1192
all 10707
all 10708
= 6121 3418
imp 10710 89
all 10711
imp 10712 89
+ 3423 646
= 17 10714
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
imp 10713 10719
imp 10720 89
imp 10721 89
imp 10709 10722
imp 10723 89
imp 10724 89
imp 357 10725
imp 10726 89
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
imp 3413 1089
all 10734
all 10735
= 6135 3418
imp 10737 89
all 10738
imp 10739 89
+ 3423 653
= 17 10741
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 10740 10746
imp 10747 89
imp 10748 89
imp 10736 10749
imp 10750 89
imp 10751 89
imp 357 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 1846 2737
imp 10761 89
imp 10762 89
all 10763
imp 10764 89
imp 2706 1903
imp 1857 10766
imp 10767 89
imp 10765 10768
imp 10769 89
imp 10770 89
imp 2735 10771
imp 10772 89
imp 10773 89
imp 1813 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
= 17 3469
imp 2170 10780
imp 10779 10781
imp 10760 10782
imp 3413 1630
all 10784
all 10785
+ 2871 1
= 10787 3418
imp 10788 89
all 10789
imp 10790 89
+ 3423 824
= 17 10792
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 10791 10797
imp 10798 89
imp 10799 89
imp 10786 10800
imp 10801 89
imp 10802 89
imp 357 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
= 2698 0
imp 10812 298
= 64 3623
imp 10814 89
imp 2632 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
imp 10812 89
imp 10821 2642
imp 2542 10822
imp 10823 89
imp 10820 10824
imp 10825 89
imp 10826 89
imp 10813 10827
imp 10828 89
imp 10829 89
imp 2618 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 3396 3470
imp 10835 10836
imp 10811 10837
all 10838
imp 3413 1832
all 10840
all 10841
= 3330 3418
imp 10843 89
all 10844
imp 10845 89
+ 3423 506
= 17 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 10846 10852
imp 10853 89
imp 10854 89
imp 10842 10855
imp 10856 89
imp 10857 89
imp 357 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
all 10864
imp 10865 89
* 127 646
= 10867 0
imp 10868 298
* 142 653
= 64 10870
imp 10871 89
imp 4109 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10868 89
imp 10878 3996
imp 3990 10879
imp 10880 89
imp 10877 10881
imp 10882 89
imp 10883 89
imp 10869 10884
imp 10885 89
imp 10886 89
imp 4095 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 4642 299
= 64 653
imp 10894 89
imp 3981 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 4642 89
imp 10901 3996
imp 3990 10902
imp 10903 89
imp 10900 10904
imp 10905 89
imp 10906 89
imp 10893 10907
imp 10908 89
imp 10909 89
imp 3950 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 10915 3470
imp 10892 10916
imp 10866 10917
all 10918
all 10919
imp 2621 3343
imp 10921 89
imp 10922 89
imp 357 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
= 10349 0
imp 10932 298
= 64 10556
imp 10934 89
imp 4442 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 10932 89
imp 10941 4401
imp 4395 10942
imp 10943 89
imp 10940 10944
imp 10945 89
imp 10946 89
imp 10933 10947
imp 10948 89
imp 10949 89
imp 4428 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 4836 299
= 64 824
imp 10957 89
imp 7839 10958
imp 10959 89
imp 10960 89
all 10961
imp 10962 89
imp 4836 89
imp 10964 4401
imp 4395 10965
imp 10966 89
imp 10963 10967
imp 10968 89
imp 10969 89
imp 10956 10970
imp 10971 89
imp 10972 89
imp 7825 10973
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
imp 10978 3398
imp 10955 10979
imp 10931 10980
all 10981
all 10982
all 10983
imp 1218 10984
imp 1613 10985
imp 4098 3343
imp 10987 89
imp 10988 89
imp 357 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 4590 3359
imp 10998 89
imp 10999 89
all 11000
imp 11001 89
imp 3365 4549
imp 4543 11003
imp 11004 89
imp 11002 11005
imp 11006 89
imp 11007 89
imp 3356 11008
imp 11009 89
imp 11010 89
imp 4576 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 7967 2759
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 2555 4549
imp 4543 11022
imp 11023 89
imp 11021 11024
imp 11025 89
imp 11026 89
imp 3380 11027
imp 11028 89
imp 11029 89
imp 7951 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11035 3398
imp 11016 11036
imp 10997 11037
all 11038
all 11039
all 11040
imp 1313 11041
imp 1857 11042
all 11043
spec 3408 127 3855
spec 11044 17 11045
spec 10986 51 11046
mp 1130 11047 3855
mp 1131 11048 3855
spec 10920 127 11049
spec 10839 5 11050
spec 10783 1 11051
spec 3443 127 3855
mp 10733 11052 11053
mp 3468 11054 3855
mp 1959 11055 3855
intro 11056
intro 11057
gen 11058
gen 11059
intro 11060
intro 11061
gen 11062
gen 11063
mp 3478 10706 11064
intro 11065
imp 3413 1410
all 11067
all 11068
imp 11069 3432
imp 11070 89
imp 11071 89
imp 357 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
imp 11079 89
spec 56 1 3855
* 127 142
s 11082
+ 11083 1
= 11084 3418
imp 11085 89
all 11086
imp 11087 89
+ 3423 11082
= 17 11089
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
imp 11088 11094
imp 11095 89
imp 11096 89
imp 11069 11097
imp 11098 89
imp 11099 89
imp 357 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 1437 11108
spec 1063 1 3855
spec 1062 0 11110
spec 11109 51 11111
spec 982 1 3855
mp 982 11112 11113
subst 11080 55 1 11081 11114
gen 11115
mp 3444 11066 11116
intro 11117
+ 5 142
= 17 11119
imp 3949 1175
= 3357 0
imp 11122 1175
imp 1656 3967
all 11124
all 11125
imp 11126 1676
imp 11127 89
imp 11128 89
imp 357 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
* 506 653
= 64 11138
imp 11139 89
imp 11137 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11122 89
imp 11146 3996
imp 3990 11147
imp 11148 89
imp 11145 11149
imp 11150 89
imp 11151 89
imp 11123 11152
imp 11153 89
imp 11154 89
imp 11121 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
= 11138 0
imp 11161 299
* 646 824
= 64 11163
imp 11164 89
imp 7839 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11161 89
imp 11171 4401
imp 4395 11172
imp 11173 89
imp 11170 11174
imp 11175 89
imp 11176 89
imp 11162 11177
imp 11178 89
imp 11179 89
imp 7825 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
+ 17 506
= 1 11186
imp 11185 11187
= 11119 0
imp 2560 11189
imp 3355 11189
+ 653 1614
= 184 11192
imp 11193 89
all 11194
imp 11195 89
imp 11196 2579
all 11197
all 11198
+ 506 824
s 11200
* 11201 5
s 11202
= 799 11203
imp 11204 89
all 11205
imp 11206 89
* 1 11203
+ 11208 127
= 17 11209
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
imp 11207 11214
imp 11215 89
imp 11216 89
imp 11199 11217
imp 11218 89
imp 11219 89
imp 357 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11228 3359
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
imp 11233 3368
imp 11234 89
imp 11235 89
imp 11191 11236
imp 11237 89
imp 11238 89
imp 11190 11239
imp 11240 89
= 11186 0
imp 3949 11242
imp 11122 11242
+ 824 1816
= 184 11245
imp 11246 89
all 11247
imp 11248 89
imp 11249 3967
all 11250
all 11251
+ 646 857
s 11253
* 11254 5
s 11255
= 799 11256
imp 11257 89
all 11258
imp 11259 89
* 1 11256
+ 11261 127
= 17 11262
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
imp 11260 11267
imp 11268 89
imp 11269 89
imp 11252 11270
imp 11271 89
imp 11272 89
imp 357 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 11140
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11286 11149
imp 11287 89
imp 11288 89
imp 11244 11289
imp 11290 89
imp 11291 89
imp 11243 11292
imp 11293 89
= 11163 0
imp 11295 299
* 653 857
= 64 11297
imp 11298 89
imp 7967 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
imp 11295 89
imp 11305 4549
imp 4543 11306
imp 11307 89
imp 11304 11308
imp 11309 89
imp 11310 89
imp 11296 11311
imp 11312 89
imp 11313 89
imp 7951 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
+ 127 646
= 1 11320
imp 11319 11321
all 11322
imp 11294 11323
= 11297 0
imp 11325 299
* 824 1614
= 64 11327
imp 11328 89
imp 8133 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11325 89
imp 11335 4761
imp 4755 11336
imp 11337 89
imp 11334 11338
imp 11339 89
imp 11340 89
imp 11326 11341
imp 11342 89
imp 11343 89
imp 8117 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11349 1163
all 11350
imp 11182 11351
all 11352
imp 7967 1121
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 1131 4549
imp 4543 11359
imp 11360 89
imp 11358 11361
imp 11362 89
imp 11363 89
imp 300 11364
imp 11365 89
imp 11366 89
imp 7951 11367
imp 11368 89
imp 8867 1893
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 1858 4921
imp 4915 11375
imp 11376 89
imp 11374 11377
imp 11378 89
imp 11379 89
imp 1877 11380
imp 11381 89
imp 11382 89
imp 8853 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11388 1163
all 11389
imp 11369 11390
all 11391
all 11392
spec 2176 646 3855
spec 11393 1034 11394
spec 11353 11119 11395
spec 11324 1 11396
= 6121 1662
imp 11398 89
all 11399
imp 11400 89
+ 1667 646
= 17 11402
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
imp 11401 11407
imp 11408 89
imp 11409 89
imp 1835 11410
imp 11411 89
imp 11412 89
imp 357 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 4642 298
= 1729 653
imp 11423 89
imp 4109 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
= 3991 17
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
imp 10901 11434
imp 3990 11435
imp 11436 89
imp 11429 11437
imp 11438 89
imp 11439 89
imp 11422 11440
imp 11441 89
imp 11442 89
imp 4095 11443
imp 11444 89
* 1 646
= 11446 0
imp 11447 11242
= 1729 1001
imp 11449 89
imp 11281 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11447 89
imp 11456 11434
imp 3990 11457
imp 11458 89
imp 11455 11459
imp 11460 89
imp 11461 89
imp 11448 11462
imp 11463 89
imp 11464 89
imp 11243 11465
imp 11466 89
imp 3531 11467
imp 11445 11468
imp 10901 11469
imp 3990 11470
imp 4836 1175
= 1465 824
imp 11473 89
imp 5543 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
= 4396 127
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
imp 10964 11484
imp 4395 11485
imp 11486 89
imp 11479 11487
imp 11488 89
imp 11489 89
imp 11472 11490
imp 11491 89
imp 11492 89
imp 5529 11493
imp 11494 89
imp 817 3967
all 11496
all 11497
imp 11498 895
imp 11499 89
imp 11500 89
imp 357 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 4333 3259
= 10325 0
imp 11511 3259
imp 3268 4356
all 11513
all 11514
imp 11515 3289
imp 11516 89
imp 11517 89
imp 357 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
= 1465 1177
imp 11527 89
imp 11526 11528
imp 11529 89
imp 11530 89
all 11531
imp 11532 89
imp 11511 89
imp 11534 11484
imp 4395 11535
imp 11536 89
imp 11533 11537
imp 11538 89
imp 11539 89
imp 11512 11540
imp 11541 89
imp 11542 89
imp 11510 11543
imp 11544 89
imp 11509 11545
imp 11495 11546
imp 10964 11547
imp 4395 11548
all 11549
imp 7035 89
imp 7035 1814
= 1465 857
imp 11553 89
imp 7756 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
= 4544 127
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
imp 11551 11564
imp 4543 11565
imp 11566 89
imp 11559 11567
imp 11568 89
imp 11569 89
imp 11552 11570
imp 11571 89
imp 11572 89
imp 7742 11573
imp 11574 89
imp 817 4356
all 11576
all 11577
imp 11578 895
imp 11579 89
imp 11580 89
imp 357 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
= 5070 0
imp 4502 11590
* 1 824
= 11592 0
imp 11593 11590
+ 1614 653
= 184 11595
imp 11596 89
all 11597
imp 11598 89
imp 11599 4520
all 11600
all 11601
+ 824 506
s 11603
* 11604 5
s 11605
= 799 11606
imp 11607 89
all 11608
imp 11609 89
* 1 11606
+ 11611 127
= 17 11612
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
imp 11610 11617
imp 11618 89
imp 11619 89
imp 11602 11620
imp 11621 89
imp 11622 89
imp 357 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
= 1465 1074
imp 11632 89
imp 11631 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 11593 89
imp 11639 11564
imp 4543 11640
imp 11641 89
imp 11638 11642
imp 11643 89
imp 11644 89
imp 11594 11645
imp 11646 89
imp 11647 89
imp 11591 11648
imp 11649 89
imp 11589 11650
imp 11575 11651
imp 11551 11652
imp 4543 11653
all 11654
all 11655
= 857 0
imp 11657 89
imp 11657 1175
= 1465 1614
imp 11660 89
imp 4746 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
= 4756 127
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
imp 11658 11671
imp 4755 11672
imp 11673 89
imp 11666 11674
imp 11675 89
imp 11676 89
imp 11659 11677
imp 11678 89
imp 11679 89
imp 4715 11680
imp 11681 89
imp 817 4520
all 11683
all 11684
imp 11685 895
imp 11686 89
imp 11687 89
imp 357 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
imp 4714 3259
* 1 857
= 11698 0
imp 11699 3259
imp 3268 4732
all 11701
all 11702
imp 11703 3289
imp 11704 89
imp 11705 89
imp 357 11706
imp 11707 89
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
= 1465 1615
imp 11715 89
imp 11714 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 11699 89
imp 11722 11671
imp 4755 11723
imp 11724 89
imp 11721 11725
imp 11726 89
imp 11727 89
imp 11700 11728
imp 11729 89
imp 11730 89
imp 11697 11731
imp 11732 89
imp 11696 11733
imp 11682 11734
imp 11658 11735
imp 4755 11736
all 11737
all 11738
all 11739
imp 4906 1848
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
= 4916 127
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 1858 11750
imp 4915 11751
imp 11752 89
imp 11745 11753
imp 11754 89
imp 11755 89
imp 1815 11756
imp 11757 89
imp 11758 89
imp 4875 11759
imp 11760 89
imp 817 4732
all 11762
all 11763
imp 11764 895
imp 11765 89
imp 11766 89
imp 357 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 4874 3259
imp 3268 4892
all 11777
all 11778
imp 11779 3289
imp 11780 89
imp 11781 89
imp 357 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 11790 3302
imp 11791 89
imp 11792 89
all 11793
imp 11794 89
imp 3308 11750
imp 4915 11796
imp 11797 89
imp 11795 11798
imp 11799 89
imp 11800 89
imp 3263 11801
imp 11802 89
imp 11803 89
imp 11776 11804
imp 11805 89
imp 11775 11806
imp 11761 11807
imp 1858 11808
imp 4915 11809
all 11810
all 11811
all 11812
all 11813
spec 3328 646 3855
spec 11814 506 11815
spec 11740 5 11816
spec 11656 1 11817
spec 11550 142 11818
spec 11471 127 11819
mp 2542 11820 3855
mp 2555 11821 3855
mp 3393 11822 3855
mp 11421 11823 3855
mp 11241 11397 11824
spec 11188 17 11825
mp 11160 11826 3855
mp 11120 3855 11827
intro 11828
gen 11829
mp 3395 3855 11830
intro 11831
dne 11832
intro 11833
intro 11834
intro 11835
gen 11836
gen 11837
gen 11838
intro 11839
intro 11840
gen 11841
gen 11842
gen 11843
mp 3409 11118 11844
intro 11845
= 148 0
imp 2560 11847
= 953 0
imp 11849 11847
+ 1614 824
= 184 11851
imp 11852 89
all 11853
imp 11854 89
imp 11855 2579
all 11856
all 11857
s 1521
* 11859 5
s 11860
= 799 11861
imp 11862 89
all 11863
imp 11864 89
* 1 11861
+ 11866 127
= 17 11867
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
imp 11865 11872
imp 11873 89
imp 11874 89
imp 11858 11875
imp 11876 89
imp 11877 89
imp 357 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
all 11884
imp 11885 89
= 3261 10334
imp 11887 89
imp 11886 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11849 89
= 2601 142
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 11894 11899
imp 2542 11900
imp 11901 89
imp 11893 11902
imp 11903 89
imp 11904 89
imp 11850 11905
imp 11906 89
imp 11907 89
imp 11848 11908
imp 11909 89
= 342 51
imp 11911 89
all 11912
imp 11913 89
spec 196 51 3855
= 3945 5
imp 11916 89
all 11917
imp 11918 89
imp 11919 3607
imp 3990 11920
imp 123 3607
imp 1160 11922
all 11923
spec 140 341 3855
spec 11924 646 11925
spec 11921 51 11926
mp 2542 11927 3855
mp 2560 11928 3855
mp 11914 11915 11929
intro 11930
dne 11931
intro 11932
mp 11848 3855 11933
= 0 953
= 249 10334
imp 11936 89
all 11937
imp 11938 89
spec 9711 953 9712
= 249 163
imp 11941 89
all 11942
imp 11943 89
imp 253 11944
imp 304 11945
spec 418 5 3855
spec 11946 506 11947
imp 1880 1489
imp 11949 89
imp 11950 89
imp 357 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 2632 253
imp 11509 253
all 11961
spec 3243 646 3855
mp 2542 6964 3855
mp 4647 11963 11964
spec 11962 17 11965
spec 11960 5 11966
mp 11959 11967 3855
mp 331 11948 11968
= 0 506
imp 11970 89
= 2 646
imp 11972 89
all 11973
imp 11974 89
spec 5265 506 5266
spec 112 506 3855
mp 11975 11976 11977
subst 206 0 506 3855 5271
mp 2554 3855 11979
intro 11980
mp 11971 11978 11981
mp 4624 11969 11982
mp 11939 11940 11983
= 1 10334
refl 953
law 11986
subst 11985 953 0 3855 11987
mp 11935 11984 11988
intro 11989
mp 11849 11990 3855
intro 11991
dne 11992
intro 11993
mp 11850 3855 11994
= 11084 3275
imp 11996 89
all 11997
imp 11998 89
+ 3280 11082
= 17 12000
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 11999 12005
imp 12006 89
imp 12007 89
imp 3271 12008
imp 12009 89
imp 12010 89
imp 357 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
* 64 127
= 12020 953
imp 12021 89
imp 12019 12022
imp 12023 89
spec 11891 64 3855
s 2336
+ 12026 1
= 12027 11861
imp 12028 89
all 12029
imp 12030 89
+ 11866 2336
= 17 12032
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 12031 12037
imp 12038 89
imp 12039 89
imp 11858 12040
imp 12041 89
imp 12042 89
imp 357 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
imp 2632 12051
+ 1816 646
= 184 12053
imp 12054 89
all 12055
imp 12056 89
imp 12057 3967
all 12058
all 12059
+ 857 142
s 12061
* 12062 5
s 12063
= 1531 12064
imp 12065 89
all 12066
imp 12067 89
* 1 12064
+ 12069 1529
= 17 12070
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
imp 12068 12075
imp 12076 89
imp 12077 89
imp 12060 12078
imp 12079 89
imp 12080 89
imp 357 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
all 12087
imp 12088 89
imp 11509 12089
all 12090
+ 2563 646
= 184 12092
imp 12093 89
all 12094
imp 12095 89
imp 12096 4356
all 12097
all 12098
+ 1614 142
s 12100
* 12101 5
s 12102
= 1531 12103
imp 12104 89
all 12105
imp 12106 89
* 1 12103
+ 12108 1529
= 17 12109
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 12107 12114
imp 12115 89
imp 12116 89
imp 12099 12117
imp 12118 89
imp 12119 89
imp 357 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 11589 12128
all 12129
all 12130
imp 3531 12131
imp 1525 4520
all 12133
all 12134
imp 12135 1549
imp 12136 89
imp 12137 89
imp 357 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
imp 11696 12146
all 12147
all 12148
imp 11509 12149
all 12150
spec 1566 646 3855
spec 12151 142 12152
spec 12132 1 12153
mp 1846 12154 3855
spec 12091 17 12155
spec 12052 5 12156
mp 11959 12157 3855
mp 12019 3855 12158
* 5 17
* 12160 142
= 12161 1
* 5 1465
* 5 142
* 17 12164
= 12165 70
refl 12163
law 12167
subst 12166 1465 506 3855 12168
* 5 127
* 1 12170
= 1 12165
= 12165 1
* 12160 1
* 5 70
= 12174 12175
spec 86 1 3855
spec 85 5 12177
spec 12176 127 12178
* 59 127
* 69 142
= 12181 3261
= 70 1729
spec 66 5 3855
spec 12183 1 12184
refl 12180
law 12186
subst 12182 59 64 12185 12187
= 1 12181
* 163 1
* 127 59
= 12190 12191
all 12192
spec 86 5 3855
spec 12193 1 12194
spec 84 127 12195
subst 12189 12180 12163 12196 12187
subst 12173 12180 12020 12188 12197
subst 12173 12020 12171 12179 12198
subst 12172 12163 12171 12199 12168
subst 12162 12171 12163 12200 12179
subst 12162 12163 953 12169 12201
mp 12021 12159 12202
intro 12203
mp 12024 12025 12204
intro 12205
mp 11893 3855 12206
imp 2554 1814
= 3261 646
imp 12209 89
imp 3531 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 2555 11899
imp 2542 12216
imp 12217 89
imp 12215 12218
imp 12219 89
imp 12220 89
imp 12208 12221
imp 12222 89
imp 12223 89
imp 3517 12224
imp 12225 89
imp 3949 2554
imp 4642 2554
imp 4339 3967
all 12229
all 12230
imp 12231 4375
imp 12232 89
imp 12233 89
imp 357 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 12242 10895
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12247 10904
imp 12248 89
imp 12249 89
imp 12228 12250
imp 12251 89
imp 12252 89
imp 12227 12253
imp 12254 89
imp 12255 10903
imp 10975 10966
all 12257
imp 11369 11360
all 12259
all 12260
spec 1769 646 3855
spec 12261 506 12262
spec 12258 142 12263
spec 12256 127 12264
mp 12226 12265 3855
mp 2542 12266 3855
mp 2555 12267 3855
intro 12268
intro 12269
mp 11901 12207 12270
intro 12271
mp 11904 11995 12272
intro 12273
mp 11907 11934 12274
intro 12275
intro 12276
mp 1847 3855 3855
intro 12278
intro 12279
mp 1849 3855 12280
intro 12281
dne 12282
mp 1847 12277 12283
intro 12284
mp 1846 3855 3855
intro 12286
intro 12287
mp 1849 3855 12288
intro 12289
dne 12290
mp 1846 12285 12291
intro 12292
mp 1850 12293 3855
mp 11910 3855 12294
intro 12295
gen 12296
mp 1852 3855 12297
intro 12298
dne 12299
intro 12300
mp 1866 3855 3855
intro 12302
intro 12303
mp 1868 3855 12304
intro 12305
dne 12306
mp 1866 12301 12307
intro 12308
mp 1853 3855 3855
intro 12310
intro 12311
mp 1868 3855 12312
intro 12313
dne 12314
mp 1853 12309 12315
intro 12316
mp 1869 3855 3855
intro 12318
intro 12319
mp 1871 3855 12320
intro 12321
dne 12322
mp 1869 12317 12323
intro 12324
mp 1815 3855 3855
intro 12326
intro 12327
mp 1871 3855 12328
intro 12329
dne 12330
mp 1815 12325 12331
intro 12332
mp 1872 3855 3855
intro 12334
intro 12335
mp 1874 3855 12336
intro 12337
dne 12338
mp 1872 12333 12339
intro 12340
mp 1813 3855 3855
intro 12342
intro 12343
mp 1874 3855 12344
intro 12345
dne 12346
mp 1813 12341 12347
intro 12348
mp 1875 12349 3855
intro 12350
intro 12351
intro 12352
intro 12353
gen 12354
gen 12355
gen 12356
gen 12357
gen 12358
gen 12359
mp 3329 11846 12360
intro 12361
imp 1464 253
all 12363
imp 3241 12364
all 12365
imp 1437 253
all 12367
ind 3241
imp 361 1016
all 12370
all 12371
imp 12372 1426
imp 12373 89
imp 12374 89
imp 357 12375
imp 12376 89
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
all 12381
imp 12382 89
imp 12383 1161
spec 1439 5 3855
spec 12384 1 12385
mp 1437 12386 3855
subst 3608 1 51 12387 5574
spec 107 51 3855
subst 253 51 1 12388 12389
intro 12390
gen 12391
mp 12368 12369 12392
= 184 1660
imp 12394 89
all 12395
imp 12396 89
imp 12397 1192
all 12398
all 12399
s 697
* 12401 5
s 12402
= 799 12403
imp 12404 89
all 12405
imp 12406 89
* 1 12403
+ 12408 127
= 17 12409
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
imp 12407 12414
imp 12415 89
imp 12416 89
imp 12400 12417
imp 12418 89
imp 12419 89
imp 357 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
= 5 3261
imp 12429 89
imp 1305 12430
imp 12431 89
imp 12432 89
all 12433
imp 12434 89
imp 12428 12435
imp 911 1089
all 12437
all 12438
imp 12439 1453
imp 12440 89
imp 12441 89
imp 357 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
all 12448
imp 12449 89
* 1 506
= 5 12451
imp 12452 89
imp 1644 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
imp 12450 12458
all 12459
spec 1475 17 3855
spec 12460 5 12461
spec 12436 1 12462
mp 1464 12463 3855
mp 1466 3855 3855
intro 12465
intro 12466
mp 1468 3855 12467
intro 12468
dne 12469
subst 1163 5 1465 12470 5317
spec 418 1 3855
spec 417 127 12472
imp 1305 253
spec 12474 1 3855
mp 1206 3855 3855
intro 12476
intro 12477
mp 1468 3855 12478
intro 12479
dne 12480
mp 1206 12475 12481
mp 253 12473 12482
mp 501 12483 3855
subst 253 1465 5 12471 12484
mp 331 3855 12485
intro 12486
gen 12487
mp 1471 12464 12488
intro 12489
dne 12490
intro 12491
gen 12492
intro 12493
gen 12494
mp 12366 12393 12495
intro 12496
gen 12497
mp 3244 12362 12498
intro 12499
s 6
+ 12501 1
= 12502 127
imp 12503 89
all 12504
imp 12505 89
+ 3105 2871
= 184 12507
imp 12508 89
all 12509
imp 12510 89
imp 12511 396
all 12512
all 12513
+ 3114 907
s 12515
* 12516 5
s 12517
= 799 12518
imp 12519 89
all 12520
imp 12521 89
* 1 12518
+ 12523 127
= 17 12524
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
imp 12522 12529
imp 12530 89
imp 12531 89
imp 12514 12532
imp 12533 89
imp 12534 89
imp 357 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
imp 12543 3166
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 12548 3232
all 12549
all 12550
imp 12506 12551
imp 3236 12552
all 12553
+ 3615 0
= 184 12555
imp 12556 89
all 12557
imp 12558 89
imp 12559 396
all 12560
all 12561
+ 3623 0
s 12563
* 12564 5
s 12565
= 799 12566
imp 12567 89
all 12568
imp 12569 89
* 1 12566
+ 12571 127
= 17 12572
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
imp 12570 12577
imp 12578 89
imp 12579 89
imp 12562 12580
imp 12581 89
imp 12582 89
imp 357 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
imp 12591 3010
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 3651 3693
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12601 119
imp 12596 12602
all 12603
all 12604
imp 331 12605
ind 3236
imp 3206 3553
imp 12608 89
imp 12609 89
all 12610
imp 12611 89
imp 3231 2351
imp 12612 12613
imp 11137 1307
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 12619 4117
imp 12620 89
imp 12621 89
imp 2103 12622
imp 12623 89
imp 12624 89
imp 11121 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
imp 2553 12630
imp 4130 298
imp 12632 89
imp 12631 12633
imp 12634 89
imp 12635 89
imp 7371 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 7371 4135
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 12646 119
imp 12641 12647
all 12648
imp 7514 2129
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 7514 2156
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 12659 119
imp 12654 12660
all 12661
all 12662
spec 2166 309 3855
spec 12663 127 12664
spec 12649 5 12665
spec 12614 1 12666
imp 906 3553
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
+ 309 0
+ 2336 0
= 12674 1
= 1 2336
= 1132 3261
spec 66 127 3855
spec 12677 17 12678
refl 309
law 12680
subst 12676 309 2464 12679 12681
+ 2464 0
add0 2464
law 12684
= 12674 7276
refl 12673
law 12687
subst 12686 309 2464 12679 12688
subst 12675 12683 2464 12685 12689
subst 12675 2464 309 12682 12690
subst 12672 12673 309 12691 3855
mp 3656 12667 12692
mp 12601 12693 3855
intro 12694
intro 12695
gen 12696
gen 12697
intro 12698
mp 12606 12607 12699
+ 7336 857
= 184 12701
imp 12702 89
all 12703
imp 12704 89
imp 12705 396
all 12706
all 12707
+ 3615 653
s 12709
* 12710 5
s 12711
= 799 12712
imp 12713 89
all 12714
imp 12715 89
* 1 12712
+ 12717 127
= 17 12718
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
imp 12716 12723
imp 12724 89
imp 12725 89
imp 12708 12726
imp 12727 89
imp 12728 89
imp 357 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12737 4135
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
imp 12742 89
all 12743
+ 7479 1614
= 184 12745
imp 12746 89
all 12747
imp 12748 89
imp 12749 396
all 12750
all 12751
s 3106
* 12753 5
s 12754
= 799 12755
imp 12756 89
all 12757
imp 12758 89
* 1 12755
+ 12760 127
= 17 12761
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 12759 12766
imp 12767 89
imp 12768 89
imp 12752 12769
imp 12770 89
imp 12771 89
imp 357 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
all 12778
imp 12779 89
imp 12780 1334
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
spec 1343 2337 3855
spec 12788 142 12789
+ 3623 697
= 12791 0
imp 12792 299
= 64 12515
imp 12794 89
imp 3981 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 12792 89
imp 12801 3996
imp 3990 12802
imp 12803 89
imp 12800 12804
imp 12805 89
imp 12806 89
imp 12793 12807
imp 12808 89
imp 12809 89
imp 3950 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 2553 12815
imp 12816 7429
imp 12817 89
imp 12818 89
all 12819
= 12515 0
imp 12821 299
+ 3615 1660
= 64 12823
imp 12824 89
imp 1206 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
imp 12821 89
imp 12831 1223
imp 1217 12832
imp 12833 89
imp 12830 12834
imp 12835 89
imp 12836 89
imp 12822 12837
imp 12838 89
imp 12839 89
imp 1174 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 1169 12845
imp 12846 1241
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
+ 2657 261
spec 1247 12852 3855
spec 12851 506 12853
= 127 17
= 13 127
imp 12780 5565
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
+ 7520 1816
= 184 12862
imp 12863 89
all 12864
imp 12865 89
imp 12866 396
all 12867
all 12868
s 12701
* 12870 5
s 12871
= 799 12872
imp 12873 89
all 12874
imp 12875 89
* 1 12872
+ 12877 127
= 17 12878
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
imp 12876 12883
imp 12884 89
imp 12885 89
imp 12869 12886
imp 12887 89
imp 12888 89
imp 357 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
imp 12897 7778
imp 12898 89
imp 12899 89
all 12900
imp 12901 89
imp 7555 4612
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 2351
imp 12902 12908
+ 7606 2563
= 184 12910
imp 12911 89
all 12912
imp 12913 89
imp 12914 396
all 12915
all 12916
s 12745
* 12918 5
s 12919
= 799 12920
imp 12921 89
all 12922
imp 12923 89
* 1 12920
+ 12925 127
= 17 12926
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12924 12931
imp 12932 89
imp 12933 89
imp 12917 12934
imp 12935 89
imp 12936 89
imp 357 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
imp 12945 4782
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
imp 9209 119
imp 12950 12951
all 12952
= 3330 653
imp 12954 89
all 12955
imp 12956 89
= 3330 697
imp 12958 89
all 12959
imp 12960 89
= 6121 907
imp 12962 89
all 12963
imp 12964 89
= 6121 5
imp 12966 89
all 12967
imp 12968 89
imp 12969 12969
imp 12965 12970
= 6135 17
imp 12972 89
all 12973
imp 12974 89
= 6135 5
imp 12976 89
all 12977
imp 12978 89
imp 123 12979
imp 12975 12980
all 12981
spec 140 695 3855
spec 12982 695 12983
spec 12971 646 12984
spec 107 695 3855
mp 12961 12985 12986
+ 12401 1
= 12988 653
imp 12989 89
all 12990
imp 12991 89
= 3330 12401
imp 12993 89
all 12994
imp 12995 89
= 6121 7188
imp 12997 89
all 12998
imp 12999 89
+ 7188 1
= 13001 5
imp 13002 89
all 13003
imp 13004 89
imp 13005 12969
imp 13000 13006
spec 12982 918 12983
spec 13007 646 13008
spec 117 695 3855
mp 12996 13009 13010
mp 12992 13011 3855
mp 12957 12987 13012
mp 12957 3855 13013
spec 12953 5 13014
spec 12909 17 13015
mp 12861 13016 3855
mp 7519 13017 3855
subst 1163 5 17 13018 5317
= 128 127
imp 7839 12825
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 12831 4401
imp 4395 13026
imp 13027 89
imp 13025 13028
imp 13029 89
imp 13030 89
imp 12822 13031
imp 13032 89
imp 13033 89
imp 7825 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 4328 13039
imp 13040 7861
imp 13041 89
imp 13042 206
= 249 697
imp 13044 89
all 13045
imp 13046 89
+ 3615 17
= 13048 0
imp 13049 299
+ 3105 127
= 64 13051
imp 13052 89
imp 7967 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13049 89
imp 13059 4549
imp 4543 13060
imp 13061 89
imp 13058 13062
imp 13063 89
imp 13064 89
imp 13050 13065
imp 13066 89
imp 13067 89
imp 7951 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 4497 13073
imp 13074 7992
imp 13075 89
imp 13076 206
all 13077
imp 4651 13078
imp 253 13079
* 1614 127
+ 13081 17
= 13082 0
imp 13083 299
* 1816 142
+ 13085 127
= 64 13086
imp 13087 89
imp 8133 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
imp 13083 89
imp 13094 4761
imp 4755 13095
imp 13096 89
imp 13093 13097
imp 13098 89
imp 13099 89
imp 13084 13100
imp 13101 89
imp 13102 89
imp 8117 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 4709 13108
imp 13109 8158
imp 13110 89
imp 13111 206
all 13112
imp 4845 13113
imp 253 13114
all 13115
spec 3103 646 3855
spec 13116 506 13117
spec 13080 695 13118
spec 259 142 3855
mp 13047 13119 13120
mp 12992 13121 3855
spec 13043 1 13122
mp 12818 13123 3855
subst 3608 1 0 13124 5574
subst 13020 0 1 13125 10511
subst 12856 17 5 13019 13126
+ 3623 506
s 13128
= 13129 0
imp 13130 299
= 64 3116
imp 13132 89
imp 3981 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13130 89
imp 13139 3996
imp 3990 13140
imp 13141 89
imp 13138 13142
imp 13143 89
imp 13144 89
imp 13131 13145
imp 13146 89
imp 13147 89
imp 3950 13148
imp 13149 89
imp 13150 89
all 13151
imp 13152 89
imp 2553 13153
imp 13154 7429
imp 13155 89
= 184 12918
imp 13157 89
all 13158
imp 13159 89
imp 13160 396
all 13161
all 13162
s 12753
* 13164 5
s 13165
= 799 13166
imp 13167 89
all 13168
imp 13169 89
* 1 13166
+ 13171 127
= 17 13172
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
imp 13170 13177
imp 13178 89
imp 13179 89
imp 13163 13180
imp 13181 89
imp 13182 89
imp 357 13183
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
imp 13191 4422
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
s 12862
= 184 13197
imp 13198 89
all 13199
imp 13200 89
imp 13201 396
all 13202
all 13203
s 12870
* 13205 5
s 13206
= 799 13207
imp 13208 89
all 13209
imp 13210 89
* 1 13207
+ 13212 127
= 17 13213
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
imp 13211 13218
imp 13219 89
imp 13220 89
imp 13204 13221
imp 13222 89
imp 13223 89
imp 357 13224
imp 13225 89
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
all 13230
imp 13231 89
imp 13232 6568
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
= 3116 0
imp 13238 299
= 64 12710
imp 13240 89
imp 7839 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 13238 89
imp 13247 4401
imp 4395 13248
imp 13249 89
imp 13246 13250
imp 13251 89
imp 13252 89
imp 13239 13253
imp 13254 89
imp 13255 89
imp 7825 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
imp 4328 13261
imp 13262 7861
imp 13263 89
imp 13264 7864
imp 13237 13265
imp 12902 13266
imp 12945 7904
imp 13268 89
imp 13269 89
all 13270
imp 13271 89
s 12910
= 184 13273
imp 13274 89
all 13275
imp 13276 89
imp 13277 396
all 13278
all 13279
s 12918
* 13281 5
s 13282
= 799 13283
imp 13284 89
all 13285
imp 13286 89
* 1 13283
+ 13288 127
= 17 13289
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
imp 13287 13294
imp 13295 89
imp 13296 89
imp 13280 13297
imp 13298 89
imp 13299 89
imp 357 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 13308 4782
imp 13309 89
imp 13310 89
all 13311
imp 13312 89
= 12710 0
imp 13314 299
= 64 12753
imp 13316 89
imp 7967 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 13314 89
imp 13323 4549
imp 4543 13324
imp 13325 89
imp 13322 13326
imp 13327 89
imp 13328 89
imp 13315 13329
imp 13330 89
imp 13331 89
imp 7951 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
imp 4497 13337
imp 13338 7992
imp 13339 89
imp 13340 7995
imp 13313 13341
imp 13272 13342
all 13343
+ 8723 3951
= 184 13345
imp 13346 89
all 13347
imp 13348 89
imp 13349 396
all 13350
all 13351
* 13197 5
s 13353
= 799 13354
imp 13355 89
all 13356
imp 13357 89
* 1 13354
+ 13359 127
= 17 13360
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
imp 13358 13365
imp 13366 89
imp 13367 89
imp 13352 13368
imp 13369 89
imp 13370 89
imp 357 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
all 13377
imp 13378 89
imp 13379 8070
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
s 13345
= 184 13385
imp 13386 89
all 13387
imp 13388 89
imp 13389 396
all 13390
all 13391
s 13197
* 13393 5
s 13394
= 799 13395
imp 13396 89
all 13397
imp 13398 89
* 1 13395
+ 13400 127
= 17 13401
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 13399 13406
imp 13407 89
imp 13408 89
imp 13392 13409
imp 13410 89
imp 13411 89
imp 357 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
imp 13420 4942
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
= 12753 0
imp 13426 299
= 64 12870
imp 13428 89
imp 8133 13429
imp 13430 89
imp 13431 89
all 13432
imp 13433 89
imp 13426 89
imp 13435 4761
imp 4755 13436
imp 13437 89
imp 13434 13438
imp 13439 89
imp 13440 89
imp 13427 13441
imp 13442 89
imp 13443 89
imp 8117 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
imp 4709 13449
imp 13450 8158
imp 13451 89
imp 13452 3045
imp 13425 13453
imp 13384 13454
all 13455
all 13456
+ 9265 4340
= 184 13458
imp 13459 89
all 13460
imp 13461 89
imp 13462 396
all 13463
all 13464
* 13273 5
s 13466
= 799 13467
imp 13468 89
all 13469
imp 13470 89
* 1 13467
+ 13472 127
= 17 13473
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
imp 13471 13478
imp 13479 89
imp 13480 89
imp 13465 13481
imp 13482 89
imp 13483 89
imp 357 13484
imp 13485 89
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
all 13490
imp 13491 89
imp 13492 2947
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
s 13458
= 184 13498
imp 13499 89
all 13500
imp 13501 89
imp 13502 396
all 13503
all 13504
s 13273
* 13506 5
s 13507
= 799 13508
imp 13509 89
all 13510
imp 13511 89
* 1 13508
+ 13513 127
= 17 13514
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
imp 13512 13519
imp 13520 89
imp 13521 89
imp 13505 13522
imp 13523 89
imp 13524 89
imp 357 13525
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
imp 13533 3010
imp 13534 89
imp 13535 89
all 13536
imp 13537 89
= 12870 0
imp 13539 299
= 64 12918
imp 13541 89
imp 1644 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
imp 13539 89
imp 13548 1652
imp 1613 13549
imp 13550 89
imp 13547 13551
imp 13552 89
imp 13553 89
imp 13540 13554
imp 13555 89
imp 13556 89
imp 1943 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
imp 2101 13562
imp 13563 3042
imp 13564 89
imp 13565 3045
imp 13538 13566
imp 13497 13567
all 13568
all 13569
all 13570
+ 2698 142
spec 3052 13572 3855
spec 13571 646 13573
spec 13457 5 13574
spec 13344 127 13575
spec 13267 1 13576
mp 12861 13577 3855
+ 2698 695
s 13572
= 12791 1
* 506 646
+ 142 13582
+ 51 13583
= 1 13129
= 13129 1
+ 13583 51
* 646 653
+ 506 13588
+ 13589 51
= 13590 1
+ 51 13582
+ 142 13592
spec 9804 13582 9810
+ 13582 51
+ 142 13595
+ 13588 51
+ 506 13597
= 13598 1708
+ 13588 1
+ 1 13588
= 13600 13601
spec 15 13582 3855
spec 13602 51 13603
refl 13596
law 13605
subst 13599 13595 13592 13604 13606
+ 13589 1
+ 506 13600
= 13608 13609
+ 8417 1
= 13611 9805
all 13612
spec 23 142 3855
spec 13613 13582 13614
spec 13610 51 13615
subst 13591 13596 13593 13607 13616
subst 13591 13593 13584 13594 13617
s 13583
= 1 13590
+ 13583 0
s 13621
+ 13589 0
s 13623
= 13624 208
add0 13583
law 13626
refl 13622
law 13628
subst 13625 13621 13583 13627 13629
addS 13583 0
law 13631
subst 13591 13622 13619 13630 13632
refl 13587
law 13634
subst 13620 13587 13619 13633 13635
= 13129 208
= 13128 1
+ 13582 142
spec 13602 142 13603
= 13128 6345
= 2601 10325
spec 66 646 3855
spec 13642 506 13643
refl 13572
law 13645
subst 13641 2698 13582 13644 13646
subst 13638 13639 13583 13640 13647
refl 13580
law 13649
subst 13637 13572 13583 13648 13650
subst 13586 13619 13587 13636 13651
subst 13586 13587 13584 13618 13652
subst 13585 13580 13584 13653 13650
+ 13582 9754
+ 13588 8297
= 13656 1
+ 51 13639
+ 13588 506
+ 51 13659
= 13660 249
refl 13658
law 13662
subst 13661 13639 13583 13640 13663
+ 13588 249
+ 51 13600
= 13665 13666
* 653 824
+ 13668 8
+ 13668 1
+ 5 13670
= 13669 13671
all 13672
spec 34 13582 3855
spec 13673 51 13674
spec 13667 142 13675
subst 13657 13658 13584 13664 13676
+ 13582 695
+ 13588 697
= 13679 13600
= 697 1
= 1 8339
= 8339 1
+ 142 0
s 13684
= 8347 208
add0 142
law 13687
refl 13685
law 13689
subst 13686 13684 142 13688 13690
addS 142 0
law 13692
subst 13683 13685 695 13691 13693
refl 9744
law 13695
subst 13682 9744 695 13694 13696
subst 13681 9744 9754 9770 13697
refl 13678
law 13699
subst 13680 695 9754 13698 13700
+ 1 697
= 12791 13702
refl 13579
law 13704
subst 13703 2698 13582 13644 13705
subst 13581 13678 13655 13701 13706
subst 13581 13655 13584 13677 13707
subst 13581 13584 13580 13654 13708
subst 6986 13579 13580 13709 3855
mp 13196 13578 13710
subst 4463 13579 13580 13709 3855
mp 13156 13711 13712
subst 6292 8 17 13127 13713
mp 12855 3855 13714
intro 13715
gen 13716
mp 12820 12854 13717
intro 13718
dne 13719
mp 37 3855 13720
intro 13721
gen 13722
mp 12744 12790 13723
intro 13724
dne 13725
intro 13726
intro 13727
gen 13728
gen 13729
intro 13730
intro 13731
gen 13732
mp 12554 12700 13733
gen 13734
gen 13735
mp 3239 12500 13736
intro 13737
= 420 583
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
= 59 2337
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
= 3072 0
imp 13749 299
= 64 13572
imp 13751 89
imp 1206 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
imp 13749 89
imp 13758 1223
imp 1217 13759
imp 13760 89
imp 13757 13761
imp 13762 89
imp 13763 89
imp 13750 13764
imp 13765 89
imp 13766 89
imp 1174 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 1169 13772
imp 13773 1241
imp 13774 89
imp 13775 206
all 13776
imp 13748 13777
spec 3064 284 3855
spec 13778 17 13779
imp 769 201
imp 2393 13781
spec 4216 17 4217
spec 13782 1 13783
mp 283 13784 3855
imp 207 769
imp 1136 13786
spec 3068 17 3855
spec 13787 1 13788
= 420 309
imp 13790 89
all 13791
imp 13792 89
= 1132 2336
imp 13794 89
all 13795
imp 13796 89
+ 2336 5
= 1132 13798
imp 13799 89
all 13800
imp 13801 89
imp 13802 1136
imp 13797 13803
= 1647 18
imp 13805 89
all 13806
imp 13807 89
imp 13808 1651
imp 1740 13809
all 13810
spec 2222 17 3855
spec 13811 69 13812
spec 13804 1 13813
= 69 69
spec 13791 5 3855
refl 69
law 13817
mp 13815 13816 13818
intro 13819
mp 13793 13814 13820
mp 13742 13821 3855
mp 1222 13789 13822
spec 9711 1 9712
mp 253 13824 3855
mp 5262 13825 5890
intro 13826
mp 207 13823 13827
mp 136 13785 13828
mp 195 4203 13829
intro 13830
mp 13743 13780 13831
intro 13832
intro 13833
gen 13834
gen 13835
gen 13836
mp 3104 13738 13837
intro 13838
all 3710
imp 13840 89
= 128 163
imp 13842 89
all 13843
imp 13844 89
= 143 161
imp 13846 89
all 13847
imp 13848 89
= 162 5
imp 13850 89
all 13851
imp 13852 89
imp 13853 769
imp 13849 13854
= 1708 17
imp 13856 89
all 13857
imp 13858 89
= 1708 5
imp 13860 89
all 13861
imp 13862 89
imp 123 13863
imp 13859 13864
all 13865
spec 140 17 3855
spec 13866 70 13867
spec 13855 5 13868
= 143 2273
imp 13870 89
all 13871
imp 13872 89
imp 253 13873
spec 438 17 3855
spec 13874 1 13875
spec 5265 1 5266
mp 112 13877 4221
subst 206 0 1 3855 5271
mp 206 3855 13879
intro 13880
mp 5263 13878 13881
mp 253 13876 13882
mp 13845 13869 13883
= 163 1
imp 13885 13853
spec 125 70 3855
spec 13886 5 13887
mp 1386 13888 3855
mp 13841 13884 13889
intro 13890
= 163 420
refl 70
law 13893
subst 13892 1 0 3855 13894
subst 13885 7322 0 7324 13895
= 1 163
subst 13897 70 5 3855 13894
subst 2351 70 0 13896 13898
mp 299 3855 13899
intro 13900
mp 207 13891 13901
mp 132 3855 13902
intro 13903
gen 13904
mp 1388 3855 13905
intro 13906
dne 13907
intro 13908
intro 13909
gen 13910
gen 13911
mp 3069 13839 13912
intro 13913
mp 1242 3855 5748
intro 13915
dne 13916
mp 1239 13917 3855
mp 206 3855 13918
intro 13919
imp 2004 206
= 70 127
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
imp 3846 206
all 13927
imp 1223 13928
spec 3058 5 3855
spec 13929 17 13930
mp 13926 13931 3855
spec 13921 1 13932
mp 1238 3855 3855
intro 13934
intro 13935
mp 1242 3855 13936
intro 13937
dne 13938
mp 1169 13939 3855
mp 1237 13933 13940
mp 206 3855 13941
intro 13942
mp 1239 13920 13943
intro 13944
dne 13945
intro 13946
gen 13947
intro 13948
gen 13949
gen 13950
mp 3065 13914 13951
intro 13952
imp 1068 1778
imp 298 1778
imp 361 1089
all 13956
all 13957
imp 13958 1426
imp 13959 89
imp 13960 89
imp 357 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
= 1465 127
imp 13970 89
imp 13969 13971
imp 13972 89
imp 13973 89
all 13974
imp 13975 89
imp 2299 89
imp 1131 13977
imp 1130 13978
imp 13979 89
imp 13976 13980
imp 13981 89
imp 13982 89
imp 13955 13983
imp 13984 89
imp 13985 89
imp 13954 13986
imp 13987 89
imp 1712 1778
imp 1175 1778
imp 361 1630
all 13991
all 13992
imp 13993 1426
imp 13994 89
imp 13995 89
imp 357 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
imp 14004 1208
imp 14005 89
imp 14006 89
all 14007
imp 14008 89
imp 14009 1931
imp 14010 89
imp 14011 89
imp 13990 14012
imp 14013 89
imp 14014 89
imp 13989 14015
imp 14016 89
imp 14017 298
imp 1752 14018
= 1465 646
imp 14020 89
imp 3531 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
= 2601 127
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
imp 2555 14031
imp 2542 14032
imp 14033 89
imp 14026 14034
imp 14035 89
imp 14036 89
imp 12208 14037
imp 14038 89
imp 14039 89
imp 3517 14040
imp 14041 89
= 142 5
imp 3393 14043
imp 14042 14044
all 14045
all 14046
imp 4642 1175
= 1465 653
imp 14049 89
imp 11137 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
= 3991 127
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
imp 10901 14060
imp 3990 14061
imp 14062 89
imp 14055 14063
imp 14064 89
imp 14065 89
imp 14048 14066
imp 14067 89
imp 14068 89
imp 11121 14069
imp 14070 89
imp 10912 1915
imp 14071 14072
all 14073
all 14074
all 14075
imp 5543 1848
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
imp 1858 11484
imp 4395 14082
imp 14083 89
imp 14081 14084
imp 14085 89
imp 14086 89
imp 1815 14087
imp 14088 89
imp 14089 89
imp 5529 14090
imp 14091 89
imp 7839 1893
imp 14093 89
imp 14094 89
all 14095
imp 14096 89
imp 1858 4401
imp 4395 14098
imp 14099 89
imp 14097 14100
imp 14101 89
imp 14102 89
imp 1877 14103
imp 14104 89
imp 14105 89
imp 7825 14106
imp 14107 89
imp 14108 1915
imp 14092 14109
all 14110
all 14111
all 14112
all 14113
spec 1922 127 3855
spec 14114 17 14115
spec 14076 5 14116
spec 14047 1 14117
spec 1918 0 14118
spec 14019 17 14119
mp 1148 14120 3855
intro 5271
mp 13954 3855 14122
mp 13955 3855 14122
imp 361 1192
all 14125
all 14126
imp 14127 400
imp 14128 89
imp 14129 89
imp 357 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
= 5125 17
imp 14139 89
imp 14138 14140
imp 14141 89
spec 13974 51 3855
spec 982 127 3855
mp 14138 3855 14144
spec 56 17 3855
mp 14139 14145 14146
intro 14147
mp 14142 14143 14148
intro 14149
mp 13976 3855 14150
intro 4059
mp 13979 14151 14152
intro 14153
mp 13982 14124 14154
intro 14155
mp 13985 14123 14156
intro 14157
mp 13988 14121 14158
mp 299 3855 14159
intro 14160
gen 14161
mp 1150 3855 14162
intro 14163
dne 14164
intro 14165
gen 14166
intro 14167
gen 14168
gen 14169
mp 3059 13953 14170
intro 14171
= 17 150
imp 7736 3553
imp 14174 89
imp 14175 89
all 14176
= 127 148
= 1 6060
spec 9768 17 9769
refl 148
law 14181
subst 14179 148 6290 14180 14182
imp 2560 2554
imp 298 2554
imp 4339 2579
all 14186
all 14187
imp 14188 4375
imp 14189 89
imp 14190 89
imp 357 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 14199 1121
imp 14200 89
imp 14201 89
all 14202
imp 14203 89
imp 14204 3930
imp 14205 89
imp 14206 89
imp 14185 14207
imp 14208 89
imp 14209 89
imp 14184 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
imp 2833 14215
imp 2835 1814
imp 14217 89
imp 14216 14218
imp 14219 89
imp 7434 1175
imp 2593 7437
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 7443 2642
imp 2542 14227
imp 14228 89
imp 14226 14229
imp 14230 89
imp 14231 89
imp 14221 14232
imp 14233 89
imp 14234 89
imp 2561 14235
imp 14236 89
imp 14237 89
all 14238
imp 14239 89
imp 2833 14240
imp 14241 2837
imp 14242 89
* 1660 17
= 14244 0
imp 14245 1814
* 2871 127
= 64 14247
imp 14248 89
imp 3531 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 14245 89
imp 14255 2642
imp 2542 14256
imp 14257 89
imp 14254 14258
imp 14259 89
imp 14260 89
imp 14246 14261
imp 14262 89
imp 14263 89
imp 3517 14264
imp 14265 89
imp 14266 89
all 14267
imp 14268 89
imp 2833 14269
imp 14270 3550
imp 14271 89
= 14247 0
imp 14273 2554
* 3479 142
= 64 14275
imp 14276 89
imp 12242 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 14273 89
imp 14283 3996
imp 3990 14284
imp 14285 89
imp 14282 14286
imp 14287 89
imp 14288 89
imp 14274 14289
imp 14290 89
imp 14291 89
imp 12227 14292
imp 14293 89
imp 14294 89
all 14295
imp 14296 89
imp 2553 14297
imp 4130 1814
imp 14299 89
imp 14298 14300
imp 14301 89
imp 7952 1814
imp 4290 7969
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 7975 3996
imp 3990 14309
imp 14310 89
imp 14308 14311
imp 14312 89
imp 14313 89
imp 14303 14314
imp 14315 89
imp 14316 89
imp 4276 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 2553 14322
imp 14323 4309
imp 14324 89
imp 3981 1208
imp 14326 89
imp 14327 89
all 14328
imp 14329 89
imp 1218 3996
imp 3990 14331
imp 14332 89
imp 14330 14333
imp 14334 89
imp 14335 89
imp 1176 14336
imp 14337 89
imp 14338 89
imp 3950 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
imp 2553 14344
imp 14345 7429
imp 14346 89
= 142 128
imp 14347 14348
imp 14325 14349
imp 14302 14350
= 14275 0
imp 14352 4642
* 2953 506
= 64 14354
imp 14355 89
imp 8485 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
imp 14352 89
imp 14362 4401
imp 4395 14363
imp 14364 89
imp 14361 14365
imp 14366 89
imp 14367 89
imp 14353 14368
imp 14369 89
imp 14370 89
imp 8471 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 4328 14376
imp 14377 8504
imp 14378 89
imp 8118 298
imp 4442 8135
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 8141 4401
imp 4395 14386
imp 14387 89
imp 14385 14388
imp 14389 89
imp 14390 89
imp 14380 14391
imp 14392 89
imp 14393 89
imp 4428 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 4328 14399
imp 14400 4461
imp 14401 89
imp 14108 89
all 14403
imp 14404 89
imp 4328 14405
imp 14406 7861
imp 14407 89
= 506 8
imp 14408 14409
imp 14402 14410
imp 14379 14411
all 14412
= 14354 0
imp 14414 1175
* 7654 646
= 64 14416
imp 14417 89
imp 4534 14418
imp 14419 89
imp 14420 89
all 14421
imp 14422 89
imp 14414 89
imp 14424 4549
imp 4543 14425
imp 14426 89
imp 14423 14427
imp 14428 89
imp 14429 89
imp 14415 14430
imp 14431 89
imp 14432 89
imp 4503 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
imp 4497 14438
imp 14439 4567
imp 14440 89
imp 8246 298
imp 4590 8249
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 8255 4549
imp 4543 14448
imp 14449 89
imp 14447 14450
imp 14451 89
imp 14452 89
imp 14442 14453
imp 14454 89
imp 14455 89
imp 4576 14456
imp 14457 89
imp 14458 89
all 14459
imp 14460 89
imp 4497 14461
imp 14462 4609
imp 14463 89
imp 4497 11035
imp 14465 7992
imp 14466 89
imp 14467 2810
imp 14464 14468
imp 14441 14469
all 14470
all 14471
* 7654 142
= 14473 0
imp 14474 1175
* 7784 506
= 64 14476
imp 14477 89
imp 4746 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 14474 89
imp 14484 4761
imp 4755 14485
imp 14486 89
imp 14483 14487
imp 14488 89
imp 14489 89
imp 14475 14490
imp 14491 89
imp 14492 89
imp 4715 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 4709 14498
imp 14499 4779
imp 14500 89
= 7654 0
imp 14502 298
= 64 7784
imp 14504 89
imp 4802 14505
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
imp 14502 89
imp 14511 4761
imp 4755 14512
imp 14513 89
imp 14510 14514
imp 14515 89
imp 14516 89
imp 14503 14517
imp 14518 89
imp 14519 89
imp 4788 14520
imp 14521 89
imp 14522 89
all 14523
imp 14524 89
imp 4709 14525
imp 14526 4821
imp 14527 89
imp 8133 1893
imp 14529 89
imp 14530 89
all 14531
imp 14532 89
imp 1858 4761
imp 4755 14534
imp 14535 89
imp 14533 14536
imp 14537 89
imp 14538 89
imp 1877 14539
imp 14540 89
imp 14541 89
imp 8117 14542
imp 14543 89
imp 14544 89
all 14545
imp 14546 89
imp 4709 14547
imp 14548 8158
imp 14549 89
imp 14550 2810
imp 14528 14551
imp 14501 14552
all 14553
all 14554
all 14555
imp 207 14556
imp 7443 14557
imp 4906 2737
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 2706 4921
imp 4915 14564
imp 14565 89
imp 14563 14566
imp 14567 89
imp 14568 89
imp 2735 14569
imp 14570 89
imp 14571 89
imp 4875 14572
imp 14573 89
imp 14574 89
all 14575
imp 14576 89
imp 4869 14577
imp 14578 4939
imp 14579 89
imp 4962 2759
imp 14581 89
imp 14582 89
all 14583
imp 14584 89
imp 2555 4921
imp 4915 14586
imp 14587 89
imp 14585 14588
imp 14589 89
imp 14590 89
imp 2757 14591
imp 14592 89
imp 14593 89
imp 4948 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
imp 4869 14599
imp 14600 4981
imp 14601 89
imp 4869 11388
imp 14603 8889
imp 14604 89
imp 14605 2810
imp 14602 14606
imp 14580 14607
all 14608
all 14609
all 14610
imp 207 14611
imp 1313 14612
all 14613
spec 2859 506 3855
spec 14614 907 14615
spec 14558 5 14616
mp 7412 14617 9721
spec 9711 5 9712
= 696 4361
imp 14620 89
all 14621
imp 14622 89
+ 4366 142
= 17 14624
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
imp 14623 14629
imp 14630 89
imp 14631 89
imp 4475 14632
imp 14633 89
imp 14634 89
imp 357 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
imp 14640 89
all 14641
imp 14642 89
imp 4698 253
spec 2862 646 3855
spec 14644 5 14645
mp 14643 14646 3855
mp 331 14619 14647
mp 5256 14648 5318
intro 14649
mp 1313 14618 14650
spec 14472 127 14651
spec 14413 17 14652
spec 14351 142 14653
imp 12242 1307
imp 14655 89
imp 14656 89
all 14657
imp 14658 89
imp 14659 4117
imp 14660 89
imp 14661 89
imp 4335 14662
imp 14663 89
imp 14664 89
imp 12227 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 2553 14670
imp 14671 14300
imp 14672 89
s 14275
+ 14674 1
= 14675 7711
imp 14676 89
all 14677
imp 14678 89
+ 7716 14275
= 17 14680
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 14679 14685
imp 14686 89
imp 14687 89
imp 7708 14688
imp 14689 89
imp 14690 89
imp 357 14691
imp 14692 89
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
= 696 7794
imp 14700 89
all 14701
imp 14702 89
+ 7799 142
= 17 14704
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
imp 14703 14709
imp 14710 89
imp 14711 89
imp 7791 14712
imp 14713 89
imp 14714 89
imp 357 14715
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
imp 7819 119
imp 14723 14724
= 696 7920
imp 14726 89
all 14727
imp 14728 89
+ 7925 142
= 17 14730
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
imp 14729 14735
imp 14736 89
imp 14737 89
imp 7917 14738
imp 14739 89
imp 14740 89
imp 357 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
imp 7945 119
imp 14749 14750
all 14751
spec 2079 907 3855
spec 14752 1 14753
spec 14725 1256 14754
mp 7736 14755 3855
* 2953 127
s 14757
+ 14758 1
= 14759 7794
imp 14760 89
all 14761
imp 14762 89
+ 7799 14757
= 17 14764
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
imp 14763 14769
imp 14770 89
imp 14771 89
imp 7791 14772
imp 14773 89
imp 14774 89
imp 357 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
imp 4698 14783
spec 947 646 3855
spec 14784 5 14785
mp 14643 14786 3855
mp 14699 14756 14787
subst 14673 1 1256 14788 3855
mp 14272 14654 14789
mp 14243 14790 3855
mp 14220 14791 3855
subst 6292 6290 148 14183 14792
intro 14793
mp 3552 3855 3855
intro 14795
intro 14796
mp 14174 3855 14797
intro 14798
dne 14799
mp 3552 14794 14800
intro 14801
mp 7736 3855 3855
intro 14803
intro 14804
mp 14174 3855 14805
intro 14806
dne 14807
mp 7736 14802 14808
intro 14809
mp 14175 14810 3855
mp 14178 3855 14811
intro 14812
gen 14813
mp 14177 3855 14814
intro 14815
dne 14816
intro 14817
mp 2946 3855 3855
intro 14819
intro 14820
mp 2948 3855 14821
intro 14822
dne 14823
mp 2946 14818 14824
intro 14825
mp 2898 3855 3855
intro 14827
intro 14828
mp 2948 3855 14829
intro 14830
dne 14831
mp 2898 14826 14832
intro 14833
mp 2949 14834 3855
mp 14173 3855 14835
intro 14836
gen 14837
mp 2951 3855 14838
intro 14839
dne 14840
intro 14841
intro 14842
intro 14843
gen 14844
gen 14845
gen 14846
gen 14847
gen 14848
mp 3053 14172 14849
intro 14850
imp 2039 253
all 14852
imp 2862 14853
all 14854
imp 2026 253
all 14856
ind 2862
spec 2027 1 3855
mp 2026 14859 3855
subst 3608 1 51 14860 5574
spec 259 0 3855
subst 253 51 1 14861 14862
intro 14863
gen 14864
mp 14857 14858 14865
imp 12397 396
all 14867
all 14868
imp 14869 12417
imp 14870 89
imp 14871 89
imp 357 14872
imp 14873 89
imp 14874 89
all 14875
imp 14876 89
imp 14877 89
all 14878
imp 14879 89
= 5 266
imp 14881 89
imp 1282 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14880 14887
spec 2063 5 3855
spec 14888 1 14889
mp 2039 14890 3855
subst 1163 5 2054 3855 5317
= 249 261
imp 14893 89
all 14894
imp 14895 89
= 249 695
imp 14897 89
all 14898
imp 14899 89
= 249 702
imp 14901 89
all 14902
imp 14903 89
imp 253 14904
imp 14900 14905
spec 418 183 3855
spec 14906 1 14907
spec 259 17 3855
mp 14896 14908 14909
imp 1282 253
spec 14911 1 3855
mp 2053 14912 3855
mp 253 14910 14913
subst 253 2054 5 14892 14914
intro 14915
mp 2055 3855 3855
intro 14917
intro 14918
mp 2057 3855 14919
intro 14920
dne 14921
mp 2055 14916 14922
intro 14923
mp 2053 3855 3855
intro 14925
intro 14926
mp 2057 3855 14927
intro 14928
dne 14929
mp 2053 14924 14930
intro 14931
mp 2058 14932 3855
mp 331 3855 14933
intro 14934
gen 14935
mp 2060 14891 14936
intro 14937
dne 14938
intro 14939
gen 14940
intro 14941
gen 14942
mp 14855 14866 14943
mp 2863 14851 14944
intro 14945
= 1 18
= 13 0
mp 2841 3855 3855
intro 14949
intro 14950
mp 2843 3855 14951
intro 14952
dne 14953
mp 2835 14954 3855
subst 1163 5 0 14955 5317
mp 2846 3855 3855
intro 14957
intro 14958
mp 2848 3855 14959
intro 14960
dne 14961
mp 2835 14962 3855
subst 3608 1 0 14963 5574
subst 5576 0 1 14964 5578
subst 14948 0 5 14956 14965
refl 8
law 14967
subst 14947 8 0 14966 14968
mp 2836 3855 3855
intro 14970
intro 14971
mp 2838 3855 14972
intro 14973
dne 14974
mp 2835 14975 3855
subst 5514 0 8 14969 14976
mp 2810 3855 14977
intro 14978
imp 10812 1814
imp 4290 10815
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 10821 3996
imp 3990 14986
imp 14987 89
imp 14985 14988
imp 14989 89
imp 14990 89
imp 14980 14991
imp 14992 89
imp 14993 89
imp 4276 14994
imp 14995 89
imp 14996 89
all 14997
imp 14998 89
imp 11137 10895
imp 15000 89
imp 15001 89
all 15002
imp 15003 89
imp 15004 10904
imp 15005 89
imp 15006 89
imp 14048 15007
imp 15008 89
imp 15009 89
imp 11121 15010
imp 15011 89
imp 15012 89
all 15013
imp 15014 89
imp 3981 2759
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
imp 2555 3996
imp 3990 15021
imp 15022 89
imp 15020 15023
imp 15024 89
imp 15025 89
imp 3380 15026
imp 15027 89
imp 15028 89
imp 3950 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
= 127 25
imp 15034 15035
imp 15015 15036
imp 14999 15037
= 3623 0
imp 15039 2554
= 64 3114
imp 15041 89
imp 4386 15042
imp 15043 89
imp 15044 89
all 15045
imp 15046 89
imp 15039 89
imp 15048 4401
imp 4395 15049
imp 15050 89
imp 15047 15051
imp 15052 89
imp 15053 89
imp 15040 15054
imp 15055 89
imp 15056 89
imp 4334 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 4836 298
imp 4442 10958
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
imp 15068 10967
imp 15069 89
imp 15070 89
imp 15063 15071
imp 15072 89
imp 15073 89
imp 4428 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 7839 10895
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 10901 4401
imp 4395 15085
imp 15086 89
imp 15084 15087
imp 15088 89
imp 15089 89
imp 10893 15090
imp 15091 89
imp 15092 89
imp 7825 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
= 142 8
imp 15098 15099
imp 15079 15100
imp 15062 15101
all 15102
= 3114 0
imp 15104 1175
= 64 3615
imp 15106 89
imp 4534 15107
imp 15108 89
imp 15109 89
all 15110
imp 15111 89
imp 15104 89
imp 15113 4549
imp 4543 15114
imp 15115 89
imp 15112 15116
imp 15117 89
imp 15118 89
imp 15105 15119
imp 15120 89
imp 15121 89
imp 4503 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
imp 7035 298
= 64 857
imp 15129 89
imp 4590 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
imp 11551 4549
imp 4543 15136
imp 15137 89
imp 15135 15138
imp 15139 89
imp 15140 89
imp 15128 15141
imp 15142 89
imp 15143 89
imp 4576 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 7967 10958
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
imp 10964 4549
imp 4543 15155
imp 15156 89
imp 15154 15157
imp 15158 89
imp 15159 89
imp 10956 15160
imp 15161 89
imp 15162 89
imp 7951 15163
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
imp 15168 2810
imp 15149 15169
imp 15127 15170
all 15171
all 15172
* 857 142
= 15174 0
imp 15175 1175
* 1614 506
= 64 15177
imp 15178 89
imp 4746 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
imp 15175 89
imp 15185 4761
imp 4755 15186
imp 15187 89
imp 15184 15188
imp 15189 89
imp 15190 89
imp 15176 15191
imp 15192 89
imp 15193 89
imp 4715 15194
imp 15195 89
imp 15196 89
all 15197
imp 15198 89
imp 11657 298
= 64 1614
imp 15201 89
imp 4802 15202
imp 15203 89
imp 15204 89
all 15205
imp 15206 89
imp 11658 4761
imp 4755 15208
imp 15209 89
imp 15207 15210
imp 15211 89
imp 15212 89
imp 15200 15213
imp 15214 89
imp 15215 89
imp 4788 15216
imp 15217 89
imp 15218 89
all 15219
imp 15220 89
imp 14547 2810
imp 15221 15222
imp 15199 15223
all 15224
all 15225
all 15226
imp 207 15227
imp 2555 15228
imp 2553 15229
imp 11388 2810
imp 14599 15231
imp 14577 15232
all 15233
all 15234
all 15235
imp 207 15236
imp 1313 15237
imp 4328 15238
all 15239
spec 2821 506 3855
spec 15240 142 15241
spec 15230 127 15242
mp 2833 15243 3855
mp 1858 15244 3855
mp 1218 15245 3855
spec 15173 17 15246
spec 15103 5 15247
spec 15038 1 15248
mp 2834 3855 3855
intro 15250
intro 15251
mp 2838 3855 15252
intro 15253
dne 15254
mp 2833 15255 3855
mp 2756 15249 15256
mp 2840 3855 3855
intro 15258
intro 15259
mp 2843 3855 15260
intro 15261
dne 15262
mp 2833 15263 3855
mp 2778 15257 15264
mp 2845 3855 3855
intro 15266
intro 15267
mp 2848 3855 15268
intro 15269
dne 15270
mp 2833 15271 3855
mp 2809 15265 15272
mp 2810 3855 15273
intro 15274
mp 2835 14979 15275
intro 15276
dne 15277
intro 15278
intro 15279
intro 15280
gen 15281
gen 15282
gen 15283
intro 15284
intro 15285
gen 15286
gen 15287
gen 15288
mp 2860 14946 15289
intro 15290
= 127 18
imp 4109 2759
imp 15293 89
imp 15294 89
all 15295
imp 15296 89
imp 15297 15023
imp 15298 89
imp 15299 89
imp 2757 15300
imp 15301 89
imp 15302 89
imp 4095 15303
imp 15304 89
imp 15305 89
all 15306
= 142 2654
imp 15104 299
imp 7967 15107
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
imp 15314 15116
imp 15315 89
imp 15316 89
imp 15309 15317
imp 15318 89
imp 15319 89
imp 7951 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
= 1 9110
imp 15325 15326
imp 3949 2655
imp 10812 2655
imp 2664 3967
all 15330
all 15331
imp 15332 2685
imp 15333 89
imp 15334 89
imp 357 15335
imp 15336 89
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
= 2697 3623
imp 15344 89
imp 15343 15345
imp 15346 89
imp 15347 89
all 15348
imp 15349 89
= 3991 69
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
imp 10821 15355
imp 3990 15356
imp 15357 89
imp 15350 15358
imp 15359 89
imp 15360 89
imp 15329 15361
imp 15362 89
imp 15363 89
imp 15328 15364
imp 15365 89
= 9110 0
imp 4333 15367
imp 15039 15367
+ 1614 857
= 184 15370
imp 15371 89
all 15372
imp 15373 89
imp 15374 4356
all 15375
all 15376
+ 824 653
s 15378
* 15379 5
s 15380
= 799 15381
imp 15382 89
all 15383
imp 15384 89
* 1 15381
+ 15386 127
= 17 15387
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
imp 15385 15392
imp 15393 89
imp 15394 89
imp 15377 15395
imp 15396 89
imp 15397 89
imp 357 15398
imp 15399 89
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
imp 15406 15042
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
imp 15411 15051
imp 15412 89
imp 15413 89
imp 15369 15414
imp 15415 89
imp 15416 89
imp 15368 15417
imp 15418 89
= 3615 0
imp 15420 299
= 64 3105
imp 15422 89
imp 8133 15423
imp 15424 89
imp 15425 89
all 15426
imp 15427 89
imp 15420 89
imp 15429 4761
imp 4755 15430
imp 15431 89
imp 15428 15432
imp 15433 89
imp 15434 89
imp 15421 15435
imp 15436 89
imp 15437 89
imp 8117 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
= 1 9114
imp 15443 15444
all 15445
imp 15419 15446
= 3105 0
imp 15448 299
= 64 7336
imp 15450 89
imp 8867 15451
imp 15452 89
imp 15453 89
all 15454
imp 15455 89
imp 15448 89
imp 15457 4921
imp 4915 15458
imp 15459 89
imp 15456 15460
imp 15461 89
imp 15462 89
imp 15449 15463
imp 15464 89
imp 15465 89
imp 8853 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 15471 1163
all 15472
imp 15322 15473
all 15474
imp 8133 1121
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
imp 1131 4761
imp 4755 15481
imp 15482 89
imp 15480 15483
imp 15484 89
imp 15485 89
imp 300 15486
imp 15487 89
imp 15488 89
imp 8117 15489
imp 15490 89
imp 6772 299
imp 1073 6790
all 15493
all 15494
imp 15495 1108
imp 15496 89
imp 15497 89
imp 357 15498
imp 15499 89
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
imp 15506 1893
imp 15507 89
imp 15508 89
all 15509
imp 15510 89
imp 1858 6819
imp 6813 15512
imp 15513 89
imp 15511 15514
imp 15515 89
imp 15516 89
imp 1877 15517
imp 15518 89
imp 15519 89
imp 15492 15520
imp 15521 89
imp 15522 89
all 15523
imp 15524 89
imp 15525 1163
all 15526
imp 15491 15527
all 15528
all 15529
spec 2176 653 3855
spec 15530 2698 15531
spec 15475 2654 15532
spec 15447 59 15533
imp 11137 11424
imp 15535 89
imp 15536 89
all 15537
imp 15538 89
imp 15539 11437
imp 15540 89
imp 15541 89
imp 14048 15542
imp 15543 89
imp 15544 89
imp 11121 15545
imp 15546 89
imp 4836 1814
imp 6307 11474
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 15553 11487
imp 15554 89
imp 15555 89
imp 15548 15556
imp 15557 89
imp 15558 89
imp 6293 15559
imp 15560 89
imp 5543 10895
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
imp 15566 15087
imp 15567 89
imp 15568 89
imp 14048 15569
imp 15570 89
imp 15571 89
imp 5529 15572
imp 15573 89
* 1 163
= 15575 3114
imp 15576 89
imp 15406 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
= 4396 163
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
imp 15048 15587
imp 4395 15588
imp 15589 89
imp 15582 15590
imp 15591 89
imp 15592 89
imp 15369 15593
imp 15594 89
imp 15595 89
imp 15368 15596
imp 15597 89
imp 15574 15598
imp 15561 15599
imp 10901 15600
imp 10964 15601
imp 4497 15602
imp 7035 2554
= 1729 857
imp 15605 89
imp 7570 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
= 4544 17
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 11551 15616
imp 4543 15617
imp 15618 89
imp 15611 15619
imp 15620 89
imp 15621 89
imp 15604 15622
imp 15623 89
imp 15624 89
imp 7556 15625
imp 15626 89
imp 7756 10958
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 15632 15157
imp 15633 89
imp 15634 89
imp 15548 15635
imp 15636 89
imp 15637 89
imp 7742 15638
imp 15639 89
= 9114 0
imp 4502 15641
imp 15104 15641
+ 1816 1614
= 184 15644
imp 15645 89
all 15646
imp 15647 89
imp 15648 4520
all 15649
all 15650
s 2660
* 15652 5
s 15653
= 799 15654
imp 15655 89
all 15656
imp 15657 89
* 1 15654
+ 15659 127
= 17 15660
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
imp 15658 15665
imp 15666 89
imp 15667 89
imp 15651 15668
imp 15669 89
imp 15670 89
imp 357 15671
imp 15672 89
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
all 15677
imp 15678 89
= 2697 3615
imp 15680 89
imp 15679 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
= 4544 69
imp 15687 89
all 15688
imp 15689 89
imp 15690 89
imp 15113 15691
imp 4543 15692
imp 15693 89
imp 15686 15694
imp 15695 89
imp 15696 89
imp 15643 15697
imp 15698 89
imp 15699 89
imp 15642 15700
imp 15701 89
imp 15640 15702
imp 15627 15703
imp 10964 15704
imp 11551 15705
imp 4709 15706
all 15707
imp 4714 4642
imp 11657 4642
imp 4668 4732
all 15711
all 15712
imp 15713 4687
imp 15714 89
imp 15715 89
imp 357 15716
imp 15717 89
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
all 15722
imp 15723 89
= 1729 1614
imp 15725 89
imp 15724 15726
imp 15727 89
imp 15728 89
all 15729
imp 15730 89
= 4756 17
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
imp 11658 15736
imp 4755 15737
imp 15738 89
imp 15731 15739
imp 15740 89
imp 15741 89
imp 15710 15742
imp 15743 89
imp 15744 89
imp 15709 15745
imp 15746 89
imp 4802 15130
imp 15748 89
imp 15749 89
all 15750
imp 15751 89
imp 11551 4761
imp 4755 15753
imp 15754 89
imp 15752 15755
imp 15756 89
imp 15757 89
imp 15128 15758
imp 15759 89
imp 15760 89
imp 4788 15761
imp 15762 89
= 10627 0
imp 4714 15764
imp 15420 15764
+ 2563 824
= 184 15767
imp 15768 89
all 15769
imp 15770 89
imp 15771 4732
all 15772
all 15773
+ 1614 646
s 15775
* 15776 5
s 15777
= 799 15778
imp 15779 89
all 15780
imp 15781 89
* 1 15778
+ 15783 127
= 17 15784
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
imp 15782 15789
imp 15790 89
imp 15791 89
imp 15774 15792
imp 15793 89
imp 15794 89
imp 357 15795
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
= 2697 3105
imp 15804 89
imp 15803 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
= 4756 69
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
imp 15429 15815
imp 4755 15816
imp 15817 89
imp 15810 15818
imp 15819 89
imp 15820 89
imp 15766 15821
imp 15822 89
imp 15823 89
imp 15765 15824
imp 15825 89
imp 15763 15826
imp 15747 15827
imp 11551 15828
imp 11658 15829
imp 4869 15830
all 15831
all 15832
= 1614 0
imp 15834 89
imp 15834 1175
= 1729 1816
imp 15837 89
imp 4906 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
= 4916 17
imp 15844 89
all 15845
imp 15846 89
imp 15847 89
imp 15835 15848
imp 4915 15849
imp 15850 89
imp 15843 15851
imp 15852 89
imp 15853 89
imp 15836 15854
imp 15855 89
imp 15856 89
imp 4875 15857
imp 15858 89
imp 4962 15202
imp 15860 89
imp 15861 89
all 15862
imp 15863 89
imp 11658 4921
imp 4915 15865
imp 15866 89
imp 15864 15867
imp 15868 89
imp 15869 89
imp 15200 15870
imp 15871 89
imp 15872 89
imp 4948 15873
imp 15874 89
imp 4874 2655
imp 15448 2655
imp 2664 4892
all 15878
all 15879
imp 15880 2685
imp 15881 89
imp 15882 89
imp 357 15883
imp 15884 89
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
all 15889
imp 15890 89
= 2697 7336
imp 15892 89
imp 15891 15893
imp 15894 89
imp 15895 89
all 15896
imp 15897 89
= 4916 69
imp 15899 89
all 15900
imp 15901 89
imp 15902 89
imp 15457 15903
imp 4915 15904
imp 15905 89
imp 15898 15906
imp 15907 89
imp 15908 89
imp 15877 15909
imp 15910 89
imp 15911 89
imp 15876 15912
imp 15913 89
imp 15875 15914
imp 15859 15915
imp 11658 15916
imp 15835 15917
imp 6767 15918
all 15919
all 15920
all 15921
= 1816 0
imp 15923 89
imp 15923 1175
= 1729 2563
imp 15926 89
imp 6804 15927
imp 15928 89
imp 15929 89
all 15930
imp 15931 89
= 6814 17
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
imp 15924 15937
imp 6813 15938
imp 15939 89
imp 15932 15940
imp 15941 89
imp 15942 89
imp 15925 15943
imp 15944 89
imp 15945 89
imp 6773 15946
imp 15947 89
imp 6895 1893
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 15953 15514
imp 15954 89
imp 15955 89
imp 1966 15956
imp 15957 89
imp 15958 89
imp 6881 15959
imp 15960 89
imp 6772 2655
= 13085 0
imp 15963 2655
imp 2664 6790
all 15965
all 15966
imp 15967 2685
imp 15968 89
imp 15969 89
imp 357 15970
imp 15971 89
imp 15972 89
all 15973
imp 15974 89
imp 15975 89
all 15976
imp 15977 89
* 2563 506
= 2697 15979
imp 15980 89
imp 15978 15981
imp 15982 89
imp 15983 89
all 15984
imp 15985 89
imp 15963 89
= 6814 69
imp 15988 89
all 15989
imp 15990 89
imp 15991 89
imp 15987 15992
imp 6813 15993
imp 15994 89
imp 15986 15995
imp 15996 89
imp 15997 89
imp 15964 15998
imp 15999 89
imp 16000 89
imp 15962 16001
imp 16002 89
imp 15961 16003
imp 15948 16004
imp 1858 16005
imp 15924 16006
imp 9402 16007
all 16008
all 16009
all 16010
all 16011
= 59 4504
imp 16013 89
all 16014
imp 16015 89
= 1 4340
imp 1162 16017
imp 16016 16018
all 16019
imp 16020 89
imp 9448 16021
imp 16022 89
imp 9439 2595
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
= 9449 17
imp 16029 89
all 16030
imp 16031 89
imp 16032 89
imp 2555 16033
imp 9448 16034
imp 16035 89
imp 16028 16036
imp 16037 89
imp 16038 89
imp 2562 16039
imp 16040 89
imp 16041 89
imp 9408 16042
imp 16043 89
imp 9530 1893
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
imp 1858 9454
imp 9448 16050
imp 16051 89
imp 16049 16052
imp 16053 89
imp 16054 89
imp 1966 16055
imp 16056 89
imp 16057 89
imp 9516 16058
imp 16059 89
imp 9407 2655
imp 2664 9425
all 16062
all 16063
imp 16064 2685
imp 16065 89
imp 16066 89
imp 357 16067
imp 16068 89
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
imp 16075 2700
imp 16076 89
imp 16077 89
all 16078
imp 16079 89
= 9449 69
imp 16081 89
all 16082
imp 16083 89
imp 16084 89
imp 2706 16085
imp 9448 16086
imp 16087 89
imp 16080 16088
imp 16089 89
imp 16090 89
imp 2659 16091
imp 16092 89
imp 16093 89
imp 16061 16094
imp 16095 89
imp 16060 16096
imp 16044 16097
imp 1858 16098
imp 2555 16099
imp 16023 16100
all 16101
all 16102
all 16103
all 16104
all 16105
spec 2733 653 3855
spec 16106 646 16107
spec 16012 506 16108
spec 15922 127 16109
spec 15833 17 16110
spec 15708 5 16111
spec 15603 1 16112
mp 4328 16113 3855
mp 10901 16114 3855
mp 2555 16115 3855
mp 15547 16116 3855
mp 15305 16117 3855
mp 15366 15534 16118
spec 15327 142 16119
mp 15062 16120 3855
mp 15308 3855 16121
intro 16122
gen 16123
mp 15307 3855 16124
intro 16125
dne 16126
mp 15292 3855 16127
intro 16128
gen 16129
mp 2777 3855 16130
intro 16131
dne 16132
intro 16133
intro 16134
intro 16135
gen 16136
gen 16137
gen 16138
intro 16139
intro 16140
intro 16141
gen 16142
gen 16143
gen 16144
mp 2822 15291 16145
intro 16146
imp 3949 15367
imp 10812 15367
imp 15374 3967
all 16150
all 16151
imp 16152 15395
imp 16153 89
imp 16154 89
imp 357 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
* 1 309
= 16164 3623
imp 16165 89
imp 16163 16166
imp 16167 89
imp 16168 89
all 16169
imp 16170 89
= 3991 309
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
imp 10821 16176
imp 3990 16177
imp 16178 89
imp 16171 16179
imp 16180 89
imp 16181 89
imp 16149 16182
imp 16183 89
imp 16184 89
imp 16148 16185
imp 16186 89
imp 11137 2595
imp 16188 89
imp 16189 89
all 16190
imp 16191 89
imp 2555 11434
imp 3990 16193
imp 16194 89
imp 16192 16195
imp 16196 89
imp 16197 89
imp 2562 16198
imp 16199 89
imp 16200 89
imp 11121 16201
imp 16202 89
imp 4333 15641
imp 15039 15641
imp 15648 4356
all 16206
all 16207
imp 16208 15668
imp 16209 89
imp 16210 89
imp 357 16211
imp 16212 89
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
all 16217
imp 16218 89
* 1 2336
= 16220 3114
imp 16221 89
imp 16219 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
= 4396 2336
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
imp 15048 16232
imp 4395 16233
imp 16234 89
imp 16227 16235
imp 16236 89
imp 16237 89
imp 16205 16238
imp 16239 89
imp 16240 89
imp 16204 16241
imp 16242 89
= 4498 5
imp 16244 89
all 16245
imp 16246 89
imp 16247 3607
imp 4543 16248
spec 11924 824 11925
spec 16249 51 16250
mp 4395 3855 3855
intro 16252
intro 16253
mp 4496 3855 16254
intro 16255
dne 16256
mp 4395 16251 16257
mp 4333 16258 3855
mp 11914 11915 16259
intro 16260
dne 16261
intro 16262
mp 16204 3855 16263
= 0 3623
= 249 3114
imp 16266 89
all 16267
imp 16268 89
spec 9711 3623 9712
* 857 5
= 249 16271
imp 16272 89
all 16273
imp 16274 89
imp 253 16275
imp 7040 16276
spec 418 653 3855
spec 16277 646 16278
= 0 653
imp 16280 89
= 2 824
imp 16282 89
all 16283
imp 16284 89
spec 5265 653 5266
spec 112 653 3855
mp 16285 16286 16287
subst 206 0 653 3855 5271
mp 4836 3855 16289
intro 16290
mp 16281 16288 16291
mp 4841 16279 16292
= 0 646
imp 16294 89
= 2 653
imp 16296 89
all 16297
imp 16298 89
spec 5265 646 5266
spec 112 646 3855
mp 16299 16300 16301
subst 206 0 646 3855 5271
mp 4642 3855 16303
intro 16304
mp 16295 16302 16305
mp 4647 16293 16306
mp 16269 16270 16307
= 1 3114
refl 3623
law 16310
subst 16309 3623 0 3855 16311
mp 16265 16308 16312
intro 16313
mp 15039 16314 3855
intro 16315
dne 16316
intro 16317
mp 16205 3855 16318
= 12027 15381
imp 16320 89
all 16321
imp 16322 89
+ 15386 2336
= 17 16324
imp 16325 89
all 16326
imp 16327 89
imp 16328 89
imp 16323 16329
imp 16330 89
imp 16331 89
imp 16152 16332
imp 16333 89
imp 16334 89
imp 357 16335
imp 16336 89
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
* 59 309
= 16344 3623
imp 16345 89
imp 16343 16346
imp 16347 89
spec 16225 59 3855
= 1531 15654
imp 16350 89
all 16351
imp 16352 89
+ 15659 1529
= 17 16354
imp 16355 89
all 16356
imp 16357 89
imp 16358 89
imp 16353 16359
imp 16360 89
imp 16361 89
imp 16208 16362
imp 16363 89
imp 16364 89
imp 357 16365
imp 16366 89
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
all 16371
imp 16372 89
imp 6307 16373
imp 12096 4520
all 16375
all 16376
* 646 127
s 16378
+ 16379 1
= 16380 12103
imp 16381 89
all 16382
imp 16383 89
+ 12108 16378
= 17 16385
imp 16386 89
all 16387
imp 16388 89
imp 16389 89
imp 16384 16390
imp 16391 89
imp 16392 89
imp 16377 16393
imp 16394 89
imp 16395 89
imp 357 16396
imp 16397 89
imp 16398 89
all 16399
imp 16400 89
imp 16401 89
all 16402
imp 16403 89
imp 11696 16404
all 16405
= 696 2873
imp 16407 89
all 16408
imp 16409 89
+ 2878 142
= 17 16411
imp 16412 89
all 16413
imp 16414 89
imp 16415 89
imp 16410 16416
imp 16417 89
imp 16418 89
imp 4279 16419
imp 16420 89
imp 16421 89
imp 357 16422
imp 16423 89
imp 16424 89
all 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
+ 3951 646
= 184 16431
imp 16432 89
all 16433
imp 16434 89
imp 16435 4732
all 16436
all 16437
+ 1816 142
s 16439
* 16440 5
s 16441
= 1531 16442
imp 16443 89
all 16444
imp 16445 89
* 1 16442
+ 16447 1529
= 17 16448
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
imp 16446 16453
imp 16454 89
imp 16455 89
imp 16438 16456
imp 16457 89
imp 16458 89
imp 357 16459
imp 16460 89
imp 16461 89
all 16462
imp 16463 89
imp 16464 89
all 16465
imp 16466 89
imp 11775 16467
all 16468
all 16469
imp 4386 16470
imp 817 4892
all 16472
all 16473
imp 16474 895
imp 16475 89
imp 16476 89
imp 357 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
imp 1525 4892
all 16486
all 16487
imp 16488 1549
imp 16489 89
imp 16490 89
imp 357 16491
imp 16492 89
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
all 16497
imp 16498 89
imp 16485 16499
all 16500
all 16501
imp 11696 16502
all 16503
spec 1566 824 3855
spec 16504 506 16505
spec 16471 5 16506
mp 16430 16507 3855
spec 16406 142 16508
spec 16374 1 16509
mp 11137 16510 3855
mp 16343 3855 16511
* 69 2336
= 16513 1
* 12170 1729
* 2459 12170
= 16516 1
* 653 1729
* 824 12170
= 16519 3991
refl 16518
law 16521
subst 16520 1729 646 3855 16522
= 16516 12171
refl 16515
law 16525
subst 16524 12170 653 3855 16526
subst 16517 16518 3623 16523 16527
* 5 2464
* 1 16529
= 1 16516
* 1 2464
* 5 16532
* 5 11082
* 17 16534
= 16535 1
* 64 2464
spec 12176 2464 12178
* 59 2464
* 69 11082
* 1 11082
= 16540 16541
refl 16539
law 16543
subst 16542 59 64 12185 16544
= 1 16540
spec 84 2464 12195
subst 16546 16539 16533 16547 16544
subst 16536 16539 16537 16545 16548
subst 16536 16537 16530 16538 16549
* 127 1729
* 5 16551
* 142 12170
* 17 16553
= 16554 70
= 16553 1
* 5 2336
= 16557 59
refl 16164
law 16559
subst 16558 309 2464 12679 16560
* 1465 17
* 12164 1
* 5 1132
= 16563 16564
spec 85 127 12177
spec 16565 17 16566
* 420 17
* 2273 127
= 16569 1465
spec 12677 1 12678
refl 16568
law 16572
subst 16570 420 1465 16571 16573
= 1 16569
* 2273 1
* 142 59
= 16576 16577
* 2241 1
* 506 59
= 16579 16580
all 16581
spec 86 127 3855
spec 16582 1 16583
spec 16578 17 16584
subst 16575 16568 16551 16585 16573
subst 16556 16568 16562 16574 16586
subst 16556 16562 16164 16567 16587
subst 16556 16164 16532 16561 16588
refl 16552
law 16590
subst 16555 16551 16532 16589 16591
* 2459 1
* 17 1132
= 16593 16594
spec 12193 127 12194
spec 16595 1729 16596
subst 16517 16552 16533 16592 16597
subst 16517 16533 16530 16550 16598
subst 16531 16515 16530 16599 16526
* 64 309
* 12160 2336
= 16602 12174
refl 16601
law 16604
subst 16603 309 2464 12679 16605
= 16513 16220
refl 16344
law 16608
subst 16607 59 64 12185 16609
subst 16514 16601 16537 16606 16610
subst 16514 16537 16530 16538 16611
subst 16514 16530 16515 16600 16612
subst 16514 16515 3623 16528 16613
mp 16345 16512 16614
intro 16615
mp 16348 16349 16616
intro 16617
mp 16227 3855 16618
= 4396 142
imp 16620 89
all 16621
imp 16622 89
imp 16623 89
= 4544 506
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
= 4544 2241
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
imp 4549 16634
imp 16629 16635
imp 4709 16636
imp 4761 15815
imp 15736 16638
imp 4869 16639
all 16640
spec 2537 824 3855
spec 16641 127 16642
spec 16637 17 16643
mp 4497 16644 3855
= 3261 824
imp 16646 89
imp 4386 16647
imp 16648 89
imp 16649 89
all 16650
imp 16651 89
imp 10964 16624
imp 4395 16653
imp 16654 89
imp 16652 16655
imp 16656 89
imp 16657 89
imp 7006 16658
imp 16659 89
imp 16660 89
imp 4334 16661
imp 16662 89
imp 7035 4642
imp 6546 15130
imp 16665 89
imp 16666 89
all 16667
imp 16668 89
imp 16669 15138
imp 16670 89
imp 16671 89
imp 16664 16672
imp 16673 89
imp 16674 89
imp 6531 16675
imp 16676 89
imp 16677 15137
imp 11657 299
imp 8133 15202
imp 16680 89
imp 16681 89
all 16682
imp 16683 89
imp 16684 15210
imp 16685 89
imp 16686 89
imp 16679 16687
imp 16688 89
imp 16689 89
imp 8117 16690
imp 16691 89
imp 16692 15209
all 16693
imp 8867 1121
imp 16695 89
imp 16696 89
all 16697
imp 16698 89
imp 1131 4921
imp 4915 16700
imp 16701 89
imp 16699 16702
imp 16703 89
imp 16704 89
imp 300 16705
imp 16706 89
imp 16707 89
imp 8853 16708
imp 16709 89
imp 16710 16701
all 16711
all 16712
spec 1769 824 3855
spec 16713 653 16714
spec 16694 506 16715
spec 16678 127 16716
mp 16663 16717 3855
mp 4395 16718 16257
mp 10964 16719 3855
mp 16624 16645 16720
imp 6307 14050
imp 16722 89
imp 16723 89
all 16724
imp 16725 89
imp 10901 11484
imp 4395 16727
imp 16728 89
imp 16726 16729
imp 16730 89
imp 16731 89
imp 6993 16732
imp 16733 89
imp 16734 89
imp 6293 16735
imp 16736 89
imp 7570 10958
imp 16738 89
imp 16739 89
all 16740
imp 16741 89
imp 16742 15157
imp 16743 89
imp 16744 89
imp 7006 16745
imp 16746 89
imp 16747 89
imp 7556 16748
imp 16749 89
imp 16750 15156
imp 8133 15130
imp 16752 89
imp 16753 89
all 16754
imp 16755 89
imp 16756 15755
imp 16757 89
imp 16758 89
imp 7036 16759
imp 16760 89
imp 16761 89
imp 8117 16762
imp 16763 89
imp 16764 15754
all 16765
spec 16713 646 16714
spec 16766 142 16767
spec 16751 17 16768
mp 16737 16769 3855
mp 4395 16770 16257
mp 10901 16771 3855
mp 11484 16721 16772
intro 16773
intro 16774
mp 16234 16619 16775
intro 16776
mp 16237 16319 16777
intro 16778
mp 16240 16264 16779
intro 16780
intro 16781
mp 2594 3855 3855
intro 16783
intro 16784
mp 16188 3855 16785
intro 16786
dne 16787
mp 2594 16782 16788
intro 16789
mp 11137 3855 3855
intro 16791
intro 16792
mp 16188 3855 16793
intro 16794
dne 16795
mp 11137 16790 16796
intro 16797
mp 16189 16798 3855
mp 16243 3855 16799
intro 16800
gen 16801
mp 16191 3855 16802
intro 16803
dne 16804
intro 16805
mp 16194 3855 3855
intro 16807
intro 16808
mp 16196 3855 16809
intro 16810
dne 16811
mp 16194 16806 16812
intro 16813
mp 16192 3855 3855
intro 16815
intro 16816
mp 16196 3855 16817
intro 16818
dne 16819
mp 16192 16814 16820
intro 16821
mp 16197 3855 3855
intro 16823
intro 16824
mp 16199 3855 16825
intro 16826
dne 16827
mp 16197 16822 16828
intro 16829
mp 2562 3855 3855
intro 16831
intro 16832
mp 16199 3855 16833
intro 16834
dne 16835
mp 2562 16830 16836
intro 16837
mp 16200 3855 3855
intro 16839
intro 16840
mp 16202 3855 16841
intro 16842
dne 16843
mp 16200 16838 16844
intro 16845
mp 11121 3855 3855
intro 16847
intro 16848
mp 16202 3855 16849
intro 16850
dne 16851
mp 11121 16846 16852
intro 16853
mp 16203 16854 3855
intro 16855
mp 2596 3855 16785
intro 16857
dne 16858
mp 2594 16856 16859
intro 16860
mp 2593 3855 3855
intro 16862
intro 16863
mp 2596 3855 16864
intro 16865
dne 16866
mp 2593 16861 16867
intro 16868
mp 2597 16869 3855
mp 16187 3855 16870
intro 16871
gen 16872
mp 2599 3855 16873
intro 16874
dne 16875
intro 16876
mp 2608 3855 3855
intro 16878
intro 16879
mp 2610 3855 16880
intro 16881
dne 16882
mp 2608 16877 16883
intro 16884
mp 2600 3855 3855
intro 16886
intro 16887
mp 2610 3855 16888
intro 16889
dne 16890
mp 2600 16885 16891
intro 16892
mp 2611 3855 3855
intro 16894
intro 16895
mp 2613 3855 16896
intro 16897
dne 16898
mp 2611 16893 16899
intro 16900
mp 2613 3855 16833
intro 16902
dne 16903
mp 2562 16901 16904
intro 16905
mp 2614 3855 3855
intro 16907
intro 16908
mp 2616 3855 16909
intro 16910
dne 16911
mp 2614 16906 16912
intro 16913
mp 2561 3855 3855
intro 16915
intro 16916
mp 2616 3855 16917
intro 16918
dne 16919
mp 2561 16914 16920
intro 16921
mp 2617 16922 3855
intro 16923
intro 16924
intro 16925
intro 16926
intro 16927
gen 16928
gen 16929
gen 16930
gen 16931
gen 16932
gen 16933
gen 16934
mp 2734 16147 16935
intro 16936
imp 428 1222
imp 1222 428
imp 16939 89
imp 16938 16940
imp 631 2503
all 16942
imp 510 1161
imp 447 16944
all 16945
= 59 161
imp 16947 89
all 16948
imp 16949 89
imp 16950 447
imp 447 16950
imp 16952 89
imp 16951 16953
imp 16954 89
imp 16946 16955
all 16956
spec 2529 5 3855
spec 16957 1 16958
spec 2527 17 16959
mp 2098 3855 3855
intro 16961
intro 16962
mp 2100 3855 16963
intro 16964
dne 16965
spec 2097 1 16966
mp 631 16967 3855
mp 1162 16968 3855
subst 631 1 127 16969 3855
mp 2299 3855 16970
intro 16971
dne 16972
intro 16973
intro 16974
gen 16975
mp 16943 16960 16976
mp 16938 3855 3855
intro 16978
intro 16979
mp 16941 16977 16980
intro 16981
dne 16982
mp 428 16983 3855
mp 1222 3855 16984
intro 16985
intro 16986
intro 16987
intro 16988
gen 16989
gen 16990
gen 16991
mp 2538 16937 16992
intro 16993
imp 2468 447
imp 447 2468
imp 16996 89
imp 16995 16997
= 59 11082
imp 16999 89
all 17000
imp 17001 89
imp 17002 558
imp 558 17002
imp 17004 89
imp 17003 17005
imp 17006 89
imp 16946 17007
imp 16950 631
imp 631 16950
imp 17010 89
imp 17009 17011
imp 17012 89
imp 2505 17013
all 17014
spec 2517 5 3855
spec 17015 17 17016
spec 17008 1 17017
mp 2521 17018 3855
mp 16995 3855 3855
intro 17020
intro 17021
mp 16998 17019 17022
intro 17023
dne 17024
= 420 1465
spec 66 17 3855
spec 17026 5 17027
subst 1389 69 12160 17028 3855
mp 2468 17025 17029
intro 17030
mp 2522 3855 17031
= 1 309
subst 17033 69 12160 17028 13818
= 70 163
imp 17035 89
all 17036
imp 17037 89
imp 13925 17038
spec 431 1 3855
spec 430 5 17040
spec 17039 17 17041
mp 447 17042 3855
subst 1389 12160 69 17034 17043
intro 17044
mp 2523 17032 17045
intro 17046
intro 17047
gen 17048
gen 17049
gen 17050
mp 2530 16994 17051
intro 17052
= 59 163
imp 17054 89
all 17055
imp 17056 89
imp 558 2490
imp 447 17058
all 17059
imp 17060 89
imp 2486 17061
imp 17062 89
imp 17063 89
imp 97 17064
imp 17065 89
= 55 127
imp 17067 89
all 17068
imp 17069 89
imp 631 2490
imp 558 17071
all 17072
imp 17073 89
imp 17070 17074
imp 17075 89
imp 17076 89
imp 2486 17077
imp 17078 89
= 59 2336
imp 17080 89
all 17081
imp 17082 89
* 142 51
= 59 17084
imp 17085 89
all 17086
imp 17087 89
imp 17083 17088
imp 16950 17089
imp 17079 17090
= 55 142
imp 17092 89
all 17093
imp 17094 89
imp 510 2490
imp 631 17096
all 17097
imp 17098 89
imp 17095 17099
imp 17100 89
imp 17101 89
imp 17070 17102
imp 17103 89
= 59 10405
imp 17105 89
all 17106
imp 17107 89
imp 2463 17108
imp 2468 17109
imp 17104 17110
all 17111
imp 2444 631
imp 510 17113
all 17114
imp 17115 89
imp 2436 17116
imp 17117 89
imp 17118 89
imp 2440 17119
imp 17120 89
imp 2458 2468
imp 2463 17122
imp 17121 17123
all 17124
all 17125
spec 2475 1 3855
spec 2474 5 17127
spec 17126 51 17128
spec 17112 17 17129
spec 17091 1 17130
spec 2501 1 3855
spec 2500 5 17132
mp 2505 17133 3855
mp 17066 17131 17134
= 1729 70
spec 17055 17 3855
spec 17026 1 17027
subst 13897 70 1729 17138 13894
mp 17136 17137 17139
intro 17140
mp 17057 17135 17141
mp 2509 17142 3855
subst 1389 10405 17 10411 17143
intro 17144
mp 2510 3855 17145
= 70 142
imp 17147 89
all 17148
imp 17149 89
= 70 2273
imp 17151 89
all 17152
imp 17153 89
imp 17150 17154
spec 430 17 17040
spec 17155 5 17156
mp 558 17157 3855
intro 17158
mp 2511 17146 17159
intro 17160
intro 17161
gen 17162
gen 17163
gen 17164
mp 2518 17053 17165
intro 17166
spec 97 5 3855
mp 2486 3855 17168
mp 97 3855 5848
spec 2478 1 3855
spec 2477 51 17171
spec 16942 1 3855
mp 558 17173 3855
mp 447 17174 3855
mp 1161 17172 17175
intro 17176
intro 17177
gen 17178
mp 2493 17170 17179
intro 17180
mp 2496 17169 17181
intro 17182
intro 17183
gen 17184
gen 17185
mp 2502 17167 17186
intro 17187
spec 92 5 3855
subst 1222 5 1 3855 17189
intro 17190
gen 17191
gen 17192
mp 2479 17188 17193
intro 17194
= 59 10867
imp 17196 89
all 17197
imp 17198 89
= 59 1034
imp 17200 89
all 17201
imp 17202 89
= 59 10870
imp 17204 89
all 17205
imp 17206 89
= 59 3357
imp 17208 89
all 17209
imp 17210 89
imp 17211 447
imp 17207 17212
all 17213
imp 17214 89
imp 17203 17215
imp 17216 89
imp 17217 89
imp 17199 17218
imp 17219 89
imp 17220 89
all 17221
* 506 824
= 59 17223
imp 17224 89
all 17225
imp 17226 89
imp 17227 2193
all 17228
imp 17229 89
imp 447 17230
imp 17231 89
imp 17232 89
imp 17207 17233
imp 17234 89
imp 17235 89
all 17236
imp 17237 89
spec 2427 12164 3855
spec 17238 12170 17239
= 70 11082
imp 17241 89
all 17242
imp 17243 89
= 420 1034
imp 17245 89
all 17246
imp 17247 89
= 420 10867
imp 17249 89
all 17250
imp 17251 89
mp 17217 3855 3855
intro 17253
intro 17254
mp 17219 3855 17255
intro 17256
dne 17257
mp 17214 3855 3855
intro 17259
intro 17260
mp 17216 17258 17261
intro 17262
dne 17263
spec 17213 17 17264
= 2454 2454
spec 17250 506 3855
refl 2454
law 17268
mp 17266 17267 17269
intro 17270
mp 17252 17265 17271
= 2459 2459
spec 17246 142 3855
refl 2459
law 17275
mp 17273 17274 17276
intro 17277
mp 17248 17272 17278
* 142 506
= 420 17280
imp 17281 89
all 17282
imp 17283 89
= 70 17280
imp 17285 89
all 17286
imp 17287 89
imp 1222 1136
imp 2299 17289
imp 1389 1651
imp 1740 17291
all 17292
spec 1393 17 3855
spec 17293 5 17294
spec 17290 11082 17295
= 420 3357
imp 17297 89
all 17298
imp 17299 89
= 420 10870
imp 17301 89
all 17302
imp 17303 89
= 59 11138
imp 17305 89
all 17306
imp 17307 89
imp 17308 558
imp 17227 17309
= 70 3357
imp 17311 89
all 17312
imp 17313 89
all 17310
imp 17315 89
imp 17314 17316
= 70 10870
imp 17318 89
all 17319
imp 17320 89
imp 17317 89
imp 17322 89
imp 17321 17323
mp 17322 3855 3855
intro 17325
intro 17326
mp 17324 3855 17327
intro 17328
dne 17329
mp 17315 3855 3855
intro 17331
intro 17332
mp 17317 17330 17333
intro 17334
dne 17335
spec 17310 17 17336
mp 17304 17337 3855
mp 17300 17338 3855
mp 424 17296 17339
= 59 13582
imp 17341 89
all 17342
imp 17343 89
* 5974 1
= 17345 2241
imp 17346 89
all 17347
imp 17348 89
imp 1389 17349
* 4629 1
* 646 5
= 17351 17352
imp 17353 89
all 17354
imp 17355 89
imp 1389 17356
all 17357
spec 2431 127 3855
spec 17358 1 17359
spec 17350 142 17360
imp 2826 2444
imp 2546 17362
= 1647 646
imp 17364 89
all 17365
imp 17366 89
all 17363
imp 17368 89
imp 17367 17369
= 1647 653
imp 17371 89
all 17372
imp 17373 89
imp 17370 89
imp 17375 89
imp 17374 17376
mp 17375 3855 3855
intro 17378
intro 17379
mp 17377 3855 17380
intro 17381
dne 17382
mp 17368 3855 3855
intro 17384
intro 17385
mp 17370 17383 17386
intro 17387
dne 17388
spec 17363 1 17389
= 16576 10870
imp 17391 89
all 17392
imp 17393 89
imp 17349 1389
imp 1858 17395
imp 17356 1389
imp 2555 17397
all 17398
spec 1608 127 3855
spec 17399 1 17400
spec 17396 646 17401
mp 1218 17402 3855
= 1 2273
refl 420
law 17405
subst 17404 420 5 3855 17406
mp 17321 3855 3855
intro 17408
intro 17409
mp 17324 3855 17410
intro 17411
dne 17412
subst 17227 5 420 17407 17413
mp 17394 17403 17414
mp 2826 17390 17415
= 16576 3357
imp 17417 89
all 17418
imp 17419 89
spec 17396 506 17401
mp 1218 17421 3855
mp 17314 3855 3855
intro 17423
intro 17424
mp 17317 17330 17425
intro 17426
dne 17427
subst 17308 5 420 17407 17428
mp 17420 17422 17429
mp 2444 17416 17430
mp 510 17361 17431
subst 17344 420 5 3855 17432
mp 17288 17340 17433
mp 17284 3855 17434
intro 17435
gen 17436
mp 1221 17279 17437
intro 17438
dne 17439
mp 17244 3855 17440
intro 17441
gen 17442
mp 17222 17240 17443
intro 17444
dne 17445
mp 2468 3855 17446
intro 17447
= 1 2464
= 1465 0
spec 49 17 3855
subst 17450 0 5 5318 17451
refl 12160
law 17453
subst 17449 12160 0 17452 17454
spec 102 1 3855
subst 1389 0 12160 17455 17456
mp 2468 3855 17457
intro 17458
mp 1313 17448 17459
intro 17460
dne 17461
intro 17462
intro 17463
intro 17464
gen 17465
gen 17466
gen 17467
gen 17468
gen 17469
mp 2476 17195 17470
intro 17471
* 2336 1
= 17473 161
imp 17474 89
all 17475
imp 17476 89
spec 17475 1 3855
* 2336 5
= 17479 1
* 127 70
* 142 163
= 17482 1132
refl 17481
law 17484
subst 17483 70 5 3855 17485
= 1 17482
= 17482 1
subst 17483 70 1729 17138 17485
subst 17488 16551 16532 16589 17489
subst 17487 17481 16532 17490 17485
* 2464 1
* 11082 5
= 17493 1
* 17 1465
* 127 12164
= 17496 1
* 1729 127
* 12170 1
* 5 420
= 17499 17500
spec 85 17 12177
spec 17501 127 17502
* 70 127
* 163 142
= 17505 3261
refl 17504
law 17507
subst 17506 70 1729 17138 17508
= 1 17505
all 16578
spec 86 17 3855
spec 17511 1 17512
spec 12192 127 17513
subst 17510 17504 17495 17514 17508
subst 17497 17504 17498 17509 17515
subst 17497 17498 16532 17503 17516
* 17 420
* 127 2273
= 17519 420
refl 17518
law 17521
subst 17520 420 1465 16571 17522
* 11082 1
* 127 1132
= 17524 17525
spec 17511 127 17512
spec 17526 1 17527
subst 17494 17518 17495 17523 17528
subst 17494 17495 16532 17517 17529
= 17479 64
refl 1600
law 17532
subst 17531 309 2464 12679 17533
subst 17480 17492 16532 17530 17534
subst 17480 16532 17481 17491 17535
subst 17480 17481 163 17486 17536
mp 1601 17478 17537
intro 17538
mp 17477 3855 17539
intro 17540
gen 17541
mp 1388 3855 17542
intro 17543
dne 17544
intro 17545
gen 17546
gen 17547
gen 17548
mp 2432 17472 17549
intro 17550
imp 13020 89
all 17552
imp 17553 89
imp 510 2193
all 17555
imp 17556 89
imp 447 17557
imp 17558 89
imp 17559 89
imp 631 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
imp 17554 17565
= 25 142
imp 17567 89
all 17568
imp 17569 89
imp 17570 2422
all 17571
spec 2425 5 3855
spec 17572 5 17573
spec 17566 1 17574
mp 5061 17575 5277
gen 17576
gen 17577
mp 2428 17551 17578
intro 17579
= 25 261
imp 17581 89
all 17582
imp 17583 89
imp 17584 2422
all 17585
all 17586
imp 2425 17587
all 17588
= 25 0
imp 17590 89
all 17591
imp 17592 89
imp 17593 2422
all 17594
all 17595
ind 2425
imp 558 2183
all 17598
imp 17599 89
imp 92 17600
imp 17601 89
imp 17602 89
imp 447 17603
imp 17604 89
spec 2420 1 3855
= 70 17
imp 17607 89
all 17608
imp 17609 89
imp 558 558
imp 447 17611
all 17612
imp 17613 89
imp 17610 17614
imp 17615 89
imp 17616 89
imp 1389 17617
imp 17618 89
spec 2181 5 3855
mp 17593 17620 3855
subst 1163 5 0 17621 5317
spec 2191 1 3855
subst 17619 0 5 17622 17623
mp 17605 17606 17624
intro 17625
intro 17626
gen 17627
gen 17628
mp 17596 17597 17629
imp 298 3608
= 1346 17
imp 17632 89
all 17633
imp 17634 89
imp 17635 89
imp 283 17636
imp 17637 89
imp 304 17638
imp 17639 89
imp 17631 17640
imp 17641 89
imp 17642 89
all 17643
spec 1379 1 3855
spec 1378 5 17645
imp 2413 89
all 17647
imp 17648 89
imp 2325 89
all 17650
= 25 506
imp 17652 89
all 17653
imp 17654 89
imp 17655 2422
= 25 646
imp 17657 89
all 17658
imp 17659 89
imp 17660 2422
all 17661
spec 17662 1 3855
spec 17656 17 17663
= 7 695
imp 17665 89
all 17666
imp 17667 89
spec 247 1 3855
spec 246 127 17669
= 128 695
imp 17671 89
all 17672
imp 17673 89
spec 13782 261 13783
mp 17639 3855 3855
intro 17676
intro 17677
mp 17641 3855 17678
intro 17679
dne 17680
= 0 17
imp 17682 89
= 2 127
imp 17684 89
all 17685
imp 17686 89
spec 5265 17 5266
spec 112 17 3855
mp 17687 17688 17689
subst 206 0 17 3855 5271
mp 298 3855 17691
intro 17692
mp 17683 17690 17693
mp 304 17681 17694
mp 283 3855 3855
intro 17696
intro 17697
mp 17637 17695 17698
intro 17699
dne 17700
mp 283 17675 17701
mp 17674 17702 3855
mp 17668 17670 17703
mp 505 17664 17704
imp 2444 2309
all 17706
imp 17707 89
imp 631 17708
imp 17709 89
imp 17710 89
imp 510 17711
imp 17712 89
imp 17713 89
all 17714
imp 17715 89
spec 17714 1 3855
= 17 127
imp 1814 17718
+ 1647 127
= 17720 142
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
imp 2335 17725
imp 17726 89
imp 4233 17727
imp 17728 89
imp 17719 17729
imp 17730 89
imp 2444 447
imp 631 17732
all 17733
imp 17734 89
imp 510 17735
imp 17736 89
imp 17737 89
imp 558 17738
imp 17739 89
imp 17740 17713
imp 17731 17741
= 5 142
imp 2554 17743
+ 1859 17
= 17745 506
imp 17746 89
all 17747
imp 17748 89
imp 17749 89
imp 817 17750
imp 17751 89
imp 4624 17752
imp 17753 89
imp 17744 17754
imp 17755 89
imp 2826 447
imp 558 17757
all 17758
imp 17759 89
imp 2444 17760
imp 17761 89
imp 17762 89
imp 447 17763
imp 17764 89
imp 2826 17732
all 17766
imp 17767 89
imp 510 17768
imp 17769 89
imp 17770 89
imp 2444 17771
imp 17772 89
imp 17765 17773
imp 17756 17774
all 17775
imp 4642 2388
= 6932 127
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
imp 1073 17782
imp 17783 89
imp 4647 17784
imp 17785 89
imp 17777 17786
imp 17787 89
imp 2546 447
imp 558 17789
all 17790
imp 17791 89
imp 2826 17792
imp 17793 89
imp 17794 89
imp 447 17795
imp 17796 89
imp 2546 2202
all 17798
imp 17799 89
imp 558 17800
imp 17801 89
imp 17802 89
imp 2826 17803
imp 17804 89
imp 17797 17805
imp 17788 17806
all 17807
all 17808
spec 2418 127 3855
spec 17809 17 17810
spec 17776 5 17811
spec 17742 1 17812
mp 2405 17813 3855
mp 2325 17814 3855
mp 2413 17717 17815
intro 17816
mp 17716 3855 17817
intro 17818
gen 17819
mp 17651 17705 17820
intro 17821
dne 17822
mp 17649 3855 17823
intro 17824
gen 17825
mp 17644 17646 17826
intro 17827
dne 17828
mp 2422 3855 17829
intro 17830
subst 17619 0 5 5318 17623
mp 17605 17606 17832
intro 17833
mp 2422 3855 17834
intro 17835
mp 1313 17831 17836
intro 17837
dne 17838
intro 17839
gen 17840
gen 17841
intro 17842
gen 17843
mp 17589 17630 17844
mp 2426 17580 17845
intro 17846
imp 510 17732
all 17848
imp 17849 89
imp 510 17850
imp 17851 89
imp 17852 89
imp 631 17853
imp 17854 89
imp 17855 17713
imp 2444 2193
all 17857
imp 17858 89
imp 447 17859
imp 17860 89
imp 17861 89
imp 510 17862
imp 17863 89
imp 558 17732
all 17865
imp 17866 89
imp 510 17867
imp 17868 89
imp 17869 89
imp 447 17870
imp 17871 89
imp 17864 17872
all 17873
spec 2213 17 3855
spec 17874 127 17875
spec 17856 1 17876
+ 142 1647
= 2251 17878
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
all 17883
imp 17884 89
+ 142 17352
+ 506 1859
= 17886 17887
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
all 17892
imp 17893 89
imp 17740 17855
imp 17894 17895
+ 506 4652
+ 127 2601
= 17897 17898
imp 17899 89
all 17900
imp 17901 89
imp 17902 89
all 17903
imp 17904 89
imp 510 17757
all 17906
imp 17907 89
imp 2444 17908
imp 17909 89
imp 17910 89
imp 631 17911
imp 17912 89
imp 17913 17765
imp 17905 17914
all 17915
+ 142 4846
+ 127 3991
= 17917 17918
imp 17919 89
all 17920
imp 17921 89
imp 17922 89
all 17923
imp 17924 89
imp 631 17789
all 17926
imp 17927 89
imp 2826 17928
imp 17929 89
imp 17930 89
imp 558 17931
imp 17932 89
imp 17933 17797
imp 17925 17934
all 17935
all 17936
spec 2330 127 3855
spec 17937 5 17938
spec 17916 17 17939
spec 17896 1 17940
imp 1814 1283
= 5988 142
imp 17943 89
all 17944
imp 17945 89
imp 17946 89
imp 2345 17947
imp 17948 89
imp 4233 17949
imp 17950 89
imp 17942 17951
imp 17952 89
+ 17 17352
= 17954 17887
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
all 17959
imp 17960 89
imp 17953 17961
+ 646 420
= 2229 17963
imp 17964 89
all 17965
imp 17966 89
imp 17967 89
all 17968
imp 17969 89
imp 5938 17970
all 17971
spec 2386 17 3855
spec 17972 127 17973
spec 17962 5 17974
mp 2405 17975 3855
mp 17885 17941 17976
mp 2325 17977 3855
mp 2317 17877 17978
intro 17979
intro 17980
gen 17981
gen 17982
gen 17983
gen 17984
mp 2419 17847 17985
intro 17986
= 3708 142
imp 17988 89
imp 308 17989
imp 17990 89
imp 17991 89
all 17992
imp 17993 89
imp 304 17994
imp 17995 89
imp 3707 17996
imp 17997 89
imp 17998 89
all 17999
= 284 506
imp 18001 89
imp 283 18002
imp 18003 89
imp 18004 89
all 18005
imp 18006 89
imp 331 18007
imp 18008 89
imp 327 18009
imp 18010 89
imp 18011 89
all 18012
imp 18013 89
spec 339 17 3855
spec 18014 5 18015
+ 506 1132
= 2274 18017
imp 18018 89
all 18019
imp 18020 89
imp 18021 89
all 18022
imp 18023 89
spec 18022 1 3855
+ 5 70
+ 127 7322
= 18026 18027
spec 2378 0 3855
= 2229 1
+ 163 17
= 18031 1
* 127 0
+ 142 18033
= 1 18034
= 18034 1
add0 127
law 18037
= 18034 143
refl 18027
law 18040
subst 18039 7322 0 7324 18041
subst 18036 10507 127 18038 18042
subst 18035 18027 127 18043 18041
= 5 127
imp 298 18045
+ 420 17
= 18047 142
imp 18048 89
all 18049
imp 18050 89
imp 18051 89
imp 874 18052
imp 18053 89
imp 304 18054
imp 18055 89
imp 18046 18056
imp 18057 89
= 162 506
imp 18059 89
imp 2345 18060
imp 18061 89
imp 18062 89
all 18063
imp 18064 89
imp 501 18065
imp 18066 89
imp 1176 18067
imp 18068 89
imp 5971 17988
imp 18069 18070
spec 6002 1 6031
spec 18071 5 18072
mp 17998 18073 3855
mp 18058 18074 3855
subst 18032 127 18027 18044 18075
+ 1729 5
= 1 18031
= 18031 42
refl 1364
law 18080
subst 18079 70 1729 17138 18081
subst 18078 1364 18077 18082 18081
+ 5 1729
spec 5160 1729 5161
= 2229 25
refl 18026
law 18087
subst 18086 70 1729 17138 18088
subst 18030 18084 18077 18085 18089
subst 18030 18077 1364 18083 18090
subst 18030 1364 18027 18076 18091
mp 18028 18029 18092
intro 18093
mp 2380 18025 18094
intro 18095
mp 18024 3855 18096
intro 18097
gen 18098
mp 18000 18016 18099
intro 18100
dne 18101
intro 18102
gen 18103
gen 18104
gen 18105
mp 2387 17987 18106
intro 18107
imp 5971 314
imp 5958 18109
imp 501 18110
imp 5999 2350
imp 5986 18112
imp 4233 18113
all 18114
imp 6025 5297
imp 6013 18116
imp 304 18117
all 18118
all 18119
spec 2368 127 3855
spec 18120 17 18121
spec 18115 5 18122
spec 18111 1 18123
mp 304 18124 17694
mp 321 18125 3855
mp 1357 18126 3855
mp 285 3855 3855
intro 18128
intro 18129
mp 287 18127 18130
intro 18131
dne 18132
mp 285 3855 18133
intro 18134
= 583 1
mp 1345 3855 3855
intro 18137
intro 18138
mp 1356 3855 18139
intro 18140
dne 18141
mp 298 18142 3855
spec 3 1 3855
= 583 13
= 309 1
spec 49 5 3855
= 309 1729
subst 18148 17 0 3855 13818
subst 18146 5909 0 18147 18149
refl 284
law 18151
subst 18145 69 0 18150 18152
subst 18136 2 1 18144 18153
subst 18136 1 127 18143 18154
mp 285 3855 18155
intro 18156
mp 1131 18135 18157
intro 18158
dne 18159
intro 18160
intro 18161
gen 18162
gen 18163
gen 18164
gen 18165
mp 2375 18108 18166
intro 18167
mp 318 3855 3855
intro 18169
intro 18170
mp 320 3855 18171
intro 18172
dne 18173
mp 304 18174 3855
= 583 142
imp 18176 89
imp 2393 18177
imp 18178 89
= 2394 506
imp 18180 89
all 18181
imp 18182 89
imp 18183 89
imp 2393 18184
imp 18185 89
imp 2335 18181
imp 18187 89
= 9043 646
imp 18189 89
imp 4237 18190
imp 18191 89
imp 2388 89
imp 5514 18193
= 13798 506
imp 18195 89
imp 645 18196
imp 18197 89
= 799 646
imp 18199 89
all 18200
imp 18201 89
+ 2657 17
= 18203 646
imp 18204 89
imp 18202 18205
imp 18206 89
= 4238 646
imp 18208 89
imp 4237 18209
imp 18210 89
imp 14043 2352
imp 18212 89
imp 18211 18213
imp 18207 18214
= 696 653
imp 18216 89
all 18217
imp 18218 89
+ 2698 127
= 18220 653
imp 18221 89
imp 18219 18222
imp 18223 89
+ 17352 1
= 18225 653
imp 18226 89
imp 4628 18227
imp 18228 89
= 506 5
imp 5514 89
imp 18230 18231
imp 18232 89
imp 18229 18233
imp 18224 18234
all 18235
= 10311 824
imp 18237 89
imp 9264 18238
imp 18239 89
= 4653 824
imp 18241 89
imp 4651 18242
imp 18243 89
= 646 5
imp 18245 2352
imp 18246 89
imp 18244 18247
imp 18240 18248
all 18249
all 18250
= 799 857
imp 18252 89
all 18253
imp 18254 89
* 824 127
+ 18256 17
= 18257 857
imp 18258 89
imp 18255 18259
imp 18260 89
= 4847 857
imp 18262 89
imp 4845 18263
imp 18264 89
imp 18265 2354
imp 18261 18266
all 18267
all 18268
all 18269
= 2337 1614
imp 18271 89
imp 2335 18272
imp 18273 89
= 2346 1614
imp 18275 89
imp 2345 18276
imp 18277 89
imp 18278 2354
imp 18274 18279
all 18280
all 18281
all 18282
all 18283
spec 2361 506 3855
spec 18284 142 18285
spec 18270 127 18286
spec 18251 5 18287
spec 18236 1 18288
spec 18215 17 18289
mp 18198 18290 3855
mp 18188 18291 3855
mp 2388 3855 3855
intro 18293
intro 18294
mp 18194 18292 18295
intro 18296
dne 18297
subst 18192 5 17 18298 3855
intro 18299
mp 2335 3855 3855
mp 18180 18301 3855
intro 18302
mp 18188 18300 18303
mp 2341 3855 18304
intro 18305
gen 18306
mp 18182 3855 18307
intro 18308
dne 18309
intro 18310
mp 18183 3855 3855
intro 18312
intro 18313
mp 18185 3855 18314
intro 18315
dne 18316
mp 18183 18311 18317
intro 18318
mp 2393 3855 3855
intro 18320
intro 18321
mp 18185 3855 18322
intro 18323
dne 18324
mp 2393 18319 18325
intro 18326
imp 1175 17743
imp 501 18186
imp 18329 89
imp 18328 18330
mp 18329 3855 3855
intro 18332
intro 18333
mp 18331 3855 18334
intro 18335
dne 18336
mp 501 18337 3855
mp 18186 18327 18338
intro 18339
mp 311 3855 3855
intro 18341
intro 18342
mp 313 3855 18343
intro 18344
dne 18345
mp 311 18340 18346
intro 18347
mp 308 3855 3855
intro 18349
intro 18350
mp 313 3855 18351
intro 18352
dne 18353
mp 308 18348 18354
intro 18355
mp 314 18356 3855
mp 18179 3855 18357
intro 18358
gen 18359
mp 316 18175 18360
intro 18361
dne 18362
intro 18363
intro 18364
intro 18365
gen 18366
gen 18367
gen 18368
gen 18369
mp 2369 18168 18370
intro 18371
imp 5118 253
imp 14900 18373
spec 6959 183 6960
spec 18374 142 18375
imp 112 259
spec 190 0 3855
spec 18377 17 18378
mp 17687 18379 17689
mp 14896 18376 18380
intro 18301
intro 18382
mp 2340 3855 18383
intro 18384
dne 18385
mp 2335 18381 18386
mp 4233 8941 18387
= 142 17
imp 1915 89
imp 18389 18390
imp 18391 89
= 696 6
imp 18393 89
all 18394
imp 18395 89
* 208 142
+ 18397 127
= 18398 646
imp 18399 89
imp 18396 18400
imp 18401 89
* 208 17
+ 18403 5
= 18404 646
imp 18405 89
imp 188 18406
imp 18407 89
= 128 506
imp 18409 89
all 18410
imp 18411 89
= 1708 127
imp 18413 89
all 18414
imp 18415 89
= 1808 5
imp 18417 89
all 18418
imp 18419 89
= 8 646
imp 18421 89
all 18422
imp 18423 89
imp 18424 7468
imp 18420 18425
spec 229 142 3855
spec 18426 17 18427
= 799 183
imp 18429 89
all 18430
imp 18431 89
* 6 127
+ 18433 17
= 18434 653
+ 58 142
= 18436 653
imp 18437 505
imp 18435 18438
imp 18432 18439
= 696 261
imp 18441 89
all 18442
imp 18443 89
+ 377 127
= 18445 824
+ 2054 506
= 18447 824
imp 18448 219
imp 18446 18449
imp 18444 18450
all 18451
= 3330 695
imp 18453 89
all 18454
imp 18455 89
* 261 5
+ 18457 142
= 18458 857
= 721 857
imp 18460 219
imp 18459 18461
imp 18456 18462
all 18463
all 18464
= 703 1614
= 706 1614
imp 18467 219
imp 18466 18468
imp 701 18469
all 18470
all 18471
all 18472
= 703 1816
= 706 1816
imp 18475 219
imp 18474 18476
imp 701 18477
all 18478
all 18479
all 18480
all 18481
spec 715 646 3855
spec 18482 1 18483
spec 18473 5 18484
spec 18465 127 18485
spec 18452 17 18486
spec 18440 142 18487
mp 188 18488 3855
mp 18405 18489 3855
mp 18399 18490 3855
mp 18416 18428 18491
= 3330 183
imp 18493 89
all 18494
imp 18495 89
* 6 506
+ 18497 142
= 18498 653
+ 58 17
= 18500 653
imp 18501 18424
imp 18499 18502
imp 18496 18503
= 6121 261
imp 18505 89
all 18506
imp 18507 89
+ 377 506
= 18509 824
+ 2054 127
= 18511 824
imp 18512 219
imp 18510 18513
imp 18508 18514
all 18515
= 6135 695
imp 18517 89
all 18518
imp 18519 89
+ 18457 646
= 18521 857
imp 18522 18461
imp 18520 18523
all 18524
all 18525
spec 18473 127 18484
spec 18526 5 18527
spec 18516 142 18528
spec 18504 17 18529
mp 18396 18530 3855
mp 18399 18531 3855
mp 18405 18532 3855
mp 18412 18492 18533
mp 18389 3855 18534
+ 18397 5
= 18398 18536
= 9814 42
imp 18538 18389
= 6345 13
imp 18540 18230
all 18541
spec 46 127 3855
spec 18542 5 18543
spec 18539 18397 18544
= 18498 1
= 653 1
= 18434 18500
refl 142
law 18549
subst 2899 142 17 18534 18550
refl 18404
law 18552
subst 18548 17 142 18551 18553
= 1 18434
subst 18555 18404 646 3855 18553
subst 18547 18404 18536 18554 18556
subst 18546 646 18536 18557 3855
mp 18537 18545 18558
mp 1915 18535 18559
intro 18560
intro 18561
mp 18405 3855 3855
intro 18563
intro 18564
mp 18407 3855 18565
intro 18566
dne 18567
mp 18405 18562 18568
intro 18569
mp 188 3855 3855
intro 18571
intro 18572
mp 18407 3855 18573
intro 18574
dne 18575
mp 188 18570 18576
intro 18577
+ 1465 17
= 18579 653
imp 18580 89
imp 4213 18581
imp 18582 89
subst 18583 506 208 3855 3855
mp 18408 18578 18584
intro 18585
mp 18399 3855 3855
intro 18587
intro 18588
mp 18401 3855 18589
intro 18590
dne 18591
mp 18399 18586 18592
intro 18593
mp 18396 3855 3855
intro 18595
intro 18596
mp 18401 3855 18597
intro 18598
dne 18599
mp 18396 18594 18600
intro 18601
= 3330 5
imp 18603 89
all 18604
imp 18605 89
+ 12451 142
= 18607 653
imp 18608 89
imp 18606 18609
imp 18610 89
subst 18611 506 208 3855 3855
mp 18402 18602 18612
mp 18392 3855 18613
intro 18614
gen 18615
mp 8940 18388 18616
intro 18617
dne 18618
intro 18619
intro 18620
gen 18621
gen 18622
gen 18623
gen 18624
gen 18625
gen 18626
mp 2362 18372 18627
intro 18628
+ 127 69
+ 0 70
= 18630 18631
imp 18632 89
all 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
spec 2239 1 3855
spec 2238 5 18639
+ 142 69
= 18641 18631
imp 18642 89
all 18643
imp 18644 89
imp 18645 89
all 18646
imp 18647 89
+ 142 70
= 18630 18649
imp 18650 89
all 18651
imp 18652 89
imp 18653 89
all 18654
imp 18655 89
+ 142 163
+ 506 420
= 18657 18658
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
all 18663
imp 18664 89
+ 506 163
+ 17 420
= 18666 18667
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
all 18672
imp 18673 89
= 18657 18667
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
imp 18674 18681
imp 18665 18682
+ 506 2273
= 18684 2284
imp 18685 89
all 18686
imp 18687 89
imp 18688 89
all 18689
imp 18690 89
= 18684 2275
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
all 18696
imp 18697 89
imp 2282 18698
imp 18691 18699
all 18700
spec 2271 1 3855
spec 2270 5 18702
spec 18701 17 18703
spec 18683 0 18704
+ 127 70
= 18641 18706
imp 18707 89
all 18708
imp 18709 89
imp 18710 89
all 18711
imp 18712 89
= 2229 18658
imp 18714 89
all 18715
imp 18716 89
imp 18717 89
all 18718
imp 18719 89
imp 18674 18720
spec 2294 1 3855
spec 2293 17 18722
spec 18721 5 18723
= 70 506
imp 18725 89
all 18726
imp 18727 89
+ 506 17352
+ 17 1859
= 18729 18730
imp 18731 89
all 18732
imp 18733 89
imp 18734 89
all 18735
imp 18736 89
imp 18737 18674
imp 18728 18738
= 420 646
imp 18740 89
all 18741
imp 18742 89
+ 127 4652
+ 17 2601
= 18744 18745
imp 18746 89
all 18747
imp 18748 89
imp 18749 89
all 18750
imp 18751 89
imp 18752 2282
imp 18743 18753
all 18754
spec 2304 1 3855
spec 2303 127 18756
spec 18755 17 18757
spec 18739 5 18758
mp 2314 3855 3855
intro 18760
intro 18761
mp 2316 3855 18762
intro 18763
dne 18764
mp 631 3855 3855
intro 18766
intro 18767
mp 2313 18765 18768
intro 18769
dne 18770
mp 631 18759 18771
mp 2250 18772 3855
mp 18713 18724 18773
mp 18656 18705 18774
spec 2307 1 3855
spec 2306 17 18776
mp 558 3855 3855
intro 18778
intro 18779
mp 2316 3855 18780
intro 18781
dne 18782
mp 558 18777 18783
mp 18648 18775 18784
mp 18638 18640 18785
mp 447 3855 18786
mp 631 3855 18771
imp 2444 558
imp 510 18789
all 18790
imp 18791 89
imp 18728 18792
imp 18793 89
imp 18794 89
imp 17150 18795
mp 18794 3855 3855
intro 18797
intro 18798
mp 18796 3855 18799
intro 18800
dne 18801
mp 18791 3855 3855
intro 18803
intro 18804
mp 18793 18802 18805
intro 18806
dne 18807
spec 18790 1 18808
+ 506 69
= 18810 18631
imp 18811 89
all 18812
imp 18813 89
imp 18814 89
all 18815
imp 18816 89
spec 2238 127 18639
= 18810 18649
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
all 18823
imp 18824 89
+ 646 163
= 18826 18658
imp 18827 89
all 18828
imp 18829 89
imp 18830 89
all 18831
imp 18832 89
= 18826 18667
imp 18834 89
all 18835
imp 18836 89
imp 18837 89
all 18838
imp 18839 89
imp 18674 18840
imp 18833 18841
+ 653 2273
= 18843 2284
imp 18844 89
all 18845
imp 18846 89
imp 18847 89
all 18848
imp 18849 89
= 18843 2275
imp 18851 89
all 18852
imp 18853 89
imp 18854 89
all 18855
imp 18856 89
imp 2282 18857
imp 18850 18858
all 18859
spec 2270 127 18702
spec 18860 17 18861
spec 18842 0 18862
+ 506 70
= 18641 18864
imp 18865 89
all 18866
imp 18867 89
imp 18868 89
all 18869
imp 18870 89
spec 18721 127 18723
= 70 646
imp 18873 89
all 18874
imp 18875 89
= 17897 18745
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
all 18881
imp 18882 89
imp 18883 18674
imp 18876 18884
= 420 653
imp 18886 89
all 18887
imp 18888 89
+ 127 4846
+ 17 3991
= 18890 18891
imp 18892 89
all 18893
imp 18894 89
imp 18895 89
all 18896
imp 18897 89
imp 18898 2282
imp 18889 18899
all 18900
spec 2303 142 18756
spec 18901 17 18902
spec 18885 127 18903
mp 510 18904 3855
+ 142 1859
= 18729 18906
imp 18907 89
all 18908
imp 18909 89
imp 18910 89
all 18911
imp 18912 89
+ 646 4652
= 18914 18745
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
all 18919
imp 18920 89
+ 17 4652
+ 646 2601
= 18922 18923
imp 18924 89
all 18925
imp 18926 89
imp 18927 89
all 18928
imp 18929 89
imp 18921 18930
+ 17 4846
= 18932 17918
imp 18933 89
all 18934
imp 18935 89
imp 18936 89
all 18937
imp 18938 89
imp 18898 18939
all 18940
spec 2294 142 3855
spec 18941 127 18942
spec 18931 17 18943
mp 18913 18944 3855
mp 17894 18905 18945
mp 18871 18872 18946
mp 18825 18863 18947
mp 558 18777 3855
mp 18648 18948 18949
mp 18817 18818 18950
mp 631 18809 18951
mp 510 18952 3855
intro 18953
intro 18954
gen 18955
mp 2319 18788 18956
intro 18957
mp 2322 18787 18958
intro 18959
intro 18960
intro 18961
gen 18962
gen 18963
gen 18964
gen 18965
mp 2331 18629 18966
intro 18967
+ 0 1132
= 2274 18969
imp 18970 89
all 18971
imp 18972 89
imp 18973 89
all 18974
imp 18975 89
+ 17 18033
= 18977 2230
imp 18978 89
all 18979
imp 18980 89
spec 18974 0 3855
+ 5 7322
= 18983 18631
spec 18979 1 3855
= 18977 1
+ 0 163
= 1 18987
= 18987 1
+ 0 1729
spec 3 1729 3855
= 18987 2
refl 18631
law 18993
subst 18992 70 1729 17138 18994
subst 18989 18990 1729 18991 18995
subst 18988 18631 1729 18996 18994
subst 13885 1729 18631 18997 17138
subst 2351 70 18631 18998 13898
= 18977 25
refl 18983
law 19001
subst 19000 7322 0 7324 19002
subst 18986 5166 5 5172 19003
subst 18986 5 18631 18999 19004
mp 18984 18985 19005
intro 19006
mp 18981 18982 19007
intro 19008
mp 18976 3855 19009
intro 19010
gen 19011
mp 1388 3855 19012
intro 19013
dne 19014
intro 19015
gen 19016
gen 19017
mp 2308 18968 19018
intro 19019
+ 127 1859
= 17886 19021
imp 19022 89
all 19023
imp 19024 89
imp 19025 89
all 19026
imp 19027 89
+ 142 2601
= 17897 19029
imp 19030 89
all 19031
imp 19032 89
imp 19033 89
all 19034
imp 19035 89
+ 646 4846
+ 506 3991
= 19037 19038
imp 19039 89
all 19040
imp 19041 89
imp 19042 89
all 19043
imp 19044 89
* 653 309
+ 506 19046
= 19047 19029
imp 19048 89
all 19049
imp 19050 89
spec 19043 69 3855
* 646 69
+ 142 19053
* 646 70
+ 127 19055
= 19054 19056
spec 19049 70 3855
= 19047 1
* 4629 5
+ 142 19060
* 5099 17
+ 506 19062
= 19063 1
+ 506 4629
= 19065 1
= 17886 1
+ 127 17351
* 5099 5
+ 142 19069
= 19070 1
* 1 10334
+ 19072 127
* 653 163
+ 142 19074
= 1 19075
= 19075 1
+ 127 19072
spec 9815 19072 9816
= 19075 143
= 19074 1
* 646 1729
* 653 12170
= 19083 1
* 1 4629
* 5 5099
= 19086 59
spec 13642 17 13643
refl 19085
law 19089
subst 19087 4629 10334 19088 19090
* 11446 17
* 1001 1
* 5 2601
= 19093 19094
spec 85 646 12177
spec 19095 17 19096
* 1859 17
* 4652 127
= 19099 1465
spec 13642 1 13643
refl 19098
law 19102
subst 19100 1859 11446 19101 19103
= 1 19099
* 4652 1
* 653 59
= 19106 19107
* 4846 1
* 824 59
= 19109 19110
all 19111
spec 86 646 3855
spec 19112 1 19113
spec 19108 17 19114
subst 19105 19098 19082 19115 19103
subst 19084 19098 19092 19104 19116
subst 19084 19092 19085 19097 19117
subst 19084 19085 19072 19091 19118
= 19074 2601
refl 19055
law 19121
subst 19120 70 1729 17138 19122
subst 19081 19082 19072 19119 19123
refl 19056
law 19125
subst 19080 19055 19072 19124 19126
subst 19077 19078 19073 19079 19127
subst 19076 19056 19073 19128 19126
= 19070 143
= 19069 1
* 10334 1
* 10349 5
= 19133 1
* 17 11446
* 127 1001
= 19136 1
* 1729 646
spec 17501 646 17502
* 70 646
* 163 653
= 19141 10325
refl 19140
law 19143
subst 19142 70 1729 17138 19144
= 1 19141
spec 12192 646 17513
subst 19146 19140 19135 19147 19144
subst 19137 19140 19138 19145 19148
subst 19137 19138 19072 19139 19149
* 17 1859
* 127 4652
= 19152 420
refl 19151
law 19154
subst 19153 1859 11446 19101 19155
* 10349 1
* 127 2601
= 19157 19158
spec 17511 646 17512
spec 19159 1 19160
subst 19134 19151 19135 19156 19161
subst 19134 19135 19072 19150 19162
= 19069 64
refl 17351
law 19165
subst 19164 4629 10334 19088 19166
subst 19131 19132 19072 19163 19167
refl 19068
law 19169
subst 19130 17351 19072 19168 19170
subst 19071 19078 19073 19079 19171
subst 19071 19073 19056 19129 19172
+ 142 64
= 17886 19174
= 1 5099
refl 4629
law 19177
subst 19176 4629 506 3855 19178
refl 2243
law 19180
subst 19175 506 4629 19179 19181
subst 19067 19068 19056 19173 19182
subst 19066 2243 19056 19183 3855
+ 506 1729
= 19063 19185
refl 19061
law 19187
subst 19186 4629 506 3855 19188
subst 19064 2242 19056 19184 19189
* 5 10334
+ 19191 142
= 1 19063
+ 142 19191
spec 9768 19191 9769
= 19063 1708
= 19062 1
* 10334 5
* 10349 17
= 19199 1
* 17 1395
* 17 653
* 127 19202
= 19203 1
* 12160 646
= 17492 17518
spec 12193 17 12194
spec 19206 646 19207
* 69 646
* 309 653
= 19210 10325
refl 19209
law 19212
subst 19211 69 12160 17028 19213
= 1 19210
= 1600 17481
spec 17511 5 17512
spec 19216 646 19217
subst 19215 19209 19201 19218 19213
subst 19204 19209 19205 19214 19219
subst 19204 19205 19191 19208 19220
* 17 17352
* 653 17
* 127 19223
= 19224 420
spec 13642 5 13643
refl 19222
law 19227
subst 19225 17352 1395 19226 19228
spec 19159 5 19160
subst 19200 19222 19201 19229 19230
subst 19200 19201 19191 19221 19231
= 19062 1729
refl 19060
law 19234
subst 19233 4629 10334 19088 19235
subst 19197 19198 19191 19232 19236
subst 19196 19060 19191 19237 19188
subst 19064 19194 19192 19195 19238
subst 19193 19061 19192 19239 19188
= 19047 1708
= 19046 1
* 646 12160
* 653 2464
= 19244 1
* 5 4629
* 17 5099
= 19247 70
refl 19246
law 19249
subst 19248 4629 10334 19088 19250
* 1395 17
* 19202 1
* 17 2601
= 19253 19254
spec 12193 646 12194
spec 19255 17 19256
* 17352 17
* 19223 127
= 19259 1465
refl 19258
law 19261
subst 19260 17352 1395 19226 19262
= 1 19259
* 19223 1
* 653 70
= 19265 19266
spec 19112 5 19113
spec 19267 17 19268
subst 19264 19258 19243 19269 19262
subst 19245 19258 19252 19263 19270
subst 19245 19252 19246 19257 19271
subst 19245 19246 19191 19251 19272
= 19046 2601
refl 19053
law 19275
subst 19274 69 12160 17028 19276
subst 19242 19243 19191 19273 19277
refl 19054
law 19279
subst 19241 19053 19191 19278 19280
subst 19059 19194 19192 19195 19281
subst 19059 19192 19061 19240 19282
subst 19059 19061 19056 19190 19283
mp 19057 19058 19284
intro 19285
mp 19051 19052 19286
intro 19287
mp 19045 3855 19288
intro 19289
gen 19290
mp 2246 3855 19291
intro 19292
dne 19293
mp 19036 3855 19294
intro 19295
gen 19296
mp 2249 3855 19297
intro 19298
dne 19299
mp 19028 3855 19300
intro 19301
gen 19302
mp 2298 3855 19303
intro 19304
dne 19305
intro 19306
intro 19307
gen 19308
gen 19309
gen 19310
gen 19311
mp 2305 19020 19312
intro 19313
spec 17892 1 3855
= 2275 2274
spec 17880 5 3855
+ 142 5974
= 1 19318
refl 2274
law 19320
subst 19319 2274 2275 3855 19321
mp 19316 19317 19322
intro 19323
mp 17882 19315 19324
intro 19325
mp 17894 3855 19326
intro 19327
gen 19328
mp 2278 3855 19329
intro 19330
dne 19331
mp 17885 3855 19332
intro 19333
gen 19334
mp 2281 3855 19335
intro 19336
dne 19337
intro 19338
gen 19339
gen 19340
gen 19341
mp 2295 19314 19342
intro 19343
= 18729 19021
imp 19345 89
all 19346
imp 19347 89
imp 19348 89
all 19349
imp 19350 89
= 18914 19029
imp 19352 89
all 19353
imp 19354 89
imp 19355 89
all 19356
imp 19357 89
+ 653 4846
= 19359 19038
imp 19360 89
all 19361
imp 19362 89
imp 19363 89
all 19364
imp 19365 89
+ 824 16271
+ 646 4396
= 19367 19368
imp 19369 89
all 19370
imp 19371 89
imp 19372 89
all 19373
imp 19374 89
* 824 148
+ 653 19376
= 19377 19038
imp 19378 89
all 19379
imp 19380 89
spec 19373 150 3855
* 653 150
+ 646 19383
* 653 25
+ 142 19385
= 19384 19386
spec 19379 25 3855
= 19377 1
+ 646 5099
+ 19390 4652
* 824 142
+ 653 19392
* 824 17
+ 19393 19394
= 19395 1
+ 506 19223
+ 19397 4652
+ 646 18256
+ 19399 19394
= 19400 1
+ 17897 19223
+ 646 19394
+ 19403 18256
= 19404 1
+ 19029 19223
+ 506 4846
+ 19407 18256
= 19408 1
+ 19202 142
+ 10325 19410
* 824 150
+ 506 19412
= 1 19413
= 19413 1
+ 10325 19202
+ 142 19416
* 127 824
+ 1177 19418
+ 506 19419
= 19420 1
+ 142 19202
+ 10325 19422
+ 506 19418
+ 1177 19424
+ 1177 1
= 19425 19426
spec 9768 19202 9769
refl 19423
law 19429
subst 19427 19422 19410 19428 19430
+ 506 19426
+ 1177 1708
= 19432 19433
spec 9808 10325 9809
spec 19434 19202 19435
subst 19421 19423 19411 19431 19436
= 19413 1708
= 19412 1
* 653 42
* 824 6197
= 19441 1
+ 2601 19223
+ 4846 18256
= 19444 1
+ 10325 19223
+ 1177 18256
= 19447 19426
= 3991 11592
spec 66 653 3855
spec 19449 17 19450
refl 19446
law 19452
subst 19448 19223 19202 19451 19453
+ 1 18256
= 19444 19455
spec 19449 1 19450
refl 19443
law 19458
subst 19456 2601 10325 19457 19459
subst 19445 19446 19416 19454 19460
* 824 8
+ 4846 3991
= 19462 19463
* 857 8
+ 16271 4396
= 19465 19466
all 19467
spec 74 653 3855
spec 19468 1 19469
spec 19464 17 19470
subst 19442 19443 19416 19461 19471
= 19412 3991
spec 10502 1 10503
refl 19385
law 19475
subst 19473 25 42 19474 19476
subst 19439 19440 19416 19472 19477
refl 19386
law 19479
subst 19438 19385 19416 19478 19480
subst 19415 19417 19411 19437 19481
subst 19414 19386 19411 19482 19480
+ 10325 142
+ 19484 19202
+ 1177 506
+ 19486 19418
= 19487 1
+ 19486 1
= 19489 19433
* 17 857
+ 19491 5
+ 19492 1
+ 19491 8
= 19493 19494
all 19495
spec 23 10325 3855
spec 19496 142 19497
spec 19490 19202 19498
subst 19488 19423 19411 19431 19499
+ 19484 19223
+ 19486 18256
= 19502 19489
refl 19501
law 19504
subst 19503 19223 19202 19451 19505
= 19408 19455
= 19407 1
+ 142 10325
spec 9768 10325 9769
= 19407 1708
refl 19029
law 19512
subst 19511 2601 10325 19457 19513
subst 19508 19509 19484 19510 19514
refl 19406
law 19516
subst 19507 19029 19484 19515 19517
subst 19409 19501 19485 19506 19518
subst 19409 19485 19411 19500 19519
subst 19409 19411 19386 19483 19520
= 19404 19455
refl 19402
law 19523
subst 19522 17897 19029 3855 19524
subst 19405 19406 19386 19521 19525
+ 19202 506
+ 1001 19527
= 1 19404
+ 1001 506
+ 19530 19202
* 17 824
+ 19532 646
+ 19533 19418
= 19534 1
+ 506 19202
+ 1001 19536
+ 646 19418
+ 19532 19538
+ 19532 1
= 19539 19540
spec 8340 19202 8341
refl 19537
law 19543
subst 19541 19536 19527 19542 19544
+ 19533 1
+ 19532 1808
= 19546 19547
* 127 857
+ 19549 5
+ 19550 1
+ 19549 8
= 19551 19552
all 19553
spec 23 1001 3855
spec 19554 506 19555
spec 19548 19202 19556
subst 19535 19537 19528 19545 19557
+ 19530 19223
+ 19533 18256
= 19560 19546
refl 19559
law 19562
subst 19561 19223 19202 19451 19563
= 19403 1
+ 506 1001
spec 8340 1001 8341
= 19403 1808
spec 19449 5 19450
refl 17897
law 19570
subst 19568 4652 1001 19569 19571
subst 19565 19566 19530 19567 19572
subst 19522 17897 19530 19573 19524
subst 19405 19559 19531 19564 19574
subst 19405 19531 19528 19558 19575
subst 19529 19402 19528 19576 19524
+ 19527 1001
+ 19418 646
+ 19579 19532
= 19580 1
+ 19202 19530
+ 19418 19540
+ 19418 1
+ 19532 19584
= 19583 19585
* 142 857
+ 19587 8
+ 19587 1
+ 5 19589
= 19588 19590
all 19591
spec 34 19202 3855
spec 19592 1001 19593
spec 19586 506 19594
+ 19202 19566
+ 646 19532
+ 19418 19597
= 19598 19584
refl 19596
law 19600
subst 19599 19566 19530 19567 19601
+ 19579 1
+ 19418 1808
= 19603 19604
+ 19587 5
+ 19606 1
= 19607 19588
all 19608
spec 23 19202 3855
spec 19609 506 19610
spec 19605 1001 19611
subst 19581 19596 19582 19602 19612
subst 19581 19582 19528 19595 19613
+ 19527 4652
+ 19579 19394
= 19616 19603
refl 19615
law 19618
subst 19617 4652 1001 19569 19619
+ 1 19394
= 19400 19621
= 19399 1
= 19399 1808
refl 19397
law 19625
subst 19624 19223 19202 19451 19626
subst 19623 19536 19527 19542 19627
refl 19398
law 19629
subst 19622 19397 19527 19628 19630
subst 19401 19615 19578 19620 19631
subst 19401 19578 19528 19614 19632
subst 19401 19528 19402 19577 19633
subst 19401 19402 19386 19526 19634
= 19395 19621
refl 19391
law 19637
subst 19636 19390 19397 3855 19638
subst 19396 19398 19386 19635 19639
+ 10349 646
+ 1001 19641
= 1 19395
+ 19641 1001
+ 10556 653
+ 19645 19532
= 19646 1
+ 1001 646
+ 10349 19648
+ 10556 19540
+ 19532 10558
= 19650 19651
* 506 857
+ 19653 8
+ 19653 1
+ 5 19655
= 19654 19656
all 19657
spec 34 10349 3855
spec 19658 1001 19659
spec 19652 646 19660
+ 646 1001
+ 10349 19662
+ 653 19532
+ 10556 19664
= 19665 10558
spec 10364 1001 10365
refl 19663
law 19668
subst 19666 19662 19648 19667 19669
+ 19645 1
+ 10556 2556
= 19671 19672
+ 19653 5
+ 19674 1
= 19675 19654
all 19676
spec 23 10349 3855
spec 19677 646 19678
spec 19673 1001 19679
subst 19647 19663 19649 19670 19680
subst 19647 19649 19642 19661 19681
+ 19641 4652
+ 19645 19394
= 19684 19671
refl 19683
law 19686
subst 19685 4652 1001 19569 19687
= 19393 1
+ 646 10349
spec 10364 10349 10365
= 19393 2556
spec 19449 127 19450
refl 19390
law 19694
subst 19692 5099 10349 19693 19695
subst 19689 19690 19641 19691 19696
subst 19636 19390 19641 19697 19638
subst 19396 19683 19644 19688 19698
subst 19396 19644 19642 19682 19699
subst 19643 19391 19642 19700 19638
+ 1001 10349
+ 646 19702
+ 19532 10556
+ 653 19704
= 19705 1
+ 1001 19690
+ 653 10556
+ 19532 19708
= 19709 19540
refl 19707
law 19711
subst 19710 19690 19641 19691 19712
+ 653 19540
+ 19532 2556
= 19714 19715
spec 10376 1001 10377
spec 19716 10349 19717
subst 19706 19707 19642 19713 19718
= 19377 2556
= 19376 1
* 653 6197
* 824 6290
= 19723 1
+ 4652 5099
+ 19394 19392
= 19726 1
+ 1001 5099
+ 19532 19392
= 19729 19540
refl 19728
law 19731
subst 19730 5099 10349 19693 19732
+ 1 19392
= 19726 19734
refl 19725
law 19736
subst 19735 4652 1001 19569 19737
subst 19727 19728 19702 19733 19738
* 824 25
+ 19394 3991
= 19740 19741
spec 19468 5 19469
spec 19742 127 19743
subst 19724 19725 19702 19739 19744
= 19376 3991
spec 9815 5 9816
refl 19383
law 19748
subst 19746 150 6197 19747 19749
subst 19721 19722 19702 19745 19750
refl 19384
law 19752
subst 19720 19383 19702 19751 19753
subst 19389 19703 19642 19719 19754
subst 19389 19642 19391 19701 19755
subst 19389 19391 19386 19640 19756
mp 19387 19388 19757
intro 19758
mp 19381 19382 19759
intro 19760
mp 19375 3855 19761
intro 19762
gen 19763
mp 19032 3855 19764
intro 19765
dne 19766
mp 19366 3855 19767
intro 19768
gen 19769
mp 19035 3855 19770
intro 19771
dne 19772
mp 19358 3855 19773
intro 19774
gen 19775
mp 2246 3855 19776
intro 19777
dne 19778
mp 19351 3855 19779
intro 19780
gen 19781
mp 2249 3855 19782
intro 19783
dne 19784
intro 19785
intro 19786
gen 19787
gen 19788
gen 19789
gen 19790
mp 2272 19344 19791
intro 19792
+ 127 161
= 1132 19794
imp 19795 89
all 19796
imp 19797 89
= 1132 161
imp 19799 89
all 19800
imp 19801 89
= 1647 5070
imp 19803 89
all 19804
imp 19805 89
= 1647 142
imp 19807 89
all 19808
imp 19809 89
imp 19806 19810
imp 1651 19811
= 1859 18
imp 19813 89
all 19814
imp 19815 89
= 1859 17
imp 19817 89
all 19818
imp 19819 89
imp 19816 19820
imp 1902 19821
all 19822
spec 2227 127 3855
spec 19823 17 19824
spec 19812 163 19825
= 163 163
spec 19800 5 3855
refl 163
law 19829
mp 19827 19828 19830
intro 19831
mp 19802 19826 19832
= 420 2229
spec 19796 1 3855
= 2273 1
= 1 19794
refl 2229
law 19838
subst 19837 2229 2230 3855 19839
+ 0 2273
= 1 19841
= 19841 1
+ 0 1465
spec 3 1465 3855
= 19841 2
refl 2230
law 19847
subst 19846 420 1465 16571 19848
subst 19843 19844 1465 19845 19849
subst 19842 2230 1465 19850 19848
subst 19836 1465 2230 19851 16571
subst 19836 2230 2229 19840 19852
mp 19834 19835 19853
intro 19854
mp 19798 19833 19855
mp 2299 3855 19856
intro 19857
gen 19858
mp 2233 3855 19859
intro 19860
dne 19861
mp 424 3855 19862
intro 19863
gen 19864
mp 2236 3855 19865
intro 19866
dne 19867
intro 19868
gen 19869
gen 19870
mp 2240 19793 19871
intro 19872
= 420 5013
imp 19874 89
all 19875
imp 19876 89
= 1132 17
imp 19878 89
all 19879
imp 19880 89
= 1132 18
imp 19882 89
all 19883
imp 19884 89
imp 19885 1136
imp 19881 19886
spec 13811 1 13812
spec 19887 5 19888
mp 1222 19889 3855
subst 1136 8 13 8367 3855
mp 19877 19890 19891
intro 19892
intro 19893
gen 19894
gen 19895
gen 19896
mp 2228 19873 19897
intro 19898
= 1132 2654
imp 19900 89
all 19901
= 1647 127
imp 19903 89
all 19904
imp 19905 89
+ 9110 1
= 19907 142
imp 19908 89
all 19909
imp 19910 89
spec 102 142 3855
subst 1902 0 17 4032 19912
intro 19913
= 128 0
imp 19915 89
all 19916
imp 19917 89
spec 2181 17 3855
+ 5039 1
+ 0 142
= 19920 19921
imp 19922 89
all 19923
imp 19924 89
+ 0 5
= 10589 19926
imp 19927 89
all 19928
imp 19929 89
= 143 0
imp 19931 89
all 19932
imp 19933 89
imp 19930 19934
= 9777 18
imp 19936 89
all 19937
imp 19938 89
imp 19939 13859
all 19940
spec 181 17 3855
spec 19941 0 19942
spec 19935 127 19943
= 19907 19921
imp 19945 89
all 19946
imp 19947 89
= 19920 9110
imp 19949 89
all 19950
imp 19951 89
= 9774 9114
imp 19953 89
all 19954
imp 19955 89
+ 9114 1
= 19957 5
imp 19958 89
all 19959
imp 19960 89
= 9774 5
imp 19962 89
all 19963
imp 19964 89
imp 19961 19965
imp 19956 19966
+ 0 127
+ 506 646
+ 19969 1
= 19970 17
imp 19971 89
all 19972
imp 19973 89
= 19970 5
imp 19975 89
all 19976
imp 19977 89
imp 123 19978
imp 19974 19979
all 19980
spec 140 5020 3855
spec 19981 2654 19982
spec 19967 19968 19983
= 5020 2654
= 5039 1
imp 19986 19965
spec 125 5020 3855
spec 19987 2654 19988
spec 9815 17 9816
refl 2654
law 19991
subst 15326 2654 5020 19990 19992
mp 19985 19989 19993
mp 19952 19984 19994
= 143 19921
imp 19996 89
all 19997
imp 19998 89
= 19957 506
imp 20000 89
all 20001
imp 20002 89
imp 13863 19961
imp 20003 20004
+ 646 506
+ 20006 1
= 20007 17
imp 20008 89
all 20009
imp 20010 89
= 20007 5
imp 20012 89
all 20013
imp 20014 89
imp 123 20015
imp 20011 20016
all 20017
spec 140 2654 3855
spec 20018 127 20019
spec 20005 19968 20020
mp 19911 20021 3855
= 127 19968
imp 6292 13863
spec 125 127 3855
spec 20024 19968 20025
= 1 19921
spec 3 127 3855
refl 19968
law 20029
subst 20027 19968 127 20028 20030
mp 20023 20026 20031
mp 19999 20022 20032
mp 19948 19995 20033
mp 19925 19944 20034
mp 19918 19919 20035
mp 298 19914 20036
intro 20037
= 4238 142
imp 20039 89
all 20040
imp 20041 89
= 19907 2241
imp 20043 89
all 20044
imp 20045 89
= 19957 4629
imp 20047 89
all 20048
imp 20049 89
= 4630 5
imp 20051 89
all 20052
imp 20053 89
imp 20054 19961
imp 20050 20055
spec 20018 1132 20019
spec 20056 127 20057
= 2654 1132
= 9110 1
imp 20060 19961
spec 125 2654 3855
spec 20061 1132 20062
= 1 2241
refl 1132
law 20065
subst 20064 1132 2654 3855 20066
mp 20059 20063 20067
mp 20046 20058 20068
= 5975 142
imp 20070 89
all 20071
imp 20072 89
= 4238 5974
imp 20074 89
all 20075
imp 20076 89
= 4630 16378
imp 20078 89
all 20079
imp 20080 89
+ 16378 1
= 20082 5
imp 20083 89
all 20084
imp 20085 89
imp 20086 20054
imp 20081 20087
= 5104 17
imp 20089 89
all 20090
imp 20091 89
imp 123 5108
imp 20092 20093
all 20094
spec 140 1132 3855
spec 20095 2273 20096
spec 20088 127 20097
= 1708 506
imp 20099 89
all 20100
imp 20101 89
= 1808 646
imp 20103 89
all 20104
imp 20105 89
= 4630 17352
imp 20107 89
all 20108
imp 20109 89
imp 123 20110
imp 20106 20111
= 2556 653
imp 20113 89
all 20114
imp 20115 89
+ 19223 1
= 20117 4652
imp 20118 89
all 20119
imp 20120 89
imp 123 20121
imp 20116 20122
all 20123
= 3945 127
imp 20125 89
all 20126
imp 20127 89
+ 19394 1
= 20129 163
imp 20130 89
all 20131
imp 20132 89
imp 123 20133
imp 20128 20134
all 20135
all 20136
spec 172 142 3855
spec 20137 142 20138
spec 20124 1 20139
spec 20112 5 20140
spec 107 142 3855
mp 20102 20141 20142
imp 451 443
spec 221 5 3855
spec 20144 1 20145
mp 215 20146 3855
mp 219 20143 20147
mp 20077 20098 20148
= 2273 127
= 5974 1
imp 20151 20086
spec 125 2273 3855
spec 20152 127 20153
mp 20150 20154 3855
mp 20073 20149 20155
mp 20042 20069 20156
mp 19911 20038 20157
mp 19906 3855 20158
intro 20159
= 1859 142
imp 20161 89
all 20162
imp 20163 89
spec 20162 1 3855
= 17878 9110
+ 1 17352
= 20167 9814
= 17352 142
imp 20168 20169
+ 1 19223
= 20171 13
= 19223 5
imp 20172 20173
all 20174
spec 46 1647 3855
spec 20175 127 20176
spec 20170 142 20177
= 18729 1
+ 5974 1647
+ 16378 17352
= 20181 1
* 506 25
* 646 150
= 20184 1
= 20184 1859
refl 20183
law 20187
subst 20186 25 5 3855 20188
subst 20185 2241 9110 3855 20189
= 1 20184
* 646 128
+ 16378 1859
= 20192 20193
* 653 8
+ 4652 2601
= 20195 20196
all 20197
spec 74 506 3855
spec 20198 17 20199
spec 20194 1 20200
subst 20191 20183 20180 20201 20188
subst 20182 20183 9110 20190 20202
= 18729 20167
= 1 16378
refl 5974
law 20206
subst 20205 5974 142 3855 20207
refl 17878
law 20209
subst 20204 142 5974 20208 20210
subst 20179 20180 9110 20203 20211
mp 20166 20178 20212
mp 19903 20165 20213
intro 20214
mp 20164 3855 20215
intro 20216
gen 20217
mp 122 3855 20218
intro 20219
dne 20220
mp 19906 3855 20221
intro 20222
mp 215 20160 20223
intro 20224
dne 20225
mp 19906 3855 20226
intro 20227
gen 20228
mp 19902 3855 20229
intro 20230
dne 20231
mp 19881 3855 20232
intro 20233
gen 20234
mp 423 3855 20235
intro 20236
dne 20237
intro 20238
intro 20239
gen 20240
gen 20241
gen 20242
mp 2223 19899 20243
intro 20244
mp 2198 3855 3855
intro 20246
intro 20247
mp 2200 3855 20248
intro 20249
dne 20250
mp 447 3855 3855
intro 20252
intro 20253
mp 2197 20251 20254
intro 20255
dne 20256
mp 447 3855 20257
mp 2200 3855 18780
intro 20259
dne 20260
mp 558 3855 20261
imp 631 558
imp 510 20263
all 20264
imp 20265 89
imp 13925 20266
imp 20267 89
imp 20268 89
imp 17150 20269
mp 20268 3855 3855
intro 20271
intro 20272
mp 20270 3855 20273
intro 20274
dne 20275
mp 20265 3855 3855
intro 20277
intro 20278
mp 20267 20276 20279
intro 20280
dne 20281
spec 20264 1 20282
mp 631 20283 3855
mp 558 20284 3855
intro 20285
intro 20286
gen 20287
mp 2204 20262 20288
intro 20289
mp 2207 20258 20290
intro 20291
intro 20292
gen 20293
gen 20294
gen 20295
mp 2214 20245 20296
intro 20297
mp 102 3855 17456
spec 92 1 3855
mp 92 3855 20300
gen 14152
mp 2185 20301 20302
intro 20303
mp 2188 20299 20304
intro 20305
gen 20306
mp 2192 20298 20307
intro 20308
spec 229 1 3855
spec 228 0 20310
mp 2180 20311 3855
mp 112 20312 4221
intro 20313
gen 20314
mp 2182 20309 20315
intro 20316
imp 2632 2595
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
imp 20322 2609
imp 20323 89
imp 20324 89
imp 2757 20325
imp 20326 89
imp 20327 89
imp 2618 20328
imp 20329 89
imp 3531 2759
imp 20331 89
imp 20332 89
all 20333
imp 20334 89
imp 20335 2767
imp 20336 89
imp 20337 89
imp 12208 20338
imp 20339 89
imp 20340 89
imp 3517 20341
imp 20342 89
= 17 142
imp 20343 20344
imp 20330 20345
imp 10975 14043
imp 15561 20347
all 20348
all 20349
imp 7035 1175
imp 4534 11554
imp 20352 89
imp 20353 89
all 20354
imp 20355 89
imp 20356 11567
imp 20357 89
imp 20358 89
imp 20351 20359
imp 20360 89
imp 20361 89
imp 4503 20362
imp 20363 89
imp 7967 15130
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
imp 20369 15138
imp 20370 89
imp 20371 89
imp 7036 20372
imp 20373 89
imp 20374 89
imp 7951 20375
imp 20376 89
imp 20377 1915
imp 20364 20378
all 20379
all 20380
all 20381
imp 4746 1848
imp 20383 89
imp 20384 89
all 20385
imp 20386 89
imp 1858 11671
imp 4755 20388
imp 20389 89
imp 20387 20390
imp 20391 89
imp 20392 89
imp 1815 20393
imp 20394 89
imp 20395 89
imp 4715 20396
imp 20397 89
imp 14544 1915
imp 20398 20399
all 20400
all 20401
all 20402
all 20403
spec 1922 506 3855
spec 20404 142 20405
spec 20382 5 20406
spec 20350 1 20407
spec 14074 127 20408
spec 20346 17 20409
mp 1914 20410 3855
mp 1875 20411 3855
mp 18045 3855 20412
intro 20413
gen 20414
mp 2169 3855 20415
intro 20416
dne 20417
intro 20418
gen 20419
intro 20420
gen 20421
gen 20422
gen 20423
gen 20424
mp 2177 20317 20425
intro 20426
imp 2898 3010
imp 20428 89
imp 20429 89
all 20430
imp 2833 3941
imp 20432 2847
imp 20433 89
imp 20434 6292
imp 14220 20435
imp 4109 1208
imp 20437 89
imp 20438 89
all 20439
imp 20440 89
imp 20441 14333
imp 20442 89
imp 20443 89
imp 1714 20444
imp 20445 89
imp 20446 89
imp 4095 20447
imp 20448 89
imp 20449 89
all 20450
imp 20451 89
imp 2553 20452
imp 20453 4132
imp 20454 89
imp 14347 119
imp 20455 20456
all 20457
spec 2014 1 3855
spec 2013 142 20459
spec 20458 127 20460
spec 20436 17 20461
imp 14199 1307
imp 20463 89
imp 20464 89
all 20465
imp 20466 89
imp 20467 3151
imp 20468 89
imp 20469 89
imp 4335 20470
imp 20471 89
imp 20472 89
imp 14184 20473
imp 20474 89
imp 20475 89
all 20476
imp 20477 89
imp 2833 20478
imp 20479 14218
imp 20480 89
imp 2870 16419
imp 20482 89
imp 20483 89
imp 357 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
imp 20489 89
all 20490
imp 20491 89
= 3330 4361
imp 20493 89
all 20494
imp 20495 89
+ 4366 506
= 17 20497
imp 20498 89
all 20499
imp 20500 89
imp 20501 89
imp 20496 20502
imp 20503 89
imp 20504 89
imp 4475 20505
imp 20506 89
imp 20507 89
imp 357 20508
imp 20509 89
imp 20510 89
all 20511
imp 20512 89
imp 20513 89
all 20514
imp 20515 89
imp 4486 2351
imp 20516 20517
= 696 4673
imp 20519 89
all 20520
imp 20521 89
+ 4678 142
= 17 20523
imp 20524 89
all 20525
imp 20526 89
imp 20527 89
imp 20522 20528
imp 20529 89
imp 20530 89
imp 4671 20531
imp 20532 89
imp 20533 89
imp 357 20534
imp 20535 89
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
all 20540
imp 20541 89
imp 4698 119
imp 20542 20543
all 20544
spec 2079 506 3855
spec 20545 5 20546
spec 20518 1 20547
mp 20492 20548 3855
mp 2898 20549 3855
subst 20481 5 1 20550 3855
mp 2946 20462 20551
mp 3009 20552 3855
intro 20553
mp 3009 3855 3855
intro 20555
intro 20556
mp 20428 3855 20557
intro 20558
dne 20559
mp 3009 20554 20560
intro 20561
mp 20428 3855 14829
intro 20563
dne 20564
mp 2898 20562 20565
intro 20566
mp 20429 20567 3855
mp 12855 3855 20568
intro 20569
gen 20570
mp 20431 3855 20571
intro 20572
dne 20573
intro 20574
mp 2128 3855 3855
intro 20576
intro 20577
mp 2130 3855 20578
intro 20579
dne 20580
mp 2128 20575 20581
intro 20582
mp 2094 3855 3855
intro 20584
intro 20585
mp 2130 3855 20586
intro 20587
dne 20588
mp 2094 20583 20589
intro 20590
mp 2131 20591 3855
mp 37 3855 20592
intro 20593
gen 20594
mp 2133 3855 20595
intro 20596
dne 20597
intro 20598
intro 20599
gen 20600
gen 20601
gen 20602
gen 20603
mp 2167 20427 20604
intro 20605
= 696 12403
imp 20607 89
all 20608
imp 20609 89
+ 12408 142
= 17 20611
imp 20612 89
all 20613
imp 20614 89
imp 20615 89
imp 20610 20616
imp 20617 89
imp 20618 89
imp 14869 20619
imp 20620 89
imp 20621 89
imp 357 20622
imp 20623 89
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
all 20628
imp 20629 89
imp 14880 119
imp 20630 20631
all 20632
all 20633
imp 2079 20634
all 20635
all 5709
ind 2079
spec 2027 5 3855
mp 5706 20639 3855
subst 2351 51 1 14861 20640
intro 20641
intro 20642
gen 20643
gen 20644
mp 20637 20638 20645
= 17 266
imp 20647 89
imp 1282 20648
imp 20649 89
imp 20650 89
all 20651
= 5 705
imp 20653 89
imp 2094 20654
imp 20655 89
imp 20656 89
all 20657
imp 20658 89
imp 7215 20659
spec 2063 17 3855
spec 20660 5 20661
mp 20630 20662 3855
= 17 705
imp 20664 89
imp 2094 20665
imp 20666 89
imp 20667 89
all 20668
= 696 7190
imp 20670 89
all 20671
imp 20672 89
+ 7195 142
= 17 20674
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
imp 20673 20679
imp 20680 89
imp 20681 89
imp 7187 20682
imp 20683 89
imp 20684 89
imp 357 20685
imp 20686 89
imp 20687 89
all 20688
imp 20689 89
imp 20690 89
all 20691
imp 20692 89
= 184 3479
imp 20694 89
all 20695
imp 20696 89
imp 20697 396
all 20698
all 20699
s 1660
* 20701 5
s 20702
= 799 20703
imp 20704 89
all 20705
imp 20706 89
* 1 20703
+ 20708 127
= 17 20709
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
imp 20707 20714
imp 20715 89
imp 20716 89
imp 20700 20717
imp 20718 89
imp 20719 89
imp 357 20720
imp 20721 89
imp 20722 89
all 20723
imp 20724 89
imp 20725 89
all 20726
imp 20727 89
* 697 1
= 5 20729
imp 20730 89
imp 2898 20731
imp 20732 89
imp 20733 89
all 20734
imp 20735 89
imp 20728 20736
spec 2063 127 3855
spec 20737 5 20738
mp 20693 20739 3855
* 697 17
= 20741 1
mp 20664 3855 3855
intro 20743
intro 20744
mp 20666 3855 20745
intro 20746
dne 20747
subst 1283 17 705 20748 4031
= 20741 20729
= 3330 2873
imp 20751 89
all 20752
imp 20753 89
+ 2878 506
= 17 20755
imp 20756 89
all 20757
imp 20758 89
imp 20759 89
imp 20754 20760
imp 20761 89
imp 20762 89
imp 2870 20763
imp 20764 89
imp 20765 89
imp 357 20766
imp 20767 89
imp 20768 89
all 20769
imp 20770 89
imp 20771 89
all 20772
imp 20773 89
imp 2898 2351
imp 20774 20775
imp 4486 119
imp 14643 20777
all 20778
spec 20779 5 3855
spec 20776 1 20780
= 127 702
imp 20782 89
imp 3922 20783
mp 3922 3855 3855
intro 20785
intro 20786
mp 20784 3855 20787
intro 20788
dne 20789
mp 3922 20781 20790
mp 20666 3855 20586
intro 20792
dne 20793
mp 2094 20791 20794
refl 702
law 20796
subst 20750 5 1 20795 20797
subst 20742 705 17 20749 20798
mp 20782 3855 3855
intro 20800
intro 20801
mp 20784 3855 20802
intro 20803
dne 20804
subst 6292 702 17 20799 20805
mp 12855 3855 20806
intro 20807
gen 20808
mp 20669 20740 20809
intro 20810
dne 20811
mp 37 3855 20812
intro 20813
gen 20814
mp 20652 20663 20815
intro 20816
dne 20817
intro 20818
intro 20819
gen 20820
gen 20821
intro 20822
gen 20823
mp 20636 20646 20824
mp 2080 20606 20825
intro 20826
imp 20652 89
= 127 705
imp 20829 89
imp 2094 20830
imp 20831 89
imp 20832 89
all 20833
imp 20834 89
s 20741
= 7 20836
imp 20837 89
all 20838
imp 20839 89
* 1 20836
+ 20841 5
= 127 20842
imp 20843 89
all 20844
imp 20845 89
imp 20846 89
imp 20840 20847
imp 20848 89
imp 20849 89
all 20850
= 506 369
imp 20852 89
all 20853
imp 20854 89
imp 20855 89
imp 367 20856
imp 20857 89
imp 20858 89
all 20859
imp 20860 89
all 20861
spec 480 5 3855
spec 20862 1 20863
spec 478 127 20864
= 142 20729
imp 20866 89
imp 2898 20867
imp 20868 89
imp 20869 89
all 20870
imp 20871 89
spec 20870 1 3855
= 142 350
imp 20874 89
all 20875
imp 20876 89
imp 20877 89
imp 348 20878
imp 20879 89
= 646 369
imp 20881 89
all 20882
imp 20883 89
imp 20884 89
imp 367 20885
imp 20886 89
= 646 388
imp 20888 89
all 20889
imp 20890 89
imp 20891 89
imp 386 20892
imp 20893 89
imp 20887 20894
imp 1252 20895
all 20896
all 20897
= 184 1257
imp 20899 89
all 20900
imp 20901 89
+ 1262 17
= 142 20903
imp 20904 89
all 20905
imp 20906 89
imp 20907 89
imp 20902 20908
imp 20909 89
imp 20910 89
imp 20898 20911
imp 20912 89
imp 20913 89
imp 20880 20914
imp 20915 89
imp 20916 89
all 20917
imp 20918 89
spec 2092 17 3855
= 342 5126
imp 20921 89
all 20922
imp 20923 89
* 1 5126
+ 20925 51
= 127 20926
imp 20927 89
all 20928
imp 20929 89
imp 20930 89
imp 20924 20931
imp 20932 89
* 380 142
s 20934
= 379 20935
imp 20936 89
all 20937
imp 20938 89
* 1 20935
+ 20940 377
= 506 20941
imp 20942 89
all 20943
imp 20944 89
imp 20945 89
imp 20939 20946
imp 20947 89
imp 881 20948
imp 1073 20949
all 20950
all 20951
imp 20952 20850
imp 20953 89
imp 20954 89
imp 20933 20955
imp 20956 89
spec 20917 5 3855
mp 20933 3855 3855
= 799 2871
imp 20960 89
all 20961
imp 20962 89
= 7 526
imp 20964 89
all 20965
imp 20966 89
* 1 526
+ 20968 5
= 646 20969
imp 20970 89
all 20971
imp 20972 89
imp 20973 89
imp 20967 20974
imp 20975 89
s 18457
+ 20977 1
s 261
* 20979 506
s 20980
= 20978 20981
imp 20982 89
all 20983
imp 20984 89
* 1 20981
+ 20986 18457
= 646 20987
imp 20988 89
all 20989
imp 20990 89
imp 20991 89
imp 20985 20992
imp 20993 89
imp 20976 20994
imp 20963 20995
* 380 646
s 20997
= 379 20998
imp 20999 89
all 21000
imp 21001 89
* 1 20998
+ 21003 377
= 653 21004
imp 21005 89
all 21006
imp 21007 89
imp 21008 89
imp 21002 21009
imp 21010 89
imp 662 21011
imp 20697 21012
all 21013
spec 21014 5 3855
spec 20996 1 21015
= 2556 1660
imp 21017 89
all 21018
imp 21019 89
imp 11919 4213
imp 9264 21021
spec 5121 646 5122
spec 21022 907 21023
mp 1073 21024 3855
spec 117 646 3855
mp 21020 21025 21026
mp 12397 21016 21027
mp 881 21028 3855
intro 21029
intro 21030
gen 21031
gen 21032
mp 20952 3855 21033
mp 20849 21034 3855
intro 21035
mp 20954 20959 21036
intro 21037
mp 20957 20958 21038
intro 21039
mp 20919 20920 21040
intro 21041
mp 2094 3855 21042
+ 1094 1
* 12401 17
s 21045
= 21044 21046
imp 21047 89
all 21048
imp 21049 89
* 1 21046
+ 21051 1093
= 127 21052
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
imp 21050 21057
imp 21058 89
= 696 21046
imp 21060 89
all 21061
imp 21062 89
+ 21051 142
= 127 21064
imp 21065 89
all 21066
imp 21067 89
imp 21068 89
imp 21063 21069
imp 21070 89
* 7188 127
s 21072
= 3330 21073
imp 21074 89
all 21075
imp 21076 89
* 1 21073
+ 21078 506
= 142 21079
imp 21080 89
all 21081
imp 21082 89
imp 21083 89
imp 21077 21084
imp 21085 89
= 7 21073
imp 21087 89
all 21088
imp 21089 89
+ 21078 5
= 142 21091
imp 21092 89
all 21093
imp 21094 89
imp 21095 89
imp 21090 21096
imp 21097 89
imp 21098 6292
imp 21086 21099
* 20701 142
s 21101
= 184 21102
imp 21103 89
all 21104
imp 21105 89
* 1 21102
+ 21107 17
= 506 21108
imp 21109 89
all 21110
imp 21111 89
imp 21112 89
imp 21106 21113
imp 21114 89
= 7 21102
imp 21116 89
all 21117
imp 21118 89
+ 21107 5
= 506 21120
imp 21121 89
all 21122
imp 21123 89
imp 21124 89
imp 21119 21125
imp 21126 89
imp 21127 119
imp 21115 21128
all 21129
= 184 526
imp 21131 89
all 21132
imp 21133 89
+ 20968 17
= 646 21135
imp 21136 89
all 21137
imp 21138 89
imp 21139 89
imp 21134 21140
imp 21141 89
imp 20976 119
imp 21142 21143
all 21144
all 21145
= 653 600
imp 21147 89
all 21148
imp 21149 89
imp 21150 89
imp 598 21151
imp 21152 89
= 653 751
imp 21154 89
all 21155
imp 21156 89
imp 21157 89
imp 750 21158
imp 21159 89
imp 21160 119
imp 21153 21161
all 21162
all 21163
all 21164
spec 764 17 3855
spec 21165 5 21166
spec 21146 695 21167
spec 21130 127 21168
spec 21100 705 21169
mp 21071 21170 3855
* 907 127
s 21172
= 7 21173
imp 21174 89
all 21175
imp 21176 89
* 1 21173
+ 21178 5
= 142 21179
imp 21180 89
all 21181
imp 21182 89
imp 21183 89
imp 21177 21184
imp 21185 89
+ 1257 1
= 21187 21073
imp 21188 89
all 21189
imp 21190 89
+ 21078 1256
= 142 21192
imp 21193 89
all 21194
imp 21195 89
imp 21196 89
imp 21191 21197
imp 21198 89
imp 21186 21199
imp 12965 21200
imp 12397 20949
all 21202
spec 21203 142 3855
spec 21201 1 21204
mp 12961 21205 12986
mp 20849 21206 3855
mp 21059 21171 21207
mp 20829 21043 21208
intro 21209
mp 20832 20873 21210
intro 21211
mp 20872 3855 21212
intro 21213
gen 21214
mp 20851 20865 21215
intro 21216
dne 21217
intro 21218
mp 1452 3855 3855
intro 21220
intro 21221
mp 2029 3855 21222
intro 21223
dne 21224
mp 1452 21219 21225
intro 21226
mp 914 3855 3855
intro 21228
intro 21229
mp 2029 3855 21230
intro 21231
dne 21232
mp 914 21227 21233
intro 21234
mp 2030 3855 3855
intro 21236
intro 21237
mp 2032 3855 21238
intro 21239
dne 21240
mp 2030 21235 21241
intro 21242
mp 357 3855 3855
intro 21244
intro 21245
mp 2032 3855 21246
intro 21247
dne 21248
mp 357 21243 21249
intro 21250
mp 2033 21251 3855
mp 20835 3855 21252
intro 21253
gen 21254
mp 2035 3855 21255
intro 21256
dne 21257
mp 20828 3855 21258
intro 21259
gen 21260
mp 2038 3855 21261
intro 21262
dne 21263
intro 21264
gen 21265
gen 21266
mp 2064 20827 21267
intro 21268
= 5 51
= 17 51
= 696 5126
imp 21272 89
all 21273
imp 21274 89
+ 20925 142
= 127 21276
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
imp 21275 21281
imp 21282 89
= 7 5126
imp 21284 89
all 21285
imp 21286 89
+ 20925 5
= 127 21288
imp 21289 89
all 21290
imp 21291 89
imp 21292 89
imp 21287 21293
imp 21294 89
imp 21295 5514
imp 21283 21296
= 184 5137
imp 21298 89
all 21299
imp 21300 89
* 1 5137
+ 21302 17
= 142 21303
imp 21304 89
all 21305
imp 21306 89
imp 21307 89
imp 21301 21308
imp 21309 89
= 7 5137
imp 21311 89
all 21312
imp 21313 89
+ 21302 5
= 142 21315
imp 21316 89
all 21317
imp 21318 89
imp 21319 89
imp 21314 21320
imp 21321 89
imp 21322 119
imp 21310 21323
all 21324
= 646 600
imp 21326 89
all 21327
imp 21328 89
imp 21329 89
imp 598 21330
imp 21331 89
= 646 751
imp 21333 89
all 21334
imp 21335 89
imp 21336 89
imp 750 21337
imp 21338 89
imp 21339 119
imp 21332 21340
all 21341
all 21342
all 21343
spec 764 5 3855
spec 21344 1 21345
spec 762 0 21346
spec 21325 17 21347
spec 21297 51 21348
mp 1425 21349 3855
mp 357 21350 3855
intro 21351
mp 1425 3855 3855
intro 21353
intro 21354
mp 2016 3855 21355
intro 21356
dne 21357
mp 1425 21352 21358
intro 21359
mp 399 3855 3855
intro 21361
intro 21362
mp 2016 3855 21363
intro 21364
dne 21365
mp 399 21360 21366
intro 21367
mp 2017 3855 3855
intro 21369
intro 21370
mp 2019 3855 21371
intro 21372
dne 21373
mp 2017 21368 21374
intro 21375
mp 2019 3855 21246
intro 21377
dne 21378
mp 357 21376 21379
intro 21380
mp 2020 21381 3855
mp 21271 3855 21382
intro 21383
gen 21384
mp 2022 3855 21385
intro 21386
dne 21387
mp 21270 3855 21388
intro 21389
gen 21390
mp 2025 3855 21391
intro 21392
dne 21393
intro 21394
gen 21395
mp 2028 21269 21396
intro 21397
mp 2006 3855 3855
intro 21399
intro 21400
mp 2008 3855 21401
intro 21402
dne 21403
mp 1329 21404 3855
subst 3608 1 0 21405 5574
mp 1330 3855 3855
intro 21407
intro 21408
mp 1987 3855 21409
intro 21410
dne 21411
mp 1329 21412 3855
subst 2351 0 1 21406 21413
mp 119 3855 21414
intro 21415
imp 1687 2759
imp 21417 89
imp 21418 89
all 21419
imp 21420 89
imp 2555 1652
imp 1613 21422
imp 21423 89
imp 21421 21424
imp 21425 89
imp 21426 89
imp 2562 21427
imp 21428 89
imp 21429 89
imp 2102 21430
imp 21431 89
imp 21432 89
all 21433
imp 21434 89
imp 1644 2759
imp 21436 89
imp 21437 89
all 21438
imp 21439 89
imp 21440 21424
imp 21441 89
imp 21442 89
imp 3380 21443
imp 21444 89
imp 21445 89
imp 1943 21446
imp 21447 89
imp 21448 89
all 21449
imp 21450 89
imp 21451 2351
imp 21435 21452
imp 3671 10895
imp 21454 89
imp 21455 89
all 21456
imp 21457 89
imp 10901 1903
imp 1857 21459
imp 21460 89
imp 21458 21461
imp 21462 89
imp 21463 89
imp 11422 21464
imp 21465 89
imp 21466 89
imp 3657 21467
imp 21468 89
imp 21469 89
all 21470
imp 21471 89
imp 1891 10895
imp 21473 89
imp 21474 89
all 21475
imp 21476 89
imp 21477 21461
imp 21478 89
imp 21479 89
imp 10893 21480
imp 21481 89
imp 21482 89
imp 1876 21483
imp 21484 89
imp 21485 89
all 21486
imp 21487 89
imp 21488 119
imp 21472 21489
all 21490
imp 2632 1208
imp 21492 89
imp 21493 89
all 21494
imp 21495 89
imp 1218 2642
imp 2542 21497
imp 21498 89
imp 21496 21499
imp 21500 89
imp 21501 89
imp 1714 21502
imp 21503 89
imp 21504 89
imp 2618 21505
imp 21506 89
imp 21507 89
all 21508
imp 21509 89
imp 2793 1208
imp 21511 89
imp 21512 89
all 21513
imp 21514 89
imp 21515 21499
imp 21516 89
imp 21517 89
imp 1176 21518
imp 21519 89
imp 21520 89
imp 2779 21521
imp 21522 89
imp 21523 89
all 21524
imp 21525 89
imp 21526 119
imp 21510 21527
all 21528
all 21529
spec 1964 17 3855
spec 21530 127 21531
spec 21491 5 21532
spec 21453 1 21533
mp 1986 3855 3855
intro 21535
intro 21536
mp 1987 3855 21537
intro 21538
dne 21539
mp 1289 21540 3855
mp 1985 21534 21541
mp 2005 3855 3855
intro 21543
intro 21544
mp 2008 3855 21545
intro 21546
dne 21547
mp 1289 21548 3855
mp 2004 21542 21549
mp 119 3855 21550
intro 21551
mp 1329 21416 21552
intro 21553
dne 21554
intro 21555
intro 21556
gen 21557
gen 21558
gen 21559
gen 21560
mp 2015 21398 21561
intro 21562
imp 3671 1893
imp 21564 89
imp 21565 89
all 21566
imp 21567 89
imp 21568 1906
imp 21569 89
imp 21570 89
imp 1966 21571
imp 21572 89
imp 21573 89
imp 3657 21574
imp 21575 89
imp 21576 89
all 21577
= 1729 506
imp 21579 89
imp 1846 21580
imp 21581 89
imp 21582 89
all 21583
imp 21584 89
imp 19820 89
imp 1858 21586
imp 1857 21587
imp 21588 89
imp 21585 21589
imp 21590 89
imp 21591 89
imp 1815 21592
imp 21593 89
imp 21594 89
imp 1813 21595
imp 21596 89
imp 2593 2759
imp 21598 89
imp 21599 89
all 21600
imp 21601 89
imp 21602 2767
imp 21603 89
imp 21604 89
imp 2562 21605
imp 21606 89
imp 21607 89
imp 2561 21608
imp 21609 89
= 142 127
imp 21610 21611
imp 14042 21612
= 3261 653
imp 21614 89
imp 12242 21615
imp 21616 89
imp 21617 89
all 21618
imp 21619 89
= 3991 142
imp 21621 89
all 21622
imp 21623 89
imp 21624 89
imp 10901 21625
imp 3990 21626
imp 21627 89
imp 21620 21628
imp 21629 89
imp 21630 89
imp 12228 21631
imp 21632 89
imp 21633 89
imp 12227 21634
imp 21635 89
imp 10912 18230
imp 21636 21637
all 21638
imp 4836 4642
imp 8485 11474
imp 21641 89
imp 21642 89
all 21643
imp 21644 89
imp 21645 11487
imp 21646 89
imp 21647 89
imp 21640 21648
imp 21649 89
imp 21650 89
imp 8471 21651
imp 21652 89
imp 10975 18245
imp 21653 21654
all 21655
all 21656
spec 20382 127 20406
spec 21657 5 21658
spec 21639 17 21659
spec 21613 1 21660
mp 21597 21661 3855
mp 21576 21662 3855
mp 12855 3855 21663
intro 21664
gen 21665
mp 21578 3855 21666
intro 21667
dne 21668
mp 37 3855 21669
intro 21670
gen 21671
mp 1941 3855 21672
intro 21673
dne 21674
intro 21675
intro 21676
gen 21677
gen 21678
gen 21679
gen 21680
mp 1965 21563 21681
intro 21682
imp 1812 89
= 8 506
imp 21685 89
all 21686
imp 21687 89
imp 21688 6292
imp 13863 21689
spec 229 127 3855
spec 21690 5 21691
imp 1846 2444
all 21693
imp 21694 1693
imp 1693 21694
imp 21696 89
imp 21695 21697
imp 1891 1892
all 21699
imp 2632 2758
all 21701
imp 3531 2826
all 21703
imp 21704 18416
imp 18416 21704
imp 21706 89
imp 21705 21707
imp 21708 89
imp 2642 21709
imp 21702 21710
imp 2555 21711
imp 2542 21712
imp 3981 10894
all 21714
imp 12242 2546
all 21716
= 1808 17
imp 21718 89
all 21719
imp 21720 89
imp 21717 21721
imp 21721 21717
imp 21723 89
imp 21722 21724
imp 21725 89
imp 3996 21726
imp 21715 21727
imp 10901 21728
imp 3990 21729
all 21730
imp 7839 1120
all 21732
imp 8485 631
all 21734
= 2556 17
imp 21736 89
all 21737
imp 21738 89
imp 21735 21739
imp 21739 21735
imp 21741 89
imp 21740 21742
imp 21743 89
imp 4401 21744
imp 21733 21745
imp 1131 21746
imp 4395 21747
all 21748
all 21749
imp 7967 1120
all 21751
imp 4534 631
all 21753
imp 21754 1693
imp 1693 21754
imp 21756 89
imp 21755 21757
imp 21758 89
imp 4549 21759
imp 21752 21760
imp 1131 21761
imp 4543 21762
all 21763
all 21764
all 21765
spec 1706 506 3855
spec 21766 127 21767
spec 21750 142 21768
spec 21731 5 21769
spec 21713 1 21770
= 2556 5
imp 21772 89
all 21773
imp 21774 89
imp 21775 89
imp 21776 4628
spec 693 506 3855
spec 21777 51 21778
mp 21684 21779 3855
mp 1857 21771 21780
mp 1858 21781 3855
imp 2775 21702
imp 10912 21715
all 21784
imp 7839 1121
imp 21786 89
imp 21787 89
all 21788
imp 21789 89
imp 1131 4401
imp 4395 21791
imp 21792 89
imp 21790 21793
imp 21794 89
imp 21795 89
imp 300 21796
imp 21797 89
imp 21798 89
imp 7825 21799
imp 21800 89
imp 21801 21733
all 21802
all 21803
spec 1764 506 3855
spec 21804 142 21805
spec 21785 5 21806
spec 21783 1 21807
mp 1914 21808 3855
mp 21700 21782 21809
imp 2775 2766
imp 10912 10903
all 21812
imp 21801 21792
all 21814
all 21815
spec 1769 506 3855
spec 21816 142 21817
spec 21813 5 21818
spec 21811 1 21819
mp 1914 21820 3855
mp 1857 21821 21780
mp 1858 21822 3855
mp 1903 21810 21823
mp 21695 3855 3855
intro 21825
intro 21826
mp 21698 21824 21827
intro 21828
dne 21829
imp 20343 21704
imp 3981 2546
all 21832
imp 10912 21833
all 21834
imp 7839 631
all 21836
imp 21801 21837
all 21838
all 21839
spec 1776 506 3855
spec 21840 142 21841
spec 21835 127 21842
spec 21831 17 21843
mp 1875 21844 3855
mp 21694 21830 21845
mp 1693 21692 21846
imp 1891 2444
all 21848
imp 21849 17570
imp 17570 21849
imp 21851 89
imp 21850 21852
imp 1846 1847
all 21854
imp 3531 2758
all 21856
imp 2632 2826
all 21858
imp 21859 18412
imp 18412 21859
imp 21861 89
imp 21860 21862
imp 21863 89
imp 2642 21864
imp 21857 21865
imp 2555 21866
imp 2542 21867
imp 11137 2546
all 21869
imp 21870 1693
imp 1693 21870
imp 21872 89
imp 21871 21873
imp 21874 89
imp 3996 21875
imp 21715 21876
imp 10901 21877
imp 3990 21878
all 21879
imp 6307 631
all 21881
imp 21882 13859
imp 13859 21882
imp 21884 89
imp 21883 21885
imp 21886 89
imp 4401 21887
imp 21733 21888
imp 1131 21889
imp 4395 21890
all 21891
all 21892
spec 21766 5 21767
spec 21893 142 21894
spec 21880 127 21895
spec 21868 17 21896
mp 1857 21897 21780
mp 1858 21898 3855
imp 20343 21857
spec 21785 127 21806
spec 21900 17 21901
mp 1875 21902 3855
mp 21855 21899 21903
imp 20343 2766
spec 21813 127 21818
spec 21905 17 21906
mp 1875 21907 3855
mp 1857 21908 21780
mp 1858 21909 3855
mp 1864 21904 21910
mp 21850 3855 3855
intro 21912
intro 21913
mp 21853 21911 21914
intro 21915
dne 21916
imp 2775 21859
spec 21835 5 21842
spec 21918 1 21919
mp 1914 21920 3855
mp 21849 21917 21921
mp 17570 21847 21922
mp 1915 3855 21923
intro 21924
imp 1891 1781
imp 21926 89
imp 21927 89
all 21928
imp 21929 89
imp 1787 1903
imp 1857 21931
imp 21932 89
imp 21930 21933
imp 21934 89
imp 21935 89
imp 1779 21936
imp 21937 89
imp 21938 89
imp 1876 21939
imp 21940 89
imp 1778 298
imp 2632 1781
imp 21943 89
imp 21944 89
all 21945
imp 21946 89
imp 1787 2642
imp 2542 21948
imp 21949 89
imp 21947 21950
imp 21951 89
imp 21952 89
imp 21942 21953
imp 21954 89
imp 21955 89
imp 2618 21956
imp 21957 89
imp 21958 298
imp 3981 1781
imp 21960 89
imp 21961 89
all 21962
imp 21963 89
imp 1787 3996
imp 3990 21965
imp 21966 89
imp 21964 21967
imp 21968 89
imp 21969 89
imp 1779 21970
imp 21971 89
imp 21972 89
imp 3950 21973
imp 21974 89
imp 21975 299
all 21976
spec 1801 506 3855
spec 21977 5 21978
spec 21959 1 21979
imp 206 298
= 1729 5
imp 21982 89
imp 2632 21983
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
imp 207 2606
imp 2542 21989
imp 21990 89
imp 21988 21991
imp 21992 89
imp 21993 89
imp 21981 21994
imp 21995 89
imp 21996 89
imp 2618 21997
imp 21998 89
subst 21999 142 0 3855 3855
mp 21941 21980 22000
subst 1163 5 0 22001 5317
imp 1778 1175
imp 17450 89
imp 1846 22004
imp 22005 89
imp 22006 89
all 22007
imp 22008 89
imp 1787 1864
imp 1857 22010
imp 22011 89
imp 22009 22012
imp 22013 89
imp 22014 89
imp 22003 22015
imp 22016 89
imp 22017 89
imp 1813 22018
imp 22019 89
imp 1778 1814
imp 3531 1781
imp 22022 89
imp 22023 89
all 22024
imp 22025 89
imp 22026 21950
imp 22027 89
imp 22028 89
imp 22021 22029
imp 22030 89
imp 22031 89
imp 3517 22032
imp 22033 89
imp 22034 1814
spec 21977 127 21978
spec 22035 17 22036
imp 206 1814
= 3261 5
imp 22039 89
imp 3531 22040
imp 22041 89
imp 22042 89
all 22043
imp 22044 89
imp 207 11899
imp 2542 22046
imp 22047 89
imp 22045 22048
imp 22049 89
imp 22050 89
imp 22038 22051
imp 22052 89
imp 22053 89
imp 3517 22054
imp 22055 89
subst 22056 142 0 3855 3855
mp 22020 22037 22057
subst 6292 0 5 22002 22058
mp 1915 3855 22059
intro 22060
mp 1858 21925 22061
intro 22062
dne 22063
mp 1915 3855 22064
intro 22065
imp 2775 2618
imp 10912 3950
all 22068
imp 21801 7825
all 22070
all 22071
spec 1806 506 3855
spec 22072 142 22073
spec 22069 5 22074
spec 22067 1 22075
mp 1914 22076 3855
mp 1812 22077 3855
subst 1163 5 0 22078 5317
imp 20343 3517
spec 22069 127 22074
spec 22080 17 22081
mp 1875 22082 3855
mp 1812 22083 3855
subst 6292 0 5 22079 22084
mp 1915 3855 22085
intro 22086
mp 21684 22066 22087
intro 22088
dne 22089
intro 22090
intro 22091
gen 22092
gen 22093
gen 22094
gen 22095
gen 22096
gen 22097
mp 1923 21683 22098
intro 22099
mp 1068 3855 3855
intro 22101
mp 1139 3855 3855
intro 22103
intro 22104
mp 1141 3855 22105
intro 22106
dne 22107
mp 1139 22102 22108
intro 22109
mp 1126 3855 3855
intro 22111
intro 22112
mp 1141 3855 22113
intro 22114
dne 22115
mp 1126 22110 22116
intro 22117
mp 1142 3855 3855
intro 22119
intro 22120
mp 1144 3855 22121
intro 22122
dne 22123
mp 1142 22118 22124
intro 22125
mp 300 3855 3855
intro 22127
intro 22128
mp 1144 3855 22129
intro 22130
dne 22131
mp 300 22126 22132
intro 22133
mp 1145 3855 3855
intro 22135
intro 22136
mp 1147 3855 22137
intro 22138
dne 22139
mp 1145 22134 22140
intro 22141
mp 1069 3855 3855
intro 22143
intro 22144
mp 1147 3855 22145
intro 22146
dne 22147
mp 1069 22142 22148
intro 22149
mp 1148 22150 3855
intro 22151
intro 22152
gen 22153
gen 22154
gen 22155
gen 22156
mp 1807 22100 22157
intro 22158
mp 1778 3855 5271
intro 22160
mp 1789 3855 3855
intro 22162
intro 22163
mp 1791 3855 22164
intro 22165
dne 22166
mp 1789 22161 22167
intro 22168
mp 1786 3855 3855
intro 22170
intro 22171
mp 1791 3855 22172
intro 22173
dne 22174
mp 1786 22169 22175
intro 22176
mp 1792 3855 3855
intro 22178
intro 22179
mp 1794 3855 22180
intro 22181
dne 22182
mp 1792 22177 22183
intro 22184
mp 1779 3855 3855
intro 22186
intro 22187
mp 1794 3855 22188
intro 22189
dne 22190
mp 1779 22185 22191
intro 22192
mp 1795 3855 3855
intro 22194
intro 22195
mp 1797 3855 22196
intro 22197
dne 22198
mp 1795 22193 22199
intro 22200
mp 1174 3855 3855
intro 22202
intro 22203
mp 1797 3855 22204
intro 22205
dne 22206
mp 1174 22201 22207
intro 22208
mp 1798 22209 3855
intro 22210
gen 22211
gen 22212
gen 22213
mp 1802 22159 22214
intro 22215
spec 629 5 3855
imp 1728 1730
imp 1875 22218
imp 3531 2595
imp 22220 89
imp 22221 89
all 22222
imp 22223 89
imp 22224 2609
imp 22225 89
imp 22226 89
imp 12208 22227
imp 22228 89
imp 22229 89
imp 3517 22230
imp 22231 89
imp 1846 1892
imp 22232 22233
all 22234
imp 2793 2758
imp 11445 22236
all 22237
all 22238
imp 4442 1731
imp 22240 89
imp 22241 89
all 22242
imp 22243 89
= 4396 17
imp 22245 89
all 22246
imp 22247 89
imp 22248 89
imp 1218 22249
imp 4395 22250
imp 22251 89
imp 22244 22252
imp 22253 89
imp 22254 89
imp 1714 22255
imp 22256 89
imp 22257 89
imp 4428 22258
imp 22259 89
imp 3981 1120
imp 22260 22261
all 22262
all 22263
all 22264
spec 1758 142 3855
spec 22265 127 22266
spec 22239 17 22267
spec 22235 5 22268
spec 22219 1 22269
mp 1752 22270 3855
mp 1119 22271 3855
mp 1120 22217 22272
intro 22273
intro 22274
gen 22275
intro 22276
gen 22277
gen 22278
gen 22279
gen 22280
mp 1777 22216 22281
intro 22282
mp 1130 3855 3855
mp 1131 22284 3855
intro 22285
mp 1139 22286 22108
intro 22287
mp 1126 22288 22116
intro 22289
mp 1142 22290 22124
intro 22291
mp 300 22292 22132
intro 22293
mp 1145 22294 22140
intro 22295
mp 1069 22296 22148
intro 22297
mp 1148 22298 3855
intro 22299
intro 22300
intro 22301
gen 22302
gen 22303
gen 22304
gen 22305
mp 1770 22283 22306
intro 22307
intro 22272
gen 22309
intro 22310
gen 22311
gen 22312
gen 22313
gen 22314
mp 1765 22308 22315
intro 22316
= 12160 142
imp 1717 1580
imp 22319 89
imp 22320 89
imp 357 22321
imp 22322 89
imp 22323 89
all 22324
imp 22325 89
imp 22326 89
all 22327
imp 22328 89
imp 1835 3911
imp 22330 89
imp 22331 89
imp 357 22332
imp 22333 89
imp 22334 89
all 22335
imp 22336 89
imp 22337 89
all 22338
imp 22339 89
imp 1846 119
imp 22340 22341
imp 3520 16419
imp 22343 89
imp 22344 89
imp 357 22345
imp 22346 89
imp 22347 89
all 22348
imp 22349 89
imp 22350 89
all 22351
imp 22352 89
imp 3531 119
imp 22353 22354
all 22355
imp 3970 1489
imp 22357 89
imp 22358 89
imp 357 22359
imp 22360 89
imp 22361 89
all 22362
imp 22363 89
imp 22364 89
all 22365
imp 22366 89
imp 3981 119
imp 22367 22368
all 22369
all 22370
spec 1505 506 3855
spec 22371 127 22372
spec 22356 1 22373
spec 22342 5 22374
mp 1728 22375 3855
mp 22329 22376 3855
subst 1847 1 5 22377 3855
intro 22378
mp 1730 3855 3855
intro 22380
intro 22381
mp 1732 3855 22382
intro 22383
dne 22384
mp 1730 22379 22385
intro 22386
mp 1728 3855 3855
intro 22388
intro 22389
mp 1732 3855 22390
intro 22391
dne 22392
mp 1728 22387 22393
intro 22394
mp 1733 22395 3855
mp 22318 3855 22396
intro 22397
gen 22398
mp 1735 3855 22399
intro 22400
dne 22401
intro 22402
mp 1743 3855 3855
intro 22404
intro 22405
mp 1745 3855 22406
intro 22407
dne 22408
mp 1743 22403 22409
intro 22410
mp 1736 3855 3855
intro 22412
intro 22413
mp 1745 3855 22414
intro 22415
dne 22416
mp 1736 22411 22417
intro 22418
mp 1746 3855 3855
intro 22420
intro 22421
mp 1748 3855 22422
intro 22423
dne 22424
mp 1746 22419 22425
intro 22426
mp 1714 3855 3855
intro 22428
intro 22429
mp 1748 3855 22430
intro 22431
dne 22432
mp 1714 22427 22433
intro 22434
mp 1749 3855 3855
intro 22436
intro 22437
mp 1751 3855 22438
intro 22439
dne 22440
mp 1749 22435 22441
intro 22442
mp 1713 3855 3855
intro 22444
intro 22445
mp 1751 3855 22446
intro 22447
dne 22448
mp 1713 22443 22449
intro 22450
mp 1752 22451 3855
intro 22452
intro 22453
gen 22454
gen 22455
gen 22456
gen 22457
gen 22458
mp 1759 22317 22459
intro 22460
imp 1644 89
all 22462
imp 817 1832
all 22464
all 22465
imp 22466 895
imp 22467 89
imp 22468 89
imp 357 22469
imp 22470 89
imp 22471 89
all 22472
imp 22473 89
imp 22474 89
all 22475
imp 22476 89
imp 22477 89
all 22478
imp 22479 89
spec 1384 142 3855
spec 22480 5 22481
imp 2921 89
all 22483
imp 817 2579
all 22485
all 22486
imp 22487 895
imp 22488 89
imp 22489 89
imp 357 22490
imp 22491 89
imp 22492 89
all 22493
imp 22494 89
imp 22495 89
all 22496
imp 22497 89
imp 22498 89
all 22499
imp 22500 89
spec 1384 506 3855
spec 22501 142 22502
= 19253 506
imp 22504 89
all 22505
imp 22506 89
= 19253 2464
imp 22508 89
all 22509
imp 22510 89
* 19418 1
= 22512 163
imp 22513 89
all 22514
imp 22515 89
imp 22516 3995
imp 1131 22517
* 161 1
= 22519 2273
imp 22520 89
all 22521
imp 22522 89
imp 22523 1389
imp 1218 22524
all 22525
spec 1608 5 3855
spec 22526 646 22527
spec 22518 17 22528
subst 17449 12160 142 3855 17454
subst 7468 12160 0 17452 22530
mp 1814 3855 22531
intro 22532
mp 1313 22529 22533
= 22512 5
imp 22535 89
all 22536
imp 22537 89
subst 22538 142 12160 22530 3855
mp 22511 22534 22539
mp 14030 3855 22540
intro 22541
= 19253 5
imp 22543 89
all 22544
imp 22545 89
= 22512 17
imp 22547 89
all 22548
imp 22549 89
imp 1389 22538
imp 22550 22551
* 19587 1
= 22553 17
imp 22554 89
all 22555
imp 22556 89
= 22553 5
imp 22558 89
all 22559
imp 22560 89
imp 1389 22561
imp 22557 22562
all 22563
spec 1393 1395 3855
spec 22564 1 22565
spec 22552 142 22566
imp 7184 1832
all 22568
all 22569
s 19587
+ 22571 1
= 22572 7190
imp 22573 89
all 22574
imp 22575 89
+ 7195 19587
= 17 22577
imp 22578 89
all 22579
imp 22580 89
imp 22581 89
imp 22576 22582
imp 22583 89
imp 22584 89
imp 22570 22585
imp 22586 89
imp 22587 89
imp 357 22588
imp 22589 89
imp 22590 89
all 22591
imp 22592 89
imp 22593 89
all 22594
imp 22595 89
= 696 646
imp 22597 89
all 22598
imp 22599 89
imp 20697 2579
all 22601
all 22602
* 506 1614
s 22604
+ 22605 1
= 22606 20703
imp 22607 89
all 22608
imp 22609 89
+ 20708 22604
= 17 22611
imp 22612 89
all 22613
imp 22614 89
imp 22615 89
imp 22610 22616
imp 22617 89
imp 22618 89
imp 22603 22619
imp 22620 89
imp 22621 89
imp 357 22622
imp 22623 89
imp 22624 89
all 22625
imp 22626 89
imp 22627 89
all 22628
imp 22629 89
imp 14199 22538
imp 22630 22631
imp 12957 22632
= 6121 824
imp 22634 89
all 22635
imp 22636 89
imp 2957 3967
all 22638
all 22639
= 696 2963
imp 22641 89
all 22642
imp 22643 89
+ 2968 142
= 17 22645
imp 22646 89
all 22647
imp 22648 89
imp 22649 89
imp 22644 22650
imp 22651 89
imp 22652 89
imp 22640 22653
imp 22654 89
imp 22655 89
imp 357 22656
imp 22657 89
imp 22658 89
all 22659
imp 22660 89
imp 22661 89
all 22662
imp 22663 89
imp 4668 3967
all 22665
all 22666
imp 22667 4687
imp 22668 89
imp 22669 89
imp 357 22670
imp 22671 89
imp 22672 89
all 22673
imp 22674 89
imp 22675 89
all 22676
imp 22677 89
imp 22678 1389
imp 22664 22679
imp 22637 22680
all 22681
imp 7705 4356
all 22683
all 22684
= 696 7711
imp 22686 89
all 22687
imp 22688 89
+ 7716 142
= 17 22690
imp 22691 89
all 22692
imp 22693 89
imp 22694 89
imp 22689 22695
imp 22696 89
imp 22697 89
imp 22685 22698
imp 22699 89
imp 22700 89
imp 357 22701
imp 22702 89
imp 22703 89
all 22704
imp 22705 89
imp 22706 89
all 22707
imp 22708 89
imp 7839 1389
imp 22709 22710
imp 6139 22711
all 22712
all 22713
imp 4579 1580
imp 22715 89
imp 22716 89
imp 357 22717
imp 22718 89
imp 22719 89
all 22720
imp 22721 89
imp 22722 89
all 22723
imp 22724 89
imp 7967 1389
imp 22725 22726
imp 147 22727
all 22728
all 22729
all 22730
spec 1598 646 3855
spec 22731 261 22732
spec 22714 506 22733
spec 22682 1395 22734
spec 22633 1 22735
= 1808 142
imp 22737 89
all 22738
imp 22739 89
imp 22740 89
spec 21777 127 21778
mp 22741 22742 3855
mp 22600 22736 22743
imp 3660 1580
imp 22745 89
imp 22746 89
imp 357 22747
imp 22748 89
imp 22749 89
all 22750
imp 22751 89
imp 22752 89
all 22753
imp 22754 89
* 127 1614
s 22756
+ 22757 1
= 22758 20703
imp 22759 89
all 22760
imp 22761 89
+ 20708 22756
= 17 22763
imp 22764 89
all 22765
imp 22766 89
imp 22767 89
imp 22762 22768
imp 22769 89
imp 22770 89
imp 22603 22771
imp 22772 89
imp 22773 89
imp 357 22774
imp 22775 89
imp 22776 89
all 22777
imp 22778 89
imp 22779 89
all 22780
imp 22781 89
imp 2593 22782
imp 911 3967
all 22784
all 22785
* 127 1816
s 22787
+ 22788 1
= 22789 920
imp 22790 89
all 22791
imp 22792 89
+ 925 22787
= 17 22794
imp 22795 89
all 22796
imp 22797 89
imp 22798 89
imp 22793 22799
imp 22800 89
imp 22801 89
imp 22786 22802
imp 22803 89
imp 22804 89
imp 357 22805
imp 22806 89
imp 22807 89
all 22808
imp 22809 89
imp 22810 89
all 22811
imp 22812 89
imp 11509 22813
all 22814
spec 1063 646 3855
spec 22815 127 22816
spec 22783 5 22817
mp 22755 22818 3855
mp 22596 22744 22819
mp 2921 22820 3855
mp 22546 22567 22821
imp 14199 2444
spec 22823 1 3855
mp 2921 22824 3855
mp 510 22822 22825
mp 22507 22542 22826
intro 22827
imp 2593 1847
spec 22829 5 3855
mp 22755 22830 3855
mp 22318 22828 22831
mp 89 3855 22832
intro 22833
gen 22834
mp 22484 22503 22835
intro 22836
dne 22837
mp 89 3855 22838
intro 22839
gen 22840
mp 22463 22482 22841
intro 22842
dne 22843
intro 22844
dne 22845
intro 22846
mp 1694 3855 22847
imp 3671 89
all 22849
spec 22501 17 22502
imp 1389 1136
imp 19881 22852
all 22853
spec 1393 5 3855
spec 22854 1 22855
spec 1391 142 22856
imp 2910 16419
imp 22858 89
imp 22859 89
imp 357 22860
imp 22861 89
imp 22862 89
all 22863
imp 22864 89
imp 22865 89
all 22866
imp 22867 89
= 2556 506
imp 22869 89
all 22870
imp 22871 89
imp 14188 20505
imp 22873 89
imp 22874 89
imp 357 22875
imp 22876 89
imp 22877 89
all 22878
imp 22879 89
imp 22880 89
all 22881
imp 22882 89
imp 2593 1222
imp 22883 22884
imp 22872 22885
= 3945 646
imp 22887 89
all 22888
imp 22889 89
imp 22667 20531
imp 22891 89
imp 22892 89
imp 357 22893
imp 22894 89
imp 22895 89
all 22896
imp 22897 89
imp 22898 89
all 22899
imp 22900 89
imp 4290 1389
imp 22901 22902
imp 22890 22903
all 22904
= 4329 127
imp 22906 89
all 22907
imp 22908 89
imp 7650 4356
all 22910
all 22911
= 696 7656
imp 22913 89
all 22914
imp 22915 89
+ 7661 142
= 17 22917
imp 22918 89
all 22919
imp 22920 89
imp 22921 89
imp 22916 22922
imp 22923 89
imp 22924 89
imp 22912 22925
imp 22926 89
imp 22927 89
imp 357 22928
imp 22929 89
imp 22930 89
all 22931
imp 22932 89
imp 22933 89
all 22934
imp 22935 89
imp 22936 22710
imp 22909 22937
all 22938
all 22939
spec 22731 506 22732
spec 22940 127 22941
spec 22905 5 22942
spec 22886 1 22943
mp 22740 22944 3855
mp 22868 22945 3855
mp 3671 22946 3855
mp 1389 22857 22947
spec 508 17 3855
spec 22829 1 3855
mp 3671 22950 3855
mp 1730 22949 22951
intro 22952
mp 510 22948 22953
mp 18728 3855 22954
intro 22955
gen 22956
mp 22850 22851 22957
intro 22958
dne 22959
intro 22960
gen 22961
intro 22962
mp 1695 22848 22963
intro 22964
intro 22965
intro 22966
intro 22967
intro 22968
gen 22969
gen 22970
gen 22971
gen 22972
gen 22973
mp 1707 22461 22974
intro 22975
spec 422 1 3855
= 142 208
imp 22978 89
all 22979
spec 213 127 3855
mp 1218 22981 3855
= 163 17
* 163 208
= 22984 235
* 161 208
* 127 208
= 22986 22987
= 161 127
imp 22988 22989
* 1529 208
= 22991 236
= 1529 5
imp 22992 22993
all 22994
spec 244 163 3855
spec 22995 17 22996
spec 22990 1 22997
= 22519 420
* 161 506
= 23000 1
* 2657 17
= 23002 1
= 1647 12451
spec 66 142 3855
spec 23004 17 23005
subst 23003 161 2459 23006 3855
= 1 23002
* 17280 17
= 23009 1
* 142 2454
= 23011 1
* 12170 142
spec 16595 142 16596
= 23000 12451
spec 12677 5 12678
refl 17505
law 23017
subst 23015 163 12170 23016 23018
= 1 23000
* 142 70
= 22519 23021
spec 16582 5 16583
spec 23022 142 23023
subst 23020 17505 17496 23024 23018
subst 23012 17505 23013 23019 23025
subst 23012 23013 16534 23014 23026
* 142 5974
= 23028 1132
spec 23004 5 23005
refl 17519
law 23031
subst 23029 2273 12164 23030 23032
* 17280 1
* 142 1647
= 23034 23035
spec 16582 142 16583
spec 23036 5 23037
subst 23010 17519 17496 23033 23038
subst 23010 17496 16534 23027 23039
= 23002 1729
spec 23004 127 23005
refl 17479
law 23043
subst 23041 2336 11082 23042 23044
subst 23003 17493 16534 23040 23045
subst 23008 17479 16534 23046 23044
subst 23001 23013 16534 23014 23019
subst 23001 16534 17479 23047 23048
subst 23001 17479 2459 23007 23049
subst 22999 142 208 3855 23050
mp 22985 22998 23051
mp 22983 3855 23052
intro 23053
gen 23054
mp 22980 22982 23055
intro 23056
dne 23057
mp 1386 22977 23058
intro 23059
mp 424 3855 23060
intro 23061
gen 23062
mp 1603 3855 23063
intro 23064
dne 23065
intro 23066
intro 23067
gen 23068
gen 23069
gen 23070
mp 1609 22976 23071
intro 23072
spec 22501 1 22502
= 3330 1662
imp 23075 89
all 23076
imp 23077 89
+ 1667 506
= 17 23079
imp 23080 89
all 23081
imp 23082 89
imp 23083 89
imp 23078 23084
imp 23085 89
imp 23086 89
imp 1835 23087
imp 23088 89
imp 23089 89
imp 357 23090
imp 23091 89
imp 23092 89
all 23093
imp 23094 89
imp 23095 89
all 23096
imp 23097 89
= 16380 1662
imp 23099 89
all 23100
imp 23101 89
+ 1667 16378
= 17 23103
imp 23104 89
all 23105
imp 23106 89
imp 23107 89
imp 23102 23108
imp 23109 89
imp 23110 89
imp 1835 23111
imp 23112 89
imp 23113 89
imp 357 23114
imp 23115 89
imp 23116 89
all 23117
imp 23118 89
imp 23119 89
all 23120
imp 23121 89
* 653 142
s 23123
+ 23124 1
= 23125 2873
imp 23126 89
all 23127
imp 23128 89
+ 2878 23123
= 17 23130
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
imp 23129 23135
imp 23136 89
imp 23137 89
imp 3520 23138
imp 23139 89
imp 23140 89
imp 357 23141
imp 23142 89
imp 23143 89
all 23144
imp 23145 89
imp 23146 89
all 23147
imp 23148 89
imp 3531 19836
imp 23149 23150
imp 12231 14632
imp 23152 89
imp 23153 89
imp 357 23154
imp 23155 89
imp 23156 89
all 23157
imp 23158 89
imp 23159 89
all 23160
imp 23161 89
imp 12242 119
imp 23162 23163
all 23164
imp 7828 1489
imp 23166 89
imp 23167 89
imp 357 23168
imp 23169 89
imp 23170 89
all 23171
imp 23172 89
imp 23173 89
all 23174
imp 23175 89
imp 7839 119
imp 23176 23177
all 23178
all 23179
spec 1505 646 3855
spec 23180 142 23181
spec 23165 420 23182
spec 23151 17 23183
imp 645 2579
all 23185
all 23186
= 23125 20977
imp 23188 89
all 23189
imp 23190 89
* 1 20977
+ 23192 23123
= 17 23193
imp 23194 89
all 23195
imp 23196 89
imp 23197 89
imp 23191 23198
imp 23199 89
imp 23200 89
imp 23187 23201
imp 23202 89
imp 23203 89
imp 357 23204
imp 23205 89
imp 23206 89
all 23207
imp 23208 89
imp 23209 89
all 23210
imp 23211 89
+ 1816 653
= 184 23213
imp 23214 89
all 23215
imp 23216 89
imp 23217 2579
all 23218
all 23219
s 5099
+ 23221 1
+ 857 506
s 23223
* 23224 5
s 23225
= 23222 23226
imp 23227 89
all 23228
imp 23229 89
* 1 23226
+ 23231 5099
= 17 23232
imp 23233 89
all 23234
imp 23235 89
imp 23236 89
imp 23230 23237
imp 23238 89
imp 23239 89
imp 23220 23240
imp 23241 89
imp 23242 89
imp 357 23243
imp 23244 89
imp 23245 89
all 23246
imp 23247 89
imp 23248 89
all 23249
imp 23250 89
imp 2793 23251
imp 12096 3967
all 23253
all 23254
s 18256
+ 23256 1
= 23257 12103
imp 23258 89
all 23259
imp 23260 89
+ 12108 18256
= 17 23262
imp 23263 89
all 23264
imp 23265 89
imp 23266 89
imp 23261 23267
imp 23268 89
imp 23269 89
imp 23255 23270
imp 23271 89
imp 23272 89
imp 357 23273
imp 23274 89
imp 23275 89
all 23276
imp 23277 89
imp 23278 89
all 23279
imp 23280 89
imp 11509 23281
all 23282
= 6121 2873
imp 23284 89
all 23285
imp 23286 89
+ 2878 646
= 17 23288
imp 23289 89
all 23290
imp 23291 89
imp 23292 89
imp 23287 23293
imp 23294 89
imp 23295 89
imp 2910 23296
imp 23297 89
imp 23298 89
imp 357 23299
imp 23300 89
imp 23301 89
all 23302
imp 23303 89
imp 23304 89
all 23305
imp 23306 89
imp 16435 4356
all 23308
all 23309
imp 23310 16456
imp 23311 89
imp 23312 89
imp 357 23313
imp 23314 89
imp 23315 89
all 23316
imp 23317 89
imp 23318 89
all 23319
imp 23320 89
imp 11589 23321
all 23322
all 23323
imp 14199 23324
spec 12151 506 12152
spec 23325 127 23326
mp 23307 23327 3855
spec 23283 5 23328
spec 23252 1 23329
mp 22477 23330 3855
subst 23212 613 142 3855 23331
mp 23122 23184 23332
mp 23098 23333 3855
= 420 420
= 1132 2273
imp 23336 89
spec 23337 1 3855
mp 23335 23338 17406
intro 23339
subst 1651 420 17 23334 23340
mp 2299 3855 23341
intro 23342
gen 23343
mp 22479 23074 23344
intro 23345
dne 23346
mp 424 3855 23347
intro 23348
gen 23349
mp 146 3855 23350
intro 23351
dne 23352
intro 23353
intro 23354
intro 23355
gen 23356
gen 23357
gen 23358
gen 23359
gen 23360
mp 1599 23073 23361
intro 23362
+ 824 907
= 184 23364
imp 23365 89
all 23366
imp 23367 89
imp 23368 1089
all 23369
all 23370
+ 646 695
s 23372
* 23373 5
s 23374
= 1531 23375
imp 23376 89
all 23377
imp 23378 89
* 1 23375
+ 23380 1529
= 17 23381
imp 23382 89
all 23383
imp 23384 89
imp 23385 89
imp 23379 23386
imp 23387 89
imp 23388 89
imp 23371 23389
imp 23390 89
imp 23391 89
imp 357 23392
imp 23393 89
imp 23394 89
all 23395
imp 23396 89
imp 23397 89
all 23398
imp 23399 89
imp 12450 23400
all 23401
imp 1562 23402
all 23403
imp 14127 1426
imp 23405 89
imp 23406 89
imp 357 23407
imp 23408 89
imp 23409 89
all 23410
imp 23411 89
imp 23412 89
all 23413
imp 23414 89
= 184 10482
imp 23416 89
all 23417
imp 23418 89
imp 23419 1192
all 23420
all 23421
* 8347 5
s 23423
= 12027 23424
imp 23425 89
all 23426
imp 23427 89
* 1 23424
+ 23429 2336
= 17 23430
imp 23431 89
all 23432
imp 23433 89
imp 23434 89
imp 23428 23435
imp 23436 89
imp 23437 89
imp 23422 23438
imp 23439 89
imp 23440 89
imp 357 23441
imp 23442 89
imp 23443 89
all 23444
imp 23445 89
imp 23446 89
all 23447
imp 23448 89
imp 23415 23449
all 23450
ind 1562
+ 824 0
= 184 23453
imp 23454 89
all 23455
imp 23456 89
imp 23457 1089
all 23458
all 23459
* 8349 5
s 23461
= 799 23462
imp 23463 89
all 23464
imp 23465 89
* 1 23462
+ 23467 127
= 17 23468
imp 23469 89
all 23470
imp 23471 89
imp 23472 89
imp 23466 23473
imp 23474 89
imp 23475 89
imp 23460 23476
imp 23477 89
imp 23478 89
imp 357 23479
imp 23480 89
imp 23481 89
all 23482
imp 23483 89
imp 23484 89
all 23485
imp 23486 89
= 1 69
imp 13969 1161
spec 1439 127 3855
spec 23489 1 23490
mp 23415 23491 3855
subst 3608 1 51 23492 5574
spec 53 5 3855
subst 17607 51 1 23493 23494
refl 59
law 23496
subst 23488 59 5 23495 23497
imp 645 1089
all 23499
all 23500
= 3330 20977
imp 23502 89
all 23503
imp 23504 89
+ 23192 506
= 17 23506
imp 23507 89
all 23508
imp 23509 89
imp 23510 89
imp 23505 23511
imp 23512 89
imp 23513 89
imp 23501 23514
imp 23515 89
imp 23516 89
imp 357 23517
imp 23518 89
imp 23519 89
all 23520
imp 23521 89
imp 23522 89
all 23523
imp 23524 89
= 1 10507
refl 5168
law 23527
subst 23526 5168 17 10511 23528
subst 23525 17 5168 23529 3855
subst 23487 5 59 23498 23530
intro 23531
gen 23532
mp 23451 23452 23533
imp 12397 1630
all 23535
all 23536
imp 23537 12417
imp 23538 89
imp 23539 89
imp 357 23540
imp 23541 89
imp 23542 89
all 23543
imp 23544 89
imp 23545 89
all 23546
imp 23547 89
= 5 11446
imp 23549 89
imp 3671 23550
imp 23551 89
imp 23552 89
all 23553
imp 23554 89
imp 23548 23555
imp 911 1832
all 23557
all 23558
imp 23559 1453
imp 23560 89
imp 23561 89
imp 357 23562
imp 23563 89
imp 23564 89
all 23565
imp 23566 89
imp 23567 89
all 23568
imp 23569 89
= 5 10325
imp 23571 89
imp 2793 23572
imp 23573 89
imp 23574 89
all 23575
imp 23576 89
imp 23570 23577
all 23578
spec 1475 142 3855
spec 23579 5 23580
spec 23556 1 23581
mp 12450 23582 3855
+ 857 1660
= 184 23584
imp 23585 89
all 23586
imp 23587 89
imp 23588 1630
all 23589
all 23590
s 6987
+ 23592 1
+ 653 697
s 23594
* 23595 5
s 23596
= 23593 23597
imp 23598 89
all 23599
imp 23600 89
* 1 23597
+ 23602 6987
= 17 23603
imp 23604 89
all 23605
imp 23606 89
imp 23607 89
imp 23601 23608
imp 23609 89
imp 23610 89
imp 23591 23611
imp 23612 89
imp 23613 89
imp 357 23614
imp 23615 89
imp 23616 89
all 23617
imp 23618 89
imp 23619 89
all 23620
imp 23621 89
+ 1614 2871
= 184 23623
imp 23624 89
all 23625
imp 23626 89
imp 23627 1832
all 23628
all 23629
s 23364
* 23631 5
s 23632
= 799 23633
imp 23634 89
all 23635
imp 23636 89
* 1 23633
+ 23638 127
= 17 23639
imp 23640 89
all 23641
imp 23642 89
imp 23643 89
imp 23637 23644
imp 23645 89
imp 23646 89
imp 23630 23647
imp 23648 89
imp 23649 89
imp 357 23650
imp 23651 89
imp 23652 89
all 23653
imp 23654 89
imp 23655 89
all 23656
imp 23657 89
* 420 506
* 2273 646
= 23660 1
* 127 12451
* 142 1395
= 23663 1132
subst 1163 5 12451 3855 5317
refl 23662
law 23666
subst 23664 12451 5 23665 23667
* 1 1034
= 1 23663
= 23663 1
* 1465 506
spec 16565 506 16566
= 23660 11446
refl 23659
law 23675
subst 23674 420 1465 16571 23676
= 1 23660
spec 16578 506 16584
subst 23678 23659 23662 23679 23676
subst 23671 23659 23672 23677 23680
subst 23671 23672 23669 23673 23681
subst 23670 23662 23669 23682 23667
subst 23661 23672 23669 23673 23677
subst 23661 23669 23662 23683 23684
subst 23661 23662 163 23668 23685
imp 645 1832
all 23687
all 23688
* 23123 857
s 23690
+ 23691 1
= 23692 20977
imp 23693 89
all 23694
imp 23695 89
+ 23192 23690
= 17 23697
imp 23698 89
all 23699
imp 23700 89
imp 23701 89
imp 23696 23702
imp 23703 89
imp 23704 89
imp 23689 23705
imp 23706 89
imp 23707 89
imp 357 23708
imp 23709 89
imp 23710 89
all 23711
imp 23712 89
imp 23713 89
all 23714
imp 23715 89
+ 142 183
= 6061 1
+ 51 6290
+ 506 261
= 1 23720
= 23720 1
+ 142 10342
+ 506 9792
= 23724 1
+ 51 148
+ 51 6060
= 23727 249
refl 23726
law 23729
subst 23728 148 6290 14180 23730
spec 9804 17 9810
subst 23725 23726 23719 23731 23732
= 23720 1708
refl 23717
law 23735
subst 23734 183 10342 10521 23736
subst 23722 23723 23719 23733 23737
subst 23721 23717 23719 23738 23736
+ 6290 51
+ 127 506
+ 23741 51
= 23742 1
+ 17 9754
spec 10537 142 10543
+ 17 9744
+ 127 8339
= 23747 128
refl 23746
law 23749
subst 23748 9744 9754 9770 23750
+ 23741 1
+ 127 1708
= 23752 23753
spec 10591 142 10592
spec 23754 51 23755
subst 23743 23746 23744 23751 23756
subst 23743 23744 23719 23745 23757
s 6290
= 1 23742
+ 6290 0
s 23761
+ 23741 0
s 23763
= 23764 208
add0 6290
law 23766
refl 23762
law 23768
subst 23765 23761 6290 23767 23769
addS 6290 0
law 23771
subst 23743 23762 23759 23770 23772
refl 23740
law 23774
subst 23760 23740 23759 23773 23775
= 6061 208
refl 3739
law 23778
subst 23777 148 6290 14180 23779
subst 23718 23759 23740 23776 23780
subst 23718 23740 23719 23758 23781
subst 23718 23719 23717 23739 23782
imp 3268 1630
all 23784
all 23785
= 16380 3275
imp 23787 89
all 23788
imp 23789 89
+ 3280 16378
= 17 23791
imp 23792 89
all 23793
imp 23794 89
imp 23795 89
imp 23790 23796
imp 23797 89
imp 23798 89
imp 23786 23799
imp 23800 89
imp 23801 89
imp 357 23802
imp 23803 89
imp 23804 89
all 23805
imp 23806 89
imp 23807 89
all 23808
imp 23809 89
imp 11855 1832
all 23811
all 23812
imp 23813 11875
imp 23814 89
imp 23815 89
imp 357 23816
imp 23817 89
imp 23818 89
all 23819
imp 23820 89
imp 23821 89
all 23822
imp 23823 89
s 11851
= 184 23825
imp 23826 89
all 23827
imp 23828 89
imp 23829 1832
all 23830
all 23831
s 19549
+ 23833 1
s 11859
* 23835 5
s 23836
= 23834 23837
imp 23838 89
all 23839
imp 23840 89
* 1 23837
+ 23842 19549
= 17 23843
imp 23844 89
all 23845
imp 23846 89
imp 23847 89
imp 23841 23848
imp 23849 89
imp 23850 89
imp 23832 23851
imp 23852 89
imp 23853 89
imp 357 23854
imp 23855 89
imp 23856 89
all 23857
imp 23858 89
imp 23859 89
all 23860
imp 23861 89
imp 23824 23862
imp 911 2579
all 23864
all 23865
= 22758 920
imp 23867 89
all 23868
imp 23869 89
+ 925 22756
= 17 23871
imp 23872 89
all 23873
imp 23874 89
imp 23875 89
imp 23870 23876
imp 23877 89
imp 23878 89
imp 23866 23879
imp 23880 89
imp 23881 89
imp 357 23882
imp 23883 89
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
all 23888
imp 23889 89
imp 22498 23890
all 23891
spec 1063 506 3855
spec 23892 148 23893
spec 23863 420 23894
= 23222 11861
imp 23896 89
all 23897
imp 23898 89
+ 11866 5099
= 17 23900
imp 23901 89
all 23902
imp 23903 89
imp 23904 89
imp 23899 23905
imp 23906 89
imp 23907 89
imp 23813 23908
imp 23909 89
imp 23910 89
imp 357 23911
imp 23912 89
imp 23913 89
all 23914
imp 23915 89
imp 23916 89
all 23917
imp 23918 89
imp 3671 23919
spec 23920 1 3855
mp 1644 23921 3855
mp 23810 23895 23922
subst 23716 3739 23717 23783 23923
subst 23658 23659 163 23686 23924
intro 23925
mp 12452 3855 3855
intro 23927
intro 23928
mp 12454 3855 23929
intro 23930
dne 23931
mp 12452 23926 23932
intro 23933
mp 1644 3855 3855
intro 23935
intro 23936
mp 12454 3855 23937
intro 23938
dne 23939
mp 1644 23934 23940
intro 23941
mp 12455 23942 3855
mp 23622 3855 23943
intro 23944
gen 23945
mp 12457 23583 23946
intro 23947
dne 23948
intro 23949
gen 23950
intro 23951
gen 23952
mp 23404 23534 23953
intro 23954
gen 23955
gen 23956
gen 23957
mp 1567 23363 23958
intro 23959
imp 12400 20619
imp 23961 89
imp 23962 89
imp 357 23963
imp 23964 89
imp 23965 89
all 23966
imp 23967 89
imp 23968 89
all 23969
imp 23970 89
imp 12428 119
imp 23971 23972
all 23973
all 23974
imp 1504 23975
all 23976
imp 12372 5695
imp 23978 89
imp 23979 89
imp 357 23980
imp 23981 89
imp 23982 89
all 23983
imp 23984 89
imp 23985 89
all 23986
imp 23987 89
imp 12383 119
imp 23988 23989
all 23990
all 23991
ind 1504
imp 23415 1161
spec 1439 17 3855
spec 23994 1 23995
mp 12383 23996 3855
subst 3608 1 51 23997 5574
spec 23994 5 23995
mp 23988 23999 3855
subst 2351 51 1 23998 24000
intro 24001
intro 24002
gen 24003
gen 24004
mp 23992 23993 24005
= 17 3261
imp 24007 89
imp 1305 24008
imp 24009 89
imp 24010 89
all 24011
imp 7184 1089
all 24013
all 24014
imp 24015 7204
imp 24016 89
imp 24017 89
imp 357 24018
imp 24019 89
imp 24020 89
all 24021
imp 24022 89
imp 24023 89
all 24024
imp 24025 89
imp 1687 12453
imp 24027 89
imp 24028 89
all 24029
imp 24030 89
imp 24026 24031
imp 911 1630
all 24033
all 24034
imp 24035 1453
imp 24036 89
imp 24037 89
imp 357 24038
imp 24039 89
imp 24040 89
all 24041
imp 24042 89
imp 24043 89
all 24044
imp 24045 89
imp 1891 23550
imp 24047 89
imp 24048 89
all 24049
imp 24050 89
imp 24046 24051
all 24052
spec 1475 127 3855
spec 24053 17 24054
spec 24032 5 24055
mp 23971 24056 3855
= 17 12451
imp 24058 89
imp 1687 24059
imp 24060 89
imp 24061 89
all 24062
imp 24015 20682
imp 24064 89
imp 24065 89
imp 357 24066
imp 24067 89
imp 24068 89
all 24069
imp 24070 89
imp 24071 89
all 24072
imp 24073 89
imp 20697 1630
all 24075
all 24076
imp 24077 20717
imp 24078 89
imp 24079 89
imp 357 24080
imp 24081 89
imp 24082 89
all 24083
imp 24084 89
imp 24085 89
all 24086
imp 24087 89
imp 2921 23550
imp 24089 89
imp 24090 89
all 24091
imp 24092 89
imp 24088 24093
spec 23579 127 23580
spec 24094 5 24095
mp 24074 24096 3855
= 10334 1
mp 24058 3855 3855
intro 24099
intro 24100
mp 24060 3855 24101
intro 24102
dne 24103
subst 1283 17 12451 24104 4031
= 10334 11446
imp 1659 3911
imp 24107 89
imp 24108 89
imp 357 24109
imp 24110 89
imp 24111 89
all 24112
imp 24113 89
imp 24114 89
all 24115
imp 24116 89
imp 2910 20763
imp 24118 89
imp 24119 89
imp 357 24120
imp 24121 89
imp 24122 89
all 24123
imp 24124 89
imp 24125 89
all 24126
imp 24127 89
imp 2921 2351
imp 24128 24129
imp 14188 14632
imp 24131 89
imp 24132 89
imp 357 24133
imp 24134 89
imp 24135 89
all 24136
imp 24137 89
imp 24138 89
all 24139
imp 24140 89
imp 14199 119
imp 24141 24142
all 24143
spec 24144 5 3855
spec 24130 1 24145
= 127 953
imp 24147 89
imp 24117 24148
mp 24117 3855 3855
intro 24150
intro 24151
mp 24149 3855 24152
intro 24153
dne 24154
mp 24117 24146 24155
mp 1687 3855 3855
intro 24157
intro 24158
mp 24060 3855 24159
intro 24160
dne 24161
mp 1687 24156 24162
subst 24106 5 1 24163 11987
subst 24098 12451 17 24105 24164
mp 24147 3855 3855
intro 24166
intro 24167
mp 24149 3855 24168
intro 24169
dne 24170
subst 6292 953 17 24165 24171
mp 12855 3855 24172
intro 24173
gen 24174
mp 24063 24097 24175
intro 24176
dne 24177
mp 37 3855 24178
intro 24179
gen 24180
mp 24012 24057 24181
intro 24182
dne 24183
intro 24184
intro 24185
gen 24186
gen 24187
intro 24188
gen 24189
mp 23977 24006 24190
gen 24191
mp 1506 23960 24192
intro 24193
imp 24012 89
= 127 12451
imp 24196 89
imp 1687 24197
imp 24198 89
imp 24199 89
all 24200
imp 24201 89
= 142 11446
imp 24203 89
imp 2921 24204
imp 24205 89
imp 24206 89
all 24207
imp 24208 89
spec 24207 1 3855
= 646 1081
imp 24211 89
all 24212
imp 24213 89
imp 24214 89
imp 1080 24215
imp 24216 89
imp 20887 24217
imp 1252 24218
all 24219
all 24220
imp 24221 20911
imp 24222 89
imp 24223 89
imp 20880 24224
imp 24225 89
imp 24226 89
all 24227
imp 24228 89
spec 1685 17 3855
= 1179 20935
imp 24231 89
all 24232
imp 24233 89
+ 20940 1177
= 506 24235
imp 24236 89
all 24237
imp 24238 89
imp 24239 89
imp 24234 24240
imp 24241 89
imp 881 24242
imp 1073 24243
all 24244
all 24245
imp 24246 20850
imp 24247 89
imp 24248 89
imp 20933 24249
imp 24250 89
spec 24227 5 3855
= 1076 20981
imp 24253 89
all 24254
imp 24255 89
+ 20986 1074
= 646 24257
imp 24258 89
all 24259
imp 24260 89
imp 24261 89
imp 24256 24262
imp 24263 89
imp 20976 24264
imp 20963 24265
= 1617 20998
imp 24267 89
all 24268
imp 24269 89
+ 21003 1615
= 653 24271
imp 24272 89
all 24273
imp 24274 89
imp 24275 89
imp 24270 24276
imp 24277 89
imp 662 24278
imp 20697 24279
all 24280
spec 24281 5 3855
spec 24266 1 24282
mp 12397 24283 21027
mp 881 24284 3855
intro 24285
intro 24286
gen 24287
gen 24288
mp 24246 3855 24289
mp 20849 24290 3855
intro 24291
mp 24248 20959 24292
intro 24293
mp 24251 24252 24294
intro 24295
mp 24229 24230 24296
intro 24297
mp 1687 3855 24298
= 1397 21046
imp 24300 89
all 24301
imp 24302 89
+ 21051 1395
= 127 24304
imp 24305 89
all 24306
imp 24307 89
imp 24308 89
imp 24303 24309
imp 24310 89
spec 21100 12451 21169
mp 21071 24312 3855
= 1003 21073
imp 24314 89
all 24315
imp 24316 89
+ 21078 1001
= 142 24318
imp 24319 89
all 24320
imp 24321 89
imp 24322 89
imp 24317 24323
imp 24324 89
imp 21186 24325
imp 12965 24326
imp 12397 24243
all 24328
spec 24329 142 3855
spec 24327 1 24330
mp 12961 24331 12986
mp 20849 24332 3855
mp 24311 24313 24333
mp 24196 24299 24334
intro 24335
mp 24199 24210 24336
intro 24337
mp 24209 3855 24338
intro 24339
gen 24340
mp 20851 20865 24341
intro 24342
dne 24343
intro 24344
mp 1454 3855 21222
intro 24346
dne 24347
mp 1452 24345 24348
intro 24349
mp 1033 3855 3855
intro 24351
intro 24352
mp 1454 3855 24353
intro 24354
dne 24355
mp 1033 24350 24356
intro 24357
mp 1455 3855 3855
intro 24359
intro 24360
mp 1457 3855 24361
intro 24362
dne 24363
mp 1455 24358 24364
intro 24365
mp 1457 3855 21246
intro 24367
dne 24368
mp 357 24366 24369
intro 24370
mp 1458 24371 3855
mp 24202 3855 24372
intro 24373
gen 24374
mp 1460 3855 24375
intro 24376
dne 24377
mp 24195 3855 24378
intro 24379
gen 24380
mp 1463 3855 24381
intro 24382
dne 24383
intro 24384
gen 24385
gen 24386
gen 24387
mp 1476 24194 24388
intro 24389
mp 1427 3855 21355
intro 24391
dne 24392
mp 1425 21352 24393
intro 24394
mp 1413 3855 3855
intro 24396
intro 24397
mp 1427 3855 24398
intro 24399
dne 24400
mp 1413 24395 24401
intro 24402
mp 1428 3855 3855
intro 24404
intro 24405
mp 1430 3855 24406
intro 24407
dne 24408
mp 1428 24403 24409
intro 24410
mp 1430 3855 21246
intro 24412
dne 24413
mp 357 24411 24414
intro 24415
mp 1431 24416 3855
mp 21271 3855 24417
intro 24418
gen 24419
mp 1433 3855 24420
intro 24421
dne 24422
mp 21270 3855 24423
intro 24424
gen 24425
mp 1436 3855 24426
intro 24427
dne 24428
intro 24429
gen 24430
gen 24431
mp 1440 24390 24432
intro 24433
= 16577 17
spec 19904 59 3855
* 506 69
= 24437 1
* 5974 5
= 24439 1
= 24439 64
refl 16576
law 24442
subst 24441 2273 127 3855 24443
subst 24440 420 17 3855 24444
= 1 24439
* 506 70
= 17345 24447
* 17352 1
* 646 59
= 24449 24450
all 24451
spec 86 142 3855
spec 24452 5 24453
spec 24448 1 24454
subst 24446 16576 16577 24455 24443
subst 24438 16576 17 24445 24456
mp 24435 24436 24457
intro 24458
mp 19906 3855 24459
intro 24460
gen 24461
mp 423 3855 24462
intro 24463
dne 24464
mp 19881 3855 24465
intro 24466
gen 24467
mp 423 3855 24468
intro 24469
dne 24470
intro 24471
intro 24472
gen 24473
gen 24474
gen 24475
mp 1394 24434 24476
intro 24477
imp 1464 89
all 24479
imp 24480 89
imp 1383 24481
all 24482
imp 1437 89
all 24484
imp 24485 89
ind 1383
spec 24484 51 3855
mp 982 24488 11113
intro 24489
mp 24486 24487 24490
imp 12428 89
all 24492
imp 24493 89
spec 24492 1729 3855
s 10867
+ 24496 1
= 24497 12403
imp 24498 89
all 24499
imp 24500 89
+ 12408 10867
= 17 24502
imp 24503 89
all 24504
imp 24505 89
imp 24506 89
imp 24501 24507
imp 24508 89
imp 24509 89
imp 12400 24510
imp 24511 89
imp 24512 89
imp 357 24513
imp 24514 89
imp 24515 89
all 24516
imp 24517 89
imp 24518 89
all 24519
imp 24520 89
imp 1206 24521
s 10349
+ 24523 1
= 24524 920
imp 24525 89
all 24526
imp 24527 89
+ 925 10349
= 17 24529
imp 24530 89
all 24531
imp 24532 89
imp 24533 89
imp 24528 24534
imp 24535 89
imp 24536 89
imp 12439 24537
imp 24538 89
imp 24539 89
imp 357 24540
imp 24541 89
imp 24542 89
all 24543
imp 24544 89
imp 24545 89
all 24546
imp 24547 89
imp 1520 24548
all 24549
spec 1063 17 3855
spec 24550 5 24551
spec 24522 1 24552
mp 1030 24553 3855
mp 1060 24495 24554
intro 24555
mp 24494 3855 24556
intro 24557
gen 24558
mp 1382 3855 24559
intro 24560
dne 24561
intro 24562
gen 24563
mp 24483 24491 24564
gen 24565
mp 1385 24478 24566
intro 24567
imp 4258 89
all 24569
imp 24570 89
imp 253 24571
spec 296 5 3855
spec 24572 1 24573
mp 253 24574 13882
imp 5926 89
imp 5971 89
all 24577
imp 24578 89
spec 24577 1 3855
imp 314 5971
imp 2350 5999
all 24582
imp 5297 6025
all 24584
all 24585
spec 1361 127 3855
spec 24586 17 24587
spec 24583 5 24588
spec 24581 1 24589
mp 288 24590 3855
mp 1357 24580 24591
intro 24592
mp 24579 3855 24593
intro 24594
gen 24595
mp 290 3855 24596
intro 24597
dne 24598
mp 24576 3855 24599
intro 24600
gen 24601
mp 293 24575 24602
intro 24603
dne 24604
mp 1378 3855 24605
intro 24606
= 5 5
imp 206 24608
+ 59 17
= 24610 17
imp 24611 89
all 24612
imp 24613 89
imp 24614 89
imp 201 24615
imp 24616 89
imp 253 24617
imp 24618 89
imp 24609 24619
imp 24620 89
spec 1376 5 3855
intro 5317
mp 24609 3855 24623
dne 13827
intro 24625
mp 24618 24624 24626
intro 24627
mp 24621 24622 24628
intro 24629
mp 1378 3855 24630
intro 24631
mp 207 24607 24632
intro 24633
dne 24634
gen 24635
gen 24636
mp 1380 24568 24637
intro 24638
spec 9711 17 9712
= 249 183
imp 24641 89
all 24642
imp 24643 89
imp 201 253
imp 24644 24645
spec 6959 208 6960
spec 24646 17 24647
spec 18377 1 18378
mp 112 24649 4221
mp 259 24648 24650
mp 287 3855 17698
intro 24652
dne 24653
mp 283 24651 24654
mp 304 24640 24655
mp 17682 24656 4032
intro 24657
dne 24658
intro 24659
mp 1345 3855 24660
mp 283 3855 24654
spec 1348 5 3855
mp 287 3855 18130
intro 24664
dne 24665
mp 285 24663 24666
intro 24667
mp 1350 24662 24668
intro 24669
intro 24670
mp 1354 24661 24671
intro 24672
intro 24673
gen 24674
gen 24675
gen 24676
gen 24677
mp 1362 24639 24678
intro 24679
imp 2053 89
all 24681
spec 951 5 3855
imp 2161 89
all 24684
imp 24685 89
imp 1289 1151
imp 24687 2007
imp 24688 89
imp 24689 89
all 24690
spec 1247 1 3855
spec 1246 5 24692
imp 2898 3693
imp 24694 89
imp 24695 89
all 24696
imp 24697 89
imp 24698 89
all 24699
imp 24700 89
spec 24699 1 3855
imp 1255 1580
imp 24703 89
imp 24704 89
imp 357 24705
imp 24706 89
imp 24707 89
all 24708
imp 24709 89
imp 24710 89
all 24711
imp 24712 89
imp 24713 24690
imp 24714 89
spec 2159 5 3855
mp 24713 3855 3855
mp 24689 24717 3855
intro 24718
mp 24715 24716 24719
intro 24720
mp 2161 24702 24721
intro 24722
mp 24701 3855 24723
intro 24724
gen 24725
mp 24691 24693 24726
intro 24727
dne 24728
mp 24686 3855 24729
intro 24730
gen 24731
mp 24682 24683 24732
intro 24733
dne 24734
gen 24735
gen 24736
mp 1344 24680 24737
intro 24738
imp 3614 89
imp 3772 1778
imp 12383 1121
imp 24742 89
imp 24743 89
all 24744
imp 24745 89
imp 1131 3054
imp 1160 24747
imp 24748 89
imp 24746 24749
imp 24750 89
imp 24751 89
imp 13955 24752
imp 24753 89
imp 24754 89
imp 24741 24755
imp 24756 89
imp 24757 89
all 24758
imp 24759 89
imp 3614 24760
imp 24740 1778
imp 24762 89
imp 24761 24763
imp 24764 89
spec 1244 0 3855
mp 3614 3855 3855
intro 24767
dne 24768
intro 24769
mp 24761 3855 24770
mp 24762 24771 14122
intro 24772
mp 24765 24766 24773
intro 24774
mp 1246 3855 24775
intro 24776
imp 1237 89
all 24778
spec 1155 1 3855
spec 1154 5 24780
imp 2009 89
all 24782
imp 24783 89
spec 24782 1 3855
mp 1238 3855 4059
mp 1169 3855 3855
intro 24787
dne 24788
intro 24789
mp 1240 24786 24790
intro 24791
mp 1243 24785 24792
intro 24793
mp 24784 3855 24794
intro 24795
gen 24796
mp 24779 24781 24797
intro 24798
dne 24799
mp 1246 3855 24800
intro 24801
mp 24740 24777 24802
intro 24803
dne 24804
gen 24805
gen 24806
mp 1248 24739 24807
intro 24808
imp 3846 89
all 24810
imp 24811 89
spec 1155 5 3855
spec 24812 1 24813
imp 1959 89
all 24815
imp 24816 89
imp 2170 89
all 24818
imp 24819 89
spec 24818 5 3855
spec 1940 1 3855
mp 1148 24822 3855
intro 24823
mp 1942 24821 24824
intro 24825
mp 24820 3855 24826
intro 24827
gen 24828
mp 1150 3855 24829
intro 24830
dne 24831
mp 24817 3855 24832
intro 24833
gen 24834
mp 1153 24814 24835
intro 24836
dne 24837
gen 24838
gen 24839
mp 1156 24809 24840
intro 24841
imp 521 24812
all 24843
all 24844
imp 4176 24812
imp 1891 1121
imp 24847 89
imp 24848 89
all 24849
imp 24850 89
imp 1131 1903
imp 1857 24852
imp 24853 89
imp 24851 24854
imp 24855 89
imp 24856 89
imp 300 24857
imp 24858 89
imp 24859 89
imp 1876 24860
imp 24861 89
imp 24862 89
all 24863
imp 24864 89
imp 24865 89
all 24866
imp 24867 89
imp 521 24868
all 24869
spec 24870 208 3855
spec 24846 1 24871
mp 4172 24872 4189
gen 24873
intro 24874
all 24846
imp 24844 24876
all 24877
imp 4199 1154
all 24879
ind 24844
mp 24880 24881 4227
imp 1173 89
imp 299 1778
imp 13969 1307
imp 24885 89
imp 24886 89
all 24887
imp 24888 89
imp 24889 1316
imp 24890 89
imp 24891 89
imp 24884 24892
imp 24893 89
imp 24894 89
imp 13954 24895
imp 24896 89
imp 24897 89
all 24898
imp 24899 89
spec 24810 0 3855
imp 1173 1778
imp 206 1778
= 64 5
imp 24904 89
imp 23415 24905
imp 24906 89
imp 24907 89
all 24908
imp 24909 89
imp 207 1223
imp 1217 24911
imp 24912 89
imp 24910 24913
imp 24914 89
imp 24915 89
imp 24903 24916
imp 24917 89
imp 24918 89
imp 24902 24919
imp 24920 89
spec 24898 1 3855
mp 24902 3855 14122
mp 24903 3855 14122
imp 12372 400
imp 24925 89
imp 24926 89
imp 357 24927
imp 24928 89
imp 24929 89
all 24930
imp 24931 89
imp 24932 89
all 24933
imp 24934 89
imp 56 89
imp 24935 24936
imp 24937 89
spec 24908 51 3855
spec 982 17 3855
mp 24935 3855 24940
mp 56 24941 11081
intro 24942
mp 24938 24939 24943
intro 24944
mp 24910 3855 24945
mp 24912 24946 14152
intro 24947
mp 24915 24924 24948
intro 24949
mp 24918 24923 24950
intro 24951
mp 24921 24922 24952
intro 24953
mp 24900 24901 24954
intro 24955
mp 24812 3855 24956
intro 24957
imp 3896 89
all 24959
imp 24960 89
imp 3941 89
all 24962
imp 24963 89
imp 283 24964
spec 24965 1 3855
+ 344 1
= 24967 17
imp 24968 89
all 24969
imp 24970 89
= 7 344
imp 24972 89
all 24973
imp 24974 89
= 5127 5
imp 24976 89
all 24977
imp 24978 89
imp 24979 201
imp 5135 24980
s 55
spec 4216 24982 4217
spec 24981 5 24983
= 208 24982
= 6 1
imp 24986 201
spec 125 208 3855
spec 24987 24982 24988
= 1 344
= 344 1
spec 15 1 3855
spec 14 51 24992
= 1 5159
= 5159 1
s 7276
= 5167 208
refl 24996
law 24998
subst 24997 7276 1 7285 24999
addS 1 0
law 25001
subst 24995 24996 208 25000 25002
refl 3469
law 25004
subst 24994 3469 208 25003 25005
= 344 208
refl 24982
law 25008
subst 25007 55 1 11081 25009
subst 24991 208 3469 25006 25010
subst 24991 3469 249 24993 25011
subst 24990 24982 249 25012 25009
subst 24986 3469 249 24993 25006
subst 24986 249 24982 25013 25014
mp 24985 24989 25015
mp 24975 24984 25016
= 2346 17
imp 25018 89
all 25019
imp 25020 89
= 24967 2273
imp 25022 89
all 25023
imp 25024 89
= 5127 5974
imp 25026 89
all 25027
imp 25028 89
= 5975 5
imp 25030 89
all 25031
imp 25032 89
imp 25033 24979
imp 25029 25034
= 5142 17
imp 25036 89
all 25037
imp 25038 89
imp 123 5146
imp 25039 25040
all 25041
spec 140 24982 3855
spec 25042 420 25043
spec 25035 5 25044
= 5127 2241
imp 25046 89
all 25047
imp 25048 89
imp 123 25049
imp 331 25050
imp 1613 25051
= 5127 17352
imp 25053 89
all 25054
imp 25055 89
imp 123 25056
imp 331 25057
imp 1857 25058
all 25059
spec 5244 127 5245
spec 25060 1 25061
spec 25052 1 25062
imp 1068 89
imp 13863 89
imp 25065 2345
spec 693 127 3855
spec 25066 51 25067
mp 25064 25068 3855
mp 1130 25063 25069
= 1132 0
mul0 127
law 25072
subst 25071 0 1 5890 25073
subst 2351 420 0 25074 17407
mp 299 3855 25075
intro 25076
mp 206 25077 13879
intro 25078
mp 5263 13878 25079
mp 253 25070 25080
spec 107 1 3855
mp 107 25081 25082
mp 25025 25045 25083
imp 19836 25033
spec 125 420 3855
spec 25085 5 25086
mp 1219 25087 3855
mp 25021 25084 25088
mp 24971 25017 25089
mp 521 24966 25090
imp 2809 89
all 25092
imp 25093 89
imp 15034 89
all 25095
imp 25096 89
imp 15098 89
all 25098
imp 25099 89
= 261 0
imp 3949 25101
imp 2554 25101
imp 20697 3967
all 25104
all 25105
imp 25106 20717
imp 25107 89
imp 25108 89
imp 357 25109
imp 25110 89
imp 25111 89
all 25112
imp 25113 89
imp 25114 89
all 25115
imp 25116 89
imp 25117 2759
imp 25118 89
imp 25119 89
all 25120
imp 25121 89
imp 25122 15023
imp 25123 89
imp 25124 89
imp 25103 25125
imp 25126 89
imp 25127 89
imp 25102 25128
imp 25129 89
imp 25130 89
all 25131
imp 25132 89
spec 25098 183 3855
= 183 0
imp 2560 25135
imp 1814 25135
imp 7184 2579
all 25138
all 25139
imp 25140 7204
imp 25141 89
imp 25142 89
imp 357 25143
imp 25144 89
imp 25145 89
all 25146
imp 25147 89
imp 25148 89
all 25149
imp 25150 89
imp 25151 21580
imp 25152 89
imp 25153 89
all 25154
imp 25155 89
imp 1858 2606
imp 2542 25157
imp 25158 89
imp 25156 25159
imp 25160 89
imp 25161 89
imp 25137 25162
imp 25163 89
imp 25164 89
imp 25136 25165
imp 25166 89
spec 25131 5 3855
mp 2560 3855 3855
intro 25169
dne 25170
intro 25171
mp 25136 3855 25172
mp 1814 3855 3855
intro 25174
dne 25175
intro 25176
mp 25137 3855 25177
imp 12397 1832
all 25179
all 25180
= 23834 12403
imp 25182 89
all 25183
imp 25184 89
+ 12408 19549
= 17 25186
imp 25187 89
all 25188
imp 25189 89
imp 25190 89
imp 25185 25191
imp 25192 89
imp 25193 89
imp 25181 25194
imp 25195 89
imp 25196 89
imp 357 25197
imp 25198 89
imp 25199 89
all 25200
imp 25201 89
imp 25202 89
all 25203
imp 25204 89
* 11446 5
= 25206 142
imp 25207 89
imp 25205 25208
imp 25209 89
spec 25154 11446 3855
= 22758 7190
imp 25212 89
all 25213
imp 25214 89
+ 7195 22756
= 17 25216
imp 25217 89
all 25218
imp 25219 89
imp 25220 89
imp 25215 25221
imp 25222 89
imp 25223 89
imp 25140 25224
imp 25225 89
imp 25226 89
imp 357 25227
imp 25228 89
imp 25229 89
all 25230
imp 25231 89
imp 25232 89
all 25233
imp 25234 89
imp 2632 25235
spec 22815 17 22816
spec 25236 1 25237
mp 1891 25238 3855
mp 25205 3855 25239
* 1001 17
= 25241 1
* 646 64
* 653 12160
= 25244 1
= 25244 2601
refl 25243
law 25247
subst 25246 64 127 3855 25248
subst 25245 16378 142 3855 25249
* 1 1395
= 1 25244
* 1 17352
* 5 19223
= 25254 59
refl 25253
law 25256
subst 25255 17352 1395 19226 25257
spec 19095 5 19096
* 1859 5
* 4652 17
= 25261 1729
refl 25260
law 25263
subst 25262 1859 11446 19101 25264
= 1 25261
spec 19108 5 19114
subst 25266 25260 25243 25267 25264
subst 25245 25260 25206 25265 25268
subst 25245 25206 25253 25259 25269
subst 25245 25253 25251 25258 25270
subst 25252 25243 25251 25271 25248
subst 25242 25253 25251 25258 25259
subst 25242 25251 25243 25272 25273
subst 25242 25243 142 25250 25274
mp 25207 25240 25275
intro 25276
mp 25210 25211 25277
intro 25278
mp 25156 3855 25279
= 2601 0
subst 2095 127 0 3855 8288
mul0 646
law 25283
subst 25281 0 127 25282 25284
= 1 23123
refl 16378
law 25287
subst 25286 16378 142 3855 25288
subst 7468 16378 0 25285 25289
mp 1814 3855 25290
intro 25291
mp 1218 6965 25292
intro 25293
intro 25294
mp 25158 25280 25295
intro 25296
mp 25161 25178 25297
intro 25298
mp 25164 25173 25299
intro 25300
mp 25167 25168 25301
intro 25302
mp 25133 25134 25303
intro 25304
intro 25305
mp 1120 3855 3855
intro 25307
intro 25308
mp 24847 3855 25309
intro 25310
dne 25311
mp 1120 25306 25312
intro 25313
mp 1891 3855 3855
intro 25315
intro 25316
mp 24847 3855 25317
intro 25318
dne 25319
mp 1891 25314 25320
intro 25321
mp 24848 25322 3855
mp 25100 3855 25323
intro 25324
gen 25325
mp 24850 3855 25326
intro 25327
dne 25328
intro 25329
mp 24853 3855 3855
intro 25331
intro 25332
mp 24855 3855 25333
intro 25334
dne 25335
mp 24853 25330 25336
intro 25337
mp 24851 3855 3855
intro 25339
intro 25340
mp 24855 3855 25341
intro 25342
dne 25343
mp 24851 25338 25344
intro 25345
mp 24856 3855 3855
intro 25347
intro 25348
mp 24858 3855 25349
intro 25350
dne 25351
mp 24856 25346 25352
intro 25353
mp 24858 3855 22129
intro 25355
dne 25356
mp 300 25354 25357
intro 25358
mp 24859 3855 3855
intro 25360
intro 25361
mp 24861 3855 25362
intro 25363
dne 25364
mp 24859 25359 25365
intro 25366
mp 1876 3855 3855
intro 25368
intro 25369
mp 24861 3855 25370
intro 25371
dne 25372
mp 1876 25367 25373
intro 25374
mp 24862 25375 3855
mp 25097 3855 25376
intro 25377
gen 25378
mp 24864 3855 25379
intro 25380
dne 25381
mp 25094 3855 25382
intro 25383
gen 25384
mp 24867 25091 25385
intro 25386
dne 25387
mp 24961 3855 25388
intro 25389
gen 25390
mp 1221 3855 25391
intro 25392
dne 25393
mp 24812 3855 25394
intro 25395
mp 1223 24958 25396
intro 25397
dne 25398
mp 24812 3855 25399
intro 25400
mp 206 3855 3855
intro 25402
dne 25403
intro 25404
intro 25405
mp 24912 24946 25406
intro 25407
mp 24915 24924 25408
intro 25409
mp 24918 24923 25410
intro 25411
mp 24921 24922 25412
intro 25413
mp 24900 24901 25414
intro 25415
mp 24812 3855 25416
intro 25417
mp 207 25401 25418
intro 25419
dne 25420
mp 24812 3855 25421
intro 25422
imp 769 3607
imp 1130 25424
spec 11924 17 11925
spec 25425 51 25426
mp 1217 25427 3855
mp 1173 25428 3855
mp 11914 11915 25429
intro 25430
dne 25431
intro 25432
intro 25433
mp 24912 24946 25434
intro 25435
mp 24915 24924 25436
intro 25437
mp 24918 24923 25438
intro 25439
mp 24921 24922 25440
intro 25441
mp 24900 24901 25442
intro 25443
mp 24812 3855 25444
intro 25445
mp 24883 25423 25446
intro 25447
dne 25448
intro 25449
imp 308 24964
spec 25451 1 3855
mp 283 25452 5620
intro 25453
gen 25454
mp 24870 25450 25455
intro 25456
gen 25457
intro 25458
gen 25459
mp 24878 24882 25460
mp 24845 24875 25461
gen 25462
mp 1156 24842 25463
intro 25464
s 3357
+ 25466 1
= 25467 12403
imp 25468 89
all 25469
imp 25470 89
+ 12408 3357
= 17 25472
imp 25473 89
all 25474
imp 25475 89
imp 25476 89
imp 25471 25477
imp 25478 89
imp 25479 89
imp 12400 25480
imp 25481 89
imp 25482 89
imp 357 25483
imp 25484 89
imp 25485 89
all 25486
imp 25487 89
imp 25488 89
all 25489
imp 25490 89
s 11138
+ 25492 1
= 25493 7190
imp 25494 89
all 25495
imp 25496 89
+ 7195 11138
= 17 25498
imp 25499 89
all 25500
imp 25501 89
imp 25502 89
imp 25497 25503
imp 25504 89
imp 25505 89
imp 24015 25506
imp 25507 89
imp 25508 89
imp 357 25509
imp 25510 89
imp 25511 89
all 25512
imp 25513 89
imp 25514 89
all 25515
imp 25516 89
= 7 523
imp 25518 89
all 25519
imp 25520 89
* 1 523
+ 25522 5
= 646 25523
imp 25524 89
all 25525
imp 25526 89
imp 25527 89
imp 25521 25528
imp 25529 89
imp 25530 376
imp 7184 25531
all 25532
all 25533
imp 25534 89
imp 25505 25535
imp 25536 89
imp 25537 89
all 25538
imp 25539 89
imp 25540 89
all 25541
imp 662 376
imp 20697 25543
all 25544
all 25545
imp 25546 89
imp 20716 25547
imp 25548 89
imp 25549 89
all 25550
imp 25551 89
imp 25552 89
all 25553
imp 25554 89
= 857 826
imp 25556 89
all 25557
imp 25558 89
imp 25559 89
imp 823 25560
imp 25561 89
imp 25562 376
imp 817 25563
all 25564
all 25565
imp 25566 89
imp 813 25567
imp 25568 89
imp 25569 89
all 25570
imp 25571 89
imp 25572 89
all 25573
imp 25574 89
all 25575
all 25576
spec 849 5 3855
spec 25577 1 25578
spec 847 261 25579
spec 25555 2459 25580
s 11163
+ 25582 1
= 25583 20703
imp 25584 89
all 25585
imp 25586 89
+ 20708 11163
= 17 25588
imp 25589 89
all 25590
imp 25591 89
imp 25592 89
imp 25587 25593
imp 25594 89
imp 25595 89
imp 24077 25596
imp 25597 89
imp 25598 89
imp 357 25599
imp 25600 89
imp 25601 89
all 25602
imp 25603 89
imp 25604 89
all 25605
imp 25606 89
imp 2957 1832
all 25608
all 25609
s 11297
+ 25611 1
= 25612 2963
imp 25613 89
all 25614
imp 25615 89
+ 2968 11297
= 17 25617
imp 25618 89
all 25619
imp 25620 89
imp 25621 89
imp 25616 25622
imp 25623 89
imp 25624 89
imp 25610 25625
imp 25626 89
imp 25627 89
imp 357 25628
imp 25629 89
imp 25630 89
all 25631
imp 25632 89
imp 25633 89
all 25634
imp 25635 89
= 127 350
imp 25637 89
all 25638
imp 25639 89
imp 25640 89
imp 348 25641
imp 25642 89
= 506 1622
imp 25644 89
all 25645
imp 25646 89
imp 25647 89
imp 1621 25648
imp 25649 89
imp 20858 25650
imp 20697 25651
all 25652
all 25653
= 127 25588
imp 25655 89
all 25656
imp 25657 89
imp 25658 89
imp 25587 25659
imp 25660 89
imp 25661 89
imp 25654 25662
imp 25663 89
imp 25664 89
imp 25643 25665
imp 25666 89
imp 25667 89
all 25668
imp 25669 89
spec 25634 5 3855
spec 25668 1 3855
= 342 5137
imp 25673 89
all 25674
imp 25675 89
+ 21302 51
= 142 25677
imp 25678 89
all 25679
imp 25680 89
imp 25681 89
imp 25676 25682
imp 25683 89
= 249 907
imp 25685 89
all 25686
imp 25687 89
= 7 5205
imp 25689 89
all 25690
imp 25691 89
* 1 5205
+ 25693 5
= 506 25694
imp 25695 89
all 25696
imp 25697 89
imp 25698 89
imp 25692 25699
imp 25700 89
imp 25701 21295
imp 9710 25702
spec 25533 0 3855
spec 25703 51 25704
spec 259 506 3855
mp 25688 25705 25706
mp 25684 25707 3855
mp 357 3855 25708
= 5 653
imp 25710 89
* 380 506
s 25712
= 1076 25713
imp 25714 89
all 25715
imp 25716 89
* 1 25713
+ 25718 1074
= 646 25719
imp 25720 89
all 25721
imp 25722 89
imp 25723 89
imp 25717 25724
imp 25725 89
+ 380 1
= 25727 2871
imp 25728 89
all 25729
imp 25730 89
+ 20979 1
= 25732 3479
imp 25733 89
all 25734
imp 25735 89
* 20979 646
s 25737
= 7 25738
imp 25739 89
all 25740
imp 25741 89
* 1 25738
+ 25743 5
= 653 25744
imp 25745 89
all 25746
imp 25747 89
imp 25748 89
imp 25742 25749
imp 25750 89
* 20979 142
s 25752
= 7 25753
imp 25754 89
all 25755
imp 25756 89
* 1 25753
+ 25758 5
= 506 25759
imp 25760 89
all 25761
imp 25762 89
imp 25763 89
imp 25757 25764
imp 25765 89
imp 25751 25766
imp 25736 25767
imp 833 25530
imp 2957 25769
all 25770
spec 25771 6 3855
spec 25768 11592 25772
= 25732 6
imp 25774 89
all 25775
imp 25776 89
imp 4213 25777
spec 190 6 3855
spec 25778 653 25779
mp 1252 25780 3855
mp 25731 25773 25781
* 261 646
s 25783
= 7 25784
imp 25785 89
all 25786
imp 25787 89
* 1 25784
+ 25789 5
= 653 25790
imp 25791 89
all 25792
imp 25793 89
imp 25794 89
imp 25788 25795
imp 25796 89
= 1617 25738
imp 25798 89
all 25799
imp 25800 89
+ 25743 1615
= 653 25802
imp 25803 89
all 25804
imp 25805 89
imp 25806 89
imp 25801 25807
imp 25808 89
imp 25797 25809
imp 18255 25810
* 380 653
s 25812
= 1819 25813
imp 25814 89
all 25815
imp 25816 89
* 1 25813
+ 25818 1817
= 824 25819
imp 25820 89
all 25821
imp 25822 89
imp 25823 89
imp 25817 25824
imp 25825 89
imp 833 25826
imp 2867 25827
all 25828
spec 25829 5 3855
spec 25811 1 25830
mp 1252 25831 3855
all 25771
imp 7705 867
all 25834
all 25835
= 799 3479
imp 25837 89
all 25838
imp 25839 89
imp 758 25797
imp 25840 25841
imp 25836 25842
* 183 857
s 25844
= 7 25845
imp 25846 89
all 25847
imp 25848 89
* 1 25845
+ 25850 5
= 1614 25851
imp 25852 89
all 25853
imp 25854 89
imp 25855 89
imp 25849 25856
imp 25857 89
imp 25858 833
imp 7788 25859
all 25860
all 25861
imp 25530 833
imp 2957 25863
imp 25862 25864
all 25865
* 183 1614
s 25867
= 7 25868
imp 25869 89
all 25870
imp 25871 89
* 1 25868
+ 25873 5
= 1816 25874
imp 25875 89
all 25876
imp 25877 89
imp 25878 89
imp 25872 25879
imp 25880 89
imp 25881 866
imp 645 25882
all 25883
all 25884
imp 662 866
imp 874 25886
imp 25885 25887
all 25888
all 25889
* 183 1816
s 25891
= 7 25892
imp 25893 89
all 25894
imp 25895 89
* 1 25892
+ 25897 5
= 2563 25898
imp 25899 89
all 25900
imp 25901 89
imp 25902 89
imp 25896 25903
imp 25904 89
= 1614 655
imp 25906 89
all 25907
imp 25908 89
imp 25909 89
imp 652 25910
imp 25911 89
imp 25905 25912
imp 645 25913
all 25914
all 25915
= 824 777
imp 25917 89
all 25918
imp 25919 89
imp 25920 89
imp 775 25921
imp 25922 89
imp 25923 25858
imp 874 25924
imp 25916 25925
all 25926
all 25927
all 25928
* 183 2563
s 25930
= 7 25931
imp 25932 89
all 25933
imp 25934 89
* 1 25931
+ 25936 5
= 3951 25937
imp 25938 89
all 25939
imp 25940 89
imp 25941 89
imp 25935 25942
imp 25943 89
imp 25944 662
imp 645 25945
all 25946
all 25947
imp 881 25881
imp 874 25949
imp 25948 25950
all 25951
all 25952
all 25953
all 25954
= 4340 859
imp 25956 89
all 25957
imp 25958 89
imp 25959 89
imp 856 25960
imp 25961 89
imp 25962 662
imp 645 25963
all 25964
all 25965
= 2563 655
imp 25967 89
all 25968
imp 25969 89
imp 25970 89
imp 652 25971
imp 25972 89
imp 881 25973
imp 874 25974
imp 25966 25975
all 25976
all 25977
all 25978
all 25979
all 25980
spec 890 506 3855
spec 25981 142 25982
spec 25955 127 25983
spec 25929 17 25984
spec 25890 1660 25985
spec 25866 5 25986
spec 25843 1 25987
mp 25833 25988 3855
mp 7184 25989 3855
mp 376 25990 3855
mp 25530 25832 25991
mp 25726 25782 25992
intro 25993
= 25 824
imp 25995 89
all 25996
imp 25997 89
imp 2352 4213
imp 136 25999
spec 225 5 3855
spec 26000 653 26001
spec 5616 653 5617
mp 7184 26003 3855
mp 25998 26002 26004
mp 25711 26005 3855
mp 1252 25994 26006
mp 1088 3855 26007
intro 26008
* 17 1614
s 26010
+ 26011 1
* 12501 142
s 26013
= 26012 26014
imp 26015 89
all 26016
imp 26017 89
* 1 26014
+ 26019 26010
= 506 26020
imp 26021 89
all 26022
imp 26023 89
imp 26024 89
imp 26018 26025
imp 26026 89
subst 1163 5 653 3855 5317
* 7709 142
s 26029
= 1617 26030
imp 26031 89
all 26032
imp 26033 89
* 1 26030
+ 26035 1615
= 506 26036
imp 26037 89
all 26038
imp 26039 89
imp 26040 89
imp 26034 26041
imp 26042 89
s 14247
= 7 26044
imp 26045 89
all 26046
imp 26047 89
* 1 26044
+ 26049 5
= 142 26050
imp 26051 89
all 26052
imp 26053 89
imp 26054 89
imp 26048 26055
imp 26056 89
= 6135 26044
imp 26058 89
all 26059
imp 26060 89
+ 26049 653
= 142 26062
imp 26063 89
all 26064
imp 26065 89
imp 26066 89
imp 26061 26067
imp 26068 89
= 10787 14674
imp 26070 89
all 26071
imp 26072 89
* 1 14674
+ 26074 824
= 506 26075
imp 26076 89
all 26077
imp 26078 89
imp 26079 89
imp 26073 26080
imp 26081 89
= 7 14674
imp 26083 89
all 26084
imp 26085 89
+ 26074 5
= 506 26087
imp 26088 89
all 26089
imp 26090 89
imp 26091 89
imp 26086 26092
imp 26093 89
imp 26094 18547
imp 26082 26095
s 14354
= 184 26097
imp 26098 89
all 26099
imp 26100 89
* 1 26097
+ 26102 17
= 646 26103
imp 26104 89
all 26105
imp 26106 89
imp 26107 89
imp 26101 26108
imp 26109 89
= 7 26097
imp 26111 89
all 26112
imp 26113 89
+ 26102 5
= 646 26115
imp 26116 89
all 26117
imp 26118 89
imp 26119 89
imp 26114 26120
imp 26121 89
imp 26122 119
imp 26110 26123
all 26124
= 184 25784
imp 26126 89
all 26127
imp 26128 89
+ 25789 17
= 653 26130
imp 26131 89
all 26132
imp 26133 89
imp 26134 89
imp 26129 26135
imp 26136 89
imp 25797 119
imp 26137 26138
all 26139
all 26140
= 824 600
imp 26142 89
all 26143
imp 26144 89
imp 26145 89
imp 598 26146
imp 26147 89
= 824 751
imp 26149 89
all 26150
imp 26151 89
imp 26152 89
imp 750 26153
imp 26154 89
imp 26155 119
imp 26148 26156
all 26157
all 26158
all 26159
spec 764 127 3855
spec 26160 17 26161
spec 26141 653 26162
spec 26125 646 26163
spec 26096 1 26164
* 2871 506
s 26166
= 6135 26167
imp 26168 89
all 26169
imp 26170 89
* 1 26167
+ 26172 653
= 646 26173
imp 26174 89
all 26175
imp 26176 89
imp 26177 89
imp 26171 26178
imp 26179 89
= 10787 2871
imp 26181 89
all 26182
imp 26183 89
+ 3479 1
= 26185 3479
imp 26186 89
all 26187
imp 26188 89
* 3479 646
s 26190
= 7 26191
imp 26192 89
all 26193
imp 26194 89
* 1 26191
+ 26196 5
= 653 26197
imp 26198 89
all 26199
imp 26200 89
imp 26201 89
imp 26195 26202
imp 26203 89
imp 26204 26094
imp 26189 26205
spec 25771 653 3855
spec 26206 646 26207
spec 107 1660 3855
mp 26184 26208 26209
mp 26180 26210 3855
mp 26069 26165 26211
= 184 563
imp 26213 89
all 26214
imp 26215 89
* 1 563
+ 26217 17
= 506 26218
imp 26219 89
all 26220
imp 26221 89
imp 26222 89
imp 26216 26223
imp 26224 89
subst 26225 5 653 3855 3855
mp 26057 26212 26226
subst 26043 646 1 26227 3855
subst 26027 653 5 26028 26228
mp 1088 3855 26229
intro 26230
mp 25711 26009 26231
intro 26232
dne 26233
intro 26234
intro 26235
gen 26236
gen 26237
mp 24015 3855 26238
mp 25505 26239 3855
intro 26240
mp 25508 25709 26241
intro 26242
mp 25511 25672 26243
intro 26244
mp 25670 25671 26245
intro 26246
intro 26247
mp 25534 3855 3855
intro 26249
intro 26250
mp 25536 3855 26251
intro 26252
dne 26253
mp 25534 26248 26254
intro 26255
mp 25505 3855 3855
intro 26257
intro 26258
mp 25536 3855 26259
intro 26260
dne 26261
mp 25505 26256 26262
intro 26263
mp 25537 26264 3855
mp 25636 3855 26265
intro 26266
gen 26267
mp 25539 3855 26268
intro 26269
dne 26270
mp 25607 3855 26271
intro 26272
gen 26273
mp 25542 25581 26274
intro 26275
dne 26276
intro 26277
mp 813 3855 3855
intro 26279
intro 26280
mp 1020 3855 26281
intro 26282
dne 26283
mp 813 26278 26284
intro 26285
mp 1019 3855 3855
intro 26287
intro 26288
mp 1020 3855 26289
intro 26290
dne 26291
mp 1019 26286 26292
intro 26293
mp 1021 3855 3855
intro 26295
intro 26296
mp 1023 3855 26297
intro 26298
dne 26299
mp 1021 26294 26300
intro 26301
mp 1023 3855 21246
intro 26303
dne 26304
mp 357 26302 26305
intro 26306
mp 1024 26307 3855
mp 25517 3855 26308
intro 26309
gen 26310
mp 1026 3855 26311
intro 26312
dne 26313
mp 25491 3855 26314
intro 26315
gen 26316
mp 1029 3855 26317
intro 26318
dne 26319
intro 26320
gen 26321
gen 26322
gen 26323
mp 1064 25465 26324
intro 26325
* 695 17
+ 26327 1
= 26328 163
imp 26329 89
all 26330
imp 26331 89
= 989 26327
imp 26333 89
all 26334
imp 26335 89
* 697 127
= 1531 26337
imp 26338 89
all 26339
imp 26340 89
+ 26337 1
= 26342 5
imp 26343 89
all 26344
imp 26345 89
= 1531 5
imp 26347 89
all 26348
imp 26349 89
imp 26346 26350
imp 26341 26351
= 23593 17
imp 26353 89
all 26354
imp 26355 89
= 23593 5
imp 26357 89
all 26358
imp 26359 89
imp 123 26360
imp 26356 26361
all 26362
s 163
spec 140 26364 3855
spec 26363 18457 26365
spec 26352 70 26366
+ 161 51
+ 26368 1
= 26369 26327
imp 26370 89
all 26371
imp 26372 89
= 989 26368
imp 26374 89
all 26375
imp 26376 89
+ 1529 51
= 1531 26378
imp 26379 89
all 26380
imp 26381 89
+ 26378 1
= 26383 5
imp 26384 89
all 26385
imp 26386 89
imp 26387 26350
imp 26382 26388
+ 163 51
spec 26363 26390 26365
spec 26389 18457 26391
= 26364 26390
= 988 1
imp 26394 26350
spec 125 26364 3855
spec 26395 26390 26396
+ 51 12170
= 1 26368
= 26368 1
+ 12170 51
+ 2459 1
+ 1 2459
= 26402 26403
spec 15 12170 3855
spec 26404 51 26405
= 26368 3469
refl 26390
law 26408
subst 26407 163 12170 23016 26409
subst 26400 26401 26398 26406 26410
subst 26399 26390 26398 26411 26409
s 12170
+ 2459 51
= 1 26414
= 26414 1
+ 12170 0
s 26417
+ 2459 0
s 26419
= 26420 208
add0 12170
law 26422
refl 26418
law 26424
subst 26421 26417 12170 26423 26425
addS 12170 0
law 26427
subst 26416 26418 26413 26426 26428
refl 26401
law 26430
subst 26415 26401 26413 26429 26431
= 988 208
refl 26364
law 26434
subst 26433 163 12170 23016 26435
subst 26394 26413 26401 26432 26436
subst 26394 26401 26398 26406 26437
subst 26394 26398 26390 26412 26438
mp 26393 26397 26439
mp 26377 26392 26440
+ 161 17
+ 26442 1
= 26443 26327
imp 26444 89
all 26445
imp 26446 89
= 26369 26442
imp 26448 89
all 26449
imp 26450 89
+ 1529 127
= 26383 26452
imp 26453 89
all 26454
imp 26455 89
+ 26452 1
= 26457 5
imp 26458 89
all 26459
imp 26460 89
imp 26461 26387
imp 26456 26462
+ 6987 51
+ 26464 1
= 26465 17
imp 26466 89
all 26467
imp 26468 89
= 26465 5
imp 26470 89
all 26471
imp 26472 89
imp 123 26473
imp 26469 26474
all 26475
+ 163 5
spec 140 26390 3855
spec 26476 26477 26478
spec 26463 18457 26479
= 162 161
imp 26481 89
all 26482
imp 26483 89
+ 1529 1
= 26485 1529
imp 26486 89
all 26487
imp 26488 89
+ 1529 5
= 26383 26490
imp 26491 89
all 26492
imp 26493 89
imp 253 26494
imp 26489 26495
+ 6987 1
= 26497 6987
imp 26498 89
all 26499
imp 26500 89
+ 6987 17
+ 26502 1
= 26503 6988
imp 26504 89
all 26505
imp 26506 89
imp 123 26507
imp 26501 26508
all 26509
= 6994 127
imp 26511 89
all 26512
imp 26513 89
+ 6990 1
= 26515 150
imp 26516 89
all 26517
imp 26518 89
imp 123 26519
imp 26514 26520
all 26521
all 26522
spec 159 163 3855
spec 26523 163 26524
spec 26510 51 26525
spec 26496 5 26526
spec 107 163 3855
mp 26484 26527 26528
mp 331 26529 3855
mp 26451 26480 26530
= 26477 18457
= 26442 1
imp 26533 26461
spec 125 26477 3855
spec 26534 18457 26535
+ 5 12170
= 1 26327
= 26327 1
* 9792 5
* 9754 17
= 26541 1
+ 343 163
+ 5125 161
= 26544 1
+ 5 163
+ 17 161
= 26547 25
refl 26546
law 26549
subst 26548 163 12170 23016 26550
+ 1 161
= 26544 26552
refl 26543
law 26554
subst 26553 343 5 5183 26555
subst 26545 26546 26537 26551 26556
* 9754 1
+ 55 1132
= 26558 26559
spec 5427 127 5428
spec 26560 5 26561
subst 26542 26543 26537 26557 26562
= 26327 1729
= 695 1
= 1 9744
= 9744 1
= 13685 208
refl 10508
law 26569
subst 26568 10507 127 18038 26570
addS 127 0
law 26572
subst 26567 10508 261 26571 26573
refl 9579
law 26575
subst 26566 9579 261 26574 26576
subst 26565 9579 9792 9817 26577
refl 18457
law 26579
subst 26564 261 9792 26578 26580
subst 26539 26540 26537 26563 26581
subst 26538 18457 26537 26582 26580
+ 12170 5
spec 26404 5 26405
= 26442 42
refl 26477
law 26587
subst 26586 163 12170 23016 26588
subst 26533 26584 26537 26585 26589
subst 26533 26537 18457 26583 26590
mp 26532 26536 26591
mp 26447 26531 26592
mp 26373 26441 26593
mp 26336 26367 26594
= 26342 2273
imp 26596 89
all 26597
imp 26598 89
imp 136 26599
imp 6114 26600
* 907 17
+ 26602 1
= 26603 2241
imp 26604 89
all 26605
imp 26606 89
imp 123 26607
imp 6125 26608
all 26609
+ 14244 1
= 26611 163
imp 26612 89
all 26613
imp 26614 89
imp 123 26615
imp 6139 26616
all 26617
all 26618
spec 172 261 3855
spec 26619 17 26620
spec 26610 5 26621
spec 26601 1 26622
mp 987 26623 3855
mp 123 26624 3855
mp 26332 26595 26625
intro 26626
intro 26627
intro 26628
gen 26629
gen 26630
gen 26631
gen 26632
mp 1000 26326 26633
intro 26634
= 51 350
imp 26636 89
all 26637
imp 26638 89
imp 26639 89
imp 348 26640
imp 26641 89
= 51 369
imp 26643 89
all 26644
imp 26645 89
imp 26646 89
imp 367 26647
imp 26648 89
s 12164
+ 26650 1
= 26651 382
imp 26652 89
all 26653
imp 26654 89
+ 387 12164
= 51 26656
imp 26657 89
all 26658
imp 26659 89
imp 26660 89
imp 26655 26661
imp 26662 89
imp 26649 26663
imp 361 26664
all 26665
all 26666
imp 26642 89
imp 26667 26668
imp 26669 89
imp 26670 89
imp 26642 26671
imp 26672 89
imp 26673 89
all 26674
imp 26675 89
spec 980 51 3855
s 10432
= 342 26678
imp 26679 89
all 26680
imp 26681 89
* 1 26678
+ 26683 51
= 51 26684
imp 26685 89
all 26686
imp 26687 89
imp 26688 89
imp 26682 26689
imp 26690 89
* 183 51
s 26692
= 7 26693
imp 26694 89
all 26695
imp 26696 89
* 1 26693
+ 26698 5
= 51 26699
imp 26700 89
all 26701
imp 26702 89
imp 26703 89
imp 26697 26704
imp 26705 89
+ 26413 1
* 380 51
s 26708
= 26707 26709
imp 26710 89
all 26711
imp 26712 89
* 1 26709
+ 26714 12170
= 51 26715
imp 26716 89
all 26717
imp 26718 89
imp 26719 89
imp 26713 26720
imp 26721 89
imp 26706 26722
imp 361 26723
all 26724
all 26725
imp 26691 89
imp 26726 26727
imp 26728 89
imp 26729 89
imp 26691 26730
imp 26731 89
spec 26674 51 3855
+ 341 0
= 26734 26678
spec 26680 0 3855
= 26734 1
= 1 26678
= 26678 1
= 26678 208
refl 26678
law 26741
subst 26740 10432 51 10447 26742
subst 26739 341 5402 5448 26743
subst 26738 26678 5402 26744 26742
+ 5402 0
add0 5402
law 26747
= 26734 7276
refl 26734
law 26750
subst 26749 341 5402 5448 26751
subst 26737 26746 5402 26748 26752
subst 26737 5402 26678 26745 26753
mp 26735 26736 26754
intro 26755
mp 26682 3855 26756
* 0 26678
+ 26758 51
= 51 26759
spec 26686 0 3855
= 1 26759
= 26759 1
+ 0 51
spec 3 51 3855
= 26759 3469
= 26758 1
* 0 5402
spec 49 5402 3855
= 26758 48
refl 26758
law 26771
subst 26770 26678 5402 26744 26772
subst 26767 26768 0 26769 26773
refl 26759
law 26775
subst 26766 26758 0 26774 26776
subst 26763 26764 51 26765 26777
subst 26762 26759 51 26778 26776
mp 26760 26761 26779
intro 26780
mp 26688 26757 26781
intro 26782
mp 26691 3855 26783
= 184 17
imp 26785 89
all 26786
imp 26787 89
spec 196 5 3855
= 799 0
imp 26790 89
all 26791
imp 26792 89
imp 112 4213
imp 26793 26794
spec 5121 0 5122
spec 26795 5 26796
mp 361 26797 3855
mp 5261 26798 5268
mp 26788 26789 26799
intro 26800
dne 26801
intro 26802
intro 26803
gen 26804
gen 26805
mp 26726 3855 26806
mp 26691 26807 26783
intro 26808
mp 26729 26784 26809
intro 26810
mp 26732 26733 26811
intro 26812
mp 26676 26677 26813
intro 26814
gen 26815
mp 983 26635 26816
intro 26817
imp 2039 89
all 26819
imp 26820 89
imp 951 26821
all 26822
imp 2026 89
all 26824
imp 26825 89
ind 951
spec 26824 51 3855
mp 411 26828 3855
intro 26829
mp 26826 26827 26830
imp 14880 89
all 26832
imp 26833 89
spec 26832 58 3855
s 26337
+ 26836 1
= 26837 12403
imp 26838 89
all 26839
imp 26840 89
+ 12408 26337
= 17 26842
imp 26843 89
all 26844
imp 26845 89
imp 26846 89
imp 26841 26847
imp 26848 89
imp 26849 89
imp 14869 26850
imp 26851 89
imp 26852 89
imp 357 26853
imp 26854 89
imp 26855 89
all 26856
imp 26857 89
imp 26858 89
all 26859
imp 26860 89
imp 2053 26861
spec 947 5 3855
spec 26862 1 26863
mp 906 26864 3855
mp 945 26835 26865
intro 26866
mp 26834 3855 26867
intro 26868
gen 26869
mp 950 3855 26870
intro 26871
dne 26872
intro 26873
gen 26874
mp 26823 26831 26875
mp 952 26818 26876
intro 26877
* 697 142
s 26879
+ 26880 1
= 26881 12403
imp 26882 89
all 26883
imp 26884 89
+ 12408 26879
= 17 26886
imp 26887 89
all 26888
imp 26889 89
imp 26890 89
imp 26885 26891
imp 26892 89
imp 26893 89
imp 14869 26894
imp 26895 89
imp 26896 89
imp 357 26897
imp 26898 89
imp 26899 89
all 26900
imp 26901 89
imp 26902 89
all 26903
imp 26904 89
* 907 506
s 26906
+ 26907 1
= 26908 7190
imp 26909 89
all 26910
imp 26911 89
+ 7195 26906
= 17 26913
imp 26914 89
all 26915
imp 26916 89
imp 26917 89
imp 26912 26918
imp 26919 89
imp 26920 89
imp 7187 26921
imp 26922 89
imp 26923 89
imp 357 26924
imp 26925 89
imp 26926 89
all 26927
imp 26928 89
imp 26929 89
all 26930
imp 26931 89
imp 26920 25535
imp 26933 89
imp 26934 89
all 26935
imp 26936 89
imp 26937 89
all 26938
* 261 17
spec 25555 26940 25580
* 1660 646
s 26942
+ 26943 1
= 26944 20703
imp 26945 89
all 26946
imp 26947 89
+ 20708 26942
= 17 26949
imp 26950 89
all 26951
imp 26952 89
imp 26953 89
imp 26948 26954
imp 26955 89
imp 26956 89
imp 20700 26957
imp 26958 89
imp 26959 89
imp 357 26960
imp 26961 89
imp 26962 89
all 26963
imp 26964 89
imp 26965 89
all 26966
imp 26967 89
* 2871 653
s 26969
+ 26970 1
= 26971 2963
imp 26972 89
all 26973
imp 26974 89
+ 2968 26969
= 17 26976
imp 26977 89
all 26978
imp 26979 89
imp 26980 89
imp 26975 26981
imp 26982 89
imp 26983 89
imp 2960 26984
imp 26985 89
imp 26986 89
imp 357 26987
imp 26988 89
imp 26989 89
all 26990
imp 26991 89
imp 26992 89
all 26993
imp 26994 89
= 506 388
imp 26996 89
all 26997
imp 26998 89
imp 26999 89
imp 386 27000
imp 27001 89
imp 20858 27002
imp 20697 27003
all 27004
all 27005
= 127 26949
imp 27007 89
all 27008
imp 27009 89
imp 27010 89
imp 26948 27011
imp 27012 89
imp 27013 89
imp 27006 27014
imp 27015 89
imp 27016 89
imp 25643 27017
imp 27018 89
imp 27019 89
all 27020
imp 27021 89
spec 26993 5 3855
spec 27020 1 3855
= 379 25713
imp 27025 89
all 27026
imp 27027 89
+ 25718 377
= 646 27029
imp 27030 89
all 27031
imp 27032 89
imp 27033 89
imp 27028 27034
imp 27035 89
spec 25768 58 25772
mp 25731 27037 25781
= 20978 25738
imp 27039 89
all 27040
imp 27041 89
+ 25743 18457
= 653 27043
imp 27044 89
all 27045
imp 27046 89
imp 27047 89
imp 27042 27048
imp 27049 89
imp 25797 27050
imp 18255 27051
= 379 25813
imp 27053 89
all 27054
imp 27055 89
+ 25818 377
= 824 27057
imp 27058 89
all 27059
imp 27060 89
imp 27061 89
imp 27056 27062
imp 27063 89
imp 833 27064
imp 2867 27065
all 27066
spec 27067 5 3855
spec 27052 1 27068
mp 1252 27069 3855
mp 25530 27070 25991
mp 27036 27038 27071
intro 27072
mp 1252 27073 26006
mp 395 3855 27074
intro 27075
* 6 17
s 27077
+ 27078 1
= 27079 26014
imp 27080 89
all 27081
imp 27082 89
+ 26019 27077
= 506 27084
imp 27085 89
all 27086
imp 27087 89
imp 27088 89
imp 27083 27089
imp 27090 89
+ 4361 1
= 27092 26030
imp 27093 89
all 27094
imp 27095 89
+ 26035 4360
= 506 27097
imp 27098 89
all 27099
imp 27100 89
imp 27101 89
imp 27096 27102
imp 27103 89
subst 27104 646 1 26227 3855
subst 27091 653 5 26028 27105
mp 395 3855 27106
intro 27107
mp 25711 27076 27108
intro 27109
dne 27110
intro 27111
intro 27112
gen 27113
gen 27114
mp 7187 3855 27115
mp 26920 27116 3855
intro 27117
mp 26923 25709 27118
intro 27119
mp 26926 27024 27120
intro 27121
mp 27022 27023 27122
intro 27123
intro 27124
mp 26933 3855 26251
intro 27126
dne 27127
mp 25534 27125 27128
intro 27129
mp 26920 3855 3855
intro 27131
intro 27132
mp 26933 3855 27133
intro 27134
dne 27135
mp 26920 27130 27136
intro 27137
mp 26934 27138 3855
mp 26995 3855 27139
intro 27140
gen 27141
mp 26936 3855 27142
intro 27143
dne 27144
mp 26968 3855 27145
intro 27146
gen 27147
mp 26939 26941 27148
intro 27149
dne 27150
intro 27151
mp 896 3855 26281
intro 27153
dne 27154
mp 813 27152 27155
intro 27156
mp 894 3855 3855
intro 27158
intro 27159
mp 896 3855 27160
intro 27161
dne 27162
mp 894 27157 27163
intro 27164
mp 897 3855 3855
intro 27166
intro 27167
mp 899 3855 27168
intro 27169
dne 27170
mp 897 27165 27171
intro 27172
mp 899 3855 21246
intro 27174
dne 27175
mp 357 27173 27176
intro 27177
mp 900 27178 3855
mp 26932 3855 27179
intro 27180
gen 27181
mp 902 3855 27182
intro 27183
dne 27184
mp 26905 3855 27185
intro 27186
gen 27187
mp 905 3855 27188
intro 27189
dne 27190
intro 27191
gen 27192
gen 27193
mp 948 26878 27194
intro 27195
s 10330
= 7 27197
imp 27198 89
all 27199
imp 27200 89
* 1 27197
+ 27202 5
= 824 27203
imp 27204 89
all 27205
imp 27206 89
imp 27207 89
imp 27201 27208
imp 27209 89
imp 27210 89
all 27211
imp 866 89
all 27213
imp 27214 89
= 1614 369
imp 27216 89
all 27217
imp 27218 89
imp 27219 89
imp 367 27220
imp 27221 89
imp 27222 89
all 27223
imp 27224 89
all 27225
spec 480 646 3855
spec 27226 506 27227
spec 27215 5 27228
= 184 27197
imp 27230 89
all 27231
imp 27232 89
+ 27202 17
= 824 27234
imp 27235 89
all 27236
imp 27237 89
imp 27238 89
imp 27233 27239
imp 27240 89
* 695 824
s 27242
= 7 27243
imp 27244 89
all 27245
imp 27246 89
* 1 27243
+ 27248 5
= 857 27249
imp 27250 89
all 27251
imp 27252 89
imp 27253 89
imp 27247 27254
imp 27255 89
* 695 646
s 27257
= 184 27258
imp 27259 89
all 27260
imp 27261 89
* 1 27258
+ 27263 17
= 653 27264
imp 27265 89
all 27266
imp 27267 89
imp 27268 89
imp 27262 27269
imp 27270 89
= 7 27258
imp 27272 89
all 27273
imp 27274 89
+ 27263 5
= 653 27276
imp 27277 89
all 27278
imp 27279 89
imp 27280 89
imp 27275 27281
imp 27282 89
imp 27283 119
imp 27271 27284
* 697 653
s 27286
= 184 27287
imp 27288 89
all 27289
imp 27290 89
* 1 27287
+ 27292 17
= 824 27293
imp 27294 89
all 27295
imp 27296 89
imp 27297 89
imp 27291 27298
imp 27299 89
= 7 27287
imp 27301 89
all 27302
imp 27303 89
+ 27292 5
= 824 27305
imp 27306 89
all 27307
imp 27308 89
imp 27309 89
imp 27304 27310
imp 27311 89
imp 27312 119
imp 27300 27313
all 27314
* 261 824
s 27316
= 184 27317
imp 27318 89
all 27319
imp 27320 89
* 1 27317
+ 27322 17
= 857 27323
imp 27324 89
all 27325
imp 27326 89
imp 27327 89
imp 27321 27328
imp 27329 89
= 7 27317
imp 27331 89
all 27332
imp 27333 89
+ 27322 5
= 857 27335
imp 27336 89
all 27337
imp 27338 89
imp 27339 89
imp 27334 27340
imp 27341 89
imp 27342 119
imp 27330 27343
all 27344
all 27345
= 1614 600
imp 27347 89
all 27348
imp 27349 89
imp 27350 89
imp 598 27351
imp 27352 89
= 1614 751
imp 27354 89
all 27355
imp 27356 89
imp 27357 89
imp 750 27358
imp 27359 89
imp 27360 119
imp 27353 27361
all 27362
all 27363
all 27364
spec 764 506 3855
spec 27365 142 27366
spec 27346 17 27367
spec 27315 1 27368
spec 27285 5 27369
= 696 506
imp 27371 89
all 27372
imp 27373 89
imp 27256 27283
imp 27374 27375
imp 817 25859
all 27377
spec 27378 17 3855
spec 27376 1 27379
mp 4275 27380 3855
mp 27210 27381 3855
mp 20976 27370 27382
mp 21142 27383 3855
subst 27256 1 5 27384 3855
mp 27241 3855 27385
intro 27386
gen 27387
mp 27212 27229 27388
intro 27389
dne 27390
intro 27391
intro 27392
intro 27393
gen 27394
gen 27395
gen 27396
gen 27397
gen 27398
gen 27399
gen 27400
mp 891 27196 27401
intro 27402
imp 505 447
imp 253 27404
all 27405
+ 506 17
+ 27407 1
= 27408 5
imp 27409 89
all 27410
imp 27411 89
imp 27412 89
imp 27406 27413
imp 27414 89
imp 27415 89
imp 253 27416
imp 27417 89
imp 27418 89
all 27419
+ 646 127
+ 27421 1
= 27422 5
imp 27423 89
all 27424
imp 27425 89
imp 27426 89
imp 450 27427
imp 27428 89
imp 27429 89
imp 253 27430
imp 27431 89
imp 27432 89
all 27433
imp 27434 89
spec 460 128 3855
spec 27435 5 27436
imp 866 376
imp 1073 27438
all 27439
all 27440
imp 27441 89
imp 1488 27442
imp 27443 89
imp 27444 89
all 27445
imp 27446 89
imp 27447 89
all 27448
imp 27449 89
imp 833 784
imp 817 27451
all 27452
all 27453
imp 27454 89
all 27455
imp 21688 447
imp 253 27457
all 27458
imp 866 784
imp 1073 27460
all 27461
all 27462
imp 27463 89
all 27464
imp 27465 89
imp 18420 27466
imp 27459 27467
imp 253 27468
imp 25858 784
imp 645 27470
all 27471
all 27472
imp 27473 89
all 27474
imp 27475 89
imp 21775 27476
imp 450 27477
imp 253 27478
all 27479
= 1816 655
imp 27481 89
all 27482
imp 27483 89
imp 27484 89
imp 652 27485
imp 27486 89
imp 27487 784
imp 645 27488
all 27489
all 27490
imp 27491 89
all 27492
imp 27493 89
imp 11919 27494
imp 450 27495
imp 253 27496
all 27497
all 27498
spec 797 142 3855
spec 27499 127 27500
spec 27480 17 27501
spec 27469 1 27502
mp 253 27503 3855
mp 27406 27504 3855
= 1708 27407
imp 27506 89
all 27507
imp 27508 89
= 1808 27421
imp 27510 89
all 27511
imp 27512 89
imp 27426 18420
imp 27513 27514
imp 123 21775
imp 21739 27516
all 27517
spec 140 142 3855
spec 27518 5070 27519
spec 27515 1 27520
= 5070 5070
spec 27507 5 3855
refl 5070
law 27524
mp 27522 27523 27525
intro 27526
mp 27509 27521 27527
mp 27412 27528 3855
mp 13863 27505 27529
imp 25858 376
imp 1252 27531
all 27532
all 27533
imp 27534 89
imp 3342 27535
imp 27536 89
imp 27537 89
all 27538
imp 27539 89
imp 27540 89
all 27541
imp 27542 89
= 696 26836
imp 27544 89
all 27545
imp 27546 89
* 1 26836
+ 27548 142
= 5 27549
imp 27550 89
all 27551
imp 27552 89
imp 27553 89
imp 27547 27554
imp 27555 89
= 142 25523
imp 27557 89
all 27558
imp 27559 89
imp 27560 89
imp 25521 27561
imp 27562 89
= 127 25523
imp 27564 89
all 27565
imp 27566 89
imp 27567 89
imp 25521 27568
imp 27569 89
imp 27563 27570
imp 1073 27571
all 27572
all 27573
imp 27574 89
imp 27556 27575
imp 27576 89
imp 27577 89
all 27578
imp 21688 558
imp 253 27580
all 27581
imp 18424 631
imp 253 27583
all 27584
* 907 142
s 27586
= 184 27587
imp 27588 89
all 27589
imp 27590 89
* 1 27587
+ 27592 17
= 5 27593
imp 27594 89
all 27595
imp 27596 89
imp 27597 89
imp 27591 27598
imp 27599 89
= 506 655
imp 27601 89
all 27602
imp 27603 89
imp 27604 89
imp 652 27605
imp 27606 89
imp 27607 669
imp 1252 27608
all 27609
all 27610
imp 27611 89
imp 27600 27612
imp 27613 89
imp 27614 89
all 27615
imp 27616 89
imp 443 27617
imp 27585 27618
imp 304 27619
imp 443 510
imp 253 27621
all 27622
= 5 21135
imp 27624 89
all 27625
imp 27626 89
imp 27627 89
imp 21134 27628
imp 27629 89
= 646 826
imp 27631 89
all 27632
imp 27633 89
imp 27634 89
imp 823 27635
imp 27636 89
= 127 826
imp 27638 89
all 27639
imp 27640 89
imp 27641 89
imp 823 27642
imp 27643 89
imp 27637 27644
imp 645 27645
all 27646
all 27647
imp 27648 89
imp 27630 27649
imp 27650 89
imp 27651 89
all 27652
imp 27653 89
imp 505 27654
imp 27623 27655
imp 501 27656
all 27657
spec 685 1 3855
spec 684 5 27659
spec 27658 127 27660
spec 27620 17 27661
mp 331 27662 3855
mp 27582 27663 3855
= 27422 17
imp 27665 89
all 27666
imp 27667 89
= 128 27421
imp 27669 89
all 27670
imp 27671 89
+ 653 142
= 143 27673
imp 27674 89
all 27675
imp 27676 89
+ 27673 1
= 27678 5
imp 27679 89
all 27680
imp 27681 89
imp 27682 769
imp 27677 27683
spec 13866 27407 13867
spec 27684 5 27685
= 11186 27407
spec 27670 506 3855
spec 10502 506 10503
mp 27687 27688 27689
intro 27690
mp 27672 27686 27691
mp 27668 27692 3855
mp 132 27664 27693
imp 25881 376
imp 1656 27695
all 27696
all 27697
imp 27698 89
imp 11409 27699
imp 27700 89
imp 27701 89
all 27702
imp 27703 89
imp 27704 89
all 27705
imp 27706 89
spec 27705 1 3855
imp 866 27570
imp 1073 27709
all 27710
all 27711
imp 27712 89
imp 27556 27713
imp 27714 89
spec 27538 17 3855
mp 27556 3855 3855
= 506 25790
imp 27718 89
all 27719
imp 27720 89
imp 27721 89
imp 25788 27722
imp 27723 89
= 142 25790
imp 27725 89
all 27726
imp 27727 89
imp 27728 89
imp 25788 27729
imp 27730 89
imp 27724 27731
imp 9264 27732
= 506 826
imp 27734 89
all 27735
imp 27736 89
imp 27737 89
imp 823 27738
imp 27739 89
imp 27637 27740
imp 1656 27741
all 27742
spec 27743 5 3855
spec 27733 1 27744
mp 1073 27745 3855
* 261 857
s 27747
= 7 27748
imp 27749 89
all 27750
imp 27751 89
* 1 27748
+ 27753 5
= 1614 27754
imp 27755 89
all 27756
imp 27757 89
imp 27758 89
imp 27752 27759
imp 27760 89
imp 27761 27724
imp 9264 27762
imp 25881 27637
imp 1656 27764
all 27765
spec 27766 5 3855
spec 27763 1 27767
mp 1073 27768 3855
mp 866 27769 3855
mp 27563 27746 27770
intro 27771
intro 27772
gen 27773
gen 27774
mp 27712 27717 27775
intro 27776
mp 27715 27716 27777
intro 27778
mp 27540 27708 27779
intro 27780
intro 27781
mp 27574 3855 3855
intro 27783
intro 27784
mp 27576 3855 27785
intro 27786
dne 27787
mp 27574 27782 27788
intro 27789
intro 27717
intro 27791
mp 27576 3855 27792
intro 27793
dne 27794
mp 27556 27790 27795
intro 27796
mp 27577 27797 3855
mp 27707 3855 27798
intro 27799
gen 27800
mp 27579 27694 27801
intro 27802
dne 27803
mp 27543 3855 27804
intro 27805
gen 27806
mp 27456 27530 27807
intro 27808
dne 27809
intro 27810
mp 27412 3855 3855
intro 27812
intro 27813
mp 27414 3855 27814
intro 27815
dne 27816
mp 27412 27811 27817
intro 27818
mp 27406 3855 3855
intro 27820
intro 27821
mp 27414 3855 27822
intro 27823
dne 27824
mp 27406 27819 27825
intro 27826
mp 27415 3855 3855
intro 27828
intro 27829
mp 27417 3855 27830
intro 27831
dne 27832
mp 27415 27827 27833
intro 27834
mp 253 3855 3855
intro 27836
intro 27837
mp 27417 3855 27838
intro 27839
dne 27840
mp 253 27835 27841
intro 27842
mp 27418 27843 3855
mp 27450 3855 27844
intro 27845
gen 27846
mp 27420 27437 27847
intro 27848
dne 27849
gen 27850
gen 27851
gen 27852
gen 27853
mp 850 27403 27854
intro 27855
imp 833 27570
imp 2393 27857
all 27858
all 27859
imp 27860 89
all 27861
imp 27862 89
imp 443 27863
all 27864
spec 27864 5 3855
mp 5061 27866 5277
intro 27867
= 184 695
imp 27869 89
all 27870
imp 27871 89
imp 27872 27857
all 27873
all 27874
imp 27875 89
all 27876
imp 27877 89
imp 283 27878
imp 27864 27879
all 27880
imp 361 785
all 27882
all 27883
imp 27884 89
all 27885
imp 27886 89
imp 5261 27887
ind 27864
= 0 369
imp 27890 89
all 27891
imp 27892 89
imp 27893 89
imp 367 27894
imp 27895 89
imp 25530 27896
imp 361 27897
all 27898
all 27899
spec 27885 0 3855
mp 27900 27901 26806
intro 27902
intro 27903
mp 27888 27889 27904
mp 443 3855 3855
= 184 697
imp 27907 89
all 27908
imp 27909 89
imp 866 669
imp 27910 27911
all 27912
all 27913
imp 27914 89
all 27915
imp 27916 89
imp 25797 89
all 27918
imp 833 89
all 27920
imp 27921 89
= 857 369
imp 27923 89
all 27924
imp 27925 89
imp 27926 89
imp 367 27927
imp 27928 89
imp 27929 89
all 27930
imp 27931 89
all 27932
spec 480 506 3855
spec 27933 142 27934
spec 27922 5 27935
imp 25858 27644
imp 911 27937
all 27938
all 27939
imp 27940 89
all 27941
imp 27942 89
* 695 506
s 27944
= 184 27945
imp 27946 89
all 27947
imp 27948 89
* 1 27945
+ 27950 17
= 5 27951
imp 27952 89
all 27953
imp 27954 89
imp 27955 89
imp 27949 27956
imp 27957 89
imp 27740 27644
imp 817 27959
all 27960
all 27961
imp 27962 89
imp 27958 27963
imp 27964 89
imp 27965 89
all 27966
imp 21688 2444
imp 253 27968
all 27969
* 697 646
s 27971
= 184 27972
imp 27973 89
all 27974
imp 27975 89
* 1 27972
+ 27977 17
= 5 27978
imp 27979 89
all 27980
imp 27981 89
imp 27982 89
imp 27976 27983
imp 27984 89
= 646 859
imp 27986 89
all 27987
imp 27988 89
imp 27989 89
imp 856 27990
imp 27991 89
= 127 859
imp 27993 89
all 27994
imp 27995 89
imp 27996 89
imp 856 27997
imp 27998 89
imp 27992 27999
imp 1073 28000
all 28001
all 28002
imp 28003 89
imp 27985 28004
imp 28005 89
imp 28006 89
all 28007
imp 28008 89
imp 21688 28009
imp 27970 28010
imp 4233 28011
imp 443 2826
imp 253 28013
all 28014
= 5 27234
imp 28016 89
all 28017
imp 28018 89
imp 28019 89
imp 27233 28020
imp 28021 89
= 653 25851
imp 28023 89
all 28024
imp 28025 89
imp 28026 89
imp 25849 28027
imp 28028 89
= 127 25851
imp 28030 89
all 28031
imp 28032 89
imp 28033 89
imp 25849 28034
imp 28035 89
imp 28029 28036
imp 645 28037
all 28038
all 28039
imp 28040 89
imp 28022 28041
imp 28042 89
imp 28043 89
all 28044
imp 28045 89
imp 18424 28046
imp 28015 28047
imp 4624 28048
all 28049
= 824 655
imp 28051 89
all 28052
imp 28053 89
imp 28054 89
imp 652 28055
imp 28056 89
imp 28057 669
imp 645 28058
all 28059
all 28060
imp 28061 89
imp 641 28062
imp 28063 89
imp 28064 89
all 28065
imp 28066 89
imp 443 28067
imp 634 28068
imp 304 28069
all 28070
all 28071
spec 685 5 3855
spec 28072 127 28073
spec 28050 17 28074
spec 28012 1 28075
mp 501 28076 3855
= 8 653
imp 28078 89
all 28079
imp 28080 89
imp 28081 2444
imp 253 28082
spec 28083 1 3855
mp 253 28084 3855
= 143 646
imp 28086 89
all 28087
imp 28088 89
imp 13863 123
imp 17655 28090
spec 139 127 3862
spec 28091 506 28092
mp 505 28093 3855
mp 28089 28094 3855
mp 18424 28085 28095
intro 28096
intro 28097
gen 28098
mp 513 28077 28099
= 2556 142
imp 28101 89
all 28102
imp 28103 89
imp 11919 123
imp 25998 28105
spec 139 646 3862
spec 28106 127 28107
* 695 653
s 28109
= 7 28110
imp 28111 89
all 28112
imp 28113 89
* 1 28110
+ 28115 5
= 824 28116
imp 28117 89
all 28118
imp 28119 89
imp 28120 89
imp 28114 28121
imp 28122 89
= 8 824
imp 28124 89
all 28125
imp 28126 89
imp 28123 28127
= 8 857
imp 28129 89
all 28130
imp 28131 89
imp 866 28132
all 28133
= 8 1614
imp 28135 89
all 28136
imp 28137 89
imp 27222 28138
all 28139
all 28140
spec 690 646 3855
spec 28141 506 28142
spec 28134 17 28143
spec 28128 1 28144
mp 25797 28145 3855
mp 28081 28108 28146
mp 28104 28147 3855
mp 505 28100 28148
imp 25881 27999
imp 12397 28150
all 28151
all 28152
imp 28153 89
all 28154
imp 28155 89
spec 28154 1 3855
imp 6939 89
= 799 653
imp 28159 89
all 28160
imp 28161 89
= 646 27335
imp 28163 89
all 28164
imp 28165 89
imp 28166 89
imp 27334 28167
imp 28168 89
= 142 27335
imp 28170 89
all 28171
imp 28172 89
imp 28173 89
imp 27334 28174
imp 28175 89
imp 28169 28176
imp 28162 28177
= 506 25851
imp 28179 89
all 28180
imp 28181 89
imp 28182 89
imp 25849 28183
imp 28184 89
imp 28029 28185
imp 1252 28186
all 28187
spec 28188 5 3855
spec 28178 1 28189
mp 817 28190 3855
* 261 1614
s 28192
= 7 28193
imp 28194 89
all 28195
imp 28196 89
* 1 28193
+ 28198 5
= 1816 28199
imp 28200 89
all 28201
imp 28202 89
imp 28203 89
imp 28197 28204
imp 28205 89
imp 28206 28169
imp 28162 28207
imp 25905 28029
imp 1252 28209
all 28210
spec 28211 5 3855
spec 28208 1 28212
mp 817 28213 3855
mp 25858 28214 3855
mp 27740 28191 28215
intro 28216
spec 26000 506 26001
spec 5616 506 5617
mp 911 28219 3855
mp 17660 28218 28220
mp 28158 28221 3855
mp 817 28217 28222
mp 27644 3855 28223
intro 28224
* 6 824
s 28226
= 184 28227
imp 28228 89
all 28229
imp 28230 89
* 1 28227
+ 28232 17
= 142 28233
imp 28234 89
all 28235
imp 28236 89
imp 28237 89
imp 28231 28238
imp 28239 89
subst 1163 5 506 3855 5317
* 907 857
s 28242
= 7 28243
imp 28244 89
all 28245
imp 28246 89
* 1 28243
+ 28248 5
= 1614 28249
imp 28250 89
all 28251
imp 28252 89
imp 28253 89
imp 28247 28254
imp 28255 89
* 1660 824
s 28257
= 7 28258
imp 28259 89
all 28260
imp 28261 89
* 1 28258
+ 28263 5
= 142 28264
imp 28265 89
all 28266
imp 28267 89
imp 28268 89
imp 28262 28269
imp 28270 89
= 696 28243
imp 28272 89
all 28273
imp 28274 89
+ 28248 142
= 1614 28276
imp 28277 89
all 28278
imp 28279 89
imp 28280 89
imp 28275 28281
imp 28282 89
* 1660 1614
s 28284
= 3330 28285
imp 28286 89
all 28287
imp 28288 89
* 1 28285
+ 28290 506
= 1816 28291
imp 28292 89
all 28293
imp 28294 89
imp 28295 89
imp 28289 28296
imp 28297 89
= 7 28285
imp 28299 89
all 28300
imp 28301 89
+ 28290 5
= 1816 28303
imp 28304 89
all 28305
imp 28306 89
imp 28307 89
imp 28302 28308
imp 28309 89
imp 28310 6292
imp 28298 28311
* 2871 1816
s 28313
= 184 28314
imp 28315 89
all 28316
imp 28317 89
* 1 28314
+ 28319 17
= 2563 28320
imp 28321 89
all 28322
imp 28323 89
imp 28324 89
imp 28318 28325
imp 28326 89
= 7 28314
imp 28328 89
all 28329
imp 28330 89
+ 28319 5
= 2563 28332
imp 28333 89
all 28334
imp 28335 89
imp 28336 89
imp 28331 28337
imp 28338 89
imp 28339 119
imp 28327 28340
all 28341
* 261 2563
s 28343
= 184 28344
imp 28345 89
all 28346
imp 28347 89
* 1 28344
+ 28349 17
= 3951 28350
imp 28351 89
all 28352
imp 28353 89
imp 28354 89
imp 28348 28355
imp 28356 89
= 7 28344
imp 28358 89
all 28359
imp 28360 89
+ 28349 5
= 3951 28362
imp 28363 89
all 28364
imp 28365 89
imp 28366 89
imp 28361 28367
imp 28368 89
imp 28369 119
imp 28357 28370
all 28371
all 28372
= 4340 600
imp 28374 89
all 28375
imp 28376 89
imp 28377 89
imp 598 28378
imp 28379 89
= 4340 751
imp 28381 89
all 28382
imp 28383 89
imp 28384 89
imp 750 28385
imp 28386 89
imp 28387 119
imp 28380 28388
all 28389
all 28390
all 28391
spec 764 857 3855
spec 28392 824 28393
spec 28373 506 28394
spec 28342 127 28395
spec 28312 1 28396
mp 28283 28397 3855
mp 28256 28398 3855
subst 28271 127 1 28399 3855
intro 28400
* 6 1614
s 28402
= 184 28403
imp 28404 89
all 28405
imp 28406 89
* 1 28403
+ 28408 17
= 1816 28409
imp 28410 89
all 28411
imp 28412 89
imp 28413 89
imp 28407 28414
imp 28415 89
refl 506
law 28417
subst 2827 506 5 28241 28418
subst 28416 5 506 28419 3855
mp 28256 28401 28420
subst 28240 506 5 28241 28421
mp 27644 3855 28422
intro 28423
mp 28158 28225 28424
intro 28425
dne 28426
intro 28427
intro 28428
gen 28429
gen 28430
mp 27940 28157 28431
intro 28432
intro 28433
mp 27962 3855 3855
intro 28435
intro 28436
mp 27964 3855 28437
intro 28438
dne 28439
mp 27962 28434 28440
intro 28441
mp 27958 3855 3855
intro 28443
intro 28444
mp 27964 3855 28445
intro 28446
dne 28447
mp 27958 28442 28448
intro 28449
mp 27965 28450 3855
mp 28156 3855 28451
intro 28452
gen 28453
mp 27967 28149 28454
intro 28455
dne 28456
mp 27943 3855 28457
intro 28458
gen 28459
mp 27919 27936 28460
intro 28461
dne 28462
mp 27917 3855 28463
intro 28464
gen 28465
mp 27862 27906 28466
intro 28467
dne 28468
intro 28469
mp 283 3866 3855
mp 443 28470 28471
intro 28472
intro 28473
gen 28474
mp 27881 27905 28475
mp 27865 27868 28476
intro 28477
intro 28478
intro 28479
gen 28480
gen 28481
gen 28482
gen 28483
mp 798 27856 28484
intro 28485
+ 608 5
= 28487 506
imp 28488 89
all 28489
imp 28490 89
imp 28491 89
imp 750 28492
imp 28493 89
+ 608 17
= 28495 506
imp 28496 89
all 28497
imp 28498 89
imp 28499 89
imp 598 28500
imp 28501 89
= 799 27945
imp 28503 89
all 28504
imp 28505 89
* 27945 1
+ 28507 127
= 28508 646
imp 28509 89
all 28510
imp 28511 89
imp 28512 89
imp 28506 28513
imp 28514 89
= 7 27945
imp 28516 89
all 28517
imp 28518 89
+ 28507 5
= 28520 646
imp 28521 89
all 28522
imp 28523 89
imp 28524 89
imp 28519 28525
imp 28526 89
imp 28527 2351
imp 28515 28528
* 27972 1
+ 28530 17
= 28531 653
imp 28532 89
all 28533
imp 28534 89
imp 28535 89
imp 27976 28536
imp 28537 89
= 7 27972
imp 28539 89
all 28540
imp 28541 89
+ 28530 5
= 28543 653
imp 28544 89
all 28545
imp 28546 89
imp 28547 89
imp 28542 28548
imp 28549 89
imp 28550 119
imp 28538 28551
all 28552
= 721 824
imp 28554 89
all 28555
imp 28556 89
imp 28557 89
imp 720 28558
imp 28559 89
= 267 824
imp 28561 89
all 28562
imp 28563 89
imp 28564 89
imp 265 28565
imp 28566 89
imp 28567 119
imp 28560 28568
all 28569
all 28570
spec 740 142 3855
spec 28571 362 28572
spec 28553 5 28573
spec 28529 1 28574
+ 27950 5
= 646 28576
imp 28577 89
all 28578
imp 28579 89
imp 28580 89
imp 28519 28581
imp 28582 89
imp 28583 28527
* 648 1
+ 28585 5
= 28586 653
imp 28587 89
all 28588
imp 28589 89
imp 28590 89
imp 652 28591
imp 28592 89
imp 662 28593
all 28594
= 824 369
imp 28596 89
all 28597
imp 28598 89
imp 28599 89
imp 367 28600
imp 28601 89
= 463 824
imp 28603 89
all 28604
imp 28605 89
imp 28606 89
imp 367 28607
imp 28608 89
imp 28602 28609
all 28610
all 28611
spec 745 142 3855
spec 28612 127 28613
spec 28595 17 28614
spec 28584 5 28615
mp 607 28616 3855
mp 28502 28575 28617
spec 28584 1 28615
mp 758 28619 3855
mp 28494 28618 28620
intro 28621
intro 28622
gen 28623
gen 28624
gen 28625
gen 28626
gen 28627
mp 765 28486 28628
intro 28629
mp 367 3855 3855
intro 28631
intro 28632
mp 375 3855 28633
intro 28634
dne 28635
mp 367 3855 28636
mp 373 3855 3855
intro 28638
intro 28639
mp 375 3855 28640
intro 28641
dne 28642
spec 28497 1 3855
* 566 5
+ 28645 17
= 28646 1
subst 2899 142 369 3855 18550
= 28646 42
= 608 599
spec 66 363 3855
spec 28650 1 28651
refl 463
law 28653
subst 28649 462 368 28652 28654
subst 28647 369 142 28648 28655
mp 464 28644 28656
intro 28657
mp 28499 3855 28658
intro 28659
gen 28660
mp 372 28643 28661
intro 28662
dne 28663
mp 467 28637 28664
intro 28665
intro 28666
gen 28667
gen 28668
gen 28669
gen 28670
mp 746 28630 28671
intro 28672
imp 707 89
all 28674
+ 702 17
= 703 28676
= 9814 3397
imp 28678 21611
spec 18542 17 18543
spec 28679 702 28680
+ 20741 142
= 28682 1
+ 20729 127
+ 20741 127
= 28684 28685
= 799 697
imp 28687 89
all 28688
imp 28689 89
= 696 907
imp 28691 89
all 28692
imp 28693 89
+ 1093 127
= 28695 646
+ 20729 142
= 28697 646
imp 28698 219
imp 28696 28699
imp 28694 28700
= 3330 1660
imp 28702 89
all 28703
imp 28704 89
+ 1256 142
= 28706 653
* 907 1
+ 28708 506
= 28709 653
imp 28710 219
imp 28707 28711
imp 28705 28712
all 28713
= 6121 2871
imp 28715 89
all 28716
imp 28717 89
+ 1661 506
= 28719 824
* 1660 1
+ 28721 17
= 28722 824
imp 28723 219
imp 28720 28724
imp 28718 28725
all 28726
all 28727
= 696 3479
imp 28729 89
all 28730
imp 28731 89
+ 2872 127
= 28733 857
* 2871 1
+ 28735 17
= 28736 857
imp 28737 219
imp 28734 28738
imp 28732 28739
all 28740
all 28741
all 28742
all 18473
spec 715 506 3855
spec 28744 142 28745
spec 28743 17 28746
spec 28728 127 28747
spec 28714 1 28748
spec 28701 5 28749
mp 28690 28750 3855
mp 707 28751 3855
mp 704 28752 3855
mp 123 5857 28753
= 3330 907
imp 28755 89
all 28756
imp 28757 89
= 28682 646
= 28684 646
imp 28760 443
imp 28759 28761
imp 28758 28762
= 6121 1660
imp 28764 89
all 28765
imp 28766 89
+ 1256 506
= 28768 653
+ 28708 142
= 28770 653
imp 28771 219
imp 28769 28772
imp 28767 28773
all 28774
= 6135 2871
imp 28776 89
all 28777
imp 28778 89
+ 1661 646
= 28780 824
imp 28781 28724
imp 28779 28782
all 28783
all 28784
spec 28743 127 28746
spec 28785 17 28786
spec 28775 5 28787
spec 28763 1 28788
mp 701 28789 3855
mp 704 28790 3855
mp 707 28791 3855
mp 219 28754 28792
subst 1163 5 1 28793 5317
subst 3608 1 5 28794 5574
refl 28676
law 28796
subst 28686 5 1 28795 28797
= 1 28695
refl 706
law 28800
subst 28799 706 506 3855 28801
subst 9113 706 28676 28798 28802
subst 28683 506 28676 28803 3855
mp 28677 28681 28804
mp 12855 3855 28805
intro 28806
gen 28807
mp 28675 3855 28808
intro 28809
dne 28810
mp 37 3855 28811
intro 28812
gen 28813
mp 724 3855 28814
intro 28815
dne 28816
intro 28817
mp 732 3855 3855
intro 28819
intro 28820
mp 734 3855 28821
intro 28822
dne 28823
mp 732 28818 28824
intro 28825
mp 265 3855 3855
intro 28827
intro 28828
mp 734 3855 28829
intro 28830
dne 28831
mp 265 28826 28832
intro 28833
mp 735 28834 3855
intro 28835
mp 725 3855 3855
intro 28837
intro 28838
mp 727 3855 28839
intro 28840
dne 28841
mp 725 28836 28842
intro 28843
mp 720 3855 3855
intro 28845
intro 28846
mp 727 3855 28847
intro 28848
dne 28849
mp 720 28844 28850
intro 28851
mp 728 28852 3855
intro 28853
intro 28854
gen 28855
gen 28856
gen 28857
gen 28858
mp 741 28673 28859
intro 28860
s 28682
+ 28862 1
= 28863 28682
imp 28864 89
all 28865
imp 28866 89
spec 196 703 3855
+ 28695 1
= 28869 28682
imp 28870 89
all 28871
imp 28872 89
= 28863 28695
imp 28874 89
all 28875
imp 28876 89
+ 21172 506
s 28878
+ 28879 1
+ 26602 142
= 28880 28881
imp 28882 89
all 28883
imp 28884 89
+ 28881 1
= 28886 5
imp 28887 89
all 28888
imp 28889 89
= 28880 5
imp 28891 89
all 28892
imp 28893 89
imp 28890 28894
imp 28885 28895
* 1660 142
+ 28897 646
s 28898
+ 28899 1
= 28900 17
imp 28901 89
all 28902
imp 28903 89
= 28900 5
imp 28905 89
all 28906
imp 28907 89
imp 123 28908
imp 28904 28909
all 28910
s 703
spec 140 28912 3855
spec 28911 706 28913
spec 28896 703 28914
+ 20741 697
+ 28916 1
= 28917 28695
imp 28918 89
all 28919
imp 28920 89
= 28863 28916
imp 28922 89
all 28923
imp 28924 89
+ 21172 907
= 28880 28926
imp 28927 89
all 28928
imp 28929 89
+ 28926 1
= 28931 5
imp 28932 89
all 28933
imp 28934 89
imp 28935 28894
imp 28930 28936
+ 702 695
spec 28911 28938 28913
spec 28937 706 28939
+ 20741 695
+ 28941 1
= 28942 28916
imp 28943 89
all 28944
imp 28945 89
= 28863 28941
imp 28947 89
all 28948
imp 28949 89
+ 21172 697
= 28880 28951
imp 28952 89
all 28953
imp 28954 89
+ 28951 1
= 28956 5
imp 28957 89
all 28958
imp 28959 89
imp 28960 28894
imp 28955 28961
+ 702 261
spec 28911 28963 28913
spec 28962 28938 28964
= 28912 28963
= 28862 1
imp 28967 28894
spec 125 28912 3855
spec 28968 28963 28969
= 1 28941
addS 702 127
law 28972
refl 28963
law 28974
subst 28971 28963 28912 28973 28975
mp 28966 28970 28976
mp 28950 28965 28977
+ 20741 1
= 28979 20741
imp 28980 89
all 28981
imp 28982 89
+ 21172 1
= 28984 21172
imp 28985 89
all 28986
imp 28987 89
+ 21172 5
= 28956 28989
imp 28990 89
all 28991
imp 28992 89
imp 18606 28993
imp 28988 28994
+ 28897 1
= 28996 28897
imp 28997 89
all 28998
imp 28999 89
+ 28897 17
+ 29001 1
+ 28897 5
= 29002 29003
imp 29004 89
all 29005
imp 29006 89
imp 123 29007
imp 29000 29008
all 29009
+ 26166 1
= 29011 127
imp 29012 89
all 29013
imp 29014 89
+ 26166 17
+ 29016 1
= 29017 150
imp 29018 89
all 29019
imp 29020 89
imp 123 29021
imp 29015 29022
all 29023
all 29024
spec 159 702 3855
spec 29025 702 29026
spec 29010 261 29027
spec 28995 695 29028
spec 107 702 3855
mp 28983 29029 29030
mp 701 29031 3855
mp 28946 28978 29032
mp 28925 28940 29033
+ 1093 1
= 29035 28695
imp 29036 89
all 29037
imp 29038 89
= 28917 1093
imp 29040 89
all 29041
imp 29042 89
= 28931 26602
imp 29044 89
all 29045
imp 29046 89
= 26603 5
imp 29048 89
all 29049
imp 29050 89
imp 29051 28935
imp 29047 29052
+ 28897 1660
+ 29054 1
= 29055 17
imp 29056 89
all 29057
imp 29058 89
= 29055 5
imp 29060 89
all 29061
imp 29062 89
imp 123 29063
imp 29059 29064
all 29065
spec 140 28938 3855
spec 29066 705 29067
spec 29053 706 29068
* 697 183
+ 29070 1
= 29071 1093
imp 29072 89
all 29073
imp 29074 89
= 28917 29070
imp 29076 89
all 29077
imp 29078 89
* 907 261
= 28931 29080
imp 29081 89
all 29082
imp 29083 89
+ 29080 1
= 29085 5
imp 29086 89
all 29087
imp 29088 89
imp 29089 28935
imp 29084 29090
* 695 6
spec 29066 29092 29067
spec 29091 705 29093
= 28938 29092
= 28916 1
imp 29096 28935
spec 125 28938 3855
spec 29097 29092 29098
= 1 29070
mulS 695 5
law 29101
refl 29092
law 29103
subst 29100 29092 28938 29102 29104
mp 29095 29099 29105
mp 29079 29094 29106
= 29085 1256
imp 29108 89
all 29109
imp 29110 89
imp 4213 29111
imp 12965 29112
= 6135 1660
imp 29114 89
all 29115
imp 29116 89
= 26611 1661
imp 29118 89
all 29119
imp 29120 89
imp 123 29121
imp 29117 29122
all 29123
= 10787 127
imp 29125 89
all 29126
imp 29127 89
* 2871 17
+ 29129 1
= 29130 163
imp 29131 89
all 29132
imp 29133 89
imp 123 29134
imp 29128 29135
all 29136
all 29137
spec 172 695 3855
spec 29138 695 29139
spec 29124 6 29140
spec 29113 1 29141
mp 12961 29142 12986
mp 201 29143 3855
mp 29075 29107 29144
mp 29043 29069 29145
= 706 706
spec 29037 17 3855
mp 29147 29148 28801
intro 29149
mp 29039 29146 29150
mp 28921 29034 29151
mp 28877 28915 29152
= 706 703
= 28695 1
imp 29155 28890
spec 125 706 3855
spec 29156 703 29157
= 1 28682
refl 703
law 29160
subst 29159 703 506 3855 29161
subst 29155 506 703 29162 3855
mp 29154 29158 29163
mp 28873 29153 29164
mp 28867 28868 29165
intro 29166
imp 219 89
spec 693 1 3855
spec 692 5 29169
mp 29168 29170 3855
mp 201 29167 29171
intro 29172
dne 29173
intro 29174
intro 29175
intro 29176
gen 29177
gen 29178
gen 29179
gen 29180
gen 29181
gen 29182
mp 716 28861 29183
intro 29184
imp 3608 89
spec 225 1 3855
spec 224 5 29187
mp 219 29188 20147
imp 2351 136
spec 125 5 3855
spec 29190 1 29191
subst 3608 1 5 3855 5574
mp 119 29192 29193
mp 123 3855 29194
intro 29195
mp 29186 29189 29196
intro 29197
gen 29198
gen 29199
mp 694 29185 29200
intro 29201
+ 5 368
= 29203 142
spec 17653 368 3855
* 5 566
+ 17 29206
= 29207 1
spec 5160 368 5161
subst 29208 369 142 28648 29209
mp 29204 29205 29210
intro 29211
mp 17655 3855 29212
intro 29213
gen 29214
mp 372 28643 29215
intro 29216
dne 29217
intro 29218
gen 29219
gen 29220
gen 29221
gen 29222
mp 691 29202 29223
intro 29224
s 18497
* 29226 1
* 27945 17
s 29228
= 29227 29229
imp 29230 89
all 29231
imp 29232 89
imp 308 29233
all 29234
imp 29235 89
all 29236
imp 219 510
imp 253 29238
all 29239
* 6 646
s 29241
* 29242 1
* 25784 17
s 29244
= 29243 29245
imp 29246 89
all 29247
imp 29248 89
imp 283 29249
all 29250
imp 29251 89
all 29252
imp 29253 89
imp 29240 29254
imp 501 29255
spec 580 17 3855
spec 29256 5 29257
mp 304 29258 3855
mp 634 29259 3855
+ 27950 127
= 5 29261
imp 29262 89
all 29263
imp 29264 89
imp 29265 89
imp 28506 29266
imp 29267 89
imp 833 27644
imp 817 29269
all 29270
all 29271
imp 29272 89
imp 29268 29273
imp 29274 89
imp 29275 89
all 29276
imp 29277 89
s 28645
* 565 506
+ 29280 17
* 29279 29281
+ 506 29282
= 29283 600
imp 29284 89
all 29285
imp 29286 89
imp 29287 89
imp 598 29288
imp 29289 89
* 27972 127
s 29291
* 27971 653
+ 29293 142
* 29292 29294
+ 653 29295
= 29296 655
imp 29297 89
all 29298
imp 29299 89
imp 29300 89
imp 652 29301
imp 29302 89
imp 662 29303
imp 645 29304
all 29305
all 29306
imp 29307 89
imp 29290 29308
imp 29309 89
s 462
* 362 142
+ 29312 5
* 29311 29313
+ 142 29314
spec 29276 29315 3855
= 25 565
imp 29317 89
all 29318
imp 29319 89
imp 136 5615
spec 190 5 3855
spec 29321 362 29322
= 143 565
imp 29324 89
all 29325
imp 29326 89
imp 13863 136
imp 18412 29328
imp 123 769
imp 1693 29330
all 29331
spec 140 5 3855
spec 29332 127 29333
spec 29329 362 29334
mp 17570 29335 3855
+ 5204 1
= 29337 565
imp 29338 89
all 29339
imp 29340 89
= 143 5204
imp 29342 89
all 29343
imp 29344 89
* 51 506
= 1708 29346
imp 29347 89
all 29348
imp 29349 89
+ 29346 1
= 29351 5
imp 29352 89
all 29353
imp 29354 89
imp 29355 13863
imp 29350 29356
imp 123 18420
imp 21721 29358
all 29359
spec 140 127 3855
spec 29360 5136 29361
spec 29357 362 29362
= 127 5136
spec 20024 5136 20025
= 1 5204
spec 56 127 3855
refl 5136
law 29368
subst 29366 5136 127 29367 29369
mp 29364 29365 29370
mp 29345 29363 29371
= 143 142
imp 29373 89
all 29374
imp 29375 89
= 29351 702
imp 29377 89
all 29378
imp 29379 89
imp 13863 29380
imp 14900 29381
+ 5125 1
= 29383 1093
imp 29384 89
all 29385
imp 29386 89
imp 123 29387
imp 13047 29388
all 29389
= 29383 163
imp 29391 89
all 29392
imp 29393 89
imp 123 29394
imp 304 29395
all 29396
all 29397
spec 172 51 3855
spec 29398 183 29399
spec 29390 127 29400
spec 29382 127 29401
mp 14896 29402 14909
spec 107 127 3855
mp 29376 29403 29404
mp 29341 29372 29405
mp 29327 29336 29406
mp 29320 29323 29407
mp 598 3855 29408
* 1 29313
+ 29410 142
* 29411 363
+ 29412 5
= 29315 29413
spec 29285 29411 3855
s 608
* 29416 29281
+ 506 29417
* 1 29281
+ 29419 506
* 29420 566
+ 29421 17
= 29418 29422
s 28507
* 27944 646
+ 29425 5
* 29424 29426
+ 646 29427
* 1 29426
+ 29429 646
* 29430 27945
+ 29431 5
= 29428 29432
all 29433
s 28530
* 27971 17
+ 29436 5
* 29435 29437
+ 17 29438
* 1 29437
+ 29440 17
* 29441 27972
+ 29442 5
= 29439 29443
all 29444
all 29445
spec 593 362 3855
spec 29446 142 29447
spec 29434 5 29448
spec 29423 1 29449
mp 29414 29415 29450
intro 29451
mp 29287 29409 29452
intro 29453
mp 29290 3855 29454
= 28585 29295
imp 29456 89
all 29457
imp 29458 89
* 27197 1
= 29460 5
imp 29461 89
all 29462
imp 29463 89
+ 824 5
= 29465 27234
imp 29466 89
all 29467
imp 29468 89
imp 29469 89
imp 27233 29470
imp 29471 89
imp 29464 29472
imp 27241 29473
+ 29425 127
* 29229 29475
= 184 27243
imp 29477 89
all 29478
imp 29479 89
+ 27248 17
= 857 29481
imp 29482 89
all 29483
imp 29484 89
imp 29485 89
imp 29480 29486
imp 29487 89
* 27243 1
= 29489 5
imp 29490 89
all 29491
imp 29492 89
+ 857 5
= 29494 29481
imp 29495 89
all 29496
imp 29497 89
imp 29498 89
imp 29480 29499
imp 29500 89
imp 29493 29501
imp 29488 29502
all 29503
= 184 27748
imp 29505 89
all 29506
imp 29507 89
+ 27753 17
= 1614 29509
imp 29510 89
all 29511
imp 29512 89
imp 29513 89
imp 29508 29514
imp 29515 89
* 27748 1
= 29517 5
imp 29518 89
all 29519
imp 29520 89
+ 1614 5
= 29522 29509
imp 29523 89
all 29524
imp 29525 89
imp 29526 89
imp 29508 29527
imp 29528 89
imp 29521 29529
imp 29516 29530
all 29531
all 29532
= 1816 600
imp 29534 89
all 29535
imp 29536 89
imp 29537 89
imp 598 29538
imp 29539 89
+ 1816 5
= 29541 600
imp 29542 89
all 29543
imp 29544 89
imp 29545 89
imp 598 29546
imp 29547 89
imp 612 29548
imp 29540 29549
all 29550
all 29551
all 29552
spec 626 646 3855
spec 29553 506 29554
spec 29533 5 29555
spec 29504 1 29556
spec 29474 29476 29557
mp 662 29558 3855
= 28585 29292
imp 29560 89
all 29561
imp 29562 89
* 907 653
s 29564
* 29565 142
s 29566
= 29460 29567
imp 29568 89
all 29569
imp 29570 89
* 29567 5
= 29460 29572
imp 29573 89
all 29574
imp 29575 89
imp 29571 29576
= 29489 17
imp 29578 89
all 29579
imp 29580 89
= 29489 69
imp 29582 89
all 29583
imp 29584 89
imp 29581 29585
all 29586
spec 431 29226 3855
spec 29587 29229 29588
spec 29577 29475 29589
* 6 653
s 29591
* 29592 1
= 29593 29567
imp 29594 89
all 29595
imp 29596 89
imp 4237 29597
spec 29598 5 3855
mp 645 29599 3855
mp 29563 29590 29600
mp 29459 29559 29601
intro 29602
intro 29603
gen 29604
gen 29605
mp 29307 29455 29606
intro 29607
mp 29310 29316 29608
intro 29609
mp 29278 3855 29610
intro 29611
gen 29612
mp 29237 29260 29613
intro 29614
dne 29615
intro 29616
intro 29617
intro 29618
gen 29619
gen 29620
gen 29621
gen 29622
mp 686 29225 29623
intro 29624
mp 598 3855 3855
intro 29626
intro 29627
mp 606 3855 29628
intro 29629
dne 29630
mp 598 3855 29631
mp 604 3855 3855
intro 29633
intro 29634
mp 606 3855 29635
intro 29636
dne 29637
= 10627 29261
imp 29639 89
all 29640
imp 29641 89
= 28507 17
imp 29643 89
all 29644
+ 27977 142
= 10629 29646
imp 29647 89
all 29648
imp 29649 89
* 8 27945
+ 29651 127
= 10627 29652
spec 29648 8 3855
* 18 27972
+ 29655 142
= 3397 29656
* 5 27945
+ 29658 127
refl 646
law 29660
subst 2547 646 29659 3855 29661
* 17 27972
+ 29663 142
+ 29664 1
= 29665 29656
* 27972 5
= 1 29667
refl 28507
law 29669
subst 29668 28507 17 3855 29670
subst 1283 17 28507 29671 4031
+ 29664 29667
= 29673 1
* 1 17280
* 5 17280
+ 953 127
+ 29676 29677
+ 5 29678
+ 12451 29679
+ 29675 29680
+ 1 29681
= 1 29656
= 29656 1
+ 29676 953
+ 5 29685
+ 12451 29686
+ 29675 29687
+ 1 29688
+ 29689 127
* 5 13582
* 17 13582
+ 29692 10334
+ 17 29693
+ 1395 29694
+ 29691 29695
+ 5 29696
+ 29697 142
= 29698 1
+ 29688 127
+ 1 29700
+ 29696 142
+ 5 29702
= 29703 8
= 29702 1
+ 29687 127
+ 29675 29706
+ 29695 142
+ 29691 29708
+ 29691 1
= 29709 29710
= 29708 1
+ 29686 127
+ 12451 29713
+ 29694 142
+ 1395 29715
+ 1395 1
= 29716 29717
= 29715 1
+ 29685 127
+ 5 29720
+ 29693 142
+ 17 29722
= 29723 25
+ 29693 1
+ 10334 1
+ 29692 29726
= 29725 29727
* 127 13588
+ 29729 5
+ 29730 1
+ 29729 8
= 29731 29732
all 29733
spec 23 29676 3855
spec 29734 953 29735
spec 29728 127 29736
refl 29721
law 29738
subst 29724 29720 29678 29737 29739
+ 29694 1
+ 17 29725
= 29741 29742
spec 8394 29685 8395
spec 29743 127 29744
subst 29719 29721 29679 29740 29745
refl 29714
law 29747
subst 29718 29713 29679 29746 29748
+ 29695 1
+ 1395 29741
= 29750 29751
+ 19202 5
+ 29753 1
+ 19202 8
= 29754 29755
all 29756
spec 23 12451 3855
spec 29757 29686 29758
spec 29752 127 29759
subst 29712 29714 29680 29749 29760
refl 29707
law 29762
subst 29711 29706 29680 29761 29763
+ 29696 1
+ 29691 29750
= 29765 29766
* 17 13588
+ 29768 5
+ 29769 1
+ 29768 8
= 29770 29771
all 29772
spec 23 29675 3855
spec 29773 29687 29774
spec 29767 127 29775
subst 29705 29707 29681 29764 29776
refl 29701
law 29778
subst 29704 29700 29681 29777 29779
+ 29697 1
+ 5 29765
= 29781 29782
spec 22 29688 8330
spec 29783 127 29784
subst 29699 29701 29682 29780 29785
= 29656 9814
= 29655 1
+ 17280 506
+ 51 29789
* 13 29790
+ 13582 646
+ 51 29792
* 5013 29793
= 29794 1
+ 29675 12451
+ 1 29796
+ 29797 29686
+ 29691 1395
+ 5 29799
+ 29800 29694
= 29801 1
+ 29796 29686
+ 1 29803
+ 29799 29694
+ 5 29805
= 29806 8
+ 29799 1
+ 29691 29717
= 29808 29809
spec 29773 12451 29774
spec 29810 29686 29811
refl 29804
law 29813
subst 29807 29803 29688 29812 29814
+ 29800 1
+ 5 29808
= 29816 29817
spec 22 29796 8330
spec 29818 29686 29819
subst 29802 29804 29689 29815 29820
* 1 29790
* 5 29790
+ 29822 29823
* 5 29793
* 17 29793
+ 29825 29826
= 29827 1
+ 29797 29823
+ 29800 29826
= 29830 29816
= 29826 1
* 5 51
* 5 29789
+ 29833 29834
* 17 29792
+ 10405 29836
= 29837 1
+ 5 29834
+ 17 29836
= 29840 25
+ 13582 1
* 17 29842
+ 29692 70
= 29843 29844
* 127 8
+ 163 420
= 29846 29847
all 29848
spec 74 5 3855
spec 29849 17280 29850
spec 29845 506 29851
refl 29839
law 29853
subst 29841 29834 29685 29852 29854
+ 1 29836
= 29837 29856
refl 29835
law 29858
subst 29857 29833 5 23494 29859
subst 29838 29839 29686 29855 29860
* 17 249
+ 10405 70
= 29862 29863
spec 29849 51 29850
spec 29864 29789 29865
subst 29832 29835 29686 29861 29866
refl 29829
law 29868
subst 29831 29823 29686 29867 29869
+ 1 29826
= 29827 29871
= 29825 1
* 1 29789
+ 52 29874
* 5 29792
+ 29833 29876
= 29877 1
+ 1 29874
+ 5 29876
= 29880 8
* 5 29842
+ 29691 59
= 29882 29883
spec 74 1 3855
spec 73 17280 29885
spec 29884 506 29886
refl 29879
law 29888
subst 29881 29874 29796 29887 29889
+ 1 29876
= 29877 29891
spec 53 1 3855
refl 29875
law 29894
subst 29892 52 1 29893 29895
subst 29878 29879 29797 29890 29896
* 5 249
+ 29833 59
= 29898 29899
spec 73 51 29885
spec 29900 29789 29901
subst 29873 29875 29797 29897 29902
refl 29824
law 29904
subst 29872 29822 29797 29903 29905
subst 29828 29829 29798 29870 29906
* 5013 1
+ 59 70
= 29908 29909
spec 80 1 3855
spec 79 5 29911
spec 29910 29790 29912
subst 29795 29824 29798 29907 29913
subst 29795 29798 29689 29821 29914
* 13 27945
* 5013 27972
= 29917 29908
= 27972 1
+ 29789 51
+ 29792 51
= 29921 1
+ 17280 8297
+ 13582 249
+ 51 29842
= 29924 29925
+ 13588 8
+ 5 13600
= 29927 29928
all 29929
spec 34 17280 3855
spec 29930 51 29931
spec 29926 506 29932
+ 17280 8339
+ 13582 8343
= 29935 29842
refl 29934
law 29937
subst 29936 8339 8297 8342 29938
+ 29792 1
+ 13582 1808
= 29940 29941
+ 13588 5
+ 29943 1
= 29944 29927
all 29945
spec 23 17280 3855
spec 29946 506 29947
spec 29942 51 29948
subst 29922 29934 29923 29939 29949
subst 29922 29923 29790 29933 29950
s 29789
= 1 29921
+ 29789 0
s 29954
+ 29792 0
s 29956
= 29957 208
add0 29789
law 29959
refl 29955
law 29961
subst 29958 29954 29789 29960 29962
addS 29789 0
law 29964
subst 29922 29955 29952 29963 29965
refl 29920
law 29967
subst 29953 29920 29952 29966 29968
= 27972 208
= 27971 1
* 9754 506
* 8297 646
= 29973 1
+ 506 17280
spec 8340 17280 8341
+ 29346 17280
+ 10433 13582
+ 1 13582
= 29978 29979
spec 56 506 3855
refl 29977
law 29982
subst 29980 29346 506 29981 29983
* 8297 1
+ 55 1647
= 29985 29986
spec 5427 142 5428
spec 29987 506 29988
subst 29974 29977 29975 29984 29989
subst 29974 29975 29789 29976 29990
= 27971 11446
refl 27944
law 29993
subst 29992 695 9754 13698 29994
subst 29971 29972 29789 29991 29995
refl 27945
law 29997
subst 29970 27944 29789 29996 29998
subst 29919 29952 29920 29969 29999
subst 29919 29920 29790 29951 30000
refl 29916
law 30002
subst 29918 27945 29790 30001 30003
= 29655 27977
refl 29651
law 30006
subst 30005 8 13 8367 30007
subst 29788 29916 29791 30004 30008
subst 29788 29791 29689 29915 30009
refl 29652
law 30011
subst 29787 29651 29689 30010 30012
subst 29684 29690 29682 29786 30013
subst 29683 29652 29682 30014 30012
+ 29679 29797
+ 10334 142
+ 29692 30017
+ 17 30018
+ 30019 29800
= 30020 1
+ 12451 29678
+ 29675 30022
+ 1 30023
+ 5 30024
+ 1395 30018
+ 29691 30026
+ 5 30027
+ 17 30028
= 30029 1
+ 5 30023
+ 1 30031
+ 17 30027
+ 5 30033
= 30034 8
= 30033 1
+ 5 30022
+ 29675 30037
+ 17 30026
+ 29691 30039
= 30040 29710
+ 17 29717
+ 1395 25
= 30042 30043
spec 8321 12451 8322
spec 30044 29678 30045
refl 30038
law 30047
subst 30041 30037 29680 30046 30048
+ 17 29710
+ 29691 25
= 30050 30051
spec 8321 29675 8322
spec 30052 30022 30053
subst 30036 30038 29681 30049 30054
refl 30032
law 30056
subst 30035 30031 29681 30055 30057
spec 32 30023 8414
subst 30030 30032 29682 30058 30059
+ 29678 29797
+ 5 30061
+ 30018 29800
+ 17 30063
= 30064 25
= 30063 1
+ 12451 29677
+ 29675 30067
+ 1 30068
+ 29676 30069
+ 1395 30017
+ 29691 30071
+ 5 30072
+ 29692 30073
= 30074 1
+ 29676 30068
+ 1 30076
+ 29692 30072
+ 5 30078
= 30079 8
= 30078 1
+ 29676 30067
+ 29675 30082
+ 29692 30071
+ 29691 30084
= 30085 29710
+ 29692 29717
+ 29692 1
+ 1395 30088
= 30087 30089
+ 29729 1
+ 5 30091
= 29732 30092
all 30093
spec 34 29676 3855
spec 30094 12451 30095
spec 30090 29677 30096
refl 30083
law 30098
subst 30086 30082 30022 30097 30099
+ 29692 29710
+ 29691 30088
= 30101 30102
spec 30094 29675 30095
spec 30103 30067 30104
subst 30081 30083 30023 30100 30105
refl 30077
law 30107
subst 30080 30076 30023 30106 30108
+ 29692 8
+ 5 30088
= 30110 30111
spec 30094 1 30095
spec 30112 30068 30113
subst 30075 30077 30024 30109 30114
+ 29677 29797
+ 29676 30116
+ 30017 29800
+ 29692 30118
= 30119 30088
= 30118 1
+ 12451 127
+ 29675 30122
+ 1 30123
+ 953 30124
+ 1395 142
+ 29691 30126
+ 5 30127
+ 10334 30128
= 30129 1
+ 953 30123
+ 1 30131
+ 10334 30127
+ 5 30133
= 30134 8
= 30133 1
+ 953 30122
+ 29675 30137
+ 10334 30126
+ 29691 30139
= 30140 29710
+ 10334 29717
+ 1395 29726
= 30142 30143
+ 10349 8
+ 5 10553
= 30145 30146
all 30147
spec 34 953 3855
spec 30148 12451 30149
spec 30144 127 30150
refl 30138
law 30152
subst 30141 30137 30067 30151 30153
+ 10334 29710
+ 29691 29726
= 30155 30156
spec 30148 29675 30149
spec 30157 30122 30158
subst 30136 30138 30068 30154 30159
refl 30132
law 30161
subst 30135 30131 30068 30160 30162
+ 10334 8
+ 5 29726
= 30164 30165
spec 30148 1 30149
spec 30166 30123 30167
subst 30130 30132 30069 30163 30168
+ 127 29797
+ 953 30170
+ 142 29800
+ 10334 30172
= 30173 29726
= 30172 1
+ 127 29796
+ 1 30176
+ 142 29799
+ 5 30178
= 30179 8
= 30178 1
+ 127 12451
+ 29675 30182
+ 142 1395
+ 29691 30184
= 30185 29710
spec 9815 12451 9816
refl 30183
law 30188
subst 30186 30182 30122 30187 30189
+ 142 29710
+ 29691 143
= 30191 30192
spec 9761 29675 9762
spec 30193 12451 30194
subst 30181 30183 30123 30190 30195
refl 30177
law 30197
subst 30180 30176 30123 30196 30198
spec 9761 1 9762
spec 10540 29796 30200
subst 30175 30177 30124 30199 30201
refl 30171
law 30203
subst 30174 30170 30124 30202 30204
+ 30017 1
+ 10334 143
= 30206 30207
+ 10349 5
+ 30209 1
= 30210 30145
all 30211
spec 23 953 3855
spec 30212 127 30213
spec 30208 29797 30214
subst 30121 30171 30125 30205 30215
subst 30121 30125 30069 30169 30216
refl 30117
law 30218
subst 30120 30116 30069 30217 30219
+ 30018 1
+ 29692 30206
= 30221 30222
spec 29734 29677 29735
spec 30223 29797 30224
subst 30066 30117 30070 30220 30225
subst 30066 30070 30024 30115 30226
refl 30062
law 30228
subst 30065 30061 30024 30227 30229
+ 30019 1
+ 17 30221
= 30231 30232
spec 8394 29678 8395
spec 30233 29797 30234
subst 30021 30062 30025 30230 30235
subst 30021 30025 29682 30060 30236
+ 29679 28507
+ 30019 29667
= 30239 30231
= 29667 1
* 29790 1
* 29793 5
= 30243 1
* 29789 1
+ 55 30245
* 29792 5
+ 343 30247
= 30248 1
+ 1 30245
+ 5 30247
= 30251 8
= 30247 1
+ 23034 1647
* 13582 5
+ 30255 17352
= 30256 1
+ 29675 1647
+ 29691 17352
= 30259 29710
= 1859 11446
spec 66 506 3855
spec 30261 1 30262
refl 30258
law 30264
subst 30260 1647 12451 30263 30265
= 30256 20167
= 30255 1
* 142 12451
* 506 1395
= 30270 1
* 3261 506
* 953 1
* 5 1647
= 30273 30274
spec 85 142 12177
spec 30275 506 30276
* 1132 506
* 2241 646
= 30279 11446
spec 23004 1 23005
refl 30278
law 30282
subst 30280 1132 3261 30281 30283
= 1 30279
spec 24452 1 24453
spec 16581 506 30286
subst 30285 30278 30269 30287 30283
subst 30271 30278 30272 30284 30288
subst 30271 30272 29675 30277 30289
* 506 17352
= 30291 1647
refl 23035
law 30293
subst 30292 1647 12451 30263 30294
* 13582 1
* 506 1859
= 30296 30297
spec 24452 506 24453
spec 30298 1 30299
subst 30268 23035 30269 30295 30300
subst 30268 30269 29675 30290 30301
refl 30254
law 30303
subst 30267 23034 29675 30302 30304
subst 30257 30258 29796 30266 30305
* 29792 1
+ 30296 1859
= 30307 30308
* 29943 1
* 13588 1
+ 30311 59
= 30310 30312
all 30313
spec 80 17280 3855
spec 30314 506 30315
spec 30309 1 30316
subst 30253 30254 29796 30306 30317
refl 30250
law 30319
subst 30252 30245 29796 30318 30320
+ 1 30247
= 30248 30322
refl 30246
law 30324
subst 30323 55 1 11081 30325
subst 30249 30250 29797 30321 30326
* 29793 1
+ 55 30307
= 30328 30329
spec 5427 29789 5428
spec 30330 1 30331
subst 30244 30246 29797 30327 30332
= 29667 64
subst 30334 27945 29790 30001 29670
subst 30241 30242 29797 30333 30335
refl 30238
law 30337
subst 30240 28507 29797 30336 30338
+ 1 29667
= 29673 30340
= 29664 1
= 29664 9814
= 29663 1
= 29663 70
refl 29658
law 30346
subst 30345 27945 29790 30001 30347
subst 30344 29823 29686 29867 30348
refl 29659
law 30350
subst 30343 29658 29686 30349 30351
subst 30342 29713 29679 29746 30352
+ 29659 28507
refl 30354
law 30355
subst 30341 29659 29679 30353 30356
subst 29674 30238 30016 30339 30357
subst 29674 30016 29682 30237 30358
subst 29674 29682 29652 30015 30359
subst 29666 28507 17 29672 30360
subst 29657 29659 646 29662 30361
mp 29653 29654 30362
intro 30363
mp 29650 3855 30364
intro 30365
gen 30366
mp 29645 3855 30367
intro 30368
dne 30369
mp 29642 3855 30370
intro 30371
gen 30372
mp 603 29638 30373
intro 30374
dne 30375
mp 617 29632 30376
intro 30377
intro 30378
intro 30379
gen 30380
gen 30381
gen 30382
gen 30383
gen 30384
mp 627 29625 30385
intro 30386
* 800 2337
+ 127 30388
= 30389 1
* 127 127
* 17 30391
* 1 30392
+ 17 2464
+ 5 30394
+ 30393 30395
+ 16532 30396
+ 12171 30397
+ 64 30398
* 5 2337
+ 30400 127
* 30401 695
+ 30402 17
= 1 30403
= 30403 1
+ 30393 30394
+ 16532 30406
+ 12171 30407
+ 64 30408
+ 30409 5
* 5 2459
* 142 142
* 127 30412
* 5 30413
+ 127 11082
+ 30414 30415
+ 16534 30416
+ 30411 30417
+ 12160 30418
+ 30419 17
= 30420 1
+ 30408 5
+ 64 30422
+ 30418 17
+ 12160 30424
+ 12160 1
= 30425 30426
= 30424 1
+ 30407 5
+ 12171 30429
+ 30417 17
+ 30411 30431
+ 30411 1
= 30432 30433
= 30431 1
+ 30406 5
+ 16532 30436
+ 30416 17
+ 16534 30438
+ 16534 1
= 30439 30440
= 30438 1
+ 30394 5
+ 30393 30443
+ 30415 17
+ 30414 30445
+ 30414 1
= 30446 30447
= 30445 1
+ 5 2464
+ 17 30450
+ 127 25
+ 17 128
= 30452 30453
spec 10541 5 10542
spec 30454 2464 30455
+ 2464 5
+ 17 30457
+ 11082 17
+ 127 30459
= 30460 128
+ 11082 1
+ 1 11082
= 30462 30463
spec 15 2464 3855
spec 30464 5 30465
refl 30458
law 30467
subst 30461 30457 30450 30466 30468
+ 30415 1
+ 127 30462
= 30470 30471
spec 10591 2464 10592
spec 30472 5 30473
subst 30449 30458 30451 30469 30474
subst 30449 30451 30395 30456 30475
refl 30444
law 30477
subst 30448 30443 30395 30476 30478
+ 30416 1
+ 30414 30470
= 30480 30481
* 506 506
* 142 30483
* 17 30484
+ 30485 5
+ 30486 1
+ 30485 8
= 30487 30488
all 30489
spec 23 30393 3855
spec 30490 30394 30491
spec 30482 5 30492
subst 30442 30444 30396 30479 30493
refl 30437
law 30495
subst 30441 30436 30396 30494 30496
+ 30417 1
+ 16534 30480
= 30498 30499
* 17 17280
+ 30501 5
+ 30502 1
+ 30501 8
= 30503 30504
all 30505
spec 23 16532 3855
spec 30506 30406 30507
spec 30500 5 30508
subst 30435 30437 30397 30497 30509
refl 30430
law 30511
subst 30434 30429 30397 30510 30512
+ 30418 1
+ 30411 30498
= 30514 30515
* 17 1034
+ 30517 5
+ 30518 1
+ 30517 8
= 30519 30520
all 30521
spec 23 12171 3855
spec 30522 30407 30523
spec 30516 5 30524
subst 30428 30430 30398 30513 30525
refl 30423
law 30527
subst 30427 30422 30398 30526 30528
+ 30419 1
+ 12160 30514
= 30530 30531
+ 30457 1
+ 2464 8
= 30533 30534
all 30535
spec 23 64 3855
spec 30536 30408 30537
spec 30532 5 30538
subst 30421 30423 30399 30529 30539
= 30403 42
= 30402 1
+ 16532 17
+ 64 30543
* 30544 9792
+ 16534 127
+ 12160 30546
* 30547 9754
= 30548 1
+ 64 12171
+ 30550 30407
+ 12160 30411
+ 30552 1
+ 12160 30433
= 30553 30554
spec 30536 12171 30537
spec 30555 30407 30556
* 64 9792
* 30543 9792
+ 30558 30559
* 12160 9754
* 30546 9754
+ 30561 30562
= 30563 1
+ 30550 30559
+ 30552 30562
= 30566 30553
= 30562 1
+ 16532 30393
+ 30569 30394
+ 16534 30414
+ 30571 1
+ 16534 30447
= 30572 30573
spec 30506 30393 30507
spec 30574 30394 30575
* 16532 9792
* 17 9792
+ 30577 30578
* 16534 9754
* 127 9754
+ 30580 30581
= 30582 1
+ 30569 30578
+ 30571 30581
= 30585 30572
= 30581 1
+ 10405 2464
+ 10407 11082
= 30589 30463
refl 30588
law 30591
subst 30590 10405 17 10411 30592
spec 10417 127 10423
subst 30587 30588 30394 30593 30594
refl 30584
law 30596
subst 30586 30578 30394 30595 30597
+ 1 30581
= 30582 30599
= 30580 1
* 16532 51
* 16532 127
+ 30602 30603
* 16534 51
* 16534 142
+ 30605 30606
= 30607 1
+ 16532 30603
+ 16534 30606
= 30610 30440
= 30606 1
* 2464 127
* 1 30613
* 11082 142
* 5 30615
= 30616 59
spec 17526 127 17527
refl 30614
law 30619
subst 30617 30613 30392 30618 30620
* 16534 1
* 5 17524
= 30622 30623
spec 85 2464 12177
spec 30624 127 30625
subst 30612 30614 30393 30621 30626
refl 30609
law 30628
subst 30611 30603 30393 30627 30629
+ 1 30606
= 30607 30631
spec 53 16532 3855
refl 30604
law 30634
subst 30632 30602 16532 30633 30635
subst 30608 30609 30569 30630 30636
* 16534 249
+ 30605 30622
= 30638 30639
* 30501 8
* 30501 5
* 30501 1
+ 30642 30643
= 30641 30644
all 30645
spec 74 16532 3855
spec 30646 51 30647
spec 30640 127 30648
subst 30601 30604 30569 30637 30649
refl 30579
law 30651
subst 30600 30577 30569 30650 30652
subst 30583 30584 30570 30598 30653
* 30546 1
+ 30622 420
= 30655 30656
* 30502 1
+ 30643 59
= 30658 30659
all 30660
spec 80 16532 3855
spec 30661 17 30662
spec 30657 9792 30663
subst 30568 30579 30570 30654 30664
subst 30568 30570 30407 30576 30665
refl 30565
law 30667
subst 30567 30559 30407 30666 30668
+ 1 30562
= 30563 30670
= 30561 1
* 64 51
+ 30673 12020
* 12160 51
+ 30675 12161
= 30676 1
+ 64 12020
+ 12160 12161
= 30679 30426
refl 30678
law 30681
subst 30680 12020 12171 12179 30682
+ 1 12161
= 30676 30684
spec 53 64 3855
refl 30674
law 30687
subst 30685 30673 64 30686 30688
subst 30677 30678 30550 30683 30689
* 12160 249
+ 30675 12174
= 30691 30692
* 2464 8
* 2464 5
+ 30695 17492
= 30694 30696
all 30697
spec 74 64 3855
spec 30698 51 30699
spec 30693 127 30700
subst 30672 30674 30550 30690 30701
refl 30560
law 30703
subst 30671 30558 30550 30702 30704
subst 30564 30565 30551 30669 30705
* 30547 1
+ 12174 30655
= 30707 30708
* 30457 1
+ 17492 59
= 30710 30711
all 30712
spec 80 64 3855
spec 30713 30543 30714
spec 30709 9792 30715
subst 30549 30560 30551 30706 30716
subst 30549 30551 30409 30557 30717
* 30544 261
* 30547 695
= 30720 30707
refl 30719
law 30722
subst 30721 261 9792 26578 30723
* 1 695
= 30402 30725
= 30401 1
+ 64 16532
+ 30728 17
+ 12160 16534
+ 30730 1
+ 12160 30440
= 30731 30732
spec 30536 16532 30537
spec 30733 17 30734
= 30401 3397
= 30400 1
* 1 30450
* 5 25
+ 12160 59
= 30739 30740
spec 73 5 29885
spec 30741 2464 30742
= 30400 59
= 2337 1
= 2337 42
refl 583
law 30747
subst 30746 309 2464 12679 30748
subst 30745 30457 30450 30466 30749
refl 586
law 30751
subst 30744 583 30450 30750 30752
subst 30737 30738 30728 30743 30753
refl 587
law 30755
subst 30736 586 30728 30754 30756
subst 30727 30729 30544 30735 30757
refl 588
law 30759
subst 30726 587 30544 30758 30760
subst 30542 30719 30545 30724 30761
subst 30542 30545 30409 30718 30762
refl 589
law 30764
subst 30541 588 30409 30763 30765
subst 30405 30410 30399 30540 30766
subst 30404 589 30399 30767 30765
+ 30393 30450
+ 16532 30769
+ 12171 30770
+ 64 30771
+ 17 30772
+ 17 11082
+ 30414 30774
+ 16534 30775
+ 30411 30776
+ 12160 30777
+ 127 30778
= 30779 1
+ 17 30771
+ 64 30781
+ 127 30777
+ 12160 30783
= 30784 30426
= 30783 1
+ 17 30770
+ 12171 30787
+ 127 30776
+ 30411 30789
= 30790 30433
= 30789 1
+ 17 30769
+ 16532 30793
+ 127 30775
+ 16534 30795
= 30796 30440
= 30795 1
+ 30393 30451
+ 127 30774
+ 30414 30800
= 30801 30447
refl 30799
law 30803
subst 30802 30451 30395 30456 30804
+ 127 30447
+ 30414 128
= 30806 30807
spec 10541 30393 10542
spec 30808 30450 30809
subst 30798 30799 30396 30805 30810
refl 30794
law 30812
subst 30797 30793 30396 30811 30813
+ 127 30440
+ 16534 128
= 30815 30816
spec 10541 16532 10542
spec 30817 30769 30818
subst 30792 30794 30397 30814 30819
refl 30788
law 30821
subst 30791 30787 30397 30820 30822
+ 127 30433
+ 30411 128
= 30824 30825
spec 10541 12171 10542
spec 30826 30770 30827
subst 30786 30788 30398 30823 30828
refl 30782
law 30830
subst 30785 30781 30398 30829 30831
+ 127 30426
+ 12160 128
= 30833 30834
spec 10541 64 10542
spec 30835 30771 30836
subst 30780 30782 30399 30832 30837
= 30389 128
= 30388 1
+ 1 1465
+ 51 30841
* 30842 30450
+ 5 12164
+ 51 30844
* 30845 30774
= 30846 1
+ 12171 30569
+ 64 30848
+ 30450 30849
+ 30411 30571
+ 12160 30851
+ 30774 30852
= 30853 1
+ 30393 2464
+ 16532 30855
+ 12171 30856
+ 64 30857
+ 5 30858
+ 30414 11082
+ 16534 30860
+ 30411 30861
+ 12160 30862
+ 17 30863
= 30864 1
+ 5 30857
+ 64 30866
+ 17 30862
+ 12160 30868
= 30869 30426
= 30868 1
+ 5 30856
+ 12171 30872
+ 17 30861
+ 30411 30874
= 30875 30433
= 30874 1
+ 5 30855
+ 16532 30878
+ 17 30860
+ 16534 30880
= 30881 30440
+ 17 30447
+ 30414 25
= 30883 30884
spec 8321 30393 8322
spec 30885 2464 30886
refl 30879
law 30888
subst 30882 30878 30769 30887 30889
+ 17 30440
+ 16534 25
= 30891 30892
spec 8321 16532 8322
spec 30893 30855 30894
subst 30877 30879 30770 30890 30895
refl 30873
law 30897
subst 30876 30872 30770 30896 30898
+ 17 30433
+ 30411 25
= 30900 30901
spec 8321 12171 8322
spec 30902 30856 30903
subst 30871 30873 30771 30899 30904
refl 30867
law 30906
subst 30870 30866 30771 30905 30907
+ 17 30426
+ 12160 25
= 30909 30910
spec 8321 64 8322
spec 30911 30857 30912
subst 30865 30867 30772 30908 30913
+ 2464 30849
+ 5 30915
+ 11082 30852
+ 17 30917
= 30918 25
= 30917 1
+ 2464 30848
+ 64 30921
+ 11082 30851
+ 12160 30923
= 30924 30426
= 30923 1
+ 2464 30569
+ 12171 30927
+ 11082 30571
+ 30411 30929
= 30930 30433
= 30929 1
+ 2464 30393
+ 16532 30933
+ 11082 30414
+ 16534 30935
= 30936 30440
spec 30464 30393 30465
refl 30934
law 30939
subst 30937 30933 30855 30938 30940
+ 11082 30440
+ 16534 30462
= 30942 30943
+ 17280 8
+ 17280 1
+ 5 30946
= 30945 30947
all 30948
spec 34 2464 3855
spec 30949 16532 30950
spec 30944 30393 30951
subst 30932 30934 30856 30941 30952
refl 30928
law 30954
subst 30931 30927 30856 30953 30955
+ 11082 30433
+ 30411 30462
= 30957 30958
spec 30949 12171 30950
spec 30959 30569 30960
subst 30926 30928 30857 30956 30961
refl 30922
law 30963
subst 30925 30921 30857 30962 30964
+ 11082 30426
+ 12160 30462
= 30966 30967
spec 30949 64 30950
spec 30968 30848 30969
subst 30920 30922 30858 30965 30970
refl 30916
law 30972
subst 30919 30915 30858 30971 30973
+ 30774 1
+ 17 30462
= 30975 30976
spec 8394 2464 8395
spec 30977 30849 30978
subst 30854 30916 30859 30974 30979
subst 30854 30859 30772 30914 30980
* 51 30450
* 30841 30450
+ 30982 30983
* 51 30774
* 30844 30774
+ 30985 30986
= 30987 1
+ 30450 30983
+ 30774 30986
= 30990 30975
= 30986 1
+ 12171 30393
+ 30728 30993
+ 30411 30414
+ 30730 30995
= 30996 1
+ 16532 30993
+ 64 30998
+ 16534 30995
+ 12160 31000
= 31001 30426
+ 16534 30433
+ 30411 30440
= 31003 31004
+ 30501 1
+ 5 31006
= 30504 31007
all 31008
spec 34 16532 3855
spec 31009 12171 31010
spec 31005 30393 31011
refl 30999
law 31013
subst 31002 30998 30848 31012 31014
spec 30733 30993 30734
subst 30997 30999 30849 31015 31016
* 1465 30450
+ 30738 31018
* 5 30774
* 12164 30774
+ 31020 31021
= 31022 1
+ 30728 31018
+ 30730 31021
= 31025 30731
= 31021 1
* 1465 5
* 1465 2464
+ 31028 31029
* 12164 17
* 12164 11082
+ 31031 31032
= 31033 1
+ 12171 31029
+ 30411 31032
= 31036 30433
= 31032 1
* 127 2464
* 1 31039
* 142 11082
* 5 31041
= 31042 59
= 31041 1
* 309 127
* 2336 142
= 31046 3261
refl 31045
law 31048
subst 31047 309 2464 12679 31049
= 1 31046
* 142 420
= 17473 31052
spec 16582 17 16583
spec 31053 127 31054
subst 31051 31045 31039 31055 31049
subst 31044 31045 30613 31050 31056
subst 31044 30613 30392 30618 31057
refl 31040
law 31059
subst 31043 31039 30392 31058 31060
spec 16565 2464 16566
subst 31038 31040 30393 31061 31062
refl 31035
law 31064
subst 31037 31029 30393 31063 31065
+ 1 31032
= 31033 31067
= 31031 1
* 5 161
= 31070 59
refl 15575
law 31072
subst 31071 163 12170 23016 31073
spec 16565 5 16566
subst 31069 15575 12171 31074 31075
refl 31030
law 31077
subst 31068 31028 12171 31076 31078
subst 31034 31035 30993 31066 31079
* 12164 25
+ 31031 16563
= 31081 31082
* 2454 8
* 2454 5
* 2454 1
+ 31085 31086
= 31084 31087
all 31088
spec 74 1465 3855
spec 31089 5 31090
spec 31083 2464 31091
subst 31027 31030 30993 31080 31092
refl 31024
law 31094
subst 31026 31018 30993 31093 31095
+ 1 31021
= 31022 31097
refl 31019
law 31099
subst 31098 30738 30728 30743 31100
subst 31023 31024 30994 31096 31101
* 30844 1
+ 59 16563
= 31103 31104
spec 79 1465 29911
spec 31105 30450 31106
subst 30992 31019 30994 31102 31107
subst 30992 30994 30849 31017 31108
refl 30989
law 31110
subst 30991 30983 30849 31109 31111
+ 1 30986
= 30987 31113
= 30985 1
* 51 2464
+ 343 31116
* 51 11082
+ 5125 31118
= 31119 1
+ 5 31116
+ 17 31118
= 31122 25
spec 56 2464 3855
refl 31121
law 31125
subst 31123 31116 2464 31124 31126
+ 1 31118
= 31119 31128
refl 31117
law 31130
subst 31129 343 5 5183 31131
subst 31120 31121 30450 31127 31132
* 51 25
+ 5125 55
= 31134 31135
spec 10458 5 10459
spec 31136 2464 31137
subst 31115 31117 30450 31133 31138
refl 30984
law 31140
subst 31114 30982 30450 31139 31141
subst 30988 30989 30850 31112 31142
* 30845 1
+ 55 31103
= 31144 31145
spec 5427 30841 5428
spec 31146 30450 31147
subst 30847 30984 30850 31143 31148
subst 30847 30850 30772 30981 31149
* 30842 583
* 30845 2337
= 31152 31144
refl 31151
law 31154
subst 31153 583 30450 30750 31155
* 1 2337
= 30388 31157
= 800 1
+ 30841 51
+ 30844 51
= 31161 1
+ 51 1465
+ 1 31163
spec 8306 1465 8308
+ 1465 51
+ 1 31166
+ 12164 51
+ 5 31168
= 31169 8
+ 12164 1
+ 1 12164
= 31171 31172
spec 15 1465 3855
spec 31173 51 31174
refl 31167
law 31176
subst 31170 31166 31163 31175 31177
+ 30844 1
+ 5 31171
= 31179 31180
spec 22 1465 8330
spec 31181 51 31182
subst 31162 31167 31164 31178 31183
subst 31162 31164 30842 31165 31184
s 30841
= 1 31161
+ 30841 0
s 31188
+ 30844 0
s 31190
= 31191 208
add0 30841
law 31193
refl 31189
law 31195
subst 31192 31188 30841 31194 31196
addS 30841 0
law 31198
subst 31162 31189 31186 31197 31199
refl 31160
law 31201
subst 31187 31160 31186 31200 31202
= 800 208
= 702 1
* 9754 5
= 31206 1
+ 343 2273
= 31208 1
+ 1 420
+ 5 2273
= 31211 8
refl 31210
law 31213
subst 31212 420 1465 16571 31214
+ 1 2273
= 31208 31216
refl 10468
law 31218
subst 31217 55 1 11081 31219
subst 31209 31210 30841 31215 31220
spec 26560 1 26561
subst 31207 10468 30841 31221 31222
= 702 64
refl 266
law 31225
subst 31224 261 9792 26578 31226
subst 31205 10467 30841 31223 31227
refl 582
law 31229
subst 31204 266 30841 31228 31230
subst 31159 31186 31160 31203 31231
subst 31159 31160 30842 31185 31232
refl 584
law 31234
subst 31158 582 30842 31233 31235
subst 30840 31151 30843 31156 31236
subst 30840 30843 30772 31150 31237
refl 585
law 31239
subst 30839 584 30772 31238 31240
subst 30390 30773 30399 30838 31241
subst 30390 30399 589 30768 31242
gen 31243
gen 31244
gen 31245
gen 31246
mp 594 30387 31247
intro 31248
imp 283 29233
all 31250
imp 31251 89
all 31252
imp 31253 89
imp 219 31254
all 31255
spec 31255 1 3855
mp 107 31257 25082
intro 31258
imp 265 29233
all 31260
imp 31261 89
all 31262
imp 31263 89
imp 521 31264
imp 31255 31265
all 31266
imp 4199 572
all 31268
imp 31269 89
all 31270
imp 31271 89
imp 112 31272
ind 31255
s 18433
* 31275 1
* 363 0
s 31277
= 31276 31278
imp 31279 89
all 31280
imp 31281 89
imp 4199 31282
all 31283
spec 31270 0 3855
mp 31284 31285 4227
intro 31286
intro 31287
mp 31273 31274 31288
spec 3861 5 3863
mp 117 31290 3865
mp 521 31291 3855
mp 219 3855 31292
* 27972 17
s 31294
= 29243 31295
imp 31296 89
all 31297
imp 31298 89
imp 17668 31299
all 31300
imp 31301 89
all 31302
imp 31303 89
* 526 5
= 31305 29424
imp 31306 89
all 31307
imp 31308 89
imp 31309 89
all 31310
* 648 5
= 31312 29435
imp 31313 89
all 31314
imp 31315 89
imp 31316 89
all 31317
imp 31318 89
imp 308 31319
imp 29376 31320
imp 27970 31321
imp 4233 31322
imp 18424 2826
imp 253 31324
all 31325
* 819 5
s 29460
= 31327 31328
imp 31329 89
all 31330
imp 31331 89
imp 31332 89
all 31333
imp 31334 89
imp 521 31335
imp 17655 31336
imp 31326 31337
imp 4624 31338
all 31339
imp 505 2546
imp 253 31341
all 31342
* 852 5
* 27317 1
s 31345
= 31344 31346
imp 31347 89
all 31348
imp 31349 89
imp 31350 89
all 31351
imp 31352 89
imp 521 31353
imp 517 31354
imp 31343 31355
imp 4647 31356
all 31357
all 31358
spec 542 127 3855
spec 31359 17 31360
spec 31340 17 31361
spec 31323 5 31362
mp 501 31363 3855
mp 513 31364 3855
spec 107 17 3855
mp 17554 31365 31366
mp 874 31367 3855
= 7 697
imp 31369 89
all 31370
imp 31371 89
* 29565 17
s 31373
= 29593 31374
imp 31375 89
all 31376
imp 31377 89
imp 31372 31378
all 31379
imp 31380 89
all 31381
imp 31382 89
= 7 907
imp 31384 89
all 31385
imp 31386 89
* 28227 1
* 28258 17
s 31389
= 31388 31390
imp 31391 89
all 31392
imp 31393 89
imp 31387 31394
all 31395
imp 31396 89
all 31397
imp 31398 89
* 142 31374
+ 31400 17
* 29565 31401
s 31402
= 29593 31403
imp 31404 89
all 31405
imp 31406 89
imp 31372 31407
all 31408
* 17 29424
+ 31410 1
spec 31397 31411 3855
* 852 1
= 31413 5
imp 31414 89
all 31415
imp 31416 89
s 29667
* 29292 31418
* 127 31418
+ 31420 5
* 27972 31421
s 31422
= 1 31403
* 29565 1
s 31425
* 142 31426
+ 31427 1
* 29565 31428
s 31429
* 29567 31426
= 31430 31431
* 28258 1
s 31433
* 5 31434
+ 31435 1
* 28258 31436
s 31437
* 28258 5
s 31439
* 31440 31434
= 31438 31441
all 31442
spec 553 27972 3855
spec 31443 127 31444
spec 31432 5 31445
refl 31423
law 31447
subst 31424 31423 31419 31446 31448
imp 2095 89
* 29567 31374
= 29593 31451
imp 31452 89
all 31453
imp 31454 89
* 28258 506
s 31456
= 31413 31457
imp 31458 89
all 31459
imp 31460 89
* 31457 5
= 31413 31462
imp 31463 89
all 31464
imp 31465 89
imp 31461 31466
= 29517 17
imp 31468 89
all 31469
imp 31470 89
= 29517 69
imp 31472 89
all 31473
imp 31474 89
imp 31471 31475
all 31476
* 208 646
s 31478
spec 431 31479 3855
spec 31477 29292 31480
spec 31467 31418 31481
= 31388 31457
imp 31483 89
all 31484
imp 31485 89
imp 4237 31486
spec 31487 1 3855
spec 224 142 29187
spec 246 142 17669
mp 31372 31490 3855
mp 21688 31489 31491
mp 31450 31492 3855
mp 2345 31488 31493
mp 29597 31482 31494
mp 31455 3855 31495
intro 31496
* 28258 127
s 31498
* 31457 31499
= 31388 31500
imp 31501 89
all 31502
imp 31503 89
subst 3608 1 142 3855 5574
* 907 824
s 31506
* 31507 1
= 31508 5
imp 31509 89
all 31510
imp 31511 89
* 31418 29292
= 1 31451
* 29567 1
* 1 29567
= 31515 31516
spec 66 29292 3855
spec 31517 31418 31518
refl 31419
law 31520
subst 31514 31419 31513 31519 31521
* 27287 1
= 31523 31374
imp 31524 89
all 31525
imp 31526 89
= 31508 31499
imp 31528 89
all 31529
imp 31530 89
* 31499 5
= 31508 31532
imp 31533 89
all 31534
imp 31535 89
imp 31531 31536
* 1660 857
s 31538
* 31539 1
= 31540 17
imp 31541 89
all 31542
imp 31543 89
= 31540 69
imp 31545 89
all 31546
imp 31547 89
imp 31544 31548
all 31549
spec 431 27258 3855
spec 31550 31418 31551
spec 31537 29292 31552
* 27258 17
= 31554 31418
spec 31525 17 3855
mp 31555 31556 3855
intro 31557
mp 31527 31553 31558
subst 31512 31513 31419 31522 31559
subst 31504 142 1 31505 31560
mp 31455 3855 31561
intro 31562
mp 31450 31497 31563
intro 31564
dne 31565
subst 31417 31419 31423 31449 31566
intro 31567
gen 31568
mp 31409 31412 31569
intro 31570
mp 31399 3855 31571
intro 31572
gen 31573
mp 31308 3855 31574
intro 31575
dne 31576
mp 31383 3855 31577
intro 31578
gen 31579
mp 31311 31368 31580
intro 31581
dne 31582
mp 31304 3855 31583
intro 31584
gen 31585
mp 31253 31293 31586
intro 31587
dne 31588
intro 31589
intro 31590
gen 31591
mp 31267 31289 31592
mp 31256 31259 31593
intro 31594
intro 31595
gen 31596
gen 31597
mp 581 31249 31598
intro 31599
* 17 26364
+ 31601 5
* 127 31602
s 31603
= 31604 1
* 17 17
* 5 31606
* 1 31607
+ 1729 12160
+ 31608 31609
+ 51 31610
s 309
* 31612 26364
= 1 31613
= 31613 1
+ 51 12160
+ 51 1729
* 31616 31617
+ 51 2464
* 31619 26398
= 31620 1
+ 31608 12160
+ 31617 31622
* 5 30392
+ 31624 2464
+ 26398 31625
= 31626 1
+ 1729 31622
+ 51 31628
+ 12170 31625
+ 51 31630
= 31631 249
+ 31624 1
+ 12170 31633
+ 12170 1
+ 31624 31635
= 31634 31636
+ 2459 8
+ 5 26402
= 31638 31639
all 31640
spec 34 1729 3855
spec 31641 31608 31642
spec 31637 12160 31643
refl 31629
law 31645
subst 31632 31628 31610 31644 31646
+ 26398 1
+ 51 31635
= 31648 31649
spec 10389 1729 10390
spec 31650 31622 31651
subst 31627 31629 31611 31647 31652
* 51 31617
* 12160 31617
+ 31654 31655
* 51 26398
* 2464 26398
+ 31657 31658
= 31659 1
+ 31617 31655
+ 26398 31658
= 31662 31648
= 31658 1
+ 12160 31608
+ 2464 1
+ 1 2464
= 31666 31667
spec 15 12160 3855
spec 31668 31608 31669
* 12160 1729
+ 30675 31671
* 2464 51
* 2464 12170
+ 31673 31674
= 31675 1
+ 12160 31671
+ 2464 31674
= 31678 31666
= 31674 1
* 1 31606
* 5 31681
* 5 30391
* 17 31683
= 31684 1
* 64 31606
spec 12176 31606 12178
* 59 31606
* 69 30391
* 1 30391
= 31689 31690
refl 31688
law 31692
subst 31691 59 64 12185 31693
= 1 31689
spec 84 31606 12195
subst 31695 31688 31682 31696 31693
subst 31685 31688 31686 31694 31697
subst 31685 31686 31608 31687 31698
* 17 1729
* 5 31700
* 127 12170
* 17 31702
= 31703 70
= 31702 1
* 1729 17
spec 17501 17 17502
* 70 17
* 163 127
= 31709 1465
refl 31708
law 31711
subst 31710 70 1729 17138 31712
= 1 31709
spec 12192 17 17513
subst 31714 31708 31700 31715 31712
subst 31705 31708 31706 31713 31716
subst 31705 31706 31681 31707 31717
refl 31701
law 31719
subst 31704 31700 31681 31718 31720
spec 19206 1729 19207
subst 31680 31701 31682 31721 31722
subst 31680 31682 31608 31699 31723
refl 31677
law 31725
subst 31679 31671 31608 31724 31726
+ 1 31674
= 31675 31728
spec 53 12160 3855
refl 31672
law 31731
subst 31729 30675 12160 31730 31732
subst 31676 31677 31665 31727 31733
* 2464 249
+ 31673 17492
= 31735 31736
* 11082 8
+ 17493 17524
= 31738 31739
all 31740
spec 74 12160 3855
spec 31741 51 31742
spec 31737 1729 31743
subst 31664 31672 31665 31734 31744
subst 31664 31665 31622 31670 31745
refl 31661
law 31747
subst 31663 31655 31622 31746 31748
+ 1 31658
= 31659 31750
= 31657 1
* 51 1729
+ 10432 31753
* 51 12170
+ 10432 31755
= 31756 1
+ 51 31753
+ 51 31755
= 31759 249
spec 56 1729 3855
refl 31758
law 31762
subst 31760 31753 1729 31761 31763
+ 1 31755
= 31756 31765
refl 31754
law 31767
subst 31766 10432 51 10447 31768
subst 31757 31758 31617 31764 31769
spec 10454 1729 10460
subst 31752 31754 31617 31770 31771
refl 31656
law 31773
subst 31751 31654 31617 31772 31774
subst 31660 31661 31623 31749 31775
* 31619 1
+ 55 17492
= 31777 31778
spec 5427 12160 5428
spec 31779 31617 31780
subst 31621 31656 31623 31776 31781
subst 31621 31623 31611 31653 31782
* 31616 544
* 31619 26364
= 31785 31777
= 26364 1
+ 1729 51
+ 1 12170
= 31635 31789
spec 15 1729 3855
spec 31790 51 31791
s 1729
= 1 26401
= 26401 1
+ 1729 0
s 31796
= 26418 208
add0 1729
law 31799
refl 31797
law 31801
subst 31798 31796 1729 31800 31802
addS 1729 0
law 31804
subst 31795 31797 31793 31803 31805
refl 31788
law 31807
subst 31794 31788 31793 31806 31808
= 26364 208
refl 544
law 31811
subst 31810 70 1729 17138 31812
subst 31787 31793 31788 31809 31813
subst 31787 31788 31617 31792 31814
refl 31784
law 31816
subst 31786 544 31617 31815 31817
* 1 26364
= 31613 31819
= 31612 1
+ 12160 51
spec 31668 51 31669
s 12160
+ 2464 51
= 1 31825
= 31825 1
+ 12160 0
s 31828
s 12683
= 31830 208
add0 12160
law 31832
refl 31829
law 31834
subst 31831 31828 12160 31833 31835
addS 12160 0
law 31837
subst 31827 31829 31824 31836 31838
refl 31822
law 31840
subst 31826 31822 31824 31839 31841
= 31612 208
refl 549
law 31844
subst 31843 69 12160 17028 31845
subst 31821 31824 31822 31842 31846
subst 31821 31822 31616 31823 31847
refl 550
law 31849
subst 31820 549 31616 31848 31850
subst 31615 31784 31618 31818 31851
subst 31615 31618 31611 31783 31852
subst 31614 550 31611 31853 31850
+ 31610 51
+ 12170 2464
+ 31624 31856
+ 31857 51
= 31858 1
+ 51 31609
+ 31608 31860
+ 31624 249
+ 51 31633
= 31862 31863
* 17 30413
+ 31865 8
+ 31865 1
+ 5 31867
= 31866 31868
all 31869
spec 34 31608 3855
spec 31870 51 31871
spec 31864 31609 31872
+ 31609 51
+ 31608 31874
+ 31856 51
+ 31624 31876
= 31877 31633
= 31876 1
+ 1729 31616
+ 12170 249
= 31881 31649
spec 31641 51 31642
spec 31882 12160 31883
+ 1729 31822
+ 12170 31825
= 31886 31635
refl 31885
law 31888
subst 31887 31822 31616 31823 31889
+ 31856 1
+ 12170 31666
= 31891 31892
+ 2459 5
+ 31894 1
= 31895 31638
all 31896
spec 23 1729 3855
spec 31897 12160 31898
spec 31893 51 31899
subst 31879 31885 31880 31890 31900
subst 31879 31880 31860 31884 31901
refl 31875
law 31903
subst 31878 31874 31860 31902 31904
+ 31857 1
+ 31624 31891
= 31906 31907
+ 31865 5
+ 31909 1
= 31910 31866
all 31911
spec 23 31608 3855
spec 31912 31609 31913
spec 31908 51 31914
subst 31859 31875 31861 31905 31915
subst 31859 31861 31611 31873 31916
s 31610
= 1 31858
+ 31610 0
s 31920
+ 31857 0
s 31922
= 31923 208
add0 31610
law 31925
refl 31921
law 31927
subst 31924 31920 31610 31926 31928
addS 31610 0
law 31930
subst 31859 31921 31918 31929 31931
refl 31855
law 31933
subst 31919 31855 31918 31932 31934
= 31604 208
= 31603 1
* 1 12160
+ 31938 5
+ 1 31939
* 17 31940
+ 16529 17
+ 5 31942
* 127 31943
= 31944 1
* 17 31939
+ 70 31946
* 127 31942
+ 163 31948
= 31949 1
+ 1729 31946
+ 12170 31948
= 31952 31635
= 31948 1
* 17 31938
+ 31955 69
* 127 16529
+ 31957 309
= 31958 1
+ 31608 69
+ 31624 309
= 31961 31633
refl 31960
law 31963
subst 31962 69 12160 17028 31964
+ 1 309
= 31958 31966
= 31957 1
* 17 12160
* 1 31969
* 5 31039
= 31971 59
= 31039 1
* 12160 17
spec 19206 17 19207
* 69 17
= 31045 1465
refl 31976
law 31978
subst 31977 69 12160 17028 31979
= 1 31045
spec 19216 17 19217
subst 31981 31976 31969 31982 31979
subst 31973 31976 31974 31980 31983
subst 31973 31974 31607 31975 31984
refl 31970
law 31986
subst 31972 31969 31607 31985 31987
* 1729 12160
spec 17501 12160 17502
* 70 12160
* 163 2464
= 31992 16532
refl 31991
law 31994
subst 31993 70 1729 17138 31995
= 1 31992
spec 12192 12160 17513
subst 31997 31991 31955 31998 31995
subst 31968 31991 31989 31996 31999
subst 31968 31989 31970 31990 32000
subst 31968 31970 31608 31988 32001
refl 31956
law 32003
subst 31967 31955 31608 32002 32004
subst 31959 31960 31622 31965 32005
+ 16529 1
* 127 32007
+ 31957 420
= 32008 32009
spec 10421 31938 10422
spec 32010 5 32011
subst 31954 31956 31622 32006 32012
refl 31951
law 32014
subst 31953 31946 31622 32013 32015
+ 1 31948
= 31949 32017
refl 31947
law 32019
subst 32018 70 1729 17138 32020
subst 31950 31951 31628 32016 32021
spec 10421 1 10422
spec 29848 31939 32023
subst 31945 31947 31628 32022 32024
subst 31945 31628 31610 31644 32025
= 31603 420
= 31602 1
+ 31939 1
+ 31942 5
= 32030 1
+ 31938 13
+ 16529 8
+ 5 32007
= 32033 32034
* 17 11082
+ 32036 8
+ 32036 1
+ 5 32038
= 32037 32039
all 32040
spec 34 31938 3855
spec 32041 1 32042
spec 32035 5 32043
+ 31938 8
+ 16529 18
= 32046 32007
refl 32045
law 32048
subst 32047 8 13 8367 32049
+ 31942 1
+ 16529 25
= 32051 32052
+ 32036 5
+ 32054 1
= 32055 32037
all 32056
spec 23 31938 3855
spec 32057 5 32058
spec 32053 1 32059
subst 32031 32045 32032 32050 32060
subst 32031 32032 31940 32044 32061
= 31602 13
= 31601 1
* 5 31617
* 17 26398
= 32066 1
+ 5 31938
spec 5160 31938 5161
* 5 1729
+ 29833 32070
* 17 12170
+ 10405 32072
= 32073 1
+ 5 32070
+ 17 32072
= 32076 25
= 32072 1
* 64 17
spec 12176 17 12178
* 59 17
* 69 127
= 32082 1465
refl 32081
law 32084
subst 32083 59 64 12185 32085
= 1 32082
spec 84 17 12195
subst 32087 32081 32070 32088 32085
subst 32078 32081 32079 32086 32089
subst 32078 32079 31938 32080 32090
refl 32075
law 32092
subst 32077 32070 31938 32091 32093
+ 1 32072
= 32073 32095
refl 32071
law 32097
subst 32096 29833 5 23494 32098
subst 32074 32075 32068 32094 32099
spec 29864 1729 29865
subst 32067 32071 32068 32100 32101
subst 32067 32068 31939 32069 32102
= 31601 70
refl 545
law 32105
subst 32104 544 31617 31815 32106
subst 32064 32065 31939 32103 32107
refl 546
law 32109
subst 32063 545 31939 32108 32110
subst 32028 32029 31940 32062 32111
refl 547
law 32113
subst 32027 546 31940 32112 32114
subst 31937 31941 31610 32026 32115
refl 548
law 32117
subst 31936 547 31610 32116 32118
subst 31605 31918 31855 31935 32119
subst 31605 31855 31611 31917 32120
subst 31605 31611 550 31854 32121
gen 32122
gen 32123
gen 32124
mp 554 31600 32125
intro 32126
* 25784 5
* 27258 1
s 32129
= 32128 32130
imp 32131 89
all 32132
imp 32133 89
imp 32134 89
all 32135
imp 32136 89
= 58 506
imp 32138 89
all 32139
spec 27969 208 3855
spec 259 1 3855
mp 259 32141 32142
= 128 142
imp 32144 89
all 32145
imp 32146 89
spec 13782 127 13783
+ 208 5
= 32149 17
spec 281 5 3855
+ 6 17
= 32152 1
+ 51 13
+ 183 5
= 1 32155
= 32155 1
+ 10342 5
= 32158 1
+ 51 18
= 32160 249
refl 8305
law 32162
subst 32161 8 13 8367 32163
+ 10342 1
= 32165 8316
spec 10389 5 10390
spec 32166 1 32167
subst 32159 8305 32154 32164 32168
= 32155 13
refl 7
law 32171
subst 32170 6 5156 5190 32172
subst 32157 10387 32154 32169 32173
subst 32156 7 32154 32174 32172
+ 249 5
spec 10389 1 10390
spec 10388 5 32177
= 32152 42
refl 32149
law 32180
subst 32179 208 249 25014 32181
subst 32153 32176 32154 32178 32182
subst 32153 32154 7 32175 32183
subst 32153 7 17 3855 32184
mp 32150 32151 32185
intro 32186
mp 283 32148 32187
mp 32147 32188 3855
mp 308 32143 32189
* 28110 5
s 31523
= 32191 32192
imp 32193 89
all 32194
imp 32195 89
imp 32196 89
all 32197
imp 32198 89
* 25784 1
* 25783 25783
* 25783 32201
s 32202
= 32200 32203
imp 32204 89
all 32205
= 249 25783
imp 32207 89
all 32208
imp 32209 89
spec 489 522 3855
spec 14906 506 14907
mp 14896 32212 14909
mp 4624 32213 3855
mp 32210 32211 32214
* 697 824
s 32216
* 32217 5
s 31508
= 32218 32219
imp 32220 89
all 32221
imp 32222 89
imp 32223 89
all 32224
imp 32225 89
* 695 28109
* 26327 32227
+ 32228 5
* 28110 32229
= 32230 32192
imp 32231 89
all 32232
imp 32233 89
* 261 25783
* 18457 32235
+ 32236 1
spec 32224 32237 3855
* 25784 32237
* 27258 32236
s 32240
= 32239 32241
spec 32232 32236 3855
= 32230 1
* 25784 32236
+ 32245 32200
* 28110 32228
+ 32247 32191
= 32248 1
+ 32245 32203
* 28109 28109
* 28109 32251
s 32252
+ 32247 32253
= 32254 1
* 647 32236
s 32256
+ 32245 32257
* 10330 32228
s 32259
+ 32247 32260
= 32261 1
+ 25784 647
* 32263 32236
s 32264
+ 28110 10330
* 32266 32228
s 32267
* 1 32228
s 32269
= 32268 32270
= 1 27287
= 27287 1
+ 261 183
* 32274 646
s 32275
+ 695 261
* 32277 653
s 32278
= 32279 1
+ 25783 647
s 32281
= 1 32266
+ 28110 1
+ 28109 1
s 32285
= 32284 32286
spec 11 25783 3855
spec 32287 647 32288
refl 32263
law 32290
subst 32283 32263 32282 32289 32291
= 32279 208
* 32277 1
+ 705 266
= 32294 32295
+ 697 5
* 32297 1
+ 20729 59
= 32298 32299
all 32300
spec 80 261 3855
spec 32301 183 32302
spec 32296 646 32303
refl 32276
law 32305
subst 32293 32275 32281 32304 32306
subst 32280 32282 32263 32292 32307
s 10325
= 27287 32309
+ 261 17
s 32311
= 1 32277
addS 261 17
law 32314
refl 32274
law 32316
subst 32313 32274 32312 32315 32317
= 697 208
+ 695 127
= 1 32320
refl 32311
law 32322
subst 32321 32311 142 3855 32323
refl 695
law 32325
subst 32319 142 32311 32324 32326
subst 13681 32312 32274 32318 32327
refl 27258
law 32329
subst 32310 695 32274 32328 32330
subst 32273 32276 32263 32308 32331
subst 32272 27258 32263 32332 32330
refl 32265
law 32334
subst 32271 32263 27258 32333 32335
+ 32245 32256
s 32337
+ 32247 32259
s 32339
= 32340 208
= 1 32267
* 32266 1
* 28110 1
* 10330 1
+ 32344 32345
= 32343 32346
+ 32217 5
* 32348 1
* 32217 1
+ 32350 59
= 32349 32351
all 32352
spec 80 25784 3855
spec 32353 647 32354
spec 32347 32236 32355
refl 32264
law 32357
subst 32342 32264 32337 32356 32358
refl 32338
law 32360
subst 32341 32337 32264 32359 32361
addS 32245 32256
law 32363
subst 32262 32338 32265 32362 32364
subst 32262 32265 32241 32336 32365
+ 32247 208
= 32254 32367
= 1 32259
= 32259 1
* 183 18457
* 646 32235
* 32371 32372
* 653 32227
* 1 32374
= 32375 32252
* 261 26327
= 1 32377
= 32377 1
* 261 377
* 695 26940
= 32381 705
refl 32380
law 32383
subst 32382 377 646 3855 32384
+ 16529 12170
+ 12160 32386
+ 5 32387
= 1 32381
= 32381 1
+ 5 12160
* 9792 32391
* 9754 30394
= 32393 1
+ 32391 32386
+ 30394 1
+ 17 31666
= 32396 32397
spec 8394 12160 8395
spec 32398 32386 32399
* 51 32391
* 127 32391
+ 32401 32402
* 51 30394
* 142 30394
+ 32404 32405
= 32406 1
+ 32391 32402
+ 30394 32405
= 32409 32396
= 32405 1
+ 12170 16529
spec 26404 16529 26405
* 127 12160
+ 163 32414
* 142 2464
+ 161 32416
= 32417 1
+ 12170 32414
+ 2459 32416
= 32420 26402
= 32416 1
* 5 309
* 17 2336
= 32424 70
refl 32423
law 32426
subst 32425 309 2464 12679 32427
* 12170 17
spec 16595 17 16596
* 163 17
* 161 127
= 32432 1465
refl 32431
law 32434
subst 32433 163 12170 23016 32435
= 1 32432
spec 23022 17 23023
subst 32437 32431 32414 32438 32435
subst 32422 32431 32429 32436 32439
subst 32422 32429 32423 32430 32440
subst 32422 32423 16529 32428 32441
refl 32419
law 32443
subst 32421 32414 16529 32442 32444
+ 1 32416
= 32417 32446
refl 32415
law 32448
subst 32447 163 12170 23016 32449
subst 32418 32419 32412 32445 32450
* 142 25
+ 161 1132
= 32452 32453
* 506 8
+ 2241 1647
= 32455 32456
all 32457
spec 74 127 3855
spec 32458 5 32459
spec 32454 12160 32460
subst 32411 32415 32412 32451 32461
subst 32411 32412 32386 32413 32462
refl 32408
law 32464
subst 32410 32402 32386 32463 32465
+ 1 32405
= 32406 32467
= 32404 1
* 51 12160
+ 343 32470
+ 5125 31116
= 32472 1
+ 5 32470
+ 17 31116
= 32475 25
spec 56 12160 3855
refl 32474
law 32478
subst 32476 32470 12160 32477 32479
+ 1 31116
= 32472 32481
refl 32471
law 32483
subst 32482 343 5 5183 32484
subst 32473 32474 32391 32480 32485
spec 31136 12160 31137
subst 32469 32471 32391 32486 32487
refl 32403
law 32489
subst 32468 32401 32391 32488 32490
subst 32407 32408 32395 32466 32491
spec 26560 32391 26561
subst 32394 32403 32395 32492 32493
subst 32394 32395 32388 32400 32494
* 9792 377
* 9754 26940
= 32497 26558
= 26940 1
* 10342 5
* 9792 17
= 32501 1
+ 343 69
+ 5125 309
= 32504 1
+ 5 69
+ 17 309
= 32507 25
refl 32506
law 32509
subst 32508 69 12160 17028 32510
= 32504 31966
refl 32503
law 32513
subst 32512 343 5 5183 32514
subst 32505 32506 32391 32511 32515
spec 10469 5 10470
subst 32502 32503 32391 32516 32517
= 26940 1729
refl 377
law 32520
subst 32519 183 10342 10521 32521
subst 32499 32500 32391 32518 32522
refl 32496
law 32524
subst 32498 377 32391 32523 32525
* 1 26940
= 32381 32527
subst 32528 261 9792 26578 32384
subst 32390 32496 32392 32526 32529
subst 32390 32392 32388 32495 32530
subst 32389 32380 32388 32531 32384
* 10342 26537
+ 17 2459
* 9792 32534
= 32535 1
+ 12160 16529
+ 26537 32537
+ 2464 32036
+ 32534 32539
= 32540 1
+ 12170 32537
+ 5 32542
+ 2459 32539
+ 17 32544
= 32545 25
= 32544 1
+ 12160 32412
+ 2459 32036
+ 2464 32549
= 32550 31666
refl 32548
law 32552
subst 32551 32412 32386 32413 32553
+ 2459 31666
+ 2464 26402
= 32555 32556
+ 1034 8
+ 1034 1
+ 5 32559
= 32558 32560
all 32561
spec 34 12170 3855
spec 32562 12160 32563
spec 32557 16529 32564
subst 32547 32548 32387 32554 32565
refl 32543
law 32567
subst 32546 32542 32387 32566 32568
+ 32534 1
+ 17 26402
= 32570 32571
spec 8394 12170 8395
spec 32572 32537 32573
subst 32541 32543 32388 32569 32574
* 51 26537
* 17 26537
+ 32576 32577
* 51 32534
* 127 32534
+ 32579 32580
= 32581 1
+ 26537 32577
+ 32534 32580
= 32584 32570
= 32580 1
+ 69 32072
* 127 2459
+ 309 32588
= 32589 1
+ 12160 32072
+ 2464 32588
= 32592 31666
= 32588 1
* 12160 127
spec 19206 127 19207
* 309 142
= 32597 3261
refl 32082
law 32599
subst 32598 69 12160 17028 32600
= 1 32597
spec 19216 127 19217
subst 32602 32082 32072 32603 32600
subst 32594 32082 32595 32601 32604
subst 32594 32595 16529 32596 32605
refl 32591
law 32607
subst 32593 32072 16529 32606 32608
+ 1 32588
= 32589 32610
refl 32587
law 32612
subst 32611 69 12160 17028 32613
subst 32590 32591 32537 32609 32614
* 127 25
+ 309 420
= 32616 32617
spec 10421 5 10422
spec 32618 12170 32619
subst 32586 32587 32537 32615 32620
refl 32583
law 32622
subst 32585 32577 32537 32621 32623
+ 1 32580
= 32581 32625
= 32579 1
+ 343 31755
* 51 2459
+ 5125 32629
= 32630 1
+ 5 31755
+ 17 32629
= 32633 25
spec 56 12170 3855
refl 32632
law 32636
subst 32634 31755 12170 32635 32637
+ 1 32629
= 32630 32639
refl 32628
law 32641
subst 32640 343 5 5183 32642
subst 32631 32632 26537 32638 32643
spec 31136 12170 31137
subst 32627 32628 26537 32644 32645
refl 32578
law 32647
subst 32626 32576 26537 32646 32648
subst 32582 32583 32538 32624 32649
spec 10469 26537 10470
subst 32536 32578 32538 32650 32651
subst 32536 32538 32388 32575 32652
* 10342 18457
* 9792 26327
= 32655 10467
refl 32654
law 32657
subst 32656 18457 26537 26582 32658
* 1 26327
= 32377 32660
refl 32371
law 32662
subst 32661 183 10342 10521 32663
subst 32379 32654 32533 32659 32664
subst 32379 32533 32388 32653 32665
subst 32379 32388 32380 32532 32666
subst 32379 32380 25783 32385 32667
subst 32378 32371 25783 32668 32663
* 28109 1
= 32670 32252
= 1 32374
= 32374 1
* 646 261
* 32674 25783
* 653 695
* 32676 28109
* 1 28109
= 32677 32678
spec 13642 261 13643
refl 32675
law 32681
subst 32679 32674 25783 32680 32682
= 1 32677
* 32676 1
* 653 705
= 32685 32686
spec 19112 261 19113
spec 32687 25783 32688
subst 32684 32675 32372 32689 32682
subst 32673 32675 32201 32683 32690
refl 32372
law 32692
subst 32672 32372 32201 32691 32693
refl 32202
law 32695
subst 32671 32201 32372 32694 32696
subst 32376 25783 32371 32669 32697
* 26327 1
* 10330 32699
* 32377 2601
= 32700 32701
* 27242 59
* 702 3991
= 32703 32704
all 32705
* 20741 59
* 1093 70
= 32707 32708
all 32709
all 32710
spec 496 183 3855
spec 32711 646 32712
spec 32706 18457 32713
spec 32702 32235 32714
subst 32370 32373 32202 32698 32715
refl 32256
law 32717
subst 32369 32256 32202 32716 32718
refl 32250
law 32720
subst 32368 32202 32256 32719 32721
subst 32255 32258 32241 32366 32722
+ 32247 1
= 32248 32724
refl 32246
law 32726
subst 32725 32200 32203 3855 32727
subst 32249 32250 32241 32723 32728
+ 32228 1
* 28110 32730
+ 32247 32344
= 32731 32732
* 32217 8
+ 32218 32350
= 32734 32735
all 32736
spec 74 25784 3855
spec 32737 32236 32738
spec 32733 1 32739
subst 32244 32246 32241 32729 32740
mp 32242 32243 32741
intro 32742
mp 32234 32238 32743
intro 32744
mp 32226 3855 32745
intro 32746
gen 32747
mp 32206 32215 32748
intro 32749
dne 32750
mp 32199 3855 32751
intro 32752
gen 32753
mp 32140 32190 32754
intro 32755
dne 32756
mp 32137 3855 32757
intro 32758
gen 32759
mp 520 3855 32760
intro 32761
dne 32762
intro 32763
intro 32764
intro 32765
intro 32766
gen 32767
gen 32768
gen 32769
gen 32770
mp 543 32127 32771
intro 32772
* 2336 69
= 32774 1
* 127 83
* 127 69
* 142 32777
= 32778 1
* 127 12175
* 161 163
= 1 32781
spec 23022 70 23023
refl 492
law 32784
subst 32782 492 32780 32783 32785
= 32778 1132
= 32777 1
* 17 163
= 1 32789
= 32789 1
= 32789 70
refl 12175
law 32793
subst 32792 70 1729 17138 32794
subst 32791 32070 31938 32091 32795
subst 32790 12175 31938 32796 32794
* 17 64
= 32414 1
= 32423 59
refl 2697
law 32801
subst 32800 69 12160 17028 32802
* 1729 5
spec 17501 5 17502
* 70 5
= 32431 1729
refl 32806
law 32808
subst 32807 70 1729 17138 32809
= 1 32431
spec 12192 5 17513
subst 32811 32806 32798 32812 32809
subst 32799 32806 32804 32810 32813
subst 32799 32804 2697 32805 32814
subst 32799 2697 31938 32803 32815
= 32777 420
refl 83
law 32818
subst 32817 59 64 12185 32819
subst 32788 32798 31938 32816 32820
subst 32788 31938 12175 32797 32821
refl 32776
law 32823
subst 32787 83 12175 32822 32824
subst 32779 32780 492 32786 32825
spec 31053 59 31054
subst 32775 32776 492 32826 32827
gen 32828
gen 32829
gen 32830
gen 32831
mp 497 32773 32832
intro 32833
spec 254 1 3855
mp 253 32835 3855
* 17 31606
s 32837
= 2054 32838
imp 32839 89
all 32840
imp 32841 89
s 59
* 6 32843
= 32844 484
spec 32840 32843 3855
s 64
* 208 32847
* 1 1
* 1 32849
s 32850
= 32848 32851
subst 1163 5 208 3855 5317
* 6 5
s 32854
* 12501 32855
= 32856 1
+ 32849 32850
+ 32849 32858
+ 32849 32859
+ 1 32860
+ 1 32861
+ 1 32862
+ 51 32863
+ 51 32864
* 208 208
* 208 32866
s 32867
* 6 6
* 6 32869
s 32870
= 1 32871
= 32871 1
+ 32864 51
+ 482 483
+ 482 32875
+ 482 32876
+ 5 32877
+ 5 32878
+ 5 32879
+ 51 32880
+ 32881 51
= 32882 1
+ 32863 51
+ 51 32884
+ 32880 51
+ 51 32886
= 32887 249
= 32886 1
+ 51 32862
+ 1 32890
spec 8306 32862 8308
+ 32862 51
+ 1 32893
+ 32879 51
+ 5 32895
= 32896 8
= 32895 1
+ 51 32861
+ 1 32899
spec 8306 32861 8308
+ 32861 51
+ 1 32902
+ 32878 51
+ 5 32904
= 32905 8
= 32904 1
+ 51 32860
+ 1 32908
spec 8306 32860 8308
+ 32860 51
+ 1 32911
+ 32877 51
+ 5 32913
= 32914 8
= 32913 1
+ 51 32859
+ 32849 32917
+ 482 249
+ 482 1
+ 51 32920
= 32919 32921
+ 31606 8
+ 31606 1
+ 5 32924
= 32923 32925
all 32926
spec 34 32849 3855
spec 32927 51 32928
spec 32922 32859 32929
+ 32859 51
+ 32849 32931
+ 32876 51
+ 482 32933
= 32934 32920
= 32933 1
+ 51 32858
+ 32849 32937
spec 32922 32858 32929
+ 32858 51
+ 32849 32940
+ 32875 51
+ 482 32942
= 32943 32920
= 32942 1
+ 51 32850
+ 32849 32946
spec 32922 32850 32929
+ 32850 51
+ 32849 32949
+ 483 51
+ 482 32951
= 32952 32920
+ 483 1
+ 1 483
= 32954 32955
spec 15 32850 3855
spec 32956 51 32957
refl 32950
law 32959
subst 32953 32949 32946 32958 32960
+ 32875 1
+ 482 32954
= 32962 32963
+ 31606 5
+ 32965 1
= 32966 32923
all 32967
spec 23 32849 3855
spec 32968 32850 32969
spec 32964 51 32970
subst 32945 32950 32947 32961 32971
subst 32945 32947 32937 32948 32972
refl 32941
law 32974
subst 32944 32940 32937 32973 32975
+ 32876 1
+ 482 32962
= 32977 32978
spec 32968 32858 32969
spec 32979 51 32980
subst 32936 32941 32938 32976 32981
subst 32936 32938 32917 32939 32982
refl 32932
law 32984
subst 32935 32931 32917 32983 32985
+ 32877 1
+ 482 32977
= 32987 32988
spec 32968 32859 32969
spec 32989 51 32990
subst 32916 32932 32918 32986 32991
subst 32916 32918 32908 32930 32992
refl 32912
law 32994
subst 32915 32911 32908 32993 32995
+ 32878 1
+ 5 32987
= 32997 32998
spec 22 32860 8330
spec 32999 51 33000
subst 32907 32912 32909 32996 33001
subst 32907 32909 32899 32910 33002
refl 32903
law 33004
subst 32906 32902 32899 33003 33005
+ 32879 1
+ 5 32997
= 33007 33008
spec 22 32861 8330
spec 33009 51 33010
subst 32898 32903 32900 33006 33011
subst 32898 32900 32890 32901 33012
refl 32894
law 33014
subst 32897 32893 32890 33013 33015
+ 32880 1
+ 5 33007
= 33017 33018
spec 22 32862 8330
spec 33019 51 33020
subst 32889 32894 32891 33016 33021
subst 32889 32891 32864 32892 33022
refl 32885
law 33024
subst 32888 32884 32864 33023 33025
+ 32881 1
+ 51 33017
= 33027 33028
spec 10389 32863 10390
spec 33029 51 33030
subst 32883 32885 32865 33026 33031
s 32864
= 1 32882
+ 32864 0
s 33035
+ 32881 0
s 33037
= 33038 208
add0 32864
law 33040
refl 33036
law 33042
subst 33039 33035 32864 33041 33043
addS 32864 0
law 33045
subst 32883 33036 33033 33044 33046
refl 32874
law 33048
subst 33034 32874 33033 33047 33049
= 32871 208
= 32870 1
+ 1 32849
+ 1 33053
+ 51 33054
* 249 33055
+ 5 482
+ 5 33057
+ 51 33058
* 5156 33059
= 33060 1
+ 1 32859
+ 33055 33062
+ 5 32876
+ 33059 33064
= 33065 1
+ 33054 33062
+ 51 33067
+ 33058 33064
+ 51 33069
= 33070 249
= 33069 1
+ 33053 33062
+ 1 33073
+ 33057 33064
+ 5 33075
= 33076 8
= 33075 1
+ 32849 33062
+ 1 33079
+ 482 33064
+ 5 33081
= 33082 8
+ 482 8
+ 5 32920
= 33084 33085
spec 32927 1 32928
spec 33086 32859 33087
refl 33080
law 33089
subst 33083 33079 32861 33088 33090
+ 33057 1
= 33092 33085
spec 22 32849 8330
spec 33093 33062 33094
subst 33078 33080 32862 33091 33095
refl 33074
law 33097
subst 33077 33073 32862 33096 33098
+ 33058 1
+ 5 33092
= 33100 33101
spec 22 33053 8330
spec 33102 33062 33103
subst 33072 33074 32863 33099 33104
refl 33068
law 33106
subst 33071 33067 32863 33105 33107
+ 33059 1
+ 51 33100
= 33109 33110
spec 10389 33054 10390
spec 33111 33062 33112
subst 33066 33068 32864 33108 33113
* 51 33055
* 1 33055
+ 33115 33116
* 51 33059
* 5 33059
+ 33118 33119
= 33120 1
+ 33055 33116
+ 33059 33119
= 33123 33109
= 33119 1
* 1 33054
+ 52 33126
* 5 33058
+ 29833 33128
= 33129 1
+ 1 33126
+ 5 33128
= 33132 8
= 33128 1
* 1 33053
+ 32849 33135
* 5 33057
+ 482 33137
= 33138 32920
* 5 8
+ 482 59
= 33140 33141
spec 73 1 29885
spec 33142 32849 33143
refl 33136
law 33145
subst 33139 33135 32858 33144 33146
spec 33142 33053 33143
subst 33134 33136 32859 33147 33148
refl 33131
law 33150
subst 33133 33126 32859 33149 33151
+ 1 33128
= 33129 33153
refl 33127
law 33155
subst 33154 52 1 29893 33156
subst 33130 33131 33062 33152 33157
spec 29900 33054 29901
subst 33125 33127 33062 33158 33159
refl 33122
law 33161
subst 33124 33116 33062 33160 33162
+ 1 33119
= 33120 33164
= 33118 1
* 51 33054
+ 10432 33167
* 51 33058
+ 10432 33169
= 33170 1
+ 51 33167
+ 51 33169
= 33173 249
= 33169 1
* 51 33053
+ 55 33176
* 51 33057
+ 343 33178
= 33179 1
+ 1 33176
+ 5 33178
= 33182 8
= 33178 1
* 51 32849
+ 55 33185
* 51 482
+ 343 33187
= 33188 1
+ 1 33185
+ 5 33187
= 33191 8
spec 56 32849 3855
refl 33190
law 33194
subst 33192 33185 32849 33193 33195
+ 1 33187
= 33188 33197
refl 33186
law 33199
subst 33198 55 1 11081 33200
subst 33189 33190 33053 33196 33201
spec 10458 1 10459
spec 10457 32849 33203
subst 33184 33186 33053 33202 33204
refl 33181
law 33206
subst 33183 33176 33053 33205 33207
+ 1 33178
= 33179 33209
refl 33177
law 33211
subst 33210 55 1 11081 33212
subst 33180 33181 33054 33208 33213
spec 10457 33053 33203
subst 33175 33177 33054 33214 33215
refl 33172
law 33217
subst 33174 33167 33054 33216 33218
+ 1 33169
= 33170 33220
refl 33168
law 33222
subst 33221 10432 51 10447 33223
subst 33171 33172 33055 33219 33224
spec 10454 33054 10460
subst 33166 33168 33055 33225 33226
refl 33117
law 33228
subst 33165 33115 33055 33227 33229
subst 33121 33122 33063 33163 33230
spec 5427 1 5428
spec 5426 33055 33232
subst 33061 33117 33063 33231 33233
subst 33061 33063 32864 33114 33234
* 249 32866
* 5156 32869
= 33237 5424
= 32869 1
* 249 249
* 5156 5156
= 33241 1
+ 249 33053
spec 10388 33053 32177
* 1 249
+ 10452 33245
* 51 5156
* 5 5156
+ 33247 33248
= 33249 1
+ 249 33245
+ 5156 33248
= 33252 10387
= 33248 1
+ 52 32849
+ 29833 482
+ 1 482
= 33256 33257
refl 33255
law 33259
subst 33258 52 1 29893 33260
spec 29900 1 29901
subst 33254 33255 33053 33261 33262
refl 33251
law 33264
subst 33253 33245 33053 33263 33265
+ 1 33248
= 33249 33267
= 33247 1
+ 10432 343
= 33270 1
+ 51 55
+ 51 343
= 33273 249
refl 33272
law 33275
subst 33274 55 1 11081 33276
+ 1 343
= 33270 33278
refl 10453
law 33280
subst 33279 10432 51 10447 33281
subst 33271 33272 249 33277 33282
spec 10454 1 10460
subst 33269 10453 249 33283 33284
refl 33246
law 33286
subst 33268 10452 249 33285 33287
subst 33250 33251 33243 33266 33288
spec 5426 249 33232
subst 33242 33246 33243 33289 33290
subst 33242 33243 33055 33244 33291
* 249 208
* 5156 6
= 33294 5424
refl 33293
law 33296
subst 33295 208 249 25014 33297
* 1 6
= 32869 33299
refl 32866
law 33301
subst 33300 208 249 25014 33302
subst 33239 33293 33240 33298 33303
subst 33239 33240 33055 33292 33304
refl 33236
law 33306
subst 33238 32866 33055 33305 33307
* 1 32869
= 32870 33309
refl 32867
law 33311
subst 33310 208 249 25014 33312
subst 33052 33236 33056 33308 33313
subst 33052 33056 32864 33235 33314
refl 32868
law 33316
subst 33051 32867 32864 33315 33317
subst 32873 33033 32874 33050 33318
subst 32873 32874 32865 33032 33319
subst 32872 32868 32865 33320 33317
+ 51 249
+ 51 33053
* 33322 33323
+ 51 5156
+ 51 33057
* 33325 33326
= 33327 1
+ 1 33062
+ 51 33329
+ 33323 33330
+ 5 33064
+ 51 33332
+ 33326 33333
= 33334 1
+ 33053 33330
+ 51 33336
+ 33057 33333
+ 51 33338
= 33339 249
= 33338 1
+ 32849 33330
+ 1 33342
+ 482 33333
+ 5 33344
= 33345 8
= 33344 1
+ 32849 33329
+ 51 33348
+ 482 33332
+ 51 33350
= 33351 249
= 33350 1
spec 33086 33062 33087
subst 33353 33080 32862 33091 33354
refl 33349
law 33356
subst 33352 33348 32862 33355 33357
spec 32922 33329 32929
subst 33347 33349 32890 33358 33359
refl 33343
law 33361
subst 33346 33342 32890 33360 33362
spec 33093 33330 33094
subst 33341 33343 32891 33363 33364
subst 33341 32891 32864 32892 33365
refl 33337
law 33367
subst 33340 33336 32864 33366 33368
+ 33326 1
+ 51 33092
= 33370 33371
spec 10389 33053 10390
spec 33372 33330 33373
subst 33335 33337 32865 33369 33374
* 51 33323
* 249 33323
+ 33376 33377
* 51 33326
* 5156 33326
+ 33379 33380
= 33381 1
+ 33323 33377
+ 33326 33380
= 33384 33370
= 33380 1
+ 1 32858
+ 33323 33387
+ 5 32875
+ 33326 33389
= 33390 1
+ 33053 33387
+ 51 33392
+ 33057 33389
+ 51 33394
= 33395 249
= 33394 1
+ 32849 33387
+ 1 33398
+ 482 33389
+ 5 33400
= 33401 8
spec 33086 32858 33087
refl 33399
law 33404
subst 33402 33398 33062 33403 33405
spec 33093 33387 33094
subst 33397 33399 33329 33406 33407
refl 33393
law 33409
subst 33396 33392 33329 33408 33410
spec 33372 33387 33373
subst 33391 33393 33330 33411 33412
* 1 33323
+ 33376 33414
* 5 33326
+ 33379 33416
= 33417 1
+ 33323 33414
+ 33326 33416
= 33420 33370
= 33416 1
+ 52 33135
+ 29833 33137
= 33424 1
+ 1 33135
+ 5 33137
= 33427 8
refl 33426
law 33429
subst 33428 33135 32858 33144 33430
+ 1 33137
= 33424 33432
refl 33423
law 33434
subst 33433 52 1 29893 33435
subst 33425 33426 33387 33431 33436
spec 29900 33053 29901
subst 33422 33423 33387 33437 33438
refl 33419
law 33440
subst 33421 33414 33387 33439 33441
+ 1 33416
= 33417 33443
= 33379 1
+ 10432 33176
+ 10432 33178
= 33447 1
+ 51 33176
+ 51 33178
= 33450 249
refl 33449
law 33452
subst 33451 33176 33053 33205 33453
= 33447 33209
refl 33446
law 33456
subst 33455 10432 51 10447 33457
subst 33448 33449 33323 33454 33458
spec 10454 33053 10460
subst 33445 33446 33323 33459 33460
refl 33415
law 33462
subst 33444 33376 33323 33461 33463
subst 33418 33419 33388 33442 33464
spec 5426 33323 33232
subst 33386 33415 33388 33465 33466
subst 33386 33388 33330 33413 33467
refl 33383
law 33469
subst 33385 33377 33330 33468 33470
+ 1 33380
= 33381 33472
refl 33378
law 33474
subst 33473 33376 33323 33461 33475
subst 33382 33383 33331 33471 33476
* 33325 1
+ 55 5424
= 33478 33479
spec 5427 249 5428
spec 33480 33323 33481
subst 33328 33378 33331 33477 33482
subst 33328 33331 32865 33375 33483
* 208 1
s 33485
* 33322 33486
* 33325 32855
= 33488 33478
= 32855 1
+ 33053 51
+ 33057 51
= 33492 1
+ 51 32849
+ 1 33494
spec 8306 32849 8308
+ 32849 51
+ 1 33497
+ 482 51
+ 5 33499
= 33500 8
= 32920 33257
spec 15 32849 3855
spec 33502 51 33503
refl 33498
law 33505
subst 33501 33497 33494 33504 33506
spec 33093 51 33094
subst 33493 33498 33495 33507 33508
subst 33493 33495 33323 33496 33509
s 33053
= 1 33492
+ 33053 0
s 33513
+ 33057 0
s 33515
= 33516 208
add0 33053
law 33518
refl 33514
law 33520
subst 33517 33513 33053 33519 33521
addS 33053 0
law 33523
subst 33493 33514 33511 33522 33524
refl 33491
law 33526
subst 33512 33491 33511 33525 33527
= 32855 208
= 32854 1
* 249 1
* 5156 5
= 33532 1
+ 55 32849
+ 343 482
= 33535 33257
refl 33534
law 33537
subst 33536 55 1 11081 33538
spec 5426 1 33232
subst 33533 33534 33053 33539 33540
= 32854 64
refl 33485
law 33543
subst 33542 208 249 25014 33544
subst 33530 33531 33053 33541 33545
refl 33486
law 33547
subst 33529 33485 33053 33546 33548
subst 33490 33511 33491 33528 33549
subst 33490 33491 33323 33510 33550
refl 33487
law 33552
subst 33489 33486 33323 33551 33553
* 1 32855
= 32856 33555
s 208
= 12501 1
+ 249 51
+ 5156 51
= 33560 1
+ 51 3469
+ 51 5159
= 33563 249
refl 33562
law 33565
subst 33564 3469 249 24993 33566
spec 10388 51 32177
subst 33561 33562 33322 33567 33568
s 249
= 1 33560
+ 249 0
s 33572
+ 5156 0
s 33574
= 33575 208
add0 249
law 33577
refl 33573
law 33579
subst 33576 33572 249 33578 33580
addS 249 0
law 33582
subst 33561 33573 33570 33581 33583
refl 33559
law 33585
subst 33571 33559 33570 33584 33586
= 12501 208
refl 33557
law 33589
subst 33588 208 249 25014 33590
subst 33558 33570 33559 33587 33591
subst 33558 33559 33322 33569 33592
* 33557 33486
refl 33594
law 33595
subst 33556 33557 33322 33593 33596
subst 32857 33487 33324 33554 33597
subst 32857 33324 32865 33484 33598
subst 32857 32865 32868 33321 33599
subst 32852 208 5 32853 33600
mp 32845 32846 33601
intro 33602
mp 32842 3855 33603
intro 33604
gen 33605
mp 211 32836 33606
intro 33607
dne 33608
intro 33609
gen 33610
mp 490 32834 33611
intro 33612
imp 470 89
all 33614
= 28487 17
imp 33616 89
all 33617
imp 33618 89
imp 33619 89
imp 750 33620
imp 33621 89
imp 33622 89
all 33623
imp 33624 89
* 208 5
spec 278 33626 3855
spec 33625 17 33627
imp 758 89
all 33629
imp 33630 89
spec 33629 1 3855
imp 28494 758
* 523 1
+ 33634 5
= 33635 646
imp 33636 89
all 33637
imp 33638 89
imp 33639 89
imp 25521 33640
imp 33641 89
imp 33642 25530
all 33643
= 463 653
imp 33645 89
all 33646
imp 33647 89
imp 33648 89
imp 367 33649
imp 33650 89
= 653 369
imp 33652 89
all 33653
imp 33654 89
imp 33655 89
imp 367 33656
imp 33657 89
imp 33651 33658
all 33659
all 33660
spec 474 127 3855
spec 33661 17 33662
spec 33644 5 33663
spec 33633 1 33664
mp 470 33665 3855
mp 376 33632 33666
intro 33667
mp 33631 3855 33668
intro 33669
gen 33670
mp 33615 33628 33671
intro 33672
dne 33673
gen 33674
gen 33675
gen 33676
mp 481 33613 33677
intro 33678
mp 469 3855 28633
intro 33680
dne 33681
mp 367 3855 33682
mp 467 3855 3855
intro 33684
intro 33685
mp 469 3855 33686
intro 33687
dne 33688
spec 602 1 3855
= 1 28646
subst 33691 463 142 3855 28654
subst 7468 463 369 28655 33692
mp 370 33690 33693
intro 33694
mp 604 3855 33695
intro 33696
gen 33697
mp 466 33689 33698
intro 33699
dne 33700
mp 373 33683 33701
intro 33702
intro 33703
gen 33704
gen 33705
gen 33706
gen 33707
mp 475 33679 33708
intro 33709
= 8 261
imp 33711 89
all 33712
imp 33713 89
imp 33714 447
imp 253 33715
all 33716
imp 33717 451
imp 33718 89
imp 33719 89
imp 253 33720
imp 33721 89
imp 33722 89
all 33723
imp 33724 89
imp 459 33725
all 33726
imp 2180 447
imp 253 33728
all 33729
imp 33730 215
imp 33731 89
imp 33732 89
imp 253 33733
imp 33734 89
imp 33735 89
all 33736
imp 33737 89
ind 459
= 59 183
imp 33740 89
all 33741
imp 33742 89
imp 2180 33743
imp 253 33744
all 33745
imp 117 89
imp 33746 33747
imp 33748 89
imp 33749 89
imp 259 33750
imp 33751 89
spec 33736 208 3855
mp 259 3855 32142
= 249 0
imp 33755 89
all 33756
imp 33757 89
spec 196 0 3855
spec 6959 1 6960
spec 6958 0 33760
mp 253 33761 3855
mp 2180 33762 3855
mp 33758 33759 33763
intro 33764
dne 33765
intro 33766
intro 33767
gen 33768
mp 33746 3855 33769
mp 117 33770 3865
intro 33771
mp 33749 33754 33772
intro 33773
mp 33752 33753 33774
intro 33775
mp 33738 33739 33776
= 8 695
imp 33778 89
all 33779
imp 33780 89
imp 33781 447
imp 253 33782
all 33783
imp 769 89
imp 33784 33785
imp 33786 89
imp 33787 89
imp 253 33788
imp 33789 89
imp 33790 89
all 33791
imp 33792 89
* 5 183
= 249 33794
imp 33795 89
all 33796
imp 33797 89
* 17 261
= 59 33799
imp 33800 89
all 33801
imp 33802 89
imp 33714 33803
imp 253 33804
all 33805
= 128 33794
imp 33807 89
all 33808
imp 33809 89
imp 33810 89
imp 33806 33811
imp 33812 89
imp 33813 89
imp 33798 33814
imp 33815 89
spec 33791 33299 3855
spec 417 6 12472
mp 253 33818 3855
spec 259 5 3855
mp 24644 33819 33820
mp 33798 3855 33821
= 1 183
imp 33823 89
spec 17039 183 17041
imp 505 558
imp 253 33826
spec 33827 1 3855
mp 253 33828 3855
spec 246 17 17669
spec 224 183 29187
mp 33714 33831 3855
mp 33824 33832 3855
mp 265 33830 33833
mp 443 33829 33834
mp 447 33825 33835
mp 33803 3855 33836
intro 33837
= 64 33794
spec 33801 5 3855
= 1729 33799
subst 3608 1 183 3855 5574
* 1 261
= 266 33843
spec 66 183 3855
spec 33844 5 33845
subst 33841 183 1 33842 33846
mp 33839 33840 33847
intro 33848
mp 33803 3855 33849
intro 33850
mp 33824 33838 33851
intro 33852
dne 33853
intro 33854
intro 33855
gen 33856
mp 33806 3855 33857
= 8 33794
imp 33859 89
all 33860
imp 33861 89
spec 13866 1 13867
spec 29331 33299 33863
mp 136 33864 3855
spec 438 1 3855
spec 437 6 33866
mp 24644 33867 33820
mp 33862 33865 33868
mp 33810 33858 33869
intro 33870
mp 33813 33822 33871
intro 33872
mp 33816 33817 33873
intro 33874
intro 33875
mp 136 3855 3855
intro 33877
intro 33878
mp 452 3855 33879
intro 33880
dne 33881
mp 136 33876 33882
intro 33883
mp 450 3855 3855
intro 33885
intro 33886
mp 452 3855 33887
intro 33888
dne 33889
mp 450 33884 33890
intro 33891
mp 453 3855 3855
intro 33893
intro 33894
mp 455 3855 33895
intro 33896
dne 33897
mp 453 33892 33898
intro 33899
mp 455 3855 27838
intro 33901
dne 33902
mp 253 33900 33903
intro 33904
mp 456 33905 3855
mp 33793 3855 33906
intro 33907
gen 33908
mp 458 3855 33909
intro 33910
dne 33911
intro 33912
gen 33913
mp 33727 33777 33914
gen 33915
mp 461 33710 33916
intro 33917
+ 10405 1
= 33919 69
imp 33920 89
all 33921
imp 33922 89
= 25 10405
imp 33924 89
all 33925
imp 33926 89
= 128 10407
imp 33928 89
all 33929
imp 33930 89
+ 10407 1
= 33932 5
imp 33933 89
all 33934
imp 33935 89
imp 33936 136
imp 33931 33937
spec 29332 29833 29333
spec 33938 59 33939
= 5 29833
spec 29190 29833 29191
= 1 10405
refl 29833
law 33944
subst 33943 29833 5 23494 33945
mp 33941 33942 33946
mp 33927 33940 33947
= 33932 163
imp 33949 89
all 33950
imp 33951 89
imp 253 33952
imp 17554 33953
= 162 2273
imp 33955 89
all 33956
imp 33957 89
imp 123 33958
imp 29376 33959
all 33960
= 5975 163
imp 33962 89
all 33963
imp 33964 89
imp 123 33965
imp 18416 33966
all 33967
all 33968
spec 172 5 3855
spec 33969 5 33970
spec 33961 51 33971
spec 33954 1 33972
mp 5061 33973 5277
mp 253 33974 3855
mp 33923 33948 33975
intro 33976
gen 33977
gen 33978
mp 439 33918 33979
intro 33980
= 1132 309
imp 33982 89
all 33983
imp 33984 89
* 127 64
= 33986 69
spec 33983 64 3855
* 142 12160
= 33989 1
* 420 5
* 2273 17
= 33992 1729
refl 33991
law 33994
subst 33993 420 17 3855 33995
= 1 33992
spec 16578 5 16584
subst 33997 33991 33986 33998 33995
subst 33990 33991 69 33996 33999
mp 33987 33988 34000
intro 34001
mp 33985 3855 34002
intro 34003
gen 34004
mp 423 3855 34005
intro 34006
dne 34007
intro 34008
gen 34009
gen 34010
gen 34011
mp 432 33981 34012
intro 34013
+ 10432 1
= 34015 69
imp 34016 89
all 34017
imp 34018 89
= 249 10432
imp 34020 89
all 34021
imp 34022 89
= 34015 5
imp 34024 89
all 34025
imp 34026 89
imp 34027 253
imp 34023 34028
spec 6959 10432 6960
spec 34029 59 34030
= 51 10432
= 51 1
imp 34033 253
spec 125 51 3855
spec 34034 10432 34035
= 1 10432
refl 10432
law 34038
subst 34037 10432 51 10447 34039
mp 34032 34036 34040
mp 34023 34031 34041
= 34015 163
imp 34043 89
all 34044
imp 34045 89
imp 253 34046
imp 304 34047
= 29383 2273
imp 34049 89
all 34050
imp 34051 89
imp 123 34052
imp 501 34053
all 34054
spec 29398 5 29399
spec 34055 51 34056
spec 34048 1 34057
mp 331 34058 3855
mp 253 34059 3855
mp 34019 34042 34060
intro 34061
intro 34062
gen 34063
gen 34064
mp 419 34014 34065
intro 34066
= 51 388
imp 34068 89
all 34069
imp 34070 89
imp 34071 89
imp 386 34072
imp 34073 89
imp 26649 34074
imp 361 34075
all 34076
all 34077
imp 34078 26668
imp 34079 89
imp 34080 89
imp 26642 34081
imp 34082 89
imp 34083 89
all 34084
imp 34085 89
spec 409 51 3855
= 379 26709
imp 34088 89
all 34089
imp 34090 89
+ 26714 377
= 51 34092
imp 34093 89
all 34094
imp 34095 89
imp 34096 89
imp 34091 34097
imp 34098 89
imp 26706 34099
imp 361 34100
all 34101
all 34102
imp 34103 26727
imp 34104 89
imp 34105 89
imp 26691 34106
imp 34107 89
spec 34084 51 3855
mp 34103 3855 26806
mp 26691 34110 26783
intro 34111
mp 34105 26784 34112
intro 34113
mp 34108 34109 34114
intro 34115
mp 34086 34087 34116
intro 34117
mp 411 34067 34118
intro 34119
imp 18000 89
imp 1175 206
imp 2350 89
all 34123
imp 34124 89
imp 501 34125
imp 34126 89
imp 34122 34127
imp 34128 89
imp 34129 89
all 34130
imp 34131 89
spec 34130 5 3855
imp 314 5958
imp 2350 5986
all 34135
imp 5297 6013
all 34137
all 34138
spec 325 127 3855
spec 34139 17 34140
spec 34136 5 34141
spec 34134 1 34142
mp 288 34143 3855
mp 321 34133 34144
intro 34145
mp 34132 3855 34146
intro 34147
gen 34148
mp 290 3855 34149
intro 34150
dne 34151
mp 34121 3855 34152
intro 34153
gen 34154
mp 293 24575 34155
intro 34156
dne 34157
mp 338 3855 34158
intro 34159
* 5 0
+ 34161 1
= 34162 17
imp 34163 89
imp 521 34164
imp 34165 89
imp 34166 89
all 34167
imp 34168 89
imp 253 34169
imp 34170 89
imp 24903 34171
imp 34172 89
spec 336 0 3855
mp 34170 24924 24626
intro 34175
mp 34173 34174 34176
intro 34177
mp 338 3855 34178
intro 34179
mp 207 34160 34180
intro 34181
dne 34182
gen 34183
gen 34184
mp 340 34120 34185
intro 34186
mp 300 3855 24660
spec 315 1 3855
mp 288 34189 3855
intro 34190
intro 34191
mp 318 34188 34192
intro 34193
intro 34194
gen 34195
gen 34196
gen 34197
gen 34198
mp 326 34187 34199
intro 34200
imp 17994 89
all 34202
imp 34203 89
imp 18007 89
all 34205
imp 34206 89
+ 2054 5
= 34208 142
imp 34209 89
all 34210
imp 34211 89
imp 34212 89
imp 4176 34213
imp 34214 89
imp 34215 89
all 34216
spec 278 1 3855
spec 277 17 34218
+ 18457 1
= 34220 506
imp 34221 89
imp 17668 34222
imp 34223 89
imp 34224 89
all 34225
imp 34226 89
imp 34227 89
all 34228
imp 34229 89
+ 702 1
= 34231 646
imp 34232 89
imp 31372 34233
imp 34234 89
imp 34235 89
all 34236
imp 34237 89
imp 34238 89
all 34239
imp 34240 89
spec 34239 1 3855
imp 720 34210
imp 34243 89
spec 34225 5 3855
mp 34209 28845 3855
intro 34246
mp 34244 34245 34247
intro 34248
mp 34227 34242 34249
intro 34250
mp 34241 3855 34251
intro 34252
gen 34253
mp 34211 3855 34254
intro 34255
dne 34256
intro 34257
mp 34212 3855 3855
intro 34259
intro 34260
mp 34214 3855 34261
intro 34262
dne 34263
mp 34212 34258 34264
intro 34265
mp 4176 3855 3855
intro 34267
intro 34268
mp 34214 3855 34269
intro 34270
dne 34271
mp 4176 34266 34272
intro 34273
mp 34215 34274 3855
mp 34230 3855 34275
intro 34276
gen 34277
mp 34217 34219 34278
intro 34279
dne 34280
subst 34207 208 5 32853 34281
mp 34204 3855 34282
intro 34283
gen 34284
mp 211 32836 34285
intro 34286
dne 34287
intro 34288
gen 34289
gen 34290
mp 297 34201 34291
intro 34292
= 267 183
imp 34294 89
all 34295
imp 34296 89
imp 34297 89
imp 265 34298
imp 34299 89
imp 34300 89
all 34301
imp 34302 89
imp 277 34303
all 34304
= 34208 0
imp 34306 89
all 34307
imp 34308 89
imp 34309 89
imp 4176 34310
imp 34311 89
imp 34312 89
all 34313
imp 34314 89
ind 277
+ 58 0
= 34317 0
imp 34318 89
all 34319
imp 34320 89
imp 34321 89
imp 259 34322
imp 34323 89
spec 34313 0 3855
* 208 0
+ 34326 0
= 34327 0
spec 34319 0 3855
* 6 0
+ 34330 0
= 34331 1
mul0 208
law 34333
add0 34326
law 34335
subst 34332 34326 0 34334 34336
mp 34328 34329 34337
intro 34338
mp 34321 33754 34339
intro 34340
mp 34324 34325 34341
intro 34342
mp 34315 34316 34343
+ 705 5
= 34345 261
imp 34346 89
all 34347
imp 34348 89
imp 34349 89
imp 17668 34350
imp 34351 89
imp 34352 89
all 34353
imp 34354 89
mp 271 3855 3855
intro 34356
intro 34357
mp 273 3855 34358
intro 34359
dne 34360
+ 20729 5
= 34362 695
imp 34363 89
all 34364
imp 34365 89
imp 34366 89
imp 31372 34367
imp 34368 89
imp 34369 89
all 34370
imp 34371 89
= 6 261
imp 34373 89
= 25727 695
imp 34375 89
all 34376
imp 34377 89
+ 705 183
= 34379 261
imp 34380 89
all 34381
imp 34382 89
imp 34383 89
imp 34378 34384
imp 34385 89
spec 34370 6 3855
imp 5152 89
= 25732 5
imp 34389 89
all 34390
imp 34391 89
imp 34388 34392
imp 4213 34393
spec 225 6 3855
spec 34394 261 34395
mp 27872 34396 3855
mp 34374 34397 3855
mp 34378 3855 34398
+ 266 6
= 34400 183
spec 34381 1 3855
+ 702 183
= 34403 1
s 267
s 28676
= 34406 208
refl 34405
law 34408
subst 34407 267 17 3855 34409
addS 266 5
law 34411
subst 34404 34405 183 34410 34412
mp 34401 34402 34413
intro 34414
mp 34383 34399 34415
intro 34416
mp 34386 34387 34417
intro 34418
mp 34372 3855 34419
intro 34420
+ 705 0
= 34422 261
imp 34423 89
all 34424
imp 34425 89
imp 34426 89
imp 14900 34427
imp 34428 89
spec 34370 0 3855
spec 259 127 3855
mp 14900 3855 34431
* 261 208
+ 34433 0
= 34434 183
spec 34424 208 3855
+ 29092 0
= 34437 1
+ 266 261
= 28938 1
+ 64 1
+ 64 183
= 34441 34442
= 1 695
refl 6
law 34445
subst 33823 6 261 3855 34446
refl 261
law 34448
subst 34444 261 6 34447 34449
+ 58 6
refl 34451
law 34452
subst 34443 6 261 34450 34453
subst 34440 34400 183 34413 34454
mulS 261 1
law 34456
add0 34433
law 34458
subst 34438 34433 34439 34457 34459
subst 34438 34439 183 34455 34460
mp 34435 34436 34461
intro 34462
mp 34426 34432 34463
intro 34464
mp 34429 34430 34465
intro 34466
mp 34372 3855 34467
intro 34468
mp 34374 34421 34469
intro 34470
dne 34471
mp 34372 3855 34472
intro 34473
gen 34474
mp 270 34361 34475
intro 34476
dne 34477
intro 34478
mp 273 3855 28829
intro 34480
dne 34481
mp 265 34479 34482
mp 34355 3855 34483
intro 34484
gen 34485
mp 276 3855 34486
intro 34487
dne 34488
intro 34489
gen 34490
mp 34305 34344 34491
gen 34492
mp 279 34293 34493
intro 34494
gen 24650
mp 260 34495 34496
intro 34497
spec 213 1 3855
mp 207 34499 13827
intro 34500
gen 34501
mp 255 34498 34502
intro 34503
+ 5163 1
= 34505 5159
imp 34506 89
all 34507
imp 34508 89
= 10589 18
imp 34510 89
all 34511
imp 34512 89
imp 34513 1693
all 34514
spec 181 5 3855
spec 34515 1 34516
spec 179 51 34517
= 184 5159
imp 34519 89
all 34520
imp 34521 89
= 34505 183
imp 34523 89
all 34524
imp 34525 89
+ 9579 1
= 34527 261
imp 34528 89
all 34529
imp 34530 89
= 34527 5
imp 34532 89
all 34533
imp 34534 89
imp 4213 34535
imp 34531 34536
+ 9744 1
= 34538 17
imp 34539 89
all 34540
imp 34541 89
= 34538 5
imp 34543 89
all 34544
imp 34545 89
imp 123 34546
imp 34542 34547
all 34548
spec 140 5159 3855
spec 34549 6 34550
spec 34537 3469 34551
= 5159 6
imp 5165 34535
spec 125 5159 3855
spec 34554 6 34555
subst 33823 6 5156 5190 34446
subst 5165 5156 6 34557 5162
mp 34553 34556 34558
mp 34526 34552 34559
= 7 5159
imp 34561 89
all 34562
imp 34563 89
imp 201 4213
imp 18432 34565
spec 5121 208 5122
spec 34566 3469 34567
mp 188 34568 3855
= 208 3469
spec 24987 3469 24988
subst 24994 3469 249 24993 25005
subst 24986 249 3469 34572 25014
mp 34570 34571 34573
mp 34564 34569 34574
mp 34522 34560 34575
mp 34509 34518 34576
intro 34577
gen 34578
gen 34579
mp 248 34504 34580
intro 34581
imp 132 89
= 236 235
= 235 22987
imp 34585 17718
imp 32147 34586
= 22987 236
imp 34588 1915
imp 1693 34589
all 34590
spec 241 5 3855
spec 34591 17 34592
spec 34587 1 34593
imp 33785 505
spec 221 17 3855
spec 34595 5 34596
mp 34583 34597 3855
mp 517 34594 34598
* 127 6
= 1 34600
refl 235
law 34602
subst 34601 235 236 3855 34603
mp 34584 34599 34604
subst 1163 5 17 34605 5317
mp 37 3855 34606
intro 34607
= 22987 235
imp 34609 12855
imp 147 34610
* 142 208
= 34612 236
imp 34613 14043
imp 13859 34614
all 34615
spec 241 17 3855
spec 34616 5 34617
spec 34611 1 34618
mp 132 34619 3855
mp 237 34620 3855
mp 37 3855 34621
intro 34622
mp 34583 34608 34623
intro 34624
dne 34625
intro 34626
gen 34627
gen 34628
gen 34629
mp 245 34582 34630
intro 34631
= 33299 0
= 142 143
= 1 13684
refl 10507
law 34636
subst 34635 10507 127 18038 34637
subst 34634 0 1 5890 34638
subst 6292 128 17 3855 34639
intro 34640
= 34441 0
= 30426 0
imp 34643 206
spec 233 64 3855
spec 34644 1 34645
+ 12160 5
= 34647 1
= 1 33794
mulS 1 5
law 34650
refl 33299
law 34652
subst 34649 33299 34441 34651 34653
subst 34648 33299 0 3855 34654
mp 34642 34646 34655
mp 206 34641 34656
intro 34657
+ 34600 33299
+ 34600 0
= 34659 34660
+ 1 33794
= 34662 7276
= 33794 0
imp 34663 34664
+ 1 33799
= 34666 13
= 33799 5
imp 34667 34668
all 34669
spec 46 33299 3855
spec 34670 0 34671
spec 34665 34600 34672
* 142 183
+ 34674 33794
= 34675 1
* 128 6
* 5070 183
= 34678 1
* 17 6
* 127 183
= 34681 1
+ 34674 0
= 1 34683
add0 34600
law 34685
refl 34660
law 34687
subst 34684 34660 34600 34686 34688
= 1 34674
refl 34600
law 34691
subst 34690 34600 34680 3855 34692
subst 34682 34600 34660 34689 34693
* 1 183
= 34678 34695
refl 34677
law 34697
subst 34696 128 17 3855 34698
subst 34679 34680 34660 34694 34699
+ 12170 127
+ 64 34701
+ 1 34702
= 1 34678
* 3397 5156
* 11119 10342
= 34706 1
+ 1 64
+ 34708 34701
+ 32391 1
+ 5 30426
= 34710 34711
spec 22 64 8330
spec 34712 34701 34713
* 1 5156
* 127 5156
+ 34715 34716
* 5 10342
* 142 10342
+ 34718 34719
= 34720 1
+ 34708 34716
+ 32391 34719
= 34723 34710
= 34719 1
+ 127 12170
spec 9815 12170 9816
+ 10407 163
+ 17084 161
= 34729 1
+ 127 163
+ 142 161
= 34732 143
refl 34731
law 34734
subst 34733 163 12170 23016 34735
= 34729 26552
spec 53 127 3855
refl 34728
law 34739
subst 34737 10407 127 34738 34740
subst 34730 34731 34726 34736 34741
* 142 249
+ 17084 1132
= 34743 34744
spec 32458 51 32459
spec 34745 5 34746
subst 34725 34728 34726 34742 34747
subst 34725 34726 34701 34727 34748
refl 34722
law 34750
subst 34724 34716 34701 34749 34751
+ 1 34719
= 34720 34753
= 34718 1
+ 52 64
+ 29833 12160
+ 1 12160
= 34757 34758
refl 34756
law 34760
subst 34759 52 1 29893 34761
spec 29900 5 29901
subst 34755 34756 34708 34762 34763
refl 34717
law 34765
subst 34754 34715 34708 34764 34766
subst 34721 34722 34709 34752 34767
* 11119 1
+ 59 1132
= 34769 34770
spec 79 127 29911
spec 34771 5156 34772
subst 34707 34717 34709 34768 34773
subst 34707 34709 34703 34714 34774
* 3397 6
* 11119 183
= 34777 34769
refl 34776
law 34779
subst 34778 6 5156 5190 34780
spec 9815 1 9816
subst 34696 128 3397 34782 34698
subst 34679 34776 34705 34781 34783
subst 34679 34705 34703 34775 34784
subst 34704 34677 34703 34785 34698
+ 34701 34708
+ 2459 142
+ 34788 32391
= 34789 1
+ 64 127
+ 1 34791
+ 12170 34792
+ 12160 142
+ 5 34794
+ 2459 34795
= 34796 1
+ 12170 34791
+ 1 34798
+ 2459 34794
+ 5 34800
= 34801 8
+ 2459 30426
+ 12160 26402
= 34803 34804
spec 32562 64 32563
spec 34805 127 34806
refl 34799
law 34808
subst 34802 34798 34702 34807 34809
spec 32562 1 32563
spec 31640 34791 34811
subst 34797 34799 34703 34810 34812
+ 127 34708
+ 12170 34814
+ 142 32391
+ 2459 34816
= 34817 26402
= 34816 1
+ 127 64
+ 1 34820
+ 142 12160
+ 5 34822
= 34823 8
spec 9815 64 9816
refl 34821
law 34826
subst 34824 34820 34791 34825 34827
spec 10540 64 30200
subst 34819 34821 34792 34828 34829
refl 34815
law 34831
subst 34818 34814 34792 34830 34832
+ 34788 1
+ 2459 143
= 34834 34835
+ 1034 5
+ 34837 1
= 34838 32558
all 34839
spec 23 12170 3855
spec 34840 127 34841
spec 34836 34708 34842
subst 34790 34815 34793 34833 34843
subst 34790 34793 34703 34813 34844
+ 34701 33299
+ 34788 33794
= 34847 34834
= 33794 1
= 33794 59
subst 34850 6 5156 5190 34653
subst 34849 34715 34708 34764 34851
refl 34846
law 34853
subst 34848 33299 34708 34852 34854
= 34675 34662
= 34674 1
= 34674 1132
subst 34858 6 5156 5190 34692
subst 34857 34716 34701 34749 34859
refl 34659
law 34861
subst 34856 34600 34701 34860 34862
subst 34676 34846 34787 34855 34863
subst 34676 34787 34703 34845 34864
subst 34676 34703 34677 34786 34865
subst 34676 34677 34660 34700 34866
mp 34661 34673 34867
mp 34633 34658 34868
mp 12855 3855 34869
intro 34870
gen 34871
mp 131 3855 34872
intro 34873
dne 34874
intro 34875
intro 34876
gen 34877
gen 34878
gen 34879
mp 242 34632 34880
intro 34881
+ 5 208
= 34883 0
= 208 0
imp 34884 34885
imp 232 34886
all 34887
= 7276 0
imp 34889 1778
ind 232
mp 34890 34891 14122
= 9 0
nz 8
law 34894
s 18
= 34896 1
+ 17 6
= 1 34898
addS 5 1
law 34900
refl 34883
law 34902
subst 34899 34883 9 34901 34903
subst 34897 34883 0 3855 34904
mp 34893 34895 34905
intro 34906
dne 34907
intro 34908
intro 34909
gen 34910
mp 34888 34892 34911
gen 34912
mp 234 34882 34913
intro 34914
spec 5121 1 5122
spec 4215 5 34916
spec 26000 1 26001
mp 123 34918 3855
mp 202 34919 3855
mp 201 34917 34920
mp 219 34921 3855
mp 26788 26789 34922
intro 34923
dne 34924
intro 34925
intro 34926
gen 34927
gen 34928
mp 230 34915 34929
intro 34930
mp 207 34499 3855
spec 985 1 3855
+ 695 5
= 34934 1
= 1 148
refl 150
law 34937
subst 34936 150 17 3855 34938
subst 1283 17 150 34939 4031
= 34934 143
+ 51 3397
+ 127 208
+ 142 6
= 1 34944
= 34944 1
+ 142 5156
= 34947 1
+ 51 5070
= 34949 249
refl 10536
law 34951
subst 34950 128 3397 34782 34952
spec 9758 1 9763
subst 34948 10536 34942 34953 34954
= 34944 143
refl 34943
law 34957
subst 34956 208 249 25014 34958
subst 34946 10535 34942 34955 34959
subst 34945 34943 34942 34960 34958
+ 9792 1
+ 9754 5
= 34963 1
+ 9754 1
= 34965 9757
spec 10389 127 10390
spec 34966 1 34967
subst 34964 10536 34942 34953 34968
= 34934 13
refl 799
law 34971
subst 34970 261 9792 26578 34972
subst 34935 34962 34942 34969 34973
subst 34935 34942 34943 34961 34974
subst 34941 208 5 32853 34975
subst 34935 150 17 34940 34976
mp 4206 34933 34977
intro 34978
mp 987 3855 34979
intro 34980
gen 34981
mp 211 34932 34982
intro 34983
dne 34984
mp 4209 3855 34985
intro 34986
= 127 128
subst 34988 0 1 5890 23529
subst 5514 25 5 3855 34989
mp 37 3855 34990
intro 34991
dne 34992
mp 4209 3855 34993
intro 34994
mp 207 34987 34995
intro 34996
dne 34997
mp 4209 3855 34998
intro 34999
gen 35000
mp 122 3855 35001
intro 35002
dne 35003
intro 35004
intro 35005
gen 35006
gen 35007
mp 226 34931 35008
intro 35009
imp 201 89
= 8 183
imp 35012 89
all 35013
imp 35014 89
imp 35011 35015
all 35016
imp 221 35017
all 35018
imp 112 89
imp 35020 2180
all 35021
ind 221
mp 112 3855 4221
intro 35024
dne 35025
intro 35026
gen 35027
mp 35022 35023 35028
spec 190 1 3855
spec 189 17 35030
spec 34595 1 3855
imp 769 18396
spec 190 17 3855
spec 35033 1 35034
mp 136 35035 3855
subst 5118 208 5 32853 35036
mp 4209 3855 35037
intro 35038
mp 451 35032 35039
mp 443 35031 35040
subst 33781 208 5 32853 35041
mp 17584 3855 35042
intro 35043
gen 35044
mp 211 34932 35045
intro 35046
dne 35047
mp 35015 3855 35048
intro 35049
spec 112 6 3855
subst 33714 0 1 5890 35051
mp 35015 3855 35052
intro 35053
mp 207 35050 35054
intro 35055
dne 35056
intro 35057
gen 35058
intro 35059
gen 35060
mp 35019 35029 35061
mp 222 35010 35062
intro 35063
imp 34885 89
= 6 208
imp 35066 89
all 35067
imp 35068 89
imp 35065 35069
imp 213 35070
all 35071
= 0 208
imp 35073 89
all 35074
imp 35075 89
imp 1787 35076
ind 213
dne 22161
intro 35079
mp 35077 35078 35080
= 208 208
spec 35067 1 3855
refl 208
law 35084
mp 35082 35083 35085
intro 35086
intro 35087
intro 35088
gen 35089
mp 35072 35081 35090
mp 214 35064 35091
intro 35092
mp 201 34917 3855
spec 124 5 4028
subst 1163 5 1 3855 5317
mp 3608 35095 35096
mp 219 35094 35097
mp 26788 26789 35098
intro 35099
intro 35100
gen 35101
gen 35102
mp 205 35093 35103
intro 35104
nz 1
law 35106
= 34883 5166
+ 1 6
= 35109 7276
= 6 0
imp 35110 35111
= 7221 13
= 183 5
imp 35113 35114
all 35115
spec 46 208 3855
spec 35116 0 35117
spec 35112 5 35118
= 34898 1
= 1 5168
refl 5166
law 35122
subst 35121 5166 5 5172 35123
subst 32157 5 5166 35124 3855
+ 17 5156
= 35126 1
spec 8317 1 8323
subst 35127 8305 32154 32164 35128
= 34898 25
subst 35130 208 249 25014 34903
subst 35120 8304 32154 35129 35131
subst 35120 32154 7 32175 35132
subst 35120 7 5166 35125 35133
mp 35108 35119 35134
mp 34885 35107 35135
mp 89 3855 35136
intro 35137
gen 35138
mp 194 3855 35139
intro 35140
dne 35141
intro 35142
gen 35143
mp 197 35105 35144
intro 35145
spec 18430 1 3855
= 6091 208
= 1 150
refl 25
law 35150
subst 35149 25 5 3855 35151
subst 1163 5 25 35152 5317
= 6091 1
+ 51 42
s 25
= 1 6092
= 6092 1
+ 42 51
+ 6197 51
= 35160 1
+ 1 10342
spec 8306 17 8308
+ 1 5163
+ 5 9579
= 35165 8
refl 35164
law 35167
subst 35166 5163 10342 10504 35168
+ 6197 1
= 35170 8319
spec 22 17 8330
spec 35171 51 35172
subst 35161 35164 35162 35169 35173
subst 35161 35162 35155 35163 35174
s 42
= 1 35160
+ 42 0
s 35178
+ 6197 0
s 35180
= 35181 208
add0 42
law 35183
refl 35179
law 35185
subst 35182 35178 42 35184 35186
addS 42 0
law 35188
subst 35161 35179 35176 35187 35189
refl 35159
law 35191
subst 35177 35159 35176 35190 35192
= 6092 208
refl 35156
law 35195
subst 35194 25 42 19474 35196
subst 35158 35176 35159 35193 35197
subst 35158 35159 35155 35175 35198
subst 35157 35156 35155 35199 35196
+ 9792 5
= 35201 1
+ 51 150
= 35203 249
refl 8316
law 35205
subst 35204 25 42 19474 35206
= 34962 10536
spec 10389 17 10390
spec 35208 1 35209
subst 35202 8316 35155 35207 35210
= 6091 13
refl 184
law 35213
subst 35212 183 10342 10521 35214
subst 35154 32165 35155 35211 35215
subst 35154 35155 35156 35200 35216
subst 35148 25 5 35153 35217
mp 185 35147 35218
intro 35219
mp 18432 3855 35220
intro 35221
gen 35222
mp 122 3855 35223
intro 35224
dne 35225
intro 35226
gen 35227
gen 35228
mp 191 35146 35229
intro 35230
spec 145 1 3855
+ 128 5
= 35233 18
= 10589 128
= 5070 127
imp 35235 35236
= 27408 8
= 27407 5
imp 35238 35239
all 35240
spec 40 128 3855
spec 35241 17 35242
spec 35237 5 35243
+ 5070 17
= 35245 1
+ 1 6197
+ 148 5
= 1 35248
= 35248 1
+ 6290 5
= 35251 1
+ 5 3397
spec 32 127 8414
+ 17 5070
= 35255 25
refl 8319
law 35257
subst 35256 128 3397 34782 35258
+ 6290 1
+ 17 143
= 35260 35261
spec 8394 127 8395
spec 35262 1 35263
subst 35252 8319 35253 35259 35264
subst 35252 35253 35247 35254 35265
= 35248 13
refl 174
law 35268
subst 35267 150 6197 19747 35269
subst 35250 35170 35247 35266 35270
subst 35249 174 35247 35271 35269
+ 3397 5
+ 11119 17
= 35274 1
+ 1 150
+ 5 148
= 35277 8
refl 35276
law 35279
subst 35278 150 6197 19747 35280
+ 11119 1
= 35282 10539
spec 22 127 8330
spec 35283 5 35284
subst 35275 35276 35247 35281 35285
= 35245 42
refl 35233
law 35288
subst 35287 128 3397 34782 35289
subst 35246 35273 35247 35286 35290
subst 35246 35247 174 35272 35291
subst 35246 174 18 3855 35292
mp 35234 35244 35293
mp 129 35232 35294
intro 35295
mp 147 3855 35296
intro 35297
gen 35298
mp 177 3855 35299
intro 35300
dne 35301
intro 35302
gen 35303
gen 35304
gen 35305
mp 182 35231 35306
intro 35307
= 26485 161
imp 35309 89
all 35310
imp 35311 89
= 26497 1529
imp 35313 89
all 35314
imp 35315 89
+ 12170 1132
+ 1529 35317
= 35318 161
spec 35314 35317 3855
+ 2459 64
+ 6987 35321
= 35322 1465
= 1 10627
refl 613
law 35325
subst 35324 613 142 3855 35326
subst 2899 142 613 35327 18550
* 10627 5
+ 2459 35329
+ 6987 35330
* 10627 1
= 35331 35332
= 1 5070
refl 128
law 35335
subst 35334 128 17 3855 35336
subst 1283 17 128 35337 4031
= 35331 1
+ 12170 1034
+ 12451 35340
+ 64 35341
* 613 128
* 10627 5070
= 1 35344
= 35344 1
* 7473 3397
* 7697 11119
= 35348 1
+ 64 12170
+ 12451 1034
+ 35350 35351
+ 12160 2459
+ 1395 3357
+ 35353 35354
= 35355 1
+ 12170 35351
+ 64 35357
+ 2459 35354
+ 12160 35359
= 35360 30426
+ 2459 29717
+ 1395 26402
= 35362 35363
spec 32562 12451 32563
spec 35364 1034 35365
refl 35358
law 35367
subst 35361 35357 35341 35366 35368
+ 35353 1
= 35370 34804
spec 30536 12170 30537
spec 35371 35351 35372
subst 35356 35358 35342 35369 35373
* 5 3397
* 506 3397
+ 35375 35376
* 17 11119
* 646 11119
+ 35378 35379
= 35380 1
+ 35350 35376
+ 35353 35379
= 35383 35370
= 35379 1
+ 1647 1529
+ 17352 6987
= 35387 1
+ 12451 1529
+ 1395 6987
= 35390 29717
spec 30261 127 30262
refl 35389
law 35393
subst 35391 1529 1034 35392 35394
+ 1 6987
= 35387 35396
refl 35386
law 35398
subst 35397 1647 12451 30263 35399
subst 35388 35389 35351 35395 35400
* 646 8
+ 17352 1859
= 35402 35403
spec 20198 1 20199
spec 35404 127 35405
subst 35385 35386 35351 35401 35406
refl 35382
law 35408
subst 35384 35376 35351 35407 35409
+ 1 35379
= 35380 35411
= 35378 1
+ 59 12170
+ 69 2459
= 35415 26403
refl 35414
law 35417
subst 35416 59 64 12185 35418
spec 29849 1 29850
spec 72 127 35420
subst 35413 35414 35350 35419 35421
refl 35377
law 35423
subst 35412 35375 35350 35422 35424
subst 35381 35382 35352 35410 35425
* 7697 1
+ 70 1859
= 35427 35428
* 150 1
+ 420 59
= 35430 35431
all 35432
spec 80 5 3855
spec 35433 506 35434
spec 35429 3397 35435
subst 35349 35377 35352 35426 35436
subst 35349 35352 35342 35374 35437
* 7473 128
* 7697 5070
= 35440 35427
refl 35439
law 35442
subst 35441 128 3397 34782 35443
* 1 5070
= 35344 35445
spec 8340 5 8341
refl 35343
law 35448
subst 35446 613 7473 35447 35449
subst 35346 35439 35347 35444 35450
subst 35346 35347 35342 35438 35451
subst 35345 35343 35342 35452 35449
+ 12451 12170
+ 64 35454
+ 1034 35455
+ 1395 2459
+ 12160 35457
+ 3357 35458
= 35459 1
+ 1034 35454
+ 64 35461
+ 3357 35457
+ 12160 35463
= 35464 30426
= 35463 1
+ 1034 12170
+ 12451 35467
+ 3357 2459
+ 1395 35469
= 35470 29717
+ 3357 1
+ 1 3357
= 35472 35473
spec 15 1034 3855
spec 35474 12170 35475
refl 35468
law 35477
subst 35471 35467 35340 35476 35478
+ 3357 29717
+ 1395 35472
= 35480 35481
+ 11138 8
+ 11138 1
+ 5 35484
= 35483 35485
all 35486
spec 34 1034 3855
spec 35487 12451 35488
spec 35482 12170 35489
subst 35466 35468 35341 35479 35490
refl 35462
law 35492
subst 35465 35461 35341 35491 35493
+ 3357 30426
+ 12160 35472
= 35495 35496
spec 35487 64 35488
spec 35497 35454 35498
subst 35460 35462 35342 35494 35499
* 613 1
+ 12170 35501
+ 1034 35502
+ 3357 35330
= 35504 35472
= 35330 1
+ 64 12451
+ 12170 35507
+ 12160 1395
+ 2459 35509
= 35510 1
+ 12170 12451
+ 64 35512
+ 2459 1395
+ 12160 35514
= 35515 30426
spec 26404 12451 26405
refl 35513
law 35518
subst 35516 35512 35454 35517 35519
spec 34805 12451 34806
subst 35511 35513 35455 35520 35521
= 35330 26402
= 35329 1
* 7473 1
* 7697 5
= 35526 1
+ 59 1647
+ 69 17352
= 35529 1
+ 64 1647
+ 12160 17352
= 35532 30426
refl 35531
law 35534
subst 35533 1647 12451 30263 35535
= 35529 20167
refl 35528
law 35538
subst 35537 59 64 12185 35539
subst 35530 35531 35507 35536 35540
spec 35429 1 35435
subst 35527 35528 35507 35541 35542
= 35329 64
refl 35501
law 35545
subst 35544 613 7473 35447 35546
subst 35524 35525 35507 35543 35547
refl 35502
law 35549
subst 35523 35501 35507 35548 35550
subst 35506 35508 35455 35522 35551
refl 35503
law 35553
subst 35505 35502 35455 35552 35554
+ 1 35330
= 35331 35556
+ 1529 35502
refl 35558
law 35559
subst 35557 1529 1034 35392 35560
subst 35339 35503 35456 35555 35561
subst 35339 35456 35342 35500 35562
subst 35339 35342 35343 35453 35563
subst 35333 128 17 35338 35564
subst 35323 613 142 35328 35565
mp 35319 35320 35566
intro 35567
mp 35316 3855 35568
intro 35569
gen 35570
mp 131 3855 35571
intro 35572
dne 35573
mp 35312 3855 35574
intro 35575
gen 35576
mp 146 3855 35577
intro 35578
dne 35579
intro 35580
intro 35581
gen 35582
gen 35583
gen 35584
gen 35585
mp 173 35308 35586
intro 35587
+ 6060 1
= 35589 148
imp 35590 89
all 35591
imp 35592 89
+ 1532 1
= 35594 6060
imp 35595 89
all 35596
imp 35597 89
+ 6060 8
= 35599 148
spec 35596 8 3855
+ 1532 18
= 35602 3397
+ 10627 1
= 35602 35604
= 35602 1
+ 5 23741
+ 1 35607
+ 613 128
+ 10627 5070
= 1 35610
= 35610 1
+ 7473 3397
+ 7697 11119
= 35614 1
+ 1 23741
+ 5 35616
spec 32 23741 8414
+ 506 3397
+ 5 35619
+ 646 11119
+ 17 35621
= 35622 25
= 35621 1
+ 1 6060
+ 5 1532
= 35626 8
spec 8340 127 8341
refl 35625
law 35629
subst 35627 6060 23741 35628 35630
+ 653 8
+ 5 2556
= 35632 35633
all 35634
spec 34 506 3855
spec 35635 1 35636
spec 9807 127 35637
subst 35624 35625 35616 35631 35638
refl 35620
law 35640
subst 35623 35619 35616 35639 35641
spec 8392 3397 8396
subst 35615 35620 35617 35642 35643
subst 35615 35617 35608 35618 35644
+ 7473 128
+ 7697 5070
= 35647 8390
refl 35646
law 35649
subst 35648 128 3397 34782 35650
+ 1 5070
= 35610 35652
refl 35609
law 35654
subst 35653 613 7473 35447 35655
subst 35612 35646 35613 35651 35656
subst 35612 35613 35608 35645 35657
subst 35611 35609 35608 35658 35655
+ 23741 13
+ 142 646
+ 35661 5013
= 35662 1
+ 127 8291
+ 142 8375
= 35665 1
+ 127 7473
+ 1 35667
+ 142 7697
+ 5 35669
= 35670 8
+ 142 25
= 35672 35261
spec 9761 5 9762
spec 35673 506 35674
refl 35668
law 35676
subst 35671 35667 35607 35675 35677
spec 10540 7473 30200
subst 35666 35668 35608 35678 35679
+ 506 13
+ 127 35681
+ 646 5013
+ 142 35683
= 35684 143
= 35683 1
+ 1 613
+ 5 10627
= 35688 8
refl 35687
law 35690
subst 35689 613 7473 35447 35691
spec 9807 5 35637
subst 35686 35687 8291 35692 35693
refl 35682
law 35695
subst 35685 35681 8291 35694 35696
+ 35661 1
+ 142 1808
= 35698 35699
spec 9779 506 9780
spec 35700 13 35701
subst 35663 35682 35664 35697 35702
subst 35663 35664 35608 35680 35703
+ 23741 8
+ 35661 18
= 35706 35698
refl 35705
law 35708
subst 35707 8 13 8367 35709
+ 1 18
= 35602 35711
refl 35599
law 35713
subst 35712 6060 23741 35628 35714
subst 35606 35705 35660 35710 35715
subst 35606 35660 35608 35704 35716
subst 35606 35608 35609 35659 35717
subst 35605 128 17 35338 35718
subst 35603 613 142 35328 35719
mp 35600 35601 35720
intro 35721
mp 35598 3855 35722
intro 35723
gen 35724
mp 131 3855 35725
intro 35726
dne 35727
mp 35593 3855 35728
intro 35729
gen 35730
mp 146 3855 35731
intro 35732
dne 35733
intro 35734
intro 35735
gen 35736
gen 35737
gen 35738
gen 35739
mp 160 35588 35740
intro 35741
= 10538 17
spec 18414 8 3855
+ 506 18
= 35745 1
= 35745 13
= 1 27407
subst 35748 5070 127 3855 27525
subst 2095 127 5070 35749 8288
+ 1 11119
+ 27407 5
= 1 35752
= 35752 1
+ 11186 5
= 35755 1
+ 5 9814
spec 32 142 8414
+ 17 613
= 35759 25
spec 9768 1 9769
refl 10539
law 35762
subst 35760 143 9814 35761 35763
+ 11186 1
+ 17 1708
= 35765 35766
spec 8394 142 8395
spec 35767 1 35768
subst 35756 10539 35757 35764 35769
subst 35756 35757 35751 35758 35770
= 35752 13
spec 9768 5 9769
refl 10589
law 35774
subst 35772 5070 11119 35773 35775
subst 35754 35282 35751 35771 35776
subst 35753 10589 35751 35777 35775
+ 142 13
+ 506 5013
= 35780 1
+ 5 27407
= 35782 8
refl 35652
law 35784
subst 35783 5070 11119 35773 35785
spec 9808 1 9809
spec 9760 5 35787
subst 35781 35652 35751 35786 35788
= 35745 1708
refl 10538
law 35791
subst 35790 8 13 8367 35792
subst 35746 35779 35751 35789 35793
subst 35746 35751 10589 35778 35794
subst 35747 5070 127 35750 35795
subst 35746 128 17 35338 35796
mp 35743 35744 35797
intro 35798
mp 18416 3855 35799
intro 35800
gen 35801
mp 131 3855 35802
intro 35803
dne 35804
mp 1693 3855 35805
intro 35806
gen 35807
mp 131 3855 35808
intro 35809
dne 35810
intro 35811
intro 35812
gen 35813
gen 35814
gen 35815
mp 141 35742 35816
intro 35817
= 5166 1
spec 121 0 3855
= 5168 1
subst 35821 5 1 3855 5172
mp 35819 35820 35822
intro 35823
intro 35824
gen 35825
gen 35826
mp 126 35818 35827
intro 35828
= 3469 208
spec 115 51 3855
= 1 6
subst 35832 208 249 25014 35085
subst 24995 249 208 35833 24993
mp 35830 35831 35834
intro 35835
gen 35836
mp 118 35829 35837
intro 35838
spec 110 1 3855
mp 3 35840 18144
intro 35841
gen 35842
mp 113 35839 35843
intro 35844
= 7276 1
spec 105 0 3855
mp 35846 35847 7285
intro 35848
gen 35849
mp 108 35845 35850
intro 35851
* 1 0
= 35853 0
spec 100 0 3855
mul0 1
law 35856
mp 35854 35855 35857
intro 35858
gen 35859
mp 103 35852 35860
intro 35861
spec 95 1 3855
mp 56 35863 11081
intro 35864
gen 35865
mp 98 35862 35866
intro 35867
spec 90 51 3855
mp 53 35869 29893
intro 35870
gen 35871
mp 93 35868 35872
intro 35873
* 69 208
* 17 236
= 35875 35876
imp 84 35877
all 35878
* 59 0
* 5 35853
= 35880 35881
ind 84
* 69 0
= 35884 1
= 7322 70
= 1 34161
refl 35853
law 35888
subst 35887 35853 0 35857 35889
refl 34161
law 35891
subst 35886 0 35853 35890 35892
= 1 7322
mul0 5
law 35895
subst 35894 34161 0 35896 35892
subst 5262 34161 35881 35893 35897
mul0 59
law 35899
subst 35885 0 35881 35898 35900
mp 35882 35883 35901
* 309 6
= 35903 1
+ 82 69
* 309 5
+ 35906 309
= 35907 1
+ 83 69
+ 32777 309
= 35910 1
+ 59 5
* 17 35912
+ 69 17
* 127 35914
= 35915 420
= 1 34680
mulS 5 1
law 35918
refl 236
law 35920
subst 35917 236 35912 35919 35921
refl 35913
law 35923
subst 35916 35912 236 35922 35924
= 1 35915
* 127 284
+ 32777 420
= 35927 35928
spec 10421 59 10422
spec 35929 5 35930
subst 35926 35913 35909 35931 35924
subst 35911 35913 35876 35925 35932
= 35907 31966
refl 35905
law 35935
subst 35934 82 83 3855 35936
subst 35908 35909 35876 35933 35937
mulS 69 1
law 35939
subst 35904 35905 35876 35938 35940
intro 35941
gen 35942
mp 35879 35902 35943
gen 35944
gen 35945
mp 87 35874 35946
intro 35947
* 2654 5
= 35949 1
* 1 18
* 5 2654
= 35952 1
+ 1729 64
+ 12170 12160
= 35955 1
+ 70 64
+ 163 12160
= 35958 3708
spec 66 1 3855
spec 65 5 35960
refl 35957
law 35962
subst 35959 64 59 35961 35963
= 35955 34758
spec 65 17 35960
refl 35954
law 35967
subst 35965 1729 70 35966 35968
subst 35956 35957 77 35964 35969
* 5 128
+ 12170 59
= 35971 35972
spec 73 17 29885
spec 35973 5 35974
subst 35953 35954 77 35970 35975
* 2654 1
* 1 2654
= 35977 35978
spec 66 18 3855
spec 35979 1 35980
subst 35950 35951 77 35976 35981
gen 35982
gen 35983
gen 35984
mp 81 35948 35985
intro 35986
* 17 34883
+ 69 235
= 35988 35989
imp 72 35990
all 35991
* 5 7276
+ 59 34161
= 35993 35994
ind 72
* 17 5166
= 35997 1
= 69 1
+ 59 0
+ 69 0
= 36001 284
refl 36000
law 36003
subst 36002 0 34161 35897 36004
= 1 36001
add0 59
law 36007
subst 36006 36000 59 36008 36004
subst 35999 36000 35994 36005 36009
= 35997 70
refl 35993
law 36012
subst 36011 7276 1 7285 36013
subst 35998 59 35994 36010 36014
mp 35995 35996 36015
* 127 34898
= 36017 1
* 17 9
* 127 34896
= 36020 1
+ 68 17
* 127 18
+ 36023 127
= 36024 1
+ 71 17
+ 309 163
+ 36027 127
= 36028 1
+ 70 17
+ 69 36030
+ 163 127
+ 309 36032
= 36033 310
mulS 17 1
law 36035
subst 34601 235 36030 36036 34603
refl 36031
law 36038
subst 36034 36030 235 36037 36039
+ 36027 1
+ 309 3708
= 36041 36042
+ 13798 1
+ 2336 8
= 36044 36045
all 36046
spec 23 69 3855
spec 36047 70 36048
spec 36043 17 36049
subst 36029 36031 35989 36040 36050
= 36024 3397
refl 36022
law 36053
subst 36052 68 71 3855 36054
subst 36025 36026 35989 36051 36055
mulS 17 8
law 36057
subst 36021 36022 35989 36056 36058
= 36017 420
refl 35988
law 36061
subst 36060 34883 9 34901 36062
subst 36018 36019 35989 36059 36063
intro 36064
gen 36065
mp 35992 36016 36066
gen 36067
gen 36068
mp 75 35987 36069
intro 36070
= 236 33626
imp 65 36072
all 36073
= 35853 48
ind 65
= 34161 1
subst 5910 48 0 5908 5912
subst 36077 0 48 36078 35857
mp 36075 36076 36079
= 34680 1
= 35914 1
+ 64 5
= 1 27077
spec 62 1 3855
spec 61 5 36085
refl 33626
law 36087
subst 36084 33626 36083 36086 36088
= 35914 42
refl 35912
law 36091
subst 36090 59 64 3855 36092
subst 36082 36083 33626 36089 36093
subst 36081 35912 33626 36094 35919
intro 36095
gen 36096
mp 36074 36080 36097
gen 36098
mp 67 36071 36099
intro 36100
* 6 208
+ 236 208
= 36102 36103
imp 61 36104
all 36105
+ 35853 0
= 34326 36107
ind 61
= 34330 1
+ 34161 0
= 1 36111
add0 35853
law 36113
refl 36107
law 36115
subst 36112 36107 35853 36114 36116
subst 5262 35853 36107 36117 35890
subst 36110 0 36107 36118 34334
mp 36108 36109 36119
* 183 6
= 36121 1
+ 377 183
= 36123 1
+ 60 6
+ 69 5
+ 36126 183
= 36127 1
+ 60 5
s 36129
+ 36126 17
s 36131
= 36132 1
+ 35912 1
s 36134
+ 35914 5
s 36136
= 36137 1
+ 35912 208
+ 35914 6
= 36140 35109
refl 36139
law 36142
subst 36141 35912 236 35922 36143
= 1 36140
addS 35912 1
law 36146
subst 36145 36139 36135 36147 36143
subst 36138 36139 36103 36144 36148
= 36132 208
+ 36126 1
+ 284 5
= 36151 36152
+ 583 1
+ 310 5
= 36154 36155
all 36156
spec 29 59 3855
spec 36157 1 36158
spec 36153 5 36159
refl 36130
law 36161
subst 36150 36129 36134 36160 36162
subst 36133 36135 36103 36149 36163
addS 60 5
law 36165
subst 36128 36130 36103 36164 36166
= 36123 7221
subst 36168 58 60 3855 34453
subst 36124 36125 36103 36167 36169
mulS 6 1
law 36171
subst 36122 34451 36103 36170 36172
intro 36173
gen 36174
mp 36106 36120 36175
gen 36176
mp 63 36101 36177
intro 36178
* 51 208
= 36180 208
imp 56 36181
all 36182
* 51 0
= 36184 0
ind 56
mul0 51
law 36187
mp 36185 36186 36188
* 51 6
= 36190 1
+ 55 51
+ 343 51
= 36193 1
+ 55 0
s 36195
+ 343 0
s 36197
= 36198 1
subst 25007 55 1 3855 25009
= 36198 208
add0 55
law 36202
refl 36196
law 36204
subst 36201 36195 55 36203 36205
subst 36199 24982 208 36200 36206
addS 55 0
law 36208
subst 36194 36196 208 36207 36209
mulS 51 1
law 36211
subst 36191 36192 208 36210 36212
intro 36213
gen 36214
mp 36183 36189 36215
mp 57 36179 36216
intro 36217
= 29833 1
+ 35853 1
+ 34161 5
= 36221 1
= 36221 13
refl 36220
law 36224
subst 36223 35853 0 35857 36225
subst 36222 2 1 18144 36226
mulS 1 0
law 36228
subst 36219 36220 1 36227 36229
gen 36230
mp 54 36218 36231
intro 36232
* 0 208
= 36234 0
imp 49 36235
all 36236
* 0 0
= 36238 0
ind 49
mul0 0
law 36241
mp 36239 36240 36242
* 0 6
= 36244 1
+ 48 0
+ 5909 0
= 36247 1
add0 48
law 36249
subst 36248 48 0 3855 36250
mulS 0 1
law 36252
subst 36245 36246 0 36251 36253
intro 36254
gen 36255
mp 36237 36243 36256
mp 50 36233 36257
intro 36258
= 128 25
imp 36260 12855
= 143 8
imp 36262 14043
all 36263
spec 40 17 3855
spec 36264 5 36265
spec 36261 1 36266
= 150 1
= 6197 1
spec 14 5 24992
subst 36269 13 8 36270 3855
subst 36268 42 8 36271 19474
mp 36 36267 36272
intro 36273
gen 36274
gen 36275
gen 36276
mp 47 36259 36277
intro 36278
+ 17 208
= 36280 34883
imp 36281 37
imp 38 36282
all 36283
= 5166 7276
imp 36285 119
ind 38
subst 35821 7276 1 7285 3855
subst 2351 5166 1 36288 35124
intro 36289
mp 36286 36287 36290
= 35156 9
inj 25 8
law 36293
+ 127 6
= 36295 1
subst 36296 34883 9 34901 3855
= 1 36295
addS 17 1
law 36299
refl 36280
law 36301
subst 36298 36280 35156 36300 36302
subst 35158 36280 9 36297 36303
mp 36292 36294 36304
mp 36 3855 36305
intro 36306
intro 36307
gen 36308
mp 36284 36291 36309
gen 36310
gen 36311
mp 41 36279 36312
intro 36313
+ 127 18
= 36315 1
+ 2654 5
= 36317 1
+ 5020 1
= 36319 30453
spec 8394 17 8395
spec 36320 1 36321
= 36317 13
spec 10502 5 10503
refl 19
law 36325
subst 36323 18 5013 36324 36326
subst 36318 8328 31 36322 36327
= 1 36317
+ 2654 1
= 36330 30452
spec 10591 5 10592
spec 36331 1 36332
subst 36329 19 20 36333 36326
subst 36316 19 31 36328 36334
gen 36335
gen 36336
gen 36337
mp 35 36314 36338
intro 36339
+ 17 13
+ 150 17
= 1 36342
spec 10591 1 10592
spec 8393 5 36344
refl 26
law 36346
subst 36343 26 36341 36345 36347
= 36315 128
refl 20
law 36350
subst 36349 8 13 8367 36351
subst 36316 36341 26 36348 36352
subst 36318 20 26 36353 36333
gen 36354
gen 36355
gen 36356
mp 30 36340 36357
intro 36358
+ 18 208
+ 17 34883
= 36360 36361
imp 21 36362
all 36363
+ 8 0
+ 5 7276
= 36365 36366
ind 21
+ 18 0
= 36369 1
= 18 25
subst 36371 1 7276 7288 14968
add0 8
law 36373
subst 36370 8 36366 36372 36374
mp 36367 36368 36375
+ 2654 6
= 36377 1
s 19
s 36317
= 36380 1
s 20
s 36315
= 36383 1
+ 17 9
+ 127 34896
= 36386 128
refl 36385
law 36388
subst 36387 9 34883 34904 36389
= 1 36386
addS 17 8
law 36392
subst 36391 36385 36382 36393 36389
subst 36384 36385 36361 36390 36394
= 36380 208
refl 36379
law 36397
subst 36396 19 20 3855 36398
subst 36381 36382 36361 36395 36399
addS 18 1
law 36401
subst 36378 36379 36361 36400 36402
intro 36403
gen 36404
mp 36364 36376 36405
gen 36406
gen 36407
mp 24 36359 36408
intro 36409
= 34883 32149
imp 14 36411
all 36412
= 7276 2
ind 14
= 1 19926
refl 2
law 36417
subst 36416 2 1 18144 36418
subst 35819 1 2 36419 7285
mp 36414 36415 36420
= 1 32152
spec 11 1 3855
spec 10 5 36423
subst 36422 32149 5054 36424 32181
= 34896 208
refl 9
law 36427
subst 36426 8 13 3855 36428
subst 34897 5054 32149 36425 36429
subst 35120 9 32149 36430 34901
intro 36431
gen 36432
mp 36413 36421 36433
gen 36434
mp 16 36410 36435
intro 36436
+ 6 208
s 34883
= 36438 36439
imp 10 36440
all 36441
+ 208 0
= 36443 24996
ind 10
+ 6 0
= 36446 1
subst 35066 1 7276 7288 35085
add0 208
law 36449
subst 36447 208 24996 36448 36450
mp 36444 36445 36451
+ 183 6
= 36453 1
s 7
s 32155
= 36456 1
s 9
s 34896
= 36459 208
refl 36458
law 36461
subst 36460 9 34883 34904 36462
= 36456 208
refl 36455
law 36465
subst 36464 7 9 3855 36466
subst 36457 36458 36439 36463 36467
addS 6 1
law 36469
subst 36454 36455 36439 36468 36470
intro 36471
gen 36472
mp 36442 36452 36473
gen 36474
mp 12 36437 36475
intro 36476
+ 0 208
= 36478 208
imp 3 36479
all 36480
+ 0 0
= 36482 0
ind 3
mp 36483 36484 5578
+ 0 6
= 36486 1
s 2
s 19926
= 36489 208
refl 36488
law 36491
subst 36490 2 1 3855 36492
addS 0 1
law 36494
subst 36487 36488 208 36493 36495
intro 36496
gen 36497
mp 36481 36485 36498
mp 4 36477 36499"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 9
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 11
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 6
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 8
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 7
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 8
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 6
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 2
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 12
theorem result20 : part20.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part20.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 9 result12
    (link Peanis.Theory.pa target part12.rest 11 result13
    (link Peanis.Theory.pa target part13.rest 6 result14
    (link Peanis.Theory.pa target part14.rest 8 result15
    (link Peanis.Theory.pa target part15.rest 7 result16
    (link Peanis.Theory.pa target part16.rest 8 result17
    (link Peanis.Theory.pa target part17.rest 6 result18
    (link Peanis.Theory.pa target part18.rest 2 result19
    (link Peanis.Theory.pa target part19.rest 12 result20 bodyOk)))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False))))))) → (∃ n4 : Nat, ((n3 + n4) = n1))))))))) :=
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
