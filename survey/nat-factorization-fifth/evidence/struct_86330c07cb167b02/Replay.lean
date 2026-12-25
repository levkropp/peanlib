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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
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
v n2
s 27
+ 28 3
= 29 5
imp 30 7
all 31
imp 32 7
* 1 11
s 34
= 4 35
imp 36 7
all 37
imp 38 7
* 3 35
+ 40 1
= 27 41
imp 42 7
all 43
imp 44 7
imp 45 7
imp 39 46
imp 47 7
v n11
v n9
* 49 50
v n10
+ 51 52
= 29 53
imp 54 7
all 55
imp 56 7
s 11
+ 58 3
* 28 5
s 60
= 59 61
imp 62 7
all 63
imp 64 7
* 3 61
+ 66 11
= 13 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 65 72
imp 73 7
* 28 11
s 75
+ 76 3
s 28
* 78 5
s 79
= 77 80
imp 81 7
all 82
imp 83 7
* 3 80
+ 85 75
= 13 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 84 91
imp 92 7
imp 74 93
imp 57 94
all 95
all 96
v n6
s 98
+ 99 3
v n7
* 50 101
v n8
+ 102 103
s 104
* 105 11
s 106
= 100 107
imp 108 7
all 109
imp 110 7
* 3 107
+ 112 98
= 27 113
imp 114 7
all 115
imp 116 7
imp 117 7
imp 111 118
imp 119 7
imp 120 7
imp 97 121
imp 122 7
imp 123 7
imp 48 124
imp 125 7
imp 126 7
all 127
imp 128 7
imp 129 7
all 130
imp 131 7
+ 103 3
= 133 1
imp 134 7
all 135
imp 136 7
= 5 0
imp 137 138
= 13 0
imp 140 138
= 29 50
imp 142 7
all 143
imp 144 7
v n13
* 11 146
s 147
+ 148 3
= 149 80
imp 150 7
all 151
imp 152 7
+ 85 147
= 13 154
imp 155 7
all 156
imp 157 7
imp 158 7
imp 153 159
imp 160 7
imp 74 161
imp 145 162
all 163
all 164
s 5
+ 166 3
s 101
* 168 11
s 169
= 167 170
imp 171 7
all 172
imp 173 7
* 3 170
+ 175 5
= 27 176
imp 177 7
all 178
imp 179 7
imp 180 7
imp 174 181
imp 182 7
imp 183 7
imp 165 184
imp 185 7
imp 186 7
imp 48 187
imp 188 7
imp 189 7
all 190
imp 191 7
imp 192 7
all 193
imp 194 7
* 3 11
v n5
= 196 197
imp 198 7
imp 195 199
imp 200 7
imp 201 7
all 202
imp 203 7
= 4 103
imp 205 7
all 206
imp 207 7
imp 140 7
* 103 3
= 210 11
imp 211 7
all 212
imp 213 7
imp 214 7
imp 209 215
imp 208 216
imp 217 7
imp 204 218
imp 219 7
imp 220 7
imp 141 221
imp 222 7
imp 223 7
imp 139 224
imp 225 7
imp 226 7
all 227
imp 228 7
= 29 51
imp 230 7
all 231
imp 232 7
imp 233 94
all 234
all 235
s 13
+ 237 3
s 102
* 239 11
s 240
= 238 241
imp 242 7
all 243
imp 244 7
* 3 241
+ 246 13
= 27 247
imp 248 7
all 249
imp 250 7
imp 251 7
imp 245 252
imp 253 7
imp 254 7
imp 236 255
imp 256 7
imp 257 7
imp 48 258
imp 259 7
imp 260 7
all 261
imp 262 7
imp 263 7
all 264
imp 265 7
= 11 0
imp 137 267
= 27 0
imp 269 267
= 29 101
imp 271 7
all 272
imp 273 7
imp 274 162
all 275
all 276
s 197
* 278 11
s 279
= 167 280
imp 281 7
all 282
imp 283 7
* 3 280
+ 285 5
= 27 286
imp 287 7
all 288
imp 289 7
imp 290 7
imp 284 291
imp 292 7
imp 293 7
imp 277 294
imp 295 7
imp 296 7
imp 48 297
imp 298 7
imp 299 7
all 300
imp 301 7
imp 302 7
all 303
imp 304 7
= 196 5
imp 306 7
imp 305 307
imp 308 7
imp 309 7
all 310
imp 311 7
imp 269 7
imp 313 215
imp 208 314
imp 315 7
imp 312 316
imp 317 7
imp 318 7
imp 270 319
imp 320 7
imp 321 7
imp 268 322
imp 323 7
imp 324 7
all 325
imp 326 7
= 27 3
imp 327 328
imp 266 329
imp 229 330
imp 132 331
all 332
all 333
all 334
all 335
imp 33 336
imp 26 337
all 338
all 339
all 340"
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
s 51
+ 246 1
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
v n5
* 5 282
s 283
+ 284 1
s 183
* 286 127
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 142 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 281 301
imp 266 302
all 303
all 304
imp 262 89
imp 305 306
imp 307 89
imp 308 89
imp 262 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
+ 51 1
= 319 6
imp 320 89
all 321
imp 322 89
all 323
= 319 17
imp 325 89
all 326
imp 327 89
= 319 5
imp 329 89
all 330
imp 331 89
= 319 69
imp 333 89
all 334
imp 335 89
imp 332 336
imp 328 337
all 338
all 339
* 127 1
= 341 17
imp 342 89
all 343
imp 344 89
= 341 69
imp 346 89
all 347
imp 348 89
imp 345 349
all 350
all 351
all 352
imp 188 123
all 354
all 355
= 25 69
imp 357 89
all 358
imp 359 89
imp 332 360
all 361
all 362
= 8 127
imp 364 89
all 365
imp 366 89
= 59 17
imp 368 89
all 369
imp 370 89
imp 367 371
imp 332 372
all 373
imp 136 89
imp 374 375
imp 376 89
imp 377 89
imp 332 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
s 127
= 7 386
imp 387 89
all 388
imp 389 89
* 386 1
+ 391 5
= 392 17
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
* 268 1
+ 405 5
= 406 142
imp 407 89
all 408
imp 409 89
imp 410 89
imp 272 411
imp 412 89
imp 413 281
all 414
all 415
all 416
all 417
imp 281 89
all 419
imp 420 89
all 421
all 422
all 423
imp 332 212
all 425
* 5 5
* 5 427
s 428
= 58 429
imp 430 89
all 431
imp 432 89
imp 332 433
all 434
* 127 17
* 436 59
* 163 70
= 437 438
all 439
all 440
all 441
all 442
= 319 142
imp 444 89
all 445
imp 446 89
= 8 142
imp 448 89
all 449
imp 450 89
= 59 282
imp 452 89
all 453
imp 454 89
imp 451 455
imp 332 456
all 457
= 25 127
imp 459 89
all 460
imp 461 89
= 7 17
imp 463 89
all 464
imp 465 89
* 183 282
s 467
* 468 5
* 386 282
s 470
* 471 1
s 472
= 469 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 466 480
imp 462 481
imp 458 482
imp 447 483
all 484
all 485
all 486
all 487
s 70
* 5 489
+ 490 1
* 17 491
s 492
s 69
* 494 489
= 493 495
all 496
all 497
all 498
= 59 127
imp 500 89
all 501
imp 502 89
imp 219 503
imp 332 504
all 505
= 7 127
imp 507 89
all 508
imp 509 89
* 6 142
s 511
* 512 1
* 386 142
s 514
* 515 17
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 510 521
all 522
imp 523 89
all 524
imp 525 89
imp 506 526
imp 328 527
all 528
all 529
s 391
+ 436 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 386
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
= 184 515
imp 544 89
all 545
imp 546 89
* 1 515
+ 548 17
= 282 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
* 515 1
= 557 5
imp 558 89
all 559
imp 560 89
+ 282 5
= 562 549
imp 563 89
all 564
imp 565 89
imp 566 89
imp 547 567
imp 568 89
imp 561 569
imp 556 570
all 571
all 572
all 573
all 574
all 575
= 319 127
imp 577 89
all 578
imp 579 89
= 59 142
imp 581 89
all 582
imp 583 89
imp 367 584
imp 332 585
all 586
= 5 549
imp 588 89
all 589
imp 590 89
imp 591 89
imp 547 592
imp 593 89
= 184 282
imp 595 89
all 596
imp 597 89
v n6
* 183 599
s 600
= 7 601
imp 602 89
all 603
imp 604 89
v n7
* 1 601
+ 607 5
= 606 608
imp 609 89
all 610
imp 611 89
imp 612 89
imp 605 613
imp 614 89
= 127 608
imp 616 89
all 617
imp 618 89
imp 619 89
imp 605 620
imp 621 89
imp 615 622
imp 598 623
all 624
all 625
imp 626 89
imp 594 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 367 632
imp 587 633
imp 580 634
all 635
all 636
all 637
all 638
imp 281 451
all 640
all 641
all 642
all 643
imp 215 466
all 645
all 646
s 142
+ 648 1
s 282
= 649 650
imp 651 89
all 652
imp 653 89
* 648 5
+ 655 127
= 656 282
* 648 1
+ 658 17
= 659 282
imp 660 219
imp 657 661
imp 654 662
all 663
all 664
all 665
all 666
all 667
all 668
= 184 386
imp 670 89
all 671
imp 672 89
+ 391 17
= 674 142
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
= 392 142
imp 682 89
all 683
imp 684 89
imp 685 89
imp 390 686
imp 687 89
imp 688 119
imp 681 689
all 690
all 691
all 692
all 693
imp 281 413
all 695
all 696
all 697
all 698
= 7 515
imp 700 89
all 701
imp 702 89
+ 548 5
= 282 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 711 119
imp 556 712
all 713
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 615 737
imp 598 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 374 745
imp 332 746
all 747
all 748
all 749
all 750
+ 386 1
s 655
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 599
imp 767 89
all 768
imp 769 89
* 183 606
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 281
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 615
imp 598 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 282 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 615
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 606
s 845
+ 846 1
= 847 288
imp 848 89
all 849
imp 850 89
+ 293 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 281 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 262 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 599
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 282
s 884
+ 885 1
s 648
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 262 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
= 70 5
imp 924 89
all 925
imp 926 89
= 341 5
imp 928 89
all 929
imp 930 89
imp 927 931
imp 345 932
all 933
all 934
all 935
* 5 599
s 937
+ 938 1
= 939 288
imp 940 89
all 941
imp 942 89
+ 293 937
= 142 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 281 951
imp 266 952
all 953
all 954
= 752 249
imp 956 89
all 957
imp 958 89
+ 254 127
= 17 960
imp 961 89
all 962
imp 963 89
imp 964 89
imp 959 965
imp 966 89
imp 967 89
imp 955 968
imp 969 89
imp 970 89
imp 262 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
= 1 51
imp 979 980
all 981
all 982
= 752 889
imp 984 89
all 985
imp 986 89
+ 894 127
= 17 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 995 89
imp 883 996
imp 997 89
imp 998 89
imp 262 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
= 184 606
imp 1008 89
all 1009
imp 1010 89
* 5 777
s 1012
+ 1013 1
= 1014 288
imp 1015 89
all 1016
imp 1017 89
+ 293 1012
= 142 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1018 1024
imp 1025 89
imp 281 1026
imp 1011 1027
all 1028
all 1029
* 650 5
s 1031
= 752 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 127
= 17 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
imp 1045 89
imp 1030 1046
imp 1047 89
imp 1048 89
imp 262 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
* 1 127
= 5 1058
imp 1059 89
imp 1057 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1007 1065
all 1066
all 1067
all 1068
= 649 1032
imp 1070 89
all 1071
imp 1072 89
+ 1037 142
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 1081 89
imp 1030 1082
imp 1083 89
imp 1084 89
imp 262 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1057 119
imp 1093 1094
all 1095
all 1096
all 1097
all 1098
* 5 810
s 1100
+ 1101 1
= 1102 288
imp 1103 89
all 1104
imp 1105 89
+ 293 1100
= 142 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 281 1114
imp 770 1115
all 1116
all 1117
imp 1118 864
imp 1119 89
imp 1120 89
imp 262 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
+ 777 599
= 184 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 1115
all 1135
all 1136
* 282 127
s 1138
+ 1139 1
+ 599 142
s 1141
* 1142 5
s 1143
= 1140 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 1138
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1157 89
imp 1137 1158
imp 1159 89
imp 1160 89
imp 262 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1129 1169
all 1170
all 1171
imp 875 1172
all 1173
all 1174
all 1175
= 184 777
imp 1177 89
all 1178
imp 1179 89
imp 1180 1115
all 1181
all 1182
* 876 5
s 1184
= 649 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 142
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1183 1199
imp 1200 89
imp 1201 89
imp 262 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1011 1115
all 1211
all 1212
imp 1213 1046
imp 1214 89
imp 1215 89
imp 262 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 927
imp 1210 1225
imp 147 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 17 0
imp 1233 89
* 436 1
= 1235 163
imp 1236 89
all 1237
imp 1238 89
imp 1239 927
imp 1234 1240
all 1241
all 1242
all 1243
= 247 282
imp 1245 89
all 1246
imp 1247 89
v n10
* 5 1249
s 1250
+ 1251 1
= 1252 288
imp 1253 89
all 1254
imp 1255 89
+ 293 1250
= 142 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1256 1262
imp 1263 89
imp 281 1264
imp 1011 1265
all 1266
all 1267
imp 1268 1046
imp 1269 89
imp 1270 89
imp 262 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
= 64 127
imp 1279 1280
all 1281
* 282 1
= 1283 5
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
= 184 810
imp 1289 89
all 1290
imp 1291 89
imp 1292 1265
all 1293
all 1294
s 606
* 1296 5
s 1297
= 752 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 127
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1295 1312
imp 1313 89
imp 1314 89
imp 262 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 584
all 1324
= 143 17
imp 1326 89
all 1327
imp 1328 89
imp 1325 1329
imp 1329 1325
imp 1331 89
imp 1330 1332
imp 1333 89
imp 1288 1334
imp 1282 1335
imp 1234 1336
imp 1248 1337
all 1338
all 1339
all 1340
all 1341
all 1342
+ 282 1
= 1344 51
imp 1345 89
all 1346
imp 1347 89
imp 1348 1233
= 127 0
imp 1350 1233
imp 1180 1265
all 1352
all 1353
= 752 1185
imp 1355 89
all 1356
imp 1357 89
+ 1190 127
= 17 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 1366 89
imp 1354 1367
imp 1368 89
imp 1369 89
imp 262 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
* 1 17
= 1379 142
imp 1380 89
imp 1378 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1350 89
= 1283 17
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1387 1392
imp 1248 1393
imp 1394 89
imp 1386 1395
imp 1396 89
imp 1397 89
imp 1351 1398
imp 1399 89
imp 1400 89
imp 1349 1401
imp 1402 89
imp 1224 1280
imp 1403 1404
all 1405
all 1406
all 1407
all 1408
all 1409
= 143 51
imp 1411 89
all 1412
imp 1413 89
= 5 0
imp 1414 1415
imp 1233 1415
imp 1280 89
imp 1224 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
= 247 142
imp 1424 89
all 1425
imp 1426 89
* 142 1
= 1428 5
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
imp 1234 1433
imp 1427 1434
imp 1435 89
imp 1423 1436
imp 1437 89
imp 1438 89
imp 1417 1439
imp 1440 89
imp 1441 89
imp 1416 1442
imp 1443 89
all 1404
imp 1444 1445
all 1446
all 1447
all 1448
all 1449
imp 1444 1435
all 1451
all 1452
all 1453
all 1454
imp 1224 584
all 1456
imp 1444 1457
all 1458
all 1459
all 1460
all 1461
= 128 51
imp 1463 89
all 1464
imp 1465 89
imp 1466 1415
= 0 0
imp 1468 1415
= 64 0
imp 1470 89
imp 1057 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 247 127
imp 1477 89
all 1478
imp 1479 89
imp 1468 89
imp 931 89
imp 1481 1482
imp 1480 1483
imp 1484 89
imp 1476 1485
imp 1486 89
imp 1487 89
imp 1469 1488
imp 1489 89
imp 1490 89
imp 1467 1491
imp 1492 89
imp 1493 1415
all 1494
all 1495
all 1496
imp 1444 1416
all 1498
all 1499
all 1500
all 1501
+ 599 1
= 1503 51
imp 1504 89
all 1505
imp 1506 89
imp 1507 1350
= 142 0
imp 1509 1350
v n11
* 5 1511
s 1512
+ 1513 1
= 1514 288
imp 1515 89
all 1516
imp 1517 89
+ 293 1512
= 142 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 281 1526
imp 1292 1527
all 1528
all 1529
imp 1530 1312
imp 1531 89
imp 1532 89
imp 262 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 1058 282
imp 1542 89
imp 1541 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 247 599
imp 1549 89
all 1550
imp 1551 89
imp 1509 89
* 599 1
= 1554 127
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1553 1559
imp 1552 1560
imp 1561 89
imp 1548 1562
imp 1563 89
imp 1564 89
imp 1510 1565
imp 1566 89
imp 1567 89
imp 1508 1568
imp 1569 89
imp 1507 1415
imp 1509 1415
imp 1011 1527
all 1573
all 1574
imp 1575 1046
imp 1576 89
imp 1577 89
imp 262 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 64 282
imp 1587 89
imp 1586 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 1554 5
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1553 1598
imp 1552 1599
imp 1600 89
imp 1593 1601
imp 1602 89
imp 1603 89
imp 1572 1604
imp 1605 89
imp 1606 89
imp 1571 1607
imp 1608 89
= 127 5
imp 1609 1610
imp 1570 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
= 64 142
imp 1619 89
imp 1378 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1387 1288
imp 1248 1626
imp 1627 89
imp 1625 1628
imp 1629 89
imp 1630 89
imp 1351 1631
imp 1632 89
imp 1633 89
imp 1349 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1348 1415
imp 1350 1415
imp 1279 1620
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 1628
imp 1647 89
imp 1648 89
imp 1641 1649
imp 1650 89
imp 1651 89
imp 1640 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 119
imp 1639 1658
all 1659
all 1660
all 1661
all 1662
imp 980 89
= 1 127
imp 1664 1665
imp 584 1666
all 1667
imp 1668 89
imp 1480 1669
imp 1670 89
imp 1414 1233
imp 1509 1233
imp 1183 1367
imp 1674 89
imp 1675 89
imp 262 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 1588
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1553 1433
imp 1427 1690
imp 1691 89
imp 1689 1692
imp 1693 89
imp 1694 89
imp 1673 1695
imp 1696 89
imp 1697 89
imp 1672 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1671 1703
imp 1671 89
imp 1705 1415
imp 1706 89
imp 1704 1707
imp 1708 89
imp 1224 1588
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 1692
imp 1715 89
imp 1716 89
imp 1572 1717
imp 1718 89
imp 1719 89
imp 1416 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1671 1725
imp 1705 206
imp 1727 89
imp 1726 1728
imp 1729 89
imp 1730 119
imp 1709 1731
all 1732
all 1733
all 1734
all 1735
* 183 5
s 1737
+ 1738 1
= 1739 288
imp 1740 89
all 1741
imp 1742 89
+ 293 1737
= 142 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1743 1749
imp 1750 89
imp 281 1751
imp 266 1752
all 1753
all 1754
imp 1755 968
imp 1756 89
imp 1757 89
imp 262 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 980
all 1767
imp 880 1752
all 1769
all 1770
imp 1771 996
imp 1772 89
imp 1773 89
imp 262 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1011 1752
all 1783
all 1784
imp 1785 1046
imp 1786 89
imp 1787 89
imp 262 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
* 183 1
= 5 1797
imp 1798 89
imp 1796 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1782 1804
all 1805
all 1806
imp 1785 1082
imp 1808 89
imp 1809 89
imp 262 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1796 119
imp 1818 1819
all 1820
all 1821
all 1822
imp 1292 1752
all 1824
all 1825
imp 1826 1312
imp 1827 89
imp 1828 89
imp 262 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
= 1 142
imp 1664 1838
imp 455 1839
all 1840
imp 1841 89
imp 1427 1842
imp 1843 89
imp 1348 1350
imp 1415 1350
= 64 17
imp 1847 89
imp 1323 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1415 89
imp 1854 1288
imp 1248 1855
imp 1856 89
imp 1853 1857
imp 1858 89
imp 1859 89
imp 1846 1860
imp 1861 89
imp 1862 89
imp 1845 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1844 1868
imp 1844 89
imp 1870 1233
imp 1871 89
imp 1869 1872
imp 1873 89
imp 1874 89
imp 1837 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1415 1233
imp 1378 1848
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 1857
imp 1887 89
imp 1888 89
imp 1881 1889
imp 1890 89
imp 1891 89
imp 1349 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1844 1897
imp 1870 1415
imp 1899 89
imp 1898 1900
imp 1901 89
imp 1902 89
imp 1837 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 119
imp 1880 1909
all 1910
all 1911
all 1912
all 1913
imp 1755 306
imp 1915 89
imp 1916 89
imp 262 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 770 1752
all 1926
all 1927
imp 1928 864
imp 1929 89
imp 1930 89
imp 262 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
* 648 127
s 1940
+ 1941 1
= 1942 889
imp 1943 89
all 1944
imp 1945 89
+ 894 1940
= 17 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1946 1952
imp 1953 89
imp 1954 89
imp 1771 1955
imp 1956 89
imp 1957 89
imp 262 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1939 1966
all 1967
all 1968
imp 1939 89
all 1970
imp 1971 89
all 1972
= 649 127
imp 1974 89
all 1975
imp 1976 89
s 161
+ 1978 1
= 1979 163
imp 1980 89
all 1981
imp 1982 89
imp 123 1983
imp 328 1984
imp 1977 1985
all 1986
all 1987
all 1988
all 1989
imp 1444 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
all 1996
all 1997
= 247 17
imp 1999 89
all 2000
imp 2001 89
= 1 17
imp 1664 2003
imp 503 2004
all 2005
imp 2006 89
imp 2002 2007
imp 2008 89
imp 1057 1620
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 1387 1482
imp 1480 2015
imp 2016 89
imp 2014 2017
imp 2018 89
imp 2019 89
imp 1641 2020
imp 2021 89
imp 2022 89
imp 1467 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2009 2028
imp 2009 89
imp 2030 206
imp 2031 89
imp 2029 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
all 2037
all 2038
imp 1180 1752
all 2040
all 2041
imp 2042 1367
imp 2043 89
imp 2044 89
imp 262 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 1684 1848
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 1854 1433
imp 1427 2059
imp 2060 89
imp 2058 2061
imp 2062 89
imp 2063 89
imp 1881 2064
imp 2065 89
imp 2066 89
imp 1672 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 1671 2072
imp 2073 1707
imp 2074 89
imp 2075 89
imp 2053 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
all 2084
all 2085
imp 1609 89
all 2087
imp 2088 89
imp 2089 2003
all 2090
imp 1444 2091
all 2092
all 2093
all 2094
all 2095
imp 231 89
all 2097
imp 2098 89
imp 2099 206
all 2100
imp 371 371
imp 102 2102
all 2103
imp 2104 89
imp 92 2105
imp 2106 89
imp 2107 89
imp 102 2108
imp 2109 89
all 2110
+ 69 1
= 2112 127
imp 2113 89
imp 510 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 332 2122
all 2123
all 2124
imp 1233 1665
+ 341 5
= 2127 142
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 510 2132
imp 2133 89
imp 580 2134
imp 2135 89
imp 2126 2136
imp 2137 89
imp 2116 2138
all 2139
all 2140
all 2141
all 2142
imp 1415 2003
+ 70 5
= 2145 127
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 466 2150
imp 2151 89
imp 328 2152
imp 2153 89
imp 2144 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
all 2159
all 2160
imp 503 371
imp 584 2162
all 2163
imp 2164 89
imp 371 2165
imp 2166 89
imp 2167 89
imp 503 2168
imp 2169 89
imp 584 371
imp 503 2171
all 2172
imp 2173 89
imp 503 2174
imp 2175 89
imp 2176 89
imp 371 2177
imp 2178 89
imp 2170 2179
all 2180
all 2181
all 2182
= 341 18
imp 2184 89
all 2185
imp 2186 89
imp 2187 931
imp 345 2188
all 2189
all 2190
all 2191
imp 2187 345
imp 931 2193
all 2194
all 2195
all 2196
+ 17 163
+ 0 341
= 2198 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 927
all 2207
all 2208
* 282 5
+ 142 2210
+ 127 1283
= 2211 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
+ 127 2210
+ 17 1283
= 2220 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
= 2211 2221
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2228 2235
imp 2219 2236
all 2237
all 2238
all 2239
all 2240
* 142 5
+ 127 2242
+ 17 1428
= 2243 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
+ 17 2242
+ 127 1428
= 2252 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2251 2260
all 2261
all 2262
all 2263
= 1428 127
imp 2265 89
all 2266
imp 2267 89
imp 2251 2228
imp 2268 2269
all 2270
all 2271
all 2272
all 2273
imp 927 2206
all 2275
all 2276
imp 455 371
imp 584 2278
all 2279
imp 2280 89
imp 584 2281
imp 2282 89
imp 2283 89
imp 503 2284
imp 2285 89
imp 503 2278
all 2287
imp 2288 89
imp 584 2289
imp 2290 89
imp 2291 89
imp 371 2292
imp 2293 89
imp 2286 2294
imp 2219 2295
all 2296
all 2297
all 2298
all 2299
= 7 142
imp 2301 89
all 2302
imp 2303 89
+ 436 1
= 2305 142
imp 2306 89
imp 2304 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 580 2312
imp 2313 89
imp 1417 2314
imp 2315 89
imp 2116 2316
all 2317
all 2318
all 2319
all 2320
imp 1415 206
imp 328 2119
imp 2323 89
imp 2322 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
all 2329
all 2330
= 752 282
imp 2332 89
all 2333
imp 2334 89
* 142 127
+ 2336 17
= 2337 282
imp 2338 89
imp 2335 2339
imp 2340 89
= 7 282
imp 2342 89
all 2343
imp 2344 89
+ 2242 1
= 2346 282
imp 2347 89
imp 2345 2348
imp 2349 89
= 17 1
imp 2351 89
imp 1610 2352
imp 2353 89
imp 2350 2354
imp 2341 2355
all 2356
all 2357
all 2358
all 2359
all 2360
all 2361
imp 2138 2116
imp 2316 2363
imp 580 2364
all 2365
all 2366
all 2367
all 2368
imp 2138 2113
imp 2316 2370
all 2371
all 2372
all 2373
all 2374
+ 142 341
= 2198 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2156 2383
all 2384
all 2385
all 2386
= 5 17
imp 1350 2388
= 184 142
imp 2390 89
all 2391
imp 2392 89
+ 1428 17
= 2394 127
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2393 2399
imp 2400 89
imp 447 2401
imp 2402 89
imp 2389 2403
imp 2404 89
imp 455 2171
all 2406
imp 2407 89
imp 503 2408
imp 2409 89
imp 2410 89
imp 584 2411
imp 2412 89
imp 2294 2413
imp 2405 2414
all 2415
all 2416
all 2417
all 2418
imp 2170 89
all 2420
imp 2421 89
imp 462 2422
all 2423
all 2424
all 2425
all 2422
all 2427
imp 927 1239
all 2429
all 2430
all 2431
= 341 282
imp 2433 89
all 2434
imp 2435 89
= 341 142
imp 2437 89
all 2438
imp 2439 89
= 59 599
imp 2441 89
all 2442
imp 2443 89
imp 455 584
imp 2444 2445
all 2446
imp 2447 89
imp 2440 2448
imp 2449 89
imp 2450 89
imp 2436 2451
imp 2452 89
* 17 282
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
imp 119 927
all 2477
all 2478
imp 371 980
imp 503 2480
all 2481
= 55 17
imp 2483 89
all 2484
imp 2485 89
= 59 51
imp 2487 89
all 2488
imp 2489 89
imp 371 2490
imp 503 2491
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
imp 503 980
imp 371 2503
all 2504
= 59 436
imp 2506 89
all 2507
imp 2508 89
imp 2509 503
imp 503 2509
imp 2511 89
imp 2510 2512
imp 2513 89
imp 2505 2514
all 2515
all 2516
all 2517
imp 584 980
imp 371 2519
all 2520
imp 2509 371
imp 371 2509
imp 2523 89
imp 2522 2524
imp 2525 89
imp 2521 2526
all 2527
all 2528
all 2529
imp 345 89
imp 349 89
imp 1482 2532
imp 2531 2533
imp 1671 2534
all 2535
all 2536
all 2537
= 247 606
imp 2539 89
all 2540
imp 2541 89
= 59 777
imp 2543 89
all 2544
imp 2545 89
= 1 606
imp 1664 2547
imp 2546 2548
all 2549
imp 2550 89
imp 2542 2551
imp 2552 89
= 282 0
imp 2554 89
+ 606 1
= 2556 51
imp 2557 89
all 2558
imp 2559 89
imp 2560 1350
imp 2554 1350
v n12
* 5 2563
s 2564
+ 2565 1
= 2566 288
imp 2567 89
all 2568
imp 2569 89
+ 293 2564
= 142 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2570 2576
imp 2577 89
imp 281 2578
imp 1292 2579
all 2580
all 2581
imp 2582 1312
imp 2583 89
imp 2584 89
imp 262 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
= 1379 599
imp 2594 89
imp 2593 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
* 606 1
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
imp 2560 1233
imp 1180 2579
all 2619
all 2620
imp 2621 1367
imp 2622 89
imp 2623 89
imp 262 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 1588
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
= 2601 5
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 1553 2642
imp 2542 2643
imp 2644 89
imp 2637 2645
imp 2646 89
imp 2647 89
imp 1673 2648
imp 2649 89
imp 2650 89
imp 2618 2651
imp 2652 89
+ 127 17
= 2654 0
imp 2560 2655
* 282 142
= 2657 0
imp 2658 2655
+ 810 777
= 184 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 2579
all 2665
all 2666
+ 606 599
s 2668
* 2669 5
s 2670
= 752 2671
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
imp 262 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
* 1 69
* 599 282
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
imp 1553 2724
imp 2555 2725
imp 2553 2726
all 2727
all 2728
all 2729
all 2730
all 2731
all 2732
all 2733
imp 2658 1350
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
imp 2554 1233
= 64 599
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
imp 2560 1415
imp 1011 2579
all 2780
all 2781
imp 2782 1046
imp 2783 89
imp 2784 89
imp 262 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 1588
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 2645
imp 2799 89
imp 2800 89
imp 1572 2801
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
imp 1854 2817
imp 1671 2818
all 2819
all 2820
all 2821
= 59 606
imp 2823 89
all 2824
imp 2825 89
= 1 599
imp 1664 2827
imp 2826 2828
all 2829
imp 2830 89
imp 1552 2831
imp 2832 89
imp 2833 2756
imp 2833 89
imp 2835 1233
imp 2836 89
imp 2834 2837
imp 2838 89
imp 2833 2778
imp 2835 1415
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
imp 1854 2856
all 2857
all 2858
all 2859
imp 1939 332
all 2861
all 2862
= 184 1249
imp 2864 89
all 2865
imp 2866 89
imp 2867 1752
all 2868
all 2869
s 777
* 2871 5
s 2872
= 752 2873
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
imp 262 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
= 1 282
imp 1664 2899
imp 2444 2900
all 2901
imp 2902 89
imp 1248 2903
imp 2904 89
imp 1507 1509
imp 1415 1509
imp 2867 1527
all 2908
all 2909
imp 2910 2887
imp 2911 89
imp 2912 89
imp 262 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 1848
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 1854 1598
imp 1552 2927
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
imp 2942 1350
imp 2943 89
imp 2941 2944
imp 2945 89
imp 2946 89
imp 2898 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
s 1249
= 184 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 1752
all 2958
all 2959
s 2871
* 2961 5
s 2962
= 752 2963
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
imp 262 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 1541 1848
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 2929
imp 2994 89
imp 2995 89
imp 1846 2996
imp 2997 89
imp 2998 89
imp 1508 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 2905 3004
imp 2942 1233
imp 3006 89
imp 3005 3007
imp 3008 89
imp 3009 89
imp 2988 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
= 650 0
imp 3016 1415
= 64 876
imp 3018 89
imp 1279 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3016 89
imp 3025 1288
imp 1248 3026
imp 3027 89
imp 3024 3028
imp 3029 89
imp 3030 89
imp 3017 3031
imp 3032 89
imp 3033 89
imp 1640 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 1844 3039
imp 1870 206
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
imp 927 89
imp 1993 206
all 3055
imp 3054 3056
all 3057
all 3058
imp 371 89
imp 2034 206
all 3061
imp 3060 3062
all 3063
all 3064
imp 207 123
imp 927 3066
all 3067
all 3068
= 2337 0
imp 3070 1415
+ 2657 127
= 64 3072
imp 3073 89
imp 1279 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3070 89
imp 3080 1288
imp 1248 3081
imp 3082 89
imp 3079 3083
imp 3084 89
imp 3085 89
imp 3071 3086
imp 3087 89
imp 3088 89
imp 1640 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 1844 3094
imp 3095 3042
imp 3096 89
imp 3097 206
all 3098
imp 510 3099
imp 332 3100
all 3101
all 3102
all 3103
* 1249 810
+ 3105 777
= 184 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 1752
all 3111
all 3112
* 777 606
+ 3114 599
s 3115
* 3116 5
s 3117
= 752 3118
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
imp 262 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 2593 1848
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 1854 2642
imp 2542 3149
imp 3150 89
imp 3148 3151
imp 3152 89
imp 3153 89
imp 1846 3154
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
imp 3175 1752
all 3176
all 3177
s 3114
* 3179 5
s 3180
= 752 3181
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
imp 262 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 2632 1848
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 3151
imp 3212 89
imp 3213 89
imp 1881 3214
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
imp 510 3235
all 3236
all 3237
all 3238
* 2563 1249
= 184 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 1752
all 3245
all 3246
* 1249 777
s 3248
* 3249 5
s 3250
= 752 3251
imp 3252 89
all 3253
imp 3254 89
* 1 3251
+ 3256 127
= 17 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
imp 3255 3262
imp 3263 89
imp 3264 89
imp 3247 3265
imp 3266 89
imp 3267 89
imp 262 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
= 247 777
imp 3277 89
all 3278
imp 3279 89
= 59 810
imp 3281 89
all 3282
imp 3283 89
= 1 777
imp 1664 3285
imp 3284 3286
all 3287
imp 3288 89
imp 3280 3289
imp 3290 89
+ 810 1
= 3292 51
imp 3293 89
all 3294
imp 3295 89
imp 3296 1233
v n14
* 5 3298
s 3299
+ 3300 1
= 3301 288
imp 3302 89
all 3303
imp 3304 89
+ 293 3299
= 142 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3305 3311
imp 3312 89
imp 281 3313
imp 1180 3314
all 3315
all 3316
imp 3317 1367
imp 3318 89
imp 3319 89
imp 262 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 1848
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
= 247 810
imp 3334 89
all 3335
imp 3336 89
* 810 1
= 3338 5
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 1854 3343
imp 3337 3344
imp 3345 89
imp 3333 3346
imp 3347 89
imp 3348 89
imp 1881 3349
imp 3350 89
imp 3351 89
imp 3297 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3291 3357
imp 3291 89
imp 3359 1415
imp 3360 89
imp 3358 3361
imp 3362 89
imp 3363 89
imp 3276 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
+ 3240 1511
= 184 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 1752
all 3375
all 3376
+ 3248 810
s 3378
* 3379 5
s 3380
= 752 3381
imp 3382 89
all 3383
imp 3384 89
* 1 3381
+ 3386 127
= 17 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3385 3392
imp 3393 89
imp 3394 89
imp 3377 3395
imp 3396 89
imp 3397 89
imp 262 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3296 1509
imp 2867 3314
all 3408
all 3409
imp 3410 2887
imp 3411 89
imp 3412 89
imp 262 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 1848
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 3346
imp 3427 89
imp 3428 89
imp 2907 3429
imp 3430 89
imp 3431 89
imp 3407 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3291 3437
imp 3359 1350
imp 3439 89
imp 3438 3440
imp 3441 89
imp 3442 89
imp 3406 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
v n13
* 3449 1511
+ 3450 2563
= 184 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 1752
all 3456
all 3457
* 1511 810
+ 3459 1249
s 3460
* 3461 5
s 3462
= 752 3463
imp 3464 89
all 3465
imp 3466 89
* 1 3463
+ 3468 127
= 17 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3467 3474
imp 3475 89
imp 3476 89
imp 3458 3477
imp 3478 89
imp 3479 89
imp 262 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
= 59 1249
imp 3489 89
all 3490
imp 3491 89
= 1 810
imp 1664 3493
imp 3492 3494
all 3495
imp 3496 89
imp 3337 3497
imp 3498 89
+ 1249 1
= 3500 51
imp 3501 89
all 3502
imp 3503 89
imp 3504 2554
imp 1415 2554
= 184 1511
imp 3507 89
all 3508
imp 3509 89
v n15
* 5 3511
s 3512
+ 3513 1
= 3514 288
imp 3515 89
all 3516
imp 3517 89
+ 293 3512
= 142 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3518 3524
imp 3525 89
imp 281 3526
imp 3510 3527
all 3528
all 3529
s 810
* 3531 5
s 3532
= 752 3533
imp 3534 89
all 3535
imp 3536 89
* 1 3533
+ 3538 127
= 17 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 3537 3544
imp 3545 89
imp 3546 89
imp 3530 3547
imp 3548 89
imp 3549 89
imp 262 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 1848
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
= 247 1249
imp 3564 89
all 3565
imp 3566 89
* 1249 1
= 3568 5
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 1854 3573
imp 3567 3574
imp 3575 89
imp 3563 3576
imp 3577 89
imp 3578 89
imp 3506 3579
imp 3580 89
imp 3581 89
imp 3505 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3499 3587
imp 3499 89
imp 3589 1509
imp 3590 89
imp 3588 3591
imp 3592 89
imp 3593 89
imp 3488 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
= 184 3450
imp 3600 89
all 3601
imp 3602 89
imp 3603 1752
all 3604
all 3605
s 3459
* 3607 5
s 3608
= 752 3609
imp 3610 89
all 3611
imp 3612 89
* 1 3609
+ 3614 127
= 17 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 3613 3620
imp 3621 89
imp 3622 89
imp 3606 3623
imp 3624 89
imp 3625 89
imp 262 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3504 1233
imp 1180 3527
all 3636
all 3637
imp 3638 1367
imp 3639 89
imp 3640 89
imp 262 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 1848
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 3576
imp 3655 89
imp 3656 89
imp 1881 3657
imp 3658 89
imp 3659 89
imp 3635 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3499 3665
imp 3589 1415
imp 3667 89
imp 3666 3668
imp 3669 89
imp 3670 89
imp 3634 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
= 127 1
imp 3676 3677
imp 3599 3678
* 3298 2563
+ 3680 3449
= 184 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 1752
all 3686
all 3687
s 3370
* 3689 5
s 3690
= 752 3691
imp 3692 89
all 3693
imp 3694 89
* 1 3691
+ 3696 127
= 17 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3695 3702
imp 3703 89
imp 3704 89
imp 3688 3705
imp 3706 89
imp 3707 89
imp 262 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
= 59 1511
imp 3717 89
all 3718
imp 3719 89
= 1 1249
imp 1664 3721
imp 3720 3722
all 3723
imp 3724 89
imp 3567 3725
imp 3726 89
+ 1511 1
= 3728 51
imp 3729 89
all 3730
imp 3731 89
imp 3732 1350
v n16
* 5 3734
s 3735
+ 3736 1
= 3737 288
imp 3738 89
all 3739
imp 3740 89
+ 293 3735
= 142 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3741 3747
imp 3748 89
imp 281 3749
imp 1292 3750
all 3751
all 3752
imp 3753 1312
imp 3754 89
imp 3755 89
imp 262 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 1848
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
= 247 1511
imp 3770 89
all 3771
imp 3772 89
* 1511 1
= 3774 5
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 1854 3779
imp 3773 3780
imp 3781 89
imp 3769 3782
imp 3783 89
imp 3784 89
imp 1846 3785
imp 3786 89
imp 3787 89
imp 3733 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3727 3793
imp 3727 89
imp 3795 1233
imp 3796 89
imp 3794 3797
imp 3798 89
imp 3799 89
imp 3716 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
= 184 3680
imp 3806 89
all 3807
imp 3808 89
imp 3809 1752
all 3810
all 3811
s 3240
* 3813 5
s 3814
= 752 3815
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
imp 262 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3732 1233
imp 1180 3750
all 3842
all 3843
imp 3844 1367
imp 3845 89
imp 3846 89
imp 262 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 1848
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 3782
imp 3861 89
imp 3862 89
imp 1881 3863
imp 3864 89
imp 3865 89
imp 3841 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3727 3871
imp 3795 1415
imp 3873 89
imp 3872 3874
imp 3875 89
imp 3876 89
imp 3840 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 119
imp 3805 3883
all 3884
+ 876 1
= 3886 606
imp 3887 89
all 3888
imp 3889 89
= 7 777
imp 3891 89
all 3892
imp 3893 89
* 3511 3449
+ 3895 777
= 184 3896
imp 3897 89
all 3898
imp 3899 89
imp 3900 1752
all 3901
all 3902
+ 3450 599
s 3904
* 3905 5
s 3906
= 752 3907
imp 3908 89
all 3909
imp 3910 89
* 1 3907
+ 3912 127
= 17 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3911 3918
imp 3919 89
imp 3920 89
imp 3903 3921
imp 3922 89
imp 3923 89
imp 262 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
= 59 2563
imp 3933 89
all 3934
imp 3935 89
= 1 1511
imp 1664 3937
imp 3936 3938
all 3939
imp 3940 89
imp 3773 3941
imp 3942 89
+ 2563 1
= 3944 51
imp 3945 89
all 3946
imp 3947 89
imp 3948 1350
v n17
* 5 3950
s 3951
+ 3952 1
= 3953 288
imp 3954 89
all 3955
imp 3956 89
+ 293 3951
= 142 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 3957 3963
imp 3964 89
imp 281 3965
imp 1292 3966
all 3967
all 3968
imp 3969 1312
imp 3970 89
imp 3971 89
imp 262 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 1848
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
= 247 2563
imp 3986 89
all 3987
imp 3988 89
* 2563 1
= 3990 5
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 1854 3995
imp 3989 3996
imp 3997 89
imp 3985 3998
imp 3999 89
imp 4000 89
imp 1846 4001
imp 4002 89
imp 4003 89
imp 3949 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 3943 4009
imp 3943 89
imp 4011 1233
imp 4012 89
imp 4010 4013
imp 4014 89
imp 4015 89
imp 3932 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
= 184 3895
imp 4022 89
all 4023
imp 4024 89
imp 4025 1752
all 4026
all 4027
s 3450
* 4029 5
s 4030
= 752 4031
imp 4032 89
all 4033
imp 4034 89
* 1 4031
+ 4036 127
= 17 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4035 4042
imp 4043 89
imp 4044 89
imp 4028 4045
imp 4046 89
imp 4047 89
imp 262 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 3948 1233
imp 1180 3966
all 4058
all 4059
imp 4060 1367
imp 4061 89
imp 4062 89
imp 262 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 1848
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 3998
imp 4077 89
imp 4078 89
imp 1881 4079
imp 4080 89
imp 4081 89
imp 4057 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 3943 4087
imp 4011 1415
imp 4089 89
imp 4088 4090
imp 4091 89
imp 4092 89
imp 4056 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 119
imp 4021 4099
all 4100
all 4101
imp 3894 4102
= 7 810
imp 4104 89
all 4105
imp 4106 89
* 3734 810
+ 4108 777
= 184 4109
imp 4110 89
all 4111
imp 4112 89
imp 4113 1752
all 4114
all 4115
* 3298 606
+ 4117 599
s 4118
* 4119 5
s 4120
= 752 4121
imp 4122 89
all 4123
imp 4124 89
* 1 4121
+ 4126 127
= 17 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4125 4132
imp 4133 89
imp 4134 89
imp 4116 4135
imp 4136 89
imp 4137 89
imp 262 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
= 59 3449
imp 4147 89
all 4148
imp 4149 89
= 1 2563
imp 1664 4151
imp 4150 4152
all 4153
imp 4154 89
imp 3989 4155
imp 4156 89
+ 3449 1
= 4158 51
imp 4159 89
all 4160
imp 4161 89
imp 4162 1350
v n18
* 5 4164
s 4165
+ 4166 1
= 4167 288
imp 4168 89
all 4169
imp 4170 89
+ 293 4165
= 142 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
imp 4171 4177
imp 4178 89
imp 281 4179
imp 1292 4180
all 4181
all 4182
imp 4183 1312
imp 4184 89
imp 4185 89
imp 262 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 1848
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
= 247 3449
imp 4200 89
all 4201
imp 4202 89
* 3449 1
= 4204 5
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 1854 4209
imp 4203 4210
imp 4211 89
imp 4199 4212
imp 4213 89
imp 4214 89
imp 1846 4215
imp 4216 89
imp 4217 89
imp 4163 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4157 4223
imp 4157 89
imp 4225 1233
imp 4226 89
imp 4224 4227
imp 4228 89
imp 4229 89
imp 4146 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
= 184 4108
imp 4236 89
all 4237
imp 4238 89
imp 4239 1752
all 4240
all 4241
s 4117
* 4243 5
s 4244
= 752 4245
imp 4246 89
all 4247
imp 4248 89
* 1 4245
+ 4250 127
= 17 4251
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4249 4256
imp 4257 89
imp 4258 89
imp 4242 4259
imp 4260 89
imp 4261 89
imp 262 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4162 1233
imp 1180 4180
all 4272
all 4273
imp 4274 1367
imp 4275 89
imp 4276 89
imp 262 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 1848
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 4212
imp 4291 89
imp 4292 89
imp 1881 4293
imp 4294 89
imp 4295 89
imp 4271 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4157 4301
imp 4225 1415
imp 4303 89
imp 4302 4304
imp 4305 89
imp 4306 89
imp 4270 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 119
imp 4235 4313
all 4314
all 4315
imp 4107 4316
all 4317
hyp
spec 3238 599 4319
spec 4318 142 4320
spec 4103 282 4321
mp 3890 4322 4319
spec 3885 17 4323
spec 3679 1 4324
= 184 3460
imp 4326 89
all 4327
imp 4328 89
imp 4329 1752
all 4330
all 4331
* 810 606
+ 4333 777
s 4334
* 4335 5
s 4336
= 3886 4337
imp 4338 89
all 4339
imp 4340 89
* 1 4337
+ 4342 599
= 17 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4341 4348
imp 4349 89
imp 4350 89
imp 4332 4351
imp 4352 89
imp 4353 89
imp 262 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
+ 777 1
= 4363 51
imp 4364 89
all 4365
imp 4366 89
imp 4367 1350
* 5 3449
s 4369
+ 4370 1
= 4371 288
imp 4372 89
all 4373
imp 4374 89
+ 293 4369
= 142 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 4375 4381
imp 4382 89
imp 281 4383
imp 1292 4384
all 4385
all 4386
imp 4387 1312
imp 4388 89
imp 4389 89
imp 262 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 1588
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
* 777 1
= 4404 5
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 1553 4409
imp 3280 4410
imp 4411 89
imp 4403 4412
imp 4413 89
imp 4414 89
imp 1510 4415
imp 4416 89
imp 4417 89
imp 4368 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 2553 4423
imp 2553 89
imp 4425 1233
imp 4426 89
imp 4424 4427
imp 4428 89
imp 4429 89
imp 4362 4430
imp 4431 89
spec 3446 127 4319
mp 4362 4319 4319
intro 4319
mp 4424 4319 4435
mp 2553 4319 4319
intro 4437
dne 4438
intro 4439
mp 4426 4436 4440
intro 4441
mp 4429 4434 4442
intro 4443
mp 4432 4433 4444
intro 4445
mp 3448 4325 4446
= 184 3459
imp 4448 89
all 4449
imp 4450 89
imp 4451 1752
all 4452
all 4453
s 4333
* 4455 5
s 4456
= 649 4457
imp 4458 89
all 4459
imp 4460 89
* 1 4457
+ 4462 142
= 17 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4461 4468
imp 4469 89
imp 4470 89
imp 4454 4471
imp 4472 89
imp 4473 89
imp 262 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4367 1415
imp 1011 4384
all 4484
all 4485
imp 4486 1046
imp 4487 89
imp 4488 89
imp 262 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 1418
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 1234 4409
imp 3280 4503
imp 4504 89
imp 4502 4505
imp 4506 89
imp 4507 89
imp 1417 4508
imp 4509 89
imp 4510 89
imp 4483 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 2553 4516
imp 4425 206
imp 4518 89
imp 4517 4519
imp 4520 89
imp 4521 89
imp 4482 4522
imp 4523 89
spec 3367 5 4319
mp 4482 4319 4319
mp 4517 4319 4435
mp 4518 4527 4440
intro 4528
mp 4521 4526 4529
intro 4530
mp 4524 4525 4531
intro 4532
mp 3369 4447 4533
intro 4534
intro 4535
intro 4536
intro 4537
gen 4538
gen 4539
gen 4540
gen 4541
intro 4542
intro 4543
gen 4544
gen 4545
gen 4546
intro 4547
s 6
+ 4549 1
= 4550 127
imp 4551 89
all 4552
imp 4553 89
+ 3105 2871
= 184 4555
imp 4556 89
all 4557
imp 4558 89
imp 4559 1752
all 4560
all 4561
+ 3114 876
s 4563
* 4564 5
s 4565
= 752 4566
imp 4567 89
all 4568
imp 4569 89
* 1 4566
+ 4571 127
= 17 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 4570 4577
imp 4578 89
imp 4579 89
imp 4562 4580
imp 4581 89
imp 4582 89
imp 262 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 3166
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 3232
all 4597
all 4598
imp 4554 4599
imp 3236 4600
all 4601
* 810 777
+ 4603 0
= 184 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 1752
all 4609
all 4610
* 606 599
+ 4612 0
s 4613
* 4614 5
s 4615
= 752 4616
imp 4617 89
all 4618
imp 4619 89
* 1 4616
+ 4621 127
= 17 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4620 4627
imp 4628 89
imp 4629 89
imp 4611 4630
imp 4631 89
imp 4632 89
imp 262 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 3010
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
= 184 4603
imp 4647 89
all 4648
imp 4649 89
imp 4650 1752
all 4651
all 4652
s 4612
* 4654 5
s 4655
= 752 4656
imp 4657 89
all 4658
imp 4659 89
* 1 4656
+ 4661 127
= 17 4662
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 4660 4667
imp 4668 89
imp 4669 89
imp 4653 4670
imp 4671 89
imp 4672 89
imp 262 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 1507 1233
imp 1180 1527
all 4683
all 4684
imp 4685 1367
imp 4686 89
imp 4687 89
imp 262 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 1848
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 2929
imp 4702 89
imp 4703 89
imp 1881 4704
imp 4705 89
imp 4706 89
imp 4682 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 2905 4712
imp 2942 1415
imp 4714 89
imp 4713 4715
imp 4716 89
imp 4717 89
imp 4681 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 119
imp 4646 4724
all 4725
all 4726
imp 328 4727
ind 3236
imp 4681 3010
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 2560 1509
imp 2867 2579
all 4736
all 4737
imp 4738 2887
imp 4739 89
imp 4740 89
imp 262 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 1848
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 3151
imp 4755 89
imp 4756 89
imp 2907 4757
imp 4758 89
imp 4759 89
imp 4735 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 2833 4765
imp 2835 1350
imp 4767 89
imp 4766 4768
imp 4769 89
imp 4770 89
imp 3206 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 3231 2351
imp 4776 4777
* 1511 1249
= 184 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 1752
all 4784
all 4785
s 4603
* 4787 5
s 4788
= 752 4789
imp 4790 89
all 4791
imp 4792 89
* 1 4789
+ 4794 127
= 17 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
imp 4802 89
imp 4786 4803
imp 4804 89
imp 4805 89
imp 262 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4398 1848
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 1854 4409
imp 3280 4820
imp 4821 89
imp 4819 4822
imp 4823 89
imp 4824 89
imp 1846 4825
imp 4826 89
imp 4827 89
imp 4368 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 2553 4833
imp 4834 4427
imp 4835 89
imp 4836 89
imp 4814 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4367 1233
imp 1180 4384
all 4844
all 4845
imp 4846 1367
imp 4847 89
imp 4848 89
imp 262 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 1848
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 4822
imp 4863 89
imp 4864 89
imp 1881 4865
imp 4866 89
imp 4867 89
imp 4843 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 2553 4873
imp 4425 1415
imp 4875 89
imp 4874 4876
imp 4877 89
imp 4878 89
imp 4814 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 119
imp 4842 4885
all 4886
* 2563 1511
= 184 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 1752
all 4893
all 4894
s 3105
* 4896 5
s 4897
= 752 4898
imp 4899 89
all 4900
imp 4901 89
* 1 4898
+ 4903 127
= 17 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4902 4909
imp 4910 89
imp 4911 89
imp 4895 4912
imp 4913 89
imp 4914 89
imp 262 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 1875
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4923 1903
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 119
imp 4928 4934
all 4935
all 4936
spec 1913 436 4319
spec 4937 127 4938
spec 4887 5 4939
spec 4778 1 4940
imp 1939 4771
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
+ 436 0
+ 2336 0
= 4948 1
= 1 2336
* 1 142
= 1428 4951
spec 66 127 4319
spec 4952 17 4953
refl 436
law 4955
subst 4950 436 2464 4954 4956
+ 2464 0
add0 2464
law 4959
+ 1 0
= 4948 4961
refl 4947
law 4963
subst 4962 436 2464 4954 4964
subst 4949 4958 2464 4960 4965
subst 4949 2464 436 4957 4966
subst 4946 4947 436 4967 4319
mp 4734 4941 4968
mp 4723 4969 4319
intro 4970
intro 4971
gen 4972
gen 4973
intro 4974
mp 4728 4729 4975
+ 4779 810
= 184 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 1752
all 4982
all 4983
+ 4603 606
s 4985
* 4986 5
s 4987
= 752 4988
imp 4989 89
all 4990
imp 4991 89
* 1 4988
+ 4993 127
= 17 4994
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
imp 4992 4999
imp 5000 89
imp 5001 89
imp 4984 5002
imp 5003 89
imp 5004 89
imp 262 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 4879
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
all 5019
+ 4888 1249
= 184 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 1752
all 5026
all 5027
s 3106
* 5029 5
s 5030
= 752 5031
imp 5032 89
all 5033
imp 5034 89
* 1 5031
+ 5036 127
= 17 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5035 5042
imp 5043 89
imp 5044 89
imp 5028 5045
imp 5046 89
imp 5047 89
imp 262 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 2076
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
spec 2085 2337 4319
spec 5064 142 5065
+ 4612 650
= 5067 0
imp 5068 1415
= 64 4563
imp 5070 89
imp 4497 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5068 89
imp 5077 4409
imp 3280 5078
imp 5079 89
imp 5076 5080
imp 5081 89
imp 5082 89
imp 5069 5083
imp 5084 89
imp 5085 89
imp 4483 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 2553 5091
imp 5092 4519
imp 5093 89
imp 5094 89
all 5095
= 4563 0
imp 5097 1415
+ 4603 1296
= 64 5099
imp 5100 89
imp 1057 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5097 89
imp 5107 1482
imp 1480 5108
imp 5109 89
imp 5106 5110
imp 5111 89
imp 5112 89
imp 5098 5113
imp 5114 89
imp 5115 89
imp 1467 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 2009 5121
imp 5122 2032
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
+ 2657 386
spec 2038 5128 4319
spec 5127 282 5129
= 127 17
= 142 1
= 13 127
imp 4923 3443
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 3296 1350
imp 1292 3314
all 5140
all 5141
imp 5142 1312
imp 5143 89
imp 5144 89
imp 262 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 1848
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 3346
imp 5159 89
imp 5160 89
imp 1846 5161
imp 5162 89
imp 5163 89
imp 5139 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 3291 5169
imp 3359 1233
imp 5171 89
imp 5170 5172
imp 5173 89
imp 5174 89
imp 5056 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
* 3449 2563
+ 5181 1511
= 184 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 1752
all 5187
all 5188
s 4977
* 5190 5
s 5191
= 752 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 127
= 17 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
imp 5205 89
imp 5189 5206
imp 5207 89
imp 5208 89
imp 262 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 3504 1509
imp 2867 3527
all 5219
all 5220
imp 5221 2887
imp 5222 89
imp 5223 89
imp 262 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 1848
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 3576
imp 5238 89
imp 5239 89
imp 2907 5240
imp 5241 89
imp 5242 89
imp 5218 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 3499 5248
imp 3589 1350
imp 5250 89
imp 5249 5251
imp 5252 89
imp 5253 89
imp 5217 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
= 184 5181
imp 5260 89
all 5261
imp 5262 89
imp 5263 1752
all 5264
all 5265
s 4779
* 5267 5
s 5268
= 752 5269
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
imp 262 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 3671
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 2351
imp 5259 5300
* 3298 3449
+ 5302 2563
= 184 5303
imp 5304 89
all 5305
imp 5306 89
imp 5307 1752
all 5308
all 5309
s 5021
* 5311 5
s 5312
= 752 5313
imp 5314 89
all 5315
imp 5316 89
* 1 5313
+ 5318 127
= 17 5319
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 5317 5324
imp 5325 89
imp 5326 89
imp 5310 5327
imp 5328 89
imp 5329 89
imp 262 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 3800
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
= 184 5302
imp 5344 89
all 5345
imp 5346 89
imp 5347 1752
all 5348
all 5349
s 4888
* 5351 5
s 5352
= 752 5353
imp 5354 89
all 5355
imp 5356 89
* 1 5353
+ 5358 127
= 17 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5357 5364
imp 5365 89
imp 5366 89
imp 5350 5367
imp 5368 89
imp 5369 89
imp 262 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 3877
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 119
imp 5343 5384
all 5385
+ 650 1
= 5387 606
imp 5388 89
all 5389
imp 5390 89
= 5387 650
imp 5392 89
all 5393
imp 5394 89
= 3886 876
imp 5396 89
all 5397
imp 5398 89
= 3886 5
imp 5400 89
all 5401
imp 5402 89
imp 5403 5403
imp 5399 5404
+ 1296 1
= 5406 17
imp 5407 89
all 5408
imp 5409 89
= 5406 5
imp 5411 89
all 5412
imp 5413 89
imp 123 5414
imp 5410 5415
all 5416
spec 140 648 4319
spec 5417 648 5418
spec 5405 599 5419
spec 107 648 4319
mp 5395 5420 5421
s 650
+ 5423 1
= 5424 606
imp 5425 89
all 5426
imp 5427 89
= 5387 5423
imp 5429 89
all 5430
imp 5431 89
s 876
= 3886 5433
imp 5434 89
all 5435
imp 5436 89
+ 5433 1
= 5438 5
imp 5439 89
all 5440
imp 5441 89
imp 5442 5403
imp 5437 5443
spec 5417 887 5418
spec 5444 599 5445
spec 117 648 4319
mp 5432 5446 5447
mp 5428 5448 4319
mp 5391 5422 5449
mp 5391 4319 5450
spec 5386 5 5451
spec 5301 17 5452
mp 5180 5453 4319
mp 5138 5454 4319
refl 5
law 5456
subst 2003 5 17 5455 5457
= 128 127
= 1 5
imp 3296 1415
imp 1011 3314
all 5462
all 5463
imp 5464 1046
imp 5465 89
imp 5466 89
imp 262 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 5101
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5107 3343
imp 3337 5481
imp 5482 89
imp 5480 5483
imp 5484 89
imp 5485 89
imp 5098 5486
imp 5487 89
imp 5488 89
imp 5461 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 3291 5494
imp 3359 206
imp 5496 89
imp 5495 5497
imp 5498 89
imp 5499 206
= 319 650
imp 5501 89
all 5502
imp 5503 89
imp 3504 1415
+ 4603 17
= 5506 0
imp 5507 1415
imp 1011 3527
all 5509
all 5510
imp 5511 1046
imp 5512 89
imp 5513 89
imp 262 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
+ 3105 127
= 64 5523
imp 5524 89
imp 5522 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5507 89
imp 5531 3573
imp 3567 5532
imp 5533 89
imp 5530 5534
imp 5535 89
imp 5536 89
imp 5508 5537
imp 5538 89
imp 5539 89
imp 5505 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 3499 5545
imp 3589 206
imp 5547 89
imp 5546 5548
imp 5549 89
imp 5550 206
all 5551
imp 3894 5552
imp 332 5553
imp 3732 1415
* 1249 127
+ 5556 17
= 5557 0
imp 5558 1415
imp 1011 3750
all 5560
all 5561
imp 5562 1046
imp 5563 89
imp 5564 89
imp 262 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
* 1511 142
+ 5574 127
= 64 5575
imp 5576 89
imp 5573 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5558 89
imp 5583 3779
imp 3773 5584
imp 5585 89
imp 5582 5586
imp 5587 89
imp 5588 89
imp 5559 5589
imp 5590 89
imp 5591 89
imp 5555 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 3727 5597
imp 3795 206
imp 5599 89
imp 5598 5600
imp 5601 89
imp 5602 206
all 5603
imp 4107 5604
imp 332 5605
all 5606
spec 3103 599 4319
spec 5607 282 5608
spec 5554 648 5609
spec 323 142 4319
mp 5504 5610 5611
mp 5428 5612 4319
spec 5500 1 5613
mp 5094 5614 4319
refl 1
law 5616
subst 5460 1 0 5615 5617
add0 17
law 5619
subst 5459 0 1 5618 5620
subst 5133 17 5 5458 5621
+ 4612 282
s 5623
= 5624 0
imp 5625 1415
= 64 3116
imp 5627 89
imp 4497 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5625 89
imp 5634 4409
imp 3280 5635
imp 5636 89
imp 5633 5637
imp 5638 89
imp 5639 89
imp 5626 5640
imp 5641 89
imp 5642 89
imp 4483 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 2553 5648
imp 5649 4519
imp 5650 89
= 184 5311
imp 5652 89
all 5653
imp 5654 89
imp 5655 1752
all 5656
all 5657
s 5029
* 5659 5
s 5660
= 752 5661
imp 5662 89
all 5663
imp 5664 89
* 1 5661
+ 5666 127
= 17 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5665 5672
imp 5673 89
imp 5674 89
imp 5658 5675
imp 5676 89
imp 5677 89
imp 262 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 3296 2554
imp 3510 3314
all 5688
all 5689
imp 5690 3547
imp 5691 89
imp 5692 89
imp 262 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 1848
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 3346
imp 5707 89
imp 5708 89
imp 3506 5709
imp 5710 89
imp 5711 89
imp 5687 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 3291 5717
imp 3359 1509
imp 5719 89
imp 5718 5720
imp 5721 89
imp 5722 89
imp 5686 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
s 5182
= 184 5729
imp 5730 89
all 5731
imp 5732 89
imp 5733 1752
all 5734
all 5735
s 5190
* 5737 5
s 5738
= 752 5739
imp 5740 89
all 5741
imp 5742 89
* 1 5739
+ 5744 127
= 17 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5743 5750
imp 5751 89
imp 5752 89
imp 5736 5753
imp 5754 89
imp 5755 89
imp 262 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
= 599 0
imp 3504 5765
imp 1415 5765
= 184 2563
imp 5768 89
all 5769
imp 5770 89
imp 5771 3527
all 5772
all 5773
* 2953 5
s 5775
= 752 5776
imp 5777 89
all 5778
imp 5779 89
* 1 5776
+ 5781 127
= 17 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 5780 5787
imp 5788 89
imp 5789 89
imp 5774 5790
imp 5791 89
imp 5792 89
imp 262 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 1848
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 3576
imp 5807 89
imp 5808 89
imp 5767 5809
imp 5810 89
imp 5811 89
imp 5766 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 3499 5817
imp 3589 2554
imp 5819 89
imp 5818 5820
imp 5821 89
imp 5822 89
imp 5764 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
= 3116 0
imp 5829 1415
= 64 4986
imp 5831 89
imp 5475 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5829 89
imp 5838 3343
imp 3337 5839
imp 5840 89
imp 5837 5841
imp 5842 89
imp 5843 89
imp 5830 5844
imp 5845 89
imp 5846 89
imp 5461 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 3291 5852
imp 5853 5497
imp 5854 89
= 142 25
imp 5855 5856
imp 5828 5857
imp 5259 5858
imp 3732 2554
imp 3510 3750
all 5861
all 5862
imp 5863 3547
imp 5864 89
imp 5865 89
imp 262 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 1848
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 3782
imp 5880 89
imp 5881 89
imp 3506 5882
imp 5883 89
imp 5884 89
imp 5860 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 3727 5890
imp 3795 1509
imp 5892 89
imp 5891 5893
imp 5894 89
imp 5895 89
imp 5338 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
s 5303
= 184 5902
imp 5903 89
all 5904
imp 5905 89
imp 5906 1752
all 5907
all 5908
s 5311
* 5910 5
s 5911
= 752 5912
imp 5913 89
all 5914
imp 5915 89
* 1 5912
+ 5917 127
= 17 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5916 5923
imp 5924 89
imp 5925 89
imp 5909 5926
imp 5927 89
imp 5928 89
imp 262 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 3800
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
= 4986 0
imp 5943 1415
= 64 5029
imp 5945 89
imp 5522 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5943 89
imp 5952 3573
imp 3567 5953
imp 5954 89
imp 5951 5955
imp 5956 89
imp 5957 89
imp 5944 5958
imp 5959 89
imp 5960 89
imp 5505 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 3499 5966
imp 5967 5548
imp 5968 89
= 5 128
imp 5969 5970
imp 5942 5971
imp 5901 5972
all 5973
* 3511 3298
+ 5975 3449
= 184 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 1752
all 5981
all 5982
* 5729 5
s 5984
= 752 5985
imp 5986 89
all 5987
imp 5988 89
* 1 5985
+ 5990 127
= 17 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 5989 5996
imp 5997 89
imp 5998 89
imp 5983 5999
imp 6000 89
imp 6001 89
imp 262 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 3948 1509
imp 2867 3966
all 6012
all 6013
imp 6014 2887
imp 6015 89
imp 6016 89
imp 262 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 1848
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 3998
imp 6031 89
imp 6032 89
imp 2907 6033
imp 6034 89
imp 6035 89
imp 6011 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 3943 6041
imp 4011 1350
imp 6043 89
imp 6042 6044
imp 6045 89
imp 6046 89
imp 6010 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
s 5976
= 184 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 1752
all 6058
all 6059
s 5729
* 6061 5
s 6062
= 752 6063
imp 6064 89
all 6065
imp 6066 89
* 1 6063
+ 6068 127
= 17 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6067 6074
imp 6075 89
imp 6076 89
imp 6060 6077
imp 6078 89
imp 6079 89
imp 262 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 4016
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
= 5029 0
imp 6094 1415
= 64 5190
imp 6096 89
imp 5573 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6094 89
imp 6103 3779
imp 3773 6104
imp 6105 89
imp 6102 6106
imp 6107 89
imp 6108 89
imp 6095 6109
imp 6110 89
imp 6111 89
imp 5555 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 3727 6117
imp 6118 5600
imp 6119 89
imp 6120 3045
imp 6093 6121
imp 6052 6122
all 6123
all 6124
* 3734 3511
+ 6126 3298
= 184 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 1752
all 6132
all 6133
* 5902 5
s 6135
= 752 6136
imp 6137 89
all 6138
imp 6139 89
* 1 6136
+ 6141 127
= 17 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6140 6147
imp 6148 89
imp 6149 89
imp 6134 6150
imp 6151 89
imp 6152 89
imp 262 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 2947
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
s 6127
= 184 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 1752
all 6172
all 6173
s 5902
* 6175 5
s 6176
= 752 6177
imp 6178 89
all 6179
imp 6180 89
* 1 6177
+ 6182 127
= 17 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6181 6188
imp 6189 89
imp 6190 89
imp 6174 6191
imp 6192 89
imp 6193 89
imp 262 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 3010
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
= 5190 0
imp 6208 1415
= 64 5311
imp 6210 89
imp 1279 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 6208 89
imp 6217 1288
imp 1248 6218
imp 6219 89
imp 6216 6220
imp 6221 89
imp 6222 89
imp 6209 6223
imp 6224 89
imp 6225 89
imp 1640 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 1844 6231
imp 6232 3042
imp 6233 89
imp 6234 3045
imp 6207 6235
imp 6166 6236
all 6237
all 6238
all 6239
+ 2698 142
spec 3052 6241 4319
spec 6240 599 6242
spec 6125 5 6243
spec 5974 127 6244
spec 5859 1 6245
mp 5180 6246 4319
imp 1939 5823
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
+ 2698 648
s 6241
= 5067 1
* 282 599
+ 142 6256
+ 51 6257
= 1 5624
= 5624 1
+ 6257 51
* 599 606
+ 282 6262
+ 6263 51
= 6264 1
+ 51 6256
+ 142 6266
+ 282 319
+ 51 1344
= 6268 6269
+ 599 8
+ 5 1503
= 6271 6272
all 6273
spec 34 142 4319
spec 6274 51 6275
spec 6270 6256 6276
+ 6256 51
+ 142 6278
+ 6262 51
+ 282 6280
= 6281 1344
+ 6262 1
+ 1 6262
= 6283 6284
spec 15 6256 4319
spec 6285 51 6286
refl 6279
law 6288
subst 6282 6278 6266 6287 6289
+ 6263 1
+ 282 6283
= 6291 6292
+ 599 5
+ 6294 1
= 6295 6271
all 6296
spec 23 142 4319
spec 6297 6256 6298
spec 6293 51 6299
subst 6265 6279 6267 6290 6300
subst 6265 6267 6258 6277 6301
s 6257
= 1 6264
+ 6257 0
s 6305
+ 6263 0
s 6307
= 6308 208
add0 6257
law 6310
refl 6306
law 6312
subst 6309 6305 6257 6311 6313
addS 6257 0
law 6315
subst 6265 6306 6303 6314 6316
refl 6261
law 6318
subst 6304 6261 6303 6317 6319
= 5624 208
= 5623 1
+ 6256 142
spec 6285 142 6286
+ 1 282
= 5623 6325
* 1 606
= 2601 6327
spec 66 599 4319
spec 6328 282 6329
refl 6241
law 6331
subst 6326 2698 6256 6330 6332
subst 6322 6323 6257 6324 6333
refl 6254
law 6335
subst 6321 6241 6257 6334 6336
subst 6260 6303 6261 6320 6337
subst 6260 6261 6258 6302 6338
subst 6259 6254 6258 6339 6336
+ 51 142
+ 6256 6341
+ 51 282
+ 6262 6343
= 6344 1
+ 51 6323
+ 6262 282
+ 51 6347
= 6348 319
refl 6346
law 6350
subst 6349 6323 6257 6324 6351
+ 6262 319
+ 51 6283
= 6353 6354
* 606 777
+ 6356 8
+ 6356 1
+ 5 6358
= 6357 6359
all 6360
spec 34 6256 4319
spec 6361 51 6362
spec 6355 142 6363
subst 6345 6346 6258 6352 6364
+ 6256 648
+ 6262 650
= 6367 6283
= 650 1
+ 142 51
= 1344 6325
spec 15 142 4319
spec 6371 51 6372
+ 282 51
= 1 6374
= 6374 1
+ 142 0
s 6377
+ 282 0
s 6379
= 6380 208
add0 142
law 6382
refl 6378
law 6384
subst 6381 6377 142 6383 6385
addS 142 0
law 6387
subst 6376 6378 648 6386 6388
refl 6370
law 6390
subst 6375 6370 648 6389 6391
subst 6369 6370 6341 6373 6392
refl 6366
law 6394
subst 6368 648 6341 6393 6395
+ 1 650
= 5067 6397
refl 6253
law 6399
subst 6398 2698 6256 6330 6400
subst 6255 6366 6342 6396 6401
subst 6255 6342 6258 6365 6402
subst 6255 6258 6254 6340 6403
subst 6252 6253 6254 6404 4319
mp 5728 6247 6405
subst 3363 6253 6254 6404 4319
mp 5651 6406 6407
subst 5132 8 17 5622 6408
mp 5131 4319 6409
intro 6410
gen 6411
mp 5096 5130 6412
intro 6413
dne 6414
mp 37 4319 6415
intro 6416
gen 6417
mp 5020 5066 6418
intro 6419
dne 6420
intro 6421
intro 6422
gen 6423
gen 6424
intro 6425
intro 6426
gen 6427
mp 4602 4976 6428
gen 6429
gen 6430
mp 3239 4548 6431
intro 6432
= 341 532
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
= 59 2337
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
= 3072 0
imp 6444 1415
= 64 6241
imp 6446 89
imp 1057 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6444 89
imp 6453 1482
imp 1480 6454
imp 6455 89
imp 6452 6456
imp 6457 89
imp 6458 89
imp 6445 6459
imp 6460 89
imp 6461 89
imp 1467 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 2009 6467
imp 6468 2032
imp 6469 89
imp 6470 206
all 6471
imp 6443 6472
spec 3064 2112 4319
spec 6473 17 6474
spec 196 1 4319
imp 722 201
imp 2393 6477
= 752 17
imp 6479 89
all 6480
imp 6481 89
= 752 5
imp 6483 89
all 6484
imp 6485 89
imp 123 6486
imp 6482 6487
all 6488
spec 140 208 4319
spec 6489 17 6490
spec 6478 1 6491
mp 510 6492 4319
imp 207 722
imp 1432 6494
spec 3068 17 4319
spec 6495 1 6496
= 341 436
imp 6498 89
all 6499
imp 6500 89
= 1428 2336
imp 6502 89
all 6503
imp 6504 89
+ 2336 5
= 1428 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 1432
imp 6505 6511
= 1283 18
imp 6513 89
all 6514
imp 6515 89
imp 6516 1287
imp 1391 6517
all 6518
spec 2191 17 4319
spec 6519 69 6520
spec 6512 1 6521
= 69 69
spec 6499 5 4319
refl 69
law 6525
mp 6523 6524 6526
intro 6527
mp 6501 6522 6528
mp 6437 6529 4319
mp 931 6497 6530
= 0 1
imp 6532 89
imp 332 6533
spec 204 0 4319
spec 6534 1 6535
mp 332 6536 4319
subst 5460 1 0 4319 5617
mp 6532 6537 6538
intro 6539
mp 207 6531 6540
mp 136 6493 6541
mp 195 6476 6542
intro 6543
mp 6438 6475 6544
intro 6545
intro 6546
gen 6547
gen 6548
gen 6549
mp 3104 6433 6550
intro 6551
+ 163 1
= 6553 17
imp 6554 89
all 6555
imp 6556 89
= 128 163
imp 6558 89
all 6559
imp 6560 89
= 143 161
imp 6562 89
all 6563
imp 6564 89
= 162 5
imp 6566 89
all 6567
imp 6568 89
imp 6569 722
imp 6565 6570
= 1344 17
imp 6572 89
all 6573
imp 6574 89
= 1344 5
imp 6576 89
all 6577
imp 6578 89
imp 123 6579
imp 6575 6580
all 6581
spec 140 17 4319
spec 6582 70 6583
spec 6571 5 6584
= 143 2242
imp 6586 89
all 6587
imp 6588 89
imp 332 6589
spec 362 17 4319
spec 6590 1 6591
imp 6533 332
imp 112 6593
spec 225 0 4319
spec 6594 1 6595
spec 112 1 4319
mp 112 6596 6597
refl 0
law 6599
subst 206 0 1 4319 6600
mp 206 4319 6601
intro 6602
mp 6533 6598 6603
mp 332 6592 6604
mp 6561 6585 6605
= 163 1
imp 6607 6569
spec 125 70 4319
spec 6608 5 6609
mp 924 6610 4319
mp 6557 6606 6611
intro 6612
* 17 0
mul0 17
law 6615
= 163 341
refl 70
law 6618
subst 6617 1 0 4319 6619
subst 6607 6614 0 6616 6620
= 1 163
subst 6622 70 5 4319 6619
subst 2351 70 0 6621 6623
mp 1415 4319 6624
intro 6625
mp 207 6613 6626
mp 132 4319 6627
intro 6628
gen 6629
mp 926 4319 6630
intro 6631
dne 6632
intro 6633
intro 6634
gen 6635
gen 6636
mp 3069 6552 6637
intro 6638
mp 2031 4319 4319
intro 6640
intro 6641
mp 2033 4319 6642
intro 6643
dne 6644
mp 2030 6645 4319
mp 206 4319 6646
intro 6647
imp 1725 206
= 70 127
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 1279 1418
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 1234 1288
imp 1248 6660
imp 6661 89
imp 6659 6662
imp 6663 89
imp 6664 89
imp 1417 6665
imp 6666 89
imp 6667 89
imp 1640 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 206
all 6674
imp 1482 6675
spec 3058 5 4319
spec 6676 17 6677
mp 6654 6678 4319
spec 6649 1 6679
mp 2029 4319 4319
intro 6681
intro 6682
mp 2033 4319 6683
intro 6684
dne 6685
mp 2009 6686 4319
mp 2028 6680 6687
mp 206 4319 6688
intro 6689
mp 2030 6648 6690
intro 6691
dne 6692
intro 6693
gen 6694
intro 6695
gen 6696
gen 6697
mp 3065 6639 6698
intro 6699
imp 1414 1468
imp 1233 1468
imp 266 1115
all 6703
all 6704
imp 6705 968
imp 6706 89
imp 6707 89
imp 262 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
= 1058 127
imp 6717 89
imp 6716 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 2268 89
imp 1234 6724
imp 1427 6725
imp 6726 89
imp 6723 6727
imp 6728 89
imp 6729 89
imp 6702 6730
imp 6731 89
imp 6732 89
imp 6701 6733
imp 6734 89
imp 1348 1468
imp 1350 1468
imp 266 1265
all 6738
all 6739
imp 6740 968
imp 6741 89
imp 6742 89
imp 262 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 1620
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 1628
imp 6757 89
imp 6758 89
imp 6737 6759
imp 6760 89
imp 6761 89
imp 6736 6762
imp 6763 89
imp 6764 1233
imp 1403 6765
imp 2554 1509
= 1058 599
imp 6768 89
imp 4749 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
= 2601 127
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 2555 6779
imp 2542 6780
imp 6781 89
imp 6774 6782
imp 6783 89
imp 6784 89
imp 6767 6785
imp 6786 89
imp 6787 89
imp 4735 6788
imp 6789 89
imp 2554 1415
imp 2793 2759
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 2767
imp 6797 89
imp 6798 89
imp 6791 6799
imp 6800 89
imp 6801 89
imp 2779 6802
imp 6803 89
= 142 5
imp 6804 6805
imp 6790 6806
all 6807
all 6808
imp 5765 1350
= 1058 606
imp 6811 89
imp 4398 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 5765 89
= 4404 127
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 6818 6823
imp 3280 6824
imp 6825 89
imp 6817 6826
imp 6827 89
imp 6828 89
imp 6810 6829
imp 6830 89
imp 6831 89
imp 4368 6832
imp 6833 89
imp 5765 1415
= 64 606
imp 6836 89
imp 4497 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6818 4409
imp 3280 6843
imp 6844 89
imp 6842 6845
imp 6846 89
imp 6847 89
imp 6835 6848
imp 6849 89
imp 6850 89
imp 4483 6851
imp 6852 89
imp 6853 1610
imp 6834 6854
all 6855
all 6856
all 6857
imp 5153 1543
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
= 3338 127
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 1553 6868
imp 3337 6869
imp 6870 89
imp 6863 6871
imp 6872 89
imp 6873 89
imp 1510 6874
imp 6875 89
imp 6876 89
imp 5139 6877
imp 6878 89
imp 5475 1588
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 1553 3343
imp 3337 6885
imp 6886 89
imp 6884 6887
imp 6888 89
imp 6889 89
imp 1572 6890
imp 6891 89
imp 6892 89
imp 5461 6893
imp 6894 89
imp 6895 1610
imp 6879 6896
all 6897
all 6898
all 6899
all 6900
spec 1617 127 4319
spec 6901 17 6902
spec 6858 5 6903
spec 6809 1 6904
spec 1613 0 6905
spec 6766 17 6906
mp 1444 6907 4319
intro 6600
mp 6701 4319 6909
mp 6702 4319 6909
imp 266 1027
all 6912
all 6913
imp 6914 306
imp 6915 89
imp 6916 89
imp 262 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
* 51 17
= 6926 17
imp 6927 89
imp 6925 6928
imp 6929 89
spec 6721 51 4319
spec 317 127 4319
mp 6925 4319 6932
spec 56 17 4319
mp 6927 6933 6934
intro 6935
mp 6930 6931 6936
intro 6937
mp 6723 4319 6938
intro 4435
mp 6726 6939 6940
intro 6941
mp 6729 6911 6942
intro 6943
mp 6732 6910 6944
intro 6945
mp 6735 6908 6946
mp 1415 4319 6947
intro 6948
gen 6949
mp 1992 4319 6950
intro 6951
dne 6952
intro 6953
gen 6954
intro 6955
gen 6956
gen 6957
mp 3059 6700 6958
intro 6959
= 17 150
s 1511
= 184 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 1752
all 6967
all 6968
s 3531
* 6970 5
s 6971
= 752 6972
imp 6973 89
all 6974
imp 6975 89
* 1 6972
+ 6977 127
= 17 6978
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
imp 6976 6983
imp 6984 89
imp 6985 89
imp 6969 6986
imp 6987 89
imp 6988 89
imp 262 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 4771
imp 6998 89
imp 6999 89
all 7000
= 127 148
+ 17 142
+ 282 127
= 1 7004
spec 6371 17 6372
refl 148
law 7007
subst 7005 148 7003 7006 7008
imp 2560 2554
imp 1233 2554
imp 3510 2579
all 7012
all 7013
imp 7014 3547
imp 7015 89
imp 7016 89
imp 262 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 1418
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 1234 2642
imp 2542 7031
imp 7032 89
imp 7030 7033
imp 7034 89
imp 7035 89
imp 7011 7036
imp 7037 89
imp 7038 89
imp 7010 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 2833 7044
imp 2835 1509
imp 7046 89
imp 7045 7047
imp 7048 89
= 1296 0
imp 7050 1350
= 64 2871
imp 7052 89
imp 2593 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7050 89
imp 7059 2642
imp 2542 7060
imp 7061 89
imp 7058 7062
imp 7063 89
imp 7064 89
imp 7051 7065
imp 7066 89
imp 7067 89
imp 2561 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 2833 7073
imp 7074 2837
imp 7075 89
* 1296 17
= 7077 0
imp 7078 1509
* 2871 127
= 64 7080
imp 7081 89
imp 4749 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7078 89
imp 7088 2642
imp 2542 7089
imp 7090 89
imp 7087 7091
imp 7092 89
imp 7093 89
imp 7079 7094
imp 7095 89
imp 7096 89
imp 4735 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 2833 7102
imp 7103 4768
imp 7104 89
imp 4367 2554
= 7080 0
imp 7107 2554
imp 3510 4384
all 7109
all 7110
imp 7111 3547
imp 7112 89
imp 7113 89
imp 262 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
* 3531 142
= 64 7123
imp 7124 89
imp 7122 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7107 89
imp 7131 4409
imp 3280 7132
imp 7133 89
imp 7130 7134
imp 7135 89
imp 7136 89
imp 7108 7137
imp 7138 89
imp 7139 89
imp 7106 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 2553 7145
imp 4425 1509
imp 7147 89
imp 7146 7148
imp 7149 89
imp 4367 1509
= 2871 0
imp 7152 1509
imp 2867 4384
all 7154
all 7155
imp 7156 2887
imp 7157 89
imp 7158 89
imp 262 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
= 64 3531
imp 7168 89
imp 7167 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7152 89
imp 7175 4409
imp 3280 7176
imp 7177 89
imp 7174 7178
imp 7179 89
imp 7180 89
imp 7153 7181
imp 7182 89
imp 7183 89
imp 7151 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 2553 7189
imp 4425 1350
imp 7191 89
imp 7190 7192
imp 7193 89
imp 4497 1620
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 1387 4409
imp 3280 7200
imp 7201 89
imp 7199 7202
imp 7203 89
imp 7204 89
imp 1641 7205
imp 7206 89
imp 7207 89
imp 4483 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 2553 7213
imp 7214 4519
imp 7215 89
= 142 128
imp 7216 7217
imp 7194 7218
imp 7150 7219
imp 3296 5765
= 7123 0
imp 7222 5765
imp 5771 3314
all 7224
all 7225
imp 7226 5790
imp 7227 89
imp 7228 89
imp 262 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
* 2953 282
= 64 7238
imp 7239 89
imp 7237 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7222 89
imp 7246 3343
imp 3337 7247
imp 7248 89
imp 7245 7249
imp 7250 89
imp 7251 89
imp 7223 7252
imp 7253 89
imp 7254 89
imp 7221 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 3291 7260
imp 3359 2554
imp 7262 89
imp 7261 7263
imp 7264 89
= 3531 0
imp 7266 1233
= 64 2953
imp 7268 89
imp 3328 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7266 89
imp 7275 3343
imp 3337 7276
imp 7277 89
imp 7274 7278
imp 7279 89
imp 7280 89
imp 7267 7281
imp 7282 89
imp 7283 89
imp 3297 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 3291 7289
imp 7290 3361
imp 7291 89
imp 6895 89
all 7293
imp 7294 89
imp 3291 7295
imp 7296 5497
imp 7297 89
= 282 8
imp 7298 7299
imp 7292 7300
imp 7265 7301
all 7302
imp 3504 1350
= 7238 0
imp 7305 1350
imp 1292 3527
all 7307
all 7308
imp 7309 1312
imp 7310 89
imp 7311 89
imp 262 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
* 6962 599
= 64 7321
imp 7322 89
imp 7320 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7305 89
imp 7329 3573
imp 3567 7330
imp 7331 89
imp 7328 7332
imp 7333 89
imp 7334 89
imp 7306 7335
imp 7336 89
imp 7337 89
imp 7304 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 3499 7343
imp 3589 1233
imp 7345 89
imp 7344 7346
imp 7347 89
= 2953 0
imp 7349 1233
= 64 6962
imp 7351 89
imp 3649 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7349 89
imp 7358 3573
imp 3567 7359
imp 7360 89
imp 7357 7361
imp 7362 89
imp 7363 89
imp 7350 7364
imp 7365 89
imp 7366 89
imp 3635 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
imp 3499 7372
imp 7373 3668
imp 7374 89
imp 5522 2759
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 2555 3573
imp 3567 7381
imp 7382 89
imp 7380 7383
imp 7384 89
imp 7385 89
imp 6791 7386
imp 7387 89
imp 7388 89
imp 5505 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 3499 7394
imp 7395 5548
imp 7396 89
imp 7397 2810
imp 7375 7398
imp 7348 7399
all 7400
all 7401
= 876 0
imp 7403 89
* 6962 142
= 7405 0
imp 7406 1350
s 2563
* 7408 282
= 64 7409
imp 7410 89
imp 3764 7411
imp 7412 89
imp 7413 89
all 7414
imp 7415 89
imp 7406 89
imp 7417 3779
imp 3773 7418
imp 7419 89
imp 7416 7420
imp 7421 89
imp 7422 89
imp 7407 7423
imp 7424 89
imp 7425 89
imp 3733 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 3727 7431
imp 7432 3797
imp 7433 89
= 6962 0
imp 7435 1233
= 64 7408
imp 7437 89
imp 3855 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7435 89
imp 7444 3779
imp 3773 7445
imp 7446 89
imp 7443 7447
imp 7448 89
imp 7449 89
imp 7436 7450
imp 7451 89
imp 7452 89
imp 3841 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 3727 7458
imp 7459 3874
imp 7460 89
imp 5573 1588
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 1553 3779
imp 3773 7467
imp 7468 89
imp 7466 7469
imp 7470 89
imp 7471 89
imp 1572 7472
imp 7473 89
imp 7474 89
imp 5555 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 3727 7480
imp 7481 5600
imp 7482 89
imp 7483 2810
imp 7461 7484
imp 7434 7485
all 7486
all 7487
all 7488
imp 207 7489
imp 7059 7490
imp 3980 2737
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 2706 3995
imp 3989 7497
imp 7498 89
imp 7496 7499
imp 7500 89
imp 7501 89
imp 2735 7502
imp 7503 89
imp 7504 89
imp 3949 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 3943 7510
imp 7511 4013
imp 7512 89
imp 4071 2759
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 2555 3995
imp 3989 7519
imp 7520 89
imp 7518 7521
imp 7522 89
imp 7523 89
imp 2757 7524
imp 7525 89
imp 7526 89
imp 4057 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 3943 7532
imp 7533 4090
imp 7534 89
imp 3948 1415
imp 1011 3966
all 7537
all 7538
imp 7539 1046
imp 7540 89
imp 7541 89
imp 262 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 1588
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 1553 3995
imp 3989 7556
imp 7557 89
imp 7555 7558
imp 7559 89
imp 7560 89
imp 1572 7561
imp 7562 89
imp 7563 89
imp 7536 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 3943 7569
imp 4011 206
imp 7571 89
imp 7570 7572
imp 7573 89
imp 7574 2810
imp 7535 7575
imp 7513 7576
all 7577
all 7578
all 7579
imp 207 7580
imp 1854 7581
all 7582
spec 2859 282 4319
spec 7583 876 7584
spec 7491 5 7585
= 0 876
= 319 1296
imp 7588 89
all 7589
imp 7590 89
spec 6534 876 6535
spec 323 599 4319
mp 7591 7592 7593
= 1 1296
refl 876
law 7596
subst 7595 876 0 4319 7597
mp 7587 7594 7598
intro 7599
mp 7404 7586 7600
= 0 5
spec 6534 5 6535
imp 3510 1752
all 7604
all 7605
= 649 3533
imp 7607 89
all 7608
imp 7609 89
+ 3538 142
= 17 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7610 7616
imp 7617 89
imp 7618 89
imp 7606 7619
imp 7620 89
imp 7621 89
imp 262 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 5771 1752
all 7631
all 7632
imp 7633 5790
imp 7634 89
imp 7635 89
imp 262 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 332
spec 2862 599 4319
spec 7645 5 7646
mp 7630 7647 4319
mp 328 7603 7648
subst 2003 5 0 4319 5457
mp 7602 7649 7650
intro 7651
mp 1854 7601 7652
spec 7402 127 7653
spec 7303 17 7654
spec 7220 142 7655
imp 7122 1848
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7661 4822
imp 7662 89
imp 7663 89
imp 3506 7664
imp 7665 89
imp 7666 89
imp 7106 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 2553 7672
imp 7673 7148
imp 7674 89
s 7123
+ 7676 1
= 7677 6972
imp 7678 89
all 7679
imp 7680 89
+ 6977 7123
= 17 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7681 7687
imp 7688 89
imp 7689 89
imp 6969 7690
imp 7691 89
imp 7692 89
imp 262 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
= 184 7408
imp 7702 89
all 7703
imp 7704 89
imp 7705 1752
all 7706
all 7707
s 2953
* 7709 5
s 7710
= 649 7711
imp 7712 89
all 7713
imp 7714 89
* 1 7711
+ 7716 142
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
imp 262 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
= 752 7711
imp 7737 89
all 7738
imp 7739 89
+ 7716 127
= 17 7741
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 7740 7746
imp 7747 89
imp 7748 89
imp 7708 7749
imp 7750 89
imp 7751 89
imp 262 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 119
imp 7736 7761
s 3449
= 184 7763
imp 7764 89
all 7765
imp 7766 89
imp 7767 1752
all 7768
all 7769
s 6962
* 7771 5
s 7772
= 649 7773
imp 7774 89
all 7775
imp 7776 89
* 1 7773
+ 7778 142
= 17 7779
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 7777 7784
imp 7785 89
imp 7786 89
imp 7770 7787
imp 7788 89
imp 7789 89
imp 262 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
= 752 7773
imp 7799 89
all 7800
imp 7801 89
+ 7778 127
= 17 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7802 7808
imp 7809 89
imp 7810 89
imp 7770 7811
imp 7812 89
imp 7813 89
imp 262 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 119
imp 7798 7823
all 7824
spec 1822 876 4319
spec 7825 1 7826
spec 7762 1184 7827
mp 6997 7828 4319
* 2953 127
s 7830
+ 7831 1
= 7832 7711
imp 7833 89
all 7834
imp 7835 89
+ 7716 7830
= 17 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7836 7842
imp 7843 89
imp 7844 89
imp 7708 7845
imp 7846 89
imp 7847 89
imp 262 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
all 7854
imp 7855 89
imp 7644 7856
spec 1968 599 4319
spec 7857 5 7858
mp 7630 7859 4319
mp 7701 7829 7860
subst 7675 1 1184 7861 4319
mp 7105 7656 7862
mp 7076 7863 4319
mp 7049 7864 4319
subst 5132 7003 148 7009 7865
intro 7866
mp 4770 4319 4319
intro 7868
intro 7869
mp 6998 4319 7870
intro 7871
dne 7872
mp 4770 7867 7873
intro 7874
mp 6997 4319 4319
intro 7876
intro 7877
mp 6998 4319 7878
intro 7879
dne 7880
mp 6997 7875 7881
intro 7882
mp 6999 7883 4319
mp 7002 4319 7884
intro 7885
gen 7886
mp 7001 4319 7887
intro 7888
dne 7889
intro 7890
mp 2946 4319 4319
intro 7892
intro 7893
mp 2948 4319 7894
intro 7895
dne 7896
mp 2946 7891 7897
intro 7898
mp 2898 4319 4319
intro 7900
intro 7901
mp 2948 4319 7902
intro 7903
dne 7904
mp 2898 7899 7905
intro 7906
mp 2949 7907 4319
mp 6961 4319 7908
intro 7909
gen 7910
mp 2951 4319 7911
intro 7912
dne 7913
intro 7914
intro 7915
intro 7916
gen 7917
gen 7918
gen 7919
gen 7920
gen 7921
mp 3053 6960 7922
intro 7923
imp 1782 332
all 7925
imp 2862 7926
all 7927
imp 1766 332
all 7929
ind 2862
spec 1767 1 4319
mp 1766 7932 4319
subst 5460 1 51 7933 5617
spec 323 0 4319
subst 332 51 1 7934 7935
intro 7936
gen 7937
mp 7930 7931 7938
= 184 1296
imp 7940 89
all 7941
imp 7942 89
imp 7943 1752
all 7944
all 7945
* 5423 5
s 7947
= 752 7948
imp 7949 89
all 7950
imp 7951 89
* 1 7948
+ 7953 127
= 17 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7952 7959
imp 7960 89
imp 7961 89
imp 7946 7962
imp 7963 89
imp 7964 89
imp 262 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
= 5 391
imp 7974 89
imp 2053 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7973 7980
spec 1806 5 4319
spec 7981 1 7982
mp 1782 7983 4319
subst 2003 5 1797 4319 5457
= 319 386
imp 7986 89
all 7987
imp 7988 89
= 319 648
imp 7990 89
all 7991
imp 7992 89
= 319 655
imp 7994 89
all 7995
imp 7996 89
imp 332 7997
imp 7993 7998
spec 339 183 4319
spec 7999 1 8000
spec 323 17 4319
mp 7989 8001 8002
imp 2053 332
spec 8004 1 4319
mp 1796 8005 4319
mp 332 8003 8006
subst 332 1797 5 7985 8007
intro 8008
mp 1798 4319 4319
intro 8010
intro 8011
mp 1800 4319 8012
intro 8013
dne 8014
mp 1798 8009 8015
intro 8016
mp 1796 4319 4319
intro 8018
intro 8019
mp 1800 4319 8020
intro 8021
dne 8022
mp 1796 8017 8023
intro 8024
mp 1801 8025 4319
mp 328 4319 8026
intro 8027
gen 8028
mp 1803 7984 8029
intro 8030
dne 8031
intro 8032
gen 8033
intro 8034
gen 8035
mp 7928 7939 8036
mp 2863 7924 8037
intro 8038
= 1 18
= 13 0
mp 2841 4319 4319
intro 8042
intro 8043
mp 2843 4319 8044
intro 8045
dne 8046
mp 2835 8047 4319
subst 2003 5 0 8048 5457
= 2 0
mp 2846 4319 4319
intro 8051
intro 8052
mp 2848 4319 8053
intro 8054
dne 8055
mp 2835 8056 4319
subst 5460 1 0 8057 5617
add0 0
law 8059
subst 8050 0 1 8058 8060
subst 8041 0 5 8049 8061
refl 8
law 8063
subst 8040 8 0 8062 8064
mp 2836 4319 4319
intro 8066
intro 8067
mp 2838 4319 8068
intro 8069
dne 8070
mp 2835 8071 4319
subst 3677 0 8 8065 8072
mp 2810 4319 8073
intro 8074
= 2698 0
imp 8076 1509
= 64 4612
imp 8078 89
imp 7167 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8076 89
imp 8085 4409
imp 3280 8086
imp 8087 89
imp 8084 8088
imp 8089 89
imp 8090 89
imp 8077 8091
imp 8092 89
imp 8093 89
imp 7151 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 4398 6837
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 6845
imp 8105 89
imp 8106 89
imp 6810 8107
imp 8108 89
imp 8109 89
imp 4368 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 4497 2759
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 2555 4409
imp 3280 8121
imp 8122 89
imp 8120 8123
imp 8124 89
imp 8125 89
imp 6791 8126
imp 8127 89
imp 8128 89
imp 4483 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
= 127 25
imp 8134 8135
imp 8115 8136
imp 8099 8137
= 4612 0
imp 8139 2554
= 64 3114
imp 8141 89
imp 5701 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 8139 89
imp 8148 3343
imp 3337 8149
imp 8150 89
imp 8147 8151
imp 8152 89
imp 8153 89
imp 8140 8154
imp 8155 89
imp 8156 89
imp 5687 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
= 606 0
imp 8163 1233
= 64 777
imp 8165 89
imp 3328 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8163 89
imp 8172 3343
imp 3337 8173
imp 8174 89
imp 8171 8175
imp 8176 89
imp 8177 89
imp 8164 8178
imp 8179 89
imp 8180 89
imp 3297 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 5475 6837
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 6818 3343
imp 3337 8192
imp 8193 89
imp 8191 8194
imp 8195 89
imp 8196 89
imp 6835 8197
imp 8198 89
imp 8199 89
imp 5461 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
= 142 8
imp 8205 8206
imp 8186 8207
imp 8162 8208
all 8209
= 3114 0
imp 8211 1350
= 64 4603
imp 8213 89
imp 7320 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8211 89
imp 8220 3573
imp 3567 8221
imp 8222 89
imp 8219 8223
imp 8224 89
imp 8225 89
imp 8212 8226
imp 8227 89
imp 8228 89
imp 7304 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
= 777 0
imp 8235 1233
= 64 810
imp 8237 89
imp 3649 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8235 89
imp 8244 3573
imp 3567 8245
imp 8246 89
imp 8243 8247
imp 8248 89
imp 8249 89
imp 8236 8250
imp 8251 89
imp 8252 89
imp 3635 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
imp 8163 1415
imp 5522 8166
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8172 3573
imp 3567 8265
imp 8266 89
imp 8264 8267
imp 8268 89
imp 8269 89
imp 8259 8270
imp 8271 89
imp 8272 89
imp 5505 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 2810
imp 8258 8279
imp 8234 8280
all 8281
all 8282
* 810 142
= 8284 0
imp 8285 1350
* 1249 282
= 64 8287
imp 8288 89
imp 3764 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8285 89
imp 8295 3779
imp 3773 8296
imp 8297 89
imp 8294 8298
imp 8299 89
imp 8300 89
imp 8286 8301
imp 8302 89
imp 8303 89
imp 3733 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
= 810 0
imp 8310 1233
= 64 1249
imp 8312 89
imp 3855 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8310 89
imp 8319 3779
imp 3773 8320
imp 8321 89
imp 8318 8322
imp 8323 89
imp 8324 89
imp 8311 8325
imp 8326 89
imp 8327 89
imp 3841 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 7480 2810
imp 8333 8334
imp 8309 8335
all 8336
all 8337
all 8338
imp 207 8339
imp 2555 8340
imp 2553 8341
imp 7569 2810
imp 7532 8343
imp 7510 8344
all 8345
all 8346
all 8347
imp 207 8348
imp 1854 8349
imp 3291 8350
all 8351
spec 2821 282 4319
spec 8352 142 8353
spec 8342 127 8354
mp 2833 8355 4319
mp 1553 8356 4319
mp 1387 8357 4319
spec 8283 17 8358
spec 8210 5 8359
spec 8138 1 8360
mp 2834 4319 4319
intro 8362
intro 8363
mp 2838 4319 8364
intro 8365
dne 8366
mp 2833 8367 4319
mp 2756 8361 8368
mp 2840 4319 4319
intro 8370
intro 8371
mp 2843 4319 8372
intro 8373
dne 8374
mp 2833 8375 4319
mp 2778 8369 8376
mp 2845 4319 4319
intro 8378
intro 8379
mp 2848 4319 8380
intro 8381
dne 8382
mp 2833 8383 4319
mp 2809 8377 8384
mp 2810 4319 8385
intro 8386
mp 2835 8075 8387
intro 8388
dne 8389
intro 8390
intro 8391
intro 8392
gen 8393
gen 8394
gen 8395
intro 8396
intro 8397
gen 8398
gen 8399
gen 8400
mp 2860 8039 8401
intro 8402
= 127 18
imp 4857 2759
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 8409 8123
imp 8410 89
imp 8411 89
imp 2757 8412
imp 8413 89
imp 8414 89
imp 4843 8415
imp 8416 89
imp 8417 89
all 8418
= 142 2654
imp 8211 1415
imp 5522 8214
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8426 8223
imp 8427 89
imp 8428 89
imp 8421 8429
imp 8430 89
imp 8431 89
imp 5505 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
+ 142 127
= 1 8438
imp 8437 8439
imp 4367 2655
imp 8076 2655
imp 2664 4384
all 8443
all 8444
imp 8445 2685
imp 8446 89
imp 8447 89
imp 262 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
= 2697 4612
imp 8457 89
imp 8456 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
= 4404 69
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
imp 8085 8468
imp 3280 8469
imp 8470 89
imp 8463 8471
imp 8472 89
imp 8473 89
imp 8442 8474
imp 8475 89
imp 8476 89
imp 8441 8477
imp 8478 89
= 8438 0
imp 3296 8480
imp 8139 8480
+ 1249 810
= 184 8483
imp 8484 89
all 8485
imp 8486 89
imp 8487 3314
all 8488
all 8489
+ 777 606
s 8491
* 8492 5
s 8493
= 752 8494
imp 8495 89
all 8496
imp 8497 89
* 1 8494
+ 8499 127
= 17 8500
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
imp 8498 8505
imp 8506 89
imp 8507 89
imp 8490 8508
imp 8509 89
imp 8510 89
imp 262 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8519 8142
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 8151
imp 8525 89
imp 8526 89
imp 8482 8527
imp 8528 89
imp 8529 89
imp 8481 8530
imp 8531 89
= 4603 0
imp 8533 1415
= 64 3105
imp 8535 89
imp 5573 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8533 89
imp 8542 3779
imp 3773 8543
imp 8544 89
imp 8541 8545
imp 8546 89
imp 8547 89
imp 8534 8548
imp 8549 89
imp 8550 89
imp 5555 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
+ 282 142
= 1 8557
imp 8556 8558
all 8559
imp 8532 8560
= 3105 0
imp 8562 1415
= 64 4779
imp 8564 89
imp 7550 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8562 89
imp 8571 3995
imp 3989 8572
imp 8573 89
imp 8570 8574
imp 8575 89
imp 8576 89
imp 8563 8577
imp 8578 89
imp 8579 89
imp 7536 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8585 2003
all 8586
imp 8434 8587
all 8588
imp 5573 1418
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 1234 3779
imp 3773 8595
imp 8596 89
imp 8594 8597
imp 8598 89
imp 8599 89
imp 1417 8600
imp 8601 89
imp 8602 89
imp 5555 8603
imp 8604 89
imp 4162 1415
imp 1011 4180
all 8607
all 8608
imp 8609 1046
imp 8610 89
imp 8611 89
imp 262 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 8620 1588
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 1553 4209
imp 4203 8626
imp 8627 89
imp 8625 8628
imp 8629 89
imp 8630 89
imp 1572 8631
imp 8632 89
imp 8633 89
imp 8606 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 2003
all 8640
imp 8605 8641
all 8642
all 8643
spec 2095 606 4319
spec 8644 2698 8645
spec 8589 2654 8646
spec 8561 59 8647
= 1379 606
imp 8649 89
imp 4398 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
= 4404 17
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
imp 6818 8660
imp 3280 8661
imp 8662 89
imp 8655 8663
imp 8664 89
imp 8665 89
imp 6810 8666
imp 8667 89
imp 8668 89
imp 4368 8669
imp 8670 89
imp 8163 1509
= 1058 777
imp 8673 89
imp 3421 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8172 6868
imp 3337 8680
imp 8681 89
imp 8679 8682
imp 8683 89
imp 8684 89
imp 8672 8685
imp 8686 89
imp 8687 89
imp 3407 8688
imp 8689 89
imp 5153 6837
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 8194
imp 8696 89
imp 8697 89
imp 6810 8698
imp 8699 89
imp 8700 89
imp 5139 8701
imp 8702 89
* 1 163
= 8704 3114
imp 8705 89
imp 8519 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
= 3338 163
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 8148 8716
imp 3337 8717
imp 8718 89
imp 8711 8719
imp 8720 89
imp 8721 89
imp 8482 8722
imp 8723 89
imp 8724 89
imp 8481 8725
imp 8726 89
imp 8703 8727
imp 8690 8728
imp 6818 8729
imp 8172 8730
imp 3499 8731
imp 8235 2554
= 1379 810
imp 8734 89
imp 3558 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
= 3568 17
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 8244 8745
imp 3567 8746
imp 8747 89
imp 8740 8748
imp 8749 89
imp 8750 89
imp 8733 8751
imp 8752 89
imp 8753 89
imp 3505 8754
imp 8755 89
imp 5232 8166
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 8267
imp 8762 89
imp 8763 89
imp 8672 8764
imp 8765 89
imp 8766 89
imp 5218 8767
imp 8768 89
= 8557 0
imp 3504 8770
imp 8211 8770
+ 1511 1249
= 184 8773
imp 8774 89
all 8775
imp 8776 89
imp 8777 3527
all 8778
all 8779
s 2660
* 8781 5
s 8782
= 752 8783
imp 8784 89
all 8785
imp 8786 89
* 1 8783
+ 8788 127
= 17 8789
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
imp 8787 8794
imp 8795 89
imp 8796 89
imp 8780 8797
imp 8798 89
imp 8799 89
imp 262 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
= 2697 4603
imp 8809 89
imp 8808 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
= 3568 69
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 8220 8820
imp 3567 8821
imp 8822 89
imp 8815 8823
imp 8824 89
imp 8825 89
imp 8772 8826
imp 8827 89
imp 8828 89
imp 8771 8829
imp 8830 89
imp 8769 8831
imp 8756 8832
imp 8172 8833
imp 8244 8834
imp 3727 8835
all 8836
imp 3732 5765
imp 8310 5765
imp 5771 3750
all 8840
all 8841
imp 8842 5790
imp 8843 89
imp 8844 89
imp 262 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
= 1379 1249
imp 8854 89
imp 8853 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
= 3774 17
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 8319 8865
imp 3773 8866
imp 8867 89
imp 8860 8868
imp 8869 89
imp 8870 89
imp 8839 8871
imp 8872 89
imp 8873 89
imp 8838 8874
imp 8875 89
imp 3855 8238
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8244 3779
imp 3773 8882
imp 8883 89
imp 8881 8884
imp 8885 89
imp 8886 89
imp 8236 8887
imp 8888 89
imp 8889 89
imp 3841 8890
imp 8891 89
+ 599 17
= 8893 0
imp 3732 8894
imp 8533 8894
+ 2563 777
= 184 8897
imp 8898 89
all 8899
imp 8900 89
imp 8901 3750
all 8902
all 8903
+ 1249 599
s 8905
* 8906 5
s 8907
= 752 8908
imp 8909 89
all 8910
imp 8911 89
* 1 8908
+ 8913 127
= 17 8914
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 8912 8919
imp 8920 89
imp 8921 89
imp 8904 8922
imp 8923 89
imp 8924 89
imp 262 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
= 2697 3105
imp 8934 89
imp 8933 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
= 3774 69
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 8542 8945
imp 3773 8946
imp 8947 89
imp 8940 8948
imp 8949 89
imp 8950 89
imp 8896 8951
imp 8952 89
imp 8953 89
imp 8895 8954
imp 8955 89
imp 8892 8956
imp 8876 8957
imp 8244 8958
imp 8319 8959
imp 3943 8960
all 8961
all 8962
= 1249 0
imp 8964 89
imp 8964 1350
= 1379 1511
imp 8967 89
imp 3980 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
= 3990 17
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 8965 8978
imp 3989 8979
imp 8980 89
imp 8973 8981
imp 8982 89
imp 8983 89
imp 8966 8984
imp 8985 89
imp 8986 89
imp 3949 8987
imp 8988 89
imp 4071 8313
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8319 3995
imp 3989 8995
imp 8996 89
imp 8994 8997
imp 8998 89
imp 8999 89
imp 8311 9000
imp 9001 89
imp 9002 89
imp 4057 9003
imp 9004 89
imp 3948 2655
imp 8562 2655
imp 2664 3966
all 9008
all 9009
imp 9010 2685
imp 9011 89
imp 9012 89
imp 262 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
= 2697 4779
imp 9022 89
imp 9021 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
= 3990 69
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
imp 8571 9033
imp 3989 9034
imp 9035 89
imp 9028 9036
imp 9037 89
imp 9038 89
imp 9007 9039
imp 9040 89
imp 9041 89
imp 9006 9042
imp 9043 89
imp 9005 9044
imp 8989 9045
imp 8319 9046
imp 8965 9047
imp 4157 9048
all 9049
all 9050
all 9051
= 59 3298
imp 9053 89
all 9054
imp 9055 89
= 1 3449
imp 1664 9057
imp 9056 9058
all 9059
imp 9060 89
imp 4203 9061
imp 9062 89
= 1511 0
imp 9064 89
imp 9064 1350
= 1379 2563
imp 9067 89
imp 4194 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
= 4204 17
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
imp 9065 9078
imp 4203 9079
imp 9080 89
imp 9073 9081
imp 9082 89
imp 9083 89
imp 9066 9084
imp 9085 89
imp 9086 89
imp 4163 9087
imp 9088 89
imp 4285 1588
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 8628
imp 9095 89
imp 9096 89
imp 1673 9097
imp 9098 89
imp 9099 89
imp 4271 9100
imp 9101 89
imp 4162 2655
= 5574 0
imp 9104 2655
imp 2664 4180
all 9106
all 9107
imp 9108 2685
imp 9109 89
imp 9110 89
imp 262 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
* 2563 282
= 2697 9120
imp 9121 89
imp 9119 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9104 89
= 4204 69
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 9128 9133
imp 4203 9134
imp 9135 89
imp 9127 9136
imp 9137 89
imp 9138 89
imp 9105 9139
imp 9140 89
imp 9141 89
imp 9103 9142
imp 9143 89
imp 9102 9144
imp 9089 9145
imp 1553 9146
imp 9065 9147
imp 9063 9148
all 9149
all 9150
all 9151
all 9152
= 247 3298
imp 9154 89
all 9155
imp 9156 89
= 59 3511
imp 9158 89
all 9159
imp 9160 89
= 1 3298
imp 1664 9162
imp 9161 9163
all 9164
imp 9165 89
imp 9157 9166
imp 9167 89
+ 3298 1
= 9169 51
imp 9170 89
all 9171
imp 9172 89
imp 9173 1350
v n19
* 5 9175
s 9176
+ 9177 1
= 9178 288
imp 9179 89
all 9180
imp 9181 89
+ 293 9176
= 142 9183
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 9182 9188
imp 9189 89
imp 281 9190
imp 1292 9191
all 9192
all 9193
imp 9194 1312
imp 9195 89
imp 9196 89
imp 262 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9205 2595
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
* 3298 1
= 9211 17
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 2555 9216
imp 9157 9217
imp 9218 89
imp 9210 9219
imp 9220 89
imp 9221 89
imp 2562 9222
imp 9223 89
imp 9224 89
imp 9174 9225
imp 9226 89
imp 9173 1233
imp 1180 9191
all 9229
all 9230
imp 9231 1367
imp 9232 89
imp 9233 89
imp 262 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 1588
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
= 9211 5
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 1553 9252
imp 9157 9253
imp 9254 89
imp 9247 9255
imp 9256 89
imp 9257 89
imp 1673 9258
imp 9259 89
imp 9260 89
imp 9228 9261
imp 9262 89
imp 9173 2655
imp 2664 9191
all 9265
all 9266
imp 9267 2685
imp 9268 89
imp 9269 89
imp 262 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 2700
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
= 9211 69
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
imp 2706 9288
imp 9157 9289
imp 9290 89
imp 9283 9291
imp 9292 89
imp 9293 89
imp 2659 9294
imp 9295 89
imp 9296 89
imp 9264 9297
imp 9298 89
imp 9263 9299
imp 9227 9300
imp 1553 9301
imp 2555 9302
imp 9168 9303
all 9304
all 9305
all 9306
all 9307
all 9308
spec 2733 606 4319
spec 9309 599 9310
spec 9153 282 9311
spec 9052 127 9312
spec 8963 17 9313
spec 8837 5 9314
spec 8732 1 9315
mp 3291 9316 4319
mp 6818 9317 4319
mp 2555 9318 4319
mp 8671 9319 4319
mp 8417 9320 4319
mp 8479 8648 9321
spec 8440 142 9322
mp 8162 9323 4319
mp 8420 4319 9324
intro 9325
gen 9326
mp 8419 4319 9327
intro 9328
dne 9329
mp 8404 4319 9330
intro 9331
gen 9332
mp 2777 4319 9333
intro 9334
dne 9335
intro 9336
intro 9337
intro 9338
gen 9339
gen 9340
gen 9341
intro 9342
intro 9343
intro 9344
gen 9345
gen 9346
gen 9347
mp 2822 8403 9348
intro 9349
imp 4367 8480
imp 8076 8480
imp 8487 4384
all 9353
all 9354
imp 9355 8508
imp 9356 89
imp 9357 89
imp 262 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
* 1 436
= 9367 4612
imp 9368 89
imp 9366 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
= 4404 436
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
imp 8085 9379
imp 3280 9380
imp 9381 89
imp 9374 9382
imp 9383 89
imp 9384 89
imp 9352 9385
imp 9386 89
imp 9387 89
imp 9351 9388
imp 9389 89
imp 4398 2595
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 2555 8660
imp 3280 9396
imp 9397 89
imp 9395 9398
imp 9399 89
imp 9400 89
imp 2562 9401
imp 9402 89
imp 9403 89
imp 4368 9404
imp 9405 89
imp 3296 8770
imp 8139 8770
imp 8777 3314
all 9409
all 9410
imp 9411 8797
imp 9412 89
imp 9413 89
imp 262 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
all 9420
imp 9421 89
* 1 2336
= 9423 3114
imp 9424 89
imp 9422 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
= 3338 2336
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 8148 9435
imp 3337 9436
imp 9437 89
imp 9430 9438
imp 9439 89
imp 9440 89
imp 9408 9441
imp 9442 89
imp 9443 89
imp 9407 9444
imp 9445 89
= 247 51
imp 9447 89
all 9448
imp 9449 89
spec 196 51 4319
= 3500 5
imp 9452 89
all 9453
imp 9454 89
= 247 5
imp 9456 89
all 9457
imp 9458 89
imp 9455 9459
imp 3567 9460
imp 123 9459
imp 2002 9462
all 9463
spec 140 246 4319
spec 9464 777 9465
spec 9461 51 9466
mp 3337 4319 4319
intro 9468
intro 9469
mp 3498 4319 9470
intro 9471
dne 9472
mp 3337 9467 9473
mp 3296 9474 4319
mp 9450 9451 9475
intro 9476
dne 9477
intro 9478
mp 9407 4319 9479
= 0 4612
= 319 3114
imp 9482 89
all 9483
imp 9484 89
spec 6534 4612 6535
= 319 606
imp 9487 89
all 9488
imp 9489 89
= 319 777
imp 9491 89
all 9492
imp 9493 89
= 319 810
imp 9495 89
all 9496
imp 9497 89
* 810 5
= 319 9499
imp 9500 89
all 9501
imp 9502 89
imp 332 9503
imp 9498 9504
spec 339 606 4319
spec 9505 599 9506
= 0 606
imp 9508 89
= 2 777
imp 9510 89
all 9511
imp 9512 89
spec 6594 606 6595
spec 112 606 4319
mp 9513 9514 9515
subst 206 0 606 4319 6600
mp 8163 4319 9517
intro 9518
mp 9509 9516 9519
mp 9494 9507 9520
= 0 599
imp 9522 89
= 2 606
imp 9524 89
all 9525
imp 9526 89
spec 6594 599 6595
spec 112 599 4319
mp 9527 9528 9529
subst 206 0 599 4319 6600
mp 5765 4319 9531
intro 9532
mp 9523 9530 9533
mp 9490 9521 9534
mp 9485 9486 9535
= 1 3114
refl 4612
law 9538
subst 9537 4612 0 4319 9539
mp 9481 9536 9540
intro 9541
mp 8139 9542 4319
intro 9543
dne 9544
intro 9545
mp 9408 4319 9546
s 2336
+ 9548 1
= 9549 8494
imp 9550 89
all 9551
imp 9552 89
+ 8499 2336
= 17 9554
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
imp 9553 9559
imp 9560 89
imp 9561 89
imp 9355 9562
imp 9563 89
imp 9564 89
imp 262 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
* 59 436
= 9574 4612
imp 9575 89
imp 9573 9576
imp 9577 89
spec 9428 59 4319
= 1140 8783
imp 9580 89
all 9581
imp 9582 89
+ 8788 1138
= 17 9584
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 9583 9589
imp 9590 89
imp 9591 89
imp 9411 9592
imp 9593 89
imp 9594 89
imp 262 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 3421 9603
imp 770 3527
all 9605
all 9606
imp 9607 864
imp 9608 89
imp 9609 89
imp 262 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
+ 2563 599
= 184 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 3527
all 9624
all 9625
* 599 127
s 9627
+ 9628 1
+ 1249 142
s 9630
* 9631 5
s 9632
= 9629 9633
imp 9634 89
all 9635
imp 9636 89
* 1 9633
+ 9638 9627
= 17 9639
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 9637 9644
imp 9645 89
imp 9646 89
imp 9626 9647
imp 9648 89
imp 9649 89
imp 262 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9618 9658
all 9659
= 649 2873
imp 9661 89
all 9662
imp 9663 89
+ 2878 142
= 17 9665
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
imp 9664 9670
imp 9671 89
imp 9672 89
imp 7156 9673
imp 9674 89
imp 9675 89
imp 262 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 770 3750
all 9685
all 9686
imp 9687 864
imp 9688 89
imp 9689 89
imp 262 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
+ 3449 599
= 184 9699
imp 9700 89
all 9701
imp 9702 89
imp 9703 3750
all 9704
all 9705
+ 1511 142
s 9707
* 9708 5
s 9709
= 1140 9710
imp 9711 89
all 9712
imp 9713 89
* 1 9710
+ 9715 1138
= 17 9716
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
imp 9714 9721
imp 9722 89
imp 9723 89
imp 9706 9724
imp 9725 89
imp 9726 89
imp 262 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
imp 9698 9735
all 9736
all 9737
imp 5701 9738
imp 770 3966
all 9740
all 9741
imp 9742 864
imp 9743 89
imp 9744 89
imp 262 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 1134 3966
all 9754
all 9755
imp 9756 1158
imp 9757 89
imp 9758 89
imp 262 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9753 9767
all 9768
all 9769
imp 9618 9770
all 9771
spec 1175 777 4319
spec 9772 282 9773
spec 9739 5 9774
mp 9684 9775 4319
spec 9660 142 9776
spec 9604 1 9777
mp 4398 9778 4319
mp 9573 4319 9779
* 69 2336
= 9781 1
* 5 127
* 9783 1379
* 2459 9783
= 9785 1
* 606 1379
* 777 9783
= 9788 4404
refl 9787
law 9790
subst 9789 1379 599 4319 9791
* 1 9783
= 9785 9793
refl 9784
law 9795
subst 9794 9783 606 4319 9796
subst 9786 9787 4612 9792 9797
* 5 2464
* 1 9799
= 1 9785
* 1 2464
* 5 9802
* 127 142
* 5 9804
* 17 9805
= 9806 1
* 64 2464
* 5 17
* 9809 1
* 5 70
= 9810 9811
spec 86 1 4319
spec 85 5 9813
spec 9812 2464 9814
* 59 2464
* 69 9804
* 1 9804
= 9817 9818
= 70 1379
spec 66 5 4319
spec 9820 1 9821
refl 9816
law 9823
subst 9819 59 64 9822 9824
= 1 9817
* 163 1
* 127 59
= 9827 9828
all 9829
spec 86 5 4319
spec 9830 1 9831
spec 84 2464 9832
subst 9826 9816 9803 9833 9824
subst 9807 9816 9808 9825 9834
subst 9807 9808 9800 9815 9835
* 127 1379
* 5 9837
* 142 9783
* 17 9839
= 9840 70
= 9839 1
* 5 2336
= 9843 59
refl 9367
law 9845
subst 9844 436 2464 4954 9846
* 1058 17
* 5 142
* 9849 1
* 5 1428
= 9850 9851
spec 85 127 9813
spec 9852 17 9853
* 341 17
* 2242 127
= 9856 1058
spec 4952 1 4953
refl 9855
law 9859
subst 9857 341 1058 9858 9860
= 1 9856
* 2242 1
* 142 59
= 9863 9864
* 2210 1
* 282 59
= 9866 9867
all 9868
spec 86 127 4319
spec 9869 1 9870
spec 9865 17 9871
subst 9862 9855 9837 9872 9860
subst 9842 9855 9848 9861 9873
subst 9842 9848 9367 9854 9874
subst 9842 9367 9802 9847 9875
refl 9838
law 9877
subst 9841 9837 9802 9876 9878
* 2459 1
* 17 1428
= 9880 9881
spec 9830 127 9831
spec 9882 1379 9883
subst 9786 9838 9803 9879 9884
subst 9786 9803 9800 9836 9885
subst 9801 9784 9800 9886 9796
* 64 436
* 9809 2336
= 9889 9810
refl 9888
law 9891
subst 9890 436 2464 4954 9892
= 9781 9423
refl 9574
law 9895
subst 9894 59 64 9822 9896
subst 9782 9888 9808 9893 9897
subst 9782 9808 9800 9815 9898
subst 9782 9800 9784 9887 9899
subst 9782 9784 4612 9798 9900
mp 9575 9780 9901
intro 9902
mp 9578 9579 9903
intro 9904
mp 9430 4319 9905
= 3338 142
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
= 3568 282
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
= 3568 2210
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
imp 3573 9921
imp 9916 9922
imp 3727 9923
imp 3779 8945
imp 8865 9925
imp 3943 9926
all 9927
spec 2537 777 4319
spec 9928 127 9929
spec 9924 17 9930
mp 3499 9931 4319
imp 8163 2554
= 4951 777
imp 9934 89
imp 5701 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 8172 9911
imp 3337 9941
imp 9942 89
imp 9940 9943
imp 9944 89
imp 9945 89
imp 9933 9946
imp 9947 89
imp 9948 89
imp 5687 9949
imp 9950 89
imp 8235 5765
imp 5801 8238
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 9957 8247
imp 9958 89
imp 9959 89
imp 9952 9960
imp 9961 89
imp 9962 89
imp 5766 9963
imp 9964 89
imp 9965 8246
imp 8310 1415
imp 5573 8313
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 9972 8322
imp 9973 89
imp 9974 89
imp 9967 9975
imp 9976 89
imp 9977 89
imp 5555 9978
imp 9979 89
imp 9980 8321
all 9981
imp 7550 1418
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 1234 3995
imp 3989 9988
imp 9989 89
imp 9987 9990
imp 9991 89
imp 9992 89
imp 1417 9993
imp 9994 89
imp 9995 89
imp 7536 9996
imp 9997 89
imp 9998 9989
all 9999
all 10000
spec 1454 777 4319
spec 10001 606 10002
spec 9982 282 10003
spec 9966 127 10004
mp 9951 10005 4319
mp 3337 10006 9473
mp 8172 10007 4319
mp 9911 9932 10008
imp 5765 1509
imp 3421 6812
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 6818 6868
imp 3337 10016
imp 10017 89
imp 10015 10018
imp 10019 89
imp 10020 89
imp 10010 10021
imp 10022 89
imp 10023 89
imp 3407 10024
imp 10025 89
imp 3558 8166
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 8267
imp 10032 89
imp 10033 89
imp 9933 10034
imp 10035 89
imp 10036 89
imp 3505 10037
imp 10038 89
imp 10039 8266
imp 8235 1415
imp 5573 8238
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 10046 8884
imp 10047 89
imp 10048 89
imp 10041 10049
imp 10050 89
imp 10051 89
imp 5555 10052
imp 10053 89
imp 10054 8883
all 10055
spec 10001 599 10002
spec 10056 142 10057
spec 10040 17 10058
mp 10026 10059 4319
mp 3337 10060 9473
mp 6818 10061 4319
mp 6868 10009 10062
intro 10063
intro 10064
mp 9437 9906 10065
intro 10066
mp 9440 9547 10067
intro 10068
mp 9443 9480 10069
intro 10070
intro 10071
mp 2594 4319 4319
intro 10073
intro 10074
mp 9391 4319 10075
intro 10076
dne 10077
mp 2594 10072 10078
intro 10079
mp 4398 4319 4319
intro 10081
intro 10082
mp 9391 4319 10083
intro 10084
dne 10085
mp 4398 10080 10086
intro 10087
mp 9392 10088 4319
mp 9446 4319 10089
intro 10090
gen 10091
mp 9394 4319 10092
intro 10093
dne 10094
intro 10095
mp 9397 4319 4319
intro 10097
intro 10098
mp 9399 4319 10099
intro 10100
dne 10101
mp 9397 10096 10102
intro 10103
mp 9395 4319 4319
intro 10105
intro 10106
mp 9399 4319 10107
intro 10108
dne 10109
mp 9395 10104 10110
intro 10111
mp 9400 4319 4319
intro 10113
intro 10114
mp 9402 4319 10115
intro 10116
dne 10117
mp 9400 10112 10118
intro 10119
mp 2562 4319 4319
intro 10121
intro 10122
mp 9402 4319 10123
intro 10124
dne 10125
mp 2562 10120 10126
intro 10127
mp 9403 4319 4319
intro 10129
intro 10130
mp 9405 4319 10131
intro 10132
dne 10133
mp 9403 10128 10134
intro 10135
mp 4368 4319 4319
intro 10137
intro 10138
mp 9405 4319 10139
intro 10140
dne 10141
mp 4368 10136 10142
intro 10143
mp 9406 10144 4319
intro 10145
mp 2596 4319 10075
intro 10147
dne 10148
mp 2594 10146 10149
intro 10150
mp 2593 4319 4319
intro 10152
intro 10153
mp 2596 4319 10154
intro 10155
dne 10156
mp 2593 10151 10157
intro 10158
mp 2597 10159 4319
mp 9390 4319 10160
intro 10161
gen 10162
mp 2599 4319 10163
intro 10164
dne 10165
intro 10166
mp 2608 4319 4319
intro 10168
intro 10169
mp 2610 4319 10170
intro 10171
dne 10172
mp 2608 10167 10173
intro 10174
mp 2600 4319 4319
intro 10176
intro 10177
mp 2610 4319 10178
intro 10179
dne 10180
mp 2600 10175 10181
intro 10182
mp 2611 4319 4319
intro 10184
intro 10185
mp 2613 4319 10186
intro 10187
dne 10188
mp 2611 10183 10189
intro 10190
mp 2613 4319 10123
intro 10192
dne 10193
mp 2562 10191 10194
intro 10195
mp 2614 4319 4319
intro 10197
intro 10198
mp 2616 4319 10199
intro 10200
dne 10201
mp 2614 10196 10202
intro 10203
mp 2561 4319 4319
intro 10205
intro 10206
mp 2616 4319 10207
intro 10208
dne 10209
mp 2561 10204 10210
intro 10211
mp 2617 10212 4319
intro 10213
intro 10214
intro 10215
intro 10216
intro 10217
gen 10218
gen 10219
gen 10220
gen 10221
gen 10222
gen 10223
gen 10224
mp 2734 9350 10225
intro 10226
imp 349 931
imp 931 349
imp 10229 89
imp 10228 10230
imp 584 2503
all 10232
imp 455 980
imp 371 10234
all 10235
= 59 161
imp 10237 89
all 10238
imp 10239 89
imp 10240 371
imp 371 10240
imp 10242 89
imp 10241 10243
imp 10244 89
imp 10236 10245
all 10246
spec 2529 5 4319
spec 10247 1 10248
spec 2527 17 10249
mp 1841 4319 4319
intro 10251
intro 10252
mp 1843 4319 10253
intro 10254
dne 10255
spec 1840 1 10256
mp 584 10257 4319
mp 1664 10258 4319
subst 584 1 127 10259 4319
mp 2268 4319 10260
intro 10261
dne 10262
intro 10263
intro 10264
gen 10265
mp 10233 10250 10266
mp 10228 4319 4319
intro 10268
intro 10269
mp 10231 10267 10270
intro 10271
dne 10272
mp 349 10273 4319
mp 931 4319 10274
intro 10275
intro 10276
intro 10277
intro 10278
gen 10279
gen 10280
gen 10281
mp 2538 10227 10282
intro 10283
imp 2468 371
imp 371 2468
imp 10286 89
imp 10285 10287
= 59 9804
imp 10289 89
all 10290
imp 10291 89
imp 10292 503
imp 503 10292
imp 10294 89
imp 10293 10295
imp 10296 89
imp 10236 10297
imp 10240 584
imp 584 10240
imp 10300 89
imp 10299 10301
imp 10302 89
imp 2505 10303
all 10304
spec 2517 5 4319
spec 10305 17 10306
spec 10298 1 10307
mp 2521 10308 4319
mp 10285 4319 4319
intro 10310
intro 10311
mp 10288 10309 10312
intro 10313
dne 10314
= 341 1058
spec 66 17 4319
spec 10316 5 10317
subst 927 69 9809 10318 4319
mp 2468 10315 10319
intro 10320
mp 2522 4319 10321
= 1 436
subst 10323 69 9809 10318 6526
= 70 163
imp 10325 89
all 10326
imp 10327 89
imp 6653 10328
spec 352 1 4319
spec 351 5 10330
spec 10329 17 10331
mp 371 10332 4319
subst 927 9809 69 10324 10333
intro 10334
mp 2523 10322 10335
intro 10336
intro 10337
gen 10338
gen 10339
gen 10340
mp 2530 10284 10341
intro 10342
* 17 51
spec 53 17 4319
= 59 163
imp 10346 89
all 10347
imp 10348 89
imp 503 2490
imp 371 10350
all 10351
imp 10352 89
imp 2486 10353
imp 10354 89
imp 10355 89
imp 97 10356
imp 10357 89
= 55 127
imp 10359 89
all 10360
imp 10361 89
imp 584 2490
imp 503 10363
all 10364
imp 10365 89
imp 10362 10366
imp 10367 89
imp 10368 89
imp 2486 10369
imp 10370 89
= 59 2336
imp 10372 89
all 10373
imp 10374 89
* 142 51
= 59 10376
imp 10377 89
all 10378
imp 10379 89
imp 10375 10380
imp 10240 10381
imp 10371 10382
= 55 142
imp 10384 89
all 10385
imp 10386 89
imp 455 2490
imp 584 10388
all 10389
imp 10390 89
imp 10387 10391
imp 10392 89
imp 10393 89
imp 10362 10394
imp 10395 89
= 59 10344
imp 10397 89
all 10398
imp 10399 89
imp 2463 10400
imp 2468 10401
imp 10396 10402
all 10403
imp 2444 584
imp 455 10405
all 10406
imp 10407 89
imp 2436 10408
imp 10409 89
imp 10410 89
imp 2440 10411
imp 10412 89
imp 2458 2468
imp 2463 10414
imp 10413 10415
all 10416
all 10417
spec 2475 1 4319
spec 2474 5 10419
spec 10418 51 10420
spec 10404 17 10421
spec 10383 1 10422
spec 2501 1 4319
spec 2500 5 10424
mp 2505 10425 4319
mp 10358 10423 10426
= 1379 70
spec 10347 17 4319
spec 10316 1 10317
subst 6622 70 1379 10430 6619
mp 10428 10429 10431
intro 10432
mp 10349 10427 10433
mp 2509 10434 4319
subst 927 10344 17 10345 10435
intro 10436
mp 2510 4319 10437
= 70 142
imp 10439 89
all 10440
imp 10441 89
= 70 2242
imp 10443 89
all 10444
imp 10445 89
imp 10442 10446
spec 351 17 10330
spec 10447 5 10448
mp 503 10449 4319
intro 10450
mp 2511 10438 10451
intro 10452
intro 10453
gen 10454
gen 10455
gen 10456
mp 2518 10343 10457
intro 10458
spec 97 5 4319
mp 2486 4319 10460
spec 97 1 4319
mp 97 4319 10462
spec 2478 1 4319
spec 2477 51 10464
spec 10232 1 4319
mp 503 10466 4319
mp 371 10467 4319
mp 980 10465 10468
intro 10469
intro 10470
gen 10471
mp 2493 10463 10472
intro 10473
mp 2496 10461 10474
intro 10475
intro 10476
gen 10477
gen 10478
mp 2502 10459 10479
intro 10480
spec 92 5 4319
subst 931 5 1 4319 10482
intro 10483
gen 10484
gen 10485
mp 2479 10481 10486
intro 10487
* 127 599
= 59 10489
imp 10490 89
all 10491
imp 10492 89
= 59 884
imp 10494 89
all 10495
imp 10496 89
* 142 606
= 59 10498
imp 10499 89
all 10500
imp 10501 89
* 142 599
= 59 10503
imp 10504 89
all 10505
imp 10506 89
imp 10507 371
imp 10502 10508
all 10509
imp 10510 89
imp 10497 10511
imp 10512 89
imp 10513 89
imp 10493 10514
imp 10515 89
imp 10516 89
all 10517
* 282 777
= 59 10519
imp 10520 89
all 10521
imp 10522 89
imp 10523 2162
all 10524
imp 10525 89
imp 371 10526
imp 10527 89
imp 10528 89
imp 10502 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
spec 2427 9849 4319
spec 10534 9783 10535
= 70 9804
imp 10537 89
all 10538
imp 10539 89
= 341 884
imp 10541 89
all 10542
imp 10543 89
= 341 10489
imp 10545 89
all 10546
imp 10547 89
mp 10513 4319 4319
intro 10549
intro 10550
mp 10515 4319 10551
intro 10552
dne 10553
mp 10510 4319 4319
intro 10555
intro 10556
mp 10512 10554 10557
intro 10558
dne 10559
spec 10509 17 10560
= 2454 2454
spec 10546 282 4319
refl 2454
law 10564
mp 10562 10563 10565
intro 10566
mp 10548 10561 10567
= 2459 2459
spec 10542 142 4319
refl 2459
law 10571
mp 10569 10570 10572
intro 10573
mp 10544 10568 10574
* 142 282
= 341 10576
imp 10577 89
all 10578
imp 10579 89
= 70 10576
imp 10581 89
all 10582
imp 10583 89
imp 931 1432
imp 2268 10585
imp 927 1287
imp 1391 10587
all 10588
spec 935 17 4319
spec 10589 5 10590
spec 10586 9804 10591
= 341 10503
imp 10593 89
all 10594
imp 10595 89
= 341 10498
imp 10597 89
all 10598
imp 10599 89
* 282 606
= 59 10601
imp 10602 89
all 10603
imp 10604 89
imp 10605 503
imp 10523 10606
= 70 10503
imp 10608 89
all 10609
imp 10610 89
all 10607
imp 10612 89
imp 10611 10613
= 70 10498
imp 10615 89
all 10616
imp 10617 89
imp 10614 89
imp 10619 89
imp 10618 10620
mp 10619 4319 4319
intro 10622
intro 10623
mp 10621 4319 10624
intro 10625
dne 10626
mp 10612 4319 4319
intro 10628
intro 10629
mp 10614 10627 10630
intro 10631
dne 10632
spec 10607 17 10633
mp 10600 10634 4319
mp 10596 10635 4319
mp 345 10592 10636
= 59 6256
imp 10638 89
all 10639
imp 10640 89
* 282 17
* 10642 1
= 10643 2210
imp 10644 89
all 10645
imp 10646 89
imp 927 10647
* 599 17
* 10649 1
* 599 5
= 10650 10651
imp 10652 89
all 10653
imp 10654 89
imp 927 10655
all 10656
spec 2431 127 4319
spec 10657 1 10658
spec 10648 142 10659
imp 2826 2444
imp 2546 10661
= 1283 599
imp 10663 89
all 10664
imp 10665 89
all 10662
imp 10667 89
imp 10666 10668
= 1283 606
imp 10670 89
all 10671
imp 10672 89
imp 10669 89
imp 10674 89
imp 10673 10675
mp 10674 4319 4319
intro 10677
intro 10678
mp 10676 4319 10679
intro 10680
dne 10681
mp 10667 4319 4319
intro 10683
intro 10684
mp 10669 10682 10685
intro 10686
dne 10687
spec 10662 1 10688
= 9863 10498
imp 10690 89
all 10691
imp 10692 89
imp 10647 927
imp 1553 10694
imp 10655 927
imp 2555 10696
all 10697
spec 1243 127 4319
spec 10698 1 10699
spec 10695 599 10700
mp 1387 10701 4319
= 1 2242
refl 341
law 10704
subst 10703 341 5 4319 10705
mp 10618 4319 4319
intro 10707
intro 10708
mp 10621 4319 10709
intro 10710
dne 10711
subst 10523 5 341 10706 10712
mp 10693 10702 10713
mp 2826 10689 10714
= 9863 10503
imp 10716 89
all 10717
imp 10718 89
spec 10695 282 10700
mp 1387 10720 4319
mp 10611 4319 4319
intro 10722
intro 10723
mp 10614 10627 10724
intro 10725
dne 10726
subst 10605 5 341 10706 10727
mp 10719 10721 10728
mp 2444 10715 10729
mp 455 10660 10730
subst 10641 341 5 4319 10731
mp 10584 10637 10732
mp 10580 4319 10733
intro 10734
gen 10735
mp 930 10575 10736
intro 10737
dne 10738
mp 10540 4319 10739
intro 10740
gen 10741
mp 10518 10536 10742
intro 10743
dne 10744
mp 2468 4319 10745
intro 10746
= 1 2464
= 1058 0
spec 49 17 4319
subst 10749 0 5 7650 10750
refl 9809
law 10752
subst 10748 9809 0 10751 10753
spec 102 1 4319
subst 927 0 9809 10754 10755
mp 2468 4319 10756
intro 10757
mp 1854 10747 10758
intro 10759
dne 10760
intro 10761
intro 10762
intro 10763
gen 10764
gen 10765
gen 10766
gen 10767
gen 10768
mp 2476 10488 10769
intro 10770
* 2336 1
= 10772 161
imp 10773 89
all 10774
imp 10775 89
spec 10774 1 4319
* 2336 5
= 10778 1
* 127 70
* 142 163
= 10781 1428
refl 10780
law 10783
subst 10782 70 5 4319 10784
= 1 10781
= 10781 1
subst 10782 70 1379 10430 10784
subst 10787 9837 9802 9876 10788
subst 10786 10780 9802 10789 10784
* 2464 1
* 9804 5
= 10792 1
* 17 1058
* 127 9849
= 10795 1
* 1379 127
* 9783 1
* 5 341
= 10798 10799
spec 85 17 9813
spec 10800 127 10801
* 70 127
* 163 142
= 10804 4951
refl 10803
law 10806
subst 10805 70 1379 10430 10807
= 1 10804
all 9865
spec 86 17 4319
spec 10810 1 10811
spec 9829 127 10812
subst 10809 10803 10794 10813 10807
subst 10796 10803 10797 10808 10814
subst 10796 10797 9802 10802 10815
* 17 341
* 127 2242
= 10818 341
refl 10817
law 10820
subst 10819 341 1058 9858 10821
* 9804 1
* 127 1428
= 10823 10824
spec 10810 127 10811
spec 10825 1 10826
subst 10793 10817 10794 10822 10827
subst 10793 10794 9802 10816 10828
= 10778 64
refl 1235
law 10831
subst 10830 436 2464 4954 10832
subst 10779 10791 9802 10829 10833
subst 10779 9802 10780 10790 10834
subst 10779 10780 163 10785 10835
mp 1236 10777 10836
intro 10837
mp 10776 4319 10838
intro 10839
gen 10840
mp 926 4319 10841
intro 10842
dne 10843
intro 10844
gen 10845
gen 10846
gen 10847
mp 2432 10771 10848
intro 10849
= 25 17
imp 10851 89
all 10852
imp 10853 89
imp 5459 89
all 10855
imp 10856 89
imp 455 2162
all 10858
imp 10859 89
imp 371 10860
imp 10861 89
imp 10862 89
imp 584 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 10857 10868
= 25 142
imp 10870 89
all 10871
imp 10872 89
imp 10873 2422
all 10874
spec 2425 5 4319
spec 10875 5 10876
spec 10869 1 10877
spec 107 5 4319
mp 10854 10878 10879
gen 10880
gen 10881
mp 2428 10850 10882
intro 10883
= 25 386
imp 10885 89
all 10886
imp 10887 89
imp 10888 2422
all 10889
all 10890
imp 2425 10891
all 10892
= 25 0
imp 10894 89
all 10895
imp 10896 89
imp 10897 2422
all 10898
all 10899
ind 2425
imp 503 2102
all 10902
imp 10903 89
imp 92 10904
imp 10905 89
imp 10906 89
imp 371 10907
imp 10908 89
spec 2420 1 4319
= 70 17
imp 10911 89
all 10912
imp 10913 89
imp 503 503
imp 371 10915
all 10916
imp 10917 89
imp 10914 10918
imp 10919 89
imp 10920 89
imp 927 10921
imp 10922 89
spec 2100 5 4319
mp 10897 10924 4319
subst 2003 5 0 10925 5457
spec 2110 1 4319
subst 10923 0 5 10926 10927
mp 10909 10910 10928
intro 10929
intro 10930
gen 10931
gen 10932
mp 10900 10901 10933
imp 1233 5460
= 2127 17
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
imp 510 10940
imp 10941 89
imp 580 10942
imp 10943 89
imp 10935 10944
imp 10945 89
imp 10946 89
all 10947
spec 2160 1 4319
spec 2159 5 10949
imp 2413 89
all 10951
imp 10952 89
imp 2294 89
all 10954
= 25 282
imp 10956 89
all 10957
imp 10958 89
imp 10959 2422
= 25 599
imp 10961 89
all 10962
imp 10963 89
imp 10964 2422
all 10965
spec 10966 1 4319
spec 10960 17 10967
= 7 648
imp 10969 89
all 10970
imp 10971 89
spec 355 1 4319
spec 354 127 10973
= 128 648
imp 10975 89
all 10976
imp 10977 89
spec 6478 386 6491
mp 10943 4319 4319
intro 10980
intro 10981
mp 10945 4319 10982
intro 10983
dne 10984
= 0 17
imp 10986 89
= 2 127
imp 10988 89
all 10989
imp 10990 89
spec 6594 17 6595
spec 112 17 4319
mp 10991 10992 10993
subst 206 0 17 4319 6600
mp 1233 4319 10995
intro 10996
mp 10987 10994 10997
mp 580 10985 10998
mp 510 4319 4319
intro 11000
intro 11001
mp 10941 10999 11002
intro 11003
dne 11004
mp 510 10979 11005
mp 10978 11006 4319
mp 10972 10974 11007
mp 451 10968 11008
imp 2444 2278
all 11010
imp 11011 89
imp 584 11012
imp 11013 89
imp 11014 89
imp 455 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
spec 11018 1 4319
= 17 127
imp 1509 11022
= 319 282
imp 11024 89
all 11025
imp 11026 89
+ 1283 127
= 11028 142
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
imp 2335 11033
imp 11034 89
imp 11027 11035
imp 11036 89
imp 11023 11037
imp 11038 89
imp 2444 371
imp 584 11040
all 11041
imp 11042 89
imp 455 11043
imp 11044 89
imp 11045 89
imp 503 11046
imp 11047 89
imp 11048 11017
imp 11039 11049
= 5 142
imp 2554 11051
= 319 599
imp 11053 89
all 11054
imp 11055 89
+ 1554 17
= 11057 282
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
imp 770 11062
imp 11063 89
imp 11056 11064
imp 11065 89
imp 11052 11066
imp 11067 89
imp 2826 371
imp 503 11069
all 11070
imp 11071 89
imp 2444 11072
imp 11073 89
imp 11074 89
imp 371 11075
imp 11076 89
imp 2826 11040
all 11078
imp 11079 89
imp 455 11080
imp 11081 89
imp 11082 89
imp 2444 11083
imp 11084 89
imp 11077 11085
imp 11068 11086
all 11087
imp 5765 2388
+ 2601 17
= 11090 127
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
imp 1011 11095
imp 11096 89
imp 9490 11097
imp 11098 89
imp 11089 11099
imp 11100 89
imp 2546 371
imp 503 11102
all 11103
imp 11104 89
imp 2826 11105
imp 11106 89
imp 11107 89
imp 371 11108
imp 11109 89
imp 2546 2171
all 11111
imp 11112 89
imp 503 11113
imp 11114 89
imp 11115 89
imp 2826 11116
imp 11117 89
imp 11110 11118
imp 11101 11119
all 11120
all 11121
spec 2418 127 4319
spec 11122 17 11123
spec 11088 5 11124
spec 11050 1 11125
mp 2405 11126 4319
mp 2294 11127 4319
mp 2413 11021 11128
intro 11129
mp 11020 4319 11130
intro 11131
gen 11132
mp 10955 11009 11133
intro 11134
dne 11135
mp 10953 4319 11136
intro 11137
gen 11138
mp 10948 10950 11139
intro 11140
dne 11141
mp 2422 4319 11142
intro 11143
subst 10923 0 5 7650 10927
mp 10909 10910 11145
intro 11146
mp 2422 4319 11147
intro 11148
mp 1854 11144 11149
intro 11150
dne 11151
intro 11152
gen 11153
gen 11154
intro 11155
gen 11156
mp 10893 10934 11157
mp 2426 10884 11158
intro 11159
imp 455 11040
all 11161
imp 11162 89
imp 455 11163
imp 11164 89
imp 11165 89
imp 584 11166
imp 11167 89
imp 11168 11017
imp 2444 2162
all 11170
imp 11171 89
imp 371 11172
imp 11173 89
imp 11174 89
imp 455 11175
imp 11176 89
imp 503 11040
all 11178
imp 11179 89
imp 455 11180
imp 11181 89
imp 11182 89
imp 371 11183
imp 11184 89
imp 11177 11185
all 11186
spec 2182 17 4319
spec 11187 127 11188
spec 11169 1 11189
+ 142 1283
= 2220 11191
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
+ 142 10651
+ 282 1554
= 11199 11200
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 11048 11168
imp 11207 11208
* 606 5
+ 282 11210
+ 127 2601
= 11211 11212
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 455 11069
all 11220
imp 11221 89
imp 2444 11222
imp 11223 89
imp 11224 89
imp 584 11225
imp 11226 89
imp 11227 11077
imp 11219 11228
all 11229
* 777 5
+ 142 11231
+ 127 4404
= 11232 11233
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 584 11102
all 11241
imp 11242 89
imp 2826 11243
imp 11244 89
imp 11245 89
imp 503 11246
imp 11247 89
imp 11248 11110
imp 11240 11249
all 11250
all 11251
spec 2299 127 4319
spec 11252 5 11253
spec 11230 17 11254
spec 11209 1 11255
imp 1509 1665
+ 1283 5
= 11258 142
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 2345 11263
imp 11264 89
imp 11027 11265
imp 11266 89
imp 11257 11267
imp 11268 89
+ 17 10651
= 11270 11200
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11269 11277
imp 1415 1838
= 2145 282
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
imp 466 11284
imp 11285 89
imp 328 11286
imp 11287 89
imp 11279 11288
imp 11289 89
+ 599 341
= 2198 11291
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
imp 11290 11298
all 11299
spec 2386 17 4319
spec 11300 127 11301
spec 11278 5 11302
mp 2405 11303 4319
mp 11198 11256 11304
mp 2294 11305 4319
mp 2286 11190 11306
intro 11307
intro 11308
gen 11309
gen 11310
gen 11311
gen 11312
mp 2419 11160 11313
intro 11314
imp 1233 206
= 6553 142
imp 11317 89
imp 2304 11318
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
imp 580 11323
imp 11324 89
imp 11316 11325
imp 11326 89
imp 11327 89
all 11328
= 2112 282
imp 11330 89
imp 510 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 328 11336
imp 11337 89
imp 2322 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
spec 2330 17 4319
spec 11343 5 11344
+ 282 1428
= 2243 11346
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
spec 11351 1 4319
+ 5 70
+ 127 6614
= 11355 11356
spec 2378 0 4319
= 2198 1
+ 163 17
= 11360 1
* 127 0
+ 142 11362
= 1 11363
= 11363 1
+ 127 0
add0 127
law 11367
= 11363 143
refl 11356
law 11370
subst 11369 6614 0 6616 11371
subst 11365 11366 127 11368 11372
subst 11364 11356 127 11373 11371
= 5 127
imp 1233 11375
+ 341 17
= 11377 142
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 827 11382
imp 11383 89
imp 580 11384
imp 11385 89
imp 11376 11386
imp 11387 89
= 162 282
imp 11389 89
imp 2345 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 447 11395
imp 11396 89
imp 1641 11397
imp 11398 89
imp 1350 1838
+ 1428 5
= 11401 282
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
imp 2304 11406
imp 11407 89
imp 447 11408
imp 11409 89
imp 11400 11410
imp 11411 89
imp 11412 11317
imp 11399 11413
= 7 599
imp 11415 89
all 11416
imp 11417 89
+ 10642 1
= 11419 599
imp 11420 89
imp 11418 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11027 11426
imp 11427 89
imp 1572 11428
imp 11429 89
imp 1509 2899
= 11258 599
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 2345 11436
imp 11437 89
imp 11027 11438
imp 11439 89
imp 11431 11440
imp 11441 89
imp 11442 2347
imp 11430 11443
all 11444
= 2305 606
imp 11446 89
imp 2304 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 580 11452
imp 11453 89
imp 1417 11454
imp 11455 89
imp 1233 2827
= 2127 606
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
imp 510 11462
imp 11463 89
imp 580 11464
imp 11465 89
imp 11457 11466
imp 11467 89
= 2112 599
imp 11468 11469
imp 11456 11470
all 11471
all 11472
spec 2374 127 4319
spec 11473 17 11474
spec 11445 1 11475
spec 11414 5 11476
mp 11327 11477 4319
mp 11388 11478 4319
subst 11361 127 11356 11374 11479
+ 1379 5
= 1 11360
= 11360 42
refl 2145
law 11484
subst 11483 70 1379 10430 11485
subst 11482 2145 11481 11486 11485
+ 5 1379
= 25 42
spec 15 5 4319
spec 11489 1379 11490
= 2198 25
refl 11355
law 11493
subst 11492 70 1379 10430 11494
subst 11359 11488 11481 11491 11495
subst 11359 11481 2145 11487 11496
subst 11359 2145 11356 11480 11497
mp 11357 11358 11498
intro 11499
mp 2380 11354 11500
intro 11501
mp 11353 4319 11502
intro 11503
gen 11504
mp 11329 11345 11505
intro 11506
dne 11507
intro 11508
gen 11509
gen 11510
gen 11511
mp 2387 11315 11512
intro 11513
+ 2336 1
= 11515 282
imp 11516 89
imp 2345 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 447 11522
imp 11523 89
imp 1351 11524
imp 11525 89
imp 11412 2309
imp 11526 11527
imp 447 11528
imp 11442 2350
imp 11430 11530
imp 11027 11531
all 11532
imp 11469 89
imp 510 11534
imp 11535 89
imp 11468 11536
imp 11456 11537
imp 580 11538
all 11539
all 11540
spec 2368 127 4319
spec 11541 17 11542
spec 11533 5 11543
spec 11529 1 11544
mp 580 11545 10998
mp 2316 11546 4319
mp 2138 11547 4319
mp 2113 4319 4319
intro 11549
intro 11550
mp 2115 11548 11551
intro 11552
dne 11553
mp 2113 4319 11554
intro 11555
= 532 1
mp 2126 4319 4319
intro 11558
intro 11559
mp 2137 4319 11560
intro 11561
dne 11562
mp 1233 11563 4319
spec 3 1 4319
= 532 13
= 436 1
* 0 5
spec 49 5 4319
= 436 1379
subst 11570 17 0 4319 6526
subst 11567 11568 0 11569 11571
refl 2112
law 11573
subst 11566 69 0 11572 11574
subst 11557 2 1 11565 11575
subst 11557 1 127 11564 11576
mp 2113 4319 11577
intro 11578
mp 1234 11556 11579
intro 11580
dne 11581
intro 11582
intro 11583
gen 11584
gen 11585
gen 11586
gen 11587
mp 2375 11514 11588
intro 11589
mp 2313 4319 4319
intro 11591
intro 11592
mp 2315 4319 11593
intro 11594
dne 11595
mp 580 11596 4319
= 532 142
imp 11598 89
imp 2393 11599
imp 11600 89
= 2394 282
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
imp 2393 11606
imp 11607 89
imp 2335 11603
imp 11609 89
+ 2657 1
= 11611 599
imp 11612 89
imp 11418 11613
imp 11614 89
imp 2388 89
imp 3677 11616
= 6506 282
imp 11618 89
imp 598 11619
imp 11620 89
= 752 599
imp 11622 89
all 11623
imp 11624 89
+ 2657 17
= 11626 599
imp 11627 89
imp 11625 11628
imp 11629 89
+ 2210 1
= 11631 599
imp 11632 89
imp 11418 11633
imp 11634 89
imp 6805 2352
imp 11636 89
imp 11635 11637
imp 11630 11638
= 649 606
imp 11640 89
all 11641
imp 11642 89
+ 2698 127
= 11644 606
imp 11645 89
imp 11643 11646
imp 11647 89
= 7 606
imp 11649 89
all 11650
imp 11651 89
+ 10651 1
= 11653 606
imp 11654 89
imp 11652 11655
imp 11656 89
= 282 5
imp 3677 89
imp 11658 11659
imp 11660 89
imp 11657 11661
imp 11648 11662
all 11663
= 752 777
imp 11665 89
all 11666
imp 11667 89
+ 4612 17
= 11669 777
imp 11670 89
imp 11668 11671
imp 11672 89
+ 11210 1
= 11674 777
imp 11675 89
imp 3894 11676
imp 11677 89
= 599 5
imp 11679 2352
imp 11680 89
imp 11678 11681
imp 11673 11682
all 11683
all 11684
= 752 810
imp 11686 89
all 11687
imp 11688 89
* 777 127
+ 11690 17
= 11691 810
imp 11692 89
imp 11689 11693
imp 11694 89
+ 11231 1
= 11696 810
imp 11697 89
imp 4107 11698
imp 11699 89
imp 11700 2354
imp 11695 11701
all 11702
all 11703
all 11704
= 2337 1249
imp 11706 89
imp 2335 11707
imp 11708 89
= 2346 1249
imp 11710 89
imp 2345 11711
imp 11712 89
imp 11713 2354
imp 11709 11714
all 11715
all 11716
all 11717
all 11718
spec 2361 282 4319
spec 11719 142 11720
spec 11705 127 11721
spec 11685 5 11722
spec 11664 1 11723
spec 11639 17 11724
mp 11621 11725 4319
mp 11610 11726 4319
mp 2388 4319 4319
intro 11728
intro 11729
mp 11617 11727 11730
intro 11731
dne 11732
subst 11615 5 17 11733 4319
intro 11734
mp 2335 4319 4319
mp 11602 11736 4319
intro 11737
mp 11610 11735 11738
mp 2341 4319 11739
intro 11740
gen 11741
mp 11604 4319 11742
intro 11743
dne 11744
intro 11745
mp 11605 4319 4319
intro 11747
intro 11748
mp 11607 4319 11749
intro 11750
dne 11751
mp 11605 11746 11752
intro 11753
mp 2393 4319 4319
intro 11755
intro 11756
mp 11607 4319 11757
intro 11758
dne 11759
mp 2393 11754 11760
intro 11761
imp 1350 11051
imp 447 11608
imp 11764 89
imp 11763 11765
mp 11764 4319 4319
intro 11767
intro 11768
mp 11766 4319 11769
intro 11770
dne 11771
mp 447 11772 4319
mp 11608 11762 11773
intro 11774
mp 2306 4319 4319
intro 11776
intro 11777
mp 2308 4319 11778
intro 11779
dne 11780
mp 2306 11775 11781
intro 11782
mp 2304 4319 4319
intro 11784
intro 11785
mp 2308 4319 11786
intro 11787
dne 11788
mp 2304 11783 11789
intro 11790
mp 2309 11791 4319
mp 11601 4319 11792
intro 11793
gen 11794
mp 2311 11597 11795
intro 11796
dne 11797
intro 11798
intro 11799
intro 11800
gen 11801
gen 11802
gen 11803
gen 11804
mp 2369 11590 11805
intro 11806
= 282 208
imp 11808 89
all 11809
spec 425 142 4319
= 649 5
imp 11812 89
all 11813
imp 11814 89
imp 11815 332
imp 7993 11816
imp 123 332
imp 328 11818
all 11819
spec 140 51 4319
spec 11820 183 11821
spec 11817 142 11822
imp 112 323
spec 190 0 4319
spec 11824 17 11825
mp 10991 11826 10993
mp 7989 11823 11827
intro 11736
intro 11829
mp 2340 4319 11830
intro 11831
dne 11832
mp 2335 11828 11833
mp 11027 11811 11834
= 142 17
imp 1610 89
imp 11836 11837
imp 11838 89
= 649 6
imp 11840 89
all 11841
imp 11842 89
* 208 142
+ 11844 127
= 11845 599
imp 11846 89
imp 11843 11847
imp 11848 89
* 208 17
+ 11850 5
= 11851 599
imp 11852 89
imp 188 11853
imp 11854 89
= 128 282
imp 11856 89
all 11857
imp 11858 89
= 1344 127
imp 11860 89
all 11861
imp 11862 89
= 1503 5
imp 11864 89
all 11865
imp 11866 89
= 8 599
imp 11868 89
all 11869
imp 11870 89
= 282 1
imp 11871 11872
imp 11867 11873
spec 229 142 4319
spec 11874 17 11875
= 752 183
imp 11877 89
all 11878
imp 11879 89
* 6 127
+ 11881 17
= 11882 606
+ 58 142
= 11884 606
imp 11885 451
imp 11883 11886
imp 11880 11887
= 649 386
imp 11889 89
all 11890
imp 11891 89
+ 1737 127
= 11893 777
+ 1797 282
= 11895 777
imp 11896 219
imp 11894 11897
imp 11892 11898
all 11899
= 5387 648
imp 11901 89
all 11902
imp 11903 89
* 386 5
+ 11905 142
= 11906 810
= 674 810
imp 11908 219
imp 11907 11909
imp 11904 11910
all 11911
all 11912
= 656 1249
= 659 1249
imp 11915 219
imp 11914 11916
imp 654 11917
all 11918
all 11919
all 11920
= 656 1511
= 659 1511
imp 11923 219
imp 11922 11924
imp 654 11925
all 11926
all 11927
all 11928
all 11929
spec 668 599 4319
spec 11930 1 11931
spec 11921 5 11932
spec 11913 127 11933
spec 11900 17 11934
spec 11888 142 11935
mp 188 11936 4319
mp 11852 11937 4319
mp 11846 11938 4319
mp 11863 11876 11939
= 5387 183
imp 11941 89
all 11942
imp 11943 89
* 6 282
+ 11945 142
= 11946 606
+ 58 17
= 11948 606
imp 11949 11871
imp 11947 11950
imp 11944 11951
= 3886 386
imp 11953 89
all 11954
imp 11955 89
+ 1737 282
= 11957 777
+ 1797 127
= 11959 777
imp 11960 219
imp 11958 11961
imp 11956 11962
all 11963
= 5406 648
imp 11965 89
all 11966
imp 11967 89
+ 11905 599
= 11969 810
imp 11970 11909
imp 11968 11971
all 11972
all 11973
spec 11921 127 11932
spec 11974 5 11975
spec 11964 142 11976
spec 11952 17 11977
mp 11843 11978 4319
mp 11846 11979 4319
mp 11852 11980 4319
mp 11859 11940 11981
mp 11836 4319 11982
+ 11844 5
= 11845 11984
+ 1 142
= 11986 42
imp 11987 11836
= 6325 13
imp 11989 11658
all 11990
spec 46 127 4319
spec 11991 5 11992
spec 11988 11844 11993
= 11946 1
= 606 1
= 11882 11948
refl 142
law 11998
subst 2899 142 17 11982 11999
refl 11851
law 12001
subst 11997 17 142 12000 12002
= 1 11882
subst 12004 11851 599 4319 12002
subst 11996 11851 11984 12003 12005
subst 11995 599 11984 12006 4319
mp 11985 11994 12007
mp 1610 11983 12008
intro 12009
intro 12010
mp 11852 4319 4319
intro 12012
intro 12013
mp 11854 4319 12014
intro 12015
dne 12016
mp 11852 12011 12017
intro 12018
mp 188 4319 4319
intro 12020
intro 12021
mp 11854 4319 12022
intro 12023
dne 12024
mp 188 12019 12025
intro 12026
+ 1058 17
= 12028 606
imp 12029 89
imp 6486 12030
imp 12031 89
subst 12032 282 208 4319 4319
mp 11855 12027 12033
intro 12034
mp 11846 4319 4319
intro 12036
intro 12037
mp 11848 4319 12038
intro 12039
dne 12040
mp 11846 12035 12041
intro 12042
mp 11843 4319 4319
intro 12044
intro 12045
mp 11848 4319 12046
intro 12047
dne 12048
mp 11843 12043 12049
intro 12050
= 5387 5
imp 12052 89
all 12053
imp 12054 89
* 1 282
+ 12056 142
= 12057 606
imp 12058 89
imp 12055 12059
imp 12060 89
subst 12061 282 208 4319 4319
mp 11849 12051 12062
mp 11839 4319 12063
intro 12064
gen 12065
mp 11810 11835 12066
intro 12067
dne 12068
intro 12069
intro 12070
gen 12071
gen 12072
gen 12073
gen 12074
gen 12075
gen 12076
mp 2362 11807 12077
intro 12078
= 2112 142
imp 12080 89
imp 510 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
all 12087
imp 12088 89
imp 332 12089
spec 2124 5 4319
spec 12090 1 12091
mp 332 12092 6604
imp 11329 89
imp 1350 206
imp 2350 89
all 12096
imp 12097 89
imp 447 12098
imp 12099 89
imp 12095 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
spec 12103 5 4319
imp 2309 11526
imp 2350 11430
all 12108
imp 11536 11456
all 12110
all 12111
spec 2320 127 4319
spec 12112 17 12113
spec 12109 5 12114
spec 12107 1 12115
mp 2116 12116 4319
mp 2316 12106 12117
intro 12118
mp 12105 4319 12119
intro 12120
gen 12121
mp 2118 4319 12122
intro 12123
dne 12124
mp 12094 4319 12125
intro 12126
gen 12127
mp 2121 12093 12128
intro 12129
dne 12130
mp 2329 4319 12131
intro 12132
imp 206 1468
* 5 0
+ 12135 1
= 12136 17
imp 12137 89
imp 466 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 332 12143
imp 12144 89
imp 12134 12145
imp 12146 89
spec 2327 0 4319
mp 12134 4319 6909
dne 6540
intro 12150
mp 12144 12149 12151
intro 12152
mp 12147 12148 12153
intro 12154
mp 2329 4319 12155
intro 12156
mp 207 12133 12157
intro 12158
dne 12159
gen 12160
gen 12161
mp 2331 12079 12162
intro 12163
spec 6534 17 6535
= 319 183
imp 12166 89
all 12167
imp 12168 89
imp 201 332
imp 12169 12170
spec 11820 208 11821
spec 12171 17 12172
spec 11824 1 11825
mp 112 12174 6597
mp 323 12173 12175
mp 2115 4319 11002
intro 12177
dne 12178
mp 510 12176 12179
mp 580 12165 12180
refl 17
law 12182
subst 1665 17 0 4319 12183
mp 10986 12181 12184
intro 12185
dne 12186
intro 12187
mp 1417 4319 12188
spec 2310 1 4319
mp 2116 12190 4319
intro 12191
intro 12192
mp 2313 12189 12193
intro 12194
intro 12195
gen 12196
gen 12197
gen 12198
gen 12199
mp 2321 12164 12200
intro 12201
+ 127 69
+ 0 70
= 12203 12204
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
spec 2208 1 4319
spec 2207 5 12212
+ 142 69
= 12214 12204
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
+ 142 70
= 12203 12222
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
+ 142 163
+ 282 341
= 12230 12231
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
+ 282 163
+ 17 341
= 12239 12240
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
= 12230 12240
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
imp 12247 12254
imp 12238 12255
+ 282 2242
= 12257 2253
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
= 12257 2244
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 2251 12271
imp 12264 12272
all 12273
spec 2240 1 4319
spec 2239 5 12275
spec 12274 17 12276
spec 12256 0 12277
+ 127 70
= 12214 12279
imp 12280 89
all 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
= 2198 12231
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
all 12291
imp 12292 89
imp 12247 12293
spec 2263 1 4319
spec 2262 17 12295
spec 12294 5 12296
= 70 282
imp 12298 89
all 12299
imp 12300 89
+ 282 10651
+ 17 1554
= 12302 12303
imp 12304 89
all 12305
imp 12306 89
imp 12307 89
all 12308
imp 12309 89
imp 12310 12247
imp 12301 12311
= 341 599
imp 12313 89
all 12314
imp 12315 89
+ 127 11210
+ 17 2601
= 12317 12318
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 2251
imp 12316 12326
all 12327
spec 2273 1 4319
spec 2272 127 12329
spec 12328 17 12330
spec 12312 5 12331
mp 2283 4319 4319
intro 12333
intro 12334
mp 2285 4319 12335
intro 12336
dne 12337
mp 584 4319 4319
intro 12339
intro 12340
mp 2282 12338 12341
intro 12342
dne 12343
mp 584 12332 12344
mp 2219 12345 4319
mp 12286 12297 12346
mp 12229 12278 12347
spec 2276 1 4319
spec 2275 17 12349
mp 503 4319 4319
intro 12351
intro 12352
mp 2285 4319 12353
intro 12354
dne 12355
mp 503 12350 12356
mp 12221 12348 12357
mp 12211 12213 12358
mp 371 4319 12359
mp 584 4319 12344
imp 2444 503
imp 455 12362
all 12363
imp 12364 89
imp 12301 12365
imp 12366 89
imp 12367 89
imp 10442 12368
mp 12367 4319 4319
intro 12370
intro 12371
mp 12369 4319 12372
intro 12373
dne 12374
mp 12364 4319 4319
intro 12376
intro 12377
mp 12366 12375 12378
intro 12379
dne 12380
spec 12363 1 12381
+ 282 69
= 12383 12204
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
spec 2207 127 12212
= 12383 12222
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
all 12396
imp 12397 89
+ 599 163
= 12399 12231
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
= 12399 12240
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12247 12413
imp 12406 12414
+ 606 2242
= 12416 2253
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
= 12416 2244
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 2251 12430
imp 12423 12431
all 12432
spec 2239 127 12275
spec 12433 17 12434
spec 12415 0 12435
+ 282 70
= 12214 12437
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
all 12442
imp 12443 89
spec 12294 127 12296
= 70 599
imp 12446 89
all 12447
imp 12448 89
= 11211 12318
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 12247
imp 12449 12457
= 341 606
imp 12459 89
all 12460
imp 12461 89
+ 127 11231
+ 17 4404
= 12463 12464
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
imp 12471 2251
imp 12462 12472
all 12473
spec 2272 142 12329
spec 12474 17 12475
spec 12458 127 12476
mp 455 12477 4319
+ 142 1554
= 12302 12479
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
+ 599 11210
= 12487 12318
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
+ 17 11210
+ 599 2601
= 12495 12496
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
imp 12494 12503
+ 17 11231
= 12505 11233
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 12471 12512
all 12513
spec 2263 142 4319
spec 12514 127 12515
spec 12504 17 12516
mp 12486 12517 4319
mp 11207 12478 12518
mp 12444 12445 12519
mp 12398 12436 12520
mp 503 12350 4319
mp 12221 12521 12522
mp 12390 12391 12523
mp 584 12382 12524
mp 455 12525 4319
intro 12526
intro 12527
gen 12528
mp 2288 12361 12529
intro 12530
mp 2291 12360 12531
intro 12532
intro 12533
intro 12534
gen 12535
gen 12536
gen 12537
gen 12538
mp 2300 12202 12539
intro 12540
+ 0 1428
= 2243 12542
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
+ 17 11362
= 12550 2199
imp 12551 89
all 12552
imp 12553 89
spec 12547 0 4319
+ 5 6614
= 12556 12204
spec 12552 1 4319
= 12550 1
+ 0 163
= 1 12560
= 12560 1
+ 0 1379
spec 3 1379 4319
= 12560 2
refl 12204
law 12566
subst 12565 70 1379 10430 12567
subst 12562 12563 1379 12564 12568
subst 12561 12204 1379 12569 12567
subst 6607 1379 12204 12570 10430
subst 2351 70 12204 12571 6623
+ 5 0
add0 5
law 12574
= 12550 25
refl 12556
law 12577
subst 12576 6614 0 6616 12578
subst 12559 12573 5 12575 12579
subst 12559 5 12204 12572 12580
mp 12557 12558 12581
intro 12582
mp 12554 12555 12583
intro 12584
mp 12549 4319 12585
intro 12586
gen 12587
mp 926 4319 12588
intro 12589
dne 12590
intro 12591
gen 12592
gen 12593
mp 2277 12541 12594
intro 12595
+ 127 1554
= 11199 12597
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
+ 142 2601
= 11211 12605
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
all 12610
imp 12611 89
+ 599 11231
+ 282 4404
= 12613 12614
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
* 606 436
+ 282 12622
= 12623 12605
imp 12624 89
all 12625
imp 12626 89
spec 12619 69 4319
* 599 69
+ 142 12629
* 599 70
+ 127 12631
= 12630 12632
spec 12625 70 4319
= 12623 1
* 10649 5
+ 142 12636
* 606 127
* 12638 17
+ 282 12639
= 12640 1
+ 282 10649
= 12642 1
= 11199 1
+ 127 10650
* 12638 5
+ 142 12646
= 12647 1
* 17 599
* 1 12649
+ 12650 127
* 606 163
+ 142 12652
= 1 12653
= 12653 1
+ 127 12650
= 143 11986
spec 15 127 4319
spec 12657 12650 12658
= 12653 143
= 12652 1
* 599 1379
* 606 9783
= 12663 1
* 1 10649
* 5 12638
= 12666 59
spec 6328 17 6329
refl 12665
law 12669
subst 12667 10649 12649 12668 12670
* 1 599
* 12672 17
* 845 1
* 5 2601
= 12674 12675
spec 85 599 9813
spec 12676 17 12677
* 1554 17
* 11210 127
= 12680 1058
spec 6328 1 6329
refl 12679
law 12683
subst 12681 1554 12672 12682 12684
= 1 12680
* 11210 1
* 606 59
= 12687 12688
* 11231 1
* 777 59
= 12690 12691
all 12692
spec 86 599 4319
spec 12693 1 12694
spec 12689 17 12695
subst 12686 12679 12662 12696 12684
subst 12664 12679 12673 12685 12697
subst 12664 12673 12665 12678 12698
subst 12664 12665 12650 12671 12699
= 12652 2601
refl 12631
law 12702
subst 12701 70 1379 10430 12703
subst 12661 12662 12650 12700 12704
refl 12632
law 12706
subst 12660 12631 12650 12705 12707
subst 12655 12656 12651 12659 12708
subst 12654 12632 12651 12709 12707
= 12647 143
= 12646 1
* 12649 1
* 127 606
* 12714 5
= 12715 1
* 17 12672
* 127 845
= 12718 1
* 1379 599
spec 10800 599 10801
* 70 599
* 163 606
= 12723 6327
refl 12722
law 12725
subst 12724 70 1379 10430 12726
= 1 12723
spec 9829 599 10812
subst 12728 12722 12717 12729 12726
subst 12719 12722 12720 12727 12730
subst 12719 12720 12650 12721 12731
* 17 1554
* 127 11210
= 12734 341
refl 12733
law 12736
subst 12735 1554 12672 12682 12737
* 12714 1
* 127 2601
= 12739 12740
spec 10810 599 10811
spec 12741 1 12742
subst 12716 12733 12717 12738 12743
subst 12716 12717 12650 12732 12744
= 12646 64
refl 10650
law 12747
subst 12746 10649 12649 12668 12748
subst 12712 12713 12650 12745 12749
refl 12645
law 12751
subst 12711 10650 12650 12750 12752
subst 12648 12656 12651 12659 12753
subst 12648 12651 12632 12710 12754
+ 142 64
= 11199 12756
= 1 12638
refl 10649
law 12759
subst 12758 10649 282 4319 12760
refl 2212
law 12762
subst 12757 282 10649 12761 12763
subst 12644 12645 12632 12755 12764
subst 12643 2212 12632 12765 4319
+ 282 1379
= 12640 12767
refl 12637
law 12769
subst 12768 10649 282 4319 12770
subst 12641 2211 12632 12766 12771
* 5 12649
+ 12773 142
= 1 12640
+ 142 12773
spec 6371 12773 6372
= 12640 1344
= 12639 1
* 12649 5
* 12714 17
= 12781 1
* 17 937
* 17 606
* 127 12784
= 12785 1
* 9809 599
= 10791 10817
spec 9830 17 9831
spec 12788 599 12789
* 69 599
* 436 606
= 12792 6327
refl 12791
law 12794
subst 12793 69 9809 10318 12795
= 1 12792
= 1235 10780
spec 10810 5 10811
spec 12798 599 12799
subst 12797 12791 12783 12800 12795
subst 12786 12791 12787 12796 12801
subst 12786 12787 12773 12790 12802
* 17 10651
* 606 17
* 127 12805
= 12806 341
spec 6328 5 6329
refl 12804
law 12809
subst 12807 10651 937 12808 12810
spec 12741 5 12742
subst 12782 12804 12783 12811 12812
subst 12782 12783 12773 12803 12813
= 12639 1379
refl 12636
law 12816
subst 12815 10649 12649 12668 12817
subst 12779 12780 12773 12814 12818
subst 12778 12636 12773 12819 12770
subst 12641 12776 12774 12777 12820
subst 12775 12637 12774 12821 12770
= 12623 1344
= 12622 1
* 599 9809
* 606 2464
= 12826 1
* 5 10649
* 17 12638
= 12829 70
refl 12828
law 12831
subst 12830 10649 12649 12668 12832
* 937 17
* 12784 1
* 17 2601
= 12835 12836
spec 9830 599 9831
spec 12837 17 12838
* 10651 17
* 12805 127
= 12841 1058
refl 12840
law 12843
subst 12842 10651 937 12808 12844
= 1 12841
* 12805 1
* 606 70
= 12847 12848
spec 12693 5 12694
spec 12849 17 12850
subst 12846 12840 12825 12851 12844
subst 12827 12840 12834 12845 12852
subst 12827 12834 12828 12839 12853
subst 12827 12828 12773 12833 12854
= 12622 2601
refl 12629
law 12857
subst 12856 69 9809 10318 12858
subst 12824 12825 12773 12855 12859
refl 12630
law 12861
subst 12823 12629 12773 12860 12862
subst 12635 12776 12774 12777 12863
subst 12635 12774 12637 12822 12864
subst 12635 12637 12632 12772 12865
mp 12633 12634 12866
intro 12867
mp 12627 12628 12868
intro 12869
mp 12621 4319 12870
intro 12871
gen 12872
mp 2215 4319 12873
intro 12874
dne 12875
mp 12612 4319 12876
intro 12877
gen 12878
mp 2218 4319 12879
intro 12880
dne 12881
mp 12604 4319 12882
intro 12883
gen 12884
mp 2267 4319 12885
intro 12886
dne 12887
intro 12888
intro 12889
gen 12890
gen 12891
gen 12892
gen 12893
mp 2274 12596 12894
intro 12895
spec 11205 1 4319
= 2244 2243
spec 11193 5 4319
+ 142 10642
= 1 12900
refl 2243
law 12902
subst 12901 2243 2244 4319 12903
mp 12898 12899 12904
intro 12905
mp 11195 12897 12906
intro 12907
mp 11207 4319 12908
intro 12909
gen 12910
mp 2247 4319 12911
intro 12912
dne 12913
mp 11198 4319 12914
intro 12915
gen 12916
mp 2250 4319 12917
intro 12918
dne 12919
intro 12920
gen 12921
gen 12922
gen 12923
mp 2264 12896 12924
intro 12925
= 12302 12597
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
= 12487 12605
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
+ 606 11231
= 12941 12614
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
+ 777 9499
+ 599 3338
= 12949 12950
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
* 777 148
+ 606 12958
= 12959 12614
imp 12960 89
all 12961
imp 12962 89
spec 12955 150 4319
* 606 150
+ 599 12965
* 606 25
+ 142 12967
= 12966 12968
spec 12961 25 4319
= 12959 1
+ 599 12638
+ 12972 11210
* 777 142
+ 606 12974
* 777 17
+ 12975 12976
= 12977 1
+ 282 12805
+ 12979 11210
+ 599 11690
+ 12981 12976
= 12982 1
+ 11211 12805
+ 599 12976
+ 12985 11690
= 12986 1
+ 12605 12805
+ 282 11231
+ 12989 11690
= 12990 1
+ 12784 142
+ 6327 12992
* 777 150
+ 282 12994
= 1 12995
= 12995 1
+ 6327 12784
+ 142 12998
* 127 777
+ 1012 13000
+ 282 13001
= 13002 1
+ 142 12784
+ 6327 13004
+ 282 13000
+ 1012 13006
+ 1012 1
= 13007 13008
spec 6371 12784 6372
refl 13005
law 13011
subst 13009 13004 12992 13010 13012
+ 282 13008
+ 1012 1344
= 13014 13015
spec 6274 6327 6275
spec 13016 12784 13017
subst 13003 13005 12993 13013 13018
= 12995 1344
= 12994 1
* 606 42
+ 5 127
* 777 13023
= 13024 1
+ 2601 12805
+ 11231 11690
= 13027 1
+ 6327 12805
+ 1012 11690
= 13030 13008
* 1 777
= 4404 13032
spec 66 606 4319
spec 13033 17 13034
refl 13029
law 13036
subst 13031 12805 12784 13035 13037
+ 1 11690
= 13027 13039
spec 13033 1 13034
refl 13026
law 13042
subst 13040 2601 6327 13041 13043
subst 13028 13029 12998 13038 13044
* 777 8
+ 11231 4404
= 13046 13047
* 810 8
+ 9499 3338
= 13049 13050
all 13051
spec 74 606 4319
spec 13052 1 13053
spec 13048 17 13054
subst 13025 13026 12998 13045 13055
= 12994 4404
+ 1 127
= 128 13058
spec 15 17 4319
spec 13059 1 13060
refl 12967
law 13062
subst 13057 25 42 13061 13063
subst 13021 13022 12998 13056 13064
refl 12968
law 13066
subst 13020 12967 12998 13065 13067
subst 12997 12999 12993 13019 13068
subst 12996 12968 12993 13069 13067
+ 6327 142
+ 13071 12784
+ 1012 282
+ 13073 13000
= 13074 1
+ 13073 1
= 13076 13015
* 17 810
+ 13078 5
+ 13079 1
+ 13078 8
= 13080 13081
all 13082
spec 23 6327 4319
spec 13083 142 13084
spec 13077 12784 13085
subst 13075 13005 12993 13013 13086
+ 13071 12805
+ 13073 11690
= 13089 13076
refl 13088
law 13091
subst 13090 12805 12784 13035 13092
= 12990 13039
= 12989 1
+ 142 6327
spec 6371 6327 6372
= 12989 1344
refl 12605
law 13099
subst 13098 2601 6327 13041 13100
subst 13095 13096 13071 13097 13101
refl 12988
law 13103
subst 13094 12605 13071 13102 13104
subst 12991 13088 13072 13093 13105
subst 12991 13072 12993 13087 13106
subst 12991 12993 12968 13070 13107
= 12986 13039
refl 12984
law 13110
subst 13109 11211 12605 4319 13111
subst 12987 12988 12968 13108 13112
+ 12784 282
+ 845 13114
= 1 12986
+ 845 282
+ 13117 12784
* 17 777
+ 13119 599
+ 13120 13000
= 13121 1
+ 282 12784
+ 845 13123
+ 599 13000
+ 13119 13125
+ 13119 1
= 13126 13127
+ 1 599
= 1503 13129
spec 15 282 4319
spec 13130 12784 13131
refl 13124
law 13133
subst 13128 13123 13114 13132 13134
+ 13120 1
+ 13119 1503
= 13136 13137
* 127 810
+ 13139 5
+ 13140 1
+ 13139 8
= 13141 13142
all 13143
spec 23 845 4319
spec 13144 282 13145
spec 13138 12784 13146
subst 13122 13124 13115 13135 13147
+ 13117 12805
+ 13120 11690
= 13150 13136
refl 13149
law 13152
subst 13151 12805 12784 13035 13153
= 12985 1
+ 282 845
spec 13130 845 13131
= 12985 1503
spec 13033 5 13034
refl 11211
law 13160
subst 13158 11210 845 13159 13161
subst 13155 13156 13117 13157 13162
subst 13109 11211 13117 13163 13111
subst 12987 13149 13118 13154 13164
subst 12987 13118 13115 13148 13165
subst 13116 12984 13115 13166 13111
+ 13114 845
+ 13000 599
+ 13169 13119
= 13170 1
+ 12784 13117
+ 13000 13127
+ 13000 1
+ 13119 13174
= 13173 13175
* 142 810
+ 13177 8
+ 13177 1
+ 5 13179
= 13178 13180
all 13181
spec 34 12784 4319
spec 13182 845 13183
spec 13176 282 13184
+ 12784 13156
+ 599 13119
+ 13000 13187
= 13188 13174
refl 13186
law 13190
subst 13189 13156 13117 13157 13191
+ 13169 1
+ 13000 1503
= 13193 13194
+ 13177 5
+ 13196 1
= 13197 13178
all 13198
spec 23 12784 4319
spec 13199 282 13200
spec 13195 845 13201
subst 13171 13186 13172 13192 13202
subst 13171 13172 13115 13185 13203
+ 13114 11210
+ 13169 12976
= 13206 13193
refl 13205
law 13208
subst 13207 11210 845 13159 13209
+ 1 12976
= 12982 13211
= 12981 1
= 12981 1503
refl 12979
law 13215
subst 13214 12805 12784 13035 13216
subst 13213 13123 13114 13132 13217
refl 12980
law 13219
subst 13212 12979 13114 13218 13220
subst 12983 13205 13168 13210 13221
subst 12983 13168 13115 13204 13222
subst 12983 13115 12984 13167 13223
subst 12983 12984 12968 13113 13224
= 12977 13211
refl 12973
law 13227
subst 13226 12972 12979 4319 13228
subst 12978 12980 12968 13225 13229
+ 12714 599
+ 845 13231
= 1 12977
+ 13231 845
* 142 777
+ 13235 606
+ 13236 13119
= 13237 1
+ 845 599
+ 12714 13239
+ 13235 13127
+ 13235 1
+ 13119 13242
= 13241 13243
* 282 810
+ 13245 8
+ 13245 1
+ 5 13247
= 13246 13248
all 13249
spec 34 12714 4319
spec 13250 845 13251
spec 13244 599 13252
+ 599 845
+ 12714 13254
+ 606 13119
+ 13235 13256
= 13257 13242
+ 1 606
= 2556 13259
spec 15 599 4319
spec 13260 845 13261
refl 13255
law 13263
subst 13258 13254 13239 13262 13264
+ 13236 1
+ 13235 2556
= 13266 13267
+ 13245 5
+ 13269 1
= 13270 13246
all 13271
spec 23 12714 4319
spec 13272 599 13273
spec 13268 845 13274
subst 13238 13255 13240 13265 13275
subst 13238 13240 13232 13253 13276
+ 13231 11210
+ 13236 12976
= 13279 13266
refl 13278
law 13281
subst 13280 11210 845 13159 13282
= 12975 1
+ 599 12714
spec 13260 12714 13261
= 12975 2556
spec 13033 127 13034
refl 12972
law 13289
subst 13287 12638 12714 13288 13290
subst 13284 13285 13231 13286 13291
subst 13226 12972 13231 13292 13228
subst 12978 13278 13234 13283 13293
subst 12978 13234 13232 13277 13294
subst 13233 12973 13232 13295 13228
+ 845 12714
+ 599 13297
+ 13119 13235
+ 606 13299
= 13300 1
+ 845 13285
+ 606 13235
+ 13119 13303
= 13304 13127
refl 13302
law 13306
subst 13305 13285 13231 13286 13307
+ 606 13127
+ 13119 2556
= 13309 13310
+ 777 8
+ 5 4363
= 13312 13313
all 13314
spec 34 599 4319
spec 13315 845 13316
spec 13311 12714 13317
subst 13301 13302 13232 13308 13318
= 12959 2556
= 12958 1
* 606 13023
* 777 7003
= 13323 1
+ 11210 12638
+ 12976 12974
= 13326 1
+ 845 12638
+ 13119 12974
= 13329 13127
refl 13328
law 13331
subst 13330 12638 12714 13288 13332
+ 1 12974
= 13326 13334
refl 13325
law 13336
subst 13335 11210 845 13159 13337
subst 13327 13328 13297 13333 13338
* 777 25
+ 12976 4404
= 13340 13341
spec 13052 5 13053
spec 13342 127 13343
subst 13324 13325 13297 13339 13344
= 12958 4404
spec 12657 5 12658
refl 12965
law 13348
subst 13346 150 13023 13347 13349
subst 13321 13322 13297 13345 13350
refl 12966
law 13352
subst 13320 12965 13297 13351 13353
subst 12971 13298 13232 13319 13354
subst 12971 13232 12973 13296 13355
subst 12971 12973 12968 13230 13356
mp 12969 12970 13357
intro 13358
mp 12963 12964 13359
intro 13360
mp 12957 4319 13361
intro 13362
gen 13363
mp 12608 4319 13364
intro 13365
dne 13366
mp 12948 4319 13367
intro 13368
gen 13369
mp 12611 4319 13370
intro 13371
dne 13372
mp 12940 4319 13373
intro 13374
gen 13375
mp 2215 4319 13376
intro 13377
dne 13378
mp 12933 4319 13379
intro 13380
gen 13381
mp 2218 4319 13382
intro 13383
dne 13384
intro 13385
intro 13386
gen 13387
gen 13388
gen 13389
gen 13390
mp 2241 12926 13391
intro 13392
+ 127 161
= 1428 13394
imp 13395 89
all 13396
imp 13397 89
= 1428 161
imp 13399 89
all 13400
imp 13401 89
+ 142 5
= 1283 13403
imp 13404 89
all 13405
imp 13406 89
= 1283 142
imp 13408 89
all 13409
imp 13410 89
imp 13407 13411
imp 1287 13412
= 1554 18
imp 13414 89
all 13415
imp 13416 89
= 1554 17
imp 13418 89
all 13419
imp 13420 89
imp 13417 13421
imp 1597 13422
all 13423
spec 2196 127 4319
spec 13424 17 13425
spec 13413 163 13426
= 163 163
spec 13400 5 4319
refl 163
law 13430
mp 13428 13429 13431
intro 13432
mp 13402 13427 13433
= 341 2198
spec 13396 1 4319
= 2242 1
= 1 13394
refl 2198
law 13439
subst 13438 2198 2199 4319 13440
+ 0 2242
= 1 13442
= 13442 1
+ 0 1058
spec 3 1058 4319
= 13442 2
refl 2199
law 13448
subst 13447 341 1058 9858 13449
subst 13444 13445 1058 13446 13450
subst 13443 2199 1058 13451 13449
subst 13437 1058 2199 13452 9858
subst 13437 2199 2198 13441 13453
mp 13435 13436 13454
intro 13455
mp 13398 13434 13456
mp 2268 4319 13457
intro 13458
gen 13459
mp 2202 4319 13460
intro 13461
dne 13462
mp 345 4319 13463
intro 13464
gen 13465
mp 2205 4319 13466
intro 13467
dne 13468
intro 13469
gen 13470
gen 13471
mp 2209 13393 13472
intro 13473
+ 5 17
= 341 13475
imp 13476 89
all 13477
imp 13478 89
= 1428 17
imp 13480 89
all 13481
imp 13482 89
= 1428 18
imp 13484 89
all 13485
imp 13486 89
imp 13487 1432
imp 13483 13488
spec 6519 1 6520
spec 13489 5 13490
mp 931 13491 4319
spec 11489 1 11490
subst 1432 8 13 13493 4319
mp 13479 13492 13494
intro 13495
intro 13496
gen 13497
gen 13498
gen 13499
mp 2197 13474 13500
intro 13501
= 1428 2654
imp 13503 89
all 13504
= 1283 127
imp 13506 89
all 13507
imp 13508 89
+ 8438 1
= 13510 142
imp 13511 89
all 13512
imp 13513 89
spec 102 142 4319
subst 1597 0 17 12184 13515
intro 13516
= 128 0
imp 13518 89
all 13519
imp 13520 89
spec 2100 17 4319
+ 127 142
+ 13523 1
+ 0 142
= 13524 13525
imp 13526 89
all 13527
imp 13528 89
+ 13403 1
+ 0 5
= 13530 13531
imp 13532 89
all 13533
imp 13534 89
= 143 0
imp 13536 89
all 13537
imp 13538 89
imp 13535 13539
+ 562 1
= 13541 18
imp 13542 89
all 13543
imp 13544 89
imp 13545 6575
all 13546
spec 181 17 4319
spec 13547 0 13548
spec 13540 127 13549
= 13510 13525
imp 13551 89
all 13552
imp 13553 89
= 13524 8438
imp 13555 89
all 13556
imp 13557 89
+ 142 282
+ 13559 1
= 13560 8557
imp 13561 89
all 13562
imp 13563 89
+ 8557 1
= 13565 5
imp 13566 89
all 13567
imp 13568 89
= 13560 5
imp 13570 89
all 13571
imp 13572 89
imp 13569 13573
imp 13564 13574
+ 0 127
+ 282 599
+ 13577 1
= 13578 17
imp 13579 89
all 13580
imp 13581 89
= 13578 5
imp 13583 89
all 13584
imp 13585 89
imp 123 13586
imp 13582 13587
all 13588
+ 17 127
spec 140 13590 4319
spec 13589 2654 13591
spec 13575 13576 13592
= 13590 2654
= 13523 1
imp 13595 13573
spec 125 13590 4319
spec 13596 2654 13597
spec 12657 17 12658
refl 2654
law 13600
subst 8439 2654 13590 13599 13601
mp 13594 13598 13602
mp 13558 13593 13603
= 143 13525
imp 13605 89
all 13606
imp 13607 89
= 13565 282
imp 13609 89
all 13610
imp 13611 89
imp 6579 13569
imp 13612 13613
+ 599 282
+ 13615 1
= 13616 17
imp 13617 89
all 13618
imp 13619 89
= 13616 5
imp 13621 89
all 13622
imp 13623 89
imp 123 13624
imp 13620 13625
all 13626
spec 140 2654 4319
spec 13627 127 13628
spec 13614 13576 13629
mp 13514 13630 4319
= 127 13576
imp 5132 6579
spec 125 127 4319
spec 13633 13576 13634
= 1 13525
spec 3 127 4319
refl 13576
law 13638
subst 13636 13576 127 13637 13639
mp 13632 13635 13640
mp 13608 13631 13641
mp 13554 13604 13642
mp 13529 13550 13643
mp 13521 13522 13644
mp 1233 13517 13645
intro 13646
= 11631 142
imp 13648 89
all 13649
imp 13650 89
= 13510 2210
imp 13652 89
all 13653
imp 13654 89
= 13565 10649
imp 13656 89
all 13657
imp 13658 89
+ 10649 1
= 13660 5
imp 13661 89
all 13662
imp 13663 89
imp 13664 13569
imp 13659 13665
spec 13627 1428 13628
spec 13666 127 13667
= 2654 1428
= 8438 1
imp 13670 13569
spec 125 2654 4319
spec 13671 1428 13672
= 1 2210
refl 1428
law 13675
subst 13674 1428 2654 4319 13676
mp 13669 13673 13677
mp 13655 13668 13678
= 11419 142
imp 13680 89
all 13681
imp 13682 89
= 11631 10642
imp 13684 89
all 13685
imp 13686 89
= 13660 9627
imp 13688 89
all 13689
imp 13690 89
+ 9627 1
= 13692 5
imp 13693 89
all 13694
imp 13695 89
imp 13696 13664
imp 13691 13697
+ 12638 1
= 13699 17
imp 13700 89
all 13701
imp 13702 89
= 13699 5
imp 13704 89
all 13705
imp 13706 89
imp 123 13707
imp 13703 13708
all 13709
spec 140 1428 4319
spec 13710 2242 13711
spec 13698 127 13712
= 1344 282
imp 13714 89
all 13715
imp 13716 89
= 1503 599
imp 13718 89
all 13719
imp 13720 89
= 13660 10651
imp 13722 89
all 13723
imp 13724 89
imp 123 13725
imp 13721 13726
= 2556 606
imp 13728 89
all 13729
imp 13730 89
+ 12805 1
= 13732 11210
imp 13733 89
all 13734
imp 13735 89
imp 123 13736
imp 13731 13737
all 13738
= 4363 127
imp 13740 89
all 13741
imp 13742 89
+ 12976 1
= 13744 163
imp 13745 89
all 13746
imp 13747 89
imp 123 13748
imp 13743 13749
all 13750
all 13751
spec 172 142 4319
spec 13752 142 13753
spec 13739 1 13754
spec 13727 5 13755
spec 107 142 4319
mp 13717 13756 13757
imp 375 367
spec 221 5 4319
spec 13759 1 13760
mp 215 13761 4319
mp 219 13758 13762
mp 13687 13713 13763
= 2242 127
= 10642 1
imp 13766 13696
spec 125 2242 4319
spec 13767 127 13768
mp 13765 13769 4319
mp 13683 13764 13770
mp 13651 13679 13771
mp 13514 13647 13772
mp 13509 4319 13773
intro 13774
= 1554 142
imp 13776 89
all 13777
imp 13778 89
spec 13777 1 4319
= 11191 8438
+ 1 10651
= 13782 11986
= 10651 142
imp 13783 13784
+ 1 12805
= 13786 13
= 12805 5
imp 13787 13788
all 13789
spec 46 1283 4319
spec 13790 127 13791
spec 13785 142 13792
= 12302 1
+ 10642 1283
+ 9627 10651
= 13796 1
* 282 25
* 599 150
= 13799 1
= 13799 1554
refl 13798
law 13802
subst 13801 25 5 4319 13803
subst 13800 2210 8438 4319 13804
= 1 13799
* 599 128
+ 9627 1554
= 13807 13808
* 606 8
+ 11210 2601
= 13810 13811
all 13812
spec 74 282 4319
spec 13813 17 13814
spec 13809 1 13815
subst 13806 13798 13795 13816 13803
subst 13797 13798 8438 13805 13817
= 12302 13782
= 1 9627
refl 10642
law 13821
subst 13820 10642 142 4319 13822
refl 11191
law 13824
subst 13819 142 10642 13823 13825
subst 13794 13795 8438 13818 13826
mp 13781 13793 13827
mp 13506 13780 13828
intro 13829
mp 13779 4319 13830
intro 13831
gen 13832
mp 122 4319 13833
intro 13834
dne 13835
mp 13509 4319 13836
intro 13837
mp 215 13775 13838
intro 13839
dne 13840
mp 13509 4319 13841
intro 13842
gen 13843
mp 13505 4319 13844
intro 13845
dne 13846
mp 13483 4319 13847
intro 13848
gen 13849
mp 344 4319 13850
intro 13851
dne 13852
intro 13853
intro 13854
gen 13855
gen 13856
gen 13857
mp 2192 13502 13858
intro 13859
mp 2167 4319 4319
intro 13861
intro 13862
mp 2169 4319 13863
intro 13864
dne 13865
mp 371 4319 4319
intro 13867
intro 13868
mp 2166 13866 13869
intro 13870
dne 13871
mp 371 4319 13872
mp 2169 4319 12353
intro 13874
dne 13875
mp 503 4319 13876
imp 584 503
imp 455 13878
all 13879
imp 13880 89
imp 6653 13881
imp 13882 89
imp 13883 89
imp 10442 13884
mp 13883 4319 4319
intro 13886
intro 13887
mp 13885 4319 13888
intro 13889
dne 13890
mp 13880 4319 4319
intro 13892
intro 13893
mp 13882 13891 13894
intro 13895
dne 13896
spec 13879 1 13897
mp 584 13898 4319
mp 503 13899 4319
intro 13900
intro 13901
gen 13902
mp 2173 13877 13903
intro 13904
mp 2176 13873 13905
intro 13906
intro 13907
gen 13908
gen 13909
gen 13910
mp 2183 13860 13911
intro 13912
imp 2138 89
all 13914
imp 13915 89
imp 11412 89
all 13917
imp 13918 89
spec 13917 1 4319
imp 2309 11412
imp 2350 11442
all 13922
imp 11536 11468
all 13924
all 13925
spec 2142 127 4319
spec 13926 17 13927
spec 13923 5 13928
spec 13921 1 13929
mp 2116 13930 4319
mp 2138 13920 13931
intro 13932
mp 13919 4319 13933
intro 13934
gen 13935
mp 2118 4319 13936
intro 13937
dne 13938
mp 13916 4319 13939
intro 13940
gen 13941
mp 2121 12093 13942
intro 13943
dne 13944
mp 2159 4319 13945
intro 13946
= 5 5
imp 206 13948
+ 59 17
= 13950 17
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 201 13955
imp 13956 89
imp 332 13957
imp 13958 89
imp 13949 13959
imp 13960 89
spec 2157 5 4319
intro 5457
mp 13949 4319 13963
mp 13958 13964 12151
intro 13965
mp 13961 13962 13966
intro 13967
mp 2159 4319 13968
intro 13969
mp 207 13947 13970
intro 13971
dne 13972
gen 13973
gen 13974
mp 2161 13913 13975
intro 13976
mp 2126 4319 12188
mp 510 4319 12179
spec 2129 5 4319
mp 2115 4319 11551
intro 13981
dne 13982
mp 2113 13980 13983
intro 13984
mp 2131 13979 13985
intro 13986
intro 13987
mp 2135 13978 13988
intro 13989
intro 13990
gen 13991
gen 13992
gen 13993
gen 13994
mp 2143 13977 13995
intro 13996
spec 425 1 4319
mp 332 13998 4319
imp 11323 89
all 14000
imp 14001 89
imp 11336 89
all 14003
imp 14004 89
subst 2003 5 208 4319 5457
= 7 183
imp 14007 89
all 14008
imp 14009 89
+ 1797 5
= 14011 142
imp 14012 89
all 14013
imp 14014 89
imp 14015 89
imp 14010 14016
imp 14017 89
imp 14018 89
all 14019
spec 403 1 4319
spec 402 17 14021
+ 11905 1
= 14023 282
imp 14024 89
imp 10972 14025
imp 14026 89
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
all 14031
imp 14032 89
= 7 650
imp 14034 89
all 14035
imp 14036 89
+ 655 1
= 14038 599
imp 14039 89
imp 14037 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
all 14046
imp 14047 89
spec 14046 1 4319
imp 673 14013
imp 14050 89
spec 14028 5 4319
mp 673 4319 4319
mp 14012 14053 4319
intro 14054
mp 14051 14052 14055
intro 14056
mp 14030 14049 14057
intro 14058
mp 14048 4319 14059
intro 14060
gen 14061
mp 14014 4319 14062
intro 14063
dne 14064
intro 14065
mp 14015 4319 4319
intro 14067
intro 14068
mp 14017 4319 14069
intro 14070
dne 14071
mp 14015 14066 14072
intro 14073
mp 14010 4319 4319
intro 14075
intro 14076
mp 14017 4319 14077
intro 14078
dne 14079
mp 14010 14074 14080
intro 14081
mp 14018 14082 4319
mp 14033 4319 14083
intro 14084
gen 14085
mp 14020 14022 14086
intro 14087
dne 14088
subst 14005 208 5 14006 14089
mp 14002 4319 14090
intro 14091
gen 14092
mp 211 13999 14093
intro 14094
dne 14095
intro 14096
gen 14097
gen 14098
mp 2125 13997 14099
intro 14100
mp 102 4319 10755
spec 92 1 4319
mp 92 4319 14103
gen 6940
mp 2104 14104 14105
intro 14106
mp 2107 14102 14107
intro 14108
gen 14109
mp 2111 14101 14110
intro 14111
spec 229 1 4319
spec 228 0 14113
mp 2099 14114 4319
mp 112 14115 6597
intro 14116
gen 14117
mp 2101 14112 14118
intro 14119
imp 2632 2595
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14125 2609
imp 14126 89
imp 14127 89
imp 2757 14128
imp 14129 89
imp 14130 89
imp 2618 14131
imp 14132 89
imp 4749 2759
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 14138 2767
imp 14139 89
imp 14140 89
imp 6767 14141
imp 14142 89
imp 14143 89
imp 4735 14144
imp 14145 89
= 17 142
imp 14146 14147
imp 14133 14148
imp 5475 8166
imp 14150 89
imp 14151 89
all 14152
imp 14153 89
imp 14154 8175
imp 14155 89
imp 14156 89
imp 8259 14157
imp 14158 89
imp 14159 89
imp 5461 14160
imp 14161 89
imp 14162 6805
imp 8690 14163
all 14164
all 14165
imp 8235 1350
= 1058 810
imp 14168 89
imp 7320 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
= 3568 127
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
imp 8244 14179
imp 3567 14180
imp 14181 89
imp 14174 14182
imp 14183 89
imp 14184 89
imp 14167 14185
imp 14186 89
imp 14187 89
imp 7304 14188
imp 14189 89
imp 5522 8238
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14195 8247
imp 14196 89
imp 14197 89
imp 10041 14198
imp 14199 89
imp 14200 89
imp 5505 14201
imp 14202 89
imp 14203 1610
imp 14190 14204
all 14205
all 14206
all 14207
imp 3764 1543
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
= 3774 127
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
imp 1553 14218
imp 3773 14219
imp 14220 89
imp 14213 14221
imp 14222 89
imp 14223 89
imp 1510 14224
imp 14225 89
imp 14226 89
imp 3733 14227
imp 14228 89
imp 7477 1610
imp 14229 14230
all 14231
all 14232
all 14233
all 14234
spec 1617 282 4319
spec 14235 142 14236
spec 14208 5 14237
spec 14166 1 14238
spec 6856 127 14239
spec 14149 17 14240
mp 1609 14241 4319
mp 1570 14242 4319
mp 11375 4319 14243
intro 14244
gen 14245
mp 2088 4319 14246
intro 14247
dne 14248
intro 14249
gen 14250
intro 14251
gen 14252
gen 14253
gen 14254
gen 14255
mp 2096 14120 14256
intro 14257
imp 1796 89
all 14259
spec 1972 5 4319
imp 1908 89
all 14262
imp 14263 89
imp 1671 1993
imp 14265 1728
imp 14266 89
imp 14267 89
all 14268
spec 2038 1 4319
spec 2037 5 14270
imp 2898 4718
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
spec 14277 1 4319
imp 2042 1199
imp 14281 89
imp 14282 89
imp 262 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
imp 14291 14268
imp 14292 89
spec 1906 5 4319
mp 14291 4319 4319
mp 14267 14295 4319
intro 14296
mp 14293 14294 14297
intro 14298
mp 1908 14280 14299
intro 14300
mp 14279 4319 14301
intro 14302
gen 14303
mp 14269 14271 14304
intro 14305
dne 14306
mp 14264 4319 14307
intro 14308
gen 14309
mp 14260 14261 14310
intro 14311
dne 14312
gen 14313
gen 14314
mp 2086 14258 14315
intro 14316
imp 1664 5460
imp 371 14318
all 14319
imp 14320 89
imp 9459 14321
imp 14322 89
imp 14323 89
= 25 51
imp 14325 89
all 14326
imp 14327 89
imp 14328 1468
imp 266 860
all 14330
all 14331
imp 14332 968
imp 14333 89
imp 14334 89
imp 262 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
imp 14343 1418
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
imp 1234 3054
imp 2002 14349
imp 14350 89
imp 14348 14351
imp 14352 89
imp 14353 89
imp 6702 14354
imp 14355 89
imp 14356 89
imp 14329 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 14323 14362
imp 14324 1468
imp 14364 89
imp 14363 14365
imp 14366 89
spec 2035 0 4319
mp 14323 4319 4319
intro 14369
dne 14370
intro 14371
mp 14363 4319 14372
mp 14364 14373 6909
intro 14374
mp 14367 14368 14375
intro 14376
mp 2037 4319 14377
intro 14378
imp 2028 89
all 14380
spec 1997 1 4319
spec 1996 5 14382
imp 1730 89
all 14384
imp 14385 89
spec 14384 1 4319
mp 2029 4319 4435
mp 2009 4319 4319
intro 14389
dne 14390
intro 14391
mp 2031 14388 14392
intro 14393
mp 2034 14387 14394
intro 14395
mp 14386 4319 14396
intro 14397
gen 14398
mp 14381 14383 14399
intro 14400
dne 14401
mp 2037 4319 14402
intro 14403
mp 14324 14379 14404
intro 14405
dne 14406
gen 14407
gen 14408
mp 2039 14317 14409
intro 14410
imp 6673 89
all 14412
imp 14413 89
spec 1997 5 4319
spec 14414 1 14415
imp 1657 89
all 14417
imp 14418 89
imp 2089 89
all 14420
imp 14421 89
spec 14420 5 4319
spec 1637 1 4319
mp 1444 14424 4319
intro 14425
mp 1639 14423 14426
intro 14427
mp 14422 4319 14428
intro 14429
gen 14430
mp 1992 4319 14431
intro 14432
dne 14433
mp 14419 4319 14434
intro 14435
gen 14436
mp 1995 14416 14437
intro 14438
dne 14439
gen 14440
gen 14441
mp 1998 14411 14442
intro 14443
imp 466 14414
all 14445
all 14446
= 7 6
imp 14448 89
all 14449
imp 14450 89
imp 14010 14414
imp 1586 1418
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 1234 1598
imp 1552 14458
imp 14459 89
imp 14457 14460
imp 14461 89
imp 14462 89
imp 1417 14463
imp 14464 89
imp 14465 89
imp 1571 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
imp 466 14474
all 14475
spec 14476 208 4319
spec 14452 1 14477
spec 107 208 4319
mp 14451 14478 14479
gen 14480
intro 14481
all 14452
imp 14446 14483
all 14484
= 7 0
imp 14486 89
all 14487
imp 14488 89
imp 14489 1996
all 14490
ind 14446
imp 112 201
imp 266 14493
spec 6489 0 6490
spec 14494 1 14495
mp 14489 14496 4319
mp 112 14497 6597
mp 195 6476 14498
intro 14499
dne 14500
intro 14501
gen 14502
mp 14491 14492 14503
imp 1466 89
imp 1415 1468
imp 6716 1848
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
imp 14511 2061
imp 14512 89
imp 14513 89
imp 14506 14514
imp 14515 89
imp 14516 89
imp 6701 14517
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
spec 14412 0 4319
imp 1466 1468
imp 6914 968
imp 14525 89
imp 14526 89
imp 262 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
= 64 5
imp 14536 89
imp 14535 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
imp 207 1482
imp 1480 14543
imp 14544 89
imp 14542 14545
imp 14546 89
imp 14547 89
imp 12134 14548
imp 14549 89
imp 14550 89
imp 14524 14551
imp 14552 89
spec 14520 1 4319
mp 14524 4319 6909
imp 14332 306
imp 14556 89
imp 14557 89
imp 262 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
imp 56 89
imp 14566 14567
imp 14568 89
spec 14540 51 4319
spec 317 17 4319
mp 14566 4319 14571
spec 56 1 4319
mp 56 14572 14573
intro 14574
mp 14569 14570 14575
intro 14576
mp 14542 4319 14577
mp 14544 14578 6940
intro 14579
mp 14547 12149 14580
intro 14581
mp 14550 14555 14582
intro 14583
mp 14553 14554 14584
intro 14585
mp 14522 14523 14586
intro 14587
mp 14414 4319 14588
intro 14589
imp 1586 1620
imp 14591 89
imp 14592 89
all 14593
imp 14594 89
imp 1387 1598
imp 1552 14596
imp 14597 89
imp 14595 14598
imp 14599 89
imp 14600 89
imp 1641 14601
imp 14602 89
imp 14603 89
imp 1571 14604
imp 14605 89
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
imp 2793 1418
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 14617 7033
imp 14618 89
imp 14619 89
imp 1417 14620
imp 14621 89
imp 14622 89
imp 2779 14623
imp 14624 89
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
all 14629
imp 14630 89
imp 510 14631
spec 14632 1 4319
+ 249 1
= 14634 17
imp 14635 89
all 14636
imp 14637 89
= 7 249
imp 14639 89
all 14640
imp 14641 89
s 6926
= 184 14643
imp 14644 89
all 14645
imp 14646 89
+ 14643 1
= 14648 5
imp 14649 89
all 14650
imp 14651 89
imp 14652 201
imp 14647 14653
s 55
spec 6489 14655 6490
spec 14654 5 14656
= 208 14655
= 6 1
imp 14659 201
spec 125 208 4319
spec 14660 14655 14661
= 1 249
= 249 1
+ 1 51
spec 15 1 4319
spec 14 51 14666
+ 5 51
= 1 14668
= 14668 1
s 4961
s 12573
= 14672 208
add0 1
law 14674
refl 14671
law 14676
subst 14673 4961 1 14675 14677
addS 1 0
law 14679
subst 14670 14671 208 14678 14680
refl 14665
law 14682
subst 14669 14665 208 14681 14683
= 249 208
refl 14655
law 14686
subst 14685 55 1 14573 14687
subst 14664 208 14665 14684 14688
subst 14664 14665 319 14667 14689
subst 14663 14655 319 14690 14687
subst 14659 14665 319 14667 14684
subst 14659 319 14655 14691 14692
mp 14658 14662 14693
mp 14642 14657 14694
= 2346 17
imp 14696 89
all 14697
imp 14698 89
= 14634 2242
imp 14700 89
all 14701
imp 14702 89
= 14648 10642
imp 14704 89
all 14705
imp 14706 89
= 11419 5
imp 14708 89
all 14709
imp 14710 89
imp 14711 14652
imp 14707 14712
* 51 127
s 14714
+ 14715 1
= 14716 17
imp 14717 89
all 14718
imp 14719 89
= 14716 5
imp 14721 89
all 14722
imp 14723 89
imp 123 14724
imp 14720 14725
all 14726
spec 140 14655 4319
spec 14727 341 14728
spec 14713 5 14729
= 14648 2210
imp 14731 89
all 14732
imp 14733 89
imp 123 14734
imp 328 14735
imp 1248 14736
= 14648 10651
imp 14738 89
all 14739
imp 14740 89
imp 123 14741
imp 328 14742
imp 1552 14743
all 14744
= 14648 163
imp 14746 89
all 14747
imp 14748 89
imp 123 14749
imp 328 14750
imp 1480 14751
all 14752
all 14753
spec 1989 51 4319
spec 14754 127 14755
spec 14745 1 14756
spec 14737 1 14757
imp 1414 89
imp 6579 89
imp 14760 2345
spec 646 127 4319
spec 14761 51 14762
mp 14759 14763 4319
mp 1427 14758 14764
= 1428 0
mul0 127
law 14767
subst 14766 0 1 6538 14768
subst 2351 341 0 14769 10706
mp 1415 4319 14770
intro 14771
mp 206 14772 6601
intro 14773
mp 6533 6598 14774
mp 332 14765 14775
spec 107 1 4319
mp 107 14776 14777
mp 14703 14730 14778
imp 13437 14711
spec 125 341 4319
spec 14780 5 14781
mp 928 14782 4319
mp 14699 14779 14783
mp 14638 14695 14784
mp 466 14633 14785
imp 2809 89
all 14787
imp 14788 89
imp 8134 89
all 14790
imp 14791 89
imp 8205 89
all 14793
imp 14794 89
= 386 0
imp 4367 14796
imp 2554 14796
= 184 3531
imp 14799 89
all 14800
imp 14801 89
imp 14802 4384
all 14803
all 14804
s 1296
* 14806 5
s 14807
= 752 14808
imp 14809 89
all 14810
imp 14811 89
* 1 14808
+ 14813 127
= 17 14814
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 14812 14819
imp 14820 89
imp 14821 89
imp 14805 14822
imp 14823 89
imp 14824 89
imp 262 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 14833 2759
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 14838 8123
imp 14839 89
imp 14840 89
imp 14798 14841
imp 14842 89
imp 14843 89
imp 14797 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
spec 14793 183 4319
= 183 0
imp 2560 14851
imp 1509 14851
= 184 2871
imp 14854 89
all 14855
imp 14856 89
imp 14857 2579
all 14858
all 14859
* 5433 5
s 14861
= 752 14862
imp 14863 89
all 14864
imp 14865 89
* 1 14862
+ 14867 127
= 17 14868
imp 14869 89
all 14870
imp 14871 89
imp 14872 89
imp 14866 14873
imp 14874 89
imp 14875 89
imp 14860 14876
imp 14877 89
imp 14878 89
imp 262 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
= 1379 282
imp 14888 89
imp 14887 14889
imp 14890 89
imp 14891 89
all 14892
imp 14893 89
imp 1553 2606
imp 2542 14895
imp 14896 89
imp 14894 14897
imp 14898 89
imp 14899 89
imp 14853 14900
imp 14901 89
imp 14902 89
imp 14852 14903
imp 14904 89
spec 14847 5 4319
mp 2560 4319 4319
intro 14907
dne 14908
intro 14909
mp 14852 4319 14910
mp 1509 4319 4319
intro 14912
dne 14913
intro 14914
mp 14853 4319 14915
imp 7943 1527
all 14917
all 14918
s 13139
+ 14920 1
= 14921 7948
imp 14922 89
all 14923
imp 14924 89
+ 7953 13139
= 17 14926
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
imp 14925 14931
imp 14932 89
imp 14933 89
imp 14919 14934
imp 14935 89
imp 14936 89
imp 262 14937
imp 14938 89
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
* 12672 5
= 14946 142
imp 14947 89
imp 14945 14948
imp 14949 89
spec 14892 12672 4319
* 127 1249
s 14952
+ 14953 1
= 14954 14862
imp 14955 89
all 14956
imp 14957 89
+ 14867 14952
= 17 14959
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
imp 14958 14964
imp 14965 89
imp 14966 89
imp 14860 14967
imp 14968 89
imp 14969 89
imp 262 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
all 14976
imp 14977 89
imp 2632 14978
imp 770 4384
all 14980
all 14981
imp 14982 864
imp 14983 89
imp 14984 89
imp 262 14985
imp 14986 89
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
all 14991
imp 14992 89
imp 880 4384
all 14994
all 14995
* 127 1511
s 14997
+ 14998 1
= 14999 889
imp 15000 89
all 15001
imp 15002 89
+ 894 14997
= 17 15004
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
imp 15003 15009
imp 15010 89
imp 15011 89
imp 14996 15012
imp 15013 89
imp 15014 89
imp 262 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 14993 15023
all 15024
spec 917 599 4319
spec 15025 17 15026
spec 14979 1 15027
mp 1586 15028 4319
mp 14945 4319 15029
* 845 17
= 15031 1
* 599 64
* 606 9809
= 15034 1
= 15034 2601
refl 15033
law 15037
subst 15036 64 127 4319 15038
subst 15035 9627 142 4319 15039
* 1 937
= 1 15034
* 1 10651
* 5 12805
= 15044 59
refl 15043
law 15046
subst 15045 10651 937 12808 15047
spec 12676 5 12677
* 1554 5
* 11210 17
= 15051 1379
refl 15050
law 15053
subst 15052 1554 12672 12682 15054
= 1 15051
spec 12689 5 12695
subst 15056 15050 15033 15057 15054
subst 15035 15050 14946 15055 15058
subst 15035 14946 15043 15049 15059
subst 15035 15043 15041 15048 15060
subst 15042 15033 15041 15061 15038
subst 15032 15043 15041 15048 15049
subst 15032 15041 15033 15062 15063
subst 15032 15033 142 15040 15064
mp 14947 15030 15065
intro 15066
mp 14950 14951 15067
intro 15068
mp 14894 4319 15069
mp 2542 4319 4319
= 2601 0
refl 127
law 15073
subst 1838 127 0 4319 15074
mul0 599
law 15076
subst 15072 0 127 15075 15077
* 606 142
= 1 15079
refl 9627
law 15081
subst 15080 9627 142 4319 15082
subst 11872 9627 0 15078 15083
mp 1509 4319 15084
intro 15085
mp 1387 15071 15086
intro 15087
intro 15088
mp 14896 15070 15089
intro 15090
mp 14899 14916 15091
intro 15092
mp 14902 14911 15093
intro 15094
mp 14905 14906 15095
intro 15096
mp 14849 14850 15097
intro 15098
intro 15099
mp 1280 4319 4319
intro 15101
intro 15102
mp 14453 4319 15103
intro 15104
dne 15105
mp 1280 15100 15106
intro 15107
mp 1586 4319 4319
intro 15109
intro 15110
mp 14453 4319 15111
intro 15112
dne 15113
mp 1586 15108 15114
intro 15115
mp 14454 15116 4319
mp 14795 4319 15117
intro 15118
gen 15119
mp 14456 4319 15120
intro 15121
dne 15122
intro 15123
mp 14459 4319 4319
intro 15125
intro 15126
mp 14461 4319 15127
intro 15128
dne 15129
mp 14459 15124 15130
intro 15131
mp 14457 4319 4319
intro 15133
intro 15134
mp 14461 4319 15135
intro 15136
dne 15137
mp 14457 15132 15138
intro 15139
mp 14462 4319 4319
intro 15141
intro 15142
mp 14464 4319 15143
intro 15144
dne 15145
mp 14462 15140 15146
intro 15147
mp 1417 4319 4319
intro 15149
intro 15150
mp 14464 4319 15151
intro 15152
dne 15153
mp 1417 15148 15154
intro 15155
mp 14465 4319 4319
intro 15157
intro 15158
mp 14467 4319 15159
intro 15160
dne 15161
mp 14465 15156 15162
intro 15163
mp 1571 4319 4319
intro 15165
intro 15166
mp 14467 4319 15167
intro 15168
dne 15169
mp 1571 15164 15170
intro 15171
mp 14468 15172 4319
mp 14792 4319 15173
intro 15174
gen 15175
mp 14470 4319 15176
intro 15177
dne 15178
mp 14789 4319 15179
intro 15180
gen 15181
mp 14473 14786 15182
intro 15183
dne 15184
mp 14612 4319 15185
intro 15186
gen 15187
mp 930 4319 15188
intro 15189
dne 15190
mp 14414 4319 15191
intro 15192
mp 1482 14590 15193
intro 15194
dne 15195
mp 14414 4319 15196
intro 15197
mp 206 4319 4319
intro 15199
dne 15200
intro 15201
intro 15202
mp 14544 14578 15203
intro 15204
mp 14547 12149 15205
intro 15206
mp 14550 14555 15207
intro 15208
mp 14553 14554 15209
intro 15210
mp 14522 14523 15211
intro 15212
mp 14414 4319 15213
intro 15214
mp 207 15198 15215
intro 15216
dne 15217
mp 14414 4319 15218
intro 15219
imp 722 9459
imp 1427 15221
spec 9464 17 9465
spec 15222 51 15223
mp 1480 15224 4319
mp 1466 15225 4319
mp 9450 9451 15226
intro 15227
dne 15228
intro 15229
intro 15230
mp 14544 14578 15231
intro 15232
mp 14547 12149 15233
intro 15234
mp 14550 14555 15235
intro 15236
mp 14553 14554 15237
intro 15238
mp 14522 14523 15239
intro 15240
mp 14414 4319 15241
intro 15242
mp 14505 15220 15243
intro 15244
dne 15245
intro 15246
imp 2304 14631
spec 15248 1 4319
imp 136 201
imp 827 15250
spec 6489 5 6490
spec 15251 17 15252
mp 466 15253 4319
= 752 6
imp 15255 89
all 15256
imp 15257 89
imp 15258 136
spec 355 5 4319
spec 15259 17 15260
mp 673 15261 4319
mp 462 15254 15262
mp 510 15249 15263
intro 15264
gen 15265
mp 14476 15247 15266
intro 15267
gen 15268
intro 15269
gen 15270
mp 14485 14504 15271
mp 14447 14482 15272
gen 15273
mp 1998 14444 15274
intro 15275
* 648 17
+ 15277 1
= 15278 163
imp 15279 89
all 15280
imp 15281 89
= 1979 15277
imp 15283 89
all 15284
imp 15285 89
* 650 127
= 1140 15287
imp 15288 89
all 15289
imp 15290 89
+ 15287 1
= 15292 5
imp 15293 89
all 15294
imp 15295 89
= 1140 5
imp 15297 89
all 15298
imp 15299 89
imp 15296 15300
imp 15291 15301
* 599 142
s 15303
+ 15304 1
= 15305 17
imp 15306 89
all 15307
imp 15308 89
= 15305 5
imp 15310 89
all 15311
imp 15312 89
imp 123 15313
imp 15309 15314
all 15315
s 163
spec 140 15317 4319
spec 15316 11905 15318
spec 15302 70 15319
+ 161 51
+ 15321 1
= 15322 15277
imp 15323 89
all 15324
imp 15325 89
= 1979 15321
imp 15327 89
all 15328
imp 15329 89
+ 1138 51
= 1140 15331
imp 15332 89
all 15333
imp 15334 89
+ 15331 1
= 15336 5
imp 15337 89
all 15338
imp 15339 89
imp 15340 15300
imp 15335 15341
+ 163 51
spec 15316 15343 15318
spec 15342 11905 15344
= 15317 15343
= 1978 1
imp 15347 15300
spec 125 15317 4319
spec 15348 15343 15349
+ 51 9783
= 1 15321
= 15321 1
+ 9783 51
+ 2459 1
+ 1 2459
= 15355 15356
spec 15 9783 4319
spec 15357 51 15358
= 15321 14665
spec 4952 5 4953
refl 15343
law 15362
subst 15360 163 9783 15361 15363
subst 15353 15354 15351 15359 15364
subst 15352 15343 15351 15365 15363
s 9783
+ 2459 51
= 1 15368
= 15368 1
+ 9783 0
s 15371
+ 2459 0
s 15373
= 15374 208
add0 9783
law 15376
refl 15372
law 15378
subst 15375 15371 9783 15377 15379
addS 9783 0
law 15381
subst 15370 15372 15367 15380 15382
refl 15354
law 15384
subst 15369 15354 15367 15383 15385
= 1978 208
refl 15317
law 15388
subst 15387 163 9783 15361 15389
subst 15347 15367 15354 15386 15390
subst 15347 15354 15351 15359 15391
subst 15347 15351 15343 15366 15392
mp 15346 15350 15393
mp 15330 15345 15394
+ 161 17
+ 15396 1
= 15397 15277
imp 15398 89
all 15399
imp 15400 89
= 15322 15396
imp 15402 89
all 15403
imp 15404 89
+ 1138 127
= 15336 15406
imp 15407 89
all 15408
imp 15409 89
+ 15406 1
= 15411 5
imp 15412 89
all 15413
imp 15414 89
imp 15415 15340
imp 15410 15416
+ 15303 51
+ 15418 1
= 15419 17
imp 15420 89
all 15421
imp 15422 89
= 15419 5
imp 15424 89
all 15425
imp 15426 89
imp 123 15427
imp 15423 15428
all 15429
+ 163 5
spec 140 15343 4319
spec 15430 15431 15432
spec 15417 11905 15433
= 162 161
imp 15435 89
all 15436
imp 15437 89
+ 1138 1
= 15439 1138
imp 15440 89
all 15441
imp 15442 89
+ 1138 5
= 15336 15444
imp 15445 89
all 15446
imp 15447 89
imp 332 15448
imp 15443 15449
+ 15303 1
= 15451 15303
imp 15452 89
all 15453
imp 15454 89
+ 15303 17
+ 15456 1
+ 15303 5
= 15457 15458
imp 15459 89
all 15460
imp 15461 89
imp 123 15462
imp 15455 15463
all 15464
* 606 282
+ 15466 1
= 15467 127
imp 15468 89
all 15469
imp 15470 89
+ 15466 17
+ 15472 1
= 15473 150
imp 15474 89
all 15475
imp 15476 89
imp 123 15477
imp 15471 15478
all 15479
all 15480
spec 159 163 4319
spec 15481 163 15482
spec 15465 51 15483
spec 15450 5 15484
spec 107 163 4319
mp 15438 15485 15486
mp 328 15487 4319
mp 15405 15434 15488
= 15431 11905
= 15396 1
imp 15491 15415
spec 125 15431 4319
spec 15492 11905 15493
+ 5 9783
= 1 15277
= 15277 1
+ 51 127
* 15498 5
* 6341 17
= 15500 1
+ 248 163
+ 6926 161
= 15503 1
+ 5 163
+ 17 161
= 15506 25
refl 15505
law 15508
subst 15507 163 9783 15361 15509
+ 1 161
= 15503 15511
spec 56 5 4319
refl 15502
law 15514
subst 15512 248 5 15513 15515
subst 15504 15505 15495 15510 15516
* 6341 1
+ 55 1428
= 15518 15519
+ 51 5
* 15521 1
+ 55 59
= 15522 15523
all 15524
spec 80 51 4319
spec 15525 127 15526
spec 15520 5 15527
subst 15501 15502 15495 15517 15528
= 15277 1379
= 648 1
+ 127 51
spec 12657 51 12658
= 1 6370
= 6370 1
s 11366
= 6378 208
refl 15536
law 15538
subst 15537 11366 127 11368 15539
addS 127 0
law 15541
subst 15535 15536 386 15540 15542
refl 15532
law 15544
subst 15534 15532 386 15543 15545
subst 15531 15532 15498 15533 15546
refl 11905
law 15548
subst 15530 386 15498 15547 15549
subst 15497 15499 15495 15529 15550
subst 15496 11905 15495 15551 15549
+ 9783 5
spec 15357 5 15358
= 15396 42
refl 15431
law 15556
subst 15555 163 9783 15361 15557
subst 15491 15553 15495 15554 15558
subst 15491 15495 11905 15552 15559
mp 15490 15494 15560
mp 15401 15489 15561
mp 15326 15395 15562
mp 15286 15320 15563
= 5387 142
imp 15565 89
all 15566
imp 15567 89
= 15292 2242
imp 15569 89
all 15570
imp 15571 89
imp 136 15572
imp 15568 15573
= 3886 282
imp 15575 89
all 15576
imp 15577 89
* 876 17
+ 15579 1
= 15580 2210
imp 15581 89
all 15582
imp 15583 89
imp 123 15584
imp 15578 15585
all 15586
= 5406 127
imp 15588 89
all 15589
imp 15590 89
+ 7077 1
= 15592 163
imp 15593 89
all 15594
imp 15595 89
imp 123 15596
imp 15591 15597
all 15598
all 15599
spec 172 386 4319
spec 15600 17 15601
spec 15587 5 15602
spec 15574 1 15603
mp 1977 15604 4319
mp 123 15605 4319
mp 15282 15564 15606
intro 15607
intro 15608
intro 15609
gen 15610
gen 15611
gen 15612
gen 15613
mp 1990 15276 15614
intro 15615
imp 1782 89
all 15617
imp 15618 89
imp 1972 15619
all 15620
imp 1766 89
all 15622
imp 15623 89
ind 1972
spec 15622 51 4319
mp 1925 15626 4319
intro 15627
mp 15624 15625 15628
imp 7973 89
all 15630
imp 15631 89
spec 15630 58 4319
s 15287
+ 15634 1
= 15635 7948
imp 15636 89
all 15637
imp 15638 89
+ 7953 15287
= 17 15640
imp 15641 89
all 15642
imp 15643 89
imp 15644 89
imp 15639 15645
imp 15646 89
imp 15647 89
imp 7946 15648
imp 15649 89
imp 15650 89
imp 262 15651
imp 15652 89
imp 15653 89
all 15654
imp 15655 89
imp 15656 89
all 15657
imp 15658 89
imp 1796 15659
spec 1968 5 4319
spec 15660 1 15661
mp 1939 15662 4319
mp 1966 15633 15663
intro 15664
mp 15632 4319 15665
intro 15666
gen 15667
mp 1971 4319 15668
intro 15669
dne 15670
intro 15671
gen 15672
mp 15621 15629 15673
mp 1973 15616 15674
intro 15675
* 650 142
s 15677
+ 15678 1
= 15679 7948
imp 15680 89
all 15681
imp 15682 89
+ 7953 15677
= 17 15684
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
imp 15683 15689
imp 15690 89
imp 15691 89
imp 7946 15692
imp 15693 89
imp 15694 89
imp 262 15695
imp 15696 89
imp 15697 89
all 15698
imp 15699 89
imp 15700 89
all 15701
imp 15702 89
imp 14857 1752
all 15704
all 15705
* 876 282
s 15707
+ 15708 1
= 15709 14862
imp 15710 89
all 15711
imp 15712 89
+ 14867 15707
= 17 15714
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
imp 15713 15719
imp 15720 89
imp 15721 89
imp 15706 15722
imp 15723 89
imp 15724 89
imp 262 15725
imp 15726 89
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
= 7 468
imp 15734 89
all 15735
imp 15736 89
* 1 468
+ 15738 5
= 599 15739
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
imp 15737 15744
imp 15745 89
imp 15746 281
imp 14857 15747
all 15748
all 15749
imp 15750 89
imp 15721 15751
imp 15752 89
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
all 15757
imp 615 281
imp 14802 15759
all 15760
all 15761
imp 15762 89
imp 14821 15763
imp 15764 89
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
* 386 17
= 810 779
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
imp 776 15777
imp 15778 89
imp 15779 281
imp 770 15780
all 15781
all 15782
imp 15783 89
imp 766 15784
imp 15785 89
imp 15786 89
all 15787
imp 15788 89
imp 15789 89
all 15790
imp 15791 89
all 15792
all 15793
spec 802 5 4319
spec 15794 1 15795
spec 800 386 15796
spec 15771 15772 15797
imp 14802 1752
all 15799
all 15800
* 1296 599
s 15802
+ 15803 1
= 15804 14808
imp 15805 89
all 15806
imp 15807 89
+ 14813 15802
= 17 15809
imp 15810 89
all 15811
imp 15812 89
imp 15813 89
imp 15808 15814
imp 15815 89
imp 15816 89
imp 15801 15817
imp 15818 89
imp 15819 89
imp 262 15820
imp 15821 89
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
* 2871 606
s 15829
+ 15830 1
= 15831 2963
imp 15832 89
all 15833
imp 15834 89
+ 2968 15829
= 17 15836
imp 15837 89
all 15838
imp 15839 89
imp 15840 89
imp 15835 15841
imp 15842 89
imp 15843 89
imp 2960 15844
imp 15845 89
imp 15846 89
imp 262 15847
imp 15848 89
imp 15849 89
all 15850
imp 15851 89
imp 15852 89
all 15853
imp 15854 89
= 127 255
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
imp 253 15860
imp 15861 89
= 282 274
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
imp 272 15867
imp 15868 89
= 282 1744
imp 15870 89
all 15871
imp 15872 89
imp 15873 89
imp 1743 15874
imp 15875 89
imp 15869 15876
imp 14802 15877
all 15878
all 15879
= 127 15809
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
imp 15808 15885
imp 15886 89
imp 15887 89
imp 15880 15888
imp 15889 89
imp 15890 89
imp 15862 15891
imp 15892 89
imp 15893 89
all 15894
imp 15895 89
spec 15853 5 4319
spec 15894 1 4319
= 247 14715
imp 15899 89
all 15900
imp 15901 89
* 1 14715
+ 15903 51
= 142 15904
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
imp 15902 15909
imp 15910 89
= 319 876
imp 15912 89
all 15913
imp 15914 89
* 51 142
s 15916
= 7 15917
imp 15918 89
all 15919
imp 15920 89
* 1 15917
+ 15922 5
= 282 15923
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
imp 15921 15928
imp 15929 89
= 7 14643
imp 15931 89
all 15932
imp 15933 89
* 1 14643
+ 15935 5
= 127 15936
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
imp 15934 15941
imp 15942 89
imp 15930 15943
imp 7591 15944
spec 15749 0 4319
spec 15945 51 15946
spec 323 282 4319
mp 15915 15947 15948
mp 15911 15949 4319
mp 262 4319 15950
= 5 606
imp 15952 89
* 286 282
s 15954
= 1739 15955
imp 15956 89
all 15957
imp 15958 89
* 1 15955
+ 15960 1737
= 599 15961
imp 15962 89
all 15963
imp 15964 89
imp 15965 89
imp 15959 15966
imp 15967 89
+ 286 1
= 15969 2871
imp 15970 89
all 15971
imp 15972 89
s 386
+ 15974 1
= 15975 3531
imp 15976 89
all 15977
imp 15978 89
* 15974 599
s 15980
= 7 15981
imp 15982 89
all 15983
imp 15984 89
* 1 15981
+ 15986 5
= 606 15987
imp 15988 89
all 15989
imp 15990 89
imp 15991 89
imp 15985 15992
imp 15993 89
* 15974 142
s 15995
= 7 15996
imp 15997 89
all 15998
imp 15999 89
* 1 15996
+ 16001 5
= 282 16002
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
imp 16000 16007
imp 16008 89
imp 15994 16009
imp 15979 16010
imp 786 15746
imp 2957 16012
all 16013
spec 16014 6 4319
spec 16011 58 16015
= 15975 6
imp 16017 89
all 16018
imp 16019 89
imp 6486 16020
spec 190 6 4319
spec 16021 606 16022
mp 1180 16023 4319
mp 15973 16016 16024
* 386 599
s 16026
= 7 16027
imp 16028 89
all 16029
imp 16030 89
* 1 16027
+ 16032 5
= 606 16033
imp 16034 89
all 16035
imp 16036 89
imp 16037 89
imp 16031 16038
imp 16039 89
s 11905
+ 16041 1
= 16042 15981
imp 16043 89
all 16044
imp 16045 89
+ 15986 11905
= 606 16047
imp 16048 89
all 16049
imp 16050 89
imp 16051 89
imp 16046 16052
imp 16053 89
imp 16040 16054
imp 11689 16055
* 286 606
s 16057
= 1739 16058
imp 16059 89
all 16060
imp 16061 89
* 1 16058
+ 16063 1737
= 777 16064
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
imp 16062 16069
imp 16070 89
imp 786 16071
imp 2867 16072
all 16073
spec 16074 5 4319
spec 16056 1 16075
mp 1180 16076 4319
all 16014
imp 6966 820
all 16079
all 16080
= 752 3531
imp 16082 89
all 16083
imp 16084 89
imp 711 16040
imp 16085 16086
imp 16081 16087
* 183 810
s 16089
= 7 16090
imp 16091 89
all 16092
imp 16093 89
* 1 16090
+ 16095 5
= 1249 16096
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
imp 16094 16101
imp 16102 89
imp 16103 786
imp 7705 16104
all 16105
all 16106
imp 15746 786
imp 2957 16108
imp 16107 16109
all 16110
* 183 1249
s 16112
= 7 16113
imp 16114 89
all 16115
imp 16116 89
* 1 16113
+ 16118 5
= 1511 16119
imp 16120 89
all 16121
imp 16122 89
imp 16123 89
imp 16117 16124
imp 16125 89
imp 16126 819
imp 598 16127
all 16128
all 16129
imp 615 819
imp 827 16131
imp 16130 16132
all 16133
all 16134
* 183 1511
s 16136
= 7 16137
imp 16138 89
all 16139
imp 16140 89
* 1 16137
+ 16142 5
= 2563 16143
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
imp 16141 16148
imp 16149 89
= 1249 608
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
imp 605 16155
imp 16156 89
imp 16150 16157
imp 598 16158
all 16159
all 16160
= 777 730
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 728 16166
imp 16167 89
imp 16168 16103
imp 827 16169
imp 16161 16170
all 16171
all 16172
all 16173
* 183 2563
s 16175
= 7 16176
imp 16177 89
all 16178
imp 16179 89
* 1 16176
+ 16181 5
= 3449 16182
imp 16183 89
all 16184
imp 16185 89
imp 16186 89
imp 16180 16187
imp 16188 89
imp 16189 615
imp 598 16190
all 16191
all 16192
imp 834 16126
imp 827 16194
imp 16193 16195
all 16196
all 16197
all 16198
all 16199
= 3298 812
imp 16201 89
all 16202
imp 16203 89
imp 16204 89
imp 809 16205
imp 16206 89
imp 16207 615
imp 598 16208
all 16209
all 16210
= 2563 608
imp 16212 89
all 16213
imp 16214 89
imp 16215 89
imp 605 16216
imp 16217 89
imp 834 16218
imp 827 16219
imp 16211 16220
all 16221
all 16222
all 16223
all 16224
all 16225
spec 843 282 4319
spec 16226 142 16227
spec 16200 127 16228
spec 16174 17 16229
spec 16135 1296 16230
spec 16111 5 16231
spec 16088 1 16232
mp 16078 16233 4319
mp 14857 16234 4319
mp 281 16235 4319
mp 15746 16077 16236
mp 15968 16025 16237
intro 16238
= 25 777
imp 16240 89
all 16241
imp 16242 89
imp 2352 6486
imp 136 16244
spec 225 5 4319
spec 16245 606 16246
spec 15259 606 15260
mp 14857 16248 4319
mp 16243 16247 16249
mp 15953 16250 4319
mp 1180 16239 16251
mp 1751 4319 16252
intro 16253
* 6 17
s 16255
+ 16256 1
* 4549 142
s 16258
= 16257 16259
imp 16260 89
all 16261
imp 16262 89
* 1 16259
+ 16264 16255
= 282 16265
imp 16266 89
all 16267
imp 16268 89
imp 16269 89
imp 16263 16270
imp 16271 89
subst 2003 5 606 4319 5457
+ 3533 1
* 6970 142
s 16275
= 16274 16276
imp 16277 89
all 16278
imp 16279 89
* 1 16276
+ 16281 3532
= 282 16282
imp 16283 89
all 16284
imp 16285 89
imp 16286 89
imp 16280 16287
imp 16288 89
s 7080
= 7 16290
imp 16291 89
all 16292
imp 16293 89
* 1 16290
+ 16295 5
= 142 16296
imp 16297 89
all 16298
imp 16299 89
imp 16300 89
imp 16294 16301
imp 16302 89
= 5406 16290
imp 16304 89
all 16305
imp 16306 89
+ 16295 606
= 142 16308
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
imp 16307 16313
imp 16314 89
+ 2871 1
= 16316 7676
imp 16317 89
all 16318
imp 16319 89
* 1 7676
+ 16321 777
= 282 16322
imp 16323 89
all 16324
imp 16325 89
imp 16326 89
imp 16320 16327
imp 16328 89
= 7 7676
imp 16330 89
all 16331
imp 16332 89
+ 16321 5
= 282 16334
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
imp 16333 16339
imp 16340 89
imp 16341 11996
imp 16329 16342
s 7238
= 184 16344
imp 16345 89
all 16346
imp 16347 89
* 1 16344
+ 16349 17
= 599 16350
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
imp 16348 16355
imp 16356 89
= 7 16344
imp 16358 89
all 16359
imp 16360 89
+ 16349 5
= 599 16362
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
imp 16361 16367
imp 16368 89
imp 16369 119
imp 16357 16370
all 16371
= 184 16027
imp 16373 89
all 16374
imp 16375 89
+ 16032 17
= 606 16377
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
imp 16376 16382
imp 16383 89
imp 16040 119
imp 16384 16385
all 16386
all 16387
= 777 549
imp 16389 89
all 16390
imp 16391 89
imp 16392 89
imp 547 16393
imp 16394 89
= 777 704
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
imp 703 16400
imp 16401 89
imp 16402 119
imp 16395 16403
all 16404
all 16405
all 16406
spec 717 127 4319
spec 16407 17 16408
spec 16388 606 16409
spec 16372 599 16410
spec 16343 1 16411
* 2871 282
s 16413
= 5406 16414
imp 16415 89
all 16416
imp 16417 89
* 1 16414
+ 16419 606
= 599 16420
imp 16421 89
all 16422
imp 16423 89
imp 16424 89
imp 16418 16425
imp 16426 89
= 16316 2871
imp 16428 89
all 16429
imp 16430 89
+ 3531 1
= 16432 3531
imp 16433 89
all 16434
imp 16435 89
* 3531 599
s 16437
= 7 16438
imp 16439 89
all 16440
imp 16441 89
* 1 16438
+ 16443 5
= 606 16444
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
imp 16442 16449
imp 16450 89
imp 16451 16341
imp 16436 16452
spec 16014 606 4319
spec 16453 599 16454
spec 107 1296 4319
mp 16431 16455 16456
mp 16427 16457 4319
mp 16315 16412 16458
= 184 512
imp 16460 89
all 16461
imp 16462 89
* 1 512
+ 16464 17
= 282 16465
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
imp 16463 16470
imp 16471 89
subst 16472 5 606 4319 4319
mp 16303 16459 16473
subst 16289 599 1 16474 4319
subst 16272 606 5 16273 16475
mp 1751 4319 16476
intro 16477
mp 15953 16254 16478
intro 16479
dne 16480
intro 16481
intro 16482
gen 16483
gen 16484
mp 15706 4319 16485
mp 15721 16486 4319
intro 16487
mp 15724 15951 16488
intro 16489
mp 15727 15898 16490
intro 16491
mp 15896 15897 16492
intro 16493
intro 16494
mp 15750 4319 4319
intro 16496
intro 16497
mp 15752 4319 16498
intro 16499
dne 16500
mp 15750 16495 16501
intro 16502
mp 15721 4319 4319
intro 16504
intro 16505
mp 15752 4319 16506
intro 16507
dne 16508
mp 15721 16503 16509
intro 16510
mp 15753 16511 4319
mp 15855 4319 16512
intro 16513
gen 16514
mp 15755 4319 16515
intro 16516
dne 16517
mp 15828 4319 16518
intro 16519
gen 16520
mp 15758 15798 16521
intro 16522
dne 16523
intro 16524
mp 766 4319 4319
intro 16526
intro 16527
mp 1929 4319 16528
intro 16529
dne 16530
mp 766 16525 16531
intro 16532
mp 1928 4319 4319
intro 16534
intro 16535
mp 1929 4319 16536
intro 16537
dne 16538
mp 1928 16533 16539
intro 16540
mp 1930 4319 4319
intro 16542
intro 16543
mp 1932 4319 16544
intro 16545
dne 16546
mp 1930 16541 16547
intro 16548
mp 262 4319 4319
intro 16550
intro 16551
mp 1932 4319 16552
intro 16553
dne 16554
mp 262 16549 16555
intro 16556
mp 1933 16557 4319
mp 15733 4319 16558
intro 16559
gen 16560
mp 1935 4319 16561
intro 16562
dne 16563
mp 15703 4319 16564
intro 16565
gen 16566
mp 1938 4319 16567
intro 16568
dne 16569
intro 16570
gen 16571
gen 16572
mp 1969 15676 16573
intro 16574
= 51 255
imp 16576 89
all 16577
imp 16578 89
imp 16579 89
imp 253 16580
imp 16581 89
= 51 274
imp 16583 89
all 16584
imp 16585 89
imp 16586 89
imp 272 16587
imp 16588 89
= 51 1744
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
imp 1743 16594
imp 16595 89
imp 16589 16596
imp 266 16597
all 16598
all 16599
imp 16582 89
imp 16600 16601
imp 16602 89
imp 16603 89
imp 16582 16604
imp 16605 89
imp 16606 89
all 16607
imp 16608 89
spec 1923 51 4319
* 51 51
s 16611
= 247 16612
imp 16613 89
all 16614
imp 16615 89
* 1 16612
+ 16617 51
= 51 16618
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
imp 16616 16623
imp 16624 89
* 183 51
s 16626
= 7 16627
imp 16628 89
all 16629
imp 16630 89
* 1 16627
+ 16632 5
= 51 16633
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
imp 16631 16638
imp 16639 89
* 286 51
s 16641
= 1739 16642
imp 16643 89
all 16644
imp 16645 89
* 1 16642
+ 16647 1737
= 51 16648
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
imp 16646 16653
imp 16654 89
imp 16640 16655
imp 266 16656
all 16657
all 16658
imp 16625 89
imp 16659 16660
imp 16661 89
imp 16662 89
imp 16625 16663
imp 16664 89
spec 16607 51 4319
+ 246 0
= 16667 16612
spec 16614 0 4319
= 16667 1
+ 51 51
= 1 16612
= 16612 1
= 1 16671
= 16671 1
+ 51 0
s 16676
= 16677 208
add0 51
law 16679
refl 16677
law 16681
subst 16678 16676 51 16680 16682
addS 51 0
law 16684
subst 16675 16677 246 16683 16685
refl 16671
law 16687
subst 16674 16671 246 16686 16688
= 16612 208
spec 56 51 4319
refl 16612
law 16692
subst 16690 16611 51 16691 16693
subst 16673 246 16671 16689 16694
subst 16672 16612 16671 16695 16693
+ 16671 0
add0 16671
law 16698
= 16667 4961
refl 16667
law 16701
subst 16700 246 16671 16689 16702
subst 16670 16697 16671 16699 16703
subst 16670 16671 16612 16696 16704
mp 16668 16669 16705
intro 16706
mp 16616 4319 16707
* 0 16612
+ 16709 51
= 51 16710
spec 16620 0 4319
= 1 16710
= 16710 1
+ 0 51
spec 3 51 4319
= 16710 14665
= 16709 1
* 0 16671
spec 49 16671 4319
= 16709 48
refl 16709
law 16722
subst 16721 16612 16671 16695 16723
subst 16718 16719 0 16720 16724
refl 16710
law 16726
subst 16717 16709 0 16725 16727
subst 16714 16715 51 16716 16728
subst 16713 16710 51 16729 16727
mp 16711 16712 16730
intro 16731
mp 16622 16708 16732
intro 16733
mp 16625 4319 16734
= 184 17
imp 16736 89
all 16737
imp 16738 89
spec 196 5 4319
= 2 17
imp 16741 89
all 16742
imp 16743 89
= 752 0
imp 16745 89
all 16746
imp 16747 89
imp 112 6486
imp 16748 16749
= 649 17
imp 16751 89
all 16752
imp 16753 89
imp 123 11815
imp 16754 16755
all 16756
spec 140 6 4319
spec 16757 0 16758
spec 16750 5 16759
mp 266 16760 4319
spec 112 5 4319
mp 16744 16761 16762
mp 16739 16740 16763
intro 16764
dne 16765
intro 16766
intro 16767
gen 16768
gen 16769
mp 16659 4319 16770
mp 16625 16771 16734
intro 16772
mp 16662 16735 16773
intro 16774
mp 16665 16666 16775
intro 16776
mp 16609 16610 16777
intro 16778
mp 1925 16575 16779
intro 16780
imp 2898 3010
imp 16782 89
imp 16783 89
all 16784
imp 2833 14628
imp 16786 2847
imp 16787 89
imp 16788 5132
imp 7049 16789
imp 4857 1620
imp 16791 89
imp 16792 89
all 16793
imp 16794 89
imp 16795 7202
imp 16796 89
imp 16797 89
imp 1351 16798
imp 16799 89
imp 16800 89
imp 4843 16801
imp 16802 89
imp 16803 89
all 16804
imp 16805 89
imp 2553 16806
imp 16807 4876
imp 16808 89
imp 7216 119
imp 16809 16810
all 16811
spec 1735 1 4319
spec 1734 142 16813
spec 16812 127 16814
spec 16790 17 16815
imp 7025 1848
imp 16817 89
imp 16818 89
all 16819
imp 16820 89
imp 16821 3151
imp 16822 89
imp 16823 89
imp 3506 16824
imp 16825 89
imp 16826 89
imp 7010 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
imp 2833 16832
imp 16833 7047
imp 16834 89
imp 2870 9673
imp 16836 89
imp 16837 89
imp 262 16838
imp 16839 89
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
all 16844
imp 16845 89
= 5387 3533
imp 16847 89
all 16848
imp 16849 89
+ 3538 282
= 17 16851
imp 16852 89
all 16853
imp 16854 89
imp 16855 89
imp 16850 16856
imp 16857 89
imp 16858 89
imp 7606 16859
imp 16860 89
imp 16861 89
imp 262 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
imp 7606 3547
imp 16871 89
imp 16872 89
imp 262 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
imp 16881 2351
imp 16870 16882
= 649 5776
imp 16884 89
all 16885
imp 16886 89
+ 5781 142
= 17 16888
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
imp 16887 16893
imp 16894 89
imp 16895 89
imp 7633 16896
imp 16897 89
imp 16898 89
imp 262 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 7644 119
imp 16907 16908
all 16909
spec 1822 282 4319
spec 16910 5 16911
spec 16883 1 16912
mp 16846 16913 4319
mp 2898 16914 4319
subst 16835 5 1 16915 4319
mp 2946 16816 16916
mp 3009 16917 4319
intro 16918
mp 3009 4319 4319
intro 16920
intro 16921
mp 16782 4319 16922
intro 16923
dne 16924
mp 3009 16919 16925
intro 16926
mp 16782 4319 7902
intro 16928
dne 16929
mp 2898 16927 16930
intro 16931
mp 16783 16932 4319
mp 5131 4319 16933
intro 16934
gen 16935
mp 16785 4319 16936
intro 16937
dne 16938
intro 16939
mp 1874 4319 4319
intro 16941
intro 16942
mp 1876 4319 16943
intro 16944
dne 16945
mp 1874 16940 16946
intro 16947
mp 1837 4319 4319
intro 16949
intro 16950
mp 1876 4319 16951
intro 16952
dne 16953
mp 1837 16948 16954
intro 16955
mp 1877 16956 4319
mp 37 4319 16957
intro 16958
gen 16959
mp 1879 4319 16960
intro 16961
dne 16962
intro 16963
intro 16964
gen 16965
gen 16966
gen 16967
gen 16968
mp 1914 16781 16969
intro 16970
= 649 7948
imp 16972 89
all 16973
imp 16974 89
+ 7953 142
= 17 16976
imp 16977 89
all 16978
imp 16979 89
imp 16980 89
imp 16975 16981
imp 16982 89
imp 16983 89
imp 7946 16984
imp 16985 89
imp 16986 89
imp 262 16987
imp 16988 89
imp 16989 89
all 16990
imp 16991 89
imp 16992 89
all 16993
imp 16994 89
imp 7973 119
imp 16995 16996
all 16997
all 16998
imp 1822 16999
all 17000
= 649 249
imp 17002 89
all 17003
imp 17004 89
+ 254 142
= 17 17006
imp 17007 89
all 17008
imp 17009 89
imp 17010 89
imp 17005 17011
imp 17012 89
imp 17013 89
imp 1755 17014
imp 17015 89
imp 17016 89
imp 262 17017
imp 17018 89
imp 17019 89
all 17020
imp 17021 89
imp 17022 89
all 17023
imp 17024 89
imp 1766 119
imp 17025 17026
all 17027
all 17028
ind 1822
spec 1767 5 4319
mp 17025 17031 4319
subst 2351 51 1 7934 17032
intro 17033
intro 17034
gen 17035
gen 17036
mp 17029 17030 17037
= 17 391
imp 17039 89
imp 2053 17040
imp 17041 89
imp 17042 89
all 17043
imp 15706 14876
imp 17045 89
imp 17046 89
imp 262 17047
imp 17048 89
imp 17049 89
all 17050
imp 17051 89
imp 17052 89
all 17053
imp 17054 89
= 5 658
imp 17056 89
imp 1837 17057
imp 17058 89
imp 17059 89
all 17060
imp 17061 89
imp 17055 17062
spec 1806 17 4319
spec 17063 5 17064
mp 16995 17065 4319
= 17 658
imp 17067 89
imp 1837 17068
imp 17069 89
imp 17070 89
all 17071
= 649 14862
imp 17073 89
all 17074
imp 17075 89
+ 14867 142
= 17 17077
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
imp 17076 17082
imp 17083 89
imp 17084 89
imp 15706 17085
imp 17086 89
imp 17087 89
imp 262 17088
imp 17089 89
imp 17090 89
all 17091
imp 17092 89
imp 17093 89
all 17094
imp 17095 89
imp 15801 14822
imp 17097 89
imp 17098 89
imp 262 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
* 650 1
= 5 17108
imp 17109 89
imp 2898 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 17107 17115
spec 1806 127 4319
spec 17116 5 17117
mp 17096 17118 4319
* 650 17
= 17120 1
mp 17067 4319 4319
intro 17122
intro 17123
mp 17069 4319 17124
intro 17125
dne 17126
subst 1665 17 658 17127 12183
= 17120 17108
= 649 1298
imp 17130 89
all 17131
imp 17132 89
+ 1303 142
= 17 17134
imp 17135 89
all 17136
imp 17137 89
imp 17138 89
imp 17133 17139
imp 17140 89
imp 17141 89
imp 1826 17142
imp 17143 89
imp 17144 89
imp 262 17145
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
imp 17150 89
all 17151
imp 17152 89
= 5387 2873
imp 17154 89
all 17155
imp 17156 89
+ 2878 282
= 17 17158
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
imp 17157 17163
imp 17164 89
imp 17165 89
imp 2870 17166
imp 17167 89
imp 17168 89
imp 262 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
all 17175
imp 17176 89
imp 2898 2351
imp 17177 17178
imp 16881 119
imp 7630 17180
all 17181
spec 17182 5 4319
spec 17179 1 17183
= 127 655
imp 17185 89
imp 17153 17186
mp 17153 4319 4319
intro 17188
intro 17189
mp 17187 4319 17190
intro 17191
dne 17192
mp 17153 17184 17193
mp 17069 4319 16951
intro 17195
dne 17196
mp 1837 17194 17197
refl 655
law 17199
subst 17129 5 1 17198 17200
subst 17121 658 17 17128 17201
mp 17185 4319 4319
intro 17203
intro 17204
mp 17187 4319 17205
intro 17206
dne 17207
subst 5132 655 17 17202 17208
mp 5131 4319 17209
intro 17210
gen 17211
mp 17072 17119 17212
intro 17213
dne 17214
mp 37 4319 17215
intro 17216
gen 17217
mp 17044 17066 17218
intro 17219
dne 17220
intro 17221
intro 17222
gen 17223
gen 17224
intro 17225
gen 17226
mp 17001 17038 17227
mp 1823 16971 17228
intro 17229
imp 17044 89
= 127 658
imp 17232 89
imp 1837 17233
imp 17234 89
imp 17235 89
all 17236
imp 17237 89
s 17120
= 7 17239
imp 17240 89
all 17241
imp 17242 89
* 1 17239
+ 17244 5
= 127 17245
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
imp 17243 17250
imp 17251 89
imp 17252 89
all 17253
imp 15869 89
all 17255
imp 17256 89
all 17257
spec 423 5 4319
spec 17258 1 17259
spec 421 127 17260
= 142 17108
imp 17262 89
imp 2898 17263
imp 17264 89
imp 17265 89
all 17266
imp 17267 89
spec 17266 1 4319
= 142 255
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
imp 253 17274
imp 17275 89
= 599 274
imp 17277 89
all 17278
imp 17279 89
imp 17280 89
imp 272 17281
imp 17282 89
= 599 1744
imp 17284 89
all 17285
imp 17286 89
imp 17287 89
imp 1743 17288
imp 17289 89
imp 17283 17290
imp 1180 17291
all 17292
all 17293
= 184 1185
imp 17295 89
all 17296
imp 17297 89
+ 1190 17
= 142 17299
imp 17300 89
all 17301
imp 17302 89
imp 17303 89
imp 17298 17304
imp 17305 89
imp 17306 89
imp 17294 17307
imp 17308 89
imp 17309 89
imp 17276 17310
imp 17311 89
imp 17312 89
all 17313
imp 17314 89
spec 1835 17 4319
= 247 14643
imp 17317 89
all 17318
imp 17319 89
+ 15935 51
= 127 17321
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
imp 17320 17326
imp 17327 89
* 286 142
s 17329
= 1739 17330
imp 17331 89
all 17332
imp 17333 89
* 1 17330
+ 17335 1737
= 282 17336
imp 17337 89
all 17338
imp 17339 89
imp 17340 89
imp 17334 17341
imp 17342 89
imp 834 17343
imp 1011 17344
all 17345
all 17346
imp 17347 17253
imp 17348 89
imp 17349 89
imp 17328 17350
imp 17351 89
spec 17313 5 4319
mp 17328 4319 4319
= 752 2871
imp 17355 89
all 17356
imp 17357 89
= 7 471
imp 17359 89
all 17360
imp 17361 89
* 1 471
+ 17363 5
= 599 17364
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
imp 17362 17369
imp 17370 89
* 15974 282
s 17372
= 16042 17373
imp 17374 89
all 17375
imp 17376 89
* 1 17373
+ 17378 11905
= 599 17379
imp 17380 89
all 17381
imp 17382 89
imp 17383 89
imp 17377 17384
imp 17385 89
imp 17371 17386
imp 17358 17387
* 286 599
s 17389
= 1739 17390
imp 17391 89
all 17392
imp 17393 89
* 1 17390
+ 17395 1737
= 606 17396
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
imp 17394 17401
imp 17402 89
imp 615 17403
imp 14802 17404
all 17405
spec 17406 5 4319
spec 17388 1 17407
= 2556 1296
imp 17409 89
all 17410
imp 17411 89
= 4363 5
imp 17413 89
all 17414
imp 17415 89
imp 17416 6486
imp 11668 17417
spec 16757 599 16758
spec 17418 876 17419
mp 1011 17420 4319
spec 117 599 4319
mp 17412 17421 17422
mp 7943 17408 17423
mp 834 17424 4319
intro 17425
intro 17426
gen 17427
gen 17428
mp 17347 4319 17429
mp 17252 17430 4319
intro 17431
mp 17349 17354 17432
intro 17433
mp 17352 17353 17434
intro 17435
mp 17315 17316 17436
intro 17437
mp 1837 4319 17438
+ 1032 1
* 5423 17
s 17441
= 17440 17442
imp 17443 89
all 17444
imp 17445 89
* 1 17442
+ 17447 1031
= 127 17448
imp 17449 89
all 17450
imp 17451 89
imp 17452 89
imp 17446 17453
imp 17454 89
= 649 17442
imp 17456 89
all 17457
imp 17458 89
+ 17447 142
= 127 17460
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
imp 17459 17465
imp 17466 89
* 5433 127
s 17468
= 5387 17469
imp 17470 89
all 17471
imp 17472 89
* 1 17469
+ 17474 282
= 142 17475
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
imp 17473 17480
imp 17481 89
= 7 17469
imp 17483 89
all 17484
imp 17485 89
+ 17474 5
= 142 17487
imp 17488 89
all 17489
imp 17490 89
imp 17491 89
imp 17486 17492
imp 17493 89
imp 17494 5132
imp 17482 17495
* 14806 142
s 17497
= 184 17498
imp 17499 89
all 17500
imp 17501 89
* 1 17498
+ 17503 17
= 282 17504
imp 17505 89
all 17506
imp 17507 89
imp 17508 89
imp 17502 17509
imp 17510 89
= 7 17498
imp 17512 89
all 17513
imp 17514 89
+ 17503 5
= 282 17516
imp 17517 89
all 17518
imp 17519 89
imp 17520 89
imp 17515 17521
imp 17522 89
imp 17523 119
imp 17511 17524
all 17525
= 184 471
imp 17527 89
all 17528
imp 17529 89
+ 17363 17
= 599 17531
imp 17532 89
all 17533
imp 17534 89
imp 17535 89
imp 17530 17536
imp 17537 89
imp 17371 119
imp 17538 17539
all 17540
all 17541
= 606 549
imp 17543 89
all 17544
imp 17545 89
imp 17546 89
imp 547 17547
imp 17548 89
= 606 704
imp 17550 89
all 17551
imp 17552 89
imp 17553 89
imp 703 17554
imp 17555 89
imp 17556 119
imp 17549 17557
all 17558
all 17559
all 17560
spec 717 17 4319
spec 17561 5 17562
spec 17542 648 17563
spec 17526 127 17564
spec 17496 658 17565
mp 17467 17566 4319
* 876 127
s 17568
= 7 17569
imp 17570 89
all 17571
imp 17572 89
* 1 17569
+ 17574 5
= 142 17575
imp 17576 89
all 17577
imp 17578 89
imp 17579 89
imp 17573 17580
imp 17581 89
+ 1185 1
= 17583 17469
imp 17584 89
all 17585
imp 17586 89
+ 17474 1184
= 142 17588
imp 17589 89
all 17590
imp 17591 89
imp 17592 89
imp 17587 17593
imp 17594 89
imp 17582 17595
imp 5399 17596
imp 7943 17344
all 17598
spec 17599 142 4319
spec 17597 1 17600
mp 5395 17601 5421
mp 17252 17602 4319
mp 17455 17567 17603
mp 17232 17439 17604
intro 17605
mp 17235 17269 17606
intro 17607
mp 17268 4319 17608
intro 17609
gen 17610
mp 17254 17261 17611
intro 17612
dne 17613
intro 17614
mp 995 4319 4319
intro 17616
intro 17617
mp 1772 4319 17618
intro 17619
dne 17620
mp 995 17615 17621
intro 17622
mp 1771 4319 4319
intro 17624
intro 17625
mp 1772 4319 17626
intro 17627
dne 17628
mp 1771 17623 17629
intro 17630
mp 1773 4319 4319
intro 17632
intro 17633
mp 1775 4319 17634
intro 17635
dne 17636
mp 1773 17631 17637
intro 17638
mp 1775 4319 16552
intro 17640
dne 17641
mp 262 17639 17642
intro 17643
mp 1776 17644 4319
mp 17238 4319 17645
intro 17646
gen 17647
mp 1778 4319 17648
intro 17649
dne 17650
mp 17231 4319 17651
intro 17652
gen 17653
mp 1781 4319 17654
intro 17655
dne 17656
intro 17657
gen 17658
gen 17659
mp 1807 17230 17660
intro 17661
= 5 51
= 17 51
= 649 14643
imp 17665 89
all 17666
imp 17667 89
+ 15935 142
= 127 17669
imp 17670 89
all 17671
imp 17672 89
imp 17673 89
imp 17668 17674
imp 17675 89
imp 15943 3677
imp 17676 17677
= 184 14715
imp 17679 89
all 17680
imp 17681 89
+ 15903 17
= 142 17683
imp 17684 89
all 17685
imp 17686 89
imp 17687 89
imp 17682 17688
imp 17689 89
= 7 14715
imp 17691 89
all 17692
imp 17693 89
+ 15903 5
= 142 17695
imp 17696 89
all 17697
imp 17698 89
imp 17699 89
imp 17694 17700
imp 17701 89
imp 17702 119
imp 17690 17703
all 17704
= 599 549
imp 17706 89
all 17707
imp 17708 89
imp 17709 89
imp 547 17710
imp 17711 89
= 599 704
imp 17713 89
all 17714
imp 17715 89
imp 17716 89
imp 703 17717
imp 17718 89
imp 17719 119
imp 17712 17720
all 17721
all 17722
all 17723
spec 717 5 4319
spec 17724 1 17725
spec 715 0 17726
spec 17705 17 17727
spec 17678 51 17728
mp 967 17729 4319
mp 262 17730 4319
intro 17731
mp 967 4319 4319
intro 17733
intro 17734
mp 1756 4319 17735
intro 17736
dne 17737
mp 967 17732 17738
intro 17739
mp 1755 4319 4319
intro 17741
intro 17742
mp 1756 4319 17743
intro 17744
dne 17745
mp 1755 17740 17746
intro 17747
mp 1757 4319 4319
intro 17749
intro 17750
mp 1759 4319 17751
intro 17752
dne 17753
mp 1757 17748 17754
intro 17755
mp 1759 4319 16552
intro 17757
dne 17758
mp 262 17756 17759
intro 17760
mp 1760 17761 4319
mp 17664 4319 17762
intro 17763
gen 17764
mp 1762 4319 17765
intro 17766
dne 17767
mp 17663 4319 17768
intro 17769
gen 17770
mp 1765 4319 17771
intro 17772
dne 17773
intro 17774
gen 17775
mp 1768 17662 17776
intro 17777
mp 1727 4319 4319
intro 17779
intro 17780
mp 1729 4319 17781
intro 17782
dne 17783
mp 1705 17784 4319
subst 5460 1 0 17785 5617
mp 1706 4319 4319
intro 17787
intro 17788
mp 1708 4319 17789
intro 17790
dne 17791
mp 1705 17792 4319
subst 2351 0 1 17786 17793
mp 119 4319 17794
intro 17795
imp 1323 2759
imp 17797 89
imp 17798 89
all 17799
imp 17800 89
imp 2555 1288
imp 1248 17802
imp 17803 89
imp 17801 17804
imp 17805 89
imp 17806 89
imp 2562 17807
imp 17808 89
imp 17809 89
imp 1845 17810
imp 17811 89
imp 17812 89
all 17813
imp 17814 89
imp 1279 2759
imp 17816 89
imp 17817 89
all 17818
imp 17819 89
imp 17820 17804
imp 17821 89
imp 17822 89
imp 6791 17823
imp 17824 89
imp 17825 89
imp 1640 17826
imp 17827 89
imp 17828 89
all 17829
imp 17830 89
imp 17831 2351
imp 17815 17832
imp 5765 1233
imp 4696 6837
imp 17835 89
imp 17836 89
all 17837
imp 17838 89
imp 6818 1598
imp 1552 17840
imp 17841 89
imp 17839 17842
imp 17843 89
imp 17844 89
imp 17834 17845
imp 17846 89
imp 17847 89
imp 4682 17848
imp 17849 89
imp 17850 89
all 17851
imp 17852 89
imp 1586 6837
imp 17854 89
imp 17855 89
all 17856
imp 17857 89
imp 17858 17842
imp 17859 89
imp 17860 89
imp 6835 17861
imp 17862 89
imp 17863 89
imp 1571 17864
imp 17865 89
imp 17866 89
all 17867
imp 17868 89
imp 17869 119
imp 17853 17870
all 17871
imp 2632 1620
imp 17873 89
imp 17874 89
all 17875
imp 17876 89
imp 1387 2642
imp 2542 17878
imp 17879 89
imp 17877 17880
imp 17881 89
imp 17882 89
imp 1351 17883
imp 17884 89
imp 17885 89
imp 2618 17886
imp 17887 89
imp 17888 89
all 17889
imp 17890 89
imp 2793 1620
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
imp 17896 17880
imp 17897 89
imp 17898 89
imp 1641 17899
imp 17900 89
imp 17901 89
imp 2779 17902
imp 17903 89
imp 17904 89
all 17905
imp 17906 89
imp 17907 119
imp 17891 17908
all 17909
all 17910
spec 1662 17 4319
spec 17911 127 17912
spec 17872 5 17913
spec 17833 1 17914
mp 1704 4319 4319
intro 17916
intro 17917
mp 1708 4319 17918
intro 17919
dne 17920
mp 1671 17921 4319
mp 1703 17915 17922
mp 1726 4319 4319
intro 17924
intro 17925
mp 1729 4319 17926
intro 17927
dne 17928
mp 1671 17929 4319
mp 1725 17923 17930
mp 119 4319 17931
intro 17932
mp 1705 17796 17933
intro 17934
dne 17935
intro 17936
intro 17937
gen 17938
gen 17939
gen 17940
gen 17941
mp 1736 17778 17942
intro 17943
imp 4696 1588
imp 17945 89
imp 17946 89
all 17947
imp 17948 89
imp 17949 1601
imp 17950 89
imp 17951 89
imp 1673 17952
imp 17953 89
imp 17954 89
imp 4682 17955
imp 17956 89
imp 17957 89
all 17958
imp 1541 14889
imp 17960 89
imp 17961 89
all 17962
imp 17963 89
imp 13421 89
imp 1553 17965
imp 1552 17966
imp 17967 89
imp 17964 17968
imp 17969 89
imp 17970 89
imp 1510 17971
imp 17972 89
imp 17973 89
imp 1508 17974
imp 17975 89
imp 2593 2759
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
imp 17981 2767
imp 17982 89
imp 17983 89
imp 2562 17984
imp 17985 89
imp 17986 89
imp 2561 17987
imp 17988 89
= 142 127
imp 17989 17990
imp 6790 17991
imp 5765 2554
= 4951 606
imp 17994 89
imp 7122 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
= 4404 142
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
imp 6818 18005
imp 3280 18006
imp 18007 89
imp 18000 18008
imp 18009 89
imp 18010 89
imp 17993 18011
imp 18012 89
imp 18013 89
imp 7106 18014
imp 18015 89
imp 6853 11658
imp 18016 18017
all 18018
imp 8163 5765
imp 7237 8674
imp 18021 89
imp 18022 89
all 18023
imp 18024 89
imp 18025 8682
imp 18026 89
imp 18027 89
imp 18020 18028
imp 18029 89
imp 18030 89
imp 7221 18031
imp 18032 89
imp 14162 11679
imp 18033 18034
all 18035
all 18036
spec 14208 127 14237
spec 18037 5 18038
spec 18019 17 18039
spec 17992 1 18040
mp 17976 18041 4319
mp 17957 18042 4319
mp 5131 4319 18043
intro 18044
gen 18045
mp 17959 4319 18046
intro 18047
dne 18048
mp 37 4319 18049
intro 18050
gen 18051
mp 1638 4319 18052
intro 18053
dne 18054
intro 18055
intro 18056
gen 18057
gen 18058
gen 18059
gen 18060
mp 1663 17944 18061
intro 18062
imp 1507 89
= 8 282
imp 18065 89
all 18066
imp 18067 89
imp 18068 5132
imp 6579 18069
spec 229 127 4319
spec 18070 5 18071
imp 1541 2444
all 18073
imp 18074 1329
imp 1329 18074
imp 18076 89
imp 18075 18077
imp 1586 1587
all 18079
imp 2632 2758
all 18081
imp 4749 2826
all 18083
imp 18084 11863
imp 11863 18084
imp 18086 89
imp 18085 18087
imp 18088 89
imp 2642 18089
imp 18082 18090
imp 2555 18091
imp 2542 18092
imp 4497 6836
all 18094
imp 7122 2546
all 18096
= 1503 17
imp 18098 89
all 18099
imp 18100 89
imp 18097 18101
imp 18101 18097
imp 18103 89
imp 18102 18104
imp 18105 89
imp 4409 18106
imp 18095 18107
imp 6818 18108
imp 3280 18109
all 18110
imp 5475 1280
all 18112
imp 7237 584
all 18114
= 2556 17
imp 18116 89
all 18117
imp 18118 89
imp 18115 18119
imp 18119 18115
imp 18121 89
imp 18120 18122
imp 18123 89
imp 3343 18124
imp 18113 18125
imp 1234 18126
imp 3337 18127
all 18128
all 18129
imp 5522 1280
all 18131
imp 7320 584
all 18133
imp 18134 1329
imp 1329 18134
imp 18136 89
imp 18135 18137
imp 18138 89
imp 3573 18139
imp 18132 18140
imp 1234 18141
imp 3567 18142
all 18143
all 18144
all 18145
spec 1342 282 4319
spec 18146 127 18147
spec 18130 142 18148
spec 18111 5 18149
spec 18093 1 18150
= 2556 5
imp 18152 89
all 18153
imp 18154 89
imp 18155 89
imp 18156 11652
spec 646 282 4319
spec 18157 51 18158
mp 18064 18159 4319
mp 1552 18151 18160
mp 1553 18161 4319
imp 2775 18082
imp 6853 18095
all 18164
imp 5475 1418
imp 18166 89
imp 18167 89
all 18168
imp 18169 89
imp 1234 3343
imp 3337 18171
imp 18172 89
imp 18170 18173
imp 18174 89
imp 18175 89
imp 1417 18176
imp 18177 89
imp 18178 89
imp 5461 18179
imp 18180 89
imp 18181 18113
all 18182
all 18183
spec 1449 282 4319
spec 18184 142 18185
spec 18165 5 18186
spec 18163 1 18187
mp 1609 18188 4319
mp 18080 18162 18189
imp 2775 2766
imp 6853 6844
all 18192
imp 18181 18172
all 18194
all 18195
spec 1454 282 4319
spec 18196 142 18197
spec 18193 5 18198
spec 18191 1 18199
mp 1609 18200 4319
mp 1552 18201 18160
mp 1553 18202 4319
mp 1598 18190 18203
mp 18075 4319 4319
intro 18205
intro 18206
mp 18078 18204 18207
intro 18208
dne 18209
imp 14146 18084
imp 4497 2546
all 18212
imp 6853 18213
all 18214
imp 5475 584
all 18216
imp 18181 18217
all 18218
all 18219
spec 1461 282 4319
spec 18220 142 18221
spec 18215 127 18222
spec 18211 17 18223
mp 1570 18224 4319
mp 18074 18210 18225
mp 1329 18072 18226
imp 1586 2444
all 18228
imp 18229 10873
imp 10873 18229
imp 18231 89
imp 18230 18232
imp 1541 1542
all 18234
imp 4749 2758
all 18236
imp 2632 2826
all 18238
imp 18239 11859
imp 11859 18239
imp 18241 89
imp 18240 18242
imp 18243 89
imp 2642 18244
imp 18237 18245
imp 2555 18246
imp 2542 18247
imp 4398 2546
all 18249
imp 18250 1329
imp 1329 18250
imp 18252 89
imp 18251 18253
imp 18254 89
imp 4409 18255
imp 18095 18256
imp 6818 18257
imp 3280 18258
all 18259
imp 3421 584
all 18261
imp 18262 6575
imp 6575 18262
imp 18264 89
imp 18263 18265
imp 18266 89
imp 3343 18267
imp 18113 18268
imp 1234 18269
imp 3337 18270
all 18271
all 18272
spec 18146 5 18147
spec 18273 142 18274
spec 18260 127 18275
spec 18248 17 18276
mp 1552 18277 18160
mp 1553 18278 4319
imp 14146 18237
spec 18165 127 18186
spec 18280 17 18281
mp 1570 18282 4319
mp 18235 18279 18283
imp 14146 2766
spec 18193 127 18198
spec 18285 17 18286
mp 1570 18287 4319
mp 1552 18288 18160
mp 1553 18289 4319
mp 1559 18284 18290
mp 18230 4319 4319
intro 18292
intro 18293
mp 18233 18291 18294
intro 18295
dne 18296
imp 2775 18239
spec 18215 5 18222
spec 18298 1 18299
mp 1609 18300 4319
mp 18229 18297 18301
mp 10873 18227 18302
mp 1610 4319 18303
intro 18304
imp 1586 1471
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
imp 1481 1598
imp 1552 18311
imp 18312 89
imp 18310 18313
imp 18314 89
imp 18315 89
imp 1469 18316
imp 18317 89
imp 18318 89
imp 1571 18319
imp 18320 89
imp 1468 1233
imp 2632 1471
imp 18323 89
imp 18324 89
all 18325
imp 18326 89
imp 1481 2642
imp 2542 18328
imp 18329 89
imp 18327 18330
imp 18331 89
imp 18332 89
imp 18322 18333
imp 18334 89
imp 18335 89
imp 2618 18336
imp 18337 89
imp 18338 1233
imp 4497 1471
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
imp 1481 4409
imp 3280 18345
imp 18346 89
imp 18344 18347
imp 18348 89
imp 18349 89
imp 1469 18350
imp 18351 89
imp 18352 89
imp 4483 18353
imp 18354 89
imp 18355 1415
all 18356
spec 1496 282 4319
spec 18357 5 18358
spec 18339 1 18359
imp 206 1233
= 1379 5
imp 18362 89
imp 2632 18363
imp 18364 89
imp 18365 89
all 18366
imp 18367 89
imp 207 2606
imp 2542 18369
imp 18370 89
imp 18368 18371
imp 18372 89
imp 18373 89
imp 18361 18374
imp 18375 89
imp 18376 89
imp 2618 18377
imp 18378 89
subst 18379 142 0 4319 4319
mp 18321 18360 18380
subst 2003 5 0 18381 5457
imp 1468 1350
imp 10749 89
imp 1541 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 1481 1559
imp 1552 18390
imp 18391 89
imp 18389 18392
imp 18393 89
imp 18394 89
imp 18383 18395
imp 18396 89
imp 18397 89
imp 1508 18398
imp 18399 89
imp 1468 1509
imp 4749 1471
imp 18402 89
imp 18403 89
all 18404
imp 18405 89
imp 18406 18330
imp 18407 89
imp 18408 89
imp 18401 18409
imp 18410 89
imp 18411 89
imp 4735 18412
imp 18413 89
imp 18414 1509
spec 18357 127 18358
spec 18415 17 18416
imp 206 1509
= 4951 5
imp 18419 89
imp 4749 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
= 2601 142
imp 18426 89
all 18427
imp 18428 89
imp 18429 89
imp 207 18430
imp 2542 18431
imp 18432 89
imp 18425 18433
imp 18434 89
imp 18435 89
imp 18418 18436
imp 18437 89
imp 18438 89
imp 4735 18439
imp 18440 89
subst 18441 142 0 4319 4319
mp 18400 18417 18442
subst 5132 0 5 18382 18443
mp 1610 4319 18444
intro 18445
mp 1553 18305 18446
intro 18447
dne 18448
mp 1610 4319 18449
intro 18450
imp 2775 2618
imp 6853 4483
all 18453
imp 18181 5461
all 18455
all 18456
spec 1501 282 4319
spec 18457 142 18458
spec 18454 5 18459
spec 18452 1 18460
mp 1609 18461 4319
mp 1507 18462 4319
subst 2003 5 0 18463 5457
imp 14146 4735
spec 18454 127 18459
spec 18465 17 18466
mp 1570 18467 4319
mp 1507 18468 4319
subst 5132 0 5 18464 18469
mp 1610 4319 18470
intro 18471
mp 18064 18451 18472
intro 18473
dne 18474
intro 18475
intro 18476
gen 18477
gen 18478
gen 18479
gen 18480
gen 18481
gen 18482
mp 1618 18063 18483
intro 18484
mp 1414 4319 4319
intro 18486
mp 1435 4319 4319
intro 18488
intro 18489
mp 1437 4319 18490
intro 18491
dne 18492
mp 1435 18487 18493
intro 18494
mp 1423 4319 4319
intro 18496
intro 18497
mp 1437 4319 18498
intro 18499
dne 18500
mp 1423 18495 18501
intro 18502
mp 1438 4319 4319
intro 18504
intro 18505
mp 1440 4319 18506
intro 18507
dne 18508
mp 1438 18503 18509
intro 18510
mp 1440 4319 15151
intro 18512
dne 18513
mp 1417 18511 18514
intro 18515
mp 1441 4319 4319
intro 18517
intro 18518
mp 1443 4319 18519
intro 18520
dne 18521
mp 1441 18516 18522
intro 18523
mp 1416 4319 4319
intro 18525
intro 18526
mp 1443 4319 18527
intro 18528
dne 18529
mp 1416 18524 18530
intro 18531
mp 1444 18532 4319
intro 18533
intro 18534
gen 18535
gen 18536
gen 18537
gen 18538
mp 1502 18485 18539
intro 18540
mp 1468 4319 6600
intro 18542
mp 1484 4319 4319
intro 18544
intro 18545
mp 1486 4319 18546
intro 18547
dne 18548
mp 1484 18543 18549
intro 18550
mp 1476 4319 4319
intro 18552
intro 18553
mp 1486 4319 18554
intro 18555
dne 18556
mp 1476 18551 18557
intro 18558
mp 1487 4319 4319
intro 18560
intro 18561
mp 1489 4319 18562
intro 18563
dne 18564
mp 1487 18559 18565
intro 18566
mp 1469 4319 4319
intro 18568
intro 18569
mp 1489 4319 18570
intro 18571
dne 18572
mp 1469 18567 18573
intro 18574
mp 1490 4319 4319
intro 18576
intro 18577
mp 1492 4319 18578
intro 18579
dne 18580
mp 1490 18575 18581
intro 18582
mp 1467 4319 4319
intro 18584
intro 18585
mp 1492 4319 18586
intro 18587
dne 18588
mp 1467 18583 18589
intro 18590
mp 1493 18591 4319
intro 18592
gen 18593
gen 18594
gen 18595
mp 1497 18541 18596
intro 18597
spec 582 5 4319
imp 1378 1380
imp 1570 18600
imp 4749 2595
imp 18602 89
imp 18603 89
all 18604
imp 18605 89
imp 18606 2609
imp 18607 89
imp 18608 89
imp 6767 18609
imp 18610 89
imp 18611 89
imp 4735 18612
imp 18613 89
imp 1541 1587
imp 18614 18615
all 18616
imp 4857 8650
imp 18618 89
imp 18619 89
all 18620
imp 18621 89
imp 18622 8663
imp 18623 89
imp 18624 89
imp 17834 18625
imp 18626 89
imp 18627 89
imp 4843 18628
imp 18629 89
imp 2793 2758
imp 18630 18631
all 18632
all 18633
imp 3328 1381
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
= 3338 17
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
imp 1387 18644
imp 3337 18645
imp 18646 89
imp 18639 18647
imp 18648 89
imp 18649 89
imp 1351 18650
imp 18651 89
imp 18652 89
imp 3297 18653
imp 18654 89
imp 4497 1280
imp 18655 18656
all 18657
all 18658
all 18659
spec 1409 142 4319
spec 18660 127 18661
spec 18634 17 18662
spec 18617 5 18663
spec 18601 1 18664
mp 1403 18665 4319
mp 1224 18666 4319
mp 1280 18599 18667
intro 18668
intro 18669
gen 18670
intro 18671
gen 18672
gen 18673
gen 18674
gen 18675
mp 1462 18598 18676
intro 18677
mp 1427 4319 4319
mp 1234 18679 4319
intro 18680
mp 1435 18681 18493
intro 18682
mp 1423 18683 18501
intro 18684
mp 1438 18685 18509
intro 18686
mp 1417 18687 18514
intro 18688
mp 1441 18689 18522
intro 18690
mp 1416 18691 18530
intro 18692
mp 1444 18693 4319
intro 18694
intro 18695
intro 18696
gen 18697
gen 18698
gen 18699
gen 18700
mp 1455 18678 18701
intro 18702
intro 18667
gen 18704
intro 18705
gen 18706
gen 18707
gen 18708
gen 18709
mp 1450 18703 18710
intro 18711
= 9809 142
imp 1354 1199
imp 18714 89
imp 18715 89
imp 262 18716
imp 18717 89
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
all 18722
imp 18723 89
imp 1530 17142
imp 18725 89
imp 18726 89
imp 262 18727
imp 18728 89
imp 18729 89
all 18730
imp 18731 89
imp 18732 89
all 18733
imp 18734 89
imp 1541 119
imp 18735 18736
imp 4738 9673
imp 18738 89
imp 18739 89
imp 262 18740
imp 18741 89
imp 18742 89
all 18743
imp 18744 89
imp 18745 89
all 18746
imp 18747 89
imp 4749 119
imp 18748 18749
all 18750
imp 4486 1082
imp 18752 89
imp 18753 89
imp 262 18754
imp 18755 89
imp 18756 89
all 18757
imp 18758 89
imp 18759 89
all 18760
imp 18761 89
imp 4497 119
imp 18762 18763
all 18764
all 18765
spec 1098 282 4319
spec 18766 127 18767
spec 18751 1 18768
spec 18737 5 18769
mp 1378 18770 4319
mp 18724 18771 4319
subst 1542 1 5 18772 4319
intro 18773
mp 1380 4319 4319
intro 18775
intro 18776
mp 1382 4319 18777
intro 18778
dne 18779
mp 1380 18774 18780
intro 18781
mp 1378 4319 4319
intro 18783
intro 18784
mp 1382 4319 18785
intro 18786
dne 18787
mp 1378 18782 18788
intro 18789
mp 1383 18790 4319
mp 18713 4319 18791
intro 18792
gen 18793
mp 1385 4319 18794
intro 18795
dne 18796
intro 18797
mp 1394 4319 4319
intro 18799
intro 18800
mp 1396 4319 18801
intro 18802
dne 18803
mp 1394 18798 18804
intro 18805
mp 1386 4319 4319
intro 18807
intro 18808
mp 1396 4319 18809
intro 18810
dne 18811
mp 1386 18806 18812
intro 18813
mp 1397 4319 4319
intro 18815
intro 18816
mp 1399 4319 18817
intro 18818
dne 18819
mp 1397 18814 18820
intro 18821
mp 1351 4319 4319
intro 18823
intro 18824
mp 1399 4319 18825
intro 18826
dne 18827
mp 1351 18822 18828
intro 18829
mp 1400 4319 4319
intro 18831
intro 18832
mp 1402 4319 18833
intro 18834
dne 18835
mp 1400 18830 18836
intro 18837
mp 1349 4319 4319
intro 18839
intro 18840
mp 1402 4319 18841
intro 18842
dne 18843
mp 1349 18838 18844
intro 18845
mp 1403 18846 4319
intro 18847
intro 18848
gen 18849
gen 18850
gen 18851
gen 18852
gen 18853
mp 1410 18712 18854
intro 18855
imp 1279 89
all 18857
imp 770 1527
all 18859
all 18860
imp 18861 864
imp 18862 89
imp 18863 89
imp 262 18864
imp 18865 89
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
spec 922 142 4319
spec 18875 5 18876
imp 2921 89
all 18878
imp 770 2579
all 18880
all 18881
imp 18882 864
imp 18883 89
imp 18884 89
imp 262 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
all 18894
imp 18895 89
spec 922 282 4319
spec 18896 142 18897
= 12835 282
imp 18899 89
all 18900
imp 18901 89
= 12835 2464
imp 18903 89
all 18904
imp 18905 89
* 13000 1
= 18907 163
imp 18908 89
all 18909
imp 18910 89
imp 18911 4408
imp 1234 18912
* 161 1
= 18914 2242
imp 18915 89
all 18916
imp 18917 89
imp 18918 927
imp 1387 18919
all 18920
spec 1243 5 4319
spec 18921 599 18922
spec 18913 17 18923
subst 10748 9809 142 4319 10753
subst 11872 9809 0 10751 18925
mp 1509 4319 18926
intro 18927
mp 1854 18924 18928
= 18907 5
imp 18930 89
all 18931
imp 18932 89
subst 18933 142 9809 18925 4319
mp 18906 18929 18934
mp 6778 4319 18935
intro 18936
= 12835 5
imp 18938 89
all 18939
imp 18940 89
= 18907 17
imp 18942 89
all 18943
imp 18944 89
imp 927 18933
imp 18945 18946
* 13177 1
= 18948 17
imp 18949 89
all 18950
imp 18951 89
= 18948 5
imp 18953 89
all 18954
imp 18955 89
imp 927 18956
imp 18952 18957
all 18958
spec 935 937 4319
spec 18959 1 18960
spec 18947 142 18961
imp 14857 1527
all 18963
all 18964
s 13177
+ 18966 1
= 18967 14862
imp 18968 89
all 18969
imp 18970 89
+ 14867 13177
= 17 18972
imp 18973 89
all 18974
imp 18975 89
imp 18976 89
imp 18971 18977
imp 18978 89
imp 18979 89
imp 18965 18980
imp 18981 89
imp 18982 89
imp 262 18983
imp 18984 89
imp 18985 89
all 18986
imp 18987 89
imp 18988 89
all 18989
imp 18990 89
= 649 599
imp 18992 89
all 18993
imp 18994 89
imp 14802 2579
all 18996
all 18997
* 282 1249
s 18999
+ 19000 1
= 19001 14808
imp 19002 89
all 19003
imp 19004 89
+ 14813 18999
= 17 19006
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
imp 19005 19011
imp 19012 89
imp 19013 89
imp 18998 19014
imp 19015 89
imp 19016 89
imp 262 19017
imp 19018 89
imp 19019 89
all 19020
imp 19021 89
imp 19022 89
all 19023
imp 19024 89
imp 7025 18933
imp 19025 19026
imp 5391 19027
= 3886 777
imp 19029 89
all 19030
imp 19031 89
imp 2957 4384
all 19033
all 19034
= 649 2963
imp 19036 89
all 19037
imp 19038 89
+ 2968 142
= 17 19040
imp 19041 89
all 19042
imp 19043 89
imp 19044 89
imp 19039 19045
imp 19046 89
imp 19047 89
imp 19035 19048
imp 19049 89
imp 19050 89
imp 262 19051
imp 19052 89
imp 19053 89
all 19054
imp 19055 89
imp 19056 89
all 19057
imp 19058 89
imp 5771 4384
all 19060
all 19061
imp 19062 5790
imp 19063 89
imp 19064 89
imp 262 19065
imp 19066 89
imp 19067 89
all 19068
imp 19069 89
imp 19070 89
all 19071
imp 19072 89
imp 19073 927
imp 19059 19074
imp 19032 19075
all 19076
imp 6966 3314
all 19078
all 19079
= 649 6972
imp 19081 89
all 19082
imp 19083 89
+ 6977 142
= 17 19085
imp 19086 89
all 19087
imp 19088 89
imp 19089 89
imp 19084 19090
imp 19091 89
imp 19092 89
imp 19080 19093
imp 19094 89
imp 19095 89
imp 262 19096
imp 19097 89
imp 19098 89
all 19099
imp 19100 89
imp 19101 89
all 19102
imp 19103 89
imp 5475 927
imp 19104 19105
imp 15591 19106
all 19107
all 19108
imp 3638 1199
imp 19110 89
imp 19111 89
imp 262 19112
imp 19113 89
imp 19114 89
all 19115
imp 19116 89
imp 19117 89
all 19118
imp 19119 89
imp 5522 927
imp 19120 19121
imp 147 19122
all 19123
all 19124
all 19125
spec 1231 599 4319
spec 19126 386 19127
spec 19109 282 19128
spec 19077 937 19129
spec 19028 1 19130
= 1503 142
imp 19132 89
all 19133
imp 19134 89
imp 19135 89
spec 18157 127 18158
mp 19136 19137 4319
mp 18995 19131 19138
imp 4685 1199
imp 19140 89
imp 19141 89
imp 262 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
= 14954 14808
imp 19151 89
all 19152
imp 19153 89
+ 14813 14952
= 17 19155
imp 19156 89
all 19157
imp 19158 89
imp 19159 89
imp 19154 19160
imp 19161 89
imp 19162 89
imp 18998 19163
imp 19164 89
imp 19165 89
imp 262 19166
imp 19167 89
imp 19168 89
all 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
imp 2593 19174
spec 15025 127 15026
spec 19175 5 19176
mp 19150 19177 4319
mp 18991 19139 19178
mp 2921 19179 4319
mp 18941 18962 19180
imp 7025 2444
spec 19182 1 4319
mp 2921 19183 4319
mp 455 19181 19184
mp 18902 18937 19185
intro 19186
imp 2593 1542
spec 19188 5 4319
mp 19150 19189 4319
mp 18713 19187 19190
mp 89 4319 19191
intro 19192
gen 19193
mp 18879 18898 19194
intro 19195
dne 19196
mp 89 4319 19197
intro 19198
gen 19199
mp 18858 18877 19200
intro 19201
dne 19202
intro 19203
dne 19204
intro 19205
mp 1330 4319 19206
imp 4696 89
all 19208
spec 18896 17 18897
imp 927 1432
imp 13483 19211
all 19212
spec 935 5 4319
spec 19213 1 19214
spec 933 142 19215
imp 2910 9673
imp 19217 89
imp 19218 89
imp 262 19219
imp 19220 89
imp 19221 89
all 19222
imp 19223 89
imp 19224 89
all 19225
imp 19226 89
= 2556 282
imp 19228 89
all 19229
imp 19230 89
imp 7014 16859
imp 19232 89
imp 19233 89
imp 262 19234
imp 19235 89
imp 19236 89
all 19237
imp 19238 89
imp 19239 89
all 19240
imp 19241 89
imp 2593 931
imp 19242 19243
imp 19231 19244
= 4363 599
imp 19246 89
all 19247
imp 19248 89
imp 19062 16896
imp 19250 89
imp 19251 89
imp 262 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
imp 19257 89
all 19258
imp 19259 89
imp 7167 927
imp 19260 19261
imp 19249 19262
all 19263
= 3292 127
imp 19265 89
all 19266
imp 19267 89
= 184 3449
imp 19269 89
all 19270
imp 19271 89
imp 19272 3314
all 19273
all 19274
* 6962 5
s 19276
= 649 19277
imp 19278 89
all 19279
imp 19280 89
* 1 19277
+ 19282 142
= 17 19283
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
imp 19281 19288
imp 19289 89
imp 19290 89
imp 19275 19291
imp 19292 89
imp 19293 89
imp 262 19294
imp 19295 89
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
all 19300
imp 19301 89
imp 19302 19105
imp 19268 19303
all 19304
all 19305
spec 19126 282 19127
spec 19306 127 19307
spec 19264 5 19308
spec 19245 1 19309
mp 19135 19310 4319
mp 19227 19311 4319
mp 4696 19312 4319
mp 927 19216 19313
spec 453 17 4319
spec 19188 1 4319
mp 4696 19316 4319
mp 1380 19315 19317
intro 19318
mp 455 19314 19319
mp 12301 4319 19320
intro 19321
gen 19322
mp 19209 19210 19323
intro 19324
dne 19325
intro 19326
gen 19327
intro 19328
mp 1331 19207 19329
intro 19330
intro 19331
intro 19332
intro 19333
intro 19334
gen 19335
gen 19336
gen 19337
gen 19338
gen 19339
mp 1343 18856 19340
intro 19341
spec 343 1 4319
= 142 208
imp 19344 89
all 19345
spec 213 127 4319
mp 1387 19347 4319
= 163 17
* 163 208
= 19350 235
* 161 208
* 127 208
= 19352 19353
= 161 127
imp 19354 19355
* 1138 208
= 19357 236
= 1138 5
imp 19358 19359
all 19360
spec 244 163 4319
spec 19361 17 19362
spec 19356 1 19363
= 18914 341
* 161 282
= 19366 1
* 2657 17
= 19368 1
= 1283 12056
spec 66 142 4319
spec 19370 17 19371
subst 19369 161 2459 19372 4319
= 1 19368
* 10576 17
= 19375 1
* 142 2454
= 19377 1
* 9783 142
spec 9882 142 9883
= 19366 12056
refl 10804
law 19382
subst 19381 163 9783 15361 19383
= 1 19366
* 142 70
= 18914 19386
spec 9869 5 9870
spec 19387 142 19388
subst 19385 10804 10795 19389 19383
subst 19378 10804 19379 19384 19390
subst 19378 19379 9805 19380 19391
* 142 10642
= 19393 1428
spec 19370 5 19371
refl 10818
law 19396
subst 19394 2242 9849 19395 19397
* 10576 1
* 142 1283
= 19399 19400
spec 9869 142 9870
spec 19401 5 19402
subst 19376 10818 10795 19398 19403
subst 19376 10795 9805 19392 19404
= 19368 1379
spec 19370 127 19371
refl 10778
law 19408
subst 19406 2336 9804 19407 19409
subst 19369 10792 9805 19405 19410
subst 19374 10778 9805 19411 19409
subst 19367 19379 9805 19380 19384
subst 19367 9805 10778 19412 19413
subst 19367 10778 2459 19373 19414
subst 19365 142 208 4319 19415
mp 19351 19364 19416
mp 19349 4319 19417
intro 19418
gen 19419
mp 19346 19348 19420
intro 19421
dne 19422
mp 924 19343 19423
intro 19424
mp 345 4319 19425
intro 19426
gen 19427
mp 1238 4319 19428
intro 19429
dne 19430
intro 19431
intro 19432
gen 19433
gen 19434
gen 19435
mp 1244 19342 19436
intro 19437
spec 18896 1 18897
= 5387 1298
imp 19440 89
all 19441
imp 19442 89
+ 1303 282
= 17 19444
imp 19445 89
all 19446
imp 19447 89
imp 19448 89
imp 19443 19449
imp 19450 89
imp 19451 89
imp 1530 19452
imp 19453 89
imp 19454 89
imp 262 19455
imp 19456 89
imp 19457 89
all 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
= 9629 1298
imp 19464 89
all 19465
imp 19466 89
+ 1303 9627
= 17 19468
imp 19469 89
all 19470
imp 19471 89
imp 19472 89
imp 19467 19473
imp 19474 89
imp 19475 89
imp 1530 19476
imp 19477 89
imp 19478 89
imp 262 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
s 15079
+ 19488 1
= 19489 2873
imp 19490 89
all 19491
imp 19492 89
+ 2878 15079
= 17 19494
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
imp 19493 19499
imp 19500 89
imp 19501 89
imp 4738 19502
imp 19503 89
imp 19504 89
imp 262 19505
imp 19506 89
imp 19507 89
all 19508
imp 19509 89
imp 19510 89
all 19511
imp 19512 89
imp 4749 13437
imp 19513 19514
imp 7111 7619
imp 19516 89
imp 19517 89
imp 262 19518
imp 19519 89
imp 19520 89
all 19521
imp 19522 89
imp 19523 89
all 19524
imp 19525 89
imp 7122 119
imp 19526 19527
all 19528
imp 5464 1082
imp 19530 89
imp 19531 89
imp 262 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
imp 5475 119
imp 19540 19541
all 19542
all 19543
spec 1098 599 4319
spec 19544 142 19545
spec 19529 341 19546
spec 19515 17 19547
imp 598 2579
all 19549
all 19550
= 19489 16041
imp 19552 89
all 19553
imp 19554 89
* 1 16041
+ 19556 15079
= 17 19557
imp 19558 89
all 19559
imp 19560 89
imp 19561 89
imp 19555 19562
imp 19563 89
imp 19564 89
imp 19551 19565
imp 19566 89
imp 19567 89
imp 262 19568
imp 19569 89
imp 19570 89
all 19571
imp 19572 89
imp 19573 89
all 19574
imp 19575 89
+ 1511 606
= 184 19577
imp 19578 89
all 19579
imp 19580 89
imp 19581 2579
all 19582
all 19583
s 12638
+ 19585 1
+ 810 282
s 19587
* 19588 5
s 19589
= 19586 19590
imp 19591 89
all 19592
imp 19593 89
* 1 19590
+ 19595 12638
= 17 19596
imp 19597 89
all 19598
imp 19599 89
imp 19600 89
imp 19594 19601
imp 19602 89
imp 19603 89
imp 19584 19604
imp 19605 89
imp 19606 89
imp 262 19607
imp 19608 89
imp 19609 89
all 19610
imp 19611 89
imp 19612 89
all 19613
imp 19614 89
imp 2793 19615
imp 9623 4384
all 19617
all 19618
s 11690
+ 19620 1
= 19621 9633
imp 19622 89
all 19623
imp 19624 89
+ 9638 11690
= 17 19626
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
imp 19625 19631
imp 19632 89
imp 19633 89
imp 19619 19634
imp 19635 89
imp 19636 89
imp 262 19637
imp 19638 89
imp 19639 89
all 19640
imp 19641 89
imp 19642 89
all 19643
imp 19644 89
imp 14993 19645
all 19646
= 3886 2873
imp 19648 89
all 19649
imp 19650 89
+ 2878 599
= 17 19652
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
imp 19651 19657
imp 19658 89
imp 19659 89
imp 2910 19660
imp 19661 89
imp 19662 89
imp 262 19663
imp 19664 89
imp 19665 89
all 19666
imp 19667 89
imp 19668 89
all 19669
imp 19670 89
imp 770 3314
all 19672
all 19673
imp 19674 864
imp 19675 89
imp 19676 89
imp 262 19677
imp 19678 89
imp 19679 89
all 19680
imp 19681 89
imp 19682 89
all 19683
imp 19684 89
imp 9703 3314
all 19686
all 19687
imp 19688 9724
imp 19689 89
imp 19690 89
imp 262 19691
imp 19692 89
imp 19693 89
all 19694
imp 19695 89
imp 19696 89
all 19697
imp 19698 89
imp 19685 19699
all 19700
all 19701
imp 7025 19702
imp 1134 3527
all 19704
all 19705
imp 19706 1158
imp 19707 89
imp 19708 89
imp 262 19709
imp 19710 89
imp 19711 89
all 19712
imp 19713 89
imp 19714 89
all 19715
imp 19716 89
imp 9618 19717
all 19718
all 19719
imp 14993 19720
all 19721
spec 1175 599 4319
spec 19722 282 19723
spec 19703 127 19724
mp 19671 19725 4319
spec 19647 5 19726
spec 19616 1 19727
mp 18872 19728 4319
subst 19576 562 142 4319 19729
mp 19487 19548 19730
mp 19463 19731 4319
= 341 341
= 1428 2242
imp 19734 89
spec 19735 1 4319
mp 19733 19736 10705
intro 19737
subst 1287 341 17 19732 19738
mp 2268 4319 19739
intro 19740
gen 19741
mp 18874 19439 19742
intro 19743
dne 19744
mp 345 4319 19745
intro 19746
gen 19747
mp 146 4319 19748
intro 19749
dne 19750
intro 19751
intro 19752
intro 19753
gen 19754
gen 19755
gen 19756
gen 19757
gen 19758
mp 1232 19438 19759
intro 19760
imp 880 1115
all 19762
all 19763
imp 19764 996
imp 19765 89
imp 19766 89
imp 262 19767
imp 19768 89
imp 19769 89
all 19770
imp 19771 89
imp 19772 89
all 19773
imp 19774 89
+ 777 876
= 184 19776
imp 19777 89
all 19778
imp 19779 89
imp 19780 1115
all 19781
all 19782
+ 599 648
s 19784
* 19785 5
s 19786
= 1140 19787
imp 19788 89
all 19789
imp 19790 89
* 1 19787
+ 19792 1138
= 17 19793
imp 19794 89
all 19795
imp 19796 89
imp 19797 89
imp 19791 19798
imp 19799 89
imp 19800 89
imp 19783 19801
imp 19802 89
imp 19803 89
imp 262 19804
imp 19805 89
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 19775 19812
all 19813
imp 1171 19814
all 19815
+ 606 0
= 184 19817
imp 19818 89
all 19819
imp 19820 89
imp 19821 1027
all 19822
all 19823
* 6380 5
s 19825
= 9549 19826
imp 19827 89
all 19828
imp 19829 89
* 1 19826
+ 19831 2336
= 17 19832
imp 19833 89
all 19834
imp 19835 89
imp 19836 89
imp 19830 19837
imp 19838 89
imp 19839 89
imp 19824 19840
imp 19841 89
imp 19842 89
imp 262 19843
imp 19844 89
imp 19845 89
all 19846
imp 19847 89
imp 19848 89
all 19849
imp 19850 89
imp 14535 19851
all 19852
ind 1171
+ 777 0
= 184 19855
imp 19856 89
all 19857
imp 19858 89
imp 19859 1115
all 19860
all 19861
+ 599 0
s 19863
* 19864 5
s 19865
= 752 19866
imp 19867 89
all 19868
imp 19869 89
* 1 19866
+ 19871 127
= 17 19872
imp 19873 89
all 19874
imp 19875 89
imp 19876 89
imp 19870 19877
imp 19878 89
imp 19879 89
imp 19862 19880
imp 19881 89
imp 19882 89
imp 262 19883
imp 19884 89
imp 19885 89
all 19886
imp 19887 89
imp 19888 89
all 19889
imp 19890 89
= 1 69
imp 6716 980
spec 982 127 4319
spec 19893 1 19894
mp 14535 19895 4319
subst 5460 1 51 19896 5617
spec 53 5 4319
subst 10911 51 1 19897 19898
refl 59
law 19900
subst 19892 59 5 19899 19901
imp 598 1115
all 19903
all 19904
= 5387 16041
imp 19906 89
all 19907
imp 19908 89
+ 19556 282
= 17 19910
imp 19911 89
all 19912
imp 19913 89
imp 19914 89
imp 19909 19915
imp 19916 89
imp 19917 89
imp 19905 19918
imp 19919 89
imp 19920 89
imp 262 19921
imp 19922 89
imp 19923 89
all 19924
imp 19925 89
imp 19926 89
all 19927
imp 19928 89
+ 17 0
= 1 11366
refl 19930
law 19932
subst 19931 19930 17 5620 19933
subst 19929 17 19930 19934 4319
subst 19891 5 59 19902 19935
intro 19936
gen 19937
mp 19853 19854 19938
= 5 12056
imp 19940 89
imp 1279 19941
imp 19942 89
imp 19943 89
all 19944
imp 7943 1265
all 19946
all 19947
imp 19948 7962
imp 19949 89
imp 19950 89
imp 262 19951
imp 19952 89
imp 19953 89
all 19954
imp 19955 89
imp 19956 89
all 19957
imp 19958 89
= 5 12672
imp 19960 89
imp 4696 19961
imp 19962 89
imp 19963 89
all 19964
imp 19965 89
imp 19959 19966
imp 880 1527
all 19968
all 19969
imp 19970 996
imp 19971 89
imp 19972 89
imp 262 19973
imp 19974 89
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
all 19979
imp 19980 89
= 5 6327
imp 19982 89
imp 2793 19983
imp 19984 89
imp 19985 89
all 19986
imp 19987 89
imp 19981 19988
all 19989
spec 1068 142 4319
spec 19990 5 19991
spec 19967 1 19992
mp 19775 19993 4319
+ 810 1296
= 184 19995
imp 19996 89
all 19997
imp 19998 89
imp 19999 1265
all 20000
all 20001
+ 606 650
s 20003
* 20004 5
s 20005
= 15305 20006
imp 20007 89
all 20008
imp 20009 89
* 1 20006
+ 20011 15303
= 17 20012
imp 20013 89
all 20014
imp 20015 89
imp 20016 89
imp 20010 20017
imp 20018 89
imp 20019 89
imp 20002 20020
imp 20021 89
imp 20022 89
imp 262 20023
imp 20024 89
imp 20025 89
all 20026
imp 20027 89
imp 20028 89
all 20029
imp 20030 89
+ 1249 2871
= 184 20032
imp 20033 89
all 20034
imp 20035 89
imp 20036 1527
all 20037
all 20038
s 19776
* 20040 5
s 20041
= 752 20042
imp 20043 89
all 20044
imp 20045 89
* 1 20042
+ 20047 127
= 17 20048
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
imp 20046 20053
imp 20054 89
imp 20055 89
imp 20039 20056
imp 20057 89
imp 20058 89
imp 262 20059
imp 20060 89
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
all 20065
imp 20066 89
* 341 282
* 2242 599
= 20069 1
* 127 12056
* 142 937
= 20072 1428
subst 2003 5 12056 4319 5457
refl 20071
law 20075
subst 20073 12056 5 20074 20076
* 1 884
= 1 20072
= 20072 1
* 1058 282
spec 9852 282 9853
= 20069 12672
refl 20068
law 20084
subst 20083 341 1058 9858 20085
= 1 20069
spec 9865 282 9871
subst 20087 20068 20071 20088 20085
subst 20080 20068 20081 20086 20089
subst 20080 20081 20078 20082 20090
subst 20079 20071 20078 20091 20076
subst 20070 20081 20078 20082 20086
subst 20070 20078 20071 20092 20093
subst 20070 20071 163 20077 20094
imp 598 1527
all 20096
all 20097
* 15079 810
s 20099
+ 20100 1
= 20101 16041
imp 20102 89
all 20103
imp 20104 89
+ 19556 20099
= 17 20106
imp 20107 89
all 20108
imp 20109 89
imp 20110 89
imp 20105 20111
imp 20112 89
imp 20113 89
imp 20098 20114
imp 20115 89
imp 20116 89
imp 262 20117
imp 20118 89
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
all 20123
imp 20124 89
s 148
+ 142 183
s 7004
= 20128 1
+ 51 7003
+ 282 386
= 1 20131
= 20131 1
+ 51 17
+ 142 20134
+ 282 15498
= 20136 1
+ 51 148
+ 51 7004
= 20139 319
refl 20138
law 20141
subst 20140 148 7003 7006 20142
spec 6270 17 6276
subst 20137 20138 20130 20143 20144
= 20131 1344
= 386 1
+ 17 51
spec 13059 51 13060
= 1 15532
= 15532 1
s 19930
= 15536 208
refl 20152
law 20154
subst 20153 19930 17 5620 20155
addS 17 0
law 20157
subst 20151 20152 183 20156 20158
refl 20148
law 20160
subst 20150 20148 183 20159 20161
subst 20147 20148 20134 20149 20162
refl 20127
law 20164
subst 20146 183 20134 20163 20165
subst 20133 20135 20130 20145 20166
subst 20132 20127 20130 20167 20165
+ 7003 51
+ 127 282
+ 20170 51
= 20171 1
+ 17 6341
+ 127 319
+ 51 128
= 20174 20175
+ 142 8
+ 5 143
= 20177 20178
all 20179
spec 34 17 4319
spec 20180 51 20181
spec 20176 142 20182
+ 17 6370
+ 127 6374
= 20185 128
refl 20184
law 20187
subst 20186 6370 6341 6373 20188
+ 20170 1
+ 127 1344
= 20190 20191
= 13530 20177
all 20193
spec 23 17 4319
spec 20194 142 20195
spec 20192 51 20196
subst 20172 20184 20173 20189 20197
subst 20172 20173 20130 20183 20198
s 7003
= 1 20171
+ 7003 0
s 20202
+ 20170 0
s 20204
= 20205 208
add0 7003
law 20207
refl 20203
law 20209
subst 20206 20202 7003 20208 20210
addS 7003 0
law 20212
subst 20172 20203 20200 20211 20213
refl 20169
law 20215
subst 20201 20169 20200 20214 20216
= 20128 208
refl 20126
law 20219
subst 20218 148 7003 7006 20220
subst 20129 20200 20169 20217 20221
subst 20129 20169 20130 20199 20222
subst 20129 20130 20127 20168 20223
+ 810 606
= 184 20225
imp 20226 89
all 20227
imp 20228 89
imp 20229 1265
all 20230
all 20231
+ 606 282
s 20233
* 20234 5
s 20235
= 9629 20236
imp 20237 89
all 20238
imp 20239 89
* 1 20236
+ 20241 9627
= 17 20242
imp 20243 89
all 20244
imp 20245 89
imp 20246 89
imp 20240 20247
imp 20248 89
imp 20249 89
imp 20232 20250
imp 20251 89
imp 20252 89
imp 262 20253
imp 20254 89
imp 20255 89
all 20256
imp 20257 89
imp 20258 89
all 20259
imp 20260 89
+ 1249 777
= 184 20262
imp 20263 89
all 20264
imp 20265 89
imp 20266 1527
all 20267
all 20268
s 1130
* 20270 5
s 20271
= 752 20272
imp 20273 89
all 20274
imp 20275 89
* 1 20272
+ 20277 127
= 17 20278
imp 20279 89
all 20280
imp 20281 89
imp 20282 89
imp 20276 20283
imp 20284 89
imp 20285 89
imp 20269 20286
imp 20287 89
imp 20288 89
imp 262 20289
imp 20290 89
imp 20291 89
all 20292
imp 20293 89
imp 20294 89
all 20295
imp 20296 89
s 20262
= 184 20298
imp 20299 89
all 20300
imp 20301 89
imp 20302 1527
all 20303
all 20304
s 20270
* 20306 5
s 20307
= 14921 20308
imp 20309 89
all 20310
imp 20311 89
* 1 20308
+ 20313 13139
= 17 20314
imp 20315 89
all 20316
imp 20317 89
imp 20318 89
imp 20312 20319
imp 20320 89
imp 20321 89
imp 20305 20322
imp 20323 89
imp 20324 89
imp 262 20325
imp 20326 89
imp 20327 89
all 20328
imp 20329 89
imp 20330 89
all 20331
imp 20332 89
imp 20297 20333
imp 880 2579
all 20335
all 20336
= 14954 889
imp 20338 89
all 20339
imp 20340 89
+ 894 14952
= 17 20342
imp 20343 89
all 20344
imp 20345 89
imp 20346 89
imp 20341 20347
imp 20348 89
imp 20349 89
imp 20337 20350
imp 20351 89
imp 20352 89
imp 262 20353
imp 20354 89
imp 20355 89
all 20356
imp 20357 89
imp 20358 89
all 20359
imp 20360 89
imp 18893 20361
all 20362
spec 917 282 4319
spec 20363 148 20364
spec 20334 341 20365
= 19586 20272
imp 20367 89
all 20368
imp 20369 89
+ 20277 12638
= 17 20371
imp 20372 89
all 20373
imp 20374 89
imp 20375 89
imp 20370 20376
imp 20377 89
imp 20378 89
imp 20269 20379
imp 20380 89
imp 20381 89
imp 262 20382
imp 20383 89
imp 20384 89
all 20385
imp 20386 89
imp 20387 89
all 20388
imp 20389 89
imp 4696 20390
spec 20391 1 4319
mp 1279 20392 4319
mp 20261 20366 20393
subst 20125 20126 20127 20224 20394
subst 20067 20068 163 20095 20395
intro 20396
mp 19940 4319 4319
intro 20398
intro 20399
mp 19942 4319 20400
intro 20401
dne 20402
mp 19940 20397 20403
intro 20404
mp 1279 4319 4319
intro 20406
intro 20407
mp 19942 4319 20408
intro 20409
dne 20410
mp 1279 20405 20411
intro 20412
mp 19943 20413 4319
mp 20031 4319 20414
intro 20415
gen 20416
mp 19945 19994 20417
intro 20418
dne 20419
intro 20420
gen 20421
intro 20422
gen 20423
mp 19816 19939 20424
intro 20425
gen 20426
gen 20427
gen 20428
mp 1176 19761 20429
intro 20430
imp 7943 1027
all 20432
all 20433
imp 20434 16984
imp 20435 89
imp 20436 89
imp 262 20437
imp 20438 89
imp 20439 89
all 20440
imp 20441 89
imp 20442 89
all 20443
imp 20444 89
imp 20434 7962
imp 20446 89
imp 20447 89
imp 262 20448
imp 20449 89
imp 20450 89
all 20451
imp 20452 89
imp 20453 89
all 20454
imp 20455 89
imp 20456 119
imp 20445 20457
all 20458
all 20459
imp 1097 20460
all 20461
imp 14332 17014
imp 20463 89
imp 20464 89
imp 262 20465
imp 20466 89
imp 20467 89
all 20468
imp 20469 89
imp 20470 89
all 20471
imp 20472 89
imp 14343 119
imp 20473 20474
all 20475
all 20476
ind 1097
imp 14535 980
spec 982 17 4319
spec 20479 1 20480
mp 14343 20481 4319
subst 5460 1 51 20482 5617
spec 20479 5 20480
mp 20473 20484 4319
subst 2351 51 1 20483 20485
intro 20486
intro 20487
gen 20488
gen 20489
mp 20477 20478 20490
= 17 4951
imp 20492 89
imp 1684 20493
imp 20494 89
imp 20495 89
all 20496
imp 14857 1115
all 20498
all 20499
imp 20500 14876
imp 20501 89
imp 20502 89
imp 262 20503
imp 20504 89
imp 20505 89
all 20506
imp 20507 89
imp 20508 89
all 20509
imp 20510 89
imp 1323 19941
imp 20512 89
imp 20513 89
all 20514
imp 20515 89
imp 20511 20516
imp 880 1265
all 20518
all 20519
imp 20520 996
imp 20521 89
imp 20522 89
imp 262 20523
imp 20524 89
imp 20525 89
all 20526
imp 20527 89
imp 20528 89
all 20529
imp 20530 89
imp 1586 19961
imp 20532 89
imp 20533 89
all 20534
imp 20535 89
imp 20531 20536
all 20537
spec 1068 127 4319
spec 20538 17 20539
spec 20517 5 20540
mp 20445 20541 4319
= 17 12056
imp 20543 89
imp 1323 20544
imp 20545 89
imp 20546 89
all 20547
imp 20500 17085
imp 20549 89
imp 20550 89
imp 262 20551
imp 20552 89
imp 20553 89
all 20554
imp 20555 89
imp 20556 89
all 20557
imp 20558 89
imp 14802 1265
all 20560
all 20561
imp 20562 14822
imp 20563 89
imp 20564 89
imp 262 20565
imp 20566 89
imp 20567 89
all 20568
imp 20569 89
imp 20570 89
all 20571
imp 20572 89
imp 2921 19961
imp 20574 89
imp 20575 89
all 20576
imp 20577 89
imp 20573 20578
spec 19990 127 19991
spec 20579 5 20580
mp 20559 20581 4319
= 12649 1
mp 20543 4319 4319
intro 20584
intro 20585
mp 20545 4319 20586
intro 20587
dne 20588
subst 1665 17 12056 20589 12183
= 12649 12672
imp 1295 17142
imp 20592 89
imp 20593 89
imp 262 20594
imp 20595 89
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
all 20600
imp 20601 89
imp 2910 17166
imp 20603 89
imp 20604 89
imp 262 20605
imp 20606 89
imp 20607 89
all 20608
imp 20609 89
imp 20610 89
all 20611
imp 20612 89
imp 2921 2351
imp 20613 20614
imp 7014 7619
imp 20616 89
imp 20617 89
imp 262 20618
imp 20619 89
imp 20620 89
all 20621
imp 20622 89
imp 20623 89
all 20624
imp 20625 89
imp 7025 119
imp 20626 20627
all 20628
spec 20629 5 4319
spec 20615 1 20630
= 127 283
imp 20632 89
imp 20602 20633
mp 20602 4319 4319
intro 20635
intro 20636
mp 20634 4319 20637
intro 20638
dne 20639
mp 20602 20631 20640
mp 1323 4319 4319
intro 20642
intro 20643
mp 20545 4319 20644
intro 20645
dne 20646
mp 1323 20641 20647
refl 283
law 20649
subst 20591 5 1 20648 20650
subst 20583 12056 17 20590 20651
mp 20632 4319 4319
intro 20653
intro 20654
mp 20634 4319 20655
intro 20656
dne 20657
subst 5132 283 17 20652 20658
mp 5131 4319 20659
intro 20660
gen 20661
mp 20548 20582 20662
intro 20663
dne 20664
mp 37 4319 20665
intro 20666
gen 20667
mp 20497 20542 20668
intro 20669
dne 20670
intro 20671
intro 20672
gen 20673
gen 20674
intro 20675
gen 20676
mp 20462 20491 20677
gen 20678
mp 1099 20431 20679
intro 20680
imp 20497 89
= 127 12056
imp 20683 89
imp 1323 20684
imp 20685 89
imp 20686 89
all 20687
imp 20688 89
= 142 12672
imp 20690 89
imp 2921 20691
imp 20692 89
imp 20693 89
all 20694
imp 20695 89
spec 20694 1 4319
= 599 1107
imp 20698 89
all 20699
imp 20700 89
imp 20701 89
imp 1106 20702
imp 20703 89
imp 17283 20704
imp 1180 20705
all 20706
all 20707
imp 20708 17307
imp 20709 89
imp 20710 89
imp 17276 20711
imp 20712 89
imp 20713 89
all 20714
imp 20715 89
spec 1321 17 4319
= 1014 17330
imp 20718 89
all 20719
imp 20720 89
+ 17335 1012
= 282 20722
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
imp 20721 20727
imp 20728 89
imp 834 20729
imp 1011 20730
all 20731
all 20732
imp 20733 17253
imp 20734 89
imp 20735 89
imp 17328 20736
imp 20737 89
spec 20714 5 4319
= 1102 17373
imp 20740 89
all 20741
imp 20742 89
+ 17378 1100
= 599 20744
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
imp 20743 20749
imp 20750 89
imp 17371 20751
imp 17358 20752
= 1252 17390
imp 20754 89
all 20755
imp 20756 89
+ 17395 1250
= 606 20758
imp 20759 89
all 20760
imp 20761 89
imp 20762 89
imp 20757 20763
imp 20764 89
imp 615 20765
imp 14802 20766
all 20767
spec 20768 5 4319
spec 20753 1 20769
mp 7943 20770 17423
mp 834 20771 4319
intro 20772
intro 20773
gen 20774
gen 20775
mp 20733 4319 20776
mp 17252 20777 4319
intro 20778
mp 20735 17354 20779
intro 20780
mp 20738 20739 20781
intro 20782
mp 20716 20717 20783
intro 20784
mp 1323 4319 20785
= 939 17442
imp 20787 89
all 20788
imp 20789 89
+ 17447 937
= 127 20791
imp 20792 89
all 20793
imp 20794 89
imp 20795 89
imp 20790 20796
imp 20797 89
spec 17496 12056 17565
mp 17467 20799 4319
= 847 17469
imp 20801 89
all 20802
imp 20803 89
+ 17474 845
= 142 20805
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
imp 20804 20810
imp 20811 89
imp 17582 20812
imp 5399 20813
imp 7943 20730
all 20815
spec 20816 142 4319
spec 20814 1 20817
mp 5395 20818 5421
mp 17252 20819 4319
mp 20798 20800 20820
mp 20683 20786 20821
intro 20822
mp 20686 20697 20823
intro 20824
mp 20696 4319 20825
intro 20826
gen 20827
mp 17254 17261 20828
intro 20829
dne 20830
intro 20831
mp 997 4319 17618
intro 20833
dne 20834
mp 995 20832 20835
intro 20836
mp 883 4319 4319
intro 20838
intro 20839
mp 997 4319 20840
intro 20841
dne 20842
mp 883 20837 20843
intro 20844
mp 998 4319 4319
intro 20846
intro 20847
mp 1000 4319 20848
intro 20849
dne 20850
mp 998 20845 20851
intro 20852
mp 1000 4319 16552
intro 20854
dne 20855
mp 262 20853 20856
intro 20857
mp 1001 20858 4319
mp 20689 4319 20859
intro 20860
gen 20861
mp 1003 4319 20862
intro 20863
dne 20864
mp 20682 4319 20865
intro 20866
gen 20867
mp 1006 4319 20868
intro 20869
dne 20870
intro 20871
gen 20872
gen 20873
gen 20874
mp 1069 20681 20875
intro 20876
mp 969 4319 17735
intro 20878
dne 20879
mp 967 17732 20880
intro 20881
mp 955 4319 4319
intro 20883
intro 20884
mp 969 4319 20885
intro 20886
dne 20887
mp 955 20882 20888
intro 20889
mp 970 4319 4319
intro 20891
intro 20892
mp 972 4319 20893
intro 20894
dne 20895
mp 970 20890 20896
intro 20897
mp 972 4319 16552
intro 20899
dne 20900
mp 262 20898 20901
intro 20902
mp 973 20903 4319
mp 17664 4319 20904
intro 20905
gen 20906
mp 975 4319 20907
intro 20908
dne 20909
mp 17663 4319 20910
intro 20911
gen 20912
mp 978 4319 20913
intro 20914
dne 20915
intro 20916
gen 20917
gen 20918
mp 983 20877 20919
intro 20920
= 9864 17
spec 13507 59 4319
* 282 69
= 20924 1
* 10642 5
= 20926 1
= 20926 64
refl 9863
law 20929
subst 20928 2242 127 4319 20930
subst 20927 341 17 4319 20931
= 1 20926
* 282 70
= 10643 20934
* 10651 1
* 599 59
= 20936 20937
all 20938
spec 86 142 4319
spec 20939 5 20940
spec 20935 1 20941
subst 20933 9863 9864 20942 20930
subst 20925 9863 17 20932 20943
mp 20922 20923 20944
intro 20945
mp 13509 4319 20946
intro 20947
gen 20948
mp 344 4319 20949
intro 20950
dne 20951
mp 13483 4319 20952
intro 20953
gen 20954
mp 344 4319 20955
intro 20956
dne 20957
intro 20958
intro 20959
gen 20960
gen 20961
gen 20962
mp 936 20921 20963
intro 20964
imp 1007 89
all 20966
imp 20967 89
imp 921 20968
all 20969
imp 979 89
all 20971
imp 20972 89
ind 921
spec 20971 51 4319
spec 317 1 4319
mp 317 20975 20976
intro 20977
mp 20973 20974 20978
imp 20456 89
all 20980
imp 20981 89
spec 20980 1379 4319
s 10489
+ 20984 1
= 20985 7948
imp 20986 89
all 20987
imp 20988 89
+ 7953 10489
= 17 20990
imp 20991 89
all 20992
imp 20993 89
imp 20994 89
imp 20989 20995
imp 20996 89
imp 20997 89
imp 20434 20998
imp 20999 89
imp 21000 89
imp 262 21001
imp 21002 89
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
all 21007
imp 21008 89
imp 1057 21009
s 12714
+ 21011 1
= 21012 889
imp 21013 89
all 21014
imp 21015 89
+ 894 12714
= 17 21017
imp 21018 89
all 21019
imp 21020 89
imp 21021 89
imp 21016 21022
imp 21023 89
imp 21024 89
imp 19764 21025
imp 21026 89
imp 21027 89
imp 262 21028
imp 21029 89
imp 21030 89
all 21031
imp 21032 89
imp 21033 89
all 21034
imp 21035 89
imp 1129 21036
all 21037
spec 917 17 4319
spec 21038 5 21039
spec 21010 1 21040
mp 875 21041 4319
mp 914 20983 21042
intro 21043
mp 20982 4319 21044
intro 21045
gen 21046
mp 920 4319 21047
intro 21048
dne 21049
intro 21050
gen 21051
mp 20970 20979 21052
gen 21053
mp 923 20965 21054
intro 21055
s 10503
+ 21057 1
= 21058 7948
imp 21059 89
all 21060
imp 21061 89
+ 7953 10503
= 17 21063
imp 21064 89
all 21065
imp 21066 89
imp 21067 89
imp 21062 21068
imp 21069 89
imp 21070 89
imp 20434 21071
imp 21072 89
imp 21073 89
imp 262 21074
imp 21075 89
imp 21076 89
all 21077
imp 21078 89
imp 21079 89
all 21080
imp 21081 89
s 10601
+ 21083 1
= 21084 14862
imp 21085 89
all 21086
imp 21087 89
+ 14867 10601
= 17 21089
imp 21090 89
all 21091
imp 21092 89
imp 21093 89
imp 21088 21094
imp 21095 89
imp 21096 89
imp 20500 21097
imp 21098 89
imp 21099 89
imp 262 21100
imp 21101 89
imp 21102 89
all 21103
imp 21104 89
imp 21105 89
all 21106
imp 21107 89
imp 21096 15751
imp 21109 89
imp 21110 89
all 21111
imp 21112 89
imp 21113 89
all 21114
spec 15771 2459 15797
* 599 777
s 21117
+ 21118 1
= 21119 14808
imp 21120 89
all 21121
imp 21122 89
+ 14813 21117
= 17 21124
imp 21125 89
all 21126
imp 21127 89
imp 21128 89
imp 21123 21129
imp 21130 89
imp 21131 89
imp 20562 21132
imp 21133 89
imp 21134 89
imp 262 21135
imp 21136 89
imp 21137 89
all 21138
imp 21139 89
imp 21140 89
all 21141
imp 21142 89
imp 2957 1527
all 21144
all 21145
* 606 810
s 21147
+ 21148 1
= 21149 2963
imp 21150 89
all 21151
imp 21152 89
+ 2968 21147
= 17 21154
imp 21155 89
all 21156
imp 21157 89
imp 21158 89
imp 21153 21159
imp 21160 89
imp 21161 89
imp 21146 21162
imp 21163 89
imp 21164 89
imp 262 21165
imp 21166 89
imp 21167 89
all 21168
imp 21169 89
imp 21170 89
all 21171
imp 21172 89
= 282 1257
imp 21174 89
all 21175
imp 21176 89
imp 21177 89
imp 1256 21178
imp 21179 89
imp 15869 21180
imp 14802 21181
all 21182
all 21183
= 127 21124
imp 21185 89
all 21186
imp 21187 89
imp 21188 89
imp 21123 21189
imp 21190 89
imp 21191 89
imp 21184 21192
imp 21193 89
imp 21194 89
imp 15862 21195
imp 21196 89
imp 21197 89
all 21198
imp 21199 89
spec 21171 5 4319
spec 21198 1 4319
= 1102 15955
imp 21203 89
all 21204
imp 21205 89
+ 15960 1100
= 599 21207
imp 21208 89
all 21209
imp 21210 89
imp 21211 89
imp 21206 21212
imp 21213 89
spec 16011 13032 16015
mp 15973 21215 16024
= 1252 15981
imp 21217 89
all 21218
imp 21219 89
+ 15986 1250
= 606 21221
imp 21222 89
all 21223
imp 21224 89
imp 21225 89
imp 21220 21226
imp 21227 89
imp 16040 21228
imp 11689 21229
= 1514 16058
imp 21231 89
all 21232
imp 21233 89
+ 16063 1512
= 777 21235
imp 21236 89
all 21237
imp 21238 89
imp 21239 89
imp 21234 21240
imp 21241 89
imp 786 21242
imp 2867 21243
all 21244
spec 21245 5 4319
spec 21230 1 21246
mp 1180 21247 4319
mp 15746 21248 16236
mp 21214 21216 21249
intro 21250
mp 1180 21251 16251
mp 1114 4319 21252
intro 21253
* 17 1249
s 21255
+ 21256 1
= 21257 16259
imp 21258 89
all 21259
imp 21260 89
+ 16264 21255
= 282 21262
imp 21263 89
all 21264
imp 21265 89
imp 21266 89
imp 21261 21267
imp 21268 89
= 1252 16276
imp 21270 89
all 21271
imp 21272 89
+ 16281 1250
= 282 21274
imp 21275 89
all 21276
imp 21277 89
imp 21278 89
imp 21273 21279
imp 21280 89
subst 21281 599 1 16474 4319
subst 21269 606 5 16273 21282
mp 1114 4319 21283
intro 21284
mp 15953 21254 21285
intro 21286
dne 21287
intro 21288
intro 21289
gen 21290
gen 21291
mp 20500 4319 21292
mp 21096 21293 4319
intro 21294
mp 21099 15951 21295
intro 21296
mp 21102 21202 21297
intro 21298
mp 21200 21201 21299
intro 21300
intro 21301
mp 21109 4319 16498
intro 21303
dne 21304
mp 15750 21302 21305
intro 21306
mp 21096 4319 4319
intro 21308
intro 21309
mp 21109 4319 21310
intro 21311
dne 21312
mp 21096 21307 21313
intro 21314
mp 21110 21315 4319
mp 21173 4319 21316
intro 21317
gen 21318
mp 21112 4319 21319
intro 21320
dne 21321
mp 21143 4319 21322
intro 21323
gen 21324
mp 21115 21116 21325
intro 21326
dne 21327
intro 21328
mp 865 4319 16528
intro 21330
dne 21331
mp 766 21329 21332
intro 21333
mp 863 4319 4319
intro 21335
intro 21336
mp 865 4319 21337
intro 21338
dne 21339
mp 863 21334 21340
intro 21341
mp 866 4319 4319
intro 21343
intro 21344
mp 868 4319 21345
intro 21346
dne 21347
mp 866 21342 21348
intro 21349
mp 868 4319 16552
intro 21351
dne 21352
mp 262 21350 21353
intro 21354
mp 869 21355 4319
mp 21108 4319 21356
intro 21357
gen 21358
mp 871 4319 21359
intro 21360
dne 21361
mp 21082 4319 21362
intro 21363
gen 21364
mp 874 4319 21365
intro 21366
dne 21367
intro 21368
gen 21369
gen 21370
gen 21371
mp 918 21056 21372
intro 21373
* 386 606
s 21375
= 7 21376
imp 21377 89
all 21378
imp 21379 89
* 1 21376
+ 21381 5
= 777 21382
imp 21383 89
all 21384
imp 21385 89
imp 21386 89
imp 21380 21387
imp 21388 89
imp 21389 89
all 21390
imp 819 89
all 21392
imp 21393 89
= 1249 274
imp 21395 89
all 21396
imp 21397 89
imp 21398 89
imp 272 21399
imp 21400 89
imp 21401 89
all 21402
imp 21403 89
all 21404
spec 423 599 4319
spec 21405 282 21406
spec 21394 5 21407
= 184 21376
imp 21409 89
all 21410
imp 21411 89
+ 21381 17
= 777 21413
imp 21414 89
all 21415
imp 21416 89
imp 21417 89
imp 21412 21418
imp 21419 89
* 648 777
s 21421
= 7 21422
imp 21423 89
all 21424
imp 21425 89
* 1 21422
+ 21427 5
= 810 21428
imp 21429 89
all 21430
imp 21431 89
imp 21432 89
imp 21426 21433
imp 21434 89
* 648 599
s 21436
= 184 21437
imp 21438 89
all 21439
imp 21440 89
* 1 21437
+ 21442 17
= 606 21443
imp 21444 89
all 21445
imp 21446 89
imp 21447 89
imp 21441 21448
imp 21449 89
= 7 21437
imp 21451 89
all 21452
imp 21453 89
+ 21442 5
= 606 21455
imp 21456 89
all 21457
imp 21458 89
imp 21459 89
imp 21454 21460
imp 21461 89
imp 21462 119
imp 21450 21463
* 650 606
s 21465
= 184 21466
imp 21467 89
all 21468
imp 21469 89
* 1 21466
+ 21471 17
= 777 21472
imp 21473 89
all 21474
imp 21475 89
imp 21476 89
imp 21470 21477
imp 21478 89
= 7 21466
imp 21480 89
all 21481
imp 21482 89
+ 21471 5
= 777 21484
imp 21485 89
all 21486
imp 21487 89
imp 21488 89
imp 21483 21489
imp 21490 89
imp 21491 119
imp 21479 21492
all 21493
* 386 777
s 21495
= 184 21496
imp 21497 89
all 21498
imp 21499 89
* 1 21496
+ 21501 17
= 810 21502
imp 21503 89
all 21504
imp 21505 89
imp 21506 89
imp 21500 21507
imp 21508 89
= 7 21496
imp 21510 89
all 21511
imp 21512 89
+ 21501 5
= 810 21514
imp 21515 89
all 21516
imp 21517 89
imp 21518 89
imp 21513 21519
imp 21520 89
imp 21521 119
imp 21509 21522
all 21523
all 21524
= 1249 549
imp 21526 89
all 21527
imp 21528 89
imp 21529 89
imp 547 21530
imp 21531 89
= 1249 704
imp 21533 89
all 21534
imp 21535 89
imp 21536 89
imp 703 21537
imp 21538 89
imp 21539 119
imp 21532 21540
all 21541
all 21542
all 21543
spec 717 282 4319
spec 21544 142 21545
spec 21525 17 21546
spec 21494 1 21547
spec 21464 5 21548
= 752 142
imp 21550 89
all 21551
imp 21552 89
= 649 282
imp 21554 89
all 21555
imp 21556 89
imp 21435 21462
imp 21557 21558
imp 770 16104
all 21560
spec 21561 17 4319
spec 21559 1 21562
mp 21553 21563 4319
mp 21389 21564 4319
mp 17371 21549 21565
mp 17538 21566 4319
subst 21435 1 5 21567 4319
mp 21420 4319 21568
intro 21569
gen 21570
mp 21391 21408 21571
intro 21572
dne 21573
intro 21574
intro 21575
intro 21576
gen 21577
gen 21578
gen 21579
gen 21580
gen 21581
gen 21582
gen 21583
mp 844 21374 21584
intro 21585
imp 451 371
imp 332 21587
all 21588
+ 282 17
+ 21590 1
= 21591 5
imp 21592 89
all 21593
imp 21594 89
imp 21595 89
imp 21589 21596
imp 21597 89
imp 21598 89
imp 332 21599
imp 21600 89
imp 21601 89
all 21602
+ 599 127
+ 21604 1
= 21605 5
imp 21606 89
all 21607
imp 21608 89
imp 21609 89
imp 374 21610
imp 21611 89
imp 21612 89
imp 332 21613
imp 21614 89
imp 21615 89
all 21616
imp 21617 89
spec 384 128 4319
spec 21618 5 21619
imp 819 281
imp 1011 21621
all 21622
all 21623
imp 21624 89
imp 1081 21625
imp 21626 89
imp 21627 89
all 21628
imp 21629 89
imp 21630 89
all 21631
imp 21632 89
imp 786 737
imp 770 21634
all 21635
all 21636
imp 21637 89
all 21638
imp 18068 371
imp 332 21640
all 21641
imp 819 737
imp 1011 21643
all 21644
all 21645
imp 21646 89
all 21647
imp 21648 89
imp 11867 21649
imp 21642 21650
imp 332 21651
imp 16103 737
imp 598 21653
all 21654
all 21655
imp 21656 89
all 21657
imp 21658 89
imp 18155 21659
imp 374 21660
imp 332 21661
all 21662
= 1511 608
imp 21664 89
all 21665
imp 21666 89
imp 21667 89
imp 605 21668
imp 21669 89
imp 21670 737
imp 598 21671
all 21672
all 21673
imp 21674 89
all 21675
imp 21676 89
imp 17416 21677
imp 374 21678
imp 332 21679
all 21680
all 21681
spec 750 142 4319
spec 21682 127 21683
spec 21663 17 21684
spec 21652 1 21685
mp 332 21686 4319
mp 21589 21687 4319
= 1344 21590
imp 21689 89
all 21690
imp 21691 89
= 1503 21604
imp 21693 89
all 21694
imp 21695 89
imp 21609 11867
imp 21696 21697
imp 123 18155
imp 18119 21699
all 21700
spec 140 142 4319
spec 21701 13403 21702
spec 21698 1 21703
= 13403 13403
spec 21690 5 4319
refl 13403
law 21707
mp 21705 21706 21708
intro 21709
mp 21692 21704 21710
mp 21595 21711 4319
mp 6579 21688 21712
= 5387 1185
imp 21714 89
all 21715
imp 21716 89
+ 1190 282
= 17 21718
imp 21719 89
all 21720
imp 21721 89
imp 21722 89
imp 21717 21723
imp 21724 89
imp 16103 281
imp 1180 21726
all 21727
all 21728
imp 21729 89
imp 21725 21730
imp 21731 89
imp 21732 89
all 21733
imp 21734 89
imp 21735 89
all 21736
imp 21737 89
= 649 15634
imp 21739 89
all 21740
imp 21741 89
* 1 15634
+ 21743 142
= 5 21744
imp 21745 89
all 21746
imp 21747 89
imp 21748 89
imp 21742 21749
imp 21750 89
= 142 15739
imp 21752 89
all 21753
imp 21754 89
imp 21755 89
imp 15737 21756
imp 21757 89
= 127 15739
imp 21759 89
all 21760
imp 21761 89
imp 21762 89
imp 15737 21763
imp 21764 89
imp 21758 21765
imp 1011 21766
all 21767
all 21768
imp 21769 89
imp 21751 21770
imp 21771 89
imp 21772 89
all 21773
imp 18068 503
imp 332 21775
all 21776
imp 11871 584
imp 332 21778
all 21779
* 876 142
s 21781
= 184 21782
imp 21783 89
all 21784
imp 21785 89
* 1 21782
+ 21787 17
= 5 21788
imp 21789 89
all 21790
imp 21791 89
imp 21792 89
imp 21786 21793
imp 21794 89
= 282 608
imp 21796 89
all 21797
imp 21798 89
imp 21799 89
imp 605 21800
imp 21801 89
imp 21802 622
imp 1180 21803
all 21804
all 21805
imp 21806 89
imp 21795 21807
imp 21808 89
imp 21809 89
all 21810
imp 21811 89
imp 367 21812
imp 21780 21813
imp 580 21814
imp 367 455
imp 332 21816
all 21817
= 5 17531
imp 21819 89
all 21820
imp 21821 89
imp 21822 89
imp 17530 21823
imp 21824 89
= 599 779
imp 21826 89
all 21827
imp 21828 89
imp 21829 89
imp 776 21830
imp 21831 89
= 127 779
imp 21833 89
all 21834
imp 21835 89
imp 21836 89
imp 776 21837
imp 21838 89
imp 21832 21839
imp 598 21840
all 21841
all 21842
imp 21843 89
imp 21825 21844
imp 21845 89
imp 21846 89
all 21847
imp 21848 89
imp 451 21849
imp 21818 21850
imp 447 21851
all 21852
spec 638 1 4319
spec 637 5 21854
spec 21853 127 21855
spec 21815 17 21856
mp 328 21857 4319
mp 21777 21858 4319
= 21605 17
imp 21860 89
all 21861
imp 21862 89
= 128 21604
imp 21864 89
all 21865
imp 21866 89
+ 606 142
= 143 21868
imp 21869 89
all 21870
imp 21871 89
+ 21868 1
= 21873 5
imp 21874 89
all 21875
imp 21876 89
imp 21877 722
imp 21872 21878
spec 6582 21590 6583
spec 21879 5 21880
+ 17 282
= 21882 21590
spec 21865 282 4319
spec 13059 282 13060
mp 21883 21884 21885
intro 21886
mp 21867 21881 21887
mp 21863 21888 4319
mp 132 21859 21889
= 3886 1298
imp 21891 89
all 21892
imp 21893 89
+ 1303 599
= 17 21895
imp 21896 89
all 21897
imp 21898 89
imp 21899 89
imp 21894 21900
imp 21901 89
imp 16126 281
imp 1292 21903
all 21904
all 21905
imp 21906 89
imp 21902 21907
imp 21908 89
imp 21909 89
all 21910
imp 21911 89
imp 21912 89
all 21913
imp 21914 89
spec 21913 1 4319
imp 819 21765
imp 1011 21917
all 21918
all 21919
imp 21920 89
imp 21751 21921
imp 21922 89
spec 21733 17 4319
mp 21751 4319 4319
= 282 16033
imp 21926 89
all 21927
imp 21928 89
imp 21929 89
imp 16031 21930
imp 21931 89
= 142 16033
imp 21933 89
all 21934
imp 21935 89
imp 21936 89
imp 16031 21937
imp 21938 89
imp 21932 21939
imp 11668 21940
= 282 779
imp 21942 89
all 21943
imp 21944 89
imp 21945 89
imp 776 21946
imp 21947 89
imp 21832 21948
imp 1292 21949
all 21950
spec 21951 5 4319
spec 21941 1 21952
mp 1011 21953 4319
* 386 810
s 21955
= 7 21956
imp 21957 89
all 21958
imp 21959 89
* 1 21956
+ 21961 5
= 1249 21962
imp 21963 89
all 21964
imp 21965 89
imp 21966 89
imp 21960 21967
imp 21968 89
imp 21969 21932
imp 11668 21970
imp 16126 21832
imp 1292 21972
all 21973
spec 21974 5 4319
spec 21971 1 21975
mp 1011 21976 4319
mp 819 21977 4319
mp 21758 21954 21978
intro 21979
intro 21980
gen 21981
gen 21982
mp 21920 21925 21983
intro 21984
mp 21923 21924 21985
intro 21986
mp 21735 21916 21987
intro 21988
intro 21989
mp 21769 4319 4319
intro 21991
intro 21992
mp 21771 4319 21993
intro 21994
dne 21995
mp 21769 21990 21996
intro 21997
intro 21925
intro 21999
mp 21771 4319 22000
intro 22001
dne 22002
mp 21751 21998 22003
intro 22004
mp 21772 22005 4319
mp 21915 4319 22006
intro 22007
gen 22008
mp 21774 21890 22009
intro 22010
dne 22011
mp 21738 4319 22012
intro 22013
gen 22014
mp 21639 21713 22015
intro 22016
dne 22017
intro 22018
mp 21595 4319 4319
intro 22020
intro 22021
mp 21597 4319 22022
intro 22023
dne 22024
mp 21595 22019 22025
intro 22026
mp 21589 4319 4319
intro 22028
intro 22029
mp 21597 4319 22030
intro 22031
dne 22032
mp 21589 22027 22033
intro 22034
mp 21598 4319 4319
intro 22036
intro 22037
mp 21600 4319 22038
intro 22039
dne 22040
mp 21598 22035 22041
intro 22042
mp 332 4319 4319
intro 22044
intro 22045
mp 21600 4319 22046
intro 22047
dne 22048
mp 332 22043 22049
intro 22050
mp 21601 22051 4319
mp 21633 4319 22052
intro 22053
gen 22054
mp 21603 21620 22055
intro 22056
dne 22057
gen 22058
gen 22059
gen 22060
gen 22061
mp 803 21586 22062
intro 22063
imp 786 21765
imp 2393 22065
all 22066
all 22067
imp 22068 89
all 22069
imp 22070 89
imp 367 22071
all 22072
spec 22072 5 4319
mp 10854 22074 10879
intro 22075
= 184 648
imp 22077 89
all 22078
imp 22079 89
imp 22080 22065
all 22081
all 22082
imp 22083 89
all 22084
imp 22085 89
imp 510 22086
imp 22072 22087
all 22088
imp 266 738
all 22090
all 22091
imp 22092 89
all 22093
imp 22094 89
imp 16744 22095
ind 22072
= 0 274
imp 22098 89
all 22099
imp 22100 89
imp 22101 89
imp 272 22102
imp 22103 89
imp 15746 22104
imp 266 22105
all 22106
all 22107
spec 22093 0 4319
mp 22108 22109 16770
intro 22110
intro 22111
mp 22096 22097 22112
mp 367 4319 4319
= 184 650
imp 22115 89
all 22116
imp 22117 89
imp 819 622
imp 22118 22119
all 22120
all 22121
imp 22122 89
all 22123
imp 22124 89
imp 16040 89
all 22126
imp 786 89
all 22128
imp 22129 89
= 810 274
imp 22131 89
all 22132
imp 22133 89
imp 22134 89
imp 272 22135
imp 22136 89
imp 22137 89
all 22138
imp 22139 89
all 22140
spec 423 282 4319
spec 22141 142 22142
spec 22130 5 22143
imp 16103 21839
imp 880 22145
all 22146
all 22147
imp 22148 89
all 22149
imp 22150 89
* 648 282
s 22152
= 184 22153
imp 22154 89
all 22155
imp 22156 89
* 1 22153
+ 22158 17
= 5 22159
imp 22160 89
all 22161
imp 22162 89
imp 22163 89
imp 22157 22164
imp 22165 89
imp 21948 21839
imp 770 22167
all 22168
all 22169
imp 22170 89
imp 22166 22171
imp 22172 89
imp 22173 89
all 22174
imp 18068 2444
imp 332 22176
all 22177
* 650 599
s 22179
= 184 22180
imp 22181 89
all 22182
imp 22183 89
* 1 22180
+ 22185 17
= 5 22186
imp 22187 89
all 22188
imp 22189 89
imp 22190 89
imp 22184 22191
imp 22192 89
= 599 812
imp 22194 89
all 22195
imp 22196 89
imp 22197 89
imp 809 22198
imp 22199 89
= 127 812
imp 22201 89
all 22202
imp 22203 89
imp 22204 89
imp 809 22205
imp 22206 89
imp 22200 22207
imp 1011 22208
all 22209
all 22210
imp 22211 89
imp 22193 22212
imp 22213 89
imp 22214 89
all 22215
imp 22216 89
imp 18068 22217
imp 22178 22218
imp 11027 22219
imp 367 2826
imp 332 22221
all 22222
= 5 21413
imp 22224 89
all 22225
imp 22226 89
imp 22227 89
imp 21412 22228
imp 22229 89
= 606 16096
imp 22231 89
all 22232
imp 22233 89
imp 22234 89
imp 16094 22235
imp 22236 89
= 127 16096
imp 22238 89
all 22239
imp 22240 89
imp 22241 89
imp 16094 22242
imp 22243 89
imp 22237 22244
imp 598 22245
all 22246
all 22247
imp 22248 89
imp 22230 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
imp 11871 22254
imp 22223 22255
imp 11056 22256
all 22257
= 777 608
imp 22259 89
all 22260
imp 22261 89
imp 22262 89
imp 605 22263
imp 22264 89
imp 22265 622
imp 598 22266
all 22267
all 22268
imp 22269 89
imp 594 22270
imp 22271 89
imp 22272 89
all 22273
imp 22274 89
imp 367 22275
imp 587 22276
imp 580 22277
all 22278
all 22279
spec 638 5 4319
spec 22280 127 22281
spec 22258 17 22282
spec 22220 1 22283
mp 447 22284 4319
= 8 606
imp 22286 89
all 22287
imp 22288 89
imp 22289 2444
imp 332 22290
spec 22291 1 4319
mp 332 22292 4319
= 143 599
imp 22294 89
all 22295
imp 22296 89
imp 6579 123
imp 10959 22298
spec 140 1 4319
spec 139 127 22300
spec 22299 282 22301
mp 451 22302 4319
mp 22297 22303 4319
mp 11871 22293 22304
intro 22305
intro 22306
gen 22307
mp 458 22285 22308
= 2556 142
imp 22310 89
all 22311
imp 22312 89
imp 17416 123
imp 16243 22314
spec 139 599 22300
spec 22315 127 22316
* 648 606
s 22318
= 7 22319
imp 22320 89
all 22321
imp 22322 89
* 1 22319
+ 22324 5
= 777 22325
imp 22326 89
all 22327
imp 22328 89
imp 22329 89
imp 22323 22330
imp 22331 89
= 8 777
imp 22333 89
all 22334
imp 22335 89
imp 22332 22336
= 8 810
imp 22338 89
all 22339
imp 22340 89
imp 819 22341
all 22342
= 8 1249
imp 22344 89
all 22345
imp 22346 89
imp 21401 22347
all 22348
all 22349
spec 643 599 4319
spec 22350 282 22351
spec 22343 17 22352
spec 22337 1 22353
mp 16040 22354 4319
mp 22289 22317 22355
mp 22313 22356 4319
mp 451 22309 22357
imp 16126 22207
imp 7943 22359
all 22360
all 22361
imp 22362 89
all 22363
imp 22364 89
spec 22363 1 4319
= 5 282
imp 22367 89
= 752 606
imp 22369 89
all 22370
imp 22371 89
= 599 21514
imp 22373 89
all 22374
imp 22375 89
imp 22376 89
imp 21513 22377
imp 22378 89
= 142 21514
imp 22380 89
all 22381
imp 22382 89
imp 22383 89
imp 21513 22384
imp 22385 89
imp 22379 22386
imp 22372 22387
= 282 16096
imp 22389 89
all 22390
imp 22391 89
imp 22392 89
imp 16094 22393
imp 22394 89
imp 22237 22395
imp 1180 22396
all 22397
spec 22398 5 4319
spec 22388 1 22399
mp 770 22400 4319
* 386 1249
s 22402
= 7 22403
imp 22404 89
all 22405
imp 22406 89
* 1 22403
+ 22408 5
= 1511 22409
imp 22410 89
all 22411
imp 22412 89
imp 22413 89
imp 22407 22414
imp 22415 89
imp 22416 22379
imp 22372 22417
imp 16150 22237
imp 1180 22419
all 22420
spec 22421 5 4319
spec 22418 1 22422
mp 770 22423 4319
mp 16103 22424 4319
mp 21948 22401 22425
intro 22426
spec 16245 282 16246
spec 15259 282 15260
mp 880 22429 4319
mp 10964 22428 22430
mp 22368 22431 4319
mp 770 22427 22432
mp 21839 4319 22433
intro 22434
* 6 777
s 22436
= 184 22437
imp 22438 89
all 22439
imp 22440 89
* 1 22437
+ 22442 17
= 142 22443
imp 22444 89
all 22445
imp 22446 89
imp 22447 89
imp 22441 22448
imp 22449 89
subst 2003 5 282 4319 5457
* 876 810
s 22452
= 7 22453
imp 22454 89
all 22455
imp 22456 89
* 1 22453
+ 22458 5
= 1249 22459
imp 22460 89
all 22461
imp 22462 89
imp 22463 89
imp 22457 22464
imp 22465 89
* 1296 777
s 22467
= 7 22468
imp 22469 89
all 22470
imp 22471 89
* 1 22468
+ 22473 5
= 142 22474
imp 22475 89
all 22476
imp 22477 89
imp 22478 89
imp 22472 22479
imp 22480 89
= 649 22453
imp 22482 89
all 22483
imp 22484 89
+ 22458 142
= 1249 22486
imp 22487 89
all 22488
imp 22489 89
imp 22490 89
imp 22485 22491
imp 22492 89
* 1296 1249
s 22494
= 5387 22495
imp 22496 89
all 22497
imp 22498 89
* 1 22495
+ 22500 282
= 1511 22501
imp 22502 89
all 22503
imp 22504 89
imp 22505 89
imp 22499 22506
imp 22507 89
= 7 22495
imp 22509 89
all 22510
imp 22511 89
+ 22500 5
= 1511 22513
imp 22514 89
all 22515
imp 22516 89
imp 22517 89
imp 22512 22518
imp 22519 89
imp 22520 5132
imp 22508 22521
* 2871 1511
s 22523
= 184 22524
imp 22525 89
all 22526
imp 22527 89
* 1 22524
+ 22529 17
= 2563 22530
imp 22531 89
all 22532
imp 22533 89
imp 22534 89
imp 22528 22535
imp 22536 89
= 7 22524
imp 22538 89
all 22539
imp 22540 89
+ 22529 5
= 2563 22542
imp 22543 89
all 22544
imp 22545 89
imp 22546 89
imp 22541 22547
imp 22548 89
imp 22549 119
imp 22537 22550
all 22551
* 386 2563
s 22553
= 184 22554
imp 22555 89
all 22556
imp 22557 89
* 1 22554
+ 22559 17
= 3449 22560
imp 22561 89
all 22562
imp 22563 89
imp 22564 89
imp 22558 22565
imp 22566 89
= 7 22554
imp 22568 89
all 22569
imp 22570 89
+ 22559 5
= 3449 22572
imp 22573 89
all 22574
imp 22575 89
imp 22576 89
imp 22571 22577
imp 22578 89
imp 22579 119
imp 22567 22580
all 22581
all 22582
= 3298 549
imp 22584 89
all 22585
imp 22586 89
imp 22587 89
imp 547 22588
imp 22589 89
= 3298 704
imp 22591 89
all 22592
imp 22593 89
imp 22594 89
imp 703 22595
imp 22596 89
imp 22597 119
imp 22590 22598
all 22599
all 22600
all 22601
spec 717 810 4319
spec 22602 777 22603
spec 22583 282 22604
spec 22552 127 22605
spec 22522 1 22606
mp 22493 22607 4319
mp 22466 22608 4319
subst 22481 127 1 22609 4319
intro 22610
* 6 1249
s 22612
= 184 22613
imp 22614 89
all 22615
imp 22616 89
* 1 22613
+ 22618 17
= 1511 22619
imp 22620 89
all 22621
imp 22622 89
imp 22623 89
imp 22617 22624
imp 22625 89
refl 282
law 22627
subst 2827 282 5 22451 22628
subst 22626 5 282 22629 4319
mp 22466 22611 22630
subst 22450 282 5 22451 22631
mp 21839 4319 22632
intro 22633
mp 22368 22435 22634
intro 22635
dne 22636
intro 22637
intro 22638
gen 22639
gen 22640
mp 22148 22366 22641
intro 22642
intro 22643
mp 22170 4319 4319
intro 22645
intro 22646
mp 22172 4319 22647
intro 22648
dne 22649
mp 22170 22644 22650
intro 22651
mp 22166 4319 4319
intro 22653
intro 22654
mp 22172 4319 22655
intro 22656
dne 22657
mp 22166 22652 22658
intro 22659
mp 22173 22660 4319
mp 22365 4319 22661
intro 22662
gen 22663
mp 22175 22358 22664
intro 22665
dne 22666
mp 22151 4319 22667
intro 22668
gen 22669
mp 22127 22144 22670
intro 22671
dne 22672
mp 22125 4319 22673
intro 22674
gen 22675
mp 22070 22114 22676
intro 22677
dne 22678
intro 22679
= 25 183
imp 22681 89
all 22682
imp 22683 89
imp 201 123
imp 22684 22685
spec 139 208 22300
spec 22686 17 22687
spec 117 1 4319
mp 117 22688 22689
mp 510 22690 4319
mp 367 22680 22691
intro 22692
intro 22693
gen 22694
mp 22089 22113 22695
mp 22073 22076 22696
intro 22697
intro 22698
intro 22699
gen 22700
gen 22701
gen 22702
gen 22703
mp 751 22064 22704
intro 22705
+ 557 5
= 22707 282
imp 22708 89
all 22709
imp 22710 89
imp 22711 89
imp 703 22712
imp 22713 89
+ 557 17
= 22715 282
imp 22716 89
all 22717
imp 22718 89
imp 22719 89
imp 547 22720
imp 22721 89
= 752 22153
imp 22723 89
all 22724
imp 22725 89
* 22153 1
+ 22727 127
= 22728 599
imp 22729 89
all 22730
imp 22731 89
imp 22732 89
imp 22726 22733
imp 22734 89
= 7 22153
imp 22736 89
all 22737
imp 22738 89
+ 22727 5
= 22740 599
imp 22741 89
all 22742
imp 22743 89
imp 22744 89
imp 22739 22745
imp 22746 89
imp 22747 2351
imp 22735 22748
* 22180 1
+ 22750 17
= 22751 606
imp 22752 89
all 22753
imp 22754 89
imp 22755 89
imp 22184 22756
imp 22757 89
= 7 22180
imp 22759 89
all 22760
imp 22761 89
+ 22750 5
= 22763 606
imp 22764 89
all 22765
imp 22766 89
imp 22767 89
imp 22762 22768
imp 22769 89
imp 22770 119
imp 22758 22771
all 22772
= 674 777
imp 22774 89
all 22775
imp 22776 89
imp 22777 89
imp 673 22778
imp 22779 89
= 392 777
imp 22781 89
all 22782
imp 22783 89
imp 22784 89
imp 390 22785
imp 22786 89
imp 22787 119
imp 22780 22788
all 22789
all 22790
spec 693 142 4319
spec 22791 267 22792
spec 22773 5 22793
spec 22749 1 22794
+ 22158 5
= 599 22796
imp 22797 89
all 22798
imp 22799 89
imp 22800 89
imp 22739 22801
imp 22802 89
imp 22803 22747
* 601 1
+ 22805 5
= 22806 606
imp 22807 89
all 22808
imp 22809 89
imp 22810 89
imp 605 22811
imp 22812 89
imp 615 22813
all 22814
= 777 274
imp 22816 89
all 22817
imp 22818 89
imp 22819 89
imp 272 22820
imp 22821 89
= 406 777
imp 22823 89
all 22824
imp 22825 89
imp 22826 89
imp 272 22827
imp 22828 89
imp 22822 22829
all 22830
all 22831
spec 698 142 4319
spec 22832 127 22833
spec 22815 17 22834
spec 22804 5 22835
mp 556 22836 4319
mp 22722 22795 22837
spec 22804 1 22835
mp 711 22839 4319
mp 22714 22838 22840
intro 22841
intro 22842
gen 22843
gen 22844
gen 22845
gen 22846
gen 22847
mp 718 22706 22848
intro 22849
mp 272 4319 4319
intro 22851
intro 22852
mp 280 4319 22853
intro 22854
dne 22855
mp 272 4319 22856
mp 278 4319 4319
intro 22858
intro 22859
mp 280 4319 22860
intro 22861
dne 22862
spec 22717 1 4319
* 515 5
+ 22865 17
= 22866 1
subst 2899 142 274 4319 11999
= 22866 42
= 557 548
spec 66 268 4319
spec 22870 1 22871
refl 406
law 22873
subst 22869 405 273 22872 22874
subst 22867 274 142 22868 22875
mp 407 22864 22876
intro 22877
mp 22719 4319 22878
intro 22879
gen 22880
mp 277 22863 22881
intro 22882
dne 22883
mp 410 22857 22884
intro 22885
intro 22886
gen 22887
gen 22888
gen 22889
gen 22890
mp 699 22850 22891
intro 22892
imp 660 89
all 22894
+ 655 17
= 656 22896
= 11986 13058
imp 22898 17990
spec 11991 17 11992
spec 22899 655 22900
+ 17120 142
= 22902 1
= 599 1
+ 17108 127
+ 17120 127
= 22905 22906
imp 367 2351
imp 136 22908
spec 229 5 4319
spec 22909 1 22910
= 752 650
imp 22912 89
all 22913
imp 22914 89
= 649 876
imp 22916 89
all 22917
imp 22918 89
+ 1031 127
= 22920 599
+ 17108 142
= 22922 599
imp 22923 219
imp 22921 22924
imp 22919 22925
= 5387 1296
imp 22927 89
all 22928
imp 22929 89
+ 1184 142
= 22931 606
* 876 1
+ 22933 282
= 22934 606
imp 22935 219
imp 22932 22936
imp 22930 22937
all 22938
= 3886 2871
imp 22940 89
all 22941
imp 22942 89
+ 1297 282
= 22944 777
* 1296 1
+ 22946 17
= 22947 777
imp 22948 219
imp 22945 22949
imp 22943 22950
all 22951
all 22952
= 649 3531
imp 22954 89
all 22955
imp 22956 89
+ 2872 127
= 22958 810
* 2871 1
+ 22960 17
= 22961 810
imp 22962 219
imp 22959 22963
imp 22957 22964
all 22965
all 22966
all 22967
all 11921
spec 668 282 4319
spec 22969 142 22970
spec 22968 17 22971
spec 22953 127 22972
spec 22939 1 22973
spec 22926 5 22974
mp 22915 22975 4319
mp 660 22976 4319
mp 657 22977 4319
mp 123 22911 22978
= 5387 876
imp 22980 89
all 22981
imp 22982 89
= 22902 599
= 22905 599
imp 22985 367
imp 22984 22986
imp 22983 22987
= 3886 1296
imp 22989 89
all 22990
imp 22991 89
+ 1184 282
= 22993 606
+ 22933 142
= 22995 606
imp 22996 219
imp 22994 22997
imp 22992 22998
all 22999
= 5406 2871
imp 23001 89
all 23002
imp 23003 89
+ 1297 599
= 23005 777
imp 23006 22949
imp 23004 23007
all 23008
all 23009
spec 22968 127 22971
spec 23010 17 23011
spec 23000 5 23012
spec 22988 1 23013
mp 654 23014 4319
mp 657 23015 4319
mp 660 23016 4319
mp 219 22979 23017
subst 2003 5 1 23018 5457
subst 5460 1 5 23019 5617
refl 22896
law 23021
subst 22907 5 1 23020 23022
= 1 22920
refl 659
law 23025
subst 23024 659 282 4319 23026
subst 22904 659 22896 23023 23027
subst 22903 282 22896 23028 4319
mp 22897 22901 23029
mp 5131 4319 23030
intro 23031
gen 23032
mp 22895 4319 23033
intro 23034
dne 23035
mp 37 4319 23036
intro 23037
gen 23038
mp 677 4319 23039
intro 23040
dne 23041
intro 23042
mp 685 4319 4319
intro 23044
intro 23045
mp 687 4319 23046
intro 23047
dne 23048
mp 685 23043 23049
intro 23050
mp 390 4319 4319
intro 23052
intro 23053
mp 687 4319 23054
intro 23055
dne 23056
mp 390 23051 23057
intro 23058
mp 688 23059 4319
intro 23060
mp 678 4319 4319
intro 23062
intro 23063
mp 680 4319 23064
intro 23065
dne 23066
mp 678 23061 23067
intro 23068
intro 14053
intro 23070
mp 680 4319 23071
intro 23072
dne 23073
mp 673 23069 23074
intro 23075
mp 681 23076 4319
intro 23077
intro 23078
gen 23079
gen 23080
gen 23081
gen 23082
mp 694 22893 23083
intro 23084
s 22902
+ 23086 1
= 23087 22902
imp 23088 89
all 23089
imp 23090 89
spec 196 656 4319
+ 22920 1
= 23093 22902
imp 23094 89
all 23095
imp 23096 89
= 23087 22920
imp 23098 89
all 23099
imp 23100 89
+ 17568 282
s 23102
+ 23103 1
+ 15579 142
= 23104 23105
imp 23106 89
all 23107
imp 23108 89
+ 23105 1
= 23110 5
imp 23111 89
all 23112
imp 23113 89
= 23104 5
imp 23115 89
all 23116
imp 23117 89
imp 23114 23118
imp 23109 23119
* 1296 142
+ 23121 599
s 23122
+ 23123 1
= 23124 17
imp 23125 89
all 23126
imp 23127 89
= 23124 5
imp 23129 89
all 23130
imp 23131 89
imp 123 23132
imp 23128 23133
all 23134
s 656
spec 140 23136 4319
spec 23135 659 23137
spec 23120 656 23138
+ 17120 650
+ 23140 1
= 23141 22920
imp 23142 89
all 23143
imp 23144 89
= 23087 23140
imp 23146 89
all 23147
imp 23148 89
+ 17568 876
= 23104 23150
imp 23151 89
all 23152
imp 23153 89
+ 23150 1
= 23155 5
imp 23156 89
all 23157
imp 23158 89
imp 23159 23118
imp 23154 23160
+ 655 648
spec 23135 23162 23137
spec 23161 659 23163
+ 17120 648
+ 23165 1
= 23166 23140
imp 23167 89
all 23168
imp 23169 89
= 23087 23165
imp 23171 89
all 23172
imp 23173 89
+ 17568 650
= 23104 23175
imp 23176 89
all 23177
imp 23178 89
+ 23175 1
= 23180 5
imp 23181 89
all 23182
imp 23183 89
imp 23184 23118
imp 23179 23185
+ 655 386
spec 23135 23187 23137
spec 23186 23162 23188
= 23136 23187
= 23086 1
imp 23191 23118
spec 125 23136 4319
spec 23192 23187 23193
= 1 23165
addS 655 127
law 23196
refl 23187
law 23198
subst 23195 23187 23136 23197 23199
mp 23190 23194 23200
mp 23174 23189 23201
+ 17120 1
= 23203 17120
imp 23204 89
all 23205
imp 23206 89
+ 17568 1
= 23208 17568
imp 23209 89
all 23210
imp 23211 89
+ 17568 5
= 23180 23213
imp 23214 89
all 23215
imp 23216 89
imp 12055 23217
imp 23212 23218
+ 23121 1
= 23220 23121
imp 23221 89
all 23222
imp 23223 89
+ 23121 17
+ 23225 1
+ 23121 5
= 23226 23227
imp 23228 89
all 23229
imp 23230 89
imp 123 23231
imp 23224 23232
all 23233
+ 16413 1
= 23235 127
imp 23236 89
all 23237
imp 23238 89
+ 16413 17
+ 23240 1
= 23241 150
imp 23242 89
all 23243
imp 23244 89
imp 123 23245
imp 23239 23246
all 23247
all 23248
spec 159 655 4319
spec 23249 655 23250
spec 23234 386 23251
spec 23219 648 23252
spec 107 655 4319
mp 23207 23253 23254
mp 654 23255 4319
mp 23170 23202 23256
mp 23149 23164 23257
+ 1031 1
= 23259 22920
imp 23260 89
all 23261
imp 23262 89
= 23141 1031
imp 23264 89
all 23265
imp 23266 89
= 23155 15579
imp 23268 89
all 23269
imp 23270 89
= 15580 5
imp 23272 89
all 23273
imp 23274 89
imp 23275 23159
imp 23271 23276
+ 23121 1296
+ 23278 1
= 23279 17
imp 23280 89
all 23281
imp 23282 89
= 23279 5
imp 23284 89
all 23285
imp 23286 89
imp 123 23287
imp 23283 23288
all 23289
spec 140 23162 4319
spec 23290 658 23291
spec 23277 659 23292
* 650 183
+ 23294 1
= 23295 1031
imp 23296 89
all 23297
imp 23298 89
= 23141 23294
imp 23300 89
all 23301
imp 23302 89
* 876 386
= 23155 23304
imp 23305 89
all 23306
imp 23307 89
+ 23304 1
= 23309 5
imp 23310 89
all 23311
imp 23312 89
imp 23313 23159
imp 23308 23314
* 648 6
spec 23290 23316 23291
spec 23315 658 23317
= 23162 23316
= 23140 1
imp 23320 23159
spec 125 23162 4319
spec 23321 23316 23322
= 1 23294
mulS 648 5
law 23325
refl 23316
law 23327
subst 23324 23316 23162 23326 23328
mp 23319 23323 23329
mp 23303 23318 23330
= 23309 1184
imp 23332 89
all 23333
imp 23334 89
imp 6486 23335
imp 5399 23336
= 5406 1296
imp 23338 89
all 23339
imp 23340 89
= 15592 1297
imp 23342 89
all 23343
imp 23344 89
imp 123 23345
imp 23341 23346
all 23347
= 16316 127
imp 23349 89
all 23350
imp 23351 89
* 2871 17
+ 23353 1
= 23354 163
imp 23355 89
all 23356
imp 23357 89
imp 123 23358
imp 23352 23359
all 23360
all 23361
spec 172 648 4319
spec 23362 648 23363
spec 23348 6 23364
spec 23337 1 23365
mp 5395 23366 5421
mp 201 23367 4319
mp 23299 23331 23368
mp 23267 23293 23369
= 659 659
spec 23261 17 4319
mp 23371 23372 23026
intro 23373
mp 23263 23370 23374
mp 23145 23258 23375
mp 23101 23139 23376
= 659 656
= 22920 1
imp 23379 23114
spec 125 659 4319
spec 23380 656 23381
= 1 22902
refl 656
law 23384
subst 23383 656 282 4319 23385
subst 23379 282 656 23386 4319
mp 23378 23382 23387
mp 23097 23377 23388
mp 23091 23092 23389
intro 23390
imp 219 89
spec 646 1 4319
spec 645 5 23393
mp 23392 23394 4319
mp 201 23391 23395
intro 23396
dne 23397
intro 23398
intro 23399
intro 23400
gen 23401
gen 23402
gen 23403
gen 23404
gen 23405
gen 23406
mp 669 23085 23407
intro 23408
imp 5460 89
spec 225 1 4319
spec 224 5 23411
mp 219 23412 13762
imp 2351 136
spec 125 5 4319
spec 23414 1 23415
subst 5460 1 5 4319 5617
mp 119 23416 23417
mp 123 4319 23418
intro 23419
mp 23410 23413 23420
intro 23421
gen 23422
gen 23423
mp 647 23409 23424
intro 23425
+ 5 273
= 23427 142
spec 10957 273 4319
* 5 515
+ 17 23430
= 23431 1
spec 11489 273 11490
subst 23432 274 142 22868 23433
mp 23428 23429 23434
intro 23435
mp 10959 4319 23436
intro 23437
gen 23438
mp 277 22863 23439
intro 23440
dne 23441
intro 23442
gen 23443
gen 23444
gen 23445
gen 23446
mp 644 23426 23447
intro 23448
s 11945
* 23450 1
* 22153 17
s 23452
= 23451 23453
imp 23454 89
all 23455
imp 23456 89
imp 2304 23457
all 23458
imp 23459 89
all 23460
imp 219 455
imp 332 23462
all 23463
* 6 599
s 23465
* 23466 1
* 16027 17
s 23468
= 23467 23469
imp 23470 89
all 23471
imp 23472 89
imp 510 23473
all 23474
imp 23475 89
all 23476
imp 23477 89
imp 23464 23478
imp 447 23479
spec 529 17 4319
spec 23480 5 23481
mp 580 23482 4319
mp 587 23483 4319
+ 22158 127
= 5 23485
imp 23486 89
all 23487
imp 23488 89
imp 23489 89
imp 22726 23490
imp 23491 89
imp 786 21839
imp 770 23493
all 23494
all 23495
imp 23496 89
imp 23492 23497
imp 23498 89
imp 23499 89
all 23500
imp 23501 89
s 22865
* 514 282
+ 23504 17
* 23503 23505
+ 282 23506
= 23507 549
imp 23508 89
all 23509
imp 23510 89
imp 23511 89
imp 547 23512
imp 23513 89
* 22180 127
s 23515
* 22179 606
+ 23517 142
* 23516 23518
+ 606 23519
= 23520 608
imp 23521 89
all 23522
imp 23523 89
imp 23524 89
imp 605 23525
imp 23526 89
imp 615 23527
imp 598 23528
all 23529
all 23530
imp 23531 89
imp 23514 23532
imp 23533 89
s 405
* 267 142
+ 23536 5
* 23535 23537
+ 142 23538
spec 23500 23539 4319
= 25 514
imp 23541 89
all 23542
imp 23543 89
imp 136 15258
spec 190 5 4319
spec 23545 267 23546
= 143 514
imp 23548 89
all 23549
imp 23550 89
imp 6579 136
imp 11859 23552
imp 123 722
imp 1329 23554
all 23555
spec 140 5 4319
spec 23556 127 23557
spec 23553 267 23558
mp 10873 23559 4319
+ 15916 1
= 23561 514
imp 23562 89
all 23563
imp 23564 89
= 143 15916
imp 23566 89
all 23567
imp 23568 89
* 51 282
= 1344 23570
imp 23571 89
all 23572
imp 23573 89
+ 23570 1
= 23575 5
imp 23576 89
all 23577
imp 23578 89
imp 23579 6579
imp 23574 23580
imp 123 11867
imp 18101 23582
all 23583
spec 140 127 4319
spec 23584 14714 23585
spec 23581 267 23586
= 127 14714
spec 13633 14714 13634
= 1 15916
spec 56 127 4319
refl 14714
law 23592
subst 23590 14714 127 23591 23593
mp 23588 23589 23594
mp 23569 23587 23595
= 143 142
imp 23597 89
all 23598
imp 23599 89
= 23575 655
imp 23601 89
all 23602
imp 23603 89
imp 6579 23604
imp 7993 23605
+ 6926 1
= 23607 1031
imp 23608 89
all 23609
imp 23610 89
imp 123 23611
imp 5504 23612
all 23613
= 23607 163
imp 23615 89
all 23616
imp 23617 89
imp 123 23618
imp 580 23619
all 23620
all 23621
spec 172 51 4319
spec 23622 183 23623
spec 23614 127 23624
spec 23606 127 23625
mp 7989 23626 8002
spec 107 127 4319
mp 23600 23627 23628
mp 23565 23596 23629
mp 23551 23560 23630
mp 23544 23547 23631
mp 547 4319 23632
* 1 23537
+ 23634 142
* 23635 268
+ 23636 5
= 23539 23637
spec 23509 23635 4319
s 557
* 23640 23505
+ 282 23641
* 1 23505
+ 23643 282
* 23644 515
+ 23645 17
= 23642 23646
s 22727
* 22152 599
+ 23649 5
* 23648 23650
+ 599 23651
* 1 23650
+ 23653 599
* 23654 22153
+ 23655 5
= 23652 23656
all 23657
s 22750
* 22179 17
+ 23660 5
* 23659 23661
+ 17 23662
* 1 23661
+ 23664 17
* 23665 22180
+ 23666 5
= 23663 23667
all 23668
all 23669
spec 542 267 4319
spec 23670 142 23671
spec 23658 5 23672
spec 23647 1 23673
mp 23638 23639 23674
intro 23675
mp 23511 23633 23676
intro 23677
mp 23514 4319 23678
= 22805 23519
imp 23680 89
all 23681
imp 23682 89
* 21376 1
= 23684 5
imp 23685 89
all 23686
imp 23687 89
+ 777 5
= 23689 21413
imp 23690 89
all 23691
imp 23692 89
imp 23693 89
imp 21412 23694
imp 23695 89
imp 23688 23696
imp 21420 23697
+ 23649 127
* 23453 23699
= 184 21422
imp 23701 89
all 23702
imp 23703 89
+ 21427 17
= 810 23705
imp 23706 89
all 23707
imp 23708 89
imp 23709 89
imp 23704 23710
imp 23711 89
* 21422 1
= 23713 5
imp 23714 89
all 23715
imp 23716 89
+ 810 5
= 23718 23705
imp 23719 89
all 23720
imp 23721 89
imp 23722 89
imp 23704 23723
imp 23724 89
imp 23717 23725
imp 23712 23726
all 23727
= 184 21956
imp 23729 89
all 23730
imp 23731 89
+ 21961 17
= 1249 23733
imp 23734 89
all 23735
imp 23736 89
imp 23737 89
imp 23732 23738
imp 23739 89
* 21956 1
= 23741 5
imp 23742 89
all 23743
imp 23744 89
+ 1249 5
= 23746 23733
imp 23747 89
all 23748
imp 23749 89
imp 23750 89
imp 23732 23751
imp 23752 89
imp 23745 23753
imp 23740 23754
all 23755
all 23756
= 1511 549
imp 23758 89
all 23759
imp 23760 89
imp 23761 89
imp 547 23762
imp 23763 89
+ 1511 5
= 23765 549
imp 23766 89
all 23767
imp 23768 89
imp 23769 89
imp 547 23770
imp 23771 89
imp 561 23772
imp 23764 23773
all 23774
all 23775
all 23776
spec 575 599 4319
spec 23777 282 23778
spec 23757 5 23779
spec 23728 1 23780
spec 23698 23700 23781
mp 615 23782 4319
= 22805 23516
imp 23784 89
all 23785
imp 23786 89
* 876 606
s 23788
* 23789 142
s 23790
= 23684 23791
imp 23792 89
all 23793
imp 23794 89
* 23791 5
= 23684 23796
imp 23797 89
all 23798
imp 23799 89
imp 23795 23800
= 23713 17
imp 23802 89
all 23803
imp 23804 89
= 23713 69
imp 23806 89
all 23807
imp 23808 89
imp 23805 23809
all 23810
spec 352 23450 4319
spec 23811 23453 23812
spec 23801 23699 23813
* 6 606
s 23815
* 23816 1
= 23817 23791
imp 23818 89
all 23819
imp 23820 89
imp 11418 23821
spec 23822 5 4319
mp 598 23823 4319
mp 23787 23814 23824
mp 23683 23783 23825
intro 23826
intro 23827
gen 23828
gen 23829
mp 23531 23679 23830
intro 23831
mp 23534 23540 23832
intro 23833
mp 23502 4319 23834
intro 23835
gen 23836
mp 23461 23484 23837
intro 23838
dne 23839
intro 23840
intro 23841
intro 23842
gen 23843
gen 23844
gen 23845
gen 23846
mp 639 23449 23847
intro 23848
mp 547 4319 4319
intro 23850
intro 23851
mp 555 4319 23852
intro 23853
dne 23854
mp 547 4319 23855
mp 553 4319 4319
intro 23857
intro 23858
mp 555 4319 23859
intro 23860
dne 23861
= 8893 23485
imp 23863 89
all 23864
imp 23865 89
= 22727 17
imp 23867 89
all 23868
+ 606 127
+ 22185 142
= 23870 23871
imp 23872 89
all 23873
imp 23874 89
* 8 22153
+ 23876 127
= 8893 23877
spec 23873 8 4319
* 18 22180
+ 23880 142
= 13058 23881
* 5 22153
+ 23883 127
refl 599
law 23885
subst 2547 599 23884 4319 23886
* 17 22180
+ 23888 142
+ 23889 1
= 23890 23881
* 22180 5
= 1 23892
refl 22727
law 23894
subst 23893 22727 17 4319 23895
subst 1665 17 22727 23896 12183
+ 23889 23892
= 23898 1
* 1 10576
* 5 10576
+ 283 127
+ 23901 23902
+ 5 23903
+ 12056 23904
+ 23900 23905
+ 1 23906
= 1 23881
= 23881 1
+ 23901 283
+ 5 23910
+ 12056 23911
+ 23900 23912
+ 1 23913
+ 23914 127
* 5 6256
* 17 6256
+ 23917 12649
+ 17 23918
+ 937 23919
+ 23916 23920
+ 5 23921
+ 23922 142
= 23923 1
+ 23913 127
+ 1 23925
+ 23921 142
+ 5 23927
= 23928 8
= 23927 1
+ 23912 127
+ 23900 23931
+ 23920 142
+ 23916 23933
+ 23916 1
= 23934 23935
= 23933 1
+ 23911 127
+ 12056 23938
+ 23919 142
+ 937 23940
+ 937 1
= 23941 23942
= 23940 1
+ 23910 127
+ 5 23945
+ 23918 142
+ 17 23947
= 23948 25
+ 23918 1
+ 12649 1
+ 23917 23951
= 23950 23952
* 127 6262
+ 23954 5
+ 23955 1
+ 23954 8
= 23956 23957
all 23958
spec 23 23901 4319
spec 23959 283 23960
spec 23953 127 23961
refl 23946
law 23963
subst 23949 23945 23903 23962 23964
+ 23919 1
+ 17 23950
= 23966 23967
+ 127 8
= 174 23969
all 23970
spec 23 5 4319
spec 23971 23910 23972
spec 23968 127 23973
subst 23944 23946 23904 23965 23974
refl 23939
law 23976
subst 23943 23938 23904 23975 23977
+ 23920 1
+ 937 23966
= 23979 23980
+ 12784 5
+ 23982 1
+ 12784 8
= 23983 23984
all 23985
spec 23 12056 4319
spec 23986 23911 23987
spec 23981 127 23988
subst 23937 23939 23905 23978 23989
refl 23932
law 23991
subst 23936 23931 23905 23990 23992
+ 23921 1
+ 23916 23979
= 23994 23995
* 17 6262
+ 23997 5
+ 23998 1
+ 23997 8
= 23999 24000
all 24001
spec 23 23900 4319
spec 24002 23912 24003
spec 23996 127 24004
subst 23930 23932 23906 23993 24005
refl 23926
law 24007
subst 23929 23925 23906 24006 24008
+ 23922 1
+ 5 23994
= 24010 24011
spec 23 1 4319
spec 22 23913 24013
spec 24012 127 24014
subst 23924 23926 23907 24009 24015
= 23881 11986
= 23880 1
+ 10576 282
+ 51 24019
* 13 24020
+ 6256 599
+ 51 24022
* 13475 24023
= 24024 1
+ 23900 12056
+ 1 24026
+ 24027 23911
+ 23916 937
+ 5 24029
+ 24030 23919
= 24031 1
+ 24026 23911
+ 1 24033
+ 24029 23919
+ 5 24035
= 24036 8
+ 24029 1
+ 23916 23942
= 24038 24039
spec 24002 12056 24003
spec 24040 23911 24041
refl 24034
law 24043
subst 24037 24033 23913 24042 24044
+ 24030 1
+ 5 24038
= 24046 24047
spec 22 24026 24013
spec 24048 23911 24049
subst 24032 24034 23914 24045 24050
* 1 24020
* 5 24020
+ 24052 24053
* 5 24023
* 17 24023
+ 24055 24056
= 24057 1
+ 24027 24053
+ 24030 24056
= 24060 24046
= 24056 1
* 5 51
* 5 24019
+ 24063 24064
* 17 24022
+ 10344 24066
= 24067 1
+ 5 24064
+ 17 24066
= 24070 25
+ 6256 1
* 17 24072
+ 23917 70
= 24073 24074
* 127 8
+ 163 341
= 24076 24077
all 24078
spec 74 5 4319
spec 24079 10576 24080
spec 24075 282 24081
refl 24069
law 24083
subst 24071 24064 23910 24082 24084
+ 1 24066
= 24067 24086
refl 24065
law 24088
subst 24087 24063 5 19898 24089
subst 24068 24069 23911 24085 24090
* 17 319
+ 10344 70
= 24092 24093
spec 24079 51 24080
spec 24094 24019 24095
subst 24062 24065 23911 24091 24096
refl 24059
law 24098
subst 24061 24053 23911 24097 24099
+ 1 24056
= 24057 24101
= 24055 1
* 1 24019
+ 52 24104
* 5 24022
+ 24063 24106
= 24107 1
+ 1 24104
+ 5 24106
= 24110 8
* 5 24072
+ 23916 59
= 24112 24113
spec 74 1 4319
spec 73 10576 24115
spec 24114 282 24116
refl 24109
law 24118
subst 24111 24104 24026 24117 24119
+ 1 24106
= 24107 24121
spec 53 1 4319
refl 24105
law 24124
subst 24122 52 1 24123 24125
subst 24108 24109 24027 24120 24126
* 5 319
+ 24063 59
= 24128 24129
spec 73 51 24115
spec 24130 24019 24131
subst 24103 24105 24027 24127 24132
refl 24054
law 24134
subst 24102 24052 24027 24133 24135
subst 24058 24059 24028 24100 24136
* 13475 1
+ 59 70
= 24138 24139
spec 80 1 4319
spec 79 5 24141
spec 24140 24020 24142
subst 24025 24054 24028 24137 24143
subst 24025 24028 23914 24051 24144
* 13 22153
* 13475 22180
= 24147 24138
= 22180 1
+ 24019 51
+ 24022 51
= 24151 1
+ 10576 6343
+ 6256 319
+ 51 24072
= 24154 24155
+ 6262 8
+ 5 6283
= 24157 24158
all 24159
spec 34 10576 4319
spec 24160 51 24161
spec 24156 282 24162
+ 10576 6374
+ 599 51
+ 6256 24165
= 24166 24072
spec 13130 51 13131
refl 24164
law 24169
subst 24167 6374 6343 24168 24170
+ 24022 1
+ 6256 1503
= 24172 24173
+ 6262 5
+ 24175 1
= 24176 24157
all 24177
spec 23 10576 4319
spec 24178 282 24179
spec 24174 51 24180
subst 24152 24164 24153 24171 24181
subst 24152 24153 24020 24163 24182
s 24019
= 1 24151
+ 24019 0
s 24186
+ 24022 0
s 24188
= 24189 208
add0 24019
law 24191
refl 24187
law 24193
subst 24190 24186 24019 24192 24194
addS 24019 0
law 24196
subst 24152 24187 24184 24195 24197
refl 24150
law 24199
subst 24185 24150 24184 24198 24200
= 22180 208
= 22179 1
* 6341 282
* 6343 599
= 24205 1
+ 282 10576
spec 13130 10576 13131
+ 23570 10576
* 51 599
+ 24210 6256
+ 1 6256
= 24211 24212
spec 56 282 4319
refl 24209
law 24215
subst 24213 23570 282 24214 24216
* 6343 1
+ 55 1283
= 24218 24219
spec 15525 142 15526
spec 24220 282 24221
subst 24206 24209 24207 24217 24222
subst 24206 24207 24019 24208 24223
= 22179 12672
refl 22152
law 24226
subst 24225 648 6341 6393 24227
subst 24203 24204 24019 24224 24228
refl 22153
law 24230
subst 24202 22152 24019 24229 24231
subst 24149 24184 24150 24201 24232
subst 24149 24150 24020 24183 24233
refl 24146
law 24235
subst 24148 22153 24020 24234 24236
= 23880 22185
refl 23876
law 24239
subst 24238 8 13 13493 24240
subst 24018 24146 24021 24237 24241
subst 24018 24021 23914 24145 24242
refl 23877
law 24244
subst 24017 23876 23914 24243 24245
subst 23909 23915 23907 24016 24246
subst 23908 23877 23907 24247 24245
+ 23904 24027
+ 12649 142
+ 23917 24250
+ 17 24251
+ 24252 24030
= 24253 1
+ 12056 23903
+ 23900 24255
+ 1 24256
+ 5 24257
+ 937 24251
+ 23916 24259
+ 5 24260
+ 17 24261
= 24262 1
+ 5 24256
+ 1 24264
+ 17 24260
+ 5 24266
= 24267 8
= 24266 1
+ 5 24255
+ 23900 24270
+ 17 24259
+ 23916 24272
= 24273 23935
+ 17 23942
+ 937 25
= 24275 24276
+ 5 128
= 23969 24278
all 24279
spec 34 5 4319
spec 24280 12056 24281
spec 24277 23903 24282
refl 24271
law 24284
subst 24274 24270 23905 24283 24285
+ 17 23935
+ 23916 25
= 24287 24288
spec 24280 23900 24281
spec 24289 24255 24290
subst 24269 24271 23906 24286 24291
refl 24265
law 24293
subst 24268 24264 23906 24292 24294
spec 24280 1 24281
spec 32 24256 24296
subst 24263 24265 23907 24295 24297
+ 23903 24027
+ 5 24299
+ 24251 24030
+ 17 24301
= 24302 25
= 24301 1
+ 12056 23902
+ 23900 24305
+ 1 24306
+ 23901 24307
+ 937 24250
+ 23916 24309
+ 5 24310
+ 23917 24311
= 24312 1
+ 23901 24306
+ 1 24314
+ 23917 24310
+ 5 24316
= 24317 8
= 24316 1
+ 23901 24305
+ 23900 24320
+ 23917 24309
+ 23916 24322
= 24323 23935
+ 23917 23942
+ 23917 1
+ 937 24326
= 24325 24327
+ 23954 1
+ 5 24329
= 23957 24330
all 24331
spec 34 23901 4319
spec 24332 12056 24333
spec 24328 23902 24334
refl 24321
law 24336
subst 24324 24320 24255 24335 24337
+ 23917 23935
+ 23916 24326
= 24339 24340
spec 24332 23900 24333
spec 24341 24305 24342
subst 24319 24321 24256 24338 24343
refl 24315
law 24345
subst 24318 24314 24256 24344 24346
+ 23917 8
+ 5 24326
= 24348 24349
spec 24332 1 24333
spec 24350 24306 24351
subst 24313 24315 24257 24347 24352
+ 23902 24027
+ 23901 24354
+ 24250 24030
+ 23917 24356
= 24357 24326
= 24356 1
+ 12056 127
+ 23900 24360
+ 1 24361
+ 283 24362
+ 937 142
+ 23916 24364
+ 5 24365
+ 12649 24366
= 24367 1
+ 283 24361
+ 1 24369
+ 12649 24365
+ 5 24371
= 24372 8
= 24371 1
+ 283 24360
+ 23900 24375
+ 12649 24364
+ 23916 24377
= 24378 23935
+ 12649 23942
+ 937 23951
= 24380 24381
+ 12714 8
+ 12714 1
+ 5 24384
= 24383 24385
all 24386
spec 34 283 4319
spec 24387 12056 24388
spec 24382 127 24389
refl 24376
law 24391
subst 24379 24375 24305 24390 24392
+ 12649 23935
+ 23916 23951
= 24394 24395
spec 24387 23900 24388
spec 24396 24360 24397
subst 24374 24376 24306 24393 24398
refl 24370
law 24400
subst 24373 24369 24306 24399 24401
+ 12649 8
+ 5 23951
= 24403 24404
spec 24387 1 24388
spec 24405 24361 24406
subst 24368 24370 24307 24402 24407
+ 127 24027
+ 283 24409
+ 142 24030
+ 12649 24411
= 24412 23951
= 24411 1
+ 127 24026
+ 1 24415
+ 142 24029
+ 5 24417
= 24418 8
= 24417 1
+ 127 12056
+ 23900 24421
+ 142 937
+ 23916 24423
= 24424 23935
spec 12657 12056 12658
refl 24422
law 24427
subst 24425 24421 24360 24426 24428
+ 142 23935
+ 23916 143
= 24430 24431
+ 282 8
+ 5 1344
= 24433 24434
all 24435
spec 34 127 4319
spec 24436 23900 24437
spec 24432 12056 24438
subst 24420 24422 24361 24429 24439
refl 24416
law 24441
subst 24419 24415 24361 24440 24442
spec 24436 1 24437
spec 20179 24026 24444
subst 24414 24416 24362 24443 24445
refl 24410
law 24447
subst 24413 24409 24362 24446 24448
+ 24250 1
+ 12649 143
= 24450 24451
+ 12714 5
+ 24453 1
= 24454 24383
all 24455
spec 23 283 4319
spec 24456 127 24457
spec 24452 24027 24458
subst 24359 24410 24363 24449 24459
subst 24359 24363 24307 24408 24460
refl 24355
law 24462
subst 24358 24354 24307 24461 24463
+ 24251 1
+ 23917 24450
= 24465 24466
spec 23959 23902 23960
spec 24467 24027 24468
subst 24304 24355 24308 24464 24469
subst 24304 24308 24257 24353 24470
refl 24300
law 24472
subst 24303 24299 24257 24471 24473
+ 24252 1
+ 17 24465
= 24475 24476
spec 23971 23903 23972
spec 24477 24027 24478
subst 24254 24300 24258 24474 24479
subst 24254 24258 23907 24298 24480
+ 23904 22727
+ 24252 23892
= 24483 24475
= 23892 1
* 24020 1
* 24023 5
= 24487 1
* 24019 1
+ 55 24489
* 24022 5
+ 248 24491
= 24492 1
+ 1 24489
+ 5 24491
= 24495 8
= 24491 1
+ 19399 1283
* 6256 5
+ 24499 10651
= 24500 1
+ 23900 1283
+ 23916 10651
= 24503 23935
= 1554 12672
spec 66 282 4319
spec 24505 1 24506
refl 24502
law 24508
subst 24504 1283 12056 24507 24509
= 24500 13782
= 24499 1
* 142 12056
* 282 937
= 24514 1
* 4951 282
* 283 1
* 5 1283
= 24517 24518
spec 85 142 9813
spec 24519 282 24520
* 1428 282
* 2210 599
= 24523 12672
spec 19370 1 19371
refl 24522
law 24526
subst 24524 1428 4951 24525 24527
= 1 24523
spec 20939 1 20940
spec 9868 282 24530
subst 24529 24522 24513 24531 24527
subst 24515 24522 24516 24528 24532
subst 24515 24516 23900 24521 24533
* 282 10651
= 24535 1283
refl 19400
law 24537
subst 24536 1283 12056 24507 24538
* 6256 1
* 282 1554
= 24540 24541
spec 20939 282 20940
spec 24542 1 24543
subst 24512 19400 24513 24539 24544
subst 24512 24513 23900 24534 24545
refl 24498
law 24547
subst 24511 19399 23900 24546 24548
subst 24501 24502 24026 24510 24549
* 24022 1
+ 24540 1554
= 24551 24552
* 24175 1
* 6262 1
+ 24555 59
= 24554 24556
all 24557
spec 80 10576 4319
spec 24558 282 24559
spec 24553 1 24560
subst 24497 24498 24026 24550 24561
refl 24494
law 24563
subst 24496 24489 24026 24562 24564
+ 1 24491
= 24492 24566
refl 24490
law 24568
subst 24567 55 1 14573 24569
subst 24493 24494 24027 24565 24570
* 24023 1
+ 55 24551
= 24572 24573
spec 15525 24019 15526
spec 24574 1 24575
subst 24488 24490 24027 24571 24576
= 23892 64
subst 24578 22153 24020 24234 23895
subst 24485 24486 24027 24577 24579
refl 24482
law 24581
subst 24484 22727 24027 24580 24582
+ 1 23892
= 23898 24584
= 23889 1
= 23889 11986
= 23888 1
= 23888 70
refl 23883
law 24590
subst 24589 22153 24020 24234 24591
subst 24588 24053 23911 24097 24592
refl 23884
law 24594
subst 24587 23883 23911 24593 24595
subst 24586 23938 23904 23975 24596
+ 23884 22727
refl 24598
law 24599
subst 24585 23884 23904 24597 24600
subst 23899 24482 24249 24583 24601
subst 23899 24249 23907 24481 24602
subst 23899 23907 23877 24248 24603
subst 23891 22727 17 23897 24604
subst 23882 23884 599 23887 24605
mp 23878 23879 24606
intro 24607
mp 23875 4319 24608
intro 24609
gen 24610
mp 23869 4319 24611
intro 24612
dne 24613
mp 23866 4319 24614
intro 24615
gen 24616
mp 552 23862 24617
intro 24618
dne 24619
mp 566 23856 24620
intro 24621
intro 24622
intro 24623
gen 24624
gen 24625
gen 24626
gen 24627
gen 24628
mp 576 23849 24629
intro 24630
* 753 2337
+ 127 24632
= 24633 1
* 127 127
* 17 24635
* 1 24636
+ 17 2464
+ 5 24638
+ 24637 24639
+ 9802 24640
+ 9793 24641
+ 64 24642
* 5 2337
+ 24644 127
* 24645 648
+ 24646 17
= 1 24647
= 24647 1
+ 24637 24638
+ 9802 24650
+ 9793 24651
+ 64 24652
+ 24653 5
* 5 2459
* 142 142
* 127 24656
* 5 24657
+ 127 9804
+ 24658 24659
+ 9805 24660
+ 24655 24661
+ 9809 24662
+ 24663 17
= 24664 1
+ 24652 5
+ 64 24666
+ 24662 17
+ 9809 24668
+ 9809 1
= 24669 24670
= 24668 1
+ 24651 5
+ 9793 24673
+ 24661 17
+ 24655 24675
+ 24655 1
= 24676 24677
= 24675 1
+ 24650 5
+ 9802 24680
+ 24660 17
+ 9805 24682
+ 9805 1
= 24683 24684
= 24682 1
+ 24638 5
+ 24637 24687
+ 24659 17
+ 24658 24689
+ 24658 1
= 24690 24691
= 24689 1
+ 5 2464
+ 17 24694
+ 127 25
+ 17 128
= 24696 24697
spec 20180 5 20181
spec 24698 2464 24699
+ 2464 5
+ 17 24701
+ 9804 17
+ 127 24703
= 24704 128
+ 9804 1
+ 1 9804
= 24706 24707
spec 15 2464 4319
spec 24708 5 24709
refl 24702
law 24711
subst 24705 24701 24694 24710 24712
+ 24659 1
+ 127 24706
= 24714 24715
spec 20194 2464 20195
spec 24716 5 24717
subst 24693 24702 24695 24713 24718
subst 24693 24695 24639 24700 24719
refl 24688
law 24721
subst 24692 24687 24639 24720 24722
+ 24660 1
+ 24658 24714
= 24724 24725
* 282 282
* 142 24727
* 17 24728
+ 24729 5
+ 24730 1
+ 24729 8
= 24731 24732
all 24733
spec 23 24637 4319
spec 24734 24638 24735
spec 24726 5 24736
subst 24686 24688 24640 24723 24737
refl 24681
law 24739
subst 24685 24680 24640 24738 24740
+ 24661 1
+ 9805 24724
= 24742 24743
* 17 10576
+ 24745 5
+ 24746 1
+ 24745 8
= 24747 24748
all 24749
spec 23 9802 4319
spec 24750 24650 24751
spec 24744 5 24752
subst 24679 24681 24641 24741 24753
refl 24674
law 24755
subst 24678 24673 24641 24754 24756
+ 24662 1
+ 24655 24742
= 24758 24759
* 17 884
+ 24761 5
+ 24762 1
+ 24761 8
= 24763 24764
all 24765
spec 23 9793 4319
spec 24766 24651 24767
spec 24760 5 24768
subst 24672 24674 24642 24757 24769
refl 24667
law 24771
subst 24671 24666 24642 24770 24772
+ 24663 1
+ 9809 24758
= 24774 24775
+ 24701 1
+ 2464 8
= 24777 24778
all 24779
spec 23 64 4319
spec 24780 24652 24781
spec 24776 5 24782
subst 24665 24667 24643 24773 24783
= 24647 42
= 24646 1
+ 9802 17
+ 64 24787
* 24788 15498
+ 9805 127
+ 9809 24790
* 24791 6341
= 24792 1
+ 64 9793
+ 24794 24651
+ 9809 24655
+ 24796 1
+ 9809 24677
= 24797 24798
spec 24780 9793 24781
spec 24799 24651 24800
* 64 15498
* 24787 15498
+ 24802 24803
* 9809 6341
* 24790 6341
+ 24805 24806
= 24807 1
+ 24794 24803
+ 24796 24806
= 24810 24797
= 24806 1
+ 9802 24637
+ 24813 24638
+ 9805 24658
+ 24815 1
+ 9805 24691
= 24816 24817
spec 24750 24637 24751
spec 24818 24638 24819
* 9802 15498
* 17 15498
+ 24821 24822
* 9805 6341
* 127 6341
+ 24824 24825
= 24826 1
+ 24813 24822
+ 24815 24825
= 24829 24816
= 24825 1
+ 10344 2464
* 127 51
+ 24833 9804
= 24834 24707
refl 24832
law 24836
subst 24835 10344 17 10345 24837
* 127 319
+ 24833 341
= 24839 24840
* 142 8
+ 2242 1428
= 24842 24843
all 24844
spec 74 17 4319
spec 24845 51 24846
spec 24841 127 24847
subst 24831 24832 24638 24838 24848
refl 24828
law 24850
subst 24830 24822 24638 24849 24851
+ 1 24825
= 24826 24853
= 24824 1
* 9802 51
* 9802 127
+ 24856 24857
* 9805 51
* 9805 142
+ 24859 24860
= 24861 1
+ 9802 24857
+ 9805 24860
= 24864 24684
= 24860 1
* 2464 127
* 1 24867
* 9804 142
* 5 24869
= 24870 59
spec 10825 127 10826
refl 24868
law 24873
subst 24871 24867 24636 24872 24874
* 9805 1
* 5 10823
= 24876 24877
spec 85 2464 9813
spec 24878 127 24879
subst 24866 24868 24637 24875 24880
refl 24863
law 24882
subst 24865 24857 24637 24881 24883
+ 1 24860
= 24861 24885
spec 53 9802 4319
refl 24858
law 24888
subst 24886 24856 9802 24887 24889
subst 24862 24863 24813 24884 24890
* 9805 319
+ 24859 24876
= 24892 24893
* 24745 8
* 24745 5
* 24745 1
+ 24896 24897
= 24895 24898
all 24899
spec 74 9802 4319
spec 24900 51 24901
spec 24894 127 24902
subst 24855 24858 24813 24891 24903
refl 24823
law 24905
subst 24854 24821 24813 24904 24906
subst 24827 24828 24814 24852 24907
* 24790 1
+ 24876 341
= 24909 24910
* 24746 1
+ 24897 59
= 24912 24913
all 24914
spec 80 9802 4319
spec 24915 17 24916
spec 24911 15498 24917
subst 24812 24823 24814 24908 24918
subst 24812 24814 24651 24820 24919
refl 24809
law 24921
subst 24811 24803 24651 24920 24922
+ 1 24806
= 24807 24924
= 24805 1
* 64 51
* 64 127
+ 24927 24928
* 9809 51
* 9809 142
+ 24930 24931
= 24932 1
+ 64 24928
+ 9809 24931
= 24935 24670
spec 9812 127 9814
refl 24934
law 24938
subst 24936 24928 9793 24937 24939
+ 1 24931
= 24932 24941
spec 53 64 4319
refl 24929
law 24944
subst 24942 24927 64 24943 24945
subst 24933 24934 24794 24940 24946
* 9809 319
+ 24930 9810
= 24948 24949
* 2464 8
* 2464 5
+ 24952 10791
= 24951 24953
all 24954
spec 74 64 4319
spec 24955 51 24956
spec 24950 127 24957
subst 24926 24929 24794 24947 24958
refl 24804
law 24960
subst 24925 24802 24794 24959 24961
subst 24808 24809 24795 24923 24962
* 24791 1
+ 9810 24909
= 24964 24965
* 24701 1
+ 10791 59
= 24967 24968
all 24969
spec 80 64 4319
spec 24970 24787 24971
spec 24966 15498 24972
subst 24793 24804 24795 24963 24973
subst 24793 24795 24653 24801 24974
* 24788 386
* 24791 648
= 24977 24964
refl 24976
law 24979
subst 24978 386 15498 15547 24980
* 1 648
= 24646 24982
= 24645 1
+ 64 9802
+ 24985 17
+ 9809 9805
+ 24987 1
+ 9809 24684
= 24988 24989
spec 24780 9802 24781
spec 24990 17 24991
= 24645 13058
= 24644 1
* 1 24694
* 5 25
+ 9809 59
= 24996 24997
spec 73 5 24115
spec 24998 2464 24999
= 24644 59
= 2337 1
= 2337 42
refl 532
law 25004
subst 25003 436 2464 4954 25005
subst 25002 24701 24694 24710 25006
refl 535
law 25008
subst 25001 532 24694 25007 25009
subst 24994 24995 24985 25000 25010
refl 536
law 25012
subst 24993 535 24985 25011 25013
subst 24984 24986 24788 24992 25014
refl 537
law 25016
subst 24983 536 24788 25015 25017
subst 24786 24976 24789 24981 25018
subst 24786 24789 24653 24975 25019
refl 538
law 25021
subst 24785 537 24653 25020 25022
subst 24649 24654 24643 24784 25023
subst 24648 538 24643 25024 25022
+ 24637 24694
+ 9802 25026
+ 9793 25027
+ 64 25028
+ 17 25029
+ 17 9804
+ 24658 25031
+ 9805 25032
+ 24655 25033
+ 9809 25034
+ 127 25035
= 25036 1
+ 17 25028
+ 64 25038
+ 127 25034
+ 9809 25040
= 25041 24670
= 25040 1
+ 17 25027
+ 9793 25044
+ 127 25033
+ 24655 25046
= 25047 24677
= 25046 1
+ 17 25026
+ 9802 25050
+ 127 25032
+ 9805 25052
= 25053 24684
= 25052 1
+ 24637 24695
+ 127 25031
+ 24658 25057
= 25058 24691
refl 25056
law 25060
subst 25059 24695 24639 24700 25061
+ 127 24691
+ 24658 128
= 25063 25064
spec 20180 24637 20181
spec 25065 24694 25066
subst 25055 25056 24640 25062 25067
refl 25051
law 25069
subst 25054 25050 24640 25068 25070
+ 127 24684
+ 9805 128
= 25072 25073
spec 20180 9802 20181
spec 25074 25026 25075
subst 25049 25051 24641 25071 25076
refl 25045
law 25078
subst 25048 25044 24641 25077 25079
+ 127 24677
+ 24655 128
= 25081 25082
spec 20180 9793 20181
spec 25083 25027 25084
subst 25043 25045 24642 25080 25085
refl 25039
law 25087
subst 25042 25038 24642 25086 25088
+ 127 24670
+ 9809 128
= 25090 25091
spec 20180 64 20181
spec 25092 25028 25093
subst 25037 25039 24643 25089 25094
= 24633 128
= 24632 1
+ 1 1058
+ 51 25098
* 25099 24694
+ 5 9849
+ 51 25101
* 25102 25031
= 25103 1
+ 9793 24813
+ 64 25105
+ 24694 25106
+ 24655 24815
+ 9809 25108
+ 25031 25109
= 25110 1
+ 24637 2464
+ 9802 25112
+ 9793 25113
+ 64 25114
+ 5 25115
+ 24658 9804
+ 9805 25117
+ 24655 25118
+ 9809 25119
+ 17 25120
= 25121 1
+ 5 25114
+ 64 25123
+ 17 25119
+ 9809 25125
= 25126 24670
= 25125 1
+ 5 25113
+ 9793 25129
+ 17 25118
+ 24655 25131
= 25132 24677
= 25131 1
+ 5 25112
+ 9802 25135
+ 17 25117
+ 9805 25137
= 25138 24684
+ 17 24691
+ 24658 25
= 25140 25141
spec 24280 24637 24281
spec 25142 2464 25143
refl 25136
law 25145
subst 25139 25135 25026 25144 25146
+ 17 24684
+ 9805 25
= 25148 25149
spec 24280 9802 24281
spec 25150 25112 25151
subst 25134 25136 25027 25147 25152
refl 25130
law 25154
subst 25133 25129 25027 25153 25155
+ 17 24677
+ 24655 25
= 25157 25158
spec 24280 9793 24281
spec 25159 25113 25160
subst 25128 25130 25028 25156 25161
refl 25124
law 25163
subst 25127 25123 25028 25162 25164
+ 17 24670
+ 9809 25
= 25166 25167
spec 24280 64 24281
spec 25168 25114 25169
subst 25122 25124 25029 25165 25170
+ 2464 25106
+ 5 25172
+ 9804 25109
+ 17 25174
= 25175 25
= 25174 1
+ 2464 25105
+ 64 25178
+ 9804 25108
+ 9809 25180
= 25181 24670
= 25180 1
+ 2464 24813
+ 9793 25184
+ 9804 24815
+ 24655 25186
= 25187 24677
= 25186 1
+ 2464 24637
+ 9802 25190
+ 9804 24658
+ 9805 25192
= 25193 24684
spec 24708 24637 24709
refl 25191
law 25196
subst 25194 25190 25112 25195 25197
+ 9804 24684
+ 9805 24706
= 25199 25200
+ 10576 8
+ 10576 1
+ 5 25203
= 25202 25204
all 25205
spec 34 2464 4319
spec 25206 9802 25207
spec 25201 24637 25208
subst 25189 25191 25113 25198 25209
refl 25185
law 25211
subst 25188 25184 25113 25210 25212
+ 9804 24677
+ 24655 24706
= 25214 25215
spec 25206 9793 25207
spec 25216 24813 25217
subst 25183 25185 25114 25213 25218
refl 25179
law 25220
subst 25182 25178 25114 25219 25221
+ 9804 24670
+ 9809 24706
= 25223 25224
spec 25206 64 25207
spec 25225 25105 25226
subst 25177 25179 25115 25222 25227
refl 25173
law 25229
subst 25176 25172 25115 25228 25230
+ 25031 1
+ 17 24706
= 25232 25233
spec 23971 2464 23972
spec 25234 25106 25235
subst 25111 25173 25116 25231 25236
subst 25111 25116 25029 25171 25237
* 51 24694
* 25098 24694
+ 25239 25240
* 51 25031
* 25101 25031
+ 25242 25243
= 25244 1
+ 24694 25240
+ 25031 25243
= 25247 25232
= 25243 1
+ 9793 24637
+ 24985 25250
+ 24655 24658
+ 24987 25252
= 25253 1
+ 9802 25250
+ 64 25255
+ 9805 25252
+ 9809 25257
= 25258 24670
+ 9805 24677
+ 24655 24684
= 25260 25261
+ 24745 1
+ 5 25263
= 24748 25264
all 25265
spec 34 9802 4319
spec 25266 9793 25267
spec 25262 24637 25268
refl 25256
law 25270
subst 25259 25255 25105 25269 25271
spec 24990 25250 24991
subst 25254 25256 25106 25272 25273
* 1058 24694
+ 24995 25275
* 5 25031
* 9849 25031
+ 25277 25278
= 25279 1
+ 24985 25275
+ 24987 25278
= 25282 24988
= 25278 1
* 1058 5
* 1058 2464
+ 25285 25286
* 9849 17
* 9849 9804
+ 25288 25289
= 25290 1
+ 9793 25286
+ 24655 25289
= 25293 24677
= 25289 1
* 127 2464
* 1 25296
* 142 9804
* 5 25298
= 25299 59
= 25298 1
* 436 127
* 2336 142
= 25303 4951
refl 25302
law 25305
subst 25304 436 2464 4954 25306
= 1 25303
* 142 341
= 10772 25309
spec 9869 17 9870
spec 25310 127 25311
subst 25308 25302 25296 25312 25306
subst 25301 25302 24867 25307 25313
subst 25301 24867 24636 24872 25314
refl 25297
law 25316
subst 25300 25296 24636 25315 25317
spec 9852 2464 9853
subst 25295 25297 24637 25318 25319
refl 25292
law 25321
subst 25294 25286 24637 25320 25322
+ 1 25289
= 25290 25324
= 25288 1
* 5 161
= 25327 59
refl 8704
law 25329
subst 25328 163 9783 15361 25330
spec 9852 5 9853
subst 25326 8704 9793 25331 25332
refl 25287
law 25334
subst 25325 25285 9793 25333 25335
subst 25291 25292 25250 25323 25336
* 9849 25
+ 25288 9850
= 25338 25339
* 2454 8
* 2454 5
* 2454 1
+ 25342 25343
= 25341 25344
all 25345
spec 74 1058 4319
spec 25346 5 25347
spec 25340 2464 25348
subst 25284 25287 25250 25337 25349
refl 25281
law 25351
subst 25283 25275 25250 25350 25352
+ 1 25278
= 25279 25354
refl 25276
law 25356
subst 25355 24995 24985 25000 25357
subst 25280 25281 25251 25353 25358
* 25101 1
+ 59 9850
= 25360 25361
spec 79 1058 24141
spec 25362 24694 25363
subst 25249 25276 25251 25359 25364
subst 25249 25251 25106 25274 25365
refl 25246
law 25367
subst 25248 25240 25106 25366 25368
+ 1 25243
= 25244 25370
= 25242 1
* 51 2464
+ 248 25373
* 51 9804
+ 6926 25375
= 25376 1
+ 5 25373
+ 17 25375
= 25379 25
spec 56 2464 4319
refl 25378
law 25382
subst 25380 25373 2464 25381 25383
+ 1 25375
= 25376 25385
refl 25374
law 25387
subst 25386 248 5 15513 25388
subst 25377 25378 24694 25384 25389
* 51 25
+ 6926 55
= 25391 25392
* 51 8
+ 248 55
= 25394 25395
all 25396
spec 74 51 4319
spec 25397 5 25398
spec 25393 2464 25399
subst 25372 25374 24694 25390 25400
refl 25241
law 25402
subst 25371 25239 24694 25401 25403
subst 25245 25246 25107 25369 25404
* 25102 1
+ 55 25360
= 25406 25407
spec 15525 25098 15526
spec 25408 24694 25409
subst 25104 25241 25107 25405 25410
subst 25104 25107 25029 25238 25411
* 25099 532
* 25102 2337
= 25414 25406
refl 25413
law 25416
subst 25415 532 24694 25007 25417
* 1 2337
= 24632 25419
= 753 1
+ 25098 51
+ 25101 51
= 25423 1
+ 51 1058
+ 1 25425
+ 5 319
+ 51 8
= 25427 25428
spec 34 1 4319
spec 33 51 25430
spec 25429 1058 25431
+ 1058 51
+ 1 25433
+ 9849 51
+ 5 25435
= 25436 8
+ 9849 1
+ 1 9849
= 25438 25439
spec 15 1058 4319
spec 25440 51 25441
refl 25434
law 25443
subst 25437 25433 25425 25442 25444
+ 25101 1
+ 5 25438
= 25446 25447
spec 22 1058 24013
spec 25448 51 25449
subst 25424 25434 25426 25445 25450
subst 25424 25426 25099 25432 25451
s 25098
= 1 25423
+ 25098 0
s 25455
+ 25101 0
s 25457
= 25458 208
add0 25098
law 25460
refl 25456
law 25462
subst 25459 25455 25098 25461 25463
addS 25098 0
law 25465
subst 25424 25456 25453 25464 25466
refl 25422
law 25468
subst 25454 25422 25453 25467 25469
= 753 208
= 655 1
* 15498 1
* 6341 5
= 25474 1
+ 55 341
+ 248 2242
= 25477 1
+ 1 341
+ 5 2242
= 25480 8
refl 25479
law 25482
subst 25481 341 1058 9858 25483
+ 1 2242
= 25477 25485
refl 25476
law 25487
subst 25486 55 1 14573 25488
subst 25478 25479 25098 25484 25489
spec 15520 1 15527
subst 25475 25476 25098 25490 25491
= 655 64
refl 391
law 25494
subst 25493 386 15498 15547 25495
subst 25472 25473 25098 25492 25496
refl 531
law 25498
subst 25471 391 25098 25497 25499
subst 25421 25453 25422 25470 25500
subst 25421 25422 25099 25452 25501
refl 533
law 25503
subst 25420 531 25099 25502 25504
subst 25097 25413 25100 25418 25505
subst 25097 25100 25029 25412 25506
refl 534
law 25508
subst 25096 533 25029 25507 25509
subst 24634 25030 24643 25095 25510
subst 24634 24643 538 25025 25511
gen 25512
gen 25513
gen 25514
gen 25515
mp 543 24631 25516
intro 25517
imp 510 23457
all 25519
imp 25520 89
all 25521
imp 25522 89
imp 219 25523
all 25524
spec 25524 1 4319
mp 107 25526 14777
intro 25527
imp 390 23457
all 25529
imp 25530 89
all 25531
imp 25532 89
imp 466 25533
imp 25524 25534
all 25535
imp 14489 521
all 25537
imp 25538 89
all 25539
imp 25540 89
imp 112 25541
ind 25524
s 11881
* 25544 1
* 268 0
s 25546
= 25545 25547
imp 25548 89
all 25549
imp 25550 89
imp 14489 25551
all 25552
spec 25539 0 4319
mp 25553 25554 14503
intro 25555
intro 25556
mp 25542 25543 25557
spec 22686 5 22687
mp 117 25559 22689
mp 466 25560 4319
mp 219 4319 25561
* 22180 17
s 25563
= 23467 25564
imp 25565 89
all 25566
imp 25567 89
imp 10972 25568
all 25569
imp 25570 89
all 25571
imp 25572 89
* 471 5
= 25574 23648
imp 25575 89
all 25576
imp 25577 89
imp 25578 89
all 25579
* 601 5
= 25581 23659
imp 25582 89
all 25583
imp 25584 89
imp 25585 89
all 25586
imp 25587 89
imp 2304 25588
imp 23600 25589
imp 22178 25590
imp 11027 25591
imp 11871 2826
imp 332 25593
all 25594
* 772 5
s 23684
= 25596 25597
imp 25598 89
all 25599
imp 25600 89
imp 25601 89
all 25602
imp 25603 89
imp 466 25604
imp 10959 25605
imp 25595 25606
imp 11056 25607
all 25608
imp 451 2546
imp 332 25610
all 25611
* 805 5
* 21496 1
s 25614
= 25613 25615
imp 25616 89
all 25617
imp 25618 89
imp 25619 89
all 25620
imp 25621 89
imp 466 25622
imp 462 25623
imp 25612 25624
imp 9490 25625
all 25626
all 25627
spec 487 127 4319
spec 25628 17 25629
spec 25609 17 25630
spec 25592 5 25631
mp 447 25632 4319
mp 458 25633 4319
spec 107 17 4319
mp 10857 25634 25635
mp 827 25636 4319
* 23789 17
s 25638
= 23817 25639
imp 25640 89
all 25641
imp 25642 89
imp 14037 25643
all 25644
imp 25645 89
all 25646
imp 25647 89
= 7 876
imp 25649 89
all 25650
imp 25651 89
* 22437 1
* 22468 17
s 25654
= 25653 25655
imp 25656 89
all 25657
imp 25658 89
imp 25652 25659
all 25660
imp 25661 89
all 25662
imp 25663 89
* 142 25639
+ 25665 17
* 23789 25666
s 25667
= 23817 25668
imp 25669 89
all 25670
imp 25671 89
imp 14037 25672
all 25673
* 17 23648
+ 25675 1
spec 25662 25676 4319
* 805 1
= 25678 5
imp 25679 89
all 25680
imp 25681 89
s 23892
* 23516 25683
* 127 25683
+ 25685 5
* 22180 25686
s 25687
= 1 25668
* 23789 1
s 25690
* 142 25691
+ 25692 1
* 23789 25693
s 25694
* 23791 25691
= 25695 25696
* 22468 1
s 25698
* 5 25699
+ 25700 1
* 22468 25701
s 25702
* 22468 5
s 25704
* 25705 25699
= 25703 25706
all 25707
spec 498 22180 4319
spec 25708 127 25709
spec 25697 5 25710
refl 25688
law 25712
subst 25689 25688 25684 25711 25713
imp 1838 89
* 23791 25639
= 23817 25716
imp 25717 89
all 25718
imp 25719 89
* 22468 282
s 25721
= 25678 25722
imp 25723 89
all 25724
imp 25725 89
* 25722 5
= 25678 25727
imp 25728 89
all 25729
imp 25730 89
imp 25726 25731
= 23741 17
imp 25733 89
all 25734
imp 25735 89
= 23741 69
imp 25737 89
all 25738
imp 25739 89
imp 25736 25740
all 25741
* 208 599
s 25743
spec 352 25744 4319
spec 25742 23516 25745
spec 25732 25683 25746
= 25653 25722
imp 25748 89
all 25749
imp 25750 89
imp 11418 25751
spec 25752 1 4319
spec 224 142 23411
spec 354 142 10973
mp 14037 25755 4319
mp 18068 25754 25756
mp 25715 25757 4319
mp 2345 25753 25758
mp 23821 25747 25759
mp 25720 4319 25760
intro 25761
* 22468 127
s 25763
* 25722 25764
= 25653 25765
imp 25766 89
all 25767
imp 25768 89
subst 5460 1 142 4319 5617
* 876 777
s 25771
* 25772 1
= 25773 5
imp 25774 89
all 25775
imp 25776 89
* 25683 23516
= 1 25716
* 23791 1
* 1 23791
= 25780 25781
spec 66 23516 4319
spec 25782 25683 25783
refl 25684
law 25785
subst 25779 25684 25778 25784 25786
* 21466 1
= 25788 25639
imp 25789 89
all 25790
imp 25791 89
= 25773 25764
imp 25793 89
all 25794
imp 25795 89
* 25764 5
= 25773 25797
imp 25798 89
all 25799
imp 25800 89
imp 25796 25801
* 1296 810
s 25803
* 25804 1
= 25805 17
imp 25806 89
all 25807
imp 25808 89
= 25805 69
imp 25810 89
all 25811
imp 25812 89
imp 25809 25813
all 25814
spec 352 21437 4319
spec 25815 25683 25816
spec 25802 23516 25817
* 21437 17
= 25819 25683
spec 25790 17 4319
mp 25820 25821 4319
intro 25822
mp 25792 25818 25823
subst 25777 25778 25684 25787 25824
subst 25769 142 1 25770 25825
mp 25720 4319 25826
intro 25827
mp 25715 25762 25828
intro 25829
dne 25830
subst 25682 25684 25688 25714 25831
intro 25832
gen 25833
mp 25674 25677 25834
intro 25835
mp 25664 4319 25836
intro 25837
gen 25838
mp 25577 4319 25839
intro 25840
dne 25841
mp 25648 4319 25842
intro 25843
gen 25844
mp 25580 25637 25845
intro 25846
dne 25847
mp 25573 4319 25848
intro 25849
gen 25850
mp 25522 25562 25851
intro 25852
dne 25853
intro 25854
intro 25855
gen 25856
mp 25536 25558 25857
mp 25525 25528 25858
intro 25859
intro 25860
gen 25861
gen 25862
mp 530 25518 25863
intro 25864
* 17 15317
+ 25866 5
* 127 25867
s 25868
= 25869 1
* 17 17
* 5 25871
* 1 25872
+ 1379 9809
+ 25873 25874
+ 51 25875
s 436
* 25877 15317
= 1 25878
= 25878 1
+ 51 9809
+ 51 1379
* 25881 25882
+ 51 2464
* 25884 15351
= 25885 1
+ 25873 9809
+ 25882 25887
* 5 24636
+ 25889 2464
+ 15351 25890
= 25891 1
+ 1379 25887
+ 51 25893
+ 9783 25890
+ 51 25895
= 25896 319
+ 25889 1
+ 9783 25898
+ 9783 1
+ 25889 25900
= 25899 25901
+ 2459 8
+ 5 15355
= 25903 25904
all 25905
spec 34 1379 4319
spec 25906 25873 25907
spec 25902 9809 25908
refl 25894
law 25910
subst 25897 25893 25875 25909 25911
+ 15351 1
+ 51 25900
= 25913 25914
+ 15521 1
= 25916 25428
all 25917
spec 23 51 4319
spec 25918 1379 25919
spec 25915 25887 25920
subst 25892 25894 25876 25912 25921
* 51 25882
* 9809 25882
+ 25923 25924
* 51 15351
* 2464 15351
+ 25926 25927
= 25928 1
+ 25882 25924
+ 15351 25927
= 25931 25913
= 25927 1
+ 9809 25873
+ 2464 1
+ 1 2464
= 25935 25936
spec 15 9809 4319
spec 25937 25873 25938
* 9809 1379
+ 24930 25940
* 2464 51
* 2464 9783
+ 25942 25943
= 25944 1
+ 9809 25940
+ 2464 25943
= 25947 25935
= 25943 1
* 1 25871
* 5 25950
* 5 24635
* 17 25952
= 25953 1
* 64 25871
spec 9812 25871 9814
* 59 25871
* 69 24635
* 1 24635
= 25958 25959
refl 25957
law 25961
subst 25960 59 64 9822 25962
= 1 25958
spec 84 25871 9832
subst 25964 25957 25951 25965 25962
subst 25954 25957 25955 25963 25966
subst 25954 25955 25873 25956 25967
* 17 1379
* 5 25969
* 127 9783
* 17 25971
= 25972 70
= 25971 1
* 1379 17
spec 10800 17 10801
* 70 17
* 163 127
= 25978 1058
refl 25977
law 25980
subst 25979 70 1379 10430 25981
= 1 25978
spec 9829 17 10812
subst 25983 25977 25969 25984 25981
subst 25974 25977 25975 25982 25985
subst 25974 25975 25950 25976 25986
refl 25970
law 25988
subst 25973 25969 25950 25987 25989
spec 12788 1379 12789
subst 25949 25970 25951 25990 25991
subst 25949 25951 25873 25968 25992
refl 25946
law 25994
subst 25948 25940 25873 25993 25995
+ 1 25943
= 25944 25997
spec 53 9809 4319
refl 25941
law 26000
subst 25998 24930 9809 25999 26001
subst 25945 25946 25934 25996 26002
* 2464 319
+ 25942 10791
= 26004 26005
* 9804 8
+ 10792 10823
= 26007 26008
all 26009
spec 74 9809 4319
spec 26010 51 26011
spec 26006 1379 26012
subst 25933 25941 25934 26003 26013
subst 25933 25934 25887 25939 26014
refl 25930
law 26016
subst 25932 25924 25887 26015 26017
+ 1 25927
= 25928 26019
= 25926 1
* 51 1379
+ 16611 26022
* 51 9783
+ 16611 26024
= 26025 1
+ 51 26022
+ 51 26024
= 26028 319
spec 56 1379 4319
refl 26027
law 26031
subst 26029 26022 1379 26030 26032
+ 1 26024
= 26025 26034
refl 26023
law 26036
subst 26035 16611 51 16691 26037
subst 26026 26027 25882 26033 26038
* 51 319
+ 16611 55
= 26040 26041
spec 25397 51 25398
spec 26042 1379 26043
subst 26021 26023 25882 26039 26044
refl 25925
law 26046
subst 26020 25923 25882 26045 26047
subst 25929 25930 25888 26018 26048
* 25884 1
+ 55 10791
= 26050 26051
spec 15525 9809 15526
spec 26052 25882 26053
subst 25886 25925 25888 26049 26054
subst 25886 25888 25876 25922 26055
* 25881 489
* 25884 15317
= 26058 26050
= 15317 1
+ 1379 51
+ 1 9783
= 25900 26062
spec 15 1379 4319
spec 26063 51 26064
s 1379
= 1 15354
= 15354 1
+ 1379 0
s 26069
= 15372 208
add0 1379
law 26072
refl 26070
law 26074
subst 26071 26069 1379 26073 26075
addS 1379 0
law 26077
subst 26068 26070 26066 26076 26078
refl 26061
law 26080
subst 26067 26061 26066 26079 26081
= 15317 208
refl 489
law 26084
subst 26083 70 1379 10430 26085
subst 26060 26066 26061 26082 26086
subst 26060 26061 25882 26065 26087
refl 26057
law 26089
subst 26059 489 25882 26088 26090
* 1 15317
= 25878 26092
= 25877 1
+ 9809 51
spec 25937 51 25938
s 9809
+ 2464 51
= 1 26098
= 26098 1
+ 9809 0
s 26101
s 4958
= 26103 208
add0 9809
law 26105
refl 26102
law 26107
subst 26104 26101 9809 26106 26108
addS 9809 0
law 26110
subst 26100 26102 26097 26109 26111
refl 26095
law 26113
subst 26099 26095 26097 26112 26114
= 25877 208
refl 494
law 26117
subst 26116 69 9809 10318 26118
subst 26094 26097 26095 26115 26119
subst 26094 26095 25881 26096 26120
refl 495
law 26122
subst 26093 494 25881 26121 26123
subst 25880 26057 25883 26091 26124
subst 25880 25883 25876 26056 26125
subst 25879 495 25876 26126 26123
+ 25875 51
+ 9783 2464
+ 25889 26129
+ 26130 51
= 26131 1
+ 51 25874
+ 25873 26133
+ 25889 319
+ 51 25898
= 26135 26136
* 17 24657
+ 26138 8
+ 26138 1
+ 5 26140
= 26139 26141
all 26142
spec 34 25873 4319
spec 26143 51 26144
spec 26137 25874 26145
+ 25874 51
+ 25873 26147
+ 26129 51
+ 25889 26149
= 26150 25898
= 26149 1
+ 1379 25881
+ 9783 319
= 26154 25914
spec 25906 51 25907
spec 26155 9809 26156
+ 1379 26095
+ 9783 26098
= 26159 25900
refl 26158
law 26161
subst 26160 26095 25881 26096 26162
+ 26129 1
+ 9783 25935
= 26164 26165
+ 2459 5
+ 26167 1
= 26168 25903
all 26169
spec 23 1379 4319
spec 26170 9809 26171
spec 26166 51 26172
subst 26152 26158 26153 26163 26173
subst 26152 26153 26133 26157 26174
refl 26148
law 26176
subst 26151 26147 26133 26175 26177
+ 26130 1
+ 25889 26164
= 26179 26180
+ 26138 5
+ 26182 1
= 26183 26139
all 26184
spec 23 25873 4319
spec 26185 25874 26186
spec 26181 51 26187
subst 26132 26148 26134 26178 26188
subst 26132 26134 25876 26146 26189
s 25875
= 1 26131
+ 25875 0
s 26193
+ 26130 0
s 26195
= 26196 208
add0 25875
law 26198
refl 26194
law 26200
subst 26197 26193 25875 26199 26201
addS 25875 0
law 26203
subst 26132 26194 26191 26202 26204
refl 26128
law 26206
subst 26192 26128 26191 26205 26207
= 25869 208
= 25868 1
* 1 9809
+ 26211 5
+ 1 26212
* 17 26213
+ 9799 17
+ 5 26215
* 127 26216
= 26217 1
* 17 26212
+ 70 26219
* 127 26215
+ 163 26221
= 26222 1
+ 1379 26219
+ 9783 26221
= 26225 25900
= 26221 1
* 17 26211
+ 26228 69
* 127 9799
+ 26230 436
= 26231 1
+ 25873 69
+ 25889 436
= 26234 25898
refl 26233
law 26236
subst 26235 69 9809 10318 26237
+ 1 436
= 26231 26239
= 26230 1
* 17 9809
* 1 26242
* 5 25296
= 26244 59
= 25296 1
* 9809 17
spec 12788 17 12789
* 69 17
= 25302 1058
refl 26249
law 26251
subst 26250 69 9809 10318 26252
= 1 25302
spec 12798 17 12799
subst 26254 26249 26242 26255 26252
subst 26246 26249 26247 26253 26256
subst 26246 26247 25872 26248 26257
refl 26243
law 26259
subst 26245 26242 25872 26258 26260
* 1379 9809
spec 10800 9809 10801
* 70 9809
* 163 2464
= 26265 9802
refl 26264
law 26267
subst 26266 70 1379 10430 26268
= 1 26265
spec 9829 9809 10812
subst 26270 26264 26228 26271 26268
subst 26241 26264 26262 26269 26272
subst 26241 26262 26243 26263 26273
subst 26241 26243 25873 26261 26274
refl 26229
law 26276
subst 26240 26228 25873 26275 26277
subst 26232 26233 25887 26238 26278
+ 9799 1
* 127 26280
+ 26230 341
= 26281 26282
spec 24845 26211 24846
spec 26283 5 26284
subst 26227 26229 25887 26279 26285
refl 26224
law 26287
subst 26226 26219 25887 26286 26288
+ 1 26221
= 26222 26290
refl 26220
law 26292
subst 26291 70 1379 10430 26293
subst 26223 26224 25893 26289 26294
spec 24845 1 24846
spec 24078 26212 26296
subst 26218 26220 25893 26295 26297
subst 26218 25893 25875 25909 26298
= 25868 341
= 25867 1
+ 26212 1
+ 26215 5
= 26303 1
+ 26211 13
+ 9799 8
+ 5 26280
= 26306 26307
* 17 9804
+ 26309 8
+ 26309 1
+ 5 26311
= 26310 26312
all 26313
spec 34 26211 4319
spec 26314 1 26315
spec 26308 5 26316
+ 26211 8
+ 9799 18
= 26319 26280
refl 26318
law 26321
subst 26320 8 13 13493 26322
+ 26215 1
+ 9799 25
= 26324 26325
+ 26309 5
+ 26327 1
= 26328 26310
all 26329
spec 23 26211 4319
spec 26330 5 26331
spec 26326 1 26332
subst 26304 26318 26305 26323 26333
subst 26304 26305 26213 26317 26334
= 25867 13
= 25866 1
* 5 25882
* 17 15351
= 26339 1
+ 5 26211
spec 11489 26211 11490
* 5 1379
+ 24063 26343
* 17 9783
+ 10344 26345
= 26346 1
+ 5 26343
+ 17 26345
= 26349 25
= 26345 1
* 64 17
spec 9812 17 9814
* 59 17
* 69 127
= 26355 1058
refl 26354
law 26357
subst 26356 59 64 9822 26358
= 1 26355
spec 84 17 9832
subst 26360 26354 26343 26361 26358
subst 26351 26354 26352 26359 26362
subst 26351 26352 26211 26353 26363
refl 26348
law 26365
subst 26350 26343 26211 26364 26366
+ 1 26345
= 26346 26368
refl 26344
law 26370
subst 26369 24063 5 19898 26371
subst 26347 26348 26341 26367 26372
spec 24094 1379 24095
subst 26340 26344 26341 26373 26374
subst 26340 26341 26212 26342 26375
= 25866 70
refl 490
law 26378
subst 26377 489 25882 26088 26379
subst 26337 26338 26212 26376 26380
refl 491
law 26382
subst 26336 490 26212 26381 26383
subst 26301 26302 26213 26335 26384
refl 492
law 26386
subst 26300 491 26213 26385 26387
subst 26210 26214 25875 26299 26388
refl 493
law 26390
subst 26209 492 25875 26389 26391
subst 25870 26191 26128 26208 26392
subst 25870 26128 25876 26190 26393
subst 25870 25876 495 26127 26394
gen 26395
gen 26396
gen 26397
mp 499 25865 26398
intro 26399
* 16027 5
* 21437 1
s 26402
= 26401 26403
imp 26404 89
all 26405
imp 26406 89
imp 26407 89
all 26408
imp 26409 89
= 58 282
imp 26411 89
all 26412
spec 22177 208 4319
spec 323 1 4319
mp 323 26414 26415
= 128 142
imp 26417 89
all 26418
imp 26419 89
spec 6478 127 6491
+ 208 5
= 26422 17
spec 508 5 4319
+ 6 17
= 26425 1
+ 51 13
+ 183 5
= 1 26428
= 26428 1
+ 20134 5
= 26431 1
+ 51 18
= 26433 319
refl 25428
law 26435
subst 26434 8 13 13493 26436
+ 20134 1
+ 51 25
= 26438 26439
spec 25918 5 25919
spec 26440 1 26441
subst 26432 25428 26427 26437 26442
= 26428 13
= 183 1
spec 11489 51 11490
= 1 20148
= 20148 1
= 20152 208
refl 14672
law 26450
subst 26449 12573 5 12575 26451
addS 5 0
law 26453
subst 26448 14672 6 26452 26454
refl 14668
law 26456
subst 26447 14668 6 26455 26457
subst 26445 14668 15521 26446 26458
refl 7
law 26460
subst 26444 6 15521 26459 26461
subst 26430 25916 26427 26443 26462
subst 26429 7 26427 26463 26461
+ 319 5
spec 25918 1 25919
spec 25917 5 26466
= 26425 42
refl 26422
law 26469
subst 26468 208 319 14692 26470
subst 26426 26465 26427 26467 26471
subst 26426 26427 7 26464 26472
subst 26426 7 17 4319 26473
mp 26423 26424 26474
intro 26475
mp 510 26421 26476
mp 26420 26477 4319
mp 2304 26416 26478
* 22319 5
s 25788
= 26480 26481
imp 26482 89
all 26483
imp 26484 89
imp 26485 89
all 26486
imp 26487 89
* 16027 1
* 16026 16026
* 16026 26490
s 26491
= 26489 26492
imp 26493 89
all 26494
= 319 16026
imp 26496 89
all 26497
imp 26498 89
spec 434 467 4319
spec 7999 282 8000
mp 7989 26501 8002
mp 11056 26502 4319
mp 26499 26500 26503
* 650 777
s 26505
* 26506 5
s 25773
= 26507 26508
imp 26509 89
all 26510
imp 26511 89
imp 26512 89
all 26513
imp 26514 89
* 648 22318
* 15277 26516
+ 26517 5
* 22319 26518
= 26519 26481
imp 26520 89
all 26521
imp 26522 89
* 386 16026
* 11905 26524
+ 26525 1
spec 26513 26526 4319
* 16027 26526
* 21437 26525
s 26529
= 26528 26530
spec 26521 26525 4319
= 26519 1
* 16027 26525
+ 26534 26489
* 22319 26517
+ 26536 26480
= 26537 1
+ 26534 26492
* 22318 22318
* 22318 26540
s 26541
+ 26536 26542
= 26543 1
* 600 26525
s 26545
+ 26534 26546
* 21375 26517
s 26548
+ 26536 26549
= 26550 1
+ 16027 600
* 26552 26525
s 26553
+ 22319 21375
* 26555 26517
s 26556
* 1 26517
s 26558
= 26557 26559
= 1 21466
= 21466 1
+ 386 183
* 26563 599
s 26564
+ 648 386
* 26566 606
s 26567
= 26568 1
+ 16026 600
s 26570
= 1 26555
+ 22319 1
+ 22318 1
s 26574
= 26573 26575
spec 11 16026 4319
spec 26576 600 26577
refl 26552
law 26579
subst 26572 26552 26571 26578 26580
= 26568 208
* 26566 1
+ 658 391
= 26583 26584
+ 650 5
* 26586 1
+ 17108 59
= 26587 26588
all 26589
spec 80 386 4319
spec 26590 183 26591
spec 26585 599 26592
refl 26565
law 26594
subst 26582 26564 26570 26593 26595
subst 26569 26571 26552 26581 26596
s 6327
= 21466 26598
+ 386 17
s 26600
= 1 26566
addS 386 17
law 26603
refl 26563
law 26605
subst 26602 26563 26601 26604 26606
= 650 208
+ 648 127
= 1 26609
refl 26600
law 26611
subst 26610 26600 142 4319 26612
refl 648
law 26614
subst 26608 142 26600 26613 26615
subst 6369 26601 26563 26607 26616
refl 21437
law 26618
subst 26599 648 26563 26617 26619
subst 26562 26565 26552 26597 26620
subst 26561 21437 26552 26621 26619
refl 26554
law 26623
subst 26560 26552 21437 26622 26624
+ 26534 26545
s 26626
+ 26536 26548
s 26628
= 26629 208
= 1 26556
* 26555 1
* 22319 1
* 21375 1
+ 26633 26634
= 26632 26635
+ 26506 5
* 26637 1
* 26506 1
+ 26639 59
= 26638 26640
all 26641
spec 80 16027 4319
spec 26642 600 26643
spec 26636 26525 26644
refl 26553
law 26646
subst 26631 26553 26626 26645 26647
refl 26627
law 26649
subst 26630 26626 26553 26648 26650
addS 26534 26545
law 26652
subst 26551 26627 26554 26651 26653
subst 26551 26554 26530 26625 26654
+ 26536 208
= 26543 26656
= 1 26548
= 26548 1
* 183 11905
* 599 26524
* 26660 26661
* 606 26516
* 1 26663
= 26664 26541
* 386 15277
= 1 26666
= 26666 1
* 386 1737
* 648 15772
= 26670 658
refl 26669
law 26672
subst 26671 1737 599 4319 26673
+ 9799 9783
+ 9809 26675
+ 5 26676
= 1 26670
= 26670 1
+ 5 9809
* 15498 26680
* 6341 24638
= 26682 1
+ 26680 26675
+ 24638 1
+ 17 25935
= 26685 26686
spec 23971 9809 23972
spec 26687 26675 26688
* 51 26680
* 127 26680
+ 26690 26691
* 51 24638
* 142 24638
+ 26693 26694
= 26695 1
+ 26680 26691
+ 24638 26694
= 26698 26685
= 26694 1
+ 9783 9799
spec 15357 9799 15358
* 127 9809
+ 163 26703
* 142 2464
+ 161 26705
= 26706 1
+ 9783 26703
+ 2459 26705
= 26709 15355
= 26705 1
* 5 436
* 17 2336
= 26713 70
refl 26712
law 26715
subst 26714 436 2464 4954 26716
* 9783 17
spec 9882 17 9883
* 163 17
* 161 127
= 26721 1058
refl 26720
law 26723
subst 26722 163 9783 15361 26724
= 1 26721
spec 19387 17 19388
subst 26726 26720 26703 26727 26724
subst 26711 26720 26718 26725 26728
subst 26711 26718 26712 26719 26729
subst 26711 26712 9799 26717 26730
refl 26708
law 26732
subst 26710 26703 9799 26731 26733
+ 1 26705
= 26706 26735
refl 26704
law 26737
subst 26736 163 9783 15361 26738
subst 26707 26708 26701 26734 26739
* 142 25
+ 161 1428
= 26741 26742
* 282 8
+ 2210 1283
= 26744 26745
all 26746
spec 74 127 4319
spec 26747 5 26748
spec 26743 9809 26749
subst 26700 26704 26701 26740 26750
subst 26700 26701 26675 26702 26751
refl 26697
law 26753
subst 26699 26691 26675 26752 26754
+ 1 26694
= 26695 26756
= 26693 1
* 51 9809
+ 248 26759
+ 6926 25373
= 26761 1
+ 5 26759
+ 17 25373
= 26764 25
spec 56 9809 4319
refl 26763
law 26767
subst 26765 26759 9809 26766 26768
+ 1 25373
= 26761 26770
refl 26760
law 26772
subst 26771 248 5 15513 26773
subst 26762 26763 26680 26769 26774
spec 25393 9809 25399
subst 26758 26760 26680 26775 26776
refl 26692
law 26778
subst 26757 26690 26680 26777 26779
subst 26696 26697 26684 26755 26780
spec 15520 26680 15527
subst 26683 26692 26684 26781 26782
subst 26683 26684 26677 26689 26783
* 15498 1737
* 6341 15772
= 26786 15518
= 15772 1
* 20134 5
* 15498 17
= 26790 1
+ 248 69
+ 6926 436
= 26793 1
+ 5 69
+ 17 436
= 26796 25
refl 26795
law 26798
subst 26797 69 9809 10318 26799
= 26793 26239
refl 26792
law 26802
subst 26801 248 5 15513 26803
subst 26794 26795 26680 26800 26804
= 25473 25476
spec 15525 17 15526
spec 26806 5 26807
subst 26791 26792 26680 26805 26808
= 15772 1379
refl 1737
law 26811
subst 26810 183 20134 20163 26812
subst 26788 26789 26680 26809 26813
refl 26785
law 26815
subst 26787 1737 26680 26814 26816
* 1 15772
= 26670 26818
subst 26819 386 15498 15547 26673
subst 26679 26785 26681 26817 26820
subst 26679 26681 26677 26784 26821
subst 26678 26669 26677 26822 26673
* 20134 15495
+ 17 2459
* 15498 26825
= 26826 1
+ 9809 9799
+ 15495 26828
+ 2464 26309
+ 26825 26830
= 26831 1
+ 9783 26828
+ 5 26833
+ 2459 26830
+ 17 26835
= 26836 25
= 26835 1
+ 9809 26701
+ 2459 26309
+ 2464 26840
= 26841 25935
refl 26839
law 26843
subst 26842 26701 26675 26702 26844
+ 2459 25935
+ 2464 15355
= 26846 26847
+ 884 8
+ 884 1
+ 5 26850
= 26849 26851
all 26852
spec 34 9783 4319
spec 26853 9809 26854
spec 26848 9799 26855
subst 26838 26839 26676 26845 26856
refl 26834
law 26858
subst 26837 26833 26676 26857 26859
+ 26825 1
+ 17 15355
= 26861 26862
spec 23971 9783 23972
spec 26863 26828 26864
subst 26832 26834 26677 26860 26865
* 51 15495
* 17 15495
+ 26867 26868
* 51 26825
* 127 26825
+ 26870 26871
= 26872 1
+ 15495 26868
+ 26825 26871
= 26875 26861
= 26871 1
+ 69 26345
* 127 2459
+ 436 26879
= 26880 1
+ 9809 26345
+ 2464 26879
= 26883 25935
= 26879 1
* 9809 127
spec 12788 127 12789
* 436 142
= 26888 4951
refl 26355
law 26890
subst 26889 69 9809 10318 26891
= 1 26888
spec 12798 127 12799
subst 26893 26355 26345 26894 26891
subst 26885 26355 26886 26892 26895
subst 26885 26886 9799 26887 26896
refl 26882
law 26898
subst 26884 26345 9799 26897 26899
+ 1 26879
= 26880 26901
refl 26878
law 26903
subst 26902 69 9809 10318 26904
subst 26881 26882 26828 26900 26905
* 127 25
+ 436 341
= 26907 26908
spec 24845 5 24846
spec 26909 9783 26910
subst 26877 26878 26828 26906 26911
refl 26874
law 26913
subst 26876 26868 26828 26912 26914
+ 1 26871
= 26872 26916
= 26870 1
+ 248 26024
* 51 2459
+ 6926 26920
= 26921 1
+ 5 26024
+ 17 26920
= 26924 25
spec 56 9783 4319
refl 26923
law 26927
subst 26925 26024 9783 26926 26928
+ 1 26920
= 26921 26930
refl 26919
law 26932
subst 26931 248 5 15513 26933
subst 26922 26923 15495 26929 26934
spec 25393 9783 25399
subst 26918 26919 15495 26935 26936
refl 26869
law 26938
subst 26917 26867 15495 26937 26939
subst 26873 26874 26829 26915 26940
spec 26806 15495 26807
subst 26827 26869 26829 26941 26942
subst 26827 26829 26677 26866 26943
* 20134 11905
* 15498 15277
= 26946 25473
refl 26945
law 26948
subst 26947 11905 15495 15551 26949
* 1 15277
= 26666 26951
refl 26660
law 26953
subst 26952 183 20134 20163 26954
subst 26668 26945 26824 26950 26955
subst 26668 26824 26677 26944 26956
subst 26668 26677 26669 26823 26957
subst 26668 26669 16026 26674 26958
subst 26667 26660 16026 26959 26954
* 22318 1
= 26961 26541
= 1 26663
= 26663 1
* 599 386
* 26965 16026
* 606 648
* 26967 22318
* 1 22318
= 26968 26969
spec 6328 386 6329
refl 26966
law 26972
subst 26970 26965 16026 26971 26973
= 1 26968
* 26967 1
* 606 658
= 26976 26977
spec 12693 386 12694
spec 26978 16026 26979
subst 26975 26966 26661 26980 26973
subst 26964 26966 26490 26974 26981
refl 26661
law 26983
subst 26963 26661 26490 26982 26984
refl 26491
law 26986
subst 26962 26490 26661 26985 26987
subst 26665 16026 26660 26960 26988
* 15277 1
* 21375 26990
* 26666 2601
= 26991 26992
* 21421 59
* 655 4404
= 26994 26995
all 26996
* 17120 59
* 1031 70
= 26998 26999
all 27000
all 27001
spec 442 183 4319
spec 27002 599 27003
spec 26997 11905 27004
spec 26993 26524 27005
subst 26659 26662 26491 26989 27006
refl 26545
law 27008
subst 26658 26545 26491 27007 27009
refl 26539
law 27011
subst 26657 26491 26545 27010 27012
subst 26544 26547 26530 26655 27013
+ 26536 1
= 26537 27015
refl 26535
law 27017
subst 27016 26489 26492 4319 27018
subst 26538 26539 26530 27014 27019
+ 26517 1
* 22319 27021
+ 26536 26633
= 27022 27023
* 26506 8
+ 26507 26639
= 27025 27026
all 27027
spec 74 16027 4319
spec 27028 26525 27029
spec 27024 1 27030
subst 26533 26535 26530 27020 27031
mp 26531 26532 27032
intro 27033
mp 26523 26527 27034
intro 27035
mp 26515 4319 27036
intro 27037
gen 27038
mp 26495 26504 27039
intro 27040
dne 27041
mp 26488 4319 27042
intro 27043
gen 27044
mp 26413 26479 27045
intro 27046
dne 27047
mp 26410 4319 27048
intro 27049
gen 27050
mp 465 4319 27051
intro 27052
dne 27053
intro 27054
intro 27055
intro 27056
intro 27057
gen 27058
gen 27059
gen 27060
gen 27061
mp 488 26400 27062
intro 27063
* 2336 69
= 27065 1
* 127 83
* 127 69
* 142 27068
= 27069 1
* 127 9811
* 161 163
= 1 27072
spec 19387 70 19388
refl 438
law 27075
subst 27073 438 27071 27074 27076
= 27069 1428
= 27068 1
* 17 163
= 1 27080
= 27080 1
= 27080 70
refl 9811
law 27084
subst 27083 70 1379 10430 27085
subst 27082 26343 26211 26364 27086
subst 27081 9811 26211 27087 27085
* 17 64
= 26703 1
= 26712 59
refl 2697
law 27092
subst 27091 69 9809 10318 27093
* 1379 5
spec 10800 5 10801
* 70 5
= 26720 1379
refl 27097
law 27099
subst 27098 70 1379 10430 27100
= 1 26720
spec 9829 5 10812
subst 27102 27097 27089 27103 27100
subst 27090 27097 27095 27101 27104
subst 27090 27095 2697 27096 27105
subst 27090 2697 26211 27094 27106
= 27068 341
refl 83
law 27109
subst 27108 59 64 9822 27110
subst 27079 27089 26211 27107 27111
subst 27079 26211 9811 27088 27112
refl 27067
law 27114
subst 27078 83 9811 27113 27115
subst 27070 27071 438 27077 27116
spec 25310 59 25311
subst 27066 27067 438 27117 27118
gen 27119
gen 27120
gen 27121
gen 27122
mp 443 27064 27123
intro 27124
* 17 25871
s 27126
= 1797 27127
imp 27128 89
all 27129
imp 27130 89
s 59
* 6 27132
= 27133 429
spec 27129 27132 4319
s 64
* 208 27136
* 1 1
* 1 27138
s 27139
= 27137 27140
* 6 5
s 27142
* 4549 27143
= 27144 1
+ 27138 27139
+ 27138 27146
+ 27138 27147
+ 1 27148
+ 1 27149
+ 1 27150
+ 51 27151
+ 51 27152
* 208 208
* 208 27154
s 27155
* 6 6
* 6 27157
s 27158
= 1 27159
= 27159 1
+ 27152 51
+ 427 428
+ 427 27163
+ 427 27164
+ 5 27165
+ 5 27166
+ 5 27167
+ 51 27168
+ 27169 51
= 27170 1
+ 27151 51
+ 51 27172
+ 27168 51
+ 51 27174
= 27175 319
= 27174 1
+ 51 27150
+ 1 27178
spec 25429 27150 25431
+ 27150 51
+ 1 27181
+ 27167 51
+ 5 27183
= 27184 8
= 27183 1
+ 51 27149
+ 1 27187
spec 25429 27149 25431
+ 27149 51
+ 1 27190
+ 27166 51
+ 5 27192
= 27193 8
= 27192 1
+ 51 27148
+ 1 27196
spec 25429 27148 25431
+ 27148 51
+ 1 27199
+ 27165 51
+ 5 27201
= 27202 8
= 27201 1
+ 51 27147
+ 27138 27205
+ 427 319
+ 427 1
+ 51 27208
= 27207 27209
+ 25871 8
+ 25871 1
+ 5 27212
= 27211 27213
all 27214
spec 34 27138 4319
spec 27215 51 27216
spec 27210 27147 27217
+ 27147 51
+ 27138 27219
+ 27164 51
+ 427 27221
= 27222 27208
= 27221 1
+ 51 27146
+ 27138 27225
spec 27210 27146 27217
+ 27146 51
+ 27138 27228
+ 27163 51
+ 427 27230
= 27231 27208
= 27230 1
+ 51 27139
+ 27138 27234
spec 27210 27139 27217
+ 27139 51
+ 27138 27237
+ 428 51
+ 427 27239
= 27240 27208
+ 428 1
+ 1 428
= 27242 27243
spec 15 27139 4319
spec 27244 51 27245
refl 27238
law 27247
subst 27241 27237 27234 27246 27248
+ 27163 1
+ 427 27242
= 27250 27251
+ 25871 5
+ 27253 1
= 27254 27211
all 27255
spec 23 27138 4319
spec 27256 27139 27257
spec 27252 51 27258
subst 27233 27238 27235 27249 27259
subst 27233 27235 27225 27236 27260
refl 27229
law 27262
subst 27232 27228 27225 27261 27263
+ 27164 1
+ 427 27250
= 27265 27266
spec 27256 27146 27257
spec 27267 51 27268
subst 27224 27229 27226 27264 27269
subst 27224 27226 27205 27227 27270
refl 27220
law 27272
subst 27223 27219 27205 27271 27273
+ 27165 1
+ 427 27265
= 27275 27276
spec 27256 27147 27257
spec 27277 51 27278
subst 27204 27220 27206 27274 27279
subst 27204 27206 27196 27218 27280
refl 27200
law 27282
subst 27203 27199 27196 27281 27283
+ 27166 1
+ 5 27275
= 27285 27286
spec 22 27148 24013
spec 27287 51 27288
subst 27195 27200 27197 27284 27289
subst 27195 27197 27187 27198 27290
refl 27191
law 27292
subst 27194 27190 27187 27291 27293
+ 27167 1
+ 5 27285
= 27295 27296
spec 22 27149 24013
spec 27297 51 27298
subst 27186 27191 27188 27294 27299
subst 27186 27188 27178 27189 27300
refl 27182
law 27302
subst 27185 27181 27178 27301 27303
+ 27168 1
+ 5 27295
= 27305 27306
spec 22 27150 24013
spec 27307 51 27308
subst 27177 27182 27179 27304 27309
subst 27177 27179 27152 27180 27310
refl 27173
law 27312
subst 27176 27172 27152 27311 27313
+ 27169 1
+ 51 27305
= 27315 27316
spec 25918 27151 25919
spec 27317 51 27318
subst 27171 27173 27153 27314 27319
s 27152
= 1 27170
+ 27152 0
s 27323
+ 27169 0
s 27325
= 27326 208
add0 27152
law 27328
refl 27324
law 27330
subst 27327 27323 27152 27329 27331
addS 27152 0
law 27333
subst 27171 27324 27321 27332 27334
refl 27162
law 27336
subst 27322 27162 27321 27335 27337
= 27159 208
= 27158 1
+ 1 27138
+ 1 27341
+ 51 27342
* 319 27343
+ 5 427
+ 5 27345
+ 51 27346
* 15521 27347
= 27348 1
+ 1 27147
+ 27343 27350
+ 5 27164
+ 27347 27352
= 27353 1
+ 27342 27350
+ 51 27355
+ 27346 27352
+ 51 27357
= 27358 319
= 27357 1
+ 27341 27350
+ 1 27361
+ 27345 27352
+ 5 27363
= 27364 8
= 27363 1
+ 27138 27350
+ 1 27367
+ 427 27352
+ 5 27369
= 27370 8
+ 427 8
+ 5 27208
= 27372 27373
spec 27215 1 27216
spec 27374 27147 27375
refl 27368
law 27377
subst 27371 27367 27149 27376 27378
+ 27345 1
= 27380 27373
spec 22 27138 24013
spec 27381 27350 27382
subst 27366 27368 27150 27379 27383
refl 27362
law 27385
subst 27365 27361 27150 27384 27386
+ 27346 1
+ 5 27380
= 27388 27389
spec 22 27341 24013
spec 27390 27350 27391
subst 27360 27362 27151 27387 27392
refl 27356
law 27394
subst 27359 27355 27151 27393 27395
+ 27347 1
+ 51 27388
= 27397 27398
spec 25918 27342 25919
spec 27399 27350 27400
subst 27354 27356 27152 27396 27401
* 51 27343
* 1 27343
+ 27403 27404
* 51 27347
* 5 27347
+ 27406 27407
= 27408 1
+ 27343 27404
+ 27347 27407
= 27411 27397
= 27407 1
* 1 27342
+ 52 27414
* 5 27346
+ 24063 27416
= 27417 1
+ 1 27414
+ 5 27416
= 27420 8
= 27416 1
* 1 27341
+ 27138 27423
* 5 27345
+ 427 27425
= 27426 27208
* 5 8
+ 427 59
= 27428 27429
spec 73 1 24115
spec 27430 27138 27431
refl 27424
law 27433
subst 27427 27423 27146 27432 27434
spec 27430 27341 27431
subst 27422 27424 27147 27435 27436
refl 27419
law 27438
subst 27421 27414 27147 27437 27439
+ 1 27416
= 27417 27441
refl 27415
law 27443
subst 27442 52 1 24123 27444
subst 27418 27419 27350 27440 27445
spec 24130 27342 24131
subst 27413 27415 27350 27446 27447
refl 27410
law 27449
subst 27412 27404 27350 27448 27450
+ 1 27407
= 27408 27452
= 27406 1
* 51 27342
+ 16611 27455
* 51 27346
+ 16611 27457
= 27458 1
+ 51 27455
+ 51 27457
= 27461 319
= 27457 1
* 51 27341
+ 55 27464
* 51 27345
+ 248 27466
= 27467 1
+ 1 27464
+ 5 27466
= 27470 8
= 27466 1
* 51 27138
+ 55 27473
* 51 427
+ 248 27475
= 27476 1
+ 1 27473
+ 5 27475
= 27479 8
spec 56 27138 4319
refl 27478
law 27482
subst 27480 27473 27138 27481 27483
+ 1 27475
= 27476 27485
refl 27474
law 27487
subst 27486 55 1 14573 27488
subst 27477 27478 27341 27484 27489
spec 25397 1 25398
spec 25396 27138 27491
subst 27472 27474 27341 27490 27492
refl 27469
law 27494
subst 27471 27464 27341 27493 27495
+ 1 27466
= 27467 27497
refl 27465
law 27499
subst 27498 55 1 14573 27500
subst 27468 27469 27342 27496 27501
spec 25396 27341 27491
subst 27463 27465 27342 27502 27503
refl 27460
law 27505
subst 27462 27455 27342 27504 27506
+ 1 27457
= 27458 27508
refl 27456
law 27510
subst 27509 16611 51 16691 27511
subst 27459 27460 27343 27507 27512
spec 26042 27342 26043
subst 27454 27456 27343 27513 27514
refl 27405
law 27516
subst 27453 27403 27343 27515 27517
subst 27409 27410 27351 27451 27518
spec 15525 1 15526
spec 15524 27343 27520
subst 27349 27405 27351 27519 27521
subst 27349 27351 27152 27402 27522
* 319 27154
* 15521 27157
= 27525 15522
= 27157 1
* 319 319
* 15521 15521
= 27529 1
+ 319 27341
spec 25917 27341 26466
* 1 319
+ 26040 27533
* 51 15521
* 5 15521
+ 27535 27536
= 27537 1
+ 319 27533
+ 15521 27536
= 27540 25916
= 27536 1
+ 52 27138
+ 24063 427
+ 1 427
= 27544 27545
refl 27543
law 27547
subst 27546 52 1 24123 27548
spec 24130 1 24131
subst 27542 27543 27341 27549 27550
refl 27539
law 27552
subst 27541 27533 27341 27551 27553
+ 1 27536
= 27537 27555
= 27535 1
+ 16611 248
= 27558 1
+ 51 55
+ 51 248
= 27561 319
refl 27560
law 27563
subst 27562 55 1 14573 27564
+ 1 248
= 27558 27566
refl 26041
law 27568
subst 27567 16611 51 16691 27569
subst 27559 27560 319 27565 27570
spec 26042 1 26043
subst 27557 26041 319 27571 27572
refl 27534
law 27574
subst 27556 26040 319 27573 27575
subst 27538 27539 27531 27554 27576
spec 15524 319 27520
subst 27530 27534 27531 27577 27578
subst 27530 27531 27343 27532 27579
* 319 208
* 15521 6
= 27582 15522
refl 27581
law 27584
subst 27583 208 319 14692 27585
* 1 6
= 27157 27587
refl 27154
law 27589
subst 27588 208 319 14692 27590
subst 27527 27581 27528 27586 27591
subst 27527 27528 27343 27580 27592
refl 27524
law 27594
subst 27526 27154 27343 27593 27595
* 1 27157
= 27158 27597
refl 27155
law 27599
subst 27598 208 319 14692 27600
subst 27340 27524 27344 27596 27601
subst 27340 27344 27152 27523 27602
refl 27156
law 27604
subst 27339 27155 27152 27603 27605
subst 27161 27321 27162 27338 27606
subst 27161 27162 27153 27320 27607
subst 27160 27156 27153 27608 27605
+ 51 319
+ 51 27341
* 27610 27611
+ 51 15521
+ 51 27345
* 27613 27614
= 27615 1
+ 1 27350
+ 51 27617
+ 27611 27618
+ 5 27352
+ 51 27620
+ 27614 27621
= 27622 1
+ 27341 27618
+ 51 27624
+ 27345 27621
+ 51 27626
= 27627 319
= 27626 1
+ 27138 27618
+ 1 27630
+ 427 27621
+ 5 27632
= 27633 8
= 27632 1
+ 27138 27617
+ 51 27636
+ 427 27620
+ 51 27638
= 27639 319
= 27638 1
spec 27374 27350 27375
subst 27641 27368 27150 27379 27642
refl 27637
law 27644
subst 27640 27636 27150 27643 27645
spec 27210 27617 27217
subst 27635 27637 27178 27646 27647
refl 27631
law 27649
subst 27634 27630 27178 27648 27650
spec 27381 27618 27382
subst 27629 27631 27179 27651 27652
subst 27629 27179 27152 27180 27653
refl 27625
law 27655
subst 27628 27624 27152 27654 27656
+ 27614 1
+ 51 27380
= 27658 27659
spec 25918 27341 25919
spec 27660 27618 27661
subst 27623 27625 27153 27657 27662
* 51 27611
* 319 27611
+ 27664 27665
* 51 27614
* 15521 27614
+ 27667 27668
= 27669 1
+ 27611 27665
+ 27614 27668
= 27672 27658
= 27668 1
+ 1 27146
+ 27611 27675
+ 5 27163
+ 27614 27677
= 27678 1
+ 27341 27675
+ 51 27680
+ 27345 27677
+ 51 27682
= 27683 319
= 27682 1
+ 27138 27675
+ 1 27686
+ 427 27677
+ 5 27688
= 27689 8
spec 27374 27146 27375
refl 27687
law 27692
subst 27690 27686 27350 27691 27693
spec 27381 27675 27382
subst 27685 27687 27617 27694 27695
refl 27681
law 27697
subst 27684 27680 27617 27696 27698
spec 27660 27675 27661
subst 27679 27681 27618 27699 27700
* 1 27611
+ 27664 27702
* 5 27614
+ 27667 27704
= 27705 1
+ 27611 27702
+ 27614 27704
= 27708 27658
= 27704 1
+ 52 27423
+ 24063 27425
= 27712 1
+ 1 27423
+ 5 27425
= 27715 8
refl 27714
law 27717
subst 27716 27423 27146 27432 27718
+ 1 27425
= 27712 27720
refl 27711
law 27722
subst 27721 52 1 24123 27723
subst 27713 27714 27675 27719 27724
spec 24130 27341 24131
subst 27710 27711 27675 27725 27726
refl 27707
law 27728
subst 27709 27702 27675 27727 27729
+ 1 27704
= 27705 27731
= 27667 1
+ 16611 27464
+ 16611 27466
= 27735 1
+ 51 27464
+ 51 27466
= 27738 319
refl 27737
law 27740
subst 27739 27464 27341 27493 27741
= 27735 27497
refl 27734
law 27744
subst 27743 16611 51 16691 27745
subst 27736 27737 27611 27742 27746
spec 26042 27341 26043
subst 27733 27734 27611 27747 27748
refl 27703
law 27750
subst 27732 27664 27611 27749 27751
subst 27706 27707 27676 27730 27752
spec 15524 27611 27520
subst 27674 27703 27676 27753 27754
subst 27674 27676 27618 27701 27755
refl 27671
law 27757
subst 27673 27665 27618 27756 27758
+ 1 27668
= 27669 27760
refl 27666
law 27762
subst 27761 27664 27611 27749 27763
subst 27670 27671 27619 27759 27764
* 27613 1
+ 55 15522
= 27766 27767
spec 15525 319 15526
spec 27768 27611 27769
subst 27616 27666 27619 27765 27770
subst 27616 27619 27153 27663 27771
* 208 1
s 27773
* 27610 27774
* 27613 27143
= 27776 27766
= 27143 1
+ 27341 51
+ 27345 51
= 27780 1
+ 51 27138
+ 1 27782
spec 25429 27138 25431
+ 27138 51
+ 1 27785
+ 427 51
+ 5 27787
= 27788 8
= 27208 27545
spec 15 27138 4319
spec 27790 51 27791
refl 27786
law 27793
subst 27789 27785 27782 27792 27794
spec 27381 51 27382
subst 27781 27786 27783 27795 27796
subst 27781 27783 27611 27784 27797
s 27341
= 1 27780
+ 27341 0
s 27801
+ 27345 0
s 27803
= 27804 208
add0 27341
law 27806
refl 27802
law 27808
subst 27805 27801 27341 27807 27809
addS 27341 0
law 27811
subst 27781 27802 27799 27810 27812
refl 27779
law 27814
subst 27800 27779 27799 27813 27815
= 27143 208
= 27142 1
* 319 1
* 15521 5
= 27820 1
+ 55 27138
+ 248 427
= 27823 27545
refl 27822
law 27825
subst 27824 55 1 14573 27826
spec 15524 1 27520
subst 27821 27822 27341 27827 27828
= 27142 64
refl 27773
law 27831
subst 27830 208 319 14692 27832
subst 27818 27819 27341 27829 27833
refl 27774
law 27835
subst 27817 27773 27341 27834 27836
subst 27778 27799 27779 27816 27837
subst 27778 27779 27611 27798 27838
refl 27775
law 27840
subst 27777 27774 27611 27839 27841
* 1 27143
= 27144 27843
s 208
= 4549 1
+ 319 51
+ 15521 51
= 27848 1
+ 51 14665
+ 51 14668
= 27851 319
refl 27850
law 27853
subst 27852 14665 319 14667 27854
spec 25917 51 26466
subst 27849 27850 27610 27855 27856
s 319
= 1 27848
+ 319 0
s 27860
+ 15521 0
s 27862
= 27863 208
add0 319
law 27865
refl 27861
law 27867
subst 27864 27860 319 27866 27868
addS 319 0
law 27870
subst 27849 27861 27858 27869 27871
refl 27847
law 27873
subst 27859 27847 27858 27872 27874
= 4549 208
refl 27845
law 27877
subst 27876 208 319 14692 27878
subst 27846 27858 27847 27875 27879
subst 27846 27847 27610 27857 27880
* 27845 27774
refl 27882
law 27883
subst 27844 27845 27610 27881 27884
subst 27145 27775 27612 27842 27885
subst 27145 27612 27153 27772 27886
subst 27145 27153 27156 27609 27887
subst 27141 208 5 14006 27888
mp 27134 27135 27889
intro 27890
mp 27131 4319 27891
intro 27892
gen 27893
mp 211 13999 27894
intro 27895
dne 27896
intro 27897
gen 27898
mp 435 27125 27899
intro 27900
spec 213 1 4319
mp 207 27902 6540
intro 27903
gen 27904
mp 426 27901 27905
intro 27906
imp 413 89
all 27908
= 22707 17
imp 27910 89
all 27911
imp 27912 89
imp 27913 89
imp 703 27914
imp 27915 89
imp 27916 89
all 27917
imp 27918 89
* 208 5
spec 403 27920 4319
spec 27919 17 27921
imp 711 89
all 27923
imp 27924 89
spec 27923 1 4319
imp 22714 711
* 468 1
+ 27928 5
= 27929 599
imp 27930 89
all 27931
imp 27932 89
imp 27933 89
imp 15737 27934
imp 27935 89
imp 27936 15746
all 27937
= 406 606
imp 27939 89
all 27940
imp 27941 89
imp 27942 89
imp 272 27943
imp 27944 89
= 606 274
imp 27946 89
all 27947
imp 27948 89
imp 27949 89
imp 272 27950
imp 27951 89
imp 27945 27952
all 27953
all 27954
spec 417 127 4319
spec 27955 17 27956
spec 27938 5 27957
spec 27927 1 27958
mp 413 27959 4319
mp 281 27926 27960
intro 27961
mp 27925 4319 27962
intro 27963
gen 27964
mp 27909 27922 27965
intro 27966
dne 27967
gen 27968
gen 27969
gen 27970
mp 424 27907 27971
intro 27972
mp 412 4319 22853
intro 27974
dne 27975
mp 272 4319 27976
mp 410 4319 4319
intro 27978
intro 27979
mp 412 4319 27980
intro 27981
dne 27982
spec 551 1 4319
= 1 22866
subst 27985 406 142 4319 22874
subst 11872 406 274 22875 27986
mp 275 27984 27987
intro 27988
mp 553 4319 27989
intro 27990
gen 27991
mp 409 27983 27992
intro 27993
dne 27994
mp 278 27977 27995
intro 27996
intro 27997
gen 27998
gen 27999
gen 28000
gen 28001
mp 418 27973 28002
intro 28003
= 392 183
imp 28005 89
all 28006
imp 28007 89
imp 28008 89
imp 390 28009
imp 28010 89
imp 28011 89
all 28012
imp 28013 89
imp 402 28014
all 28015
= 14011 0
imp 28017 89
all 28018
imp 28019 89
imp 28020 89
imp 14010 28021
imp 28022 89
imp 28023 89
all 28024
imp 28025 89
ind 402
+ 58 0
= 28028 0
imp 28029 89
all 28030
imp 28031 89
imp 28032 89
imp 323 28033
imp 28034 89
spec 28024 0 4319
mp 323 4319 26415
* 208 0
+ 28038 0
= 28039 0
spec 28030 0 4319
* 6 0
+ 28042 0
= 28043 1
mul0 208
law 28045
add0 28038
law 28047
subst 28044 28038 0 28046 28048
mp 28040 28041 28049
intro 28050
mp 28032 28037 28051
intro 28052
mp 28035 28036 28053
intro 28054
mp 28026 28027 28055
+ 658 5
= 28057 386
imp 28058 89
all 28059
imp 28060 89
imp 28061 89
imp 10972 28062
imp 28063 89
imp 28064 89
all 28065
imp 28066 89
mp 396 4319 4319
intro 28068
intro 28069
mp 398 4319 28070
intro 28071
dne 28072
+ 17108 5
= 28074 648
imp 28075 89
all 28076
imp 28077 89
imp 28078 89
imp 14037 28079
imp 28080 89
imp 28081 89
all 28082
imp 28083 89
= 6 386
imp 28085 89
= 15969 648
imp 28087 89
all 28088
imp 28089 89
+ 658 183
= 28091 386
imp 28092 89
all 28093
imp 28094 89
imp 28095 89
imp 28090 28096
imp 28097 89
spec 28082 6 4319
imp 26445 89
= 15975 5
imp 28101 89
all 28102
imp 28103 89
imp 28100 28104
imp 6486 28105
spec 225 6 4319
spec 28106 386 28107
mp 22080 28108 4319
mp 28086 28109 4319
mp 28090 4319 28110
+ 391 6
= 28112 183
spec 28093 1 4319
+ 655 183
= 28115 1
s 392
s 22896
= 28118 208
refl 28117
law 28120
subst 28119 392 17 4319 28121
addS 391 5
law 28123
subst 28116 28117 183 28122 28124
mp 28113 28114 28125
intro 28126
mp 28095 28111 28127
intro 28128
mp 28098 28099 28129
intro 28130
mp 28084 4319 28131
intro 28132
+ 658 0
= 28134 386
imp 28135 89
all 28136
imp 28137 89
imp 28138 89
imp 7993 28139
imp 28140 89
spec 28082 0 4319
spec 323 127 4319
mp 7993 4319 28143
* 386 208
+ 28145 0
= 28146 183
spec 28136 208 4319
+ 23316 0
= 28149 1
+ 391 386
= 23162 1
+ 64 1
+ 64 183
= 28153 28154
= 1 648
= 1 183
refl 6
law 28158
subst 28157 6 386 4319 28159
refl 386
law 28161
subst 28156 386 6 28160 28162
+ 58 6
refl 28164
law 28165
subst 28155 6 386 28163 28166
subst 28152 28112 183 28125 28167
mulS 386 1
law 28169
add0 28145
law 28171
subst 28150 28145 28151 28170 28172
subst 28150 28151 183 28168 28173
mp 28147 28148 28174
intro 28175
mp 28138 28144 28176
intro 28177
mp 28141 28142 28178
intro 28179
mp 28084 4319 28180
intro 28181
mp 28086 28133 28182
intro 28183
dne 28184
mp 28084 4319 28185
intro 28186
gen 28187
mp 395 28073 28188
intro 28189
dne 28190
intro 28191
mp 398 4319 23054
intro 28193
dne 28194
mp 390 28192 28195
mp 28067 4319 28196
intro 28197
gen 28198
mp 401 4319 28199
intro 28200
dne 28201
intro 28202
gen 28203
mp 28016 28056 28204
gen 28205
mp 404 28004 28206
intro 28207
= 8 386
imp 28209 89
all 28210
imp 28211 89
imp 28212 371
imp 332 28213
all 28214
imp 28215 375
imp 28216 89
imp 28217 89
imp 332 28218
imp 28219 89
imp 28220 89
all 28221
imp 28222 89
imp 383 28223
all 28224
imp 2099 371
imp 332 28226
all 28227
imp 28228 215
imp 28229 89
imp 28230 89
imp 332 28231
imp 28232 89
imp 28233 89
all 28234
imp 28235 89
ind 383
= 59 183
imp 28238 89
all 28239
imp 28240 89
imp 2099 28241
imp 332 28242
all 28243
imp 117 89
imp 28244 28245
imp 28246 89
imp 28247 89
imp 323 28248
imp 28249 89
spec 28234 208 4319
= 319 0
imp 28252 89
all 28253
imp 28254 89
spec 196 0 4319
spec 11820 1 11821
spec 11819 0 28257
mp 332 28258 4319
mp 2099 28259 4319
mp 28255 28256 28260
intro 28261
dne 28262
intro 28263
intro 28264
gen 28265
mp 28244 4319 28266
mp 117 28267 22689
intro 28268
mp 28247 28037 28269
intro 28270
mp 28250 28251 28271
intro 28272
mp 28236 28237 28273
= 8 648
imp 28275 89
all 28276
imp 28277 89
imp 28278 371
imp 332 28279
all 28280
imp 722 89
imp 28281 28282
imp 28283 89
imp 28284 89
imp 332 28285
imp 28286 89
imp 28287 89
all 28288
imp 28289 89
* 5 183
= 319 28291
imp 28292 89
all 28293
imp 28294 89
* 17 386
= 59 28296
imp 28297 89
all 28298
imp 28299 89
imp 28212 28300
imp 332 28301
all 28302
= 128 28291
imp 28304 89
all 28305
imp 28306 89
imp 28307 89
imp 28303 28308
imp 28309 89
imp 28310 89
imp 28295 28311
imp 28312 89
spec 28288 27587 4319
spec 339 1 4319
spec 338 6 28315
mp 332 28316 4319
spec 323 5 4319
mp 12169 28317 28318
mp 28295 4319 28319
imp 28157 89
spec 10329 183 10331
imp 451 503
imp 332 28323
spec 28324 1 4319
mp 332 28325 4319
spec 354 17 10973
spec 224 183 23411
mp 28212 28328 4319
mp 28321 28329 4319
mp 390 28327 28330
mp 367 28326 28331
mp 371 28322 28332
mp 28300 4319 28333
intro 28334
= 64 28291
spec 28298 5 4319
= 1379 28296
subst 5460 1 183 4319 5617
* 1 386
= 391 28340
spec 66 183 4319
spec 28341 5 28342
subst 28338 183 1 28339 28343
mp 28336 28337 28344
intro 28345
mp 28300 4319 28346
intro 28347
mp 28321 28335 28348
intro 28349
dne 28350
intro 28351
intro 28352
gen 28353
mp 28303 4319 28354
= 8 28291
imp 28356 89
all 28357
imp 28358 89
spec 6582 1 6583
spec 23555 27587 28360
mp 136 28361 4319
spec 362 1 4319
spec 361 6 28363
mp 12169 28364 28318
mp 28359 28362 28365
mp 28307 28355 28366
intro 28367
mp 28310 28320 28368
intro 28369
mp 28313 28314 28370
intro 28371
intro 28372
mp 136 4319 4319
intro 28374
intro 28375
mp 376 4319 28376
intro 28377
dne 28378
mp 136 28373 28379
intro 28380
mp 374 4319 4319
intro 28382
intro 28383
mp 376 4319 28384
intro 28385
dne 28386
mp 374 28381 28387
intro 28388
mp 377 4319 4319
intro 28390
intro 28391
mp 379 4319 28392
intro 28393
dne 28394
mp 377 28389 28395
intro 28396
mp 379 4319 22046
intro 28398
dne 28399
mp 332 28397 28400
intro 28401
mp 380 28402 4319
mp 28290 4319 28403
intro 28404
gen 28405
mp 382 4319 28406
intro 28407
dne 28408
intro 28409
gen 28410
mp 28225 28274 28411
gen 28412
mp 385 28208 28413
intro 28414
+ 10344 1
= 28416 69
imp 28417 89
all 28418
imp 28419 89
= 25 10344
imp 28421 89
all 28422
imp 28423 89
= 128 24833
imp 28425 89
all 28426
imp 28427 89
+ 24833 1
= 28429 5
imp 28430 89
all 28431
imp 28432 89
imp 28433 136
imp 28428 28434
spec 23556 24063 23557
spec 28435 59 28436
= 5 24063
spec 23414 24063 23415
= 1 10344
refl 24063
law 28441
subst 28440 24063 5 19898 28442
mp 28438 28439 28443
mp 28424 28437 28444
= 28429 163
imp 28446 89
all 28447
imp 28448 89
imp 332 28449
imp 10857 28450
= 162 2242
imp 28452 89
all 28453
imp 28454 89
imp 123 28455
imp 23600 28456
all 28457
= 11419 163
imp 28459 89
all 28460
imp 28461 89
imp 123 28462
imp 11863 28463
all 28464
all 28465
spec 172 5 4319
spec 28466 5 28467
spec 28458 51 28468
spec 28451 1 28469
mp 10854 28470 10879
mp 332 28471 4319
mp 28420 28445 28472
intro 28473
gen 28474
gen 28475
mp 363 28415 28476
intro 28477
+ 20148 1
= 28479 14668
imp 28480 89
all 28481
imp 28482 89
= 13530 18
imp 28484 89
all 28485
imp 28486 89
imp 28487 1329
all 28488
spec 181 5 4319
spec 28489 1 28490
spec 179 51 28491
= 184 14668
imp 28493 89
all 28494
imp 28495 89
= 28479 183
imp 28497 89
all 28498
imp 28499 89
+ 15532 1
= 28501 386
imp 28502 89
all 28503
imp 28504 89
= 28501 5
imp 28506 89
all 28507
imp 28508 89
imp 6486 28509
imp 28505 28510
+ 6370 1
= 28512 17
imp 28513 89
all 28514
imp 28515 89
= 28512 5
imp 28517 89
all 28518
imp 28519 89
imp 123 28520
imp 28516 28521
all 28522
spec 140 14668 4319
spec 28523 6 28524
spec 28511 14665 28525
= 14668 6
imp 26448 28509
spec 125 14668 4319
spec 28528 6 28529
subst 28157 6 15521 26459 28159
subst 26448 15521 6 28531 26446
mp 28527 28530 28532
mp 28500 28526 28533
= 7 14668
imp 28535 89
all 28536
imp 28537 89
imp 201 6486
imp 11880 28539
spec 16757 208 16758
spec 28540 14665 28541
mp 188 28542 4319
= 208 14665
spec 14660 14665 14661
subst 14669 14665 319 14667 14683
subst 14659 319 14665 28546 14692
mp 28544 28545 28547
mp 28538 28543 28548
mp 28496 28534 28549
mp 28483 28492 28550
intro 28551
gen 28552
gen 28553
mp 356 28478 28554
intro 28555
= 1428 436
imp 28557 89
all 28558
imp 28559 89
* 127 64
= 28561 69
spec 28558 64 4319
* 142 9809
= 28564 1
* 341 5
* 2242 17
= 28567 1379
refl 28566
law 28569
subst 28568 341 17 4319 28570
= 1 28567
spec 9865 5 9871
subst 28572 28566 28561 28573 28570
subst 28565 28566 69 28571 28574
mp 28562 28563 28575
intro 28576
mp 28560 4319 28577
intro 28578
gen 28579
mp 344 4319 28580
intro 28581
dne 28582
intro 28583
gen 28584
gen 28585
gen 28586
mp 353 28556 28587
intro 28588
+ 16611 1
= 28590 69
imp 28591 89
all 28592
imp 28593 89
= 319 16611
imp 28595 89
all 28596
imp 28597 89
= 28590 5
imp 28599 89
all 28600
imp 28601 89
imp 28602 332
imp 28598 28603
spec 11820 16611 11821
spec 28604 59 28605
= 51 16611
= 51 1
imp 28608 332
spec 125 51 4319
spec 28609 16611 28610
= 1 16611
refl 16611
law 28613
subst 28612 16611 51 16691 28614
mp 28607 28611 28615
mp 28598 28606 28616
= 28590 163
imp 28618 89
all 28619
imp 28620 89
imp 332 28621
imp 580 28622
= 23607 2242
imp 28624 89
all 28625
imp 28626 89
imp 123 28627
imp 447 28628
all 28629
spec 23622 5 23623
spec 28630 51 28631
spec 28623 1 28632
mp 328 28633 4319
mp 332 28634 4319
mp 28594 28617 28635
intro 28636
intro 28637
gen 28638
gen 28639
mp 340 28589 28640
intro 28641
gen 12175
mp 324 28642 28643
intro 28644
s 9849
+ 28646 1
= 28647 288
imp 28648 89
all 28649
imp 28650 89
+ 293 9849
= 51 28652
imp 28653 89
all 28654
imp 28655 89
imp 28656 89
imp 28651 28657
imp 28658 89
imp 16589 28659
imp 266 28660
all 28661
all 28662
imp 28663 16601
imp 28664 89
imp 28665 89
imp 16582 28666
imp 28667 89
imp 28668 89
all 28669
imp 28670 89
spec 315 51 4319
+ 15367 1
= 28673 16642
imp 28674 89
all 28675
imp 28676 89
+ 16647 9783
= 51 28678
imp 28679 89
all 28680
imp 28681 89
imp 28682 89
imp 28677 28683
imp 28684 89
imp 16640 28685
imp 266 28686
all 28687
all 28688
imp 28689 16660
imp 28690 89
imp 28691 89
imp 16625 28692
imp 28693 89
spec 28669 51 4319
mp 28689 4319 16770
mp 16625 28696 16734
intro 28697
mp 28691 16735 28698
intro 28699
mp 28694 28695 28700
intro 28701
mp 28671 28672 28702
intro 28703
gen 28704
mp 318 28645 28705
intro 28706
imp 132 89
= 236 235
= 235 19353
imp 28710 11022
imp 26420 28711
= 19353 236
imp 28713 1610
imp 1329 28714
all 28715
spec 241 5 4319
spec 28716 17 28717
spec 28712 1 28718
imp 28282 451
spec 221 17 4319
spec 28720 5 28721
mp 28708 28722 4319
mp 462 28719 28723
* 127 6
= 1 28725
refl 235
law 28727
subst 28726 235 236 4319 28728
mp 28709 28724 28729
subst 2003 5 17 28730 5457
mp 37 4319 28731
intro 28732
= 19353 235
imp 28734 5131
imp 147 28735
* 142 208
= 28737 236
imp 28738 6805
imp 6575 28739
all 28740
spec 241 17 4319
spec 28741 5 28742
spec 28736 1 28743
mp 132 28744 4319
mp 237 28745 4319
mp 37 4319 28746
intro 28747
mp 28708 28733 28748
intro 28749
dne 28750
intro 28751
gen 28752
gen 28753
gen 28754
mp 245 28707 28755
intro 28756
= 27587 0
= 142 143
= 1 6377
refl 11366
law 28761
subst 28760 11366 127 11368 28762
subst 28759 0 1 6538 28763
subst 5132 128 17 4319 28764
intro 28765
= 28153 0
= 24670 0
imp 28768 206
spec 233 64 4319
spec 28769 1 28770
+ 9809 5
= 28772 1
= 1 28291
mulS 1 5
law 28775
refl 27587
law 28777
subst 28774 27587 28153 28776 28778
subst 28773 27587 0 4319 28779
mp 28767 28771 28780
mp 206 28766 28781
intro 28782
+ 28725 27587
+ 28725 0
= 28784 28785
+ 1 28291
= 28787 4961
= 28291 0
imp 28788 28789
+ 1 28296
= 28791 13
= 28296 5
imp 28792 28793
all 28794
spec 46 27587 4319
spec 28795 0 28796
spec 28790 28725 28797
* 142 183
+ 28799 28291
= 28800 1
* 128 6
* 13403 183
= 28803 1
* 17 6
* 127 183
= 28806 1
+ 28799 0
= 1 28808
add0 28725
law 28810
refl 28785
law 28812
subst 28809 28785 28725 28811 28813
= 1 28799
refl 28725
law 28816
subst 28815 28725 28805 4319 28817
subst 28807 28725 28785 28814 28818
* 1 183
= 28803 28820
refl 28802
law 28822
subst 28821 128 17 4319 28823
subst 28804 28805 28785 28819 28824
+ 9783 127
+ 64 28826
+ 1 28827
= 1 28803
* 13058 15521
+ 5 142
* 28831 20134
= 28832 1
+ 1 64
+ 28834 28826
+ 26680 1
+ 5 24670
= 28836 28837
spec 22 64 24013
spec 28838 28826 28839
* 1 15521
* 127 15521
+ 28841 28842
* 5 20134
* 142 20134
+ 28844 28845
= 28846 1
+ 28834 28842
+ 26680 28845
= 28849 28836
= 28845 1
+ 127 9783
spec 12657 9783 12658
+ 24833 163
+ 10376 161
= 28855 1
+ 127 163
+ 142 161
= 28858 143
refl 28857
law 28860
subst 28859 163 9783 15361 28861
= 28855 15511
spec 53 127 4319
refl 28854
law 28865
subst 28863 24833 127 28864 28866
subst 28856 28857 28852 28862 28867
* 142 319
+ 10376 1428
= 28869 28870
spec 26747 51 26748
spec 28871 5 28872
subst 28851 28854 28852 28868 28873
subst 28851 28852 28826 28853 28874
refl 28848
law 28876
subst 28850 28842 28826 28875 28877
+ 1 28845
= 28846 28879
= 28844 1
+ 52 64
+ 24063 9809
+ 1 9809
= 28883 28884
refl 28882
law 28886
subst 28885 52 1 24123 28887
spec 24130 5 24131
subst 28881 28882 28834 28888 28889
refl 28843
law 28891
subst 28880 28841 28834 28890 28892
subst 28847 28848 28835 28878 28893
* 28831 1
+ 59 1428
= 28895 28896
spec 79 127 24141
spec 28897 15521 28898
subst 28833 28843 28835 28894 28899
subst 28833 28835 28828 28840 28900
* 13058 6
* 28831 183
= 28903 28895
refl 28902
law 28905
subst 28904 6 15521 26459 28906
spec 12657 1 12658
subst 28821 128 13058 28908 28823
subst 28804 28902 28830 28907 28909
subst 28804 28830 28828 28901 28910
subst 28829 28802 28828 28911 28823
+ 28826 28834
+ 2459 142
+ 28914 26680
= 28915 1
+ 64 127
+ 1 28917
+ 9783 28918
+ 9809 142
+ 5 28920
+ 2459 28921
= 28922 1
+ 9783 28917
+ 1 28924
+ 2459 28920
+ 5 28926
= 28927 8
+ 2459 24670
+ 9809 15355
= 28929 28930
spec 26853 64 26854
spec 28931 127 28932
refl 28925
law 28934
subst 28928 28924 28827 28933 28935
spec 26853 1 26854
spec 25905 28917 28937
subst 28923 28925 28828 28936 28938
+ 127 28834
+ 9783 28940
+ 142 26680
+ 2459 28942
= 28943 15355
= 28942 1
+ 127 64
+ 1 28946
+ 142 9809
+ 5 28948
= 28949 8
spec 12657 64 12658
refl 28947
law 28952
subst 28950 28946 28917 28951 28953
spec 20179 64 24444
subst 28945 28947 28918 28954 28955
refl 28941
law 28957
subst 28944 28940 28918 28956 28958
+ 28914 1
+ 2459 143
= 28960 28961
+ 884 5
+ 28963 1
= 28964 26849
all 28965
spec 23 9783 4319
spec 28966 127 28967
spec 28962 28834 28968
subst 28916 28941 28919 28959 28969
subst 28916 28919 28828 28939 28970
+ 28826 27587
+ 28914 28291
= 28973 28960
= 28291 1
= 28291 59
subst 28976 6 15521 26459 28778
subst 28975 28841 28834 28890 28977
refl 28972
law 28979
subst 28974 27587 28834 28978 28980
= 28800 28787
= 28799 1
= 28799 1428
subst 28984 6 15521 26459 28817
subst 28983 28842 28826 28875 28985
refl 28784
law 28987
subst 28982 28725 28826 28986 28988
subst 28801 28972 28913 28981 28989
subst 28801 28913 28828 28971 28990
subst 28801 28828 28802 28912 28991
subst 28801 28802 28785 28825 28992
mp 28786 28798 28993
mp 28758 28783 28994
mp 5131 4319 28995
intro 28996
gen 28997
mp 131 4319 28998
intro 28999
dne 29000
intro 29001
intro 29002
gen 29003
gen 29004
gen 29005
mp 242 28757 29006
intro 29007
+ 5 208
= 29009 0
= 208 0
imp 29010 29011
imp 232 29012
all 29013
= 4961 0
imp 29015 1468
ind 232
mp 29016 29017 6909
= 9 0
nz 8
law 29020
s 18
= 29022 1
+ 17 6
= 1 29024
addS 5 1
law 29026
refl 29009
law 29028
subst 29025 29009 9 29027 29029
subst 29023 29009 0 4319 29030
mp 29019 29021 29031
intro 29032
dne 29033
intro 29034
intro 29035
gen 29036
mp 29014 29018 29037
gen 29038
mp 234 29008 29039
intro 29040
spec 16757 1 16758
spec 6488 5 29042
spec 16245 1 16246
mp 123 29044 4319
mp 202 29045 4319
mp 201 29043 29046
mp 219 29047 4319
mp 16739 16740 29048
intro 29049
dne 29050
intro 29051
intro 29052
gen 29053
gen 29054
mp 230 29041 29055
intro 29056
mp 207 27902 4319
spec 1975 1 4319
+ 648 5
= 29060 1
= 1 148
refl 150
law 29063
subst 29062 150 17 4319 29064
subst 1665 17 150 29065 12183
= 29060 143
+ 51 13058
+ 127 208
+ 142 6
= 1 29070
= 29070 1
+ 142 15521
= 29073 1
+ 51 13403
= 29075 319
refl 20175
law 29077
subst 29076 128 13058 28908 29078
+ 142 319
+ 51 143
= 29080 29081
spec 24436 51 24437
spec 29082 1 29083
subst 29074 20175 29068 29079 29084
= 29070 143
refl 29069
law 29087
subst 29086 208 319 14692 29088
subst 29072 20174 29068 29085 29089
subst 29071 29069 29068 29090 29088
+ 15498 1
+ 6341 5
= 29093 1
+ 6341 1
= 29095 29081
spec 25918 127 25919
spec 29096 1 29097
subst 29094 20175 29068 29079 29098
= 29060 13
refl 752
law 29101
subst 29100 386 15498 15547 29102
subst 29061 29092 29068 29099 29103
subst 29061 29068 29069 29091 29104
subst 29067 208 5 14006 29105
subst 29061 150 17 29066 29106
mp 6479 29059 29107
intro 29108
mp 1977 4319 29109
intro 29110
gen 29111
mp 211 29058 29112
intro 29113
dne 29114
mp 6482 4319 29115
intro 29116
= 127 128
subst 29118 0 1 6538 19934
subst 3677 25 5 4319 29119
mp 37 4319 29120
intro 29121
dne 29122
mp 6482 4319 29123
intro 29124
mp 207 29117 29125
intro 29126
dne 29127
mp 6482 4319 29128
intro 29129
gen 29130
mp 122 4319 29131
intro 29132
dne 29133
intro 29134
intro 29135
gen 29136
gen 29137
mp 226 29057 29138
intro 29139
imp 201 89
= 8 183
imp 29142 89
all 29143
imp 29144 89
imp 29141 29145
all 29146
imp 221 29147
all 29148
imp 112 89
imp 29150 2099
all 29151
ind 221
mp 112 4319 6597
intro 29154
dne 29155
intro 29156
gen 29157
mp 29152 29153 29158
spec 190 1 4319
spec 189 17 29160
spec 28720 1 4319
imp 722 11843
spec 190 17 4319
spec 29163 1 29164
mp 136 29165 4319
subst 11815 208 5 14006 29166
mp 6482 4319 29167
intro 29168
mp 375 29162 29169
mp 367 29161 29170
subst 28278 208 5 14006 29171
mp 10888 4319 29172
intro 29173
gen 29174
mp 211 29058 29175
intro 29176
dne 29177
mp 29145 4319 29178
intro 29179
spec 112 6 4319
subst 28212 0 1 6538 29181
mp 29145 4319 29182
intro 29183
mp 207 29180 29184
intro 29185
dne 29186
intro 29187
gen 29188
intro 29189
gen 29190
mp 29149 29159 29191
mp 222 29140 29192
intro 29193
imp 29011 89
= 6 208
imp 29196 89
all 29197
imp 29198 89
imp 29195 29199
imp 213 29200
all 29201
= 0 208
imp 29203 89
all 29204
imp 29205 89
imp 1481 29206
ind 213
dne 18543
intro 29209
mp 29207 29208 29210
= 208 208
spec 29197 1 4319
refl 208
law 29214
mp 29212 29213 29215
intro 29216
intro 29217
intro 29218
gen 29219
mp 29202 29211 29220
mp 214 29194 29221
intro 29222
mp 201 29043 4319
spec 125 1 4319
spec 124 5 29225
subst 2003 5 1 4319 5457
mp 5460 29226 29227
mp 219 29224 29228
mp 16739 16740 29229
intro 29230
intro 29231
gen 29232
gen 29233
mp 205 29223 29234
intro 29235
nz 1
law 29237
= 29009 12573
+ 1 6
= 29240 4961
= 6 0
imp 29241 29242
+ 1 183
= 29244 13
= 183 5
imp 29245 29246
all 29247
spec 46 208 4319
spec 29248 0 29249
spec 29243 5 29250
= 29024 1
= 1 19930
refl 12573
law 29254
subst 29253 12573 5 12575 29255
subst 26430 5 12573 29256 4319
+ 17 15521
= 29258 1
+ 17 319
= 29260 26439
spec 24280 51 24281
spec 29261 1 29262
subst 29259 25428 26427 26437 29263
= 29024 25
subst 29265 208 319 14692 29029
subst 29252 25427 26427 29264 29266
subst 29252 26427 7 26464 29267
subst 29252 7 12573 29257 29268
mp 29239 29251 29269
mp 29011 29238 29270
mp 89 4319 29271
intro 29272
gen 29273
mp 194 4319 29274
intro 29275
dne 29276
intro 29277
gen 29278
mp 197 29236 29279
intro 29280
spec 11878 1 4319
+ 386 5
= 29283 208
= 1 150
refl 25
law 29286
subst 29285 25 5 4319 29287
subst 2003 5 25 29288 5457
= 29283 1
+ 51 42
s 25
s 150
= 1 29293
= 29293 1
+ 42 51
+ 13023 51
= 29297 1
+ 1 20134
spec 25429 17 25431
+ 1 20148
+ 5 15532
= 29302 8
refl 29301
law 29304
subst 29303 20148 20134 20149 29305
+ 13023 1
= 29307 24278
spec 22 17 24013
spec 29308 51 29309
subst 29298 29301 29299 29306 29310
subst 29298 29299 29291 29300 29311
s 42
= 1 29297
+ 42 0
s 29315
+ 13023 0
s 29317
= 29318 208
add0 42
law 29320
refl 29316
law 29322
subst 29319 29315 42 29321 29323
addS 42 0
law 29325
subst 29298 29316 29313 29324 29326
refl 29296
law 29328
subst 29314 29296 29313 29327 29329
= 29293 208
refl 29292
law 29332
subst 29331 25 42 13061 29333
subst 29295 29313 29296 29330 29334
subst 29295 29296 29291 29312 29335
subst 29294 29292 29291 29336 29333
+ 15498 5
= 29338 1
+ 51 150
= 29340 319
refl 26439
law 29342
subst 29341 25 42 13061 29343
= 29092 20175
spec 25918 17 25919
spec 29345 1 29346
subst 29339 26439 29291 29344 29347
= 29283 13
refl 184
law 29350
subst 29349 183 20134 20163 29351
subst 29290 26438 29291 29348 29352
subst 29290 29291 29292 29337 29353
subst 29284 25 5 29289 29354
mp 185 29282 29355
intro 29356
mp 11880 4319 29357
intro 29358
gen 29359
mp 122 4319 29360
intro 29361
dne 29362
intro 29363
gen 29364
gen 29365
mp 191 29281 29366
intro 29367
spec 145 1 4319
+ 128 5
= 29370 18
= 13530 128
= 13403 127
imp 29372 29373
= 21591 8
= 21590 5
imp 29375 29376
all 29377
spec 40 128 4319
spec 29378 17 29379
spec 29374 5 29380
+ 13403 17
= 29382 1
+ 1 13023
+ 148 5
= 1 29385
= 29385 1
+ 7003 5
= 29388 1
+ 5 13058
spec 32 127 24296
+ 17 13403
= 29392 25
refl 24278
law 29394
subst 29393 128 13058 28908 29395
+ 7003 1
+ 17 143
= 29397 29398
spec 23971 127 23972
spec 29399 1 29400
subst 29389 24278 29390 29396 29401
subst 29389 29390 29384 29391 29402
= 29385 13
refl 174
law 29405
subst 29404 150 13023 13347 29406
subst 29387 29307 29384 29403 29407
subst 29386 174 29384 29408 29406
+ 13058 5
+ 28831 17
= 29411 1
+ 1 150
+ 5 148
= 29414 8
refl 29413
law 29416
subst 29415 150 13023 13347 29417
+ 28831 1
= 29419 20178
spec 22 127 24013
spec 29420 5 29421
subst 29412 29413 29384 29418 29422
= 29382 42
refl 29370
law 29425
subst 29424 128 13058 28908 29426
subst 29383 29410 29384 29423 29427
subst 29383 29384 174 29409 29428
subst 29383 174 18 4319 29429
mp 29371 29381 29430
mp 129 29369 29431
intro 29432
mp 147 4319 29433
intro 29434
gen 29435
mp 177 4319 29436
intro 29437
dne 29438
intro 29439
gen 29440
gen 29441
gen 29442
mp 182 29368 29443
intro 29444
= 15439 161
imp 29446 89
all 29447
imp 29448 89
= 15451 1138
imp 29450 89
all 29451
imp 29452 89
+ 9783 1428
+ 1138 29454
= 29455 161
spec 29451 29454 4319
+ 2459 64
+ 15303 29458
= 29459 1058
= 1 8893
refl 562
law 29462
subst 29461 562 142 4319 29463
subst 2899 142 562 29464 11999
* 8893 5
+ 2459 29466
+ 15303 29467
* 8893 1
= 29468 29469
= 1 13403
refl 128
law 29472
subst 29471 128 17 4319 29473
subst 1665 17 128 29474 12183
= 29468 1
+ 9783 884
+ 12056 29477
+ 64 29478
* 562 128
* 8893 13403
= 1 29481
= 29481 1
+ 5 282
* 29484 13058
+ 17 599
* 29486 28831
= 29487 1
+ 64 9783
+ 12056 884
+ 29489 29490
+ 9809 2459
+ 937 10503
+ 29492 29493
= 29494 1
+ 9783 29490
+ 64 29496
+ 2459 29493
+ 9809 29498
= 29499 24670
+ 2459 23942
+ 937 15355
= 29501 29502
spec 26853 12056 26854
spec 29503 884 29504
refl 29497
law 29506
subst 29500 29496 29478 29505 29507
+ 29492 1
= 29509 28930
spec 24780 9783 24781
spec 29510 29490 29511
subst 29495 29497 29479 29508 29512
* 5 13058
* 282 13058
+ 29514 29515
* 17 28831
* 599 28831
+ 29517 29518
= 29519 1
+ 29489 29515
+ 29492 29518
= 29522 29509
= 29518 1
+ 1283 1138
+ 10651 15303
= 29526 1
+ 12056 1138
+ 937 15303
= 29529 23942
spec 24505 127 24506
refl 29528
law 29532
subst 29530 1138 884 29531 29533
+ 1 15303
= 29526 29535
refl 29525
law 29537
subst 29536 1283 12056 24507 29538
subst 29527 29528 29490 29534 29539
* 599 8
+ 10651 1554
= 29541 29542
spec 13813 1 13814
spec 29543 127 29544
subst 29524 29525 29490 29540 29545
refl 29521
law 29547
subst 29523 29515 29490 29546 29548
+ 1 29518
= 29519 29550
= 29517 1
+ 59 9783
+ 69 2459
= 29554 15356
refl 29553
law 29556
subst 29555 59 64 9822 29557
spec 24079 1 24080
spec 72 127 29559
subst 29552 29553 29489 29558 29560
refl 29516
law 29562
subst 29551 29514 29489 29561 29563
subst 29520 29521 29491 29549 29564
* 29486 1
+ 70 1554
= 29566 29567
* 150 1
+ 341 59
= 29569 29570
all 29571
spec 80 5 4319
spec 29572 282 29573
spec 29568 13058 29574
subst 29488 29516 29491 29565 29575
subst 29488 29491 29479 29513 29576
* 29484 128
* 29486 13403
= 29579 29566
refl 29578
law 29581
subst 29580 128 13058 28908 29582
* 1 13403
= 29481 29584
spec 13130 5 13131
refl 29480
law 29587
subst 29585 562 29484 29586 29588
subst 29483 29578 29485 29583 29589
subst 29483 29485 29479 29577 29590
subst 29482 29480 29479 29591 29588
+ 12056 9783
+ 64 29593
+ 884 29594
+ 937 2459
+ 9809 29596
+ 10503 29597
= 29598 1
+ 884 29593
+ 64 29600
+ 10503 29596
+ 9809 29602
= 29603 24670
= 29602 1
+ 884 9783
+ 12056 29606
+ 10503 2459
+ 937 29608
= 29609 23942
+ 10503 1
+ 1 10503
= 29611 29612
spec 15 884 4319
spec 29613 9783 29614
refl 29607
law 29616
subst 29610 29606 29477 29615 29617
+ 10503 23942
+ 937 29611
= 29619 29620
+ 10601 8
+ 10601 1
+ 5 29623
= 29622 29624
all 29625
spec 34 884 4319
spec 29626 12056 29627
spec 29621 9783 29628
subst 29605 29607 29478 29618 29629
refl 29601
law 29631
subst 29604 29600 29478 29630 29632
+ 10503 24670
+ 9809 29611
= 29634 29635
spec 29626 64 29627
spec 29636 29593 29637
subst 29599 29601 29479 29633 29638
* 562 1
+ 9783 29640
+ 884 29641
+ 10503 29467
= 29643 29611
= 29467 1
+ 64 12056
+ 9783 29646
+ 9809 937
+ 2459 29648
= 29649 1
+ 9783 12056
+ 64 29651
+ 2459 937
+ 9809 29653
= 29654 24670
spec 15357 12056 15358
refl 29652
law 29657
subst 29655 29651 29593 29656 29658
spec 28931 12056 28932
subst 29650 29652 29594 29659 29660
= 29467 15355
= 29466 1
* 29484 1
* 29486 5
= 29665 1
+ 59 1283
+ 69 10651
= 29668 1
+ 64 1283
+ 9809 10651
= 29671 24670
refl 29670
law 29673
subst 29672 1283 12056 24507 29674
= 29668 13782
refl 29667
law 29677
subst 29676 59 64 9822 29678
subst 29669 29670 29646 29675 29679
spec 29568 1 29574
subst 29666 29667 29646 29680 29681
= 29466 64
refl 29640
law 29684
subst 29683 562 29484 29586 29685
subst 29663 29664 29646 29682 29686
refl 29641
law 29688
subst 29662 29640 29646 29687 29689
subst 29645 29647 29594 29661 29690
refl 29642
law 29692
subst 29644 29641 29594 29691 29693
+ 1 29467
= 29468 29695
+ 1138 29641
refl 29697
law 29698
subst 29696 1138 884 29531 29699
subst 29476 29642 29595 29694 29700
subst 29476 29595 29479 29639 29701
subst 29476 29479 29480 29592 29702
subst 29470 128 17 29475 29703
subst 29460 562 142 29465 29704
mp 29456 29457 29705
intro 29706
mp 29453 4319 29707
intro 29708
gen 29709
mp 131 4319 29710
intro 29711
dne 29712
mp 29449 4319 29713
intro 29714
gen 29715
mp 146 4319 29716
intro 29717
dne 29718
intro 29719
intro 29720
gen 29721
gen 29722
gen 29723
gen 29724
mp 173 29445 29725
intro 29726
+ 7004 1
= 29728 148
imp 29729 89
all 29730
imp 29731 89
+ 1141 1
= 29733 7004
imp 29734 89
all 29735
imp 29736 89
+ 7004 8
= 29738 148
spec 29735 8 4319
+ 1141 18
= 29741 13058
+ 8893 1
= 29741 29743
= 29741 1
+ 5 20170
+ 1 29746
+ 562 128
+ 8893 13403
= 1 29749
= 29749 1
+ 29484 13058
+ 29486 28831
= 29753 1
+ 1 20170
+ 5 29755
spec 32 20170 24296
+ 282 13058
+ 5 29758
+ 599 28831
+ 17 29760
= 29761 25
= 29760 1
+ 1 7004
+ 5 1141
= 29765 8
spec 13130 127 13131
refl 29764
law 29768
subst 29766 7004 20170 29767 29769
+ 606 8
+ 5 2556
= 29771 29772
all 29773
spec 34 282 4319
spec 29774 1 29775
spec 6273 127 29776
subst 29763 29764 29755 29770 29777
refl 29759
law 29779
subst 29762 29758 29755 29778 29780
+ 29486 1
+ 17 1503
= 29782 29783
spec 23971 282 23972
spec 29784 13058 29785
subst 29754 29759 29756 29781 29786
subst 29754 29756 29747 29757 29787
+ 29484 128
+ 29486 13403
= 29790 29782
refl 29789
law 29792
subst 29791 128 13058 28908 29793
+ 1 13403
= 29749 29795
refl 29748
law 29797
subst 29796 562 29484 29586 29798
subst 29751 29789 29752 29794 29799
subst 29751 29752 29747 29788 29800
subst 29750 29748 29747 29801 29798
+ 20170 13
+ 142 599
+ 29804 13475
= 29805 1
+ 1 29484
+ 127 29807
+ 5 29486
+ 142 29809
= 29810 1
+ 127 29484
+ 1 29812
+ 142 29486
+ 5 29814
= 29815 8
+ 142 25
= 29817 29398
spec 24436 5 24437
spec 29818 282 29819
refl 29813
law 29821
subst 29816 29812 29746 29820 29822
spec 20179 29484 24444
subst 29811 29813 29747 29823 29824
+ 282 13
+ 127 29826
+ 599 13475
+ 142 29828
= 29829 143
= 29828 1
+ 1 562
+ 5 8893
= 29833 8
refl 29832
law 29835
subst 29834 562 29484 29586 29836
spec 6273 5 29776
subst 29831 29832 29807 29837 29838
refl 29827
law 29840
subst 29830 29826 29807 29839 29841
+ 29804 1
+ 142 1503
= 29843 29844
= 13541 24433
all 29846
spec 23 127 4319
spec 29847 282 29848
spec 29845 13 29849
subst 29806 29827 29808 29842 29850
subst 29806 29808 29747 29825 29851
+ 20170 8
+ 29804 18
= 29854 29843
refl 29853
law 29856
subst 29855 8 13 13493 29857
+ 1 18
= 29741 29859
refl 29738
law 29861
subst 29860 7004 20170 29767 29862
subst 29745 29853 29803 29858 29863
subst 29745 29803 29747 29852 29864
subst 29745 29747 29748 29802 29865
subst 29744 128 17 29475 29866
subst 29742 562 142 29465 29867
mp 29739 29740 29868
intro 29869
mp 29737 4319 29870
intro 29871
gen 29872
mp 131 4319 29873
intro 29874
dne 29875
mp 29732 4319 29876
intro 29877
gen 29878
mp 146 4319 29879
intro 29880
dne 29881
intro 29882
intro 29883
gen 29884
gen 29885
gen 29886
gen 29887
mp 160 29727 29888
intro 29889
= 20177 17
spec 11861 8 4319
+ 282 18
= 29893 1
= 29893 13
= 1 21590
subst 29896 13403 127 4319 21708
subst 1838 127 13403 29897 15074
+ 1 28831
+ 21590 5
= 1 29900
= 29900 1
+ 21882 5
= 29903 1
+ 5 11986
spec 32 142 24296
+ 17 562
= 29907 25
spec 6371 1 6372
refl 20178
law 29910
subst 29908 143 11986 29909 29911
+ 21882 1
+ 17 1344
= 29913 29914
spec 23971 142 23972
spec 29915 1 29916
subst 29904 20178 29905 29912 29917
subst 29904 29905 29899 29906 29918
= 29900 13
spec 6371 5 6372
refl 13530
law 29922
subst 29920 13403 28831 29921 29923
subst 29902 29419 29899 29919 29924
subst 29901 13530 29899 29925 29923
+ 142 13
+ 282 13475
= 29928 1
+ 5 21590
= 29930 8
refl 29795
law 29932
subst 29931 13403 28831 29921 29933
spec 6274 1 6275
spec 24435 5 29935
subst 29929 29795 29899 29934 29936
= 29893 1344
refl 20177
law 29939
subst 29938 8 13 13493 29940
subst 29894 29927 29899 29937 29941
subst 29894 29899 13530 29926 29942
subst 29895 13403 127 29898 29943
subst 29894 128 17 29475 29944
mp 29891 29892 29945
intro 29946
mp 11863 4319 29947
intro 29948
gen 29949
mp 131 4319 29950
intro 29951
dne 29952
mp 1329 4319 29953
intro 29954
gen 29955
mp 131 4319 29956
intro 29957
dne 29958
intro 29959
intro 29960
gen 29961
gen 29962
gen 29963
mp 141 29890 29964
intro 29965
= 12573 1
spec 121 0 4319
= 19930 1
subst 29969 5 1 4319 12575
mp 29967 29968 29970
intro 29971
intro 29972
gen 29973
gen 29974
mp 126 29966 29975
intro 29976
= 14665 208
spec 115 51 4319
= 1 6
subst 29980 208 319 14692 29215
subst 14670 319 208 29981 14667
mp 29978 29979 29982
intro 29983
gen 29984
mp 118 29977 29985
intro 29986
spec 110 1 4319
mp 3 29988 11565
intro 29989
gen 29990
mp 113 29987 29991
intro 29992
= 4961 1
spec 105 0 4319
mp 29994 29995 14675
intro 29996
gen 29997
mp 108 29993 29998
intro 29999
* 1 0
= 30001 0
spec 100 0 4319
mul0 1
law 30004
mp 30002 30003 30005
intro 30006
gen 30007
mp 103 30000 30008
intro 30009
spec 95 1 4319
mp 56 30011 14573
intro 30012
gen 30013
mp 98 30010 30014
intro 30015
spec 90 51 4319
mp 53 30017 24123
intro 30018
gen 30019
mp 93 30016 30020
intro 30021
* 69 208
* 17 236
= 30023 30024
imp 84 30025
all 30026
* 59 0
* 5 30001
= 30028 30029
ind 84
* 69 0
= 30032 1
= 6614 70
= 1 12135
refl 30001
law 30036
subst 30035 30001 0 30005 30037
refl 12135
law 30039
subst 30034 0 30001 30038 30040
= 1 6614
mul0 5
law 30043
subst 30042 12135 0 30044 30040
subst 6532 12135 30029 30041 30045
mul0 59
law 30047
subst 30033 0 30029 30046 30048
mp 30030 30031 30049
* 436 6
= 30051 1
+ 82 69
* 436 5
+ 30054 436
= 30055 1
+ 83 69
+ 27068 436
= 30058 1
+ 59 5
* 17 30060
+ 69 17
* 127 30062
= 30063 341
= 1 28805
mulS 5 1
law 30066
refl 236
law 30068
subst 30065 236 30060 30067 30069
refl 30061
law 30071
subst 30064 30060 236 30070 30072
= 1 30063
* 127 2112
+ 27068 341
= 30075 30076
spec 24845 59 24846
spec 30077 5 30078
subst 30074 30061 30057 30079 30072
subst 30059 30061 30024 30073 30080
= 30055 26239
refl 30053
law 30083
subst 30082 82 83 4319 30084
subst 30056 30057 30024 30081 30085
mulS 69 1
law 30087
subst 30052 30053 30024 30086 30088
intro 30089
gen 30090
mp 30027 30050 30091
gen 30092
gen 30093
mp 87 30022 30094
intro 30095
* 2654 5
= 30097 1
* 1 18
* 5 2654
= 30100 1
+ 1379 64
+ 9783 9809
= 30103 1
+ 70 64
+ 163 9809
= 30106 6553
spec 66 1 4319
spec 65 5 30108
refl 30105
law 30110
subst 30107 64 59 30109 30111
= 30103 28884
spec 65 17 30108
refl 30102
law 30115
subst 30113 1379 70 30114 30116
subst 30104 30105 77 30112 30117
* 5 128
+ 9783 59
= 30119 30120
spec 73 17 24115
spec 30121 5 30122
subst 30101 30102 77 30118 30123
* 2654 1
* 1 2654
= 30125 30126
spec 66 18 4319
spec 30127 1 30128
subst 30098 30099 77 30124 30129
gen 30130
gen 30131
gen 30132
mp 81 30096 30133
intro 30134
* 17 29009
+ 69 235
= 30136 30137
imp 72 30138
all 30139
* 5 4961
+ 59 12135
= 30141 30142
ind 72
* 17 12573
= 30145 1
= 69 1
+ 59 0
+ 69 0
= 30149 2112
refl 30148
law 30151
subst 30150 0 12135 30045 30152
= 1 30149
add0 59
law 30155
subst 30154 30148 59 30156 30152
subst 30147 30148 30142 30153 30157
= 30145 70
refl 30141
law 30160
subst 30159 4961 1 14675 30161
subst 30146 59 30142 30158 30162
mp 30143 30144 30163
* 127 29024
= 30165 1
* 17 9
* 127 29022
= 30168 1
+ 68 17
* 127 18
+ 30171 127
= 30172 1
+ 71 17
+ 436 163
+ 30175 127
= 30176 1
+ 70 17
+ 69 30178
+ 163 127
+ 436 30180
= 30181 2305
mulS 17 1
law 30183
subst 28726 235 30178 30184 28728
refl 30179
law 30186
subst 30182 30178 235 30185 30187
+ 30175 1
+ 436 6553
= 30189 30190
+ 6506 1
+ 2336 8
= 30192 30193
all 30194
spec 23 69 4319
spec 30195 70 30196
spec 30191 17 30197
subst 30177 30179 30137 30188 30198
= 30172 13058
refl 30170
law 30201
subst 30200 68 71 4319 30202
subst 30173 30174 30137 30199 30203
mulS 17 8
law 30205
subst 30169 30170 30137 30204 30206
= 30165 341
refl 30136
law 30209
subst 30208 29009 9 29027 30210
subst 30166 30167 30137 30207 30211
intro 30212
gen 30213
mp 30140 30164 30214
gen 30215
gen 30216
mp 75 30135 30217
intro 30218
= 236 27920
imp 65 30220
all 30221
= 30001 48
ind 65
= 12135 1
= 1 11568
spec 49 1 4319
refl 48
law 30228
subst 30226 48 0 30227 30229
subst 30225 0 48 30230 30005
mp 30223 30224 30231
= 28805 1
= 30062 1
+ 64 5
= 1 16255
spec 62 1 4319
spec 61 5 30237
refl 27920
law 30239
subst 30236 27920 30235 30238 30240
= 30062 42
refl 30060
law 30243
subst 30242 59 64 4319 30244
subst 30234 30235 27920 30241 30245
subst 30233 30060 27920 30246 30067
intro 30247
gen 30248
mp 30222 30232 30249
gen 30250
mp 67 30219 30251
intro 30252
* 6 208
+ 236 208
= 30254 30255
imp 61 30256
all 30257
+ 30001 0
= 28038 30259
ind 61
= 28042 1
+ 12135 0
= 1 30263
add0 30001
law 30265
refl 30259
law 30267
subst 30264 30259 30001 30266 30268
subst 6532 30001 30259 30269 30038
subst 30262 0 30259 30270 28046
mp 30260 30261 30271
* 183 6
= 30273 1
+ 1737 183
= 30275 1
+ 60 6
+ 69 5
+ 30278 183
= 30279 1
+ 60 5
s 30281
+ 30278 17
s 30283
= 30284 1
+ 30060 1
s 30286
+ 30062 5
s 30288
= 30289 1
+ 30060 208
+ 30062 6
= 30292 29240
refl 30291
law 30294
subst 30293 30060 236 30070 30295
= 1 30292
addS 30060 1
law 30298
subst 30297 30291 30287 30299 30295
subst 30290 30291 30255 30296 30300
= 30284 208
+ 30278 1
+ 2112 5
= 30303 30304
+ 532 1
+ 2305 5
= 30306 30307
all 30308
spec 29 59 4319
spec 30309 1 30310
spec 30305 5 30311
refl 30282
law 30313
subst 30302 30281 30286 30312 30314
subst 30285 30287 30255 30301 30315
addS 60 5
law 30317
subst 30280 30282 30255 30316 30318
= 30275 29244
subst 30320 58 60 4319 28166
subst 30276 30277 30255 30319 30321
mulS 6 1
law 30323
subst 30274 28164 30255 30322 30324
intro 30325
gen 30326
mp 30258 30272 30327
gen 30328
mp 63 30253 30329
intro 30330
* 51 208
= 30332 208
imp 56 30333
all 30334
* 51 0
= 30336 0
ind 56
mul0 51
law 30339
mp 30337 30338 30340
* 51 6
= 30342 1
+ 55 51
+ 248 51
= 30345 1
+ 55 0
s 30347
+ 248 0
s 30349
= 30350 1
subst 14685 55 1 4319 14687
= 30350 208
add0 55
law 30354
refl 30348
law 30356
subst 30353 30347 55 30355 30357
subst 30351 14655 208 30352 30358
addS 55 0
law 30360
subst 30346 30348 208 30359 30361
mulS 51 1
law 30363
subst 30343 30344 208 30362 30364
intro 30365
gen 30366
mp 30335 30341 30367
mp 57 30331 30368
intro 30369
= 24063 1
+ 30001 1
+ 12135 5
= 30373 1
= 30373 13
refl 30372
law 30376
subst 30375 30001 0 30005 30377
subst 30374 2 1 11565 30378
mulS 1 0
law 30380
subst 30371 30372 1 30379 30381
gen 30382
mp 54 30370 30383
intro 30384
* 0 208
= 30386 0
imp 49 30387
all 30388
* 0 0
= 30390 0
ind 49
mul0 0
law 30393
mp 30391 30392 30394
* 0 6
= 30396 1
+ 48 0
+ 11568 0
= 30399 1
add0 48
law 30401
subst 30400 48 0 4319 30402
mulS 0 1
law 30404
subst 30397 30398 0 30403 30405
intro 30406
gen 30407
mp 30389 30395 30408
mp 50 30385 30409
intro 30410
= 128 25
imp 30412 5131
= 143 8
imp 30414 6805
all 30415
spec 40 17 4319
spec 30416 5 30417
spec 30413 1 30418
= 150 1
= 13023 1
spec 14 5 14666
subst 30421 13 8 30422 4319
subst 30420 42 8 30423 13061
mp 36 30419 30424
intro 30425
gen 30426
gen 30427
gen 30428
mp 47 30411 30429
intro 30430
+ 17 208
= 30432 29009
imp 30433 37
imp 38 30434
all 30435
= 12573 4961
imp 30437 119
ind 38
subst 29969 4961 1 14675 4319
subst 2351 12573 1 30440 29256
intro 30441
mp 30438 30439 30442
= 29292 9
inj 25 8
law 30445
+ 127 6
= 30447 1
subst 30448 29009 9 29027 4319
= 1 30447
addS 17 1
law 30451
refl 30432
law 30453
subst 30450 30432 29292 30452 30454
subst 29295 30432 9 30449 30455
mp 30444 30446 30456
mp 36 4319 30457
intro 30458
intro 30459
gen 30460
mp 30436 30443 30461
gen 30462
gen 30463
mp 41 30431 30464
intro 30465
+ 127 18
= 30467 1
+ 2654 5
= 30469 1
+ 13475 1
+ 13590 1
= 30472 24697
spec 23971 17 23972
spec 30473 1 30474
= 30469 13
spec 13059 5 13060
refl 19
law 30478
subst 30476 18 13475 30477 30479
subst 30470 30471 31 30475 30480
= 1 30469
+ 2654 1
= 30483 24696
spec 20194 5 20195
spec 30484 1 30485
subst 30482 19 20 30486 30479
subst 30468 19 31 30481 30487
gen 30488
gen 30489
gen 30490
mp 35 30466 30491
intro 30492
+ 17 13
+ 150 17
= 1 30495
spec 20194 1 20195
spec 23970 5 30497
refl 26
law 30499
subst 30496 26 30494 30498 30500
= 30467 128
refl 20
law 30503
subst 30502 8 13 13493 30504
subst 30468 30494 26 30501 30505
subst 30470 20 26 30506 30486
gen 30507
gen 30508
gen 30509
mp 30 30493 30510
intro 30511
+ 18 208
+ 17 29009
= 30513 30514
imp 21 30515
all 30516
+ 8 0
+ 5 4961
= 30518 30519
ind 21
+ 18 0
= 30522 1
= 18 25
= 1 12573
refl 4961
law 30526
subst 30525 4961 1 14675 30527
subst 30524 1 4961 30528 8064
add0 8
law 30530
subst 30523 8 30519 30529 30531
mp 30520 30521 30532
+ 2654 6
= 30534 1
s 19
s 30469
= 30537 1
s 20
s 30467
= 30540 1
+ 17 9
+ 127 29022
= 30543 128
refl 30542
law 30545
subst 30544 9 29009 29030 30546
= 1 30543
addS 17 8
law 30549
subst 30548 30542 30539 30550 30546
subst 30541 30542 30514 30547 30551
= 30537 208
refl 30536
law 30554
subst 30553 19 20 4319 30555
subst 30538 30539 30514 30552 30556
addS 18 1
law 30558
subst 30535 30536 30514 30557 30559
intro 30560
gen 30561
mp 30517 30533 30562
gen 30563
gen 30564
mp 24 30512 30565
intro 30566
= 29009 26422
imp 14 30568
all 30569
= 4961 2
ind 14
= 1 13531
refl 2
law 30574
subst 30573 2 1 11565 30575
subst 29967 1 2 30576 14675
mp 30571 30572 30577
s 13
= 1 26425
spec 11 1 4319
spec 10 5 30581
subst 30580 26422 30579 30582 26470
= 29022 208
refl 9
law 30585
subst 30584 8 13 4319 30586
subst 29023 30579 26422 30583 30587
subst 29252 9 26422 30588 29027
intro 30589
gen 30590
mp 30570 30578 30591
gen 30592
mp 16 30567 30593
intro 30594
+ 6 208
s 29009
= 30596 30597
imp 10 30598
all 30599
+ 208 0
= 30601 14671
ind 10
+ 6 0
= 30604 1
subst 29196 1 4961 30528 29215
add0 208
law 30607
subst 30605 208 14671 30606 30608
mp 30602 30603 30609
+ 183 6
= 30611 1
s 7
s 26428
= 30614 1
s 9
s 29022
= 30617 208
refl 30616
law 30619
subst 30618 9 29009 29030 30620
= 30614 208
refl 30613
law 30623
subst 30622 7 9 4319 30624
subst 30615 30616 30597 30621 30625
addS 6 1
law 30627
subst 30612 30613 30597 30626 30628
intro 30629
gen 30630
mp 30600 30610 30631
gen 30632
mp 12 30595 30633
intro 30634
+ 0 208
= 30636 208
imp 3 30637
all 30638
+ 0 0
= 30640 0
ind 3
mp 30641 30642 8060
+ 0 6
= 30644 1
s 2
s 13531
= 30647 208
refl 30646
law 30649
subst 30648 2 1 4319 30650
addS 0 1
law 30652
subst 30645 30646 208 30651 30653
intro 30654
gen 30655
mp 30639 30643 30656
mp 4 30635 30657"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 8
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 8
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 12
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 5
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 6
theorem result18 : part18.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part18.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 4 result12
    (link Peanis.Theory.pa target part12.rest 8 result13
    (link Peanis.Theory.pa target part13.rest 8 result14
    (link Peanis.Theory.pa target part14.rest 6 result15
    (link Peanis.Theory.pa target part15.rest 12 result16
    (link Peanis.Theory.pa target part16.rest 5 result17
    (link Peanis.Theory.pa target part17.rest 6 result18 bodyOk)))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = ((n0 * n2) + n1)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ ((n0 * n2) + n1)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ ((n0 * n2) + n1)) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n3) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n3 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n0 * n2)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n0 * n2)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n0 * n2)) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n5 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n5) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((n5 = 0) → False) → (((∀ n8 : Nat, (((n0 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n6)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = ((n0 * n2) + n1))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ ((n0 * n2) + n1)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ ((n0 * n2) + n1)) * n8))) + n3)))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)))))))) ∧ ((n8 * n7) = n3))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n3 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n0 * n2))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n0 * n2)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n0 * n2)) * n8))) + n5)))))))) → ((∃ n7 : Nat, (((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n5 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n5))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → (((n5 = 0) → False) → ((∃ n8 : Nat, ((n0 * n8) = n7)) → False))))))) → (n4 = n6)))))))))))))) :=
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
