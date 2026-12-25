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
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
* 1 5
s 26
= 4 27
imp 28 7
all 29
imp 30 7
* 3 27
+ 32 1
= 12 33
imp 34 7
all 35
imp 36 7
imp 37 7
imp 31 38
imp 39 7
s 12
+ 41 3
v n9
v n10
* 43 44
= 42 45
imp 46 7
all 47
imp 48 7
s 5
+ 50 3
v n3
* 41 52
s 53
= 51 54
imp 55 7
all 56
imp 57 7
v n4
* 3 54
+ 60 5
= 59 61
imp 62 7
all 63
imp 64 7
imp 65 7
imp 58 66
imp 67 7
* 41 5
s 69
+ 70 3
s 41
* 72 52
s 73
= 71 74
imp 75 7
all 76
imp 77 7
* 3 74
+ 79 69
= 59 80
imp 81 7
all 82
imp 83 7
imp 84 7
imp 78 85
imp 86 7
imp 68 87
imp 49 88
all 89
all 90
v n6
s 92
+ 93 3
v n7
v n8
* 95 96
s 97
* 98 5
s 99
= 94 100
imp 101 7
all 102
imp 103 7
* 3 100
+ 105 92
= 12 106
imp 107 7
all 108
imp 109 7
imp 110 7
imp 104 111
imp 112 7
imp 113 7
imp 91 114
imp 115 7
imp 116 7
imp 40 117
imp 118 7
imp 119 7
all 120
imp 121 7
imp 122 7
all 123
imp 124 7
v n5
= 4 126
imp 127 7
all 128
imp 129 7
= 11 92
imp 131 7
all 132
imp 133 7
= 3 126
imp 18 135
imp 134 136
all 137
imp 138 7
imp 130 139
imp 140 7
+ 92 3
= 142 1
imp 143 7
all 144
imp 145 7
= 52 0
imp 146 147
= 59 0
imp 149 147
= 42 43
imp 151 7
all 152
imp 153 7
v n11
* 5 155
s 156
+ 157 3
= 158 74
imp 159 7
all 160
imp 161 7
+ 79 156
= 59 163
imp 164 7
all 165
imp 166 7
imp 167 7
imp 162 168
imp 169 7
imp 68 170
imp 154 171
all 172
all 173
s 52
+ 175 3
s 95
* 177 5
s 178
= 176 179
imp 180 7
all 181
imp 182 7
* 3 179
+ 184 52
= 12 185
imp 186 7
all 187
imp 188 7
imp 189 7
imp 183 190
imp 191 7
imp 192 7
imp 174 193
imp 194 7
imp 195 7
imp 40 196
imp 197 7
imp 198 7
all 199
imp 200 7
imp 201 7
all 202
imp 203 7
* 3 5
= 205 126
imp 206 7
imp 204 207
imp 208 7
imp 209 7
all 210
imp 211 7
= 4 92
imp 213 7
all 214
imp 215 7
imp 149 7
* 92 3
= 218 5
imp 219 7
all 220
imp 221 7
imp 222 7
imp 217 223
imp 216 224
imp 225 7
imp 212 226
imp 227 7
imp 228 7
imp 150 229
imp 230 7
imp 231 7
imp 148 232
imp 233 7
imp 234 7
all 235
imp 236 7
imp 141 237
imp 141 7
= 12 0
imp 239 240
imp 241 7
imp 238 242
imp 243 7
= 42 44
imp 245 7
all 246
imp 247 7
imp 248 88
all 249
all 250
s 59
+ 252 3
s 96
* 254 5
s 255
= 253 256
imp 257 7
all 258
imp 259 7
* 3 256
+ 261 59
= 12 262
imp 263 7
all 264
imp 265 7
imp 266 7
imp 260 267
imp 268 7
imp 269 7
imp 251 270
imp 271 7
imp 272 7
imp 40 273
imp 274 7
imp 275 7
all 276
imp 277 7
imp 278 7
all 279
imp 280 7
= 5 0
imp 146 282
imp 240 282
= 42 95
imp 285 7
all 286
imp 287 7
imp 288 171
all 289
all 290
s 126
* 292 5
s 293
= 176 294
imp 295 7
all 296
imp 297 7
* 3 294
+ 299 52
= 12 300
imp 301 7
all 302
imp 303 7
imp 304 7
imp 298 305
imp 306 7
imp 307 7
imp 291 308
imp 309 7
imp 310 7
imp 40 311
imp 312 7
imp 313 7
all 314
imp 315 7
imp 316 7
all 317
imp 318 7
= 205 52
imp 320 7
imp 319 321
imp 322 7
imp 323 7
all 324
imp 325 7
imp 240 7
imp 327 223
imp 216 328
imp 329 7
imp 326 330
imp 331 7
imp 332 7
imp 284 333
imp 334 7
imp 335 7
imp 283 336
imp 337 7
imp 338 7
all 339
imp 340 7
imp 141 341
= 3 0
imp 239 343
imp 344 7
imp 342 345
imp 346 7
+ 3 126
= 12 348
imp 347 349
imp 281 350
imp 244 351
imp 125 352
all 353
all 354
all 355
all 356
imp 25 357
all 358
all 359"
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
imp 875 332
all 3240
all 3241
imp 332 3242
all 3243
imp 770 1265
all 3245
all 3246
imp 3247 864
imp 3248 89
imp 3249 89
imp 262 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
= 150 0
imp 1507 3259
* 1 142
= 3261 0
imp 3262 3259
+ 810 606
= 184 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 1527
all 3269
all 3270
+ 606 282
s 3272
* 3273 5
s 3274
= 752 3275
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
imp 262 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
= 1058 283
imp 3301 89
imp 3300 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3262 89
imp 3308 1559
imp 1552 3309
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
imp 1570 3320
imp 1553 3321
imp 1552 3322
all 3323
all 3324
all 3325
all 3326
all 3327
all 3328
+ 650 1
= 3330 1185
imp 3331 89
all 3332
imp 3333 89
+ 1190 282
= 17 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3334 3340
imp 3341 89
imp 3342 89
imp 1354 3343
imp 3344 89
imp 3345 89
imp 262 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
= 884 0
imp 3355 1233
* 142 599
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
imp 2554 1415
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
imp 1854 3404
imp 1480 3405
all 3406
all 3407
all 3408
= 184 51
imp 3410 89
all 3411
imp 3412 89
imp 3413 302
all 3414
all 3415
* 246 5
s 3417
= 752 3418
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
imp 262 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
all 3443
= 2336 0
imp 3445 1233
= 64 2657
imp 3447 89
imp 1378 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3445 89
imp 3454 1288
imp 1248 3455
imp 3456 89
imp 3453 3457
imp 3458 89
imp 3459 89
imp 3446 3460
imp 3461 89
imp 3462 89
imp 1349 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
+ 1 51
= 5 3469
imp 1657 3470
imp 3468 3471
all 3472
all 3473
imp 207 3474
imp 2002 3475
all 3476
all 3477
s 810
* 1249 3479
= 184 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 1752
all 3485
all 3486
* 777 1296
s 3488
* 3489 5
s 3490
= 752 3491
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
imp 262 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 2560 1509
imp 2867 2579
all 3518
all 3519
imp 3520 2887
imp 3521 89
imp 3522 89
imp 262 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 1848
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
imp 2835 1350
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
= 648 0
imp 3564 1415
= 64 650
imp 3566 89
imp 1586 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3564 89
imp 3573 1598
imp 1552 3574
imp 3575 89
imp 3572 3576
imp 3577 89
imp 3578 89
imp 3565 3579
imp 3580 89
imp 3581 89
imp 1571 3582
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
imp 2009 3600
all 3601
all 3602
= 247 5
imp 3604 89
all 3605
imp 3606 89
= 1 5
imp 1664 3608
imp 371 3609
all 3610
imp 3611 89
imp 3607 3612
imp 3613 89
* 810 777
= 184 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 1752
all 3620
all 3621
* 606 599
s 3623
* 3624 5
s 3625
= 752 3626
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
imp 262 3643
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
imp 1507 1233
imp 1180 1527
all 3658
all 3659
imp 3660 1367
imp 3661 89
imp 3662 89
imp 262 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 1848
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 2929
imp 3677 89
imp 3678 89
imp 1881 3679
imp 3680 89
imp 3681 89
imp 3657 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 2905 3687
imp 2942 1415
imp 3689 89
imp 3688 3690
imp 3691 89
imp 3692 89
imp 2053 3693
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
= 184 1511
imp 3707 89
all 3708
imp 3709 89
imp 3710 1752
all 3711
all 3712
* 3479 5
s 3714
= 752 3715
imp 3716 89
all 3717
imp 3718 89
* 1 3715
+ 3720 127
= 17 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3719 3726
imp 3727 89
imp 3728 89
imp 3713 3729
imp 3730 89
imp 3731 89
imp 262 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 3226
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
* 1249 1511
= 184 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 1752
all 3751
all 3752
* 777 810
s 3754
* 3755 5
s 3756
= 752 3757
imp 3758 89
all 3759
imp 3760 89
* 1 3757
+ 3762 127
= 17 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3761 3768
imp 3769 89
imp 3770 89
imp 3753 3771
imp 3772 89
imp 3773 89
imp 262 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 3553
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
* 1511 2563
= 184 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 1752
all 3793
all 3794
* 810 1249
s 3796
* 3797 5
s 3798
= 752 3799
imp 3800 89
all 3801
imp 3802 89
* 1 3799
+ 3804 127
= 17 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3803 3810
imp 3811 89
imp 3812 89
imp 3795 3813
imp 3814 89
imp 3815 89
imp 262 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
+ 777 1
= 3825 51
imp 3826 89
all 3827
imp 3828 89
imp 3829 2554
imp 1415 2554
v n13
* 5 3832
s 3833
+ 3834 1
= 3835 288
imp 3836 89
all 3837
imp 3838 89
+ 293 3833
= 142 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3839 3845
imp 3846 89
imp 281 3847
imp 3710 3848
all 3849
all 3850
imp 3851 3729
imp 3852 89
imp 3853 89
imp 262 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 1848
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
= 247 777
imp 3868 89
all 3869
imp 3870 89
* 777 1
= 3872 5
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 1854 3877
imp 3871 3878
imp 3879 89
imp 3867 3880
imp 3881 89
imp 3882 89
imp 3831 3883
imp 3884 89
imp 3885 89
imp 3830 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 2553 3891
imp 2553 89
imp 3893 1509
imp 3894 89
imp 3892 3895
imp 3896 89
imp 3897 89
imp 3824 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
= 184 2563
imp 3904 89
all 3905
imp 3906 89
imp 3907 1752
all 3908
all 3909
* 2953 5
s 3911
= 752 3912
imp 3913 89
all 3914
imp 3915 89
* 1 3912
+ 3917 127
= 17 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3916 3923
imp 3924 89
imp 3925 89
imp 3910 3926
imp 3927 89
imp 3928 89
imp 262 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3829 1233
imp 1180 3848
all 3939
all 3940
imp 3941 1367
imp 3942 89
imp 3943 89
imp 262 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 1848
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 3880
imp 3958 89
imp 3959 89
imp 1881 3960
imp 3961 89
imp 3962 89
imp 3938 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 2553 3968
imp 3893 1415
imp 3970 89
imp 3969 3971
imp 3972 89
imp 3973 89
imp 3937 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
+ 1 599
= 127 3980
imp 3979 3981
imp 3903 3982
* 2563 3832
= 184 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 1752
all 3989
all 3990
s 3746
* 3992 5
s 3993
= 752 3994
imp 3995 89
all 3996
imp 3997 89
* 1 3994
+ 3999 127
= 17 4000
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
imp 3998 4005
imp 4006 89
imp 4007 89
imp 3991 4008
imp 4009 89
imp 4010 89
imp 262 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
= 59 810
imp 4020 89
all 4021
imp 4022 89
= 1 777
imp 1664 4024
imp 4023 4025
all 4026
imp 4027 89
imp 3871 4028
imp 4029 89
+ 810 1
= 4031 51
imp 4032 89
all 4033
imp 4034 89
imp 4035 1350
v n14
* 5 4037
s 4038
+ 4039 1
= 4040 288
imp 4041 89
all 4042
imp 4043 89
+ 293 4038
= 142 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
imp 281 4052
imp 1292 4053
all 4054
all 4055
imp 4056 1312
imp 4057 89
imp 4058 89
imp 262 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 1848
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
= 247 810
imp 4073 89
all 4074
imp 4075 89
* 810 1
= 4077 5
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 1854 4082
imp 4076 4083
imp 4084 89
imp 4072 4085
imp 4086 89
imp 4087 89
imp 1846 4088
imp 4089 89
imp 4090 89
imp 4036 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4030 4096
imp 4030 89
imp 4098 1233
imp 4099 89
imp 4097 4100
imp 4101 89
imp 4102 89
imp 4019 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
= 184 3832
imp 4109 89
all 4110
imp 4111 89
imp 4112 1752
all 4113
all 4114
s 1511
* 4116 5
s 4117
= 752 4118
imp 4119 89
all 4120
imp 4121 89
* 1 4118
+ 4123 127
= 17 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 4122 4129
imp 4130 89
imp 4131 89
imp 4115 4132
imp 4133 89
imp 4134 89
imp 262 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4035 1233
imp 1180 4053
all 4145
all 4146
imp 4147 1367
imp 4148 89
imp 4149 89
imp 262 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 1848
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 4085
imp 4164 89
imp 4165 89
imp 1881 4166
imp 4167 89
imp 4168 89
imp 4144 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4030 4174
imp 4098 1415
imp 4176 89
imp 4175 4177
imp 4178 89
imp 4179 89
imp 4143 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
+ 1 606
= 5 4186
imp 4185 4187
imp 4108 4188
all 4189
* 3832 777
= 184 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 1752
all 4196
all 4197
* 1511 599
s 4199
* 4200 5
s 4201
= 752 4202
imp 4203 89
all 4204
imp 4205 89
* 1 4202
+ 4207 127
= 17 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4206 4213
imp 4214 89
imp 4215 89
imp 4198 4216
imp 4217 89
imp 4218 89
imp 262 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
= 59 1249
imp 4228 89
all 4229
imp 4230 89
= 1 810
imp 1664 4232
imp 4231 4233
all 4234
imp 4235 89
imp 4076 4236
imp 4237 89
+ 1249 1
= 4239 51
imp 4240 89
all 4241
imp 4242 89
imp 4243 1350
v n15
* 5 4245
s 4246
+ 4247 1
= 4248 288
imp 4249 89
all 4250
imp 4251 89
+ 293 4246
= 142 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 4252 4258
imp 4259 89
imp 281 4260
imp 1292 4261
all 4262
all 4263
imp 4264 1312
imp 4265 89
imp 4266 89
imp 262 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 1848
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
= 247 1249
imp 4281 89
all 4282
imp 4283 89
* 1249 1
= 4285 5
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 1854 4290
imp 4284 4291
imp 4292 89
imp 4280 4293
imp 4294 89
imp 4295 89
imp 1846 4296
imp 4297 89
imp 4298 89
imp 4244 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4238 4304
imp 4238 89
imp 4306 1233
imp 4307 89
imp 4305 4308
imp 4309 89
imp 4310 89
imp 4227 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4243 1233
imp 1180 4261
all 4318
all 4319
imp 4320 1367
imp 4321 89
imp 4322 89
imp 262 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 1848
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 4293
imp 4337 89
imp 4338 89
imp 1881 4339
imp 4340 89
imp 4341 89
imp 4317 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4238 4347
imp 4306 1415
imp 4349 89
imp 4348 4350
imp 4351 89
imp 4352 89
imp 2053 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 3699
imp 4316 4359
all 4360
all 4361
hyp
spec 3705 142 4363
mp 2905 4364 4363
spec 4362 282 4365
spec 4190 17 4366
spec 3983 1 4367
= 184 3796
imp 4369 89
all 4370
imp 4371 89
imp 4372 1752
all 4373
all 4374
+ 876 1
* 606 777
s 4377
* 4378 5
s 4379
= 4376 4380
imp 4381 89
all 4382
imp 4383 89
* 1 4380
+ 4385 599
= 17 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 4384 4391
imp 4392 89
imp 4393 89
imp 4375 4394
imp 4395 89
imp 4396 89
imp 262 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 1541 1588
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 1601
imp 4411 89
imp 4412 89
imp 1510 4413
imp 4414 89
imp 4415 89
imp 1508 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 2905 4421
imp 4422 3007
imp 4423 89
imp 4424 89
imp 4405 4425
imp 4426 89
spec 3785 127 4363
mp 4405 4363 4363
mp 4424 4429 4363
intro 4430
mp 4427 4428 4431
intro 4432
mp 3787 4368 4433
= 649 2873
imp 4435 89
all 4436
imp 4437 89
+ 2878 142
= 17 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 4438 4444
imp 4445 89
imp 4446 89
imp 2870 4447
imp 4448 89
imp 4449 89
imp 262 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 1586 1418
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 1234 1598
imp 1552 4464
imp 4465 89
imp 4463 4466
imp 4467 89
imp 4468 89
imp 1417 4469
imp 4470 89
imp 4471 89
imp 1571 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 2905 4477
imp 4478 3590
imp 4479 89
imp 4480 89
imp 4458 4481
imp 4482 89
spec 3743 5 4363
mp 4458 4363 4363
mp 4480 4485 4363
intro 4486
mp 4483 4484 4487
intro 4488
mp 3745 4434 4489
intro 4490
intro 4491
intro 4492
intro 4493
gen 4494
gen 4495
gen 4496
gen 4497
intro 4498
gen 4499
gen 4500
intro 4501
* 810 2871
= 184 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 1752
all 4508
all 4509
* 606 876
s 4511
* 4512 5
s 4513
= 752 4514
imp 4515 89
all 4516
imp 4517 89
* 1 4514
+ 4519 127
= 17 4520
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 4518 4525
imp 4526 89
imp 4527 89
imp 4510 4528
imp 4529 89
imp 4530 89
imp 262 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 3010
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
= 184 2871
imp 4545 89
all 4546
imp 4547 89
imp 4548 1752
all 4549
all 4550
s 876
* 4552 5
s 4553
= 752 4554
imp 4555 89
all 4556
imp 4557 89
* 1 4554
+ 4559 127
= 17 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 4558 4565
imp 4566 89
imp 4567 89
imp 4551 4568
imp 4569 89
imp 4570 89
imp 262 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 3693
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
+ 1 183
= 5 4585
imp 4584 4586
imp 4544 4587
all 4588
all 4589
imp 3703 4590
all 4591
* 777 0
= 184 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 1752
all 4598
all 4599
* 599 0
s 4601
* 4602 5
s 4603
= 752 4604
imp 4605 89
all 4606
imp 4607 89
* 1 4604
+ 4609 127
= 17 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4608 4615
imp 4616 89
imp 4617 89
imp 4600 4618
imp 4619 89
imp 4620 89
imp 262 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 1875
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 1766 1903
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
+ 1 0
= 5 4640
imp 4639 4641
imp 4634 4642
all 4643
all 4644
ind 3703
+ 5 0
= 1 4647
add0 1
law 4649
refl 4640
law 4651
subst 4648 4640 1 4650 4652
imp 1766 1875
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 1766 2947
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 1766 3693
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 2351
imp 4663 4669
imp 1766 3166
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 1766 3226
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 119
imp 4675 4681
all 4682
imp 4639 119
imp 4658 4684
all 4685
all 4686
spec 1913 0 4363
spec 4687 17 4688
spec 4683 5 4689
spec 4670 1 4690
imp 1939 2947
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
* 17 0
mul0 17
law 4698
subst 4696 4697 0 4699 4363
mp 4658 4691 4700
mp 4639 4701 4363
subst 2351 1 4640 4653 4702
intro 4703
intro 4704
gen 4705
gen 4706
mp 4645 4646 4707
imp 3231 89
all 4709
* 1511 1249
= 184 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 1752
all 4716
all 4717
s 3615
* 4719 5
s 4720
= 752 4721
imp 4722 89
all 4723
imp 4724 89
* 1 4721
+ 4726 127
= 17 4727
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4725 4732
imp 4733 89
imp 4734 89
imp 4718 4735
imp 4736 89
imp 4737 89
imp 262 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 2076
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
spec 2085 436 4363
spec 4754 127 4755
+ 5 386
= 17 4757
imp 2898 3974
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 3740 2076
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
spec 2085 127 4363
spec 4773 142 4774
+ 17 648
= 127 4776
imp 3829 1415
= 876 0
imp 4779 1415
imp 1011 3848
all 4781
all 4782
imp 4783 1046
imp 4784 89
imp 4785 89
imp 262 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
= 64 1296
imp 4795 89
imp 4794 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4779 89
imp 4802 3877
imp 3871 4803
imp 4804 89
imp 4801 4805
imp 4806 89
imp 4807 89
imp 4780 4808
imp 4809 89
imp 4810 89
imp 4778 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 2553 4816
imp 3893 206
imp 4818 89
imp 4817 4819
imp 4820 89
imp 4821 89
all 4822
= 1296 0
imp 4824 1415
= 64 2871
imp 4826 89
imp 1057 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4824 89
imp 4833 1482
imp 1480 4834
imp 4835 89
imp 4832 4836
imp 4837 89
imp 4838 89
imp 4825 4839
imp 4840 89
imp 4841 89
imp 1467 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 2009 4847
imp 4848 2032
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
spec 2038 648 4363
spec 4853 282 4854
+ 127 650
= 142 4856
= 282 1
+ 25 51
+ 13 51
+ 142 876
= 4860 4861
+ 5 282
imp 3740 4103
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
* 2563 1511
= 184 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 1752
all 4874
all 4875
s 3105
* 4877 5
s 4878
= 752 4879
imp 4880 89
all 4881
imp 4882 89
* 1 4879
+ 4884 127
= 17 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4883 4890
imp 4891 89
imp 4892 89
imp 4876 4893
imp 4894 89
imp 4895 89
imp 262 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4035 1509
imp 2867 4053
all 4906
all 4907
imp 4908 2887
imp 4909 89
imp 4910 89
imp 262 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 1848
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 4085
imp 4925 89
imp 4926 89
imp 2907 4927
imp 4928 89
imp 4929 89
imp 4905 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4030 4935
imp 4098 1350
imp 4937 89
imp 4936 4938
imp 4939 89
imp 4940 89
imp 4904 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
* 3832 2563
= 184 4947
imp 4948 89
all 4949
imp 4950 89
imp 4951 1752
all 4952
all 4953
s 4711
* 4955 5
s 4956
= 752 4957
imp 4958 89
all 4959
imp 4960 89
* 1 4957
+ 4962 127
= 17 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4961 4968
imp 4969 89
imp 4970 89
imp 4954 4971
imp 4972 89
imp 4973 89
imp 262 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4243 2554
imp 3710 4261
all 4984
all 4985
imp 4986 3729
imp 4987 89
imp 4988 89
imp 262 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 1848
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 4293
imp 5003 89
imp 5004 89
imp 3831 5005
imp 5006 89
imp 5007 89
imp 4983 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 4238 5013
imp 4306 1509
imp 5015 89
imp 5014 5016
imp 5017 89
imp 5018 89
imp 4982 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 3937 4353
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 3981
imp 5024 5030
* 4037 3832
= 184 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 1752
all 5037
all 5038
s 4869
* 5040 5
s 5041
= 752 5042
imp 5043 89
all 5044
imp 5045 89
* 1 5042
+ 5047 127
= 17 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5046 5053
imp 5054 89
imp 5055 89
imp 5039 5056
imp 5057 89
imp 5058 89
imp 262 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
= 59 1511
imp 5068 89
all 5069
imp 5070 89
= 1 1249
imp 1664 5072
imp 5071 5073
all 5074
imp 5075 89
imp 4284 5076
imp 5077 89
+ 1511 1
= 5079 51
imp 5080 89
all 5081
imp 5082 89
imp 5083 1350
v n16
* 5 5085
s 5086
+ 5087 1
= 5088 288
imp 5089 89
all 5090
imp 5091 89
+ 293 5086
= 142 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5092 5098
imp 5099 89
imp 281 5100
imp 1292 5101
all 5102
all 5103
imp 5104 1312
imp 5105 89
imp 5106 89
imp 262 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 1848
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
= 247 1511
imp 5121 89
all 5122
imp 5123 89
* 1511 1
= 5125 5
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 1854 5130
imp 5124 5131
imp 5132 89
imp 5120 5133
imp 5134 89
imp 5135 89
imp 1846 5136
imp 5137 89
imp 5138 89
imp 5084 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5078 5144
imp 5078 89
imp 5146 1233
imp 5147 89
imp 5145 5148
imp 5149 89
imp 5150 89
imp 5067 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5083 1233
imp 1180 5101
all 5158
all 5159
imp 5160 1367
imp 5161 89
imp 5162 89
imp 262 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 1848
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 5133
imp 5177 89
imp 5178 89
imp 1881 5179
imp 5180 89
imp 5181 89
imp 5157 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5078 5187
imp 5146 1415
imp 5189 89
imp 5188 5190
imp 5191 89
imp 5192 89
imp 4143 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 4187
imp 5156 5199
all 5200
spec 5201 17 4363
spec 5031 5 5202
mp 4946 5203 4363
mp 4868 5204 4363
refl 17
law 5206
subst 1665 17 4863 5205 5207
+ 17 599
+ 5209 5
+ 5210 51
+ 1 876
= 5211 5212
= 184 4116
imp 5214 89
all 5215
imp 5216 89
imp 5217 1752
all 5218
all 5219
s 3479
* 5221 5
s 5222
= 752 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 127
= 17 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
imp 5236 89
imp 5220 5237
imp 5238 89
imp 5239 89
imp 262 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 4035 2554
imp 3710 4053
all 5250
all 5251
imp 5252 3729
imp 5253 89
imp 5254 89
imp 262 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 1848
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 4085
imp 5269 89
imp 5270 89
imp 3831 5271
imp 5272 89
imp 5273 89
imp 5249 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 4030 5279
imp 4098 1509
imp 5281 89
imp 5280 5282
imp 5283 89
imp 5284 89
imp 5248 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 4243 1509
imp 2867 4261
all 5292
all 5293
imp 5294 2887
imp 5295 89
imp 5296 89
imp 262 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 1848
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 4293
imp 5311 89
imp 5312 89
imp 2907 5313
imp 5314 89
imp 5315 89
imp 5291 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 4238 5321
imp 4306 1350
imp 5323 89
imp 5322 5324
imp 5325 89
imp 5326 89
imp 3937 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
s 2563
= 184 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 1752
all 5338
all 5339
s 2953
* 5341 5
s 5342
= 752 5343
imp 5344 89
all 5345
imp 5346 89
* 1 5343
+ 5348 127
= 17 5349
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 5347 5354
imp 5355 89
imp 5356 89
imp 5340 5357
imp 5358 89
imp 5359 89
imp 262 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
= 599 0
imp 4243 5369
imp 1415 5369
imp 3907 4261
all 5372
all 5373
imp 5374 3926
imp 5375 89
imp 5376 89
imp 262 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 1848
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 4293
imp 5391 89
imp 5392 89
imp 5371 5393
imp 5394 89
imp 5395 89
imp 5370 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 4238 5401
imp 4306 2554
imp 5403 89
imp 5402 5404
imp 5405 89
imp 5406 89
imp 5368 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 4035 1415
imp 1011 4053
all 5414
all 5415
imp 5416 1046
imp 5417 89
imp 5418 89
imp 262 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 4827
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 4833 4082
imp 4076 5433
imp 5434 89
imp 5432 5435
imp 5436 89
imp 5437 89
imp 4825 5438
imp 5439 89
imp 5440 89
imp 5413 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 4030 5446
imp 4098 206
imp 5448 89
imp 5447 5449
imp 5450 89
= 142 25
imp 5451 5452
imp 5412 5453
imp 5332 5454
imp 5083 2554
imp 3710 5101
all 5457
all 5458
imp 5459 3729
imp 5460 89
imp 5461 89
imp 262 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 1848
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 5133
imp 5476 89
imp 5477 89
imp 3831 5478
imp 5479 89
imp 5480 89
imp 5456 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5078 5486
imp 5146 1509
imp 5488 89
imp 5487 5489
imp 5490 89
imp 5491 89
imp 4143 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
s 3832
= 184 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 1752
all 5503
all 5504
s 4116
* 5506 5
s 5507
= 752 5508
imp 5509 89
all 5510
imp 5511 89
* 1 5508
+ 5513 127
= 17 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5512 5519
imp 5520 89
imp 5521 89
imp 5505 5522
imp 5523 89
imp 5524 89
imp 262 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5533 5151
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 4243 1415
= 2871 0
imp 5540 1415
imp 1011 4261
all 5542
all 5543
imp 5544 1046
imp 5545 89
imp 5546 89
imp 262 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
= 64 3479
imp 5556 89
imp 5555 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5540 89
imp 5563 4290
imp 4284 5564
imp 5565 89
imp 5562 5566
imp 5567 89
imp 5568 89
imp 5541 5569
imp 5570 89
imp 5571 89
imp 5539 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 4238 5577
imp 4306 206
imp 5579 89
imp 5578 5580
imp 5581 89
= 5 128
imp 5582 5583
imp 5538 5584
imp 5497 5585
all 5586
= 184 4037
imp 5588 89
all 5589
imp 5590 89
imp 5591 1752
all 5592
all 5593
* 5333 5
s 5595
= 752 5596
imp 5597 89
all 5598
imp 5599 89
* 1 5596
+ 5601 127
= 17 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5600 5607
imp 5608 89
imp 5609 89
imp 5594 5610
imp 5611 89
imp 5612 89
imp 262 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
= 59 2563
imp 5622 89
all 5623
imp 5624 89
= 1 1511
imp 1664 5626
imp 5625 5627
all 5628
imp 5629 89
imp 5124 5630
imp 5631 89
+ 2563 1
= 5633 51
imp 5634 89
all 5635
imp 5636 89
imp 5637 1509
v n17
* 5 5639
s 5640
+ 5641 1
= 5642 288
imp 5643 89
all 5644
imp 5645 89
+ 293 5640
= 142 5647
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 5646 5652
imp 5653 89
imp 281 5654
imp 2867 5655
all 5656
all 5657
imp 5658 2887
imp 5659 89
imp 5660 89
imp 262 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 1848
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
= 247 2563
imp 5675 89
all 5676
imp 5677 89
* 2563 1
= 5679 5
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 1854 5684
imp 5678 5685
imp 5686 89
imp 5674 5687
imp 5688 89
imp 5689 89
imp 2907 5690
imp 5691 89
imp 5692 89
imp 5638 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5632 5698
imp 5632 89
imp 5700 1350
imp 5701 89
imp 5699 5702
imp 5703 89
imp 5704 89
imp 5621 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
s 4037
= 184 5711
imp 5712 89
all 5713
imp 5714 89
imp 5715 1752
all 5716
all 5717
s 5333
* 5719 5
s 5720
= 752 5721
imp 5722 89
all 5723
imp 5724 89
* 1 5721
+ 5726 127
= 17 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5725 5732
imp 5733 89
imp 5734 89
imp 5718 5735
imp 5736 89
imp 5737 89
imp 262 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5637 1350
imp 1292 5655
all 5748
all 5749
imp 5750 1312
imp 5751 89
imp 5752 89
imp 262 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 1848
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 5687
imp 5767 89
imp 5768 89
imp 1846 5769
imp 5770 89
imp 5771 89
imp 5747 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5632 5777
imp 5700 1233
imp 5779 89
imp 5778 5780
imp 5781 89
imp 5782 89
imp 5746 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 5083 1415
= 3479 0
imp 5790 1415
imp 1011 5101
all 5792
all 5793
imp 5794 1046
imp 5795 89
imp 5796 89
imp 262 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
= 64 2953
imp 5806 89
imp 5805 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5790 89
imp 5813 5130
imp 5124 5814
imp 5815 89
imp 5812 5816
imp 5817 89
imp 5818 89
imp 5791 5819
imp 5820 89
imp 5821 89
imp 5789 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5078 5827
imp 5146 206
imp 5829 89
imp 5828 5830
imp 5831 89
imp 5832 3045
imp 5788 5833
imp 5710 5834
all 5835
all 5836
= 184 4245
imp 5838 89
all 5839
imp 5840 89
imp 5841 1752
all 5842
all 5843
* 5498 5
s 5845
= 752 5846
imp 5847 89
all 5848
imp 5849 89
* 1 5846
+ 5851 127
= 17 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5850 5857
imp 5858 89
imp 5859 89
imp 5844 5860
imp 5861 89
imp 5862 89
imp 262 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 2947
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
s 4245
= 184 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 1752
all 5882
all 5883
s 5498
* 5885 5
s 5886
= 752 5887
imp 5888 89
all 5889
imp 5890 89
* 1 5887
+ 5892 127
= 17 5893
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
imp 5891 5898
imp 5899 89
imp 5900 89
imp 5884 5901
imp 5902 89
imp 5903 89
imp 262 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 3010
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
= 2953 0
imp 5918 1415
= 64 4116
imp 5920 89
imp 1279 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5918 89
imp 5927 1288
imp 1248 5928
imp 5929 89
imp 5926 5930
imp 5931 89
imp 5932 89
imp 5919 5933
imp 5934 89
imp 5935 89
imp 1640 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 1844 5941
imp 5942 3042
imp 5943 89
imp 5944 3045
imp 5917 5945
imp 5876 5946
all 5947
all 5948
all 5949
spec 3052 282 4363
spec 5950 599 5951
spec 5837 5 5952
spec 5587 127 5953
spec 5455 1 5954
mp 4868 5955 4363
mp 5290 5956 4363
mp 4821 5957 4363
refl 127
law 5959
subst 1838 127 8 5958 5960
= 5211 1
+ 1 4863
+ 51 5963
+ 8 650
+ 18 876
= 1 5966
= 5966 1
+ 51 282
+ 13 5969
+ 5 17
+ 51 599
+ 5971 5972
= 5973 1
+ 51 4863
+ 1 5975
+ 5 319
+ 51 8
= 5977 5978
spec 34 1 4363
spec 33 51 5980
spec 5979 4863 5981
+ 5 5969
+ 1 5983
+ 17 5972
+ 5 5985
= 5986 8
+ 17 319
+ 51 25
= 5988 5989
+ 127 8
+ 5 128
= 5991 5992
all 5993
spec 34 5 4363
spec 5994 51 5995
spec 5990 282 5996
refl 5984
law 5998
subst 5987 5983 5975 5997 5999
+ 5971 1
= 6001 31
spec 23 1 4363
spec 22 5 6003
spec 6002 5969 6004
subst 5974 5984 5976 6000 6005
subst 5974 5976 5964 5982 6006
+ 13 650
+ 5971 876
= 6009 6001
= 876 1
+ 282 51
= 1503 3980
spec 15 282 4363
spec 6013 51 6014
+ 599 51
= 1 6016
= 6016 1
+ 282 0
s 6019
+ 599 0
s 6021
= 6022 208
add0 282
law 6024
refl 6020
law 6026
subst 6023 6019 282 6025 6027
addS 282 0
law 6029
subst 6018 6020 650 6028 6030
refl 6012
law 6032
subst 6017 6012 650 6031 6033
subst 6011 6012 5969 6015 6034
refl 6008
law 6036
subst 6010 650 5969 6035 6037
= 5966 5212
= 25 42
spec 15 5 4363
spec 6040 1 6041
refl 5965
law 6043
subst 6039 8 13 6042 6044
subst 5968 6008 5970 6038 6045
subst 5968 5970 5964 6007 6046
subst 5967 5965 5964 6047 6044
+ 5963 51
+ 5 5209
+ 6050 51
= 6051 1
+ 4863 51
+ 1 6053
+ 5209 51
+ 5 6055
= 6056 8
= 6055 1
+ 5 6012
+ 17 6016
= 6060 25
refl 6059
law 6062
subst 6061 6012 5969 6015 6063
+ 5209 1
+ 17 1503
= 6065 6066
= 174 5991
all 6068
spec 23 5 4363
spec 6069 282 6070
spec 6067 51 6071
subst 6058 6059 5983 6064 6072
subst 6058 5983 5975 5997 6073
refl 6054
law 6075
subst 6057 6053 5975 6074 6076
+ 6050 1
+ 5 6065
= 6078 6079
spec 22 4863 6003
spec 6080 51 6081
subst 6052 6054 5976 6077 6082
subst 6052 5976 5964 5982 6083
= 5211 3469
+ 4863 1
= 5210 1
+ 1 282
+ 5 6088
spec 5994 1 5995
spec 32 282 6090
+ 5 1344
+ 599 5
+ 17 6093
= 6094 25
spec 6013 1 6014
refl 6092
law 6097
subst 6095 1344 6088 6096 6098
spec 6067 1 6071
subst 6087 6092 6089 6099 6100
subst 6087 6089 5963 6091 6101
+ 6086 51
refl 6103
law 6104
subst 6085 6086 5963 6102 6105
subst 5962 6049 5964 6084 6106
subst 5962 5964 5965 6048 6107
subst 5213 8 127 5961 6108
subst 4862 4863 17 5208 6109
* 2563 4116
= 184 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 1752
all 6116
all 6117
s 3480
* 6119 5
s 6120
= 752 6121
imp 6122 89
all 6123
imp 6124 89
* 1 6121
+ 6126 127
= 17 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 6125 6132
imp 6133 89
imp 6134 89
imp 6118 6135
imp 6136 89
imp 6137 89
imp 262 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 4035 5369
imp 3907 4053
all 6148
all 6149
imp 6150 3926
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
imp 6161 1848
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 4085
imp 6167 89
imp 6168 89
imp 5371 6169
imp 6170 89
imp 6171 89
imp 6147 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 4030 6177
imp 4098 2554
imp 6179 89
imp 6178 6180
imp 6181 89
imp 6182 89
imp 6146 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
* 3832 5333
= 184 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 1752
all 6194
all 6195
* 1511 2953
s 6197
* 6198 5
s 6199
= 752 6200
imp 6201 89
all 6202
imp 6203 89
* 1 6200
+ 6205 127
= 17 6206
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 6204 6211
imp 6212 89
imp 6213 89
imp 6196 6214
imp 6215 89
imp 6216 89
imp 262 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
= 606 0
imp 4243 6226
imp 1415 6226
imp 4112 4261
all 6229
all 6230
imp 6231 4132
imp 6232 89
imp 6233 89
imp 262 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 1848
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 4293
imp 6248 89
imp 6249 89
imp 6228 6250
imp 6251 89
imp 6252 89
imp 6227 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 4238 6258
imp 4306 5369
imp 6260 89
imp 6259 6261
imp 6262 89
imp 6263 89
imp 6225 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
+ 128 51
= 282 6270
imp 5451 6271
imp 5024 6272
imp 6269 6273
* 4037 5498
= 184 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 1752
all 6280
all 6281
s 6111
* 6283 5
s 6284
= 752 6285
imp 6286 89
all 6287
imp 6288 89
* 1 6285
+ 6290 127
= 17 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6289 6296
imp 6297 89
imp 6298 89
imp 6282 6299
imp 6300 89
imp 6301 89
imp 262 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
= 777 0
imp 5083 6311
imp 1415 6311
imp 5591 5101
all 6314
all 6315
imp 6316 5610
imp 6317 89
imp 6318 89
imp 262 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 1848
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 5133
imp 6333 89
imp 6334 89
imp 6313 6335
imp 6336 89
imp 6337 89
imp 6312 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 5078 6343
imp 5146 6226
imp 6345 89
imp 6344 6346
imp 6347 89
imp 6348 89
imp 6310 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
= 599 3593
imp 5582 6355
imp 5156 6356
imp 6354 6357
all 6358
* 4245 5711
= 184 6360
imp 6361 89
all 6362
imp 6363 89
imp 6364 1752
all 6365
all 6366
s 6189
* 6368 5
s 6369
= 752 6370
imp 6371 89
all 6372
imp 6373 89
* 1 6370
+ 6375 127
= 17 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6374 6381
imp 6382 89
imp 6383 89
imp 6367 6384
imp 6385 89
imp 6386 89
imp 262 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 5705
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
* 4245 4037
= 184 6401
imp 6402 89
all 6403
imp 6404 89
imp 6405 1752
all 6406
all 6407
s 4947
* 6409 5
s 6410
= 752 6411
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
imp 6408 6425
imp 6426 89
imp 6427 89
imp 262 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 5783
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 5832 3594
imp 6441 6442
imp 6400 6443
all 6444
all 6445
* 5085 3479
= 184 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 1752
all 6452
all 6453
* 4037 1296
s 6455
* 6456 5
s 6457
= 752 6458
imp 6459 89
all 6460
imp 6461 89
* 1 6458
+ 6463 127
= 17 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6462 6469
imp 6470 89
imp 6471 89
imp 6454 6472
imp 6473 89
imp 6474 89
imp 262 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
= 59 3832
imp 6484 89
all 6485
imp 6486 89
= 1 2563
imp 1664 6488
imp 6487 6489
all 6490
imp 6491 89
imp 5678 6492
imp 6493 89
+ 3832 1
= 6495 51
imp 6496 89
all 6497
imp 6498 89
imp 6499 1509
v n18
* 5 6501
s 6502
+ 6503 1
= 6504 288
imp 6505 89
all 6506
imp 6507 89
+ 293 6502
= 142 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6508 6514
imp 6515 89
imp 281 6516
imp 2867 6517
all 6518
all 6519
imp 6520 2887
imp 6521 89
imp 6522 89
imp 262 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 1848
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
= 247 3832
imp 6537 89
all 6538
imp 6539 89
* 3832 1
= 6541 5
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 1854 6546
imp 6540 6547
imp 6548 89
imp 6536 6549
imp 6550 89
imp 6551 89
imp 2907 6552
imp 6553 89
imp 6554 89
imp 6500 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6494 6560
imp 6494 89
imp 6562 1350
imp 6563 89
imp 6561 6564
imp 6565 89
imp 6566 89
imp 6483 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
* 5085 810
= 184 6573
imp 6574 89
all 6575
imp 6576 89
imp 6577 1752
all 6578
all 6579
* 4037 606
s 6581
* 6582 5
s 6583
= 752 6584
imp 6585 89
all 6586
imp 6587 89
* 1 6584
+ 6589 127
= 17 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
imp 6588 6595
imp 6596 89
imp 6597 89
imp 6580 6598
imp 6599 89
imp 6600 89
imp 262 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6499 1350
imp 1292 6517
all 6611
all 6612
imp 6613 1312
imp 6614 89
imp 6615 89
imp 262 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 1848
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
imp 6629 6549
imp 6630 89
imp 6631 89
imp 1846 6632
imp 6633 89
imp 6634 89
imp 6610 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6494 6640
imp 6562 1233
imp 6642 89
imp 6641 6643
imp 6644 89
imp 6645 89
imp 6609 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 5637 1415
imp 1011 5655
all 6653
all 6654
imp 6655 1046
imp 6656 89
imp 6657 89
imp 262 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 3567
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 3573 5684
imp 5678 6672
imp 6673 89
imp 6671 6674
imp 6675 89
imp 6676 89
imp 3565 6677
imp 6678 89
imp 6679 89
imp 6652 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 5632 6685
imp 5700 206
imp 6687 89
imp 6686 6688
imp 6689 89
imp 6690 3594
imp 6651 6691
imp 6572 6692
all 6693
all 6694
all 6695
imp 4030 6696
spec 3602 599 4363
spec 6697 282 6698
mp 2553 6699 4363
spec 6446 142 6700
spec 6359 17 6701
spec 6274 1 6702
mp 6188 6703 4363
mp 4946 6704 4363
mp 4821 6705 4363
subst 4858 4859 4856 6110 6706
mp 4857 4363 6707
intro 6708
gen 6709
mp 4823 4855 6710
intro 6711
dne 6712
mp 4777 4363 6713
intro 6714
gen 6715
mp 4765 4775 6716
intro 6717
dne 6718
mp 4758 4363 6719
intro 6720
gen 6721
mp 4710 4756 6722
intro 6723
dne 6724
intro 6725
intro 6726
gen 6727
gen 6728
intro 6729
gen 6730
mp 4592 4708 6731
intro 6732
gen 6733
mp 3706 4502 6734
intro 6735
= 282 208
imp 6737 89
all 6738
= 319 282
imp 6740 89
all 6741
imp 6742 89
spec 425 142 4363
= 319 246
imp 6745 89
all 6746
imp 6747 89
imp 3607 332
imp 6748 6749
imp 123 332
imp 328 6751
all 6752
spec 140 51 4363
spec 6753 246 6754
spec 6750 142 6755
spec 117 51 4363
mp 6748 6756 6757
mp 1248 4363 4363
intro 6759
intro 6760
mp 2904 4363 6761
intro 6762
dne 6763
mp 1248 6758 6764
mp 6743 6744 6765
+ 18 51
= 127 6767
+ 4869 606
= 184 6769
imp 6770 89
all 6771
imp 6772 89
imp 6773 1752
all 6774
all 6775
+ 3105 282
s 6777
* 6778 5
s 6779
= 752 6780
imp 6781 89
all 6782
imp 6783 89
* 1 6780
+ 6785 127
= 17 6786
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 6784 6791
imp 6792 89
imp 6793 89
imp 6776 6794
imp 6795 89
imp 6796 89
imp 262 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 4180
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
+ 4947 777
= 184 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 1752
all 6818
all 6819
+ 4711 599
s 6821
* 6822 5
s 6823
= 752 6824
imp 6825 89
all 6826
imp 6827 89
* 1 6824
+ 6829 127
= 17 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 6828 6835
imp 6836 89
imp 6837 89
imp 6820 6838
imp 6839 89
imp 6840 89
imp 262 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 2076
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
+ 2657 1
spec 2085 6858 4363
spec 6857 282 6859
+ 2654 51
= 142 6861
= 3488 0
imp 6863 1415
= 64 4503
imp 6865 89
imp 5427 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6863 89
imp 6872 4082
imp 4076 6873
imp 6874 89
imp 6871 6875
imp 6876 89
imp 6877 89
imp 6864 6878
imp 6879 89
imp 6880 89
imp 5413 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 4030 6886
imp 6887 5449
imp 6888 89
imp 6889 89
all 6890
= 4503 0
imp 6892 1415
= 64 3480
imp 6894 89
imp 1057 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6892 89
imp 6901 1482
imp 1480 6902
imp 6903 89
imp 6900 6904
imp 6905 89
imp 6906 89
imp 6893 6907
imp 6908 89
imp 6909 89
imp 1467 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 2009 6915
imp 6916 2032
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
* 599 650
spec 2038 6922 4363
spec 6921 599 6923
+ 142 127
+ 6925 51
= 282 6926
= 599 1
+ 282 142
+ 6929 51
= 13 6930
imp 4982 5407
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6849 4311
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
+ 5032 810
= 184 6942
imp 6943 89
all 6944
imp 6945 89
imp 6946 1752
all 6947
all 6948
s 6769
* 6950 5
s 6951
= 752 6952
imp 6953 89
all 6954
imp 6955 89
* 1 6952
+ 6957 127
= 17 6958
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 6956 6963
imp 6964 89
imp 6965 89
imp 6949 6966
imp 6967 89
imp 6968 89
imp 262 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 5083 1509
imp 2867 5101
all 6979
all 6980
imp 6981 2887
imp 6982 89
imp 6983 89
imp 262 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 1848
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 5133
imp 6998 89
imp 6999 89
imp 2907 7000
imp 7001 89
imp 7002 89
imp 6978 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 5078 7008
imp 5146 1350
imp 7010 89
imp 7009 7011
imp 7012 89
imp 7013 89
imp 6977 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 5067 5193
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 2351
imp 7019 7025
+ 6401 1249
= 184 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 1752
all 7032
all 7033
s 6813
* 7035 5
s 7036
= 752 7037
imp 7038 89
all 7039
imp 7040 89
* 1 7037
+ 7042 127
= 17 7043
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 7041 7048
imp 7049 89
imp 7050 89
imp 7034 7051
imp 7052 89
imp 7053 89
imp 262 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 5783
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 5637 1233
imp 1180 5655
all 7069
all 7070
imp 7071 1367
imp 7072 89
imp 7073 89
imp 262 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7082 1848
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7087 5687
imp 7088 89
imp 7089 89
imp 1881 7090
imp 7091 89
imp 7092 89
imp 7068 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 5632 7098
imp 5700 1415
imp 7100 89
imp 7099 7101
imp 7102 89
imp 7103 89
imp 6436 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 119
imp 7067 7110
all 7111
= 752 777
imp 7113 89
all 7114
imp 7115 89
= 7 810
imp 7117 89
all 7118
imp 7119 89
* 5085 4245
+ 7121 777
= 184 7122
imp 7123 89
all 7124
imp 7125 89
imp 7126 1752
all 7127
all 7128
+ 5032 599
s 7130
* 7131 5
s 7132
= 752 7133
imp 7134 89
all 7135
imp 7136 89
* 1 7133
+ 7138 127
= 17 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7137 7144
imp 7145 89
imp 7146 89
imp 7129 7147
imp 7148 89
imp 7149 89
imp 262 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 6646
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
= 184 7121
imp 7164 89
all 7165
imp 7166 89
imp 7167 1752
all 7168
all 7169
s 5032
* 7171 5
s 7172
= 752 7173
imp 7174 89
all 7175
imp 7176 89
* 1 7173
+ 7178 127
= 17 7179
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7177 7184
imp 7185 89
imp 7186 89
imp 7170 7187
imp 7188 89
imp 7189 89
imp 262 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 6499 1233
imp 1180 6517
all 7200
all 7201
imp 7202 1367
imp 7203 89
imp 7204 89
imp 262 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 1848
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 6549
imp 7219 89
imp 7220 89
imp 1881 7221
imp 7222 89
imp 7223 89
imp 7199 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 6494 7229
imp 6562 1415
imp 7231 89
imp 7230 7232
imp 7233 89
imp 7234 89
imp 7198 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 119
imp 7163 7241
all 7242
all 7243
imp 7120 7244
= 7 1249
imp 7246 89
all 7247
imp 7248 89
* 5639 810
+ 7250 777
= 184 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 1752
all 7256
all 7257
* 4245 606
+ 7259 599
s 7260
* 7261 5
s 7262
= 752 7263
imp 7264 89
all 7265
imp 7266 89
* 1 7263
+ 7268 127
= 17 7269
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
imp 7267 7274
imp 7275 89
imp 7276 89
imp 7258 7277
imp 7278 89
imp 7279 89
imp 262 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
= 59 4037
imp 7289 89
all 7290
imp 7291 89
= 1 3832
imp 1664 7293
imp 7292 7294
all 7295
imp 7296 89
imp 6540 7297
imp 7298 89
+ 4037 1
= 7300 51
imp 7301 89
all 7302
imp 7303 89
imp 7304 1350
v n19
* 5 7306
s 7307
+ 7308 1
= 7309 288
imp 7310 89
all 7311
imp 7312 89
+ 293 7307
= 142 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7313 7319
imp 7320 89
imp 281 7321
imp 1292 7322
all 7323
all 7324
imp 7325 1312
imp 7326 89
imp 7327 89
imp 262 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 1848
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
= 247 4037
imp 7342 89
all 7343
imp 7344 89
* 4037 1
= 7346 5
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
imp 1854 7351
imp 7345 7352
imp 7353 89
imp 7341 7354
imp 7355 89
imp 7356 89
imp 1846 7357
imp 7358 89
imp 7359 89
imp 7305 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 7299 7365
imp 7299 89
imp 7367 1233
imp 7368 89
imp 7366 7369
imp 7370 89
imp 7371 89
imp 7288 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
= 184 7250
imp 7378 89
all 7379
imp 7380 89
imp 7381 1752
all 7382
all 7383
s 7259
* 7385 5
s 7386
= 752 7387
imp 7388 89
all 7389
imp 7390 89
* 1 7387
+ 7392 127
= 17 7393
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 7391 7398
imp 7399 89
imp 7400 89
imp 7384 7401
imp 7402 89
imp 7403 89
imp 262 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7304 1233
imp 1180 7322
all 7414
all 7415
imp 7416 1367
imp 7417 89
imp 7418 89
imp 262 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 1848
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 7354
imp 7433 89
imp 7434 89
imp 1881 7435
imp 7436 89
imp 7437 89
imp 7413 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7299 7443
imp 7367 1415
imp 7445 89
imp 7444 7446
imp 7447 89
imp 7448 89
imp 7412 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 119
imp 7377 7455
all 7456
all 7457
imp 7249 7458
all 7459
spec 3238 606 4363
spec 7460 599 7461
spec 7245 17 7462
= 649 5
imp 7464 89
all 7465
imp 7466 89
refl 606
law 7468
subst 4024 606 183 4363 7469
spec 107 183 4363
subst 7467 183 606 7470 7471
mp 7116 7463 7472
spec 7112 5 7473
spec 7026 142 7474
mp 6941 7475 4363
mp 6936 7476 4363
refl 5
law 7478
subst 2003 5 142 7477 7479
= 1344 6930
+ 127 51
imp 4824 1509
imp 4919 4827
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7488 5435
imp 7489 89
imp 7490 89
imp 7483 7491
imp 7492 89
imp 7493 89
imp 4905 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 6892 1233
imp 4331 6895
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 6901 4290
imp 4284 7506
imp 7507 89
imp 7505 7508
imp 7509 89
imp 7510 89
imp 7500 7511
imp 7512 89
imp 7513 89
imp 4317 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 5577 3470
imp 7519 7520
= 3480 0
imp 7522 1233
= 64 6197
imp 7524 89
imp 5171 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7522 89
imp 7531 5130
imp 5124 7532
imp 7533 89
imp 7530 7534
imp 7535 89
imp 7536 89
imp 7523 7537
imp 7538 89
imp 7539 89
imp 5157 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 5827 3470
imp 7545 7546
all 7547
* 1511 127
= 7549 0
imp 7550 1233
* 2563 142
= 64 7552
imp 7553 89
imp 7082 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7550 89
imp 7560 5684
imp 5678 7561
imp 7562 89
imp 7559 7563
imp 7564 89
imp 7565 89
imp 7551 7566
imp 7567 89
imp 7568 89
imp 7068 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 6666 1620
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 1387 5684
imp 5678 7580
imp 7581 89
imp 7579 7582
imp 7583 89
imp 7584 89
imp 1641 7585
imp 7586 89
imp 7587 89
imp 6652 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 3470
imp 7574 7594
all 7595
all 7596
imp 207 7597
imp 4076 7598
spec 3477 606 4363
spec 7599 876 7600
mp 3871 4363 4363
intro 7602
intro 7603
mp 4029 4363 7604
intro 7605
dne 7606
mp 3871 7601 7607
= 0 876
= 319 1296
imp 7610 89
all 7611
imp 7612 89
= 0 1
imp 7614 89
imp 332 7615
spec 204 0 4363
spec 7616 876 7617
spec 323 599 4363
mp 7613 7618 7619
= 1 1296
refl 876
law 7622
subst 7621 876 0 4363 7623
mp 7609 7620 7624
intro 7625
mp 4802 7608 7626
spec 7548 1 7627
spec 7521 127 7628
mp 6887 4363 4363
intro 7630
intro 7631
mp 6888 4363 7632
intro 7633
dne 7634
mp 4030 7635 4363
mp 6886 7629 7636
imp 4030 7499
imp 7638 4938
mp 7638 4363 4363
intro 7640
intro 7641
mp 7639 4363 7642
intro 7643
dne 7644
mp 4030 7645 4363
mp 7499 7637 7646
refl 1
law 7648
subst 3608 1 7482 7647 7649
+ 142 51
+ 282 7651
= 7652 1
+ 127 142
+ 51 7654
= 1 6930
= 6930 1
+ 7654 51
+ 142 282
+ 7659 51
= 7660 1
+ 51 142
+ 127 7662
+ 142 319
+ 51 143
= 7664 7665
+ 282 8
= 7667 6092
all 7668
spec 34 127 4363
spec 7669 51 7670
spec 7666 142 7671
+ 127 7651
+ 142 6012
= 7674 143
= 1344 6088
spec 15 142 4363
spec 7676 51 7677
refl 7673
law 7679
subst 7675 7651 7662 7678 7680
+ 7659 1
+ 142 1344
= 7682 7683
+ 562 1
= 7685 7667
all 7686
spec 23 127 4363
spec 7687 142 7688
spec 7684 51 7689
subst 7661 7673 7663 7681 7690
subst 7661 7663 7655 7672 7691
= 6930 3469
spec 7676 127 7677
refl 6926
law 7695
subst 7693 6925 7654 7694 7696
subst 7657 7658 7655 7692 7697
subst 7656 6926 7655 7698 7696
+ 51 127
+ 142 7700
+ 282 7662
= 7702 1
+ 51 6925
+ 51 6929
= 7705 319
refl 7704
law 7707
subst 7706 6925 7654 7694 7708
+ 282 319
+ 51 1344
= 7710 7711
+ 599 8
+ 5 1503
= 7713 7714
all 7715
spec 34 142 4363
spec 7716 51 7717
spec 7712 127 7718
subst 7703 7704 7655 7709 7719
= 7652 1344
+ 1 142
= 143 7722
spec 15 127 4363
spec 7723 51 7724
+ 142 7482
refl 7726
law 7727
subst 7721 7482 7700 7725 7728
subst 7653 7701 7655 7720 7729
subst 7653 7655 6926 7699 7730
subst 7481 7482 1 7650 7731
subst 6931 142 5 7480 7732
+ 3114 127
s 7734
= 7735 0
imp 7736 1415
+ 3615 142
s 7738
= 64 7739
imp 7740 89
imp 5427 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7736 89
imp 7747 4082
imp 4076 7748
imp 7749 89
imp 7746 7750
imp 7751 89
imp 7752 89
imp 7737 7753
imp 7754 89
imp 7755 89
imp 5413 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 4030 7761
imp 7762 5449
imp 7763 89
= 184 7035
imp 7765 89
all 7766
imp 7767 89
imp 7768 1752
all 7769
all 7770
s 6822
* 7772 5
s 7773
= 752 7774
imp 7775 89
all 7776
imp 7777 89
* 1 7774
+ 7779 127
= 17 7780
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
imp 7778 7785
imp 7786 89
imp 7787 89
imp 7771 7788
imp 7789 89
imp 7790 89
imp 262 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 6264
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
s 6942
= 184 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 1752
all 7810
all 7811
s 6950
* 7813 5
s 7814
= 752 7815
imp 7816 89
all 7817
imp 7818 89
* 1 7815
+ 7820 127
= 17 7821
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
imp 7819 7826
imp 7827 89
imp 7828 89
imp 7812 7829
imp 7830 89
imp 7831 89
imp 262 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 6349
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
= 7739 0
imp 7846 1415
= 64 6778
imp 7848 89
imp 5555 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7846 89
imp 7855 4290
imp 4284 7856
imp 7857 89
imp 7854 7858
imp 7859 89
imp 7860 89
imp 7847 7861
imp 7862 89
imp 7863 89
imp 5539 7864
imp 7865 89
imp 7866 89
all 7867
imp 7868 89
imp 4238 7869
imp 7870 5580
imp 7871 89
= 599 25
imp 7872 7873
imp 7845 7874
imp 7019 7875
imp 5637 2554
imp 3710 5655
all 7878
all 7879
imp 7880 3729
imp 7881 89
imp 7882 89
imp 262 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 1848
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 7896 5687
imp 7897 89
imp 7898 89
imp 3831 7899
imp 7900 89
imp 7901 89
imp 7877 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 5632 7907
imp 5700 1509
imp 7909 89
imp 7908 7910
imp 7911 89
imp 7912 89
imp 7062 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
s 7027
= 184 7919
imp 7920 89
all 7921
imp 7922 89
imp 7923 1752
all 7924
all 7925
s 7035
* 7927 5
s 7928
= 752 7929
imp 7930 89
all 7931
imp 7932 89
* 1 7929
+ 7934 127
= 17 7935
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
imp 7933 7940
imp 7941 89
imp 7942 89
imp 7926 7943
imp 7944 89
imp 7945 89
imp 262 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 5783
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
= 6778 0
imp 7960 1415
= 64 6822
imp 7962 89
imp 5805 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7960 89
imp 7969 5130
imp 5124 7970
imp 7971 89
imp 7968 7972
imp 7973 89
imp 7974 89
imp 7961 7975
imp 7976 89
imp 7977 89
imp 5789 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 5078 7983
imp 7984 5830
imp 7985 89
imp 7986 5583
imp 7959 7987
imp 7918 7988
all 7989
+ 7121 1511
= 184 7991
imp 7992 89
all 7993
imp 7994 89
imp 7995 1752
all 7996
all 7997
* 7805 5
s 7999
= 752 8000
imp 8001 89
all 8002
imp 8003 89
* 1 8000
+ 8005 127
= 17 8006
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
imp 8004 8011
imp 8012 89
imp 8013 89
imp 7998 8014
imp 8015 89
imp 8016 89
imp 262 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 6567
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
s 7991
= 184 8031
imp 8032 89
all 8033
imp 8034 89
imp 8035 1752
all 8036
all 8037
s 7805
* 8039 5
s 8040
= 752 8041
imp 8042 89
all 8043
imp 8044 89
* 1 8041
+ 8046 127
= 17 8047
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 8045 8052
imp 8053 89
imp 8054 89
imp 8038 8055
imp 8056 89
imp 8057 89
imp 262 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 6646
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
= 6822 0
imp 8072 1415
= 64 6950
imp 8074 89
imp 6666 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8072 89
imp 8081 5684
imp 5678 8082
imp 8083 89
imp 8080 8084
imp 8085 89
imp 8086 89
imp 8073 8087
imp 8088 89
imp 8089 89
imp 6652 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 5632 8095
imp 8096 6688
imp 8097 89
imp 8098 3045
imp 8071 8099
imp 8030 8100
all 8101
all 8102
* 5639 5085
+ 8104 2563
= 184 8105
imp 8106 89
all 8107
imp 8108 89
imp 8109 1752
all 8110
all 8111
* 7919 5
s 8113
= 752 8114
imp 8115 89
all 8116
imp 8117 89
* 1 8114
+ 8119 127
= 17 8120
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
imp 8118 8125
imp 8126 89
imp 8127 89
imp 8112 8128
imp 8129 89
imp 8130 89
imp 262 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 8139 2947
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
s 8105
= 184 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 1752
all 8150
all 8151
s 7919
* 8153 5
s 8154
= 752 8155
imp 8156 89
all 8157
imp 8158 89
* 1 8155
+ 8160 127
= 17 8161
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 8159 8166
imp 8167 89
imp 8168 89
imp 8152 8169
imp 8170 89
imp 8171 89
imp 262 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8180 3010
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
= 6950 0
imp 8186 1415
= 64 7035
imp 8188 89
imp 1279 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8186 89
imp 8195 1288
imp 1248 8196
imp 8197 89
imp 8194 8198
imp 8199 89
imp 8200 89
imp 8187 8201
imp 8202 89
imp 8203 89
imp 1640 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 1844 8209
imp 8210 3042
imp 8211 89
imp 8212 3045
imp 8185 8213
imp 8144 8214
all 8215
all 8216
all 8217
+ 3623 17
spec 3052 8219 4363
spec 8218 606 8220
spec 8103 5 8221
spec 7990 282 8222
spec 7876 1 8223
mp 6941 8224 4363
imp 1939 6349
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
s 8219
= 1 7735
* 1 606
+ 8233 127
s 8234
* 1 1296
= 8235 8236
* 386 606
+ 8238 127
s 8239
= 8240 1
* 17 599
+ 8242 599
+ 17 8243
+ 51 8244
* 183 876
* 386 1296
= 1 8247
= 8247 1
+ 51 17
* 8250 5972
+ 51 606
* 7700 8252
= 8253 1
+ 17 8242
+ 5972 8255
* 127 606
+ 127 8257
+ 8252 8258
= 8259 1
+ 599 8255
+ 51 8261
+ 606 8258
+ 51 8263
= 8264 319
= 8263 1
+ 599 8242
+ 17 8267
+ 606 8257
+ 127 8269
= 8270 128
= 2556 4186
spec 15 599 4363
spec 8272 8242 8273
refl 8268
law 8275
subst 8271 8267 8243 8274 8276
+ 606 128
+ 127 2556
= 8278 8279
+ 777 8
+ 5 3825
= 8281 8282
all 8283
spec 34 599 4363
spec 8284 17 8285
spec 8280 8242 8286
subst 8266 8268 8244 8277 8287
refl 8262
law 8289
subst 8265 8261 8244 8288 8290
+ 8252 1
+ 51 2556
= 8292 8293
+ 51 5
+ 8295 1
= 8296 5978
all 8297
spec 23 51 4363
spec 8298 599 8299
spec 8294 8255 8300
subst 8260 8262 8245 8291 8301
* 51 5972
* 17 5972
+ 8303 8304
* 51 8252
* 127 8252
+ 8306 8307
= 8308 1
+ 5972 8304
+ 8252 8307
= 8311 8292
= 8307 1
* 17 51
+ 8314 8242
* 127 51
+ 8316 8257
+ 1 8257
= 8317 8318
spec 53 17 4363
refl 8315
law 8321
subst 8319 8314 17 8320 8322
* 127 319
+ 8316 341
= 8324 8325
* 142 8
+ 2242 1428
= 8327 8328
all 8329
spec 74 17 4363
spec 8330 51 8331
spec 8326 599 8332
subst 8313 8315 8255 8323 8333
refl 8310
law 8335
subst 8312 8304 8255 8334 8336
+ 1 8307
= 8308 8338
= 8306 1
* 51 51
* 51 599
+ 8341 8342
* 51 606
+ 8341 8344
= 8345 1
+ 51 8342
+ 51 8344
= 8348 319
spec 56 599 4363
refl 8347
law 8351
subst 8349 8342 599 8350 8352
+ 1 8344
= 8345 8354
spec 56 51 4363
refl 8343
law 8357
subst 8355 8341 51 8356 8358
subst 8346 8347 5972 8353 8359
* 51 319
+ 8341 55
= 8361 8362
* 51 8
+ 248 55
= 8364 8365
all 8366
spec 74 51 4363
spec 8367 51 8368
spec 8363 599 8369
subst 8340 8343 5972 8360 8370
refl 8305
law 8372
subst 8339 8303 5972 8371 8373
subst 8309 8310 8256 8337 8374
* 7700 1
+ 55 341
= 8376 8377
* 8295 1
+ 55 59
= 8379 8380
all 8381
spec 80 51 4363
spec 8382 17 8383
spec 8378 5972 8384
subst 8254 8305 8256 8375 8385
subst 8254 8256 8245 8302 8386
* 8250 876
* 7700 1296
= 8389 8376
= 1296 1
spec 8272 51 8273
+ 606 51
= 1 8393
= 8393 1
+ 606 0
s 8396
= 8397 208
add0 599
law 8399
refl 6022
law 8401
subst 8398 6021 599 8400 8402
addS 599 0
law 8404
subst 8395 6022 876 8403 8405
refl 6016
law 8407
subst 8394 6016 876 8406 8408
subst 8391 6016 5972 8392 8409
refl 8388
law 8411
subst 8390 876 5972 8410 8412
= 8247 8236
= 386 1
+ 17 51
= 128 3397
spec 15 17 4363
spec 8417 51 8418
= 1 7482
= 7482 1
+ 17 0
s 8422
+ 127 0
s 8424
= 8425 208
add0 17
law 8427
refl 8423
law 8429
subst 8426 8422 17 8428 8430
addS 17 0
law 8432
subst 8421 8423 183 8431 8433
refl 8416
law 8435
subst 8420 8416 183 8434 8436
subst 8415 8416 8250 8419 8437
refl 8246
law 8439
subst 8414 183 8250 8438 8440
subst 8249 8388 8251 8413 8441
subst 8249 8251 8245 8387 8442
subst 8248 8246 8245 8443 8440
+ 8244 51
+ 8257 606
+ 127 8446
+ 8447 51
= 8448 1
+ 51 8243
+ 17 8450
+ 127 319
+ 51 128
= 8452 8453
+ 142 8
+ 5 143
= 8455 8456
all 8457
spec 34 17 4363
spec 8458 51 8459
spec 8454 8243 8460
+ 8243 51
+ 17 8462
+ 8446 51
+ 127 8464
= 8465 128
= 8464 1
+ 8242 5972
+ 8257 319
+ 8257 1
+ 51 8470
= 8469 8471
* 142 777
+ 8473 8
+ 8473 1
+ 5 8475
= 8474 8476
all 8477
spec 34 8242 4363
spec 8478 51 8479
spec 8472 599 8480
+ 8242 6016
+ 8257 8393
= 8483 8470
refl 8482
law 8485
subst 8484 6016 5972 8392 8486
+ 8446 1
+ 8257 2556
= 8488 8489
+ 8473 5
+ 8491 1
= 8492 8474
all 8493
spec 23 8242 4363
spec 8494 599 8495
spec 8490 51 8496
subst 8467 8482 8468 8487 8497
subst 8467 8468 8450 8481 8498
refl 8463
law 8500
subst 8466 8462 8450 8499 8501
+ 8447 1
+ 127 8488
= 8503 8504
+ 142 5
+ 8506 1
= 8507 8455
all 8508
spec 23 17 4363
spec 8509 8243 8510
spec 8505 51 8511
subst 8449 8463 8451 8502 8512
subst 8449 8451 8245 8461 8513
s 8244
= 1 8448
+ 8244 0
s 8517
+ 8447 0
s 8519
= 8520 208
add0 8244
law 8522
refl 8518
law 8524
subst 8521 8517 8244 8523 8525
addS 8244 0
law 8527
subst 8449 8518 8515 8526 8528
refl 8445
law 8530
subst 8516 8445 8515 8529 8531
= 8240 208
+ 600 17
= 8239 1
+ 8243 17
+ 8446 127
= 8537 1
+ 8242 5209
+ 8257 128
+ 127 8470
= 8540 8541
spec 8478 17 8479
spec 8542 599 8543
+ 599 17
+ 8242 8545
+ 606 127
+ 8257 8547
= 8548 8470
spec 8272 17 8273
refl 8546
law 8551
subst 8549 8545 5209 8550 8552
spec 8490 17 8496
subst 8538 8546 8539 8553 8554
subst 8538 8539 8244 8544 8555
= 8239 3397
= 8238 1
* 8250 599
* 7700 606
= 8560 1
+ 8342 8242
+ 8344 8257
= 8563 8318
refl 8562
law 8565
subst 8564 8342 599 8350 8566
spec 8378 599 8384
subst 8561 8562 8267 8567 8568
subst 8561 8267 8243 8274 8569
= 8238 8233
refl 600
law 8572
subst 8571 183 8250 8438 8573
subst 8558 8559 8243 8570 8574
refl 8534
law 8576
subst 8557 600 8243 8575 8577
subst 8535 8536 8244 8556 8578
s 8534
refl 8580
law 8581
subst 8533 8534 8244 8579 8582
subst 8241 8515 8445 8532 8583
subst 8241 8445 8245 8514 8584
subst 8241 8245 8246 8444 8585
subst 8237 183 606 7470 8586
refl 8231
law 8588
subst 8232 8231 4511 8587 8589
subst 8230 4511 8231 8590 4363
mp 7804 8225 8591
subst 4352 4511 8231 8590 4363
mp 7764 8592 8593
subst 6928 8 6926 7733 8594
mp 6927 4363 8595
intro 8596
gen 8597
mp 6891 6924 8598
intro 8599
dne 8600
mp 6862 4363 8601
intro 8602
gen 8603
mp 6812 6860 8604
intro 8605
dne 8606
mp 6768 4363 8607
intro 8608
gen 8609
mp 6739 6766 8610
intro 8611
dne 8612
intro 8613
intro 8614
intro 8615
gen 8616
gen 8617
gen 8618
intro 8619
gen 8620
gen 8621
mp 3603 6736 8622
intro 8623
imp 3413 1027
all 8625
all 8626
= 4376 3418
imp 8628 89
all 8629
imp 8630 89
+ 3423 599
= 17 8632
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
imp 8631 8637
imp 8638 89
imp 8639 89
imp 8627 8640
imp 8641 89
imp 8642 89
imp 262 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 3413 1115
all 8652
all 8653
+ 1296 1
= 8655 3418
imp 8656 89
all 8657
imp 8658 89
+ 3423 606
= 17 8660
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
imp 8659 8665
imp 8666 89
imp 8667 89
imp 8654 8668
imp 8669 89
imp 8670 89
imp 262 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 1541 2737
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 2706 1598
imp 1552 8685
imp 8686 89
imp 8684 8687
imp 8688 89
imp 8689 89
imp 2735 8690
imp 8691 89
imp 8692 89
imp 1508 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
= 17 3469
imp 2089 8699
imp 8698 8700
imp 8679 8701
imp 3413 1265
all 8703
all 8704
+ 2871 1
= 8706 3418
imp 8707 89
all 8708
imp 8709 89
+ 3423 777
= 17 8711
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
imp 8710 8716
imp 8717 89
imp 8718 89
imp 8705 8719
imp 8720 89
imp 8721 89
imp 262 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
= 2698 0
imp 8731 1233
= 64 3623
imp 8733 89
imp 2632 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8731 89
imp 8740 2642
imp 2542 8741
imp 8742 89
imp 8739 8743
imp 8744 89
imp 8745 89
imp 8732 8746
imp 8747 89
imp 8748 89
imp 2618 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 3396 3470
imp 8754 8755
imp 8730 8756
all 8757
imp 3413 1527
all 8759
all 8760
= 3330 3418
imp 8762 89
all 8763
imp 8764 89
+ 3423 282
= 17 8766
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
imp 8765 8771
imp 8772 89
imp 8773 89
imp 8761 8774
imp 8775 89
imp 8776 89
imp 262 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
* 127 599
= 8786 0
imp 8787 1233
* 142 606
= 64 8789
imp 8790 89
imp 3952 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8787 89
imp 8797 3877
imp 3871 8798
imp 8799 89
imp 8796 8800
imp 8801 89
imp 8802 89
imp 8788 8803
imp 8804 89
imp 8805 89
imp 3938 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 5369 1415
= 64 606
imp 8813 89
imp 4794 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 5369 89
imp 8820 3877
imp 3871 8821
imp 8822 89
imp 8819 8823
imp 8824 89
imp 8825 89
imp 8812 8826
imp 8827 89
imp 8828 89
imp 4778 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 3470
imp 8811 8835
imp 8785 8836
all 8837
all 8838
imp 2621 3343
imp 8840 89
imp 8841 89
imp 262 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
= 8257 0
imp 8851 1233
= 64 8473
imp 8853 89
imp 4158 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8851 89
imp 8860 4082
imp 4076 8861
imp 8862 89
imp 8859 8863
imp 8864 89
imp 8865 89
imp 8852 8866
imp 8867 89
imp 8868 89
imp 4144 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 6226 1415
= 64 777
imp 8876 89
imp 5427 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
imp 6226 89
imp 8883 4082
imp 4076 8884
imp 8885 89
imp 8882 8886
imp 8887 89
imp 8888 89
imp 8875 8889
imp 8890 89
imp 8891 89
imp 5413 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
imp 8897 3398
imp 8874 8898
imp 8850 8899
all 8900
all 8901
all 8902
imp 1387 8903
imp 1248 8904
imp 3941 3343
imp 8906 89
imp 8907 89
imp 262 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 4331 3359
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 3365 4290
imp 4284 8922
imp 8923 89
imp 8921 8924
imp 8925 89
imp 8926 89
imp 3356 8927
imp 8928 89
imp 8929 89
imp 4317 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 5555 2759
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 2555 4290
imp 4284 8941
imp 8942 89
imp 8940 8943
imp 8944 89
imp 8945 89
imp 3380 8946
imp 8947 89
imp 8948 89
imp 5539 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8954 3398
imp 8935 8955
imp 8916 8956
all 8957
all 8958
all 8959
imp 1854 8960
imp 1552 8961
all 8962
spec 3408 127 4363
spec 8963 17 8964
spec 8905 51 8965
mp 1427 8966 4363
mp 1234 8967 4363
spec 8839 127 8968
spec 8758 5 8969
spec 8702 1 8970
spec 3443 127 4363
mp 8651 8971 8972
mp 3468 8973 4363
mp 1657 8974 4363
intro 8975
intro 8976
gen 8977
gen 8978
intro 8979
intro 8980
gen 8981
gen 8982
mp 3478 8624 8983
intro 8984
imp 3413 952
all 8986
all 8987
imp 8988 3432
imp 8989 89
imp 8990 89
imp 262 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
spec 56 1 4363
* 127 142
s 9001
+ 9002 1
= 9003 3418
imp 9004 89
all 9005
imp 9006 89
+ 3423 9001
= 17 9008
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 9007 9013
imp 9014 89
imp 9015 89
imp 8988 9016
imp 9017 89
imp 9018 89
imp 262 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 979 9027
spec 917 1 4363
spec 916 0 9029
spec 9028 51 9030
spec 317 1 4363
mp 317 9031 9032
subst 8999 55 1 9000 9033
gen 9034
mp 3444 8985 9035
intro 9036
+ 5 142
= 17 9038
imp 3829 1350
= 3357 0
imp 9041 1350
imp 1292 3848
all 9043
all 9044
imp 9045 1312
imp 9046 89
imp 9047 89
imp 262 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
* 282 606
= 64 9057
imp 9058 89
imp 9056 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9041 89
imp 9065 3877
imp 3871 9066
imp 9067 89
imp 9064 9068
imp 9069 89
imp 9070 89
imp 9042 9071
imp 9072 89
imp 9073 89
imp 9040 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
= 9057 0
imp 9080 1415
* 599 777
= 64 9082
imp 9083 89
imp 5427 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 9080 89
imp 9090 4082
imp 4076 9091
imp 9092 89
imp 9089 9093
imp 9094 89
imp 9095 89
imp 9081 9096
imp 9097 89
imp 9098 89
imp 5413 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
+ 17 282
= 1 9105
imp 9104 9106
= 9038 0
imp 2560 9108
imp 3355 9108
+ 606 1249
= 184 9111
imp 9112 89
all 9113
imp 9114 89
imp 9115 2579
all 9116
all 9117
+ 282 777
s 9119
* 9120 5
s 9121
= 752 9122
imp 9123 89
all 9124
imp 9125 89
* 1 9122
+ 9127 127
= 17 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 9126 9133
imp 9134 89
imp 9135 89
imp 9118 9136
imp 9137 89
imp 9138 89
imp 262 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 3359
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 9152 3368
imp 9153 89
imp 9154 89
imp 9110 9155
imp 9156 89
imp 9157 89
imp 9109 9158
imp 9159 89
= 9105 0
imp 3829 9161
imp 9041 9161
+ 777 1511
= 184 9164
imp 9165 89
all 9166
imp 9167 89
imp 9168 3848
all 9169
all 9170
+ 599 810
s 9172
* 9173 5
s 9174
= 752 9175
imp 9176 89
all 9177
imp 9178 89
* 1 9175
+ 9180 127
= 17 9181
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
imp 9179 9186
imp 9187 89
imp 9188 89
imp 9171 9189
imp 9190 89
imp 9191 89
imp 262 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 9059
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9205 9068
imp 9206 89
imp 9207 89
imp 9163 9208
imp 9209 89
imp 9210 89
imp 9162 9211
imp 9212 89
= 9082 0
imp 9214 1415
* 606 810
= 64 9216
imp 9217 89
imp 5555 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9214 89
imp 9224 4290
imp 4284 9225
imp 9226 89
imp 9223 9227
imp 9228 89
imp 9229 89
imp 9215 9230
imp 9231 89
imp 9232 89
imp 5539 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
+ 127 599
= 1 9239
imp 9238 9240
all 9241
imp 9213 9242
= 9216 0
imp 9244 1415
* 777 1249
= 64 9246
imp 9247 89
imp 5805 9248
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 9244 89
imp 9254 5130
imp 5124 9255
imp 9256 89
imp 9253 9257
imp 9258 89
imp 9259 89
imp 9245 9260
imp 9261 89
imp 9262 89
imp 5789 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 2003
all 9269
imp 9101 9270
all 9271
imp 5555 1418
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 1234 4290
imp 4284 9278
imp 9279 89
imp 9277 9280
imp 9281 89
imp 9282 89
imp 1417 9283
imp 9284 89
imp 9285 89
imp 5539 9286
imp 9287 89
imp 6666 1588
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 1553 5684
imp 5678 9294
imp 9295 89
imp 9293 9296
imp 9297 89
imp 9298 89
imp 1572 9299
imp 9300 89
imp 9301 89
imp 6652 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 2003
all 9308
imp 9288 9309
all 9310
all 9311
spec 2095 599 4363
spec 9312 884 9313
spec 9272 9038 9314
spec 9243 1 9315
= 4376 1298
imp 9317 89
all 9318
imp 9319 89
+ 1303 599
= 17 9321
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
imp 9320 9326
imp 9327 89
imp 9328 89
imp 1530 9329
imp 9330 89
imp 9331 89
imp 262 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 5369 1233
= 1379 606
imp 9342 89
imp 3952 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
= 3872 17
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
imp 8820 9353
imp 3871 9354
imp 9355 89
imp 9348 9356
imp 9357 89
imp 9358 89
imp 9341 9359
imp 9360 89
imp 9361 89
imp 3938 9362
imp 9363 89
* 1 599
= 9365 0
imp 9366 9161
= 1379 845
imp 9368 89
imp 9200 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9366 89
imp 9375 9353
imp 3871 9376
imp 9377 89
imp 9374 9378
imp 9379 89
imp 9380 89
imp 9367 9381
imp 9382 89
imp 9383 89
imp 9162 9384
imp 9385 89
imp 3531 9386
imp 9364 9387
imp 8820 9388
imp 3871 9389
imp 6226 1350
= 1058 777
imp 9392 89
imp 4067 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
= 4077 127
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 8883 9403
imp 4076 9404
imp 9405 89
imp 9398 9406
imp 9407 89
imp 9408 89
imp 9391 9409
imp 9410 89
imp 9411 89
imp 4036 9412
imp 9413 89
imp 770 3848
all 9415
all 9416
imp 9417 864
imp 9418 89
imp 9419 89
imp 262 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 4035 3259
= 8233 0
imp 9430 3259
imp 3268 4053
all 9432
all 9433
imp 9434 3289
imp 9435 89
imp 9436 89
imp 262 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
= 1058 1012
imp 9446 89
imp 9445 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9430 89
imp 9453 9403
imp 4076 9454
imp 9455 89
imp 9452 9456
imp 9457 89
imp 9458 89
imp 9431 9459
imp 9460 89
imp 9461 89
imp 9429 9462
imp 9463 89
imp 9428 9464
imp 9414 9465
imp 8883 9466
imp 4076 9467
all 9468
imp 6311 89
imp 6311 1509
= 1058 810
imp 9472 89
imp 5305 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
= 4285 127
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
imp 9470 9483
imp 4284 9484
imp 9485 89
imp 9478 9486
imp 9487 89
imp 9488 89
imp 9471 9489
imp 9490 89
imp 9491 89
imp 5291 9492
imp 9493 89
imp 770 4053
all 9495
all 9496
imp 9497 864
imp 9498 89
imp 9499 89
imp 262 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
= 8506 0
imp 4243 9509
* 1 777
= 9511 0
imp 9512 9509
+ 1249 606
= 184 9514
imp 9515 89
all 9516
imp 9517 89
imp 9518 4261
all 9519
all 9520
+ 777 282
s 9522
* 9523 5
s 9524
= 752 9525
imp 9526 89
all 9527
imp 9528 89
* 1 9525
+ 9530 127
= 17 9531
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9529 9536
imp 9537 89
imp 9538 89
imp 9521 9539
imp 9540 89
imp 9541 89
imp 262 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
= 1058 1100
imp 9551 89
imp 9550 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9512 89
imp 9558 9483
imp 4284 9559
imp 9560 89
imp 9557 9561
imp 9562 89
imp 9563 89
imp 9513 9564
imp 9565 89
imp 9566 89
imp 9510 9567
imp 9568 89
imp 9508 9569
imp 9494 9570
imp 9470 9571
imp 4284 9572
all 9573
all 9574
= 810 0
imp 9576 89
imp 9576 1350
= 1058 1249
imp 9579 89
imp 5115 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
= 5125 127
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 9577 9590
imp 5124 9591
imp 9592 89
imp 9585 9593
imp 9594 89
imp 9595 89
imp 9578 9596
imp 9597 89
imp 9598 89
imp 5084 9599
imp 9600 89
imp 770 4261
all 9602
all 9603
imp 9604 864
imp 9605 89
imp 9606 89
imp 262 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
imp 5083 3259
* 1 810
= 9617 0
imp 9618 3259
imp 3268 5101
all 9620
all 9621
imp 9622 3289
imp 9623 89
imp 9624 89
imp 262 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
= 1058 1250
imp 9634 89
imp 9633 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9618 89
imp 9641 9590
imp 5124 9642
imp 9643 89
imp 9640 9644
imp 9645 89
imp 9646 89
imp 9619 9647
imp 9648 89
imp 9649 89
imp 9616 9650
imp 9651 89
imp 9615 9652
imp 9601 9653
imp 9577 9654
imp 5124 9655
all 9656
all 9657
all 9658
imp 5761 1543
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
= 5679 127
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
imp 1553 9669
imp 5678 9670
imp 9671 89
imp 9664 9672
imp 9673 89
imp 9674 89
imp 1510 9675
imp 9676 89
imp 9677 89
imp 5747 9678
imp 9679 89
imp 770 5101
all 9681
all 9682
imp 9683 864
imp 9684 89
imp 9685 89
imp 262 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 5637 3259
imp 3268 5655
all 9696
all 9697
imp 9698 3289
imp 9699 89
imp 9700 89
imp 262 9701
imp 9702 89
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
all 9707
imp 9708 89
imp 9709 3302
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 3308 9669
imp 5678 9715
imp 9716 89
imp 9714 9717
imp 9718 89
imp 9719 89
imp 3263 9720
imp 9721 89
imp 9722 89
imp 9695 9723
imp 9724 89
imp 9694 9725
imp 9680 9726
imp 1553 9727
imp 5678 9728
all 9729
all 9730
all 9731
all 9732
spec 3328 599 4363
spec 9733 282 9734
spec 9659 5 9735
spec 9575 1 9736
spec 9469 142 9737
spec 9390 127 9738
mp 2542 9739 4363
mp 2555 9740 4363
mp 3393 9741 4363
mp 9340 9742 4363
mp 9160 9316 9743
spec 9107 17 9744
mp 9079 9745 4363
mp 9039 4363 9746
intro 9747
gen 9748
mp 3395 4363 9749
intro 9750
dne 9751
intro 9752
intro 9753
intro 9754
gen 9755
gen 9756
gen 9757
intro 9758
intro 9759
gen 9760
gen 9761
gen 9762
mp 3409 9037 9763
intro 9764
= 148 0
imp 2560 9766
= 283 0
imp 9768 9766
+ 1249 777
= 184 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 2579
all 9775
all 9776
s 1130
* 9778 5
s 9779
= 752 9780
imp 9781 89
all 9782
imp 9783 89
* 1 9780
+ 9785 127
= 17 9786
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 9784 9791
imp 9792 89
imp 9793 89
imp 9777 9794
imp 9795 89
imp 9796 89
imp 262 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
= 3261 8242
imp 9806 89
imp 9805 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9768 89
= 2601 142
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
imp 9813 9818
imp 2542 9819
imp 9820 89
imp 9812 9821
imp 9822 89
imp 9823 89
imp 9769 9824
imp 9825 89
imp 9826 89
imp 9767 9827
imp 9828 89
= 247 51
imp 9830 89
all 9831
imp 9832 89
spec 196 51 4363
= 3825 5
imp 9835 89
all 9836
imp 9837 89
imp 9838 3607
imp 3871 9839
imp 123 3607
imp 2002 9841
all 9842
spec 140 246 4363
spec 9843 599 9844
spec 9840 51 9845
mp 2542 9846 4363
mp 2560 9847 4363
mp 9833 9834 9848
intro 9849
dne 9850
intro 9851
mp 9767 4363 9852
= 0 283
= 319 8242
imp 9855 89
all 9856
imp 9857 89
spec 7616 283 7617
= 319 599
imp 9860 89
all 9861
imp 9862 89
= 319 163
imp 9864 89
all 9865
imp 9866 89
imp 332 9867
imp 580 9868
spec 339 5 4363
spec 9869 282 9870
imp 1575 1082
imp 9872 89
imp 9873 89
imp 262 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 2632 332
imp 9428 332
all 9884
= 319 606
imp 9886 89
all 9887
imp 9888 89
spec 3243 599 4363
spec 6750 599 6755
mp 6748 9891 6757
mp 2542 9892 4363
mp 9889 9890 9893
spec 9885 17 9894
spec 9883 5 9895
mp 9882 9896 4363
mp 328 9871 9897
= 0 282
imp 9899 89
= 2 599
imp 9901 89
all 9902
imp 9903 89
imp 7615 332
imp 112 9905
spec 225 0 4363
spec 9906 282 9907
spec 112 282 4363
mp 9904 9908 9909
refl 0
law 9911
subst 206 0 282 4363 9912
mp 2554 4363 9913
intro 9914
mp 9900 9910 9915
mp 9863 9898 9916
mp 9858 9859 9917
= 1 8242
refl 283
law 9920
subst 9919 283 0 4363 9921
mp 9854 9918 9922
intro 9923
mp 9768 9924 4363
intro 9925
dne 9926
intro 9927
mp 9769 4363 9928
= 9003 3275
imp 9930 89
all 9931
imp 9932 89
+ 3280 9001
= 17 9934
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
imp 9933 9939
imp 9940 89
imp 9941 89
imp 3271 9942
imp 9943 89
imp 9944 89
imp 262 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
* 64 127
= 9954 283
imp 9955 89
imp 9953 9956
imp 9957 89
spec 9810 64 4363
s 2336
+ 9960 1
= 9961 9780
imp 9962 89
all 9963
imp 9964 89
+ 9785 2336
= 17 9966
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
imp 9965 9971
imp 9972 89
imp 9973 89
imp 9777 9974
imp 9975 89
imp 9976 89
imp 262 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 2632 9985
+ 1511 599
= 184 9987
imp 9988 89
all 9989
imp 9990 89
imp 9991 3848
all 9992
all 9993
+ 810 142
s 9995
* 9996 5
s 9997
= 1140 9998
imp 9999 89
all 10000
imp 10001 89
* 1 9998
+ 10003 1138
= 17 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 10002 10009
imp 10010 89
imp 10011 89
imp 9994 10012
imp 10013 89
imp 10014 89
imp 262 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 9428 10023
all 10024
+ 2563 599
= 184 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 4053
all 10031
all 10032
+ 1249 142
s 10034
* 10035 5
s 10036
= 1140 10037
imp 10038 89
all 10039
imp 10040 89
* 1 10037
+ 10042 1138
= 17 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 10041 10048
imp 10049 89
imp 10050 89
imp 10033 10051
imp 10052 89
imp 10053 89
imp 262 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 9508 10062
all 10063
all 10064
imp 3531 10065
imp 1134 4261
all 10067
all 10068
imp 10069 1158
imp 10070 89
imp 10071 89
imp 262 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 9615 10080
all 10081
all 10082
imp 9428 10083
all 10084
spec 1175 599 4363
spec 10085 142 10086
spec 10066 1 10087
mp 1541 10088 4363
spec 10025 17 10089
spec 9986 5 10090
mp 9882 10091 4363
mp 9953 4363 10092
* 5 17
* 10094 142
= 10095 1
* 5 1058
* 5 142
* 17 10098
= 10099 70
refl 10097
law 10101
subst 10100 1058 282 4363 10102
* 5 127
* 1 10104
= 1 10099
= 10099 1
* 10094 1
* 5 70
= 10108 10109
spec 86 1 4363
spec 85 5 10111
spec 10110 127 10112
* 59 127
* 69 142
= 10115 3261
= 70 1379
spec 66 5 4363
spec 10117 1 10118
refl 10114
law 10120
subst 10116 59 64 10119 10121
= 1 10115
* 163 1
* 127 59
= 10124 10125
all 10126
spec 86 5 4363
spec 10127 1 10128
spec 84 127 10129
subst 10123 10114 10097 10130 10121
subst 10107 10114 9954 10122 10131
subst 10107 9954 10105 10113 10132
subst 10106 10097 10105 10133 10102
subst 10096 10105 10097 10134 10113
subst 10096 10097 283 10103 10135
mp 9955 10093 10136
intro 10137
mp 9958 9959 10138
intro 10139
mp 9812 4363 10140
imp 2554 1509
= 3261 599
imp 10143 89
imp 3531 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 2555 9818
imp 2542 10150
imp 10151 89
imp 10149 10152
imp 10153 89
imp 10154 89
imp 10142 10155
imp 10156 89
imp 10157 89
imp 3517 10158
imp 10159 89
imp 5369 2554
imp 3862 8814
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 8823
imp 10167 89
imp 10168 89
imp 10161 10169
imp 10170 89
imp 10171 89
imp 3830 10172
imp 10173 89
imp 10174 8822
imp 8894 8885
all 10176
imp 9288 9279
all 10178
all 10179
spec 1454 599 4363
spec 10180 282 10181
spec 10177 142 10182
spec 10175 127 10183
mp 10160 10184 4363
mp 2542 10185 4363
mp 2555 10186 4363
intro 10187
intro 10188
mp 9820 10141 10189
intro 10190
mp 9823 9929 10191
intro 10192
mp 9826 9853 10193
intro 10194
intro 10195
mp 1542 4363 4363
intro 10197
intro 10198
mp 1544 4363 10199
intro 10200
dne 10201
mp 1542 10196 10202
intro 10203
mp 1541 4363 4363
intro 10205
intro 10206
mp 1544 4363 10207
intro 10208
dne 10209
mp 1541 10204 10210
intro 10211
mp 1545 10212 4363
mp 9829 4363 10213
intro 10214
gen 10215
mp 1547 4363 10216
intro 10217
dne 10218
intro 10219
mp 1561 4363 4363
intro 10221
intro 10222
mp 1563 4363 10223
intro 10224
dne 10225
mp 1561 10220 10226
intro 10227
mp 1548 4363 4363
intro 10229
intro 10230
mp 1563 4363 10231
intro 10232
dne 10233
mp 1548 10228 10234
intro 10235
mp 1564 4363 4363
intro 10237
intro 10238
mp 1566 4363 10239
intro 10240
dne 10241
mp 1564 10236 10242
intro 10243
mp 1510 4363 4363
intro 10245
intro 10246
mp 1566 4363 10247
intro 10248
dne 10249
mp 1510 10244 10250
intro 10251
mp 1567 4363 4363
intro 10253
intro 10254
mp 1569 4363 10255
intro 10256
dne 10257
mp 1567 10252 10258
intro 10259
mp 1508 4363 4363
intro 10261
intro 10262
mp 1569 4363 10263
intro 10264
dne 10265
mp 1508 10260 10266
intro 10267
mp 1570 10268 4363
intro 10269
intro 10270
intro 10271
intro 10272
gen 10273
gen 10274
gen 10275
gen 10276
gen 10277
gen 10278
mp 3329 9765 10279
intro 10280
imp 1007 332
all 10282
imp 3241 10283
all 10284
imp 979 332
all 10286
ind 3241
imp 266 860
all 10289
all 10290
imp 10291 968
imp 10292 89
imp 10293 89
imp 262 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 980
spec 982 5 4363
spec 10303 1 10304
mp 979 10305 4363
subst 3608 1 51 10306 7649
spec 107 51 4363
subst 332 51 1 10307 10308
intro 10309
gen 10310
mp 10287 10288 10311
= 184 1296
imp 10313 89
all 10314
imp 10315 89
imp 10316 1027
all 10317
all 10318
s 650
* 10320 5
s 10321
= 752 10322
imp 10323 89
all 10324
imp 10325 89
* 1 10322
+ 10327 127
= 17 10328
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
imp 10326 10333
imp 10334 89
imp 10335 89
imp 10319 10336
imp 10337 89
imp 10338 89
imp 262 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
= 5 3261
imp 10348 89
imp 1684 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10347 10354
imp 880 1115
all 10356
all 10357
imp 10358 996
imp 10359 89
imp 10360 89
imp 262 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
* 1 282
= 5 10370
imp 10371 89
imp 1279 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
imp 10369 10377
all 10378
spec 1068 17 4363
spec 10379 5 10380
spec 10355 1 10381
mp 1007 10382 4363
mp 1059 4363 4363
intro 10384
intro 10385
mp 1061 4363 10386
intro 10387
dne 10388
subst 2003 5 1058 10389 7479
spec 339 1 4363
spec 338 127 10391
imp 1684 332
spec 10393 1 4363
mp 1057 4363 4363
intro 10395
intro 10396
mp 1061 4363 10397
intro 10398
dne 10399
mp 1057 10394 10400
mp 332 10392 10401
mp 447 10402 4363
subst 332 1058 5 10390 10403
mp 328 4363 10404
intro 10405
gen 10406
mp 1064 10383 10407
intro 10408
dne 10409
intro 10410
gen 10411
intro 10412
gen 10413
mp 10285 10312 10414
intro 10415
gen 10416
mp 3244 10281 10417
intro 10418
s 6
+ 10420 1
= 10421 127
imp 10422 89
all 10423
imp 10424 89
+ 3105 2871
= 184 10426
imp 10427 89
all 10428
imp 10429 89
imp 10430 1752
all 10431
all 10432
+ 3114 876
s 10434
* 10435 5
s 10436
= 752 10437
imp 10438 89
all 10439
imp 10440 89
* 1 10437
+ 10442 127
= 17 10443
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
imp 10441 10448
imp 10449 89
imp 10450 89
imp 10433 10451
imp 10452 89
imp 10453 89
imp 262 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
imp 10462 3166
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 3232
all 10468
all 10469
imp 10425 10470
imp 3236 10471
all 10472
+ 3615 0
= 184 10474
imp 10475 89
all 10476
imp 10477 89
imp 10478 1752
all 10479
all 10480
+ 3623 0
s 10482
* 10483 5
s 10484
= 752 10485
imp 10486 89
all 10487
imp 10488 89
* 1 10485
+ 10490 127
= 17 10491
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
imp 10489 10496
imp 10497 89
imp 10498 89
imp 10481 10499
imp 10500 89
imp 10501 89
imp 262 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
imp 10510 3010
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 3651 3693
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 10520 119
imp 10515 10521
all 10522
all 10523
imp 328 10524
ind 3236
imp 3206 3553
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 3231 2351
imp 10531 10532
imp 9056 1848
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10538 3880
imp 10539 89
imp 10540 89
imp 1846 10541
imp 10542 89
imp 10543 89
imp 9040 10544
imp 10545 89
imp 10546 89
all 10547
imp 10548 89
imp 2553 10549
imp 3893 1233
imp 10551 89
imp 10550 10552
imp 10553 89
imp 10554 89
imp 4746 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 4746 3974
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 119
imp 10560 10566
all 10567
imp 4904 1875
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 4904 1903
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 10578 119
imp 10573 10579
all 10580
all 10581
spec 1913 436 4363
spec 10582 127 10583
spec 10568 5 10584
spec 10533 1 10585
imp 1939 3553
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
+ 436 0
+ 2336 0
= 10593 1
= 1 2336
= 1428 3261
spec 66 127 4363
spec 10596 17 10597
refl 436
law 10599
subst 10595 436 2464 10598 10600
+ 2464 0
add0 2464
law 10603
= 10593 4640
refl 10592
law 10606
subst 10605 436 2464 10598 10607
subst 10594 10602 2464 10604 10608
subst 10594 2464 436 10601 10609
subst 10591 10592 436 10610 4363
mp 3656 10586 10611
mp 10520 10612 4363
intro 10613
intro 10614
gen 10615
gen 10616
intro 10617
mp 10525 10526 10618
+ 4711 810
= 184 10620
imp 10621 89
all 10622
imp 10623 89
imp 10624 1752
all 10625
all 10626
+ 3615 606
s 10628
* 10629 5
s 10630
= 752 10631
imp 10632 89
all 10633
imp 10634 89
* 1 10631
+ 10636 127
= 17 10637
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
imp 10635 10642
imp 10643 89
imp 10644 89
imp 10627 10645
imp 10646 89
imp 10647 89
imp 262 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 10656 3974
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
all 10662
+ 4869 1249
= 184 10664
imp 10665 89
all 10666
imp 10667 89
imp 10668 1752
all 10669
all 10670
s 3106
* 10672 5
s 10673
= 752 10674
imp 10675 89
all 10676
imp 10677 89
* 1 10674
+ 10679 127
= 17 10680
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 10678 10685
imp 10686 89
imp 10687 89
imp 10671 10688
imp 10689 89
imp 10690 89
imp 262 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10699 2076
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
spec 2085 2337 4363
spec 10707 142 10708
+ 3623 650
= 10710 0
imp 10711 1415
= 64 10434
imp 10713 89
imp 4794 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10711 89
imp 10720 3877
imp 3871 10721
imp 10722 89
imp 10719 10723
imp 10724 89
imp 10725 89
imp 10712 10726
imp 10727 89
imp 10728 89
imp 4778 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
imp 2553 10734
imp 10735 4819
imp 10736 89
imp 10737 89
all 10738
= 10434 0
imp 10740 1415
+ 3615 1296
= 64 10742
imp 10743 89
imp 1057 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 10740 89
imp 10750 1482
imp 1480 10751
imp 10752 89
imp 10749 10753
imp 10754 89
imp 10755 89
imp 10741 10756
imp 10757 89
imp 10758 89
imp 1467 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 2009 10764
imp 10765 2032
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
+ 2657 386
spec 2038 10771 4363
spec 10770 282 10772
= 127 17
= 142 1
= 13 127
imp 10699 4103
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
+ 4947 1511
= 184 10782
imp 10783 89
all 10784
imp 10785 89
imp 10786 1752
all 10787
all 10788
s 10620
* 10790 5
s 10791
= 752 10792
imp 10793 89
all 10794
imp 10795 89
* 1 10792
+ 10797 127
= 17 10798
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
imp 10796 10803
imp 10804 89
imp 10805 89
imp 10789 10806
imp 10807 89
imp 10808 89
imp 262 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
imp 10817 5327
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
imp 4982 4353
imp 10823 89
imp 10824 89
all 10825
imp 10826 89
imp 10827 2351
imp 10822 10828
+ 5032 2563
= 184 10830
imp 10831 89
all 10832
imp 10833 89
imp 10834 1752
all 10835
all 10836
s 10664
* 10838 5
s 10839
= 752 10840
imp 10841 89
all 10842
imp 10843 89
* 1 10840
+ 10845 127
= 17 10846
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 10844 10851
imp 10852 89
imp 10853 89
imp 10837 10854
imp 10855 89
imp 10856 89
imp 262 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 10865 5151
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
imp 7024 119
imp 10870 10871
all 10872
= 3330 606
imp 10874 89
all 10875
imp 10876 89
= 3330 650
imp 10878 89
all 10879
imp 10880 89
= 4376 876
imp 10882 89
all 10883
imp 10884 89
= 4376 5
imp 10886 89
all 10887
imp 10888 89
imp 10889 10889
imp 10885 10890
= 8655 17
imp 10892 89
all 10893
imp 10894 89
= 8655 5
imp 10896 89
all 10897
imp 10898 89
imp 123 10899
imp 10895 10900
all 10901
spec 140 648 4363
spec 10902 648 10903
spec 10891 599 10904
spec 107 648 4363
mp 10881 10905 10906
+ 10320 1
= 10908 606
imp 10909 89
all 10910
imp 10911 89
= 3330 10320
imp 10913 89
all 10914
imp 10915 89
= 4376 4552
imp 10917 89
all 10918
imp 10919 89
+ 4552 1
= 10921 5
imp 10922 89
all 10923
imp 10924 89
imp 10925 10889
imp 10920 10926
spec 10902 887 10903
spec 10927 599 10928
spec 117 648 4363
mp 10916 10929 10930
mp 10912 10931 4363
mp 10877 10907 10932
mp 10877 4363 10933
spec 10873 5 10934
spec 10829 17 10935
mp 10781 10936 4363
mp 4946 10937 4363
subst 2003 5 17 10938 7479
= 128 127
imp 5427 10744
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10750 4082
imp 4076 10946
imp 10947 89
imp 10945 10948
imp 10949 89
imp 10950 89
imp 10741 10951
imp 10952 89
imp 10953 89
imp 5413 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
imp 4030 10959
imp 10960 5449
imp 10961 89
imp 10962 206
= 319 650
imp 10964 89
all 10965
imp 10966 89
= 7 777
imp 10968 89
all 10969
imp 10970 89
+ 3615 17
= 10972 0
imp 10973 1415
+ 3105 127
= 64 10975
imp 10976 89
imp 5555 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10973 89
imp 10983 4290
imp 4284 10984
imp 10985 89
imp 10982 10986
imp 10987 89
imp 10988 89
imp 10974 10989
imp 10990 89
imp 10991 89
imp 5539 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 4238 10997
imp 10998 5580
imp 10999 89
imp 11000 206
all 11001
imp 10971 11002
imp 332 11003
* 1249 127
+ 11005 17
= 11006 0
imp 11007 1415
* 1511 142
+ 11009 127
= 64 11010
imp 11011 89
imp 5805 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 11007 89
imp 11018 5130
imp 5124 11019
imp 11020 89
imp 11017 11021
imp 11022 89
imp 11023 89
imp 11008 11024
imp 11025 89
imp 11026 89
imp 5789 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 5078 11032
imp 11033 5830
imp 11034 89
imp 11035 206
all 11036
imp 7120 11037
imp 332 11038
all 11039
spec 3103 599 4363
spec 11040 282 11041
spec 11004 648 11042
spec 323 142 4363
mp 10967 11043 11044
mp 10912 11045 4363
spec 10963 1 11046
mp 10737 11047 4363
subst 3608 1 0 11048 7649
subst 10940 0 1 11049 8428
subst 10776 17 5 10939 11050
+ 3623 282
s 11052
= 11053 0
imp 11054 1415
= 64 3116
imp 11056 89
imp 4794 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
imp 11054 89
imp 11063 3877
imp 3871 11064
imp 11065 89
imp 11062 11066
imp 11067 89
imp 11068 89
imp 11055 11069
imp 11070 89
imp 11071 89
imp 4778 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 2553 11077
imp 11078 4819
imp 11079 89
= 184 10838
imp 11081 89
all 11082
imp 11083 89
imp 11084 1752
all 11085
all 11086
s 10672
* 11088 5
s 11089
= 752 11090
imp 11091 89
all 11092
imp 11093 89
* 1 11090
+ 11095 127
= 17 11096
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
imp 11094 11101
imp 11102 89
imp 11103 89
imp 11087 11104
imp 11105 89
imp 11106 89
imp 262 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11115 5285
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
s 10782
= 184 11121
imp 11122 89
all 11123
imp 11124 89
imp 11125 1752
all 11126
all 11127
s 10790
* 11129 5
s 11130
= 752 11131
imp 11132 89
all 11133
imp 11134 89
* 1 11131
+ 11136 127
= 17 11137
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
imp 11135 11142
imp 11143 89
imp 11144 89
imp 11128 11145
imp 11146 89
imp 11147 89
imp 262 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11156 5407
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
= 3116 0
imp 11162 1415
= 64 10629
imp 11164 89
imp 5427 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11162 89
imp 11171 4082
imp 4076 11172
imp 11173 89
imp 11170 11174
imp 11175 89
imp 11176 89
imp 11163 11177
imp 11178 89
imp 11179 89
imp 5413 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 4030 11185
imp 11186 5449
imp 11187 89
imp 11188 5452
imp 11161 11189
imp 10822 11190
imp 10865 5492
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
s 10830
= 184 11197
imp 11198 89
all 11199
imp 11200 89
imp 11201 1752
all 11202
all 11203
s 10838
* 11205 5
s 11206
= 752 11207
imp 11208 89
all 11209
imp 11210 89
* 1 11207
+ 11212 127
= 17 11213
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 11211 11218
imp 11219 89
imp 11220 89
imp 11204 11221
imp 11222 89
imp 11223 89
imp 262 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 11232 5151
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
= 10629 0
imp 11238 1415
= 64 10672
imp 11240 89
imp 5555 11241
imp 11242 89
imp 11243 89
all 11244
imp 11245 89
imp 11238 89
imp 11247 4290
imp 4284 11248
imp 11249 89
imp 11246 11250
imp 11251 89
imp 11252 89
imp 11239 11253
imp 11254 89
imp 11255 89
imp 5539 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 4238 11261
imp 11262 5580
imp 11263 89
imp 11264 5583
imp 11237 11265
imp 11196 11266
all 11267
+ 6401 3832
= 184 11269
imp 11270 89
all 11271
imp 11272 89
imp 11273 1752
all 11274
all 11275
* 11121 5
s 11277
= 752 11278
imp 11279 89
all 11280
imp 11281 89
* 1 11278
+ 11283 127
= 17 11284
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
imp 11282 11289
imp 11290 89
imp 11291 89
imp 11276 11292
imp 11293 89
imp 11294 89
imp 262 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 5705
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
s 11269
= 184 11309
imp 11310 89
all 11311
imp 11312 89
imp 11313 1752
all 11314
all 11315
s 11121
* 11317 5
s 11318
= 752 11319
imp 11320 89
all 11321
imp 11322 89
* 1 11319
+ 11324 127
= 17 11325
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
imp 11323 11330
imp 11331 89
imp 11332 89
imp 11316 11333
imp 11334 89
imp 11335 89
imp 262 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 5783
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
= 10672 0
imp 11350 1415
= 64 10790
imp 11352 89
imp 5805 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11350 89
imp 11359 5130
imp 5124 11360
imp 11361 89
imp 11358 11362
imp 11363 89
imp 11364 89
imp 11351 11365
imp 11366 89
imp 11367 89
imp 5789 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 5078 11373
imp 11374 5830
imp 11375 89
imp 11376 3045
imp 11349 11377
imp 11308 11378
all 11379
all 11380
+ 7121 4037
= 184 11382
imp 11383 89
all 11384
imp 11385 89
imp 11386 1752
all 11387
all 11388
* 11197 5
s 11390
= 752 11391
imp 11392 89
all 11393
imp 11394 89
* 1 11391
+ 11396 127
= 17 11397
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
imp 11395 11402
imp 11403 89
imp 11404 89
imp 11389 11405
imp 11406 89
imp 11407 89
imp 262 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11416 2947
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
s 11382
= 184 11422
imp 11423 89
all 11424
imp 11425 89
imp 11426 1752
all 11427
all 11428
s 11197
* 11430 5
s 11431
= 752 11432
imp 11433 89
all 11434
imp 11435 89
* 1 11432
+ 11437 127
= 17 11438
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11436 11443
imp 11444 89
imp 11445 89
imp 11429 11446
imp 11447 89
imp 11448 89
imp 262 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11457 3010
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
= 10790 0
imp 11463 1415
= 64 10838
imp 11465 89
imp 1279 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11463 89
imp 11472 1288
imp 1248 11473
imp 11474 89
imp 11471 11475
imp 11476 89
imp 11477 89
imp 11464 11478
imp 11479 89
imp 11480 89
imp 1640 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 1844 11486
imp 11487 3042
imp 11488 89
imp 11489 3045
imp 11462 11490
imp 11421 11491
all 11492
all 11493
all 11494
+ 2698 142
spec 3052 11496 4363
spec 11495 599 11497
spec 11381 5 11498
spec 11268 127 11499
spec 11191 1 11500
mp 10781 11501 4363
imp 1939 5407
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
+ 2698 648
s 11496
= 10710 1
* 282 599
+ 142 11511
+ 51 11512
= 1 11053
= 11053 1
+ 11512 51
* 599 606
+ 282 11517
+ 11518 51
= 11519 1
+ 51 11511
+ 142 11521
spec 7712 11511 7718
+ 11511 51
+ 142 11524
+ 11517 51
+ 282 11526
= 11527 1344
+ 11517 1
+ 1 11517
= 11529 11530
spec 15 11511 4363
spec 11531 51 11532
refl 11525
law 11534
subst 11528 11524 11521 11533 11535
+ 11518 1
+ 282 11529
= 11537 11538
+ 6093 1
= 11540 7713
all 11541
spec 23 142 4363
spec 11542 11511 11543
spec 11539 51 11544
subst 11520 11525 11522 11536 11545
subst 11520 11522 11513 11523 11546
s 11512
= 1 11519
+ 11512 0
s 11550
+ 11518 0
s 11552
= 11553 208
add0 11512
law 11555
refl 11551
law 11557
subst 11554 11550 11512 11556 11558
addS 11512 0
law 11560
subst 11520 11551 11548 11559 11561
refl 11516
law 11563
subst 11549 11516 11548 11562 11564
= 11053 208
= 11052 1
+ 11511 142
spec 11531 142 11532
= 11052 6088
= 2601 8233
spec 66 599 4363
spec 11571 282 11572
refl 11496
law 11574
subst 11570 2698 11511 11573 11575
subst 11567 11568 11512 11569 11576
refl 11509
law 11578
subst 11566 11496 11512 11577 11579
subst 11515 11548 11516 11565 11580
subst 11515 11516 11513 11547 11581
subst 11514 11509 11513 11582 11579
+ 11511 7662
+ 11517 5969
= 11585 1
+ 51 11568
+ 11517 282
+ 51 11588
= 11589 319
refl 11587
law 11591
subst 11590 11568 11512 11569 11592
+ 11517 319
+ 51 11529
= 11594 11595
+ 4377 8
+ 4377 1
+ 5 11598
= 11597 11599
all 11600
spec 34 11511 4363
spec 11601 51 11602
spec 11596 142 11603
subst 11586 11587 11513 11593 11604
+ 11511 648
+ 11517 650
= 11607 11529
= 650 1
= 1 6012
= 6012 1
+ 142 0
s 11612
= 6020 208
add0 142
law 11615
refl 11613
law 11617
subst 11614 11612 142 11616 11618
addS 142 0
law 11620
subst 11611 11613 648 11619 11621
refl 7651
law 11623
subst 11610 7651 648 11622 11624
subst 11609 7651 7662 7678 11625
refl 11606
law 11627
subst 11608 648 7662 11626 11628
+ 1 650
= 10710 11630
refl 11508
law 11632
subst 11631 2698 11511 11573 11633
subst 11510 11606 11584 11629 11634
subst 11510 11584 11513 11605 11635
subst 11510 11513 11509 11583 11636
subst 11507 11508 11509 11637 4363
mp 11120 11502 11638
subst 4179 11508 11509 11637 4363
mp 11080 11639 11640
subst 10775 8 17 11051 11641
mp 10774 4363 11642
intro 11643
gen 11644
mp 10739 10773 11645
intro 11646
dne 11647
mp 37 4363 11648
intro 11649
gen 11650
mp 10663 10709 11651
intro 11652
dne 11653
intro 11654
intro 11655
gen 11656
gen 11657
intro 11658
intro 11659
gen 11660
mp 10473 10619 11661
gen 11662
gen 11663
mp 3239 10419 11664
intro 11665
= 341 532
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
= 59 2337
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
= 3072 0
imp 11677 1415
= 64 11496
imp 11679 89
imp 1057 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
imp 11677 89
imp 11686 1482
imp 1480 11687
imp 11688 89
imp 11685 11689
imp 11690 89
imp 11691 89
imp 11678 11692
imp 11693 89
imp 11694 89
imp 1467 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 2009 11700
imp 11701 2032
imp 11702 89
imp 11703 206
all 11704
imp 11676 11705
spec 3064 2112 4363
spec 11706 17 11707
spec 196 1 4363
imp 722 201
imp 2393 11710
= 752 17
imp 11712 89
all 11713
imp 11714 89
= 752 5
imp 11716 89
all 11717
imp 11718 89
imp 123 11719
imp 11715 11720
all 11721
spec 140 208 4363
spec 11722 17 11723
spec 11711 1 11724
mp 510 11725 4363
imp 207 722
imp 1432 11727
spec 3068 17 4363
spec 11728 1 11729
= 341 436
imp 11731 89
all 11732
imp 11733 89
= 1428 2336
imp 11735 89
all 11736
imp 11737 89
+ 2336 5
= 1428 11739
imp 11740 89
all 11741
imp 11742 89
imp 11743 1432
imp 11738 11744
= 1283 18
imp 11746 89
all 11747
imp 11748 89
imp 11749 1287
imp 1391 11750
all 11751
spec 2191 17 4363
spec 11752 69 11753
spec 11745 1 11754
= 69 69
spec 11732 5 4363
refl 69
law 11758
mp 11756 11757 11759
intro 11760
mp 11734 11755 11761
mp 11670 11762 4363
mp 931 11730 11763
spec 7616 1 7617
mp 332 11765 4363
subst 3608 1 0 4363 7649
mp 7614 11766 11767
intro 11768
mp 207 11764 11769
mp 136 11726 11770
mp 195 11709 11771
intro 11772
mp 11671 11708 11773
intro 11774
intro 11775
gen 11776
gen 11777
gen 11778
mp 3104 11666 11779
intro 11780
+ 163 1
= 11782 17
imp 11783 89
all 11784
imp 11785 89
= 128 163
imp 11787 89
all 11788
imp 11789 89
= 143 161
imp 11791 89
all 11792
imp 11793 89
= 162 5
imp 11795 89
all 11796
imp 11797 89
imp 11798 722
imp 11794 11799
= 1344 17
imp 11801 89
all 11802
imp 11803 89
= 1344 5
imp 11805 89
all 11806
imp 11807 89
imp 123 11808
imp 11804 11809
all 11810
spec 140 17 4363
spec 11811 70 11812
spec 11800 5 11813
= 143 2242
imp 11815 89
all 11816
imp 11817 89
imp 332 11818
spec 362 17 4363
spec 11819 1 11820
spec 9906 1 9907
spec 112 1 4363
mp 112 11822 11823
subst 206 0 1 4363 9912
mp 206 4363 11825
intro 11826
mp 7615 11824 11827
mp 332 11821 11828
mp 11790 11814 11829
= 163 1
imp 11831 11798
spec 125 70 4363
spec 11832 5 11833
mp 924 11834 4363
mp 11786 11830 11835
intro 11836
= 163 341
refl 70
law 11839
subst 11838 1 0 4363 11840
subst 11831 4697 0 4699 11841
= 1 163
subst 11843 70 5 4363 11840
subst 2351 70 0 11842 11844
mp 1415 4363 11845
intro 11846
mp 207 11837 11847
mp 132 4363 11848
intro 11849
gen 11850
mp 926 4363 11851
intro 11852
dne 11853
intro 11854
intro 11855
gen 11856
gen 11857
mp 3069 11781 11858
intro 11859
mp 2031 4363 4363
intro 11861
intro 11862
mp 2033 4363 11863
intro 11864
dne 11865
mp 2030 11866 4363
mp 206 4363 11867
intro 11868
imp 1725 206
= 70 127
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 1279 1418
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 1234 1288
imp 1248 11881
imp 11882 89
imp 11880 11883
imp 11884 89
imp 11885 89
imp 1417 11886
imp 11887 89
imp 11888 89
imp 1640 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 11894 206
all 11895
imp 1482 11896
spec 3058 5 4363
spec 11897 17 11898
mp 11875 11899 4363
spec 11870 1 11900
mp 2029 4363 4363
intro 11902
intro 11903
mp 2033 4363 11904
intro 11905
dne 11906
mp 2009 11907 4363
mp 2028 11901 11908
mp 206 4363 11909
intro 11910
mp 2030 11869 11911
intro 11912
dne 11913
intro 11914
gen 11915
intro 11916
gen 11917
gen 11918
mp 3065 11860 11919
intro 11920
imp 1414 1468
imp 1233 1468
imp 266 1115
all 11924
all 11925
imp 11926 968
imp 11927 89
imp 11928 89
imp 262 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
= 1058 127
imp 11938 89
imp 11937 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 2268 89
imp 1234 11945
imp 1427 11946
imp 11947 89
imp 11944 11948
imp 11949 89
imp 11950 89
imp 11923 11951
imp 11952 89
imp 11953 89
imp 11922 11954
imp 11955 89
imp 1348 1468
imp 1350 1468
imp 266 1265
all 11959
all 11960
imp 11961 968
imp 11962 89
imp 11963 89
imp 262 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11972 1620
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 11977 1628
imp 11978 89
imp 11979 89
imp 11958 11980
imp 11981 89
imp 11982 89
imp 11957 11983
imp 11984 89
imp 11985 1233
imp 1403 11986
= 1058 599
imp 11988 89
imp 3531 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
= 2601 127
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
imp 2555 11999
imp 2542 12000
imp 12001 89
imp 11994 12002
imp 12003 89
imp 12004 89
imp 10142 12005
imp 12006 89
imp 12007 89
imp 3517 12008
imp 12009 89
= 142 5
imp 3393 12011
imp 12010 12012
all 12013
all 12014
imp 5369 1350
= 1058 606
imp 12017 89
imp 9056 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
= 3872 127
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
imp 8820 12028
imp 3871 12029
imp 12030 89
imp 12023 12031
imp 12032 89
imp 12033 89
imp 12016 12034
imp 12035 89
imp 12036 89
imp 9040 12037
imp 12038 89
imp 8831 1610
imp 12039 12040
all 12041
all 12042
all 12043
imp 4067 1543
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 1553 9403
imp 4076 12050
imp 12051 89
imp 12049 12052
imp 12053 89
imp 12054 89
imp 1510 12055
imp 12056 89
imp 12057 89
imp 4036 12058
imp 12059 89
imp 5427 1588
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 1553 4082
imp 4076 12066
imp 12067 89
imp 12065 12068
imp 12069 89
imp 12070 89
imp 1572 12071
imp 12072 89
imp 12073 89
imp 5413 12074
imp 12075 89
imp 12076 1610
imp 12060 12077
all 12078
all 12079
all 12080
all 12081
spec 1617 127 4363
spec 12082 17 12083
spec 12044 5 12084
spec 12015 1 12085
spec 1613 0 12086
spec 11987 17 12087
mp 1444 12088 4363
intro 9912
mp 11922 4363 12090
mp 11923 4363 12090
imp 266 1027
all 12093
all 12094
imp 12095 306
imp 12096 89
imp 12097 89
imp 262 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
* 51 17
= 12107 17
imp 12108 89
imp 12106 12109
imp 12110 89
spec 11942 51 4363
spec 317 127 4363
mp 12106 4363 12113
spec 56 17 4363
mp 12108 12114 12115
intro 12116
mp 12111 12112 12117
intro 12118
mp 11944 4363 12119
intro 4363
intro 12121
mp 11947 12120 12122
intro 12123
mp 11950 12092 12124
intro 12125
mp 11953 12091 12126
intro 12127
mp 11956 12089 12128
mp 1415 4363 12129
intro 12130
gen 12131
mp 1992 4363 12132
intro 12133
dne 12134
intro 12135
gen 12136
intro 12137
gen 12138
gen 12139
mp 3059 11921 12140
intro 12141
= 17 150
imp 5248 3553
imp 12144 89
imp 12145 89
all 12146
= 127 148
+ 17 142
+ 282 127
= 1 12150
spec 7676 17 7677
refl 148
law 12153
subst 12151 148 12149 12152 12154
imp 2560 2554
imp 1233 2554
imp 3710 2579
all 12158
all 12159
imp 12160 3729
imp 12161 89
imp 12162 89
imp 262 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 12171 1418
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 1234 2642
imp 2542 12177
imp 12178 89
imp 12176 12179
imp 12180 89
imp 12181 89
imp 12157 12182
imp 12183 89
imp 12184 89
imp 12156 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 2833 12190
imp 2835 1509
imp 12192 89
imp 12191 12193
imp 12194 89
imp 4824 1350
imp 2593 4827
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
imp 4833 2642
imp 2542 12202
imp 12203 89
imp 12201 12204
imp 12205 89
imp 12206 89
imp 12196 12207
imp 12208 89
imp 12209 89
imp 2561 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 2833 12215
imp 12216 2837
imp 12217 89
* 1296 17
= 12219 0
imp 12220 1509
* 2871 127
= 64 12222
imp 12223 89
imp 3531 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 12220 89
imp 12230 2642
imp 2542 12231
imp 12232 89
imp 12229 12233
imp 12234 89
imp 12235 89
imp 12221 12236
imp 12237 89
imp 12238 89
imp 3517 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 2833 12244
imp 12245 3550
imp 12246 89
= 12222 0
imp 12248 2554
* 3479 142
= 64 12250
imp 12251 89
imp 3862 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 12248 89
imp 12258 3877
imp 3871 12259
imp 12260 89
imp 12257 12261
imp 12262 89
imp 12263 89
imp 12249 12264
imp 12265 89
imp 12266 89
imp 3830 12267
imp 12268 89
imp 12269 89
all 12270
imp 12271 89
imp 2553 12272
imp 12273 3895
imp 12274 89
imp 3829 1509
imp 5540 1509
imp 2867 3848
all 12278
all 12279
imp 12280 2887
imp 12281 89
imp 12282 89
imp 262 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12291 5557
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
imp 5563 3877
imp 3871 12297
imp 12298 89
imp 12296 12299
imp 12300 89
imp 12301 89
imp 12277 12302
imp 12303 89
imp 12304 89
imp 12276 12305
imp 12306 89
imp 12307 89
all 12308
imp 12309 89
imp 2553 12310
imp 3893 1350
imp 12312 89
imp 12311 12313
imp 12314 89
imp 4794 1620
imp 12316 89
imp 12317 89
all 12318
imp 12319 89
imp 1387 3877
imp 3871 12321
imp 12322 89
imp 12320 12323
imp 12324 89
imp 12325 89
imp 1641 12326
imp 12327 89
imp 12328 89
imp 4778 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 2553 12334
imp 12335 4819
imp 12336 89
= 142 128
imp 12337 12338
imp 12315 12339
imp 12275 12340
= 12250 0
imp 12342 5369
* 2953 282
= 64 12344
imp 12345 89
imp 6161 12346
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 12342 89
imp 12352 4082
imp 4076 12353
imp 12354 89
imp 12351 12355
imp 12356 89
imp 12357 89
imp 12343 12358
imp 12359 89
imp 12360 89
imp 6147 12361
imp 12362 89
imp 12363 89
all 12364
imp 12365 89
imp 4030 12366
imp 12367 6180
imp 12368 89
imp 5790 1233
imp 4158 5807
imp 12371 89
imp 12372 89
all 12373
imp 12374 89
imp 5813 4082
imp 4076 12376
imp 12377 89
imp 12375 12378
imp 12379 89
imp 12380 89
imp 12370 12381
imp 12382 89
imp 12383 89
imp 4144 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 4030 12389
imp 12390 4177
imp 12391 89
imp 12076 89
all 12393
imp 12394 89
imp 4030 12395
imp 12396 5449
imp 12397 89
= 282 8
imp 12398 12399
imp 12392 12400
imp 12369 12401
all 12402
= 12344 0
imp 12404 1350
* 4116 599
= 64 12406
imp 12407 89
imp 4275 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12404 89
imp 12414 4290
imp 4284 12415
imp 12416 89
imp 12413 12417
imp 12418 89
imp 12419 89
imp 12405 12420
imp 12421 89
imp 12422 89
imp 4244 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 4238 12428
imp 12429 4308
imp 12430 89
imp 5918 1233
imp 4331 5921
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
imp 5927 4290
imp 4284 12438
imp 12439 89
imp 12437 12440
imp 12441 89
imp 12442 89
imp 12432 12443
imp 12444 89
imp 12445 89
imp 4317 12446
imp 12447 89
imp 12448 89
all 12449
imp 12450 89
imp 4238 12451
imp 12452 4350
imp 12453 89
imp 4238 8954
imp 12455 5580
imp 12456 89
imp 12457 2810
imp 12454 12458
imp 12431 12459
all 12460
all 12461
* 4116 142
= 12463 0
imp 12464 1350
* 5333 282
= 64 12466
imp 12467 89
imp 5115 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
imp 12464 89
imp 12474 5130
imp 5124 12475
imp 12476 89
imp 12473 12477
imp 12478 89
imp 12479 89
imp 12465 12480
imp 12481 89
imp 12482 89
imp 5084 12483
imp 12484 89
imp 12485 89
all 12486
imp 12487 89
imp 5078 12488
imp 12489 5148
imp 12490 89
= 4116 0
imp 12492 1233
= 64 5333
imp 12494 89
imp 5171 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 12492 89
imp 12501 5130
imp 5124 12502
imp 12503 89
imp 12500 12504
imp 12505 89
imp 12506 89
imp 12493 12507
imp 12508 89
imp 12509 89
imp 5157 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 5078 12515
imp 12516 5190
imp 12517 89
imp 5805 1588
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 1553 5130
imp 5124 12524
imp 12525 89
imp 12523 12526
imp 12527 89
imp 12528 89
imp 1572 12529
imp 12530 89
imp 12531 89
imp 5789 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 5078 12537
imp 12538 5830
imp 12539 89
imp 12540 2810
imp 12518 12541
imp 12491 12542
all 12543
all 12544
all 12545
imp 207 12546
imp 4833 12547
imp 5761 2737
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
imp 2706 5684
imp 5678 12554
imp 12555 89
imp 12553 12556
imp 12557 89
imp 12558 89
imp 2735 12559
imp 12560 89
imp 12561 89
imp 5747 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
imp 5632 12567
imp 12568 5780
imp 12569 89
imp 7082 2759
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 2555 5684
imp 5678 12576
imp 12577 89
imp 12575 12578
imp 12579 89
imp 12580 89
imp 2757 12581
imp 12582 89
imp 12583 89
imp 7068 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 5632 12589
imp 12590 7101
imp 12591 89
imp 5632 9307
imp 12593 6688
imp 12594 89
imp 12595 2810
imp 12592 12596
imp 12570 12597
all 12598
all 12599
all 12600
imp 207 12601
imp 1854 12602
all 12603
spec 2859 282 4363
spec 12604 876 12605
spec 12548 5 12606
mp 4802 12607 7626
= 0 5
spec 7616 5 7617
= 649 3715
imp 12611 89
all 12612
imp 12613 89
+ 3720 142
= 17 12615
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 12614 12620
imp 12621 89
imp 12622 89
imp 3713 12623
imp 12624 89
imp 12625 89
imp 262 12626
imp 12627 89
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
imp 3937 332
spec 2862 599 4363
spec 12635 5 12636
mp 12634 12637 4363
mp 328 12610 12638
subst 2003 5 0 4363 7479
mp 12609 12639 12640
intro 12641
mp 1854 12608 12642
spec 12462 127 12643
spec 12403 17 12644
spec 12341 142 12645
s 12250
+ 12647 1
= 12648 5223
imp 12649 89
all 12650
imp 12651 89
+ 5228 12250
= 17 12653
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
imp 12652 12658
imp 12659 89
imp 12660 89
imp 5220 12661
imp 12662 89
imp 12663 89
imp 262 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
= 649 5343
imp 12673 89
all 12674
imp 12675 89
+ 5348 142
= 17 12677
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
imp 12676 12682
imp 12683 89
imp 12684 89
imp 5340 12685
imp 12686 89
imp 12687 89
imp 262 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
imp 5368 119
imp 12696 12697
= 649 5508
imp 12699 89
all 12700
imp 12701 89
+ 5513 142
= 17 12703
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
imp 12702 12708
imp 12709 89
imp 12710 89
imp 5505 12711
imp 12712 89
imp 12713 89
imp 262 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 5533 119
imp 12722 12723
all 12724
spec 1822 876 4363
spec 12725 1 12726
spec 12698 1184 12727
mp 5248 12728 4363
* 2953 127
s 12730
+ 12731 1
= 12732 5343
imp 12733 89
all 12734
imp 12735 89
+ 5348 12730
= 17 12737
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
imp 12736 12742
imp 12743 89
imp 12744 89
imp 5340 12745
imp 12746 89
imp 12747 89
imp 262 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 3937 12756
spec 1968 599 4363
spec 12757 5 12758
mp 12634 12759 4363
mp 12672 12729 12760
subst 3897 1 1184 12761 4363
mp 12247 12646 12762
mp 12218 12763 4363
mp 12195 12764 4363
subst 10775 12149 148 12155 12765
intro 12766
mp 3552 4363 4363
intro 12768
intro 12769
mp 12144 4363 12770
intro 12771
dne 12772
mp 3552 12767 12773
intro 12774
mp 5248 4363 4363
intro 12776
intro 12777
mp 12144 4363 12778
intro 12779
dne 12780
mp 5248 12775 12781
intro 12782
mp 12145 12783 4363
mp 12148 4363 12784
intro 12785
gen 12786
mp 12147 4363 12787
intro 12788
dne 12789
intro 12790
mp 2946 4363 4363
intro 12792
intro 12793
mp 2948 4363 12794
intro 12795
dne 12796
mp 2946 12791 12797
intro 12798
mp 2898 4363 4363
intro 12800
intro 12801
mp 2948 4363 12802
intro 12803
dne 12804
mp 2898 12799 12805
intro 12806
mp 2949 12807 4363
mp 12143 4363 12808
intro 12809
gen 12810
mp 2951 4363 12811
intro 12812
dne 12813
intro 12814
intro 12815
intro 12816
gen 12817
gen 12818
gen 12819
gen 12820
gen 12821
mp 3053 12142 12822
intro 12823
imp 1782 332
all 12825
imp 2862 12826
all 12827
imp 1766 332
all 12829
ind 2862
spec 1767 1 4363
mp 1766 12832 4363
subst 3608 1 51 12833 7649
spec 323 0 4363
subst 332 51 1 12834 12835
intro 12836
gen 12837
mp 12830 12831 12838
imp 10316 1752
all 12840
all 12841
imp 12842 10336
imp 12843 89
imp 12844 89
imp 262 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
all 12851
imp 12852 89
= 5 391
imp 12854 89
imp 2053 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
imp 12853 12860
spec 1806 5 4363
spec 12861 1 12862
mp 1782 12863 4363
subst 2003 5 1797 4363 7479
= 319 386
imp 12866 89
all 12867
imp 12868 89
= 319 648
imp 12870 89
all 12871
imp 12872 89
= 319 655
imp 12874 89
all 12875
imp 12876 89
imp 332 12877
imp 12873 12878
spec 339 183 4363
spec 12879 1 12880
spec 323 17 4363
mp 12869 12881 12882
imp 2053 332
spec 12884 1 4363
mp 1796 12885 4363
mp 332 12883 12886
subst 332 1797 5 12865 12887
intro 12888
mp 1798 4363 4363
intro 12890
intro 12891
mp 1800 4363 12892
intro 12893
dne 12894
mp 1798 12889 12895
intro 12896
mp 1796 4363 4363
intro 12898
intro 12899
mp 1800 4363 12900
intro 12901
dne 12902
mp 1796 12897 12903
intro 12904
mp 1801 12905 4363
mp 328 4363 12906
intro 12907
gen 12908
mp 1803 12864 12909
intro 12910
dne 12911
intro 12912
gen 12913
intro 12914
gen 12915
mp 12828 12839 12916
mp 2863 12824 12917
intro 12918
= 127 1
= 1 18
= 13 0
mp 2841 4363 4363
intro 12923
intro 12924
mp 2843 4363 12925
intro 12926
dne 12927
mp 2835 12928 4363
subst 2003 5 0 12929 7479
= 2 0
mp 2846 4363 4363
intro 12932
intro 12933
mp 2848 4363 12934
intro 12935
dne 12936
mp 2835 12937 4363
subst 3608 1 0 12938 7649
add0 0
law 12940
subst 12931 0 1 12939 12941
subst 12922 0 5 12930 12942
refl 8
law 12944
subst 12921 8 0 12943 12945
mp 2836 4363 4363
intro 12947
intro 12948
mp 2838 4363 12949
intro 12950
dne 12951
mp 2835 12952 4363
subst 12920 0 8 12946 12953
mp 2810 4363 12954
intro 12955
imp 8731 1509
imp 12291 8734
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
imp 8740 3877
imp 3871 12963
imp 12964 89
imp 12962 12965
imp 12966 89
imp 12967 89
imp 12957 12968
imp 12969 89
imp 12970 89
imp 12276 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 9056 8814
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 12981 8823
imp 12982 89
imp 12983 89
imp 12016 12984
imp 12985 89
imp 12986 89
imp 9040 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 4794 2759
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 2555 3877
imp 3871 12998
imp 12999 89
imp 12997 13000
imp 13001 89
imp 13002 89
imp 3380 13003
imp 13004 89
imp 13005 89
imp 4778 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
= 127 25
imp 13011 13012
imp 12992 13013
imp 12976 13014
= 3623 0
imp 13016 2554
= 64 3114
imp 13018 89
imp 5263 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
imp 13016 89
imp 13025 4082
imp 4076 13026
imp 13027 89
imp 13024 13028
imp 13029 89
imp 13030 89
imp 13017 13031
imp 13032 89
imp 13033 89
imp 5249 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 6226 1233
imp 4158 8877
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 13045 8886
imp 13046 89
imp 13047 89
imp 13040 13048
imp 13049 89
imp 13050 89
imp 4144 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
imp 5427 8814
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 8820 4082
imp 4076 13062
imp 13063 89
imp 13061 13064
imp 13065 89
imp 13066 89
imp 8812 13067
imp 13068 89
imp 13069 89
imp 5413 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
= 142 8
imp 13075 13076
imp 13056 13077
imp 13039 13078
all 13079
= 3114 0
imp 13081 1350
= 64 3615
imp 13083 89
imp 4275 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
imp 13081 89
imp 13090 4290
imp 4284 13091
imp 13092 89
imp 13089 13093
imp 13094 89
imp 13095 89
imp 13082 13096
imp 13097 89
imp 13098 89
imp 4244 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
imp 6311 1233
= 64 810
imp 13106 89
imp 4331 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 9470 4290
imp 4284 13113
imp 13114 89
imp 13112 13115
imp 13116 89
imp 13117 89
imp 13105 13118
imp 13119 89
imp 13120 89
imp 4317 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 5555 8877
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 8883 4290
imp 4284 13132
imp 13133 89
imp 13131 13134
imp 13135 89
imp 13136 89
imp 8875 13137
imp 13138 89
imp 13139 89
imp 5539 13140
imp 13141 89
imp 13142 89
all 13143
imp 13144 89
imp 13145 2810
imp 13126 13146
imp 13104 13147
all 13148
all 13149
* 810 142
= 13151 0
imp 13152 1350
* 1249 282
= 64 13154
imp 13155 89
imp 5115 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13152 89
imp 13162 5130
imp 5124 13163
imp 13164 89
imp 13161 13165
imp 13166 89
imp 13167 89
imp 13153 13168
imp 13169 89
imp 13170 89
imp 5084 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
imp 9576 1233
= 64 1249
imp 13178 89
imp 5171 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 9577 5130
imp 5124 13185
imp 13186 89
imp 13184 13187
imp 13188 89
imp 13189 89
imp 13177 13190
imp 13191 89
imp 13192 89
imp 5157 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 12537 2810
imp 13198 13199
imp 13176 13200
all 13201
all 13202
all 13203
imp 207 13204
imp 2555 13205
imp 2553 13206
imp 9307 2810
imp 12589 13208
imp 12567 13209
all 13210
all 13211
all 13212
imp 207 13213
imp 1854 13214
imp 4030 13215
all 13216
spec 2821 282 4363
spec 13217 142 13218
spec 13207 127 13219
mp 2833 13220 4363
mp 1553 13221 4363
mp 1387 13222 4363
spec 13150 17 13223
spec 13080 5 13224
spec 13015 1 13225
mp 2834 4363 4363
intro 13227
intro 13228
mp 2838 4363 13229
intro 13230
dne 13231
mp 2833 13232 4363
mp 2756 13226 13233
mp 2840 4363 4363
intro 13235
intro 13236
mp 2843 4363 13237
intro 13238
dne 13239
mp 2833 13240 4363
mp 2778 13234 13241
mp 2845 4363 4363
intro 13243
intro 13244
mp 2848 4363 13245
intro 13246
dne 13247
mp 2833 13248 4363
mp 2809 13242 13249
mp 2810 4363 13250
intro 13251
mp 2835 12956 13252
intro 13253
dne 13254
intro 13255
intro 13256
intro 13257
gen 13258
gen 13259
gen 13260
intro 13261
intro 13262
gen 13263
gen 13264
gen 13265
mp 2860 12919 13266
intro 13267
= 127 18
imp 3952 2759
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 13274 13000
imp 13275 89
imp 13276 89
imp 2757 13277
imp 13278 89
imp 13279 89
imp 3938 13280
imp 13281 89
imp 13282 89
all 13283
= 142 2654
imp 13081 1415
imp 5555 13084
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13291 13093
imp 13292 89
imp 13293 89
imp 13286 13294
imp 13295 89
imp 13296 89
imp 5539 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
= 1 6925
imp 13302 13303
imp 3829 2655
imp 8731 2655
imp 2664 3848
all 13307
all 13308
imp 13309 2685
imp 13310 89
imp 13311 89
imp 262 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
= 2697 3623
imp 13321 89
imp 13320 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
= 3872 69
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 8740 13332
imp 3871 13333
imp 13334 89
imp 13327 13335
imp 13336 89
imp 13337 89
imp 13306 13338
imp 13339 89
imp 13340 89
imp 13305 13341
imp 13342 89
= 6925 0
imp 4035 13344
imp 13016 13344
+ 1249 810
= 184 13347
imp 13348 89
all 13349
imp 13350 89
imp 13351 4053
all 13352
all 13353
+ 777 606
s 13355
* 13356 5
s 13357
= 752 13358
imp 13359 89
all 13360
imp 13361 89
* 1 13358
+ 13363 127
= 17 13364
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
imp 13362 13369
imp 13370 89
imp 13371 89
imp 13354 13372
imp 13373 89
imp 13374 89
imp 262 13375
imp 13376 89
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
all 13381
imp 13382 89
imp 13383 13019
imp 13384 89
imp 13385 89
all 13386
imp 13387 89
imp 13388 13028
imp 13389 89
imp 13390 89
imp 13346 13391
imp 13392 89
imp 13393 89
imp 13345 13394
imp 13395 89
= 3615 0
imp 13397 1415
= 64 3105
imp 13399 89
imp 5805 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13397 89
imp 13406 5130
imp 5124 13407
imp 13408 89
imp 13405 13409
imp 13410 89
imp 13411 89
imp 13398 13412
imp 13413 89
imp 13414 89
imp 5789 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
= 1 6929
imp 13420 13421
all 13422
imp 13396 13423
= 3105 0
imp 13425 1415
= 64 4711
imp 13427 89
imp 6666 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 13425 89
imp 13434 5684
imp 5678 13435
imp 13436 89
imp 13433 13437
imp 13438 89
imp 13439 89
imp 13426 13440
imp 13441 89
imp 13442 89
imp 6652 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
imp 13448 2003
all 13449
imp 13299 13450
all 13451
imp 5805 1418
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
imp 1234 5130
imp 5124 13458
imp 13459 89
imp 13457 13460
imp 13461 89
imp 13462 89
imp 1417 13463
imp 13464 89
imp 13465 89
imp 5789 13466
imp 13467 89
imp 6499 1415
imp 1011 6517
all 13470
all 13471
imp 13472 1046
imp 13473 89
imp 13474 89
imp 262 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
imp 13483 1588
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
imp 1553 6546
imp 6540 13489
imp 13490 89
imp 13488 13491
imp 13492 89
imp 13493 89
imp 1572 13494
imp 13495 89
imp 13496 89
imp 13469 13497
imp 13498 89
imp 13499 89
all 13500
imp 13501 89
imp 13502 2003
all 13503
imp 13468 13504
all 13505
all 13506
spec 2095 606 4363
spec 13507 2698 13508
spec 13452 2654 13509
spec 13424 59 13510
imp 9056 9343
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13516 9356
imp 13517 89
imp 13518 89
imp 12016 13519
imp 13520 89
imp 13521 89
imp 9040 13522
imp 13523 89
imp 6226 1509
imp 4919 9393
imp 13526 89
imp 13527 89
all 13528
imp 13529 89
imp 13530 9406
imp 13531 89
imp 13532 89
imp 13525 13533
imp 13534 89
imp 13535 89
imp 4905 13536
imp 13537 89
imp 4067 8814
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 13543 13064
imp 13544 89
imp 13545 89
imp 12016 13546
imp 13547 89
imp 13548 89
imp 4036 13549
imp 13550 89
* 1 163
= 13552 3114
imp 13553 89
imp 13383 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
= 4077 163
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
imp 13025 13564
imp 4076 13565
imp 13566 89
imp 13559 13567
imp 13568 89
imp 13569 89
imp 13346 13570
imp 13571 89
imp 13572 89
imp 13345 13573
imp 13574 89
imp 13551 13575
imp 13538 13576
imp 8820 13577
imp 8883 13578
imp 4238 13579
imp 6311 2554
= 1379 810
imp 13582 89
imp 4997 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
= 4285 17
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
imp 9470 13593
imp 4284 13594
imp 13595 89
imp 13588 13596
imp 13597 89
imp 13598 89
imp 13581 13599
imp 13600 89
imp 13601 89
imp 4983 13602
imp 13603 89
imp 5305 8877
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
imp 13609 13134
imp 13610 89
imp 13611 89
imp 13525 13612
imp 13613 89
imp 13614 89
imp 5291 13615
imp 13616 89
= 6929 0
imp 4243 13618
imp 13081 13618
+ 1511 1249
= 184 13621
imp 13622 89
all 13623
imp 13624 89
imp 13625 4261
all 13626
all 13627
s 2660
* 13629 5
s 13630
= 752 13631
imp 13632 89
all 13633
imp 13634 89
* 1 13631
+ 13636 127
= 17 13637
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
imp 13635 13642
imp 13643 89
imp 13644 89
imp 13628 13645
imp 13646 89
imp 13647 89
imp 262 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
= 2697 3615
imp 13657 89
imp 13656 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
= 4285 69
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
imp 13090 13668
imp 4284 13669
imp 13670 89
imp 13663 13671
imp 13672 89
imp 13673 89
imp 13620 13674
imp 13675 89
imp 13676 89
imp 13619 13677
imp 13678 89
imp 13617 13679
imp 13604 13680
imp 8883 13681
imp 9470 13682
imp 5078 13683
all 13684
imp 5083 5369
imp 9576 5369
imp 3907 5101
all 13688
all 13689
imp 13690 3926
imp 13691 89
imp 13692 89
imp 262 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
= 1379 1249
imp 13702 89
imp 13701 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
= 5125 17
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
imp 9577 13713
imp 5124 13714
imp 13715 89
imp 13708 13716
imp 13717 89
imp 13718 89
imp 13687 13719
imp 13720 89
imp 13721 89
imp 13686 13722
imp 13723 89
imp 5171 13107
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 9470 5130
imp 5124 13730
imp 13731 89
imp 13729 13732
imp 13733 89
imp 13734 89
imp 13105 13735
imp 13736 89
imp 13737 89
imp 5157 13738
imp 13739 89
= 8545 0
imp 5083 13741
imp 13397 13741
+ 2563 777
= 184 13744
imp 13745 89
all 13746
imp 13747 89
imp 13748 5101
all 13749
all 13750
+ 1249 599
s 13752
* 13753 5
s 13754
= 752 13755
imp 13756 89
all 13757
imp 13758 89
* 1 13755
+ 13760 127
= 17 13761
imp 13762 89
all 13763
imp 13764 89
imp 13765 89
imp 13759 13766
imp 13767 89
imp 13768 89
imp 13751 13769
imp 13770 89
imp 13771 89
imp 262 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
= 2697 3105
imp 13781 89
imp 13780 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
= 5125 69
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
imp 13406 13792
imp 5124 13793
imp 13794 89
imp 13787 13795
imp 13796 89
imp 13797 89
imp 13743 13798
imp 13799 89
imp 13800 89
imp 13742 13801
imp 13802 89
imp 13740 13803
imp 13724 13804
imp 9470 13805
imp 9577 13806
imp 5632 13807
all 13808
all 13809
= 1249 0
imp 13811 89
imp 13811 1350
= 1379 1511
imp 13814 89
imp 5761 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
= 5679 17
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
imp 13812 13825
imp 5678 13826
imp 13827 89
imp 13820 13828
imp 13829 89
imp 13830 89
imp 13813 13831
imp 13832 89
imp 13833 89
imp 5747 13834
imp 13835 89
imp 7082 13179
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 9577 5684
imp 5678 13842
imp 13843 89
imp 13841 13844
imp 13845 89
imp 13846 89
imp 13177 13847
imp 13848 89
imp 13849 89
imp 7068 13850
imp 13851 89
imp 5637 2655
imp 13425 2655
imp 2664 5655
all 13855
all 13856
imp 13857 2685
imp 13858 89
imp 13859 89
imp 262 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
= 2697 4711
imp 13869 89
imp 13868 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
= 5679 69
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 13434 13880
imp 5678 13881
imp 13882 89
imp 13875 13883
imp 13884 89
imp 13885 89
imp 13854 13886
imp 13887 89
imp 13888 89
imp 13853 13889
imp 13890 89
imp 13852 13891
imp 13836 13892
imp 9577 13893
imp 13812 13894
imp 6494 13895
all 13896
all 13897
all 13898
= 1511 0
imp 13900 89
imp 13900 1350
= 1379 2563
imp 13903 89
imp 6624 13904
imp 13905 89
imp 13906 89
all 13907
imp 13908 89
= 6541 17
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 13901 13914
imp 6540 13915
imp 13916 89
imp 13909 13917
imp 13918 89
imp 13919 89
imp 13902 13920
imp 13921 89
imp 13922 89
imp 6610 13923
imp 13924 89
imp 7213 1588
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
imp 13930 13491
imp 13931 89
imp 13932 89
imp 1673 13933
imp 13934 89
imp 13935 89
imp 7199 13936
imp 13937 89
imp 6499 2655
= 11009 0
imp 13940 2655
imp 2664 6517
all 13942
all 13943
imp 13944 2685
imp 13945 89
imp 13946 89
imp 262 13947
imp 13948 89
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
* 2563 282
= 2697 13956
imp 13957 89
imp 13955 13958
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
imp 13940 89
= 6541 69
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
imp 13964 13969
imp 6540 13970
imp 13971 89
imp 13963 13972
imp 13973 89
imp 13974 89
imp 13941 13975
imp 13976 89
imp 13977 89
imp 13939 13978
imp 13979 89
imp 13938 13980
imp 13925 13981
imp 1553 13982
imp 13901 13983
imp 7299 13984
all 13985
all 13986
all 13987
all 13988
= 59 4245
imp 13990 89
all 13991
imp 13992 89
= 1 4037
imp 1664 13994
imp 13993 13995
all 13996
imp 13997 89
imp 7345 13998
imp 13999 89
imp 7336 2595
imp 14001 89
imp 14002 89
all 14003
imp 14004 89
= 7346 17
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
imp 2555 14010
imp 7345 14011
imp 14012 89
imp 14005 14013
imp 14014 89
imp 14015 89
imp 2562 14016
imp 14017 89
imp 14018 89
imp 7305 14019
imp 14020 89
imp 7427 1588
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 1553 7351
imp 7345 14027
imp 14028 89
imp 14026 14029
imp 14030 89
imp 14031 89
imp 1673 14032
imp 14033 89
imp 14034 89
imp 7413 14035
imp 14036 89
imp 7304 2655
imp 2664 7322
all 14039
all 14040
imp 14041 2685
imp 14042 89
imp 14043 89
imp 262 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14052 2700
imp 14053 89
imp 14054 89
all 14055
imp 14056 89
= 7346 69
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
imp 2706 14062
imp 7345 14063
imp 14064 89
imp 14057 14065
imp 14066 89
imp 14067 89
imp 2659 14068
imp 14069 89
imp 14070 89
imp 14038 14071
imp 14072 89
imp 14037 14073
imp 14021 14074
imp 1553 14075
imp 2555 14076
imp 14000 14077
all 14078
all 14079
all 14080
all 14081
all 14082
spec 2733 606 4363
spec 14083 599 14084
spec 13989 282 14085
spec 13899 127 14086
spec 13810 17 14087
spec 13685 5 14088
spec 13580 1 14089
mp 4030 14090 4363
mp 8820 14091 4363
mp 2555 14092 4363
mp 13524 14093 4363
mp 13282 14094 4363
mp 13343 13511 14095
spec 13304 142 14096
mp 13039 14097 4363
mp 13285 4363 14098
intro 14099
gen 14100
mp 13284 4363 14101
intro 14102
dne 14103
mp 13269 4363 14104
intro 14105
gen 14106
mp 2777 4363 14107
intro 14108
dne 14109
intro 14110
intro 14111
intro 14112
gen 14113
gen 14114
gen 14115
intro 14116
intro 14117
intro 14118
gen 14119
gen 14120
gen 14121
mp 2822 13268 14122
intro 14123
imp 3829 13344
imp 8731 13344
imp 13351 3848
all 14127
all 14128
imp 14129 13372
imp 14130 89
imp 14131 89
imp 262 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
all 14138
imp 14139 89
* 1 436
= 14141 3623
imp 14142 89
imp 14140 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
= 3872 436
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
imp 8740 14153
imp 3871 14154
imp 14155 89
imp 14148 14156
imp 14157 89
imp 14158 89
imp 14126 14159
imp 14160 89
imp 14161 89
imp 14125 14162
imp 14163 89
imp 9056 2595
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 2555 9353
imp 3871 14170
imp 14171 89
imp 14169 14172
imp 14173 89
imp 14174 89
imp 2562 14175
imp 14176 89
imp 14177 89
imp 9040 14178
imp 14179 89
imp 4035 13618
imp 13016 13618
imp 13625 4053
all 14183
all 14184
imp 14185 13645
imp 14186 89
imp 14187 89
imp 262 14188
imp 14189 89
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
* 1 2336
= 14197 3114
imp 14198 89
imp 14196 14199
imp 14200 89
imp 14201 89
all 14202
imp 14203 89
= 4077 2336
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
imp 13025 14209
imp 4076 14210
imp 14211 89
imp 14204 14212
imp 14213 89
imp 14214 89
imp 14182 14215
imp 14216 89
imp 14217 89
imp 14181 14218
imp 14219 89
= 4239 5
imp 14221 89
all 14222
imp 14223 89
imp 14224 3607
imp 4284 14225
spec 9843 777 9844
spec 14226 51 14227
mp 4076 4363 4363
intro 14229
intro 14230
mp 4237 4363 14231
intro 14232
dne 14233
mp 4076 14228 14234
mp 4035 14235 4363
mp 9833 9834 14236
intro 14237
dne 14238
intro 14239
mp 14181 4363 14240
= 0 3623
= 319 3114
imp 14243 89
all 14244
imp 14245 89
spec 7616 3623 7617
= 319 777
imp 14248 89
all 14249
imp 14250 89
= 319 810
imp 14252 89
all 14253
imp 14254 89
* 810 5
= 319 14256
imp 14257 89
all 14258
imp 14259 89
imp 332 14260
imp 14255 14261
spec 339 606 4363
spec 14262 599 14263
= 0 606
imp 14265 89
= 2 777
imp 14267 89
all 14268
imp 14269 89
spec 9906 606 9907
spec 112 606 4363
mp 14270 14271 14272
subst 206 0 606 4363 9912
mp 6226 4363 14274
intro 14275
mp 14266 14273 14276
mp 14251 14264 14277
= 0 599
imp 14279 89
= 2 606
imp 14281 89
all 14282
imp 14283 89
spec 9906 599 9907
spec 112 599 4363
mp 14284 14285 14286
subst 206 0 599 4363 9912
mp 5369 4363 14288
intro 14289
mp 14280 14287 14290
mp 9889 14278 14291
mp 14246 14247 14292
= 1 3114
refl 3623
law 14295
subst 14294 3623 0 4363 14296
mp 14242 14293 14297
intro 14298
mp 13016 14299 4363
intro 14300
dne 14301
intro 14302
mp 14182 4363 14303
= 9961 13358
imp 14305 89
all 14306
imp 14307 89
+ 13363 2336
= 17 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 14308 14314
imp 14315 89
imp 14316 89
imp 14129 14317
imp 14318 89
imp 14319 89
imp 262 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
* 59 436
= 14329 3623
imp 14330 89
imp 14328 14331
imp 14332 89
spec 14202 59 4363
= 1140 13631
imp 14335 89
all 14336
imp 14337 89
+ 13636 1138
= 17 14339
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
imp 14338 14344
imp 14345 89
imp 14346 89
imp 14185 14347
imp 14348 89
imp 14349 89
imp 262 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
imp 4919 14358
imp 10030 4261
all 14360
all 14361
* 599 127
s 14363
+ 14364 1
= 14365 10037
imp 14366 89
all 14367
imp 14368 89
+ 10042 14363
= 17 14370
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
imp 14369 14375
imp 14376 89
imp 14377 89
imp 14362 14378
imp 14379 89
imp 14380 89
imp 262 14381
imp 14382 89
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 9615 14389
all 14390
imp 12280 4447
imp 14392 89
imp 14393 89
imp 262 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
all 14400
imp 14401 89
+ 3832 599
= 184 14403
imp 14404 89
all 14405
imp 14406 89
imp 14407 5101
all 14408
all 14409
+ 1511 142
s 14411
* 14412 5
s 14413
= 1140 14414
imp 14415 89
all 14416
imp 14417 89
* 1 14414
+ 14419 1138
= 17 14420
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 14418 14425
imp 14426 89
imp 14427 89
imp 14410 14428
imp 14429 89
imp 14430 89
imp 262 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 9694 14439
all 14440
all 14441
imp 5263 14442
imp 770 5655
all 14444
all 14445
imp 14446 864
imp 14447 89
imp 14448 89
imp 262 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 1134 5655
all 14458
all 14459
imp 14460 1158
imp 14461 89
imp 14462 89
imp 262 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 14457 14471
all 14472
all 14473
imp 9615 14474
all 14475
spec 1175 777 4363
spec 14476 282 14477
spec 14443 5 14478
mp 14402 14479 4363
spec 14391 142 14480
spec 14359 1 14481
mp 9056 14482 4363
mp 14328 4363 14483
* 69 2336
= 14485 1
* 10104 1379
* 2459 10104
= 14488 1
* 606 1379
* 777 10104
= 14491 3872
refl 14490
law 14493
subst 14492 1379 599 4363 14494
= 14488 10105
refl 14487
law 14497
subst 14496 10104 606 4363 14498
subst 14489 14490 3623 14495 14499
* 5 2464
* 1 14501
= 1 14488
* 1 2464
* 5 14504
* 5 9001
* 17 14506
= 14507 1
* 64 2464
spec 10110 2464 10112
* 59 2464
* 69 9001
* 1 9001
= 14512 14513
refl 14511
law 14515
subst 14514 59 64 10119 14516
= 1 14512
spec 84 2464 10129
subst 14518 14511 14505 14519 14516
subst 14508 14511 14509 14517 14520
subst 14508 14509 14502 14510 14521
* 127 1379
* 5 14523
* 142 10104
* 17 14525
= 14526 70
= 14525 1
* 5 2336
= 14529 59
refl 14141
law 14531
subst 14530 436 2464 10598 14532
* 1058 17
* 10098 1
* 5 1428
= 14535 14536
spec 85 127 10111
spec 14537 17 14538
* 341 17
* 2242 127
= 14541 1058
spec 10596 1 10597
refl 14540
law 14544
subst 14542 341 1058 14543 14545
= 1 14541
* 2242 1
* 142 59
= 14548 14549
* 2210 1
* 282 59
= 14551 14552
all 14553
spec 86 127 4363
spec 14554 1 14555
spec 14550 17 14556
subst 14547 14540 14523 14557 14545
subst 14528 14540 14534 14546 14558
subst 14528 14534 14141 14539 14559
subst 14528 14141 14504 14533 14560
refl 14524
law 14562
subst 14527 14523 14504 14561 14563
* 2459 1
* 17 1428
= 14565 14566
spec 10127 127 10128
spec 14567 1379 14568
subst 14489 14524 14505 14564 14569
subst 14489 14505 14502 14522 14570
subst 14503 14487 14502 14571 14498
* 64 436
* 10094 2336
= 14574 10108
refl 14573
law 14576
subst 14575 436 2464 10598 14577
= 14485 14197
refl 14329
law 14580
subst 14579 59 64 10119 14581
subst 14486 14573 14509 14578 14582
subst 14486 14509 14502 14510 14583
subst 14486 14502 14487 14572 14584
subst 14486 14487 3623 14500 14585
mp 14330 14484 14586
intro 14587
mp 14333 14334 14588
intro 14589
mp 14204 4363 14590
= 4077 142
imp 14592 89
all 14593
imp 14594 89
imp 14595 89
= 4285 282
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
= 4285 2210
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
imp 4290 14606
imp 14601 14607
imp 5078 14608
imp 5130 13792
imp 13713 14610
imp 5632 14611
all 14612
spec 2537 777 4363
spec 14613 127 14614
spec 14609 17 14615
mp 4238 14616 4363
imp 6226 2554
= 3261 777
imp 14619 89
imp 5263 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 8883 14596
imp 4076 14626
imp 14627 89
imp 14625 14628
imp 14629 89
imp 14630 89
imp 14618 14631
imp 14632 89
imp 14633 89
imp 5249 14634
imp 14635 89
imp 6311 5369
imp 5385 13107
imp 14638 89
imp 14639 89
all 14640
imp 14641 89
imp 14642 13115
imp 14643 89
imp 14644 89
imp 14637 14645
imp 14646 89
imp 14647 89
imp 5370 14648
imp 14649 89
imp 14650 13114
imp 9576 1415
imp 5805 13179
imp 14653 89
imp 14654 89
all 14655
imp 14656 89
imp 14657 13187
imp 14658 89
imp 14659 89
imp 14652 14660
imp 14661 89
imp 14662 89
imp 5789 14663
imp 14664 89
imp 14665 13186
all 14666
imp 6666 1418
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 1234 5684
imp 5678 14673
imp 14674 89
imp 14672 14675
imp 14676 89
imp 14677 89
imp 1417 14678
imp 14679 89
imp 14680 89
imp 6652 14681
imp 14682 89
imp 14683 14674
all 14684
all 14685
spec 1454 777 4363
spec 14686 606 14687
spec 14667 282 14688
spec 14651 127 14689
mp 14636 14690 4363
mp 4076 14691 14234
mp 8883 14692 4363
mp 14596 14617 14693
imp 5369 1509
imp 4919 12018
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
imp 8820 9403
imp 4076 14701
imp 14702 89
imp 14700 14703
imp 14704 89
imp 14705 89
imp 14695 14706
imp 14707 89
imp 14708 89
imp 4905 14709
imp 14710 89
imp 4997 8877
imp 14712 89
imp 14713 89
all 14714
imp 14715 89
imp 14716 13134
imp 14717 89
imp 14718 89
imp 14618 14719
imp 14720 89
imp 14721 89
imp 4983 14722
imp 14723 89
imp 14724 13133
imp 6311 1415
imp 5805 13107
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 14731 13732
imp 14732 89
imp 14733 89
imp 14726 14734
imp 14735 89
imp 14736 89
imp 5789 14737
imp 14738 89
imp 14739 13731
all 14740
spec 14686 599 14687
spec 14741 142 14742
spec 14725 17 14743
mp 14711 14744 4363
mp 4076 14745 14234
mp 8820 14746 4363
mp 9403 14694 14747
intro 14748
intro 14749
mp 14211 14591 14750
intro 14751
mp 14214 14304 14752
intro 14753
mp 14217 14241 14754
intro 14755
intro 14756
mp 2594 4363 4363
intro 14758
intro 14759
mp 14165 4363 14760
intro 14761
dne 14762
mp 2594 14757 14763
intro 14764
mp 9056 4363 4363
intro 14766
intro 14767
mp 14165 4363 14768
intro 14769
dne 14770
mp 9056 14765 14771
intro 14772
mp 14166 14773 4363
mp 14220 4363 14774
intro 14775
gen 14776
mp 14168 4363 14777
intro 14778
dne 14779
intro 14780
mp 14171 4363 4363
intro 14782
intro 14783
mp 14173 4363 14784
intro 14785
dne 14786
mp 14171 14781 14787
intro 14788
mp 14169 4363 4363
intro 14790
intro 14791
mp 14173 4363 14792
intro 14793
dne 14794
mp 14169 14789 14795
intro 14796
mp 14174 4363 4363
intro 14798
intro 14799
mp 14176 4363 14800
intro 14801
dne 14802
mp 14174 14797 14803
intro 14804
mp 2562 4363 4363
intro 14806
intro 14807
mp 14176 4363 14808
intro 14809
dne 14810
mp 2562 14805 14811
intro 14812
mp 14177 4363 4363
intro 14814
intro 14815
mp 14179 4363 14816
intro 14817
dne 14818
mp 14177 14813 14819
intro 14820
mp 9040 4363 4363
intro 14822
intro 14823
mp 14179 4363 14824
intro 14825
dne 14826
mp 9040 14821 14827
intro 14828
mp 14180 14829 4363
intro 14830
mp 2596 4363 14760
intro 14832
dne 14833
mp 2594 14831 14834
intro 14835
mp 2593 4363 4363
intro 14837
intro 14838
mp 2596 4363 14839
intro 14840
dne 14841
mp 2593 14836 14842
intro 14843
mp 2597 14844 4363
mp 14164 4363 14845
intro 14846
gen 14847
mp 2599 4363 14848
intro 14849
dne 14850
intro 14851
mp 2608 4363 4363
intro 14853
intro 14854
mp 2610 4363 14855
intro 14856
dne 14857
mp 2608 14852 14858
intro 14859
mp 2600 4363 4363
intro 14861
intro 14862
mp 2610 4363 14863
intro 14864
dne 14865
mp 2600 14860 14866
intro 14867
mp 2611 4363 4363
intro 14869
intro 14870
mp 2613 4363 14871
intro 14872
dne 14873
mp 2611 14868 14874
intro 14875
mp 2613 4363 14808
intro 14877
dne 14878
mp 2562 14876 14879
intro 14880
mp 2614 4363 4363
intro 14882
intro 14883
mp 2616 4363 14884
intro 14885
dne 14886
mp 2614 14881 14887
intro 14888
mp 2561 4363 4363
intro 14890
intro 14891
mp 2616 4363 14892
intro 14893
dne 14894
mp 2561 14889 14895
intro 14896
mp 2617 14897 4363
intro 14898
intro 14899
intro 14900
intro 14901
intro 14902
gen 14903
gen 14904
gen 14905
gen 14906
gen 14907
gen 14908
gen 14909
mp 2734 14124 14910
intro 14911
imp 349 931
imp 931 349
imp 14914 89
imp 14913 14915
imp 584 2503
all 14917
imp 455 980
imp 371 14919
all 14920
= 59 161
imp 14922 89
all 14923
imp 14924 89
imp 14925 371
imp 371 14925
imp 14927 89
imp 14926 14928
imp 14929 89
imp 14921 14930
all 14931
spec 2529 5 4363
spec 14932 1 14933
spec 2527 17 14934
mp 1841 4363 4363
intro 14936
intro 14937
mp 1843 4363 14938
intro 14939
dne 14940
spec 1840 1 14941
mp 584 14942 4363
mp 1664 14943 4363
subst 584 1 127 14944 4363
mp 2268 4363 14945
intro 14946
dne 14947
intro 14948
intro 14949
gen 14950
mp 14918 14935 14951
mp 14913 4363 4363
intro 14953
intro 14954
mp 14916 14952 14955
intro 14956
dne 14957
mp 349 14958 4363
mp 931 4363 14959
intro 14960
intro 14961
intro 14962
intro 14963
gen 14964
gen 14965
gen 14966
mp 2538 14912 14967
intro 14968
imp 2468 371
imp 371 2468
imp 14971 89
imp 14970 14972
= 59 9001
imp 14974 89
all 14975
imp 14976 89
imp 14977 503
imp 503 14977
imp 14979 89
imp 14978 14980
imp 14981 89
imp 14921 14982
imp 14925 584
imp 584 14925
imp 14985 89
imp 14984 14986
imp 14987 89
imp 2505 14988
all 14989
spec 2517 5 4363
spec 14990 17 14991
spec 14983 1 14992
mp 2521 14993 4363
mp 14970 4363 4363
intro 14995
intro 14996
mp 14973 14994 14997
intro 14998
dne 14999
= 341 1058
spec 66 17 4363
spec 15001 5 15002
subst 927 69 10094 15003 4363
mp 2468 15000 15004
intro 15005
mp 2522 4363 15006
= 1 436
subst 15008 69 10094 15003 11759
= 70 163
imp 15010 89
all 15011
imp 15012 89
imp 11874 15013
spec 352 1 4363
spec 351 5 15015
spec 15014 17 15016
mp 371 15017 4363
subst 927 10094 69 15009 15018
intro 15019
mp 2523 15007 15020
intro 15021
intro 15022
gen 15023
gen 15024
gen 15025
mp 2530 14969 15026
intro 15027
= 59 163
imp 15029 89
all 15030
imp 15031 89
imp 503 2490
imp 371 15033
all 15034
imp 15035 89
imp 2486 15036
imp 15037 89
imp 15038 89
imp 97 15039
imp 15040 89
= 55 127
imp 15042 89
all 15043
imp 15044 89
imp 584 2490
imp 503 15046
all 15047
imp 15048 89
imp 15045 15049
imp 15050 89
imp 15051 89
imp 2486 15052
imp 15053 89
= 59 2336
imp 15055 89
all 15056
imp 15057 89
* 142 51
= 59 15059
imp 15060 89
all 15061
imp 15062 89
imp 15058 15063
imp 14925 15064
imp 15054 15065
= 55 142
imp 15067 89
all 15068
imp 15069 89
imp 455 2490
imp 584 15071
all 15072
imp 15073 89
imp 15070 15074
imp 15075 89
imp 15076 89
imp 15045 15077
imp 15078 89
= 59 8314
imp 15080 89
all 15081
imp 15082 89
imp 2463 15083
imp 2468 15084
imp 15079 15085
all 15086
imp 2444 584
imp 455 15088
all 15089
imp 15090 89
imp 2436 15091
imp 15092 89
imp 15093 89
imp 2440 15094
imp 15095 89
imp 2458 2468
imp 2463 15097
imp 15096 15098
all 15099
all 15100
spec 2475 1 4363
spec 2474 5 15102
spec 15101 51 15103
spec 15087 17 15104
spec 15066 1 15105
spec 2501 1 4363
spec 2500 5 15107
mp 2505 15108 4363
mp 15041 15106 15109
= 1379 70
spec 15030 17 4363
spec 15001 1 15002
subst 11843 70 1379 15113 11840
mp 15111 15112 15114
intro 15115
mp 15032 15110 15116
mp 2509 15117 4363
subst 927 8314 17 8320 15118
intro 15119
mp 2510 4363 15120
= 70 142
imp 15122 89
all 15123
imp 15124 89
= 70 2242
imp 15126 89
all 15127
imp 15128 89
imp 15125 15129
spec 351 17 15015
spec 15130 5 15131
mp 503 15132 4363
intro 15133
mp 2511 15121 15134
intro 15135
intro 15136
gen 15137
gen 15138
gen 15139
mp 2518 15028 15140
intro 15141
spec 97 5 4363
mp 2486 4363 15143
spec 97 1 4363
mp 97 4363 15145
spec 2478 1 4363
spec 2477 51 15147
spec 14917 1 4363
mp 503 15149 4363
mp 371 15150 4363
mp 980 15148 15151
intro 15152
intro 15153
gen 15154
mp 2493 15146 15155
intro 15156
mp 2496 15144 15157
intro 15158
intro 15159
gen 15160
gen 15161
mp 2502 15142 15162
intro 15163
spec 92 5 4363
subst 931 5 1 4363 15165
intro 15166
gen 15167
gen 15168
mp 2479 15164 15169
intro 15170
= 59 8786
imp 15172 89
all 15173
imp 15174 89
= 59 884
imp 15176 89
all 15177
imp 15178 89
= 59 8789
imp 15180 89
all 15181
imp 15182 89
= 59 3357
imp 15184 89
all 15185
imp 15186 89
imp 15187 371
imp 15183 15188
all 15189
imp 15190 89
imp 15179 15191
imp 15192 89
imp 15193 89
imp 15175 15194
imp 15195 89
imp 15196 89
all 15197
* 282 777
= 59 15199
imp 15200 89
all 15201
imp 15202 89
imp 15203 2162
all 15204
imp 15205 89
imp 371 15206
imp 15207 89
imp 15208 89
imp 15183 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
spec 2427 10098 4363
spec 15214 10104 15215
= 70 9001
imp 15217 89
all 15218
imp 15219 89
= 341 884
imp 15221 89
all 15222
imp 15223 89
= 341 8786
imp 15225 89
all 15226
imp 15227 89
mp 15193 4363 4363
intro 15229
intro 15230
mp 15195 4363 15231
intro 15232
dne 15233
mp 15190 4363 4363
intro 15235
intro 15236
mp 15192 15234 15237
intro 15238
dne 15239
spec 15189 17 15240
= 2454 2454
spec 15226 282 4363
refl 2454
law 15244
mp 15242 15243 15245
intro 15246
mp 15228 15241 15247
= 2459 2459
spec 15222 142 4363
refl 2459
law 15251
mp 15249 15250 15252
intro 15253
mp 15224 15248 15254
* 142 282
= 341 15256
imp 15257 89
all 15258
imp 15259 89
= 70 15256
imp 15261 89
all 15262
imp 15263 89
imp 931 1432
imp 2268 15265
imp 927 1287
imp 1391 15267
all 15268
spec 935 17 4363
spec 15269 5 15270
spec 15266 9001 15271
= 341 3357
imp 15273 89
all 15274
imp 15275 89
= 341 8789
imp 15277 89
all 15278
imp 15279 89
= 59 9057
imp 15281 89
all 15282
imp 15283 89
imp 15284 503
imp 15203 15285
= 70 3357
imp 15287 89
all 15288
imp 15289 89
all 15286
imp 15291 89
imp 15290 15292
= 70 8789
imp 15294 89
all 15295
imp 15296 89
imp 15293 89
imp 15298 89
imp 15297 15299
mp 15298 4363 4363
intro 15301
intro 15302
mp 15300 4363 15303
intro 15304
dne 15305
mp 15291 4363 4363
intro 15307
intro 15308
mp 15293 15306 15309
intro 15310
dne 15311
spec 15286 17 15312
mp 15280 15313 4363
mp 15276 15314 4363
mp 345 15272 15315
= 59 11511
imp 15317 89
all 15318
imp 15319 89
* 282 17
* 15321 1
= 15322 2210
imp 15323 89
all 15324
imp 15325 89
imp 927 15326
* 599 17
* 15328 1
* 599 5
= 15329 15330
imp 15331 89
all 15332
imp 15333 89
imp 927 15334
all 15335
spec 2431 127 4363
spec 15336 1 15337
spec 15327 142 15338
imp 2826 2444
imp 2546 15340
= 1283 599
imp 15342 89
all 15343
imp 15344 89
all 15341
imp 15346 89
imp 15345 15347
= 1283 606
imp 15349 89
all 15350
imp 15351 89
imp 15348 89
imp 15353 89
imp 15352 15354
mp 15353 4363 4363
intro 15356
intro 15357
mp 15355 4363 15358
intro 15359
dne 15360
mp 15346 4363 4363
intro 15362
intro 15363
mp 15348 15361 15364
intro 15365
dne 15366
spec 15341 1 15367
= 14548 8789
imp 15369 89
all 15370
imp 15371 89
imp 15326 927
imp 1553 15373
imp 15334 927
imp 2555 15375
all 15376
spec 1243 127 4363
spec 15377 1 15378
spec 15374 599 15379
mp 1387 15380 4363
= 1 2242
refl 341
law 15383
subst 15382 341 5 4363 15384
mp 15297 4363 4363
intro 15386
intro 15387
mp 15300 4363 15388
intro 15389
dne 15390
subst 15203 5 341 15385 15391
mp 15372 15381 15392
mp 2826 15368 15393
= 14548 3357
imp 15395 89
all 15396
imp 15397 89
spec 15374 282 15379
mp 1387 15399 4363
mp 15290 4363 4363
intro 15401
intro 15402
mp 15293 15306 15403
intro 15404
dne 15405
subst 15284 5 341 15385 15406
mp 15398 15400 15407
mp 2444 15394 15408
mp 455 15339 15409
subst 15320 341 5 4363 15410
mp 15264 15316 15411
mp 15260 4363 15412
intro 15413
gen 15414
mp 930 15255 15415
intro 15416
dne 15417
mp 15220 4363 15418
intro 15419
gen 15420
mp 15198 15216 15421
intro 15422
dne 15423
mp 2468 4363 15424
intro 15425
= 1 2464
= 1058 0
spec 49 17 4363
subst 15428 0 5 12640 15429
refl 10094
law 15431
subst 15427 10094 0 15430 15432
spec 102 1 4363
subst 927 0 10094 15433 15434
mp 2468 4363 15435
intro 15436
mp 1854 15426 15437
intro 15438
dne 15439
intro 15440
intro 15441
intro 15442
gen 15443
gen 15444
gen 15445
gen 15446
gen 15447
mp 2476 15171 15448
intro 15449
* 2336 1
= 15451 161
imp 15452 89
all 15453
imp 15454 89
spec 15453 1 4363
* 2336 5
= 15457 1
* 127 70
* 142 163
= 15460 1428
refl 15459
law 15462
subst 15461 70 5 4363 15463
= 1 15460
= 15460 1
subst 15461 70 1379 15113 15463
subst 15466 14523 14504 14561 15467
subst 15465 15459 14504 15468 15463
* 2464 1
* 9001 5
= 15471 1
* 17 1058
* 127 10098
= 15474 1
* 1379 127
* 10104 1
* 5 341
= 15477 15478
spec 85 17 10111
spec 15479 127 15480
* 70 127
* 163 142
= 15483 3261
refl 15482
law 15485
subst 15484 70 1379 15113 15486
= 1 15483
all 14550
spec 86 17 4363
spec 15489 1 15490
spec 10126 127 15491
subst 15488 15482 15473 15492 15486
subst 15475 15482 15476 15487 15493
subst 15475 15476 14504 15481 15494
* 17 341
* 127 2242
= 15497 341
refl 15496
law 15499
subst 15498 341 1058 14543 15500
* 9001 1
* 127 1428
= 15502 15503
spec 15489 127 15490
spec 15504 1 15505
subst 15472 15496 15473 15501 15506
subst 15472 15473 14504 15495 15507
= 15457 64
refl 1235
law 15510
subst 15509 436 2464 10598 15511
subst 15458 15470 14504 15508 15512
subst 15458 14504 15459 15469 15513
subst 15458 15459 163 15464 15514
mp 1236 15456 15515
intro 15516
mp 15455 4363 15517
intro 15518
gen 15519
mp 926 4363 15520
intro 15521
dne 15522
intro 15523
gen 15524
gen 15525
gen 15526
mp 2432 15450 15527
intro 15528
= 25 17
imp 15530 89
all 15531
imp 15532 89
imp 10940 89
all 15534
imp 15535 89
imp 455 2162
all 15537
imp 15538 89
imp 371 15539
imp 15540 89
imp 15541 89
imp 584 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 15536 15547
= 25 142
imp 15549 89
all 15550
imp 15551 89
imp 15552 2422
all 15553
spec 2425 5 4363
spec 15554 5 15555
spec 15548 1 15556
spec 107 5 4363
mp 15533 15557 15558
gen 15559
gen 15560
mp 2428 15529 15561
intro 15562
= 25 386
imp 15564 89
all 15565
imp 15566 89
imp 15567 2422
all 15568
all 15569
imp 2425 15570
all 15571
= 25 0
imp 15573 89
all 15574
imp 15575 89
imp 15576 2422
all 15577
all 15578
ind 2425
imp 503 2102
all 15581
imp 15582 89
imp 92 15583
imp 15584 89
imp 15585 89
imp 371 15586
imp 15587 89
spec 2420 1 4363
= 70 17
imp 15590 89
all 15591
imp 15592 89
imp 503 503
imp 371 15594
all 15595
imp 15596 89
imp 15593 15597
imp 15598 89
imp 15599 89
imp 927 15600
imp 15601 89
spec 2100 5 4363
mp 15576 15603 4363
subst 2003 5 0 15604 7479
spec 2110 1 4363
subst 15602 0 5 15605 15606
mp 15588 15589 15607
intro 15608
intro 15609
gen 15610
gen 15611
mp 15579 15580 15612
imp 1233 3608
= 2127 17
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
imp 510 15619
imp 15620 89
imp 580 15621
imp 15622 89
imp 15614 15623
imp 15624 89
imp 15625 89
all 15626
spec 2160 1 4363
spec 2159 5 15628
imp 2413 89
all 15630
imp 15631 89
imp 2294 89
all 15633
= 25 282
imp 15635 89
all 15636
imp 15637 89
imp 15638 2422
= 25 599
imp 15640 89
all 15641
imp 15642 89
imp 15643 2422
all 15644
spec 15645 1 4363
spec 15639 17 15646
= 7 648
imp 15648 89
all 15649
imp 15650 89
spec 355 1 4363
spec 354 127 15652
= 128 648
imp 15654 89
all 15655
imp 15656 89
spec 11711 386 11724
mp 15622 4363 4363
intro 15659
intro 15660
mp 15624 4363 15661
intro 15662
dne 15663
= 0 17
imp 15665 89
= 2 127
imp 15667 89
all 15668
imp 15669 89
spec 9906 17 9907
spec 112 17 4363
mp 15670 15671 15672
subst 206 0 17 4363 9912
mp 1233 4363 15674
intro 15675
mp 15666 15673 15676
mp 580 15664 15677
mp 510 4363 4363
intro 15679
intro 15680
mp 15620 15678 15681
intro 15682
dne 15683
mp 510 15658 15684
mp 15657 15685 4363
mp 15651 15653 15686
mp 451 15647 15687
imp 2444 2278
all 15689
imp 15690 89
imp 584 15691
imp 15692 89
imp 15693 89
imp 455 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
spec 15697 1 4363
= 17 127
imp 1509 15701
+ 1283 127
= 15703 142
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
imp 2335 15708
imp 15709 89
imp 6743 15710
imp 15711 89
imp 15702 15712
imp 15713 89
imp 2444 371
imp 584 15715
all 15716
imp 15717 89
imp 455 15718
imp 15719 89
imp 15720 89
imp 503 15721
imp 15722 89
imp 15723 15696
imp 15714 15724
= 5 142
imp 2554 15726
+ 1554 17
= 15728 282
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
imp 770 15733
imp 15734 89
imp 9863 15735
imp 15736 89
imp 15727 15737
imp 15738 89
imp 2826 371
imp 503 15740
all 15741
imp 15742 89
imp 2444 15743
imp 15744 89
imp 15745 89
imp 371 15746
imp 15747 89
imp 2826 15715
all 15749
imp 15750 89
imp 455 15751
imp 15752 89
imp 15753 89
imp 2444 15754
imp 15755 89
imp 15748 15756
imp 15739 15757
all 15758
imp 5369 2388
+ 2601 17
= 15761 127
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
imp 1011 15766
imp 15767 89
imp 9889 15768
imp 15769 89
imp 15760 15770
imp 15771 89
imp 2546 371
imp 503 15773
all 15774
imp 15775 89
imp 2826 15776
imp 15777 89
imp 15778 89
imp 371 15779
imp 15780 89
imp 2546 2171
all 15782
imp 15783 89
imp 503 15784
imp 15785 89
imp 15786 89
imp 2826 15787
imp 15788 89
imp 15781 15789
imp 15772 15790
all 15791
all 15792
spec 2418 127 4363
spec 15793 17 15794
spec 15759 5 15795
spec 15725 1 15796
mp 2405 15797 4363
mp 2294 15798 4363
mp 2413 15700 15799
intro 15800
mp 15699 4363 15801
intro 15802
gen 15803
mp 15634 15688 15804
intro 15805
dne 15806
mp 15632 4363 15807
intro 15808
gen 15809
mp 15627 15629 15810
intro 15811
dne 15812
mp 2422 4363 15813
intro 15814
subst 15602 0 5 12640 15606
mp 15588 15589 15816
intro 15817
mp 2422 4363 15818
intro 15819
mp 1854 15815 15820
intro 15821
dne 15822
intro 15823
gen 15824
gen 15825
intro 15826
gen 15827
mp 15572 15613 15828
mp 2426 15563 15829
intro 15830
imp 455 15715
all 15832
imp 15833 89
imp 455 15834
imp 15835 89
imp 15836 89
imp 584 15837
imp 15838 89
imp 15839 15696
imp 2444 2162
all 15841
imp 15842 89
imp 371 15843
imp 15844 89
imp 15845 89
imp 455 15846
imp 15847 89
imp 503 15715
all 15849
imp 15850 89
imp 455 15851
imp 15852 89
imp 15853 89
imp 371 15854
imp 15855 89
imp 15848 15856
all 15857
spec 2182 17 4363
spec 15858 127 15859
spec 15840 1 15860
+ 142 1283
= 2220 15862
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
+ 142 15330
+ 282 1554
= 15870 15871
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
imp 15723 15839
imp 15878 15879
* 606 5
+ 282 15881
+ 127 2601
= 15882 15883
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 455 15740
all 15891
imp 15892 89
imp 2444 15893
imp 15894 89
imp 15895 89
imp 584 15896
imp 15897 89
imp 15898 15748
imp 15890 15899
all 15900
* 777 5
+ 142 15902
+ 127 3872
= 15903 15904
imp 15905 89
all 15906
imp 15907 89
imp 15908 89
all 15909
imp 15910 89
imp 584 15773
all 15912
imp 15913 89
imp 2826 15914
imp 15915 89
imp 15916 89
imp 503 15917
imp 15918 89
imp 15919 15781
imp 15911 15920
all 15921
all 15922
spec 2299 127 4363
spec 15923 5 15924
spec 15901 17 15925
spec 15880 1 15926
imp 1509 1665
+ 1283 5
= 15929 142
imp 15930 89
all 15931
imp 15932 89
imp 15933 89
imp 2345 15934
imp 15935 89
imp 6743 15936
imp 15937 89
imp 15928 15938
imp 15939 89
+ 17 15330
= 15941 15871
imp 15942 89
all 15943
imp 15944 89
imp 15945 89
all 15946
imp 15947 89
imp 15940 15948
imp 1415 1838
= 2145 282
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
imp 466 15955
imp 15956 89
imp 328 15957
imp 15958 89
imp 15950 15959
imp 15960 89
+ 599 341
= 2198 15962
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
all 15967
imp 15968 89
imp 15961 15969
all 15970
spec 2386 17 4363
spec 15971 127 15972
spec 15949 5 15973
mp 2405 15974 4363
mp 15869 15927 15975
mp 2294 15976 4363
mp 2286 15861 15977
intro 15978
intro 15979
gen 15980
gen 15981
gen 15982
gen 15983
mp 2419 15831 15984
intro 15985
imp 1233 206
= 11782 142
imp 15988 89
imp 2304 15989
imp 15990 89
imp 15991 89
all 15992
imp 15993 89
imp 580 15994
imp 15995 89
imp 15987 15996
imp 15997 89
imp 15998 89
all 15999
= 2112 282
imp 16001 89
imp 510 16002
imp 16003 89
imp 16004 89
all 16005
imp 16006 89
imp 328 16007
imp 16008 89
imp 2322 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
spec 2330 17 4363
spec 16014 5 16015
+ 282 1428
= 2243 16017
imp 16018 89
all 16019
imp 16020 89
imp 16021 89
all 16022
imp 16023 89
spec 16022 1 4363
+ 5 70
+ 127 4697
= 16026 16027
spec 2378 0 4363
= 2198 1
+ 163 17
= 16031 1
* 127 0
+ 142 16033
= 1 16034
= 16034 1
add0 127
law 16037
= 16034 143
refl 16027
law 16040
subst 16039 4697 0 4699 16041
subst 16036 8424 127 16038 16042
subst 16035 16027 127 16043 16041
= 5 127
imp 1233 16045
+ 341 17
= 16047 142
imp 16048 89
all 16049
imp 16050 89
imp 16051 89
imp 827 16052
imp 16053 89
imp 580 16054
imp 16055 89
imp 16046 16056
imp 16057 89
= 162 282
imp 16059 89
imp 2345 16060
imp 16061 89
imp 16062 89
all 16063
imp 16064 89
imp 447 16065
imp 16066 89
imp 1641 16067
imp 16068 89
imp 1350 1838
+ 1428 5
= 16071 282
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
imp 2304 16076
imp 16077 89
imp 447 16078
imp 16079 89
imp 16070 16080
imp 16081 89
imp 16082 15988
imp 16069 16083
= 7 599
imp 16085 89
all 16086
imp 16087 89
+ 15321 1
= 16089 599
imp 16090 89
imp 16088 16091
imp 16092 89
imp 16093 89
all 16094
imp 16095 89
imp 6743 16096
imp 16097 89
imp 1572 16098
imp 16099 89
imp 1509 2899
= 15929 599
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
imp 2345 16106
imp 16107 89
imp 6743 16108
imp 16109 89
imp 16101 16110
imp 16111 89
imp 16112 2347
imp 16100 16113
all 16114
= 2305 606
imp 16116 89
imp 2304 16117
imp 16118 89
imp 16119 89
all 16120
imp 16121 89
imp 580 16122
imp 16123 89
imp 1417 16124
imp 16125 89
imp 1233 2827
= 2127 606
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
imp 510 16132
imp 16133 89
imp 580 16134
imp 16135 89
imp 16127 16136
imp 16137 89
= 2112 599
imp 16138 16139
imp 16126 16140
all 16141
all 16142
spec 2374 127 4363
spec 16143 17 16144
spec 16115 1 16145
spec 16084 5 16146
mp 15998 16147 4363
mp 16058 16148 4363
subst 16032 127 16027 16044 16149
+ 1379 5
= 1 16031
= 16031 42
refl 2145
law 16154
subst 16153 70 1379 15113 16155
subst 16152 2145 16151 16156 16155
+ 5 1379
spec 6040 1379 6041
= 2198 25
refl 16026
law 16161
subst 16160 70 1379 15113 16162
subst 16030 16158 16151 16159 16163
subst 16030 16151 2145 16157 16164
subst 16030 2145 16027 16150 16165
mp 16028 16029 16166
intro 16167
mp 2380 16025 16168
intro 16169
mp 16024 4363 16170
intro 16171
gen 16172
mp 16000 16016 16173
intro 16174
dne 16175
intro 16176
gen 16177
gen 16178
gen 16179
mp 2387 15986 16180
intro 16181
+ 2336 1
= 16183 282
imp 16184 89
imp 2345 16185
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
imp 447 16190
imp 16191 89
imp 1351 16192
imp 16193 89
imp 16082 2309
imp 16194 16195
imp 447 16196
imp 16112 2350
imp 16100 16198
imp 6743 16199
all 16200
imp 16139 89
imp 510 16202
imp 16203 89
imp 16138 16204
imp 16126 16205
imp 580 16206
all 16207
all 16208
spec 2368 127 4363
spec 16209 17 16210
spec 16201 5 16211
spec 16197 1 16212
mp 580 16213 15677
mp 2316 16214 4363
mp 2138 16215 4363
mp 2113 4363 4363
intro 16217
intro 16218
mp 2115 16216 16219
intro 16220
dne 16221
mp 2113 4363 16222
intro 16223
= 532 1
mp 2126 4363 4363
intro 16226
intro 16227
mp 2137 4363 16228
intro 16229
dne 16230
mp 1233 16231 4363
spec 3 1 4363
= 532 13
= 436 1
* 0 5
spec 49 5 4363
= 436 1379
subst 16238 17 0 4363 11759
subst 16235 16236 0 16237 16239
refl 2112
law 16241
subst 16234 69 0 16240 16242
subst 16225 2 1 16233 16243
subst 16225 1 127 16232 16244
mp 2113 4363 16245
intro 16246
mp 1234 16224 16247
intro 16248
dne 16249
intro 16250
intro 16251
gen 16252
gen 16253
gen 16254
gen 16255
mp 2375 16182 16256
intro 16257
mp 2313 4363 4363
intro 16259
intro 16260
mp 2315 4363 16261
intro 16262
dne 16263
mp 580 16264 4363
= 532 142
imp 16266 89
imp 2393 16267
imp 16268 89
= 2394 282
imp 16270 89
all 16271
imp 16272 89
imp 16273 89
imp 2393 16274
imp 16275 89
imp 2335 16271
imp 16277 89
= 6858 599
imp 16279 89
imp 16088 16280
imp 16281 89
imp 2388 89
imp 12920 16283
= 11739 282
imp 16285 89
imp 598 16286
imp 16287 89
= 752 599
imp 16289 89
all 16290
imp 16291 89
+ 2657 17
= 16293 599
imp 16294 89
imp 16292 16295
imp 16296 89
+ 2210 1
= 16298 599
imp 16299 89
imp 16088 16300
imp 16301 89
imp 12011 2352
imp 16303 89
imp 16302 16304
imp 16297 16305
= 649 606
imp 16307 89
all 16308
imp 16309 89
+ 2698 127
= 16311 606
imp 16312 89
imp 16310 16313
imp 16314 89
= 7 606
imp 16316 89
all 16317
imp 16318 89
+ 15330 1
= 16320 606
imp 16321 89
imp 16319 16322
imp 16323 89
= 282 5
imp 12920 89
imp 16325 16326
imp 16327 89
imp 16324 16328
imp 16315 16329
all 16330
= 8219 777
imp 16332 89
imp 7116 16333
imp 16334 89
+ 15881 1
= 16336 777
imp 16337 89
imp 10971 16338
imp 16339 89
= 599 5
imp 16341 2352
imp 16342 89
imp 16340 16343
imp 16335 16344
all 16345
all 16346
= 752 810
imp 16348 89
all 16349
imp 16350 89
* 777 127
+ 16352 17
= 16353 810
imp 16354 89
imp 16351 16355
imp 16356 89
+ 15902 1
= 16358 810
imp 16359 89
imp 7120 16360
imp 16361 89
imp 16362 2354
imp 16357 16363
all 16364
all 16365
all 16366
= 2337 1249
imp 16368 89
imp 2335 16369
imp 16370 89
= 2346 1249
imp 16372 89
imp 2345 16373
imp 16374 89
imp 16375 2354
imp 16371 16376
all 16377
all 16378
all 16379
all 16380
spec 2361 282 4363
spec 16381 142 16382
spec 16367 127 16383
spec 16347 5 16384
spec 16331 1 16385
spec 16306 17 16386
mp 16288 16387 4363
mp 16278 16388 4363
mp 2388 4363 4363
intro 16390
intro 16391
mp 16284 16389 16392
intro 16393
dne 16394
subst 16282 5 17 16395 4363
intro 16396
mp 2335 4363 4363
mp 16270 16398 4363
intro 16399
mp 16278 16397 16400
mp 2341 4363 16401
intro 16402
gen 16403
mp 16272 4363 16404
intro 16405
dne 16406
intro 16407
mp 16273 4363 4363
intro 16409
intro 16410
mp 16275 4363 16411
intro 16412
dne 16413
mp 16273 16408 16414
intro 16415
mp 2393 4363 4363
intro 16417
intro 16418
mp 16275 4363 16419
intro 16420
dne 16421
mp 2393 16416 16422
intro 16423
imp 1350 15726
imp 447 16276
imp 16426 89
imp 16425 16427
mp 16426 4363 4363
intro 16429
intro 16430
mp 16428 4363 16431
intro 16432
dne 16433
mp 447 16434 4363
mp 16276 16424 16435
intro 16436
mp 2306 4363 4363
intro 16438
intro 16439
mp 2308 4363 16440
intro 16441
dne 16442
mp 2306 16437 16443
intro 16444
mp 2304 4363 4363
intro 16446
intro 16447
mp 2308 4363 16448
intro 16449
dne 16450
mp 2304 16445 16451
intro 16452
mp 2309 16453 4363
mp 16269 4363 16454
intro 16455
gen 16456
mp 2311 16265 16457
intro 16458
dne 16459
intro 16460
intro 16461
intro 16462
gen 16463
gen 16464
gen 16465
gen 16466
mp 2369 16258 16467
intro 16468
imp 7467 332
imp 12873 16470
spec 6753 183 6754
spec 16471 142 16472
imp 112 323
spec 190 0 4363
spec 16474 17 16475
mp 15670 16476 15672
mp 12869 16473 16477
intro 16398
intro 16479
mp 2340 4363 16480
intro 16481
dne 16482
mp 2335 16478 16483
mp 6743 6744 16484
= 142 17
imp 1610 89
imp 16486 16487
imp 16488 89
= 649 6
imp 16490 89
all 16491
imp 16492 89
* 208 142
+ 16494 127
= 16495 599
imp 16496 89
imp 16493 16497
imp 16498 89
* 208 17
+ 16500 5
= 16501 599
imp 16502 89
imp 188 16503
imp 16504 89
= 128 282
imp 16506 89
all 16507
imp 16508 89
= 1344 127
imp 16510 89
all 16511
imp 16512 89
= 1503 5
imp 16514 89
all 16515
imp 16516 89
= 8 599
imp 16518 89
all 16519
imp 16520 89
imp 16521 4858
imp 16517 16522
spec 229 142 4363
spec 16523 17 16524
= 752 183
imp 16526 89
all 16527
imp 16528 89
* 6 127
+ 16530 17
= 16531 606
+ 58 142
= 16533 606
imp 16534 451
imp 16532 16535
imp 16529 16536
= 649 386
imp 16538 89
all 16539
imp 16540 89
+ 1737 127
= 16542 777
+ 1797 282
= 16544 777
imp 16545 219
imp 16543 16546
imp 16541 16547
all 16548
= 3330 648
imp 16550 89
all 16551
imp 16552 89
* 386 5
+ 16554 142
= 16555 810
= 674 810
imp 16557 219
imp 16556 16558
imp 16553 16559
all 16560
all 16561
= 656 1249
= 659 1249
imp 16564 219
imp 16563 16565
imp 654 16566
all 16567
all 16568
all 16569
= 656 1511
= 659 1511
imp 16572 219
imp 16571 16573
imp 654 16574
all 16575
all 16576
all 16577
all 16578
spec 668 599 4363
spec 16579 1 16580
spec 16570 5 16581
spec 16562 127 16582
spec 16549 17 16583
spec 16537 142 16584
mp 188 16585 4363
mp 16502 16586 4363
mp 16496 16587 4363
mp 16513 16525 16588
= 3330 183
imp 16590 89
all 16591
imp 16592 89
* 6 282
+ 16594 142
= 16595 606
+ 58 17
= 16597 606
imp 16598 16521
imp 16596 16599
imp 16593 16600
= 4376 386
imp 16602 89
all 16603
imp 16604 89
+ 1737 282
= 16606 777
+ 1797 127
= 16608 777
imp 16609 219
imp 16607 16610
imp 16605 16611
all 16612
= 8655 648
imp 16614 89
all 16615
imp 16616 89
+ 16554 599
= 16618 810
imp 16619 16558
imp 16617 16620
all 16621
all 16622
spec 16570 127 16581
spec 16623 5 16624
spec 16613 142 16625
spec 16601 17 16626
mp 16493 16627 4363
mp 16496 16628 4363
mp 16502 16629 4363
mp 16509 16589 16630
mp 16486 4363 16631
+ 16494 5
= 16495 16633
= 7722 42
imp 16635 16486
= 6088 13
imp 16637 16325
all 16638
spec 46 127 4363
spec 16639 5 16640
spec 16636 16494 16641
= 16595 1
= 606 1
= 16531 16597
refl 142
law 16646
subst 2899 142 17 16631 16647
refl 16501
law 16649
subst 16645 17 142 16648 16650
= 1 16531
subst 16652 16501 599 4363 16650
subst 16644 16501 16633 16651 16653
subst 16643 599 16633 16654 4363
mp 16634 16642 16655
mp 1610 16632 16656
intro 16657
intro 16658
mp 16502 4363 4363
intro 16660
intro 16661
mp 16504 4363 16662
intro 16663
dne 16664
mp 16502 16659 16665
intro 16666
mp 188 4363 4363
intro 16668
intro 16669
mp 16504 4363 16670
intro 16671
dne 16672
mp 188 16667 16673
intro 16674
+ 1058 17
= 16676 606
imp 16677 89
imp 11719 16678
imp 16679 89
subst 16680 282 208 4363 4363
mp 16505 16675 16681
intro 16682
mp 16496 4363 4363
intro 16684
intro 16685
mp 16498 4363 16686
intro 16687
dne 16688
mp 16496 16683 16689
intro 16690
mp 16493 4363 4363
intro 16692
intro 16693
mp 16498 4363 16694
intro 16695
dne 16696
mp 16493 16691 16697
intro 16698
= 3330 5
imp 16700 89
all 16701
imp 16702 89
+ 10370 142
= 16704 606
imp 16705 89
imp 16703 16706
imp 16707 89
subst 16708 282 208 4363 4363
mp 16499 16699 16709
mp 16489 4363 16710
intro 16711
gen 16712
mp 6739 16485 16713
intro 16714
dne 16715
intro 16716
intro 16717
gen 16718
gen 16719
gen 16720
gen 16721
gen 16722
gen 16723
mp 2362 16469 16724
intro 16725
= 2112 142
imp 16727 89
imp 510 16728
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
all 16734
imp 16735 89
imp 332 16736
spec 2124 5 4363
spec 16737 1 16738
mp 332 16739 11828
imp 16000 89
imp 1350 206
imp 2350 89
all 16743
imp 16744 89
imp 447 16745
imp 16746 89
imp 16742 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
spec 16750 5 4363
imp 2309 16194
imp 2350 16100
all 16755
imp 16204 16126
all 16757
all 16758
spec 2320 127 4363
spec 16759 17 16760
spec 16756 5 16761
spec 16754 1 16762
mp 2116 16763 4363
mp 2316 16753 16764
intro 16765
mp 16752 4363 16766
intro 16767
gen 16768
mp 2118 4363 16769
intro 16770
dne 16771
mp 16741 4363 16772
intro 16773
gen 16774
mp 2121 16740 16775
intro 16776
dne 16777
mp 2329 4363 16778
intro 16779
imp 206 1468
* 5 0
+ 16782 1
= 16783 17
imp 16784 89
imp 466 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 332 16790
imp 16791 89
imp 16781 16792
imp 16793 89
spec 2327 0 4363
mp 16781 4363 12090
dne 11769
intro 16797
mp 16791 16796 16798
intro 16799
mp 16794 16795 16800
intro 16801
mp 2329 4363 16802
intro 16803
mp 207 16780 16804
intro 16805
dne 16806
gen 16807
gen 16808
mp 2331 16726 16809
intro 16810
spec 7616 17 7617
= 319 183
imp 16813 89
all 16814
imp 16815 89
imp 201 332
imp 16816 16817
spec 6753 208 6754
spec 16818 17 16819
spec 16474 1 16475
mp 112 16821 11823
mp 323 16820 16822
mp 2115 4363 15681
intro 16824
dne 16825
mp 510 16823 16826
mp 580 16812 16827
subst 1665 17 0 4363 5207
mp 15665 16828 16829
intro 16830
dne 16831
intro 16832
mp 1417 4363 16833
spec 2310 1 4363
mp 2116 16835 4363
intro 16836
intro 16837
mp 2313 16834 16838
intro 16839
intro 16840
gen 16841
gen 16842
gen 16843
gen 16844
mp 2321 16811 16845
intro 16846
+ 127 69
+ 0 70
= 16848 16849
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
all 16854
imp 16855 89
spec 2208 1 4363
spec 2207 5 16857
+ 142 69
= 16859 16849
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
all 16864
imp 16865 89
+ 142 70
= 16848 16867
imp 16868 89
all 16869
imp 16870 89
imp 16871 89
all 16872
imp 16873 89
+ 142 163
+ 282 341
= 16875 16876
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
all 16881
imp 16882 89
+ 282 163
+ 17 341
= 16884 16885
imp 16886 89
all 16887
imp 16888 89
imp 16889 89
all 16890
imp 16891 89
= 16875 16885
imp 16893 89
all 16894
imp 16895 89
imp 16896 89
all 16897
imp 16898 89
imp 16892 16899
imp 16883 16900
+ 282 2242
= 16902 2253
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
all 16907
imp 16908 89
= 16902 2244
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
all 16914
imp 16915 89
imp 2251 16916
imp 16909 16917
all 16918
spec 2240 1 4363
spec 2239 5 16920
spec 16919 17 16921
spec 16901 0 16922
+ 127 70
= 16859 16924
imp 16925 89
all 16926
imp 16927 89
imp 16928 89
all 16929
imp 16930 89
= 2198 16876
imp 16932 89
all 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
imp 16892 16938
spec 2263 1 4363
spec 2262 17 16940
spec 16939 5 16941
= 70 282
imp 16943 89
all 16944
imp 16945 89
+ 282 15330
+ 17 1554
= 16947 16948
imp 16949 89
all 16950
imp 16951 89
imp 16952 89
all 16953
imp 16954 89
imp 16955 16892
imp 16946 16956
= 341 599
imp 16958 89
all 16959
imp 16960 89
+ 127 15881
+ 17 2601
= 16962 16963
imp 16964 89
all 16965
imp 16966 89
imp 16967 89
all 16968
imp 16969 89
imp 16970 2251
imp 16961 16971
all 16972
spec 2273 1 4363
spec 2272 127 16974
spec 16973 17 16975
spec 16957 5 16976
mp 2283 4363 4363
intro 16978
intro 16979
mp 2285 4363 16980
intro 16981
dne 16982
mp 584 4363 4363
intro 16984
intro 16985
mp 2282 16983 16986
intro 16987
dne 16988
mp 584 16977 16989
mp 2219 16990 4363
mp 16931 16942 16991
mp 16874 16923 16992
spec 2276 1 4363
spec 2275 17 16994
mp 503 4363 4363
intro 16996
intro 16997
mp 2285 4363 16998
intro 16999
dne 17000
mp 503 16995 17001
mp 16866 16993 17002
mp 16856 16858 17003
mp 371 4363 17004
mp 584 4363 16989
imp 2444 503
imp 455 17007
all 17008
imp 17009 89
imp 16946 17010
imp 17011 89
imp 17012 89
imp 15125 17013
mp 17012 4363 4363
intro 17015
intro 17016
mp 17014 4363 17017
intro 17018
dne 17019
mp 17009 4363 4363
intro 17021
intro 17022
mp 17011 17020 17023
intro 17024
dne 17025
spec 17008 1 17026
+ 282 69
= 17028 16849
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
all 17033
imp 17034 89
spec 2207 127 16857
= 17028 16867
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
all 17041
imp 17042 89
+ 599 163
= 17044 16876
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
= 17044 16885
imp 17052 89
all 17053
imp 17054 89
imp 17055 89
all 17056
imp 17057 89
imp 16892 17058
imp 17051 17059
+ 606 2242
= 17061 2253
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
= 17061 2244
imp 17069 89
all 17070
imp 17071 89
imp 17072 89
all 17073
imp 17074 89
imp 2251 17075
imp 17068 17076
all 17077
spec 2239 127 16920
spec 17078 17 17079
spec 17060 0 17080
+ 282 70
= 16859 17082
imp 17083 89
all 17084
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
spec 16939 127 16941
= 70 599
imp 17091 89
all 17092
imp 17093 89
= 15882 16963
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
all 17099
imp 17100 89
imp 17101 16892
imp 17094 17102
= 341 606
imp 17104 89
all 17105
imp 17106 89
+ 127 15902
+ 17 3872
= 17108 17109
imp 17110 89
all 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 17116 2251
imp 17107 17117
all 17118
spec 2272 142 16974
spec 17119 17 17120
spec 17103 127 17121
mp 455 17122 4363
+ 142 1554
= 16947 17124
imp 17125 89
all 17126
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
+ 599 15881
= 17132 16963
imp 17133 89
all 17134
imp 17135 89
imp 17136 89
all 17137
imp 17138 89
+ 17 15881
+ 599 2601
= 17140 17141
imp 17142 89
all 17143
imp 17144 89
imp 17145 89
all 17146
imp 17147 89
imp 17139 17148
+ 17 15902
= 17150 15904
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
all 17155
imp 17156 89
imp 17116 17157
all 17158
spec 2263 142 4363
spec 17159 127 17160
spec 17149 17 17161
mp 17131 17162 4363
mp 15878 17123 17163
mp 17089 17090 17164
mp 17043 17081 17165
mp 503 16995 4363
mp 16866 17166 17167
mp 17035 17036 17168
mp 584 17027 17169
mp 455 17170 4363
intro 17171
intro 17172
gen 17173
mp 2288 17006 17174
intro 17175
mp 2291 17005 17176
intro 17177
intro 17178
intro 17179
gen 17180
gen 17181
gen 17182
gen 17183
mp 2300 16847 17184
intro 17185
+ 0 1428
= 2243 17187
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
+ 17 16033
= 17195 2199
imp 17196 89
all 17197
imp 17198 89
spec 17192 0 4363
+ 5 4697
= 17201 16849
spec 17197 1 4363
= 17195 1
+ 0 163
= 1 17205
= 17205 1
+ 0 1379
spec 3 1379 4363
= 17205 2
refl 16849
law 17211
subst 17210 70 1379 15113 17212
subst 17207 17208 1379 17209 17213
subst 17206 16849 1379 17214 17212
subst 11831 1379 16849 17215 15113
subst 2351 70 16849 17216 11844
add0 5
law 17218
= 17195 25
refl 17201
law 17221
subst 17220 4697 0 4699 17222
subst 17204 4647 5 17219 17223
subst 17204 5 16849 17217 17224
mp 17202 17203 17225
intro 17226
mp 17199 17200 17227
intro 17228
mp 17194 4363 17229
intro 17230
gen 17231
mp 926 4363 17232
intro 17233
dne 17234
intro 17235
gen 17236
gen 17237
mp 2277 17186 17238
intro 17239
+ 127 1554
= 15870 17241
imp 17242 89
all 17243
imp 17244 89
imp 17245 89
all 17246
imp 17247 89
+ 142 2601
= 15882 17249
imp 17250 89
all 17251
imp 17252 89
imp 17253 89
all 17254
imp 17255 89
+ 599 15902
+ 282 3872
= 17257 17258
imp 17259 89
all 17260
imp 17261 89
imp 17262 89
all 17263
imp 17264 89
* 606 436
+ 282 17266
= 17267 17249
imp 17268 89
all 17269
imp 17270 89
spec 17263 69 4363
* 599 69
+ 142 17273
* 599 70
+ 127 17275
= 17274 17276
spec 17269 70 4363
= 17267 1
* 15328 5
+ 142 17280
* 606 127
* 17282 17
+ 282 17283
= 17284 1
+ 282 15328
= 17286 1
= 15870 1
+ 127 15329
* 17282 5
+ 142 17290
= 17291 1
* 1 8242
+ 17293 127
* 606 163
+ 142 17295
= 1 17296
= 17296 1
+ 127 17293
spec 7723 17293 7724
= 17296 143
= 17295 1
* 599 1379
* 606 10104
= 17304 1
* 1 15328
* 5 17282
= 17307 59
spec 11571 17 11572
refl 17306
law 17310
subst 17308 15328 8242 17309 17311
* 9365 17
* 845 1
* 5 2601
= 17314 17315
spec 85 599 10111
spec 17316 17 17317
* 1554 17
* 15881 127
= 17320 1058
spec 11571 1 11572
refl 17319
law 17323
subst 17321 1554 9365 17322 17324
= 1 17320
* 15881 1
* 606 59
= 17327 17328
* 15902 1
* 777 59
= 17330 17331
all 17332
spec 86 599 4363
spec 17333 1 17334
spec 17329 17 17335
subst 17326 17319 17303 17336 17324
subst 17305 17319 17313 17325 17337
subst 17305 17313 17306 17318 17338
subst 17305 17306 17293 17312 17339
= 17295 2601
refl 17275
law 17342
subst 17341 70 1379 15113 17343
subst 17302 17303 17293 17340 17344
refl 17276
law 17346
subst 17301 17275 17293 17345 17347
subst 17298 17299 17294 17300 17348
subst 17297 17276 17294 17349 17347
= 17291 143
= 17290 1
* 8242 1
* 8257 5
= 17354 1
* 17 9365
* 127 845
= 17357 1
* 1379 599
spec 15479 599 15480
* 70 599
* 163 606
= 17362 8233
refl 17361
law 17364
subst 17363 70 1379 15113 17365
= 1 17362
spec 10126 599 15491
subst 17367 17361 17356 17368 17365
subst 17358 17361 17359 17366 17369
subst 17358 17359 17293 17360 17370
* 17 1554
* 127 15881
= 17373 341
refl 17372
law 17375
subst 17374 1554 9365 17322 17376
* 8257 1
* 127 2601
= 17378 17379
spec 15489 599 15490
spec 17380 1 17381
subst 17355 17372 17356 17377 17382
subst 17355 17356 17293 17371 17383
= 17290 64
refl 15329
law 17386
subst 17385 15328 8242 17309 17387
subst 17352 17353 17293 17384 17388
refl 17289
law 17390
subst 17351 15329 17293 17389 17391
subst 17292 17299 17294 17300 17392
subst 17292 17294 17276 17350 17393
+ 142 64
= 15870 17395
= 1 17282
refl 15328
law 17398
subst 17397 15328 282 4363 17399
refl 2212
law 17401
subst 17396 282 15328 17400 17402
subst 17288 17289 17276 17394 17403
subst 17287 2212 17276 17404 4363
+ 282 1379
= 17284 17406
refl 17281
law 17408
subst 17407 15328 282 4363 17409
subst 17285 2211 17276 17405 17410
* 5 8242
+ 17412 142
= 1 17284
+ 142 17412
spec 7676 17412 7677
= 17284 1344
= 17283 1
* 8242 5
* 8257 17
= 17420 1
* 17 937
* 17 606
* 127 17423
= 17424 1
* 10094 599
= 15470 15496
spec 10127 17 10128
spec 17427 599 17428
* 69 599
* 436 606
= 17431 8233
refl 17430
law 17433
subst 17432 69 10094 15003 17434
= 1 17431
= 1235 15459
spec 15489 5 15490
spec 17437 599 17438
subst 17436 17430 17422 17439 17434
subst 17425 17430 17426 17435 17440
subst 17425 17426 17412 17429 17441
* 17 15330
* 606 17
* 127 17444
= 17445 341
spec 11571 5 11572
refl 17443
law 17448
subst 17446 15330 937 17447 17449
spec 17380 5 17381
subst 17421 17443 17422 17450 17451
subst 17421 17422 17412 17442 17452
= 17283 1379
refl 17280
law 17455
subst 17454 15328 8242 17309 17456
subst 17418 17419 17412 17453 17457
subst 17417 17280 17412 17458 17409
subst 17285 17415 17413 17416 17459
subst 17414 17281 17413 17460 17409
= 17267 1344
= 17266 1
* 599 10094
* 606 2464
= 17465 1
* 5 15328
* 17 17282
= 17468 70
refl 17467
law 17470
subst 17469 15328 8242 17309 17471
* 937 17
* 17423 1
* 17 2601
= 17474 17475
spec 10127 599 10128
spec 17476 17 17477
* 15330 17
* 17444 127
= 17480 1058
refl 17479
law 17482
subst 17481 15330 937 17447 17483
= 1 17480
* 17444 1
* 606 70
= 17486 17487
spec 17333 5 17334
spec 17488 17 17489
subst 17485 17479 17464 17490 17483
subst 17466 17479 17473 17484 17491
subst 17466 17473 17467 17478 17492
subst 17466 17467 17412 17472 17493
= 17266 2601
refl 17273
law 17496
subst 17495 69 10094 15003 17497
subst 17463 17464 17412 17494 17498
refl 17274
law 17500
subst 17462 17273 17412 17499 17501
subst 17279 17415 17413 17416 17502
subst 17279 17413 17281 17461 17503
subst 17279 17281 17276 17411 17504
mp 17277 17278 17505
intro 17506
mp 17271 17272 17507
intro 17508
mp 17265 4363 17509
intro 17510
gen 17511
mp 2215 4363 17512
intro 17513
dne 17514
mp 17256 4363 17515
intro 17516
gen 17517
mp 2218 4363 17518
intro 17519
dne 17520
mp 17248 4363 17521
intro 17522
gen 17523
mp 2267 4363 17524
intro 17525
dne 17526
intro 17527
intro 17528
gen 17529
gen 17530
gen 17531
gen 17532
mp 2274 17240 17533
intro 17534
spec 15876 1 4363
= 2244 2243
spec 15864 5 4363
+ 142 15321
= 1 17539
refl 2243
law 17541
subst 17540 2243 2244 4363 17542
mp 17537 17538 17543
intro 17544
mp 15866 17536 17545
intro 17546
mp 15878 4363 17547
intro 17548
gen 17549
mp 2247 4363 17550
intro 17551
dne 17552
mp 15869 4363 17553
intro 17554
gen 17555
mp 2250 4363 17556
intro 17557
dne 17558
intro 17559
gen 17560
gen 17561
gen 17562
mp 2264 17535 17563
intro 17564
= 16947 17241
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
all 17570
imp 17571 89
= 17132 17249
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
all 17577
imp 17578 89
+ 606 15902
= 17580 17258
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
all 17585
imp 17586 89
+ 777 14256
+ 599 4077
= 17588 17589
imp 17590 89
all 17591
imp 17592 89
imp 17593 89
all 17594
imp 17595 89
* 777 148
+ 606 17597
= 17598 17258
imp 17599 89
all 17600
imp 17601 89
spec 17594 150 4363
* 606 150
+ 599 17604
* 606 25
+ 142 17606
= 17605 17607
spec 17600 25 4363
= 17598 1
+ 599 17282
+ 17611 15881
* 777 142
+ 606 17613
* 777 17
+ 17614 17615
= 17616 1
+ 282 17444
+ 17618 15881
+ 599 16352
+ 17620 17615
= 17621 1
+ 15882 17444
+ 599 17615
+ 17624 16352
= 17625 1
+ 17249 17444
+ 282 15902
+ 17628 16352
= 17629 1
+ 17423 142
+ 8233 17631
* 777 150
+ 282 17633
= 1 17634
= 17634 1
+ 8233 17423
+ 142 17637
* 127 777
+ 1012 17639
+ 282 17640
= 17641 1
+ 142 17423
+ 8233 17643
+ 282 17639
+ 1012 17645
+ 1012 1
= 17646 17647
spec 7676 17423 7677
refl 17644
law 17650
subst 17648 17643 17631 17649 17651
+ 282 17647
+ 1012 1344
= 17653 17654
spec 7716 8233 7717
spec 17655 17423 17656
subst 17642 17644 17632 17652 17657
= 17634 1344
= 17633 1
* 606 42
+ 5 127
* 777 17662
= 17663 1
+ 2601 17444
+ 15902 16352
= 17666 1
+ 8233 17444
+ 1012 16352
= 17669 17647
= 3872 9511
spec 66 606 4363
spec 17671 17 17672
refl 17668
law 17674
subst 17670 17444 17423 17673 17675
+ 1 16352
= 17666 17677
spec 17671 1 17672
refl 17665
law 17680
subst 17678 2601 8233 17679 17681
subst 17667 17668 17637 17676 17682
* 777 8
+ 15902 3872
= 17684 17685
* 810 8
+ 14256 4077
= 17687 17688
all 17689
spec 74 606 4363
spec 17690 1 17691
spec 17686 17 17692
subst 17664 17665 17637 17683 17693
= 17633 3872
spec 8417 1 8418
refl 17606
law 17697
subst 17695 25 42 17696 17698
subst 17660 17661 17637 17694 17699
refl 17607
law 17701
subst 17659 17606 17637 17700 17702
subst 17636 17638 17632 17658 17703
subst 17635 17607 17632 17704 17702
+ 8233 142
+ 17706 17423
+ 1012 282
+ 17708 17639
= 17709 1
+ 17708 1
= 17711 17654
* 17 810
+ 17713 5
+ 17714 1
+ 17713 8
= 17715 17716
all 17717
spec 23 8233 4363
spec 17718 142 17719
spec 17712 17423 17720
subst 17710 17644 17632 17652 17721
+ 17706 17444
+ 17708 16352
= 17724 17711
refl 17723
law 17726
subst 17725 17444 17423 17673 17727
= 17629 17677
= 17628 1
+ 142 8233
spec 7676 8233 7677
= 17628 1344
refl 17249
law 17734
subst 17733 2601 8233 17679 17735
subst 17730 17731 17706 17732 17736
refl 17627
law 17738
subst 17729 17249 17706 17737 17739
subst 17630 17723 17707 17728 17740
subst 17630 17707 17632 17722 17741
subst 17630 17632 17607 17705 17742
= 17625 17677
refl 17623
law 17745
subst 17744 15882 17249 4363 17746
subst 17626 17627 17607 17743 17747
+ 17423 282
+ 845 17749
= 1 17625
+ 845 282
+ 17752 17423
* 17 777
+ 17754 599
+ 17755 17639
= 17756 1
+ 282 17423
+ 845 17758
+ 599 17639
+ 17754 17760
+ 17754 1
= 17761 17762
spec 6013 17423 6014
refl 17759
law 17765
subst 17763 17758 17749 17764 17766
+ 17755 1
+ 17754 1503
= 17768 17769
* 127 810
+ 17771 5
+ 17772 1
+ 17771 8
= 17773 17774
all 17775
spec 23 845 4363
spec 17776 282 17777
spec 17770 17423 17778
subst 17757 17759 17750 17767 17779
+ 17752 17444
+ 17755 16352
= 17782 17768
refl 17781
law 17784
subst 17783 17444 17423 17673 17785
= 17624 1
+ 282 845
spec 6013 845 6014
= 17624 1503
spec 17671 5 17672
refl 15882
law 17792
subst 17790 15881 845 17791 17793
subst 17787 17788 17752 17789 17794
subst 17744 15882 17752 17795 17746
subst 17626 17781 17753 17786 17796
subst 17626 17753 17750 17780 17797
subst 17751 17623 17750 17798 17746
+ 17749 845
+ 17639 599
+ 17801 17754
= 17802 1
+ 17423 17752
+ 17639 17762
+ 17639 1
+ 17754 17806
= 17805 17807
* 142 810
+ 17809 8
+ 17809 1
+ 5 17811
= 17810 17812
all 17813
spec 34 17423 4363
spec 17814 845 17815
spec 17808 282 17816
+ 17423 17788
+ 599 17754
+ 17639 17819
= 17820 17806
refl 17818
law 17822
subst 17821 17788 17752 17789 17823
+ 17801 1
+ 17639 1503
= 17825 17826
+ 17809 5
+ 17828 1
= 17829 17810
all 17830
spec 23 17423 4363
spec 17831 282 17832
spec 17827 845 17833
subst 17803 17818 17804 17824 17834
subst 17803 17804 17750 17817 17835
+ 17749 15881
+ 17801 17615
= 17838 17825
refl 17837
law 17840
subst 17839 15881 845 17791 17841
+ 1 17615
= 17621 17843
= 17620 1
= 17620 1503
refl 17618
law 17847
subst 17846 17444 17423 17673 17848
subst 17845 17758 17749 17764 17849
refl 17619
law 17851
subst 17844 17618 17749 17850 17852
subst 17622 17837 17800 17842 17853
subst 17622 17800 17750 17836 17854
subst 17622 17750 17623 17799 17855
subst 17622 17623 17607 17748 17856
= 17616 17843
refl 17612
law 17859
subst 17858 17611 17618 4363 17860
subst 17617 17619 17607 17857 17861
+ 8257 599
+ 845 17863
= 1 17616
+ 17863 845
+ 8473 606
+ 17867 17754
= 17868 1
+ 845 599
+ 8257 17870
+ 8473 17762
+ 17754 8475
= 17872 17873
* 282 810
+ 17875 8
+ 17875 1
+ 5 17877
= 17876 17878
all 17879
spec 34 8257 4363
spec 17880 845 17881
spec 17874 599 17882
+ 599 845
+ 8257 17884
+ 606 17754
+ 8473 17886
= 17887 8475
spec 8272 845 8273
refl 17885
law 17890
subst 17888 17884 17870 17889 17891
+ 17867 1
+ 8473 2556
= 17893 17894
+ 17875 5
+ 17896 1
= 17897 17876
all 17898
spec 23 8257 4363
spec 17899 599 17900
spec 17895 845 17901
subst 17869 17885 17871 17892 17902
subst 17869 17871 17864 17883 17903
+ 17863 15881
+ 17867 17615
= 17906 17893
refl 17905
law 17908
subst 17907 15881 845 17791 17909
= 17614 1
+ 599 8257
spec 8272 8257 8273
= 17614 2556
spec 17671 127 17672
refl 17611
law 17916
subst 17914 17282 8257 17915 17917
subst 17911 17912 17863 17913 17918
subst 17858 17611 17863 17919 17860
subst 17617 17905 17866 17910 17920
subst 17617 17866 17864 17904 17921
subst 17865 17612 17864 17922 17860
+ 845 8257
+ 599 17924
+ 17754 8473
+ 606 17926
= 17927 1
+ 845 17912
+ 606 8473
+ 17754 17930
= 17931 17762
refl 17929
law 17933
subst 17932 17912 17863 17913 17934
+ 606 17762
+ 17754 2556
= 17936 17937
spec 8284 845 8285
spec 17938 8257 17939
subst 17928 17929 17864 17935 17940
= 17598 2556
= 17597 1
* 606 17662
* 777 12149
= 17945 1
+ 15881 17282
+ 17615 17613
= 17948 1
+ 845 17282
+ 17754 17613
= 17951 17762
refl 17950
law 17953
subst 17952 17282 8257 17915 17954
+ 1 17613
= 17948 17956
refl 17947
law 17958
subst 17957 15881 845 17791 17959
subst 17949 17950 17924 17955 17960
* 777 25
+ 17615 3872
= 17962 17963
spec 17690 5 17691
spec 17964 127 17965
subst 17946 17947 17924 17961 17966
= 17597 3872
spec 7723 5 7724
refl 17604
law 17970
subst 17968 150 17662 17969 17971
subst 17943 17944 17924 17967 17972
refl 17605
law 17974
subst 17942 17604 17924 17973 17975
subst 17610 17925 17864 17941 17976
subst 17610 17864 17612 17923 17977
subst 17610 17612 17607 17862 17978
mp 17608 17609 17979
intro 17980
mp 17602 17603 17981
intro 17982
mp 17596 4363 17983
intro 17984
gen 17985
mp 17252 4363 17986
intro 17987
dne 17988
mp 17587 4363 17989
intro 17990
gen 17991
mp 17255 4363 17992
intro 17993
dne 17994
mp 17579 4363 17995
intro 17996
gen 17997
mp 2215 4363 17998
intro 17999
dne 18000
mp 17572 4363 18001
intro 18002
gen 18003
mp 2218 4363 18004
intro 18005
dne 18006
intro 18007
intro 18008
gen 18009
gen 18010
gen 18011
gen 18012
mp 2241 17565 18013
intro 18014
+ 127 161
= 1428 18016
imp 18017 89
all 18018
imp 18019 89
= 1428 161
imp 18021 89
all 18022
imp 18023 89
= 1283 8506
imp 18025 89
all 18026
imp 18027 89
= 1283 142
imp 18029 89
all 18030
imp 18031 89
imp 18028 18032
imp 1287 18033
= 1554 18
imp 18035 89
all 18036
imp 18037 89
= 1554 17
imp 18039 89
all 18040
imp 18041 89
imp 18038 18042
imp 1597 18043
all 18044
spec 2196 127 4363
spec 18045 17 18046
spec 18034 163 18047
= 163 163
spec 18022 5 4363
refl 163
law 18051
mp 18049 18050 18052
intro 18053
mp 18024 18048 18054
= 341 2198
spec 18018 1 4363
= 2242 1
= 1 18016
refl 2198
law 18060
subst 18059 2198 2199 4363 18061
+ 0 2242
= 1 18063
= 18063 1
+ 0 1058
spec 3 1058 4363
= 18063 2
refl 2199
law 18069
subst 18068 341 1058 14543 18070
subst 18065 18066 1058 18067 18071
subst 18064 2199 1058 18072 18070
subst 18058 1058 2199 18073 14543
subst 18058 2199 2198 18062 18074
mp 18056 18057 18075
intro 18076
mp 18020 18055 18077
mp 2268 4363 18078
intro 18079
gen 18080
mp 2202 4363 18081
intro 18082
dne 18083
mp 345 4363 18084
intro 18085
gen 18086
mp 2205 4363 18087
intro 18088
dne 18089
intro 18090
gen 18091
gen 18092
mp 2209 18015 18093
intro 18094
= 341 5971
imp 18096 89
all 18097
imp 18098 89
= 1428 17
imp 18100 89
all 18101
imp 18102 89
= 1428 18
imp 18104 89
all 18105
imp 18106 89
imp 18107 1432
imp 18103 18108
spec 11752 1 11753
spec 18109 5 18110
mp 931 18111 4363
subst 1432 8 13 6042 4363
mp 18099 18112 18113
intro 18114
intro 18115
gen 18116
gen 18117
gen 18118
mp 2197 18095 18119
intro 18120
= 1428 2654
imp 18122 89
all 18123
= 1283 127
imp 18125 89
all 18126
imp 18127 89
+ 6925 1
= 18129 142
imp 18130 89
all 18131
imp 18132 89
spec 102 142 4363
subst 1597 0 17 16829 18134
intro 18135
= 128 0
imp 18137 89
all 18138
imp 18139 89
spec 2100 17 4363
+ 7654 1
+ 0 142
= 18142 18143
imp 18144 89
all 18145
imp 18146 89
+ 0 5
= 8507 18148
imp 18149 89
all 18150
imp 18151 89
= 143 0
imp 18153 89
all 18154
imp 18155 89
imp 18152 18156
= 7685 18
imp 18158 89
all 18159
imp 18160 89
imp 18161 11804
all 18162
spec 181 17 4363
spec 18163 0 18164
spec 18157 127 18165
= 18129 18143
imp 18167 89
all 18168
imp 18169 89
= 18142 6925
imp 18171 89
all 18172
imp 18173 89
= 7682 6929
imp 18175 89
all 18176
imp 18177 89
+ 6929 1
= 18179 5
imp 18180 89
all 18181
imp 18182 89
= 7682 5
imp 18184 89
all 18185
imp 18186 89
imp 18183 18187
imp 18178 18188
+ 0 127
+ 282 599
+ 18191 1
= 18192 17
imp 18193 89
all 18194
imp 18195 89
= 18192 5
imp 18197 89
all 18198
imp 18199 89
imp 123 18200
imp 18196 18201
all 18202
+ 17 127
spec 140 18204 4363
spec 18203 2654 18205
spec 18189 18190 18206
= 18204 2654
= 7654 1
imp 18209 18187
spec 125 18204 4363
spec 18210 2654 18211
spec 7723 17 7724
refl 2654
law 18214
subst 13303 2654 18204 18213 18215
mp 18208 18212 18216
mp 18174 18207 18217
= 143 18143
imp 18219 89
all 18220
imp 18221 89
= 18179 282
imp 18223 89
all 18224
imp 18225 89
imp 11808 18183
imp 18226 18227
+ 599 282
+ 18229 1
= 18230 17
imp 18231 89
all 18232
imp 18233 89
= 18230 5
imp 18235 89
all 18236
imp 18237 89
imp 123 18238
imp 18234 18239
all 18240
spec 140 2654 4363
spec 18241 127 18242
spec 18228 18190 18243
mp 18133 18244 4363
= 127 18190
imp 10775 11808
spec 125 127 4363
spec 18247 18190 18248
= 1 18143
spec 3 127 4363
refl 18190
law 18252
subst 18250 18190 127 18251 18253
mp 18246 18249 18254
mp 18222 18245 18255
mp 18170 18218 18256
mp 18147 18166 18257
mp 18140 18141 18258
mp 1233 18136 18259
intro 18260
= 16298 142
imp 18262 89
all 18263
imp 18264 89
= 18129 2210
imp 18266 89
all 18267
imp 18268 89
= 18179 15328
imp 18270 89
all 18271
imp 18272 89
+ 15328 1
= 18274 5
imp 18275 89
all 18276
imp 18277 89
imp 18278 18183
imp 18273 18279
spec 18241 1428 18242
spec 18280 127 18281
= 2654 1428
= 6925 1
imp 18284 18183
spec 125 2654 4363
spec 18285 1428 18286
= 1 2210
refl 1428
law 18289
subst 18288 1428 2654 4363 18290
mp 18283 18287 18291
mp 18269 18282 18292
= 16089 142
imp 18294 89
all 18295
imp 18296 89
= 16298 15321
imp 18298 89
all 18299
imp 18300 89
= 18274 14363
imp 18302 89
all 18303
imp 18304 89
+ 14363 1
= 18306 5
imp 18307 89
all 18308
imp 18309 89
imp 18310 18278
imp 18305 18311
+ 17282 1
= 18313 17
imp 18314 89
all 18315
imp 18316 89
= 18313 5
imp 18318 89
all 18319
imp 18320 89
imp 123 18321
imp 18317 18322
all 18323
spec 140 1428 4363
spec 18324 2242 18325
spec 18312 127 18326
= 1344 282
imp 18328 89
all 18329
imp 18330 89
= 1503 599
imp 18332 89
all 18333
imp 18334 89
= 18274 15330
imp 18336 89
all 18337
imp 18338 89
imp 123 18339
imp 18335 18340
= 2556 606
imp 18342 89
all 18343
imp 18344 89
+ 17444 1
= 18346 15881
imp 18347 89
all 18348
imp 18349 89
imp 123 18350
imp 18345 18351
all 18352
= 3825 127
imp 18354 89
all 18355
imp 18356 89
+ 17615 1
= 18358 163
imp 18359 89
all 18360
imp 18361 89
imp 123 18362
imp 18357 18363
all 18364
all 18365
spec 172 142 4363
spec 18366 142 18367
spec 18353 1 18368
spec 18341 5 18369
spec 107 142 4363
mp 18331 18370 18371
imp 375 367
spec 221 5 4363
spec 18373 1 18374
mp 215 18375 4363
mp 219 18372 18376
mp 18301 18327 18377
= 2242 127
= 15321 1
imp 18380 18310
spec 125 2242 4363
spec 18381 127 18382
mp 18379 18383 4363
mp 18297 18378 18384
mp 18265 18293 18385
mp 18133 18261 18386
mp 18128 4363 18387
intro 18388
= 1554 142
imp 18390 89
all 18391
imp 18392 89
spec 18391 1 4363
= 15862 6925
+ 1 15330
= 18396 7722
= 15330 142
imp 18397 18398
+ 1 17444
= 18400 13
= 17444 5
imp 18401 18402
all 18403
spec 46 1283 4363
spec 18404 127 18405
spec 18399 142 18406
= 16947 1
+ 15321 1283
+ 14363 15330
= 18410 1
* 282 25
* 599 150
= 18413 1
= 18413 1554
refl 18412
law 18416
subst 18415 25 5 4363 18417
subst 18414 2210 6925 4363 18418
= 1 18413
* 599 128
+ 14363 1554
= 18421 18422
* 606 8
+ 15881 2601
= 18424 18425
all 18426
spec 74 282 4363
spec 18427 17 18428
spec 18423 1 18429
subst 18420 18412 18409 18430 18417
subst 18411 18412 6925 18419 18431
= 16947 18396
= 1 14363
refl 15321
law 18435
subst 18434 15321 142 4363 18436
refl 15862
law 18438
subst 18433 142 15321 18437 18439
subst 18408 18409 6925 18432 18440
mp 18395 18407 18441
mp 18125 18394 18442
intro 18443
mp 18393 4363 18444
intro 18445
gen 18446
mp 122 4363 18447
intro 18448
dne 18449
mp 18128 4363 18450
intro 18451
mp 215 18389 18452
intro 18453
dne 18454
mp 18128 4363 18455
intro 18456
gen 18457
mp 18124 4363 18458
intro 18459
dne 18460
mp 18103 4363 18461
intro 18462
gen 18463
mp 344 4363 18464
intro 18465
dne 18466
intro 18467
intro 18468
gen 18469
gen 18470
gen 18471
mp 2192 18121 18472
intro 18473
mp 2167 4363 4363
intro 18475
intro 18476
mp 2169 4363 18477
intro 18478
dne 18479
mp 371 4363 4363
intro 18481
intro 18482
mp 2166 18480 18483
intro 18484
dne 18485
mp 371 4363 18486
mp 2169 4363 16998
intro 18488
dne 18489
mp 503 4363 18490
imp 584 503
imp 455 18492
all 18493
imp 18494 89
imp 11874 18495
imp 18496 89
imp 18497 89
imp 15125 18498
mp 18497 4363 4363
intro 18500
intro 18501
mp 18499 4363 18502
intro 18503
dne 18504
mp 18494 4363 4363
intro 18506
intro 18507
mp 18496 18505 18508
intro 18509
dne 18510
spec 18493 1 18511
mp 584 18512 4363
mp 503 18513 4363
intro 18514
intro 18515
gen 18516
mp 2173 18491 18517
intro 18518
mp 2176 18487 18519
intro 18520
intro 18521
gen 18522
gen 18523
gen 18524
mp 2183 18474 18525
intro 18526
imp 2138 89
all 18528
imp 18529 89
imp 16082 89
all 18531
imp 18532 89
spec 18531 1 4363
imp 2309 16082
imp 2350 16112
all 18536
imp 16204 16138
all 18538
all 18539
spec 2142 127 4363
spec 18540 17 18541
spec 18537 5 18542
spec 18535 1 18543
mp 2116 18544 4363
mp 2138 18534 18545
intro 18546
mp 18533 4363 18547
intro 18548
gen 18549
mp 2118 4363 18550
intro 18551
dne 18552
mp 18530 4363 18553
intro 18554
gen 18555
mp 2121 16740 18556
intro 18557
dne 18558
mp 2159 4363 18559
intro 18560
= 5 5
imp 206 18562
+ 59 17
= 18564 17
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
imp 201 18569
imp 18570 89
imp 332 18571
imp 18572 89
imp 18563 18573
imp 18574 89
spec 2157 5 4363
intro 7479
mp 18563 4363 18577
mp 18572 18578 16798
intro 18579
mp 18575 18576 18580
intro 18581
mp 2159 4363 18582
intro 18583
mp 207 18561 18584
intro 18585
dne 18586
gen 18587
gen 18588
mp 2161 18527 18589
intro 18590
mp 2126 4363 16833
mp 510 4363 16826
spec 2129 5 4363
mp 2115 4363 16219
intro 18595
dne 18596
mp 2113 18594 18597
intro 18598
mp 2131 18593 18599
intro 18600
intro 18601
mp 2135 18592 18602
intro 18603
intro 18604
gen 18605
gen 18606
gen 18607
gen 18608
mp 2143 18591 18609
intro 18610
spec 425 1 4363
mp 332 18612 4363
imp 15994 89
all 18614
imp 18615 89
imp 16007 89
all 18617
imp 18618 89
subst 2003 5 208 4363 7479
= 7 183
imp 18621 89
all 18622
imp 18623 89
+ 1797 5
= 18625 142
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
imp 18624 18630
imp 18631 89
imp 18632 89
all 18633
spec 403 1 4363
spec 402 17 18635
+ 16554 1
= 18637 282
imp 18638 89
imp 15651 18639
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
all 18645
imp 18646 89
= 7 650
imp 18648 89
all 18649
imp 18650 89
+ 655 1
= 18652 599
imp 18653 89
imp 18651 18654
imp 18655 89
imp 18656 89
all 18657
imp 18658 89
imp 18659 89
all 18660
imp 18661 89
spec 18660 1 4363
imp 673 18627
imp 18664 89
spec 18642 5 4363
mp 673 4363 4363
mp 18626 18667 4363
intro 18668
mp 18665 18666 18669
intro 18670
mp 18644 18663 18671
intro 18672
mp 18662 4363 18673
intro 18674
gen 18675
mp 18628 4363 18676
intro 18677
dne 18678
intro 18679
mp 18629 4363 4363
intro 18681
intro 18682
mp 18631 4363 18683
intro 18684
dne 18685
mp 18629 18680 18686
intro 18687
mp 18624 4363 4363
intro 18689
intro 18690
mp 18631 4363 18691
intro 18692
dne 18693
mp 18624 18688 18694
intro 18695
mp 18632 18696 4363
mp 18647 4363 18697
intro 18698
gen 18699
mp 18634 18636 18700
intro 18701
dne 18702
subst 18619 208 5 18620 18703
mp 18616 4363 18704
intro 18705
gen 18706
mp 211 18613 18707
intro 18708
dne 18709
intro 18710
gen 18711
gen 18712
mp 2125 18611 18713
intro 18714
mp 102 4363 15434
spec 92 1 4363
mp 92 4363 18717
gen 12122
mp 2104 18718 18719
intro 18720
mp 2107 18716 18721
intro 18722
gen 18723
mp 2111 18715 18724
intro 18725
spec 229 1 4363
spec 228 0 18727
mp 2099 18728 4363
mp 112 18729 11823
intro 18730
gen 18731
mp 2101 18726 18732
intro 18733
imp 2632 2595
imp 18735 89
imp 18736 89
all 18737
imp 18738 89
imp 18739 2609
imp 18740 89
imp 18741 89
imp 2757 18742
imp 18743 89
imp 18744 89
imp 2618 18745
imp 18746 89
imp 3531 2759
imp 18748 89
imp 18749 89
all 18750
imp 18751 89
imp 18752 2767
imp 18753 89
imp 18754 89
imp 10142 18755
imp 18756 89
imp 18757 89
imp 3517 18758
imp 18759 89
= 17 142
imp 18760 18761
imp 18747 18762
imp 8894 12011
imp 13538 18764
all 18765
all 18766
imp 6311 1350
imp 4275 9473
imp 18769 89
imp 18770 89
all 18771
imp 18772 89
imp 18773 9486
imp 18774 89
imp 18775 89
imp 18768 18776
imp 18777 89
imp 18778 89
imp 4244 18779
imp 18780 89
imp 5555 13107
imp 18782 89
imp 18783 89
all 18784
imp 18785 89
imp 18786 13115
imp 18787 89
imp 18788 89
imp 14726 18789
imp 18790 89
imp 18791 89
imp 5539 18792
imp 18793 89
imp 18794 1610
imp 18781 18795
all 18796
all 18797
all 18798
imp 5115 1543
imp 18800 89
imp 18801 89
all 18802
imp 18803 89
imp 1553 9590
imp 5124 18805
imp 18806 89
imp 18804 18807
imp 18808 89
imp 18809 89
imp 1510 18810
imp 18811 89
imp 18812 89
imp 5084 18813
imp 18814 89
imp 12534 1610
imp 18815 18816
all 18817
all 18818
all 18819
all 18820
spec 1617 282 4363
spec 18821 142 18822
spec 18799 5 18823
spec 18767 1 18824
spec 12042 127 18825
spec 18763 17 18826
mp 1609 18827 4363
mp 1570 18828 4363
mp 16045 4363 18829
intro 18830
gen 18831
mp 2088 4363 18832
intro 18833
dne 18834
intro 18835
gen 18836
intro 18837
gen 18838
gen 18839
gen 18840
gen 18841
mp 2096 18734 18842
intro 18843
imp 1796 89
all 18845
spec 1972 5 4363
imp 1908 89
all 18848
imp 18849 89
imp 1671 1993
imp 18851 1728
imp 18852 89
imp 18853 89
all 18854
spec 2038 1 4363
spec 2037 5 18856
imp 2898 3693
imp 18858 89
imp 18859 89
all 18860
imp 18861 89
imp 18862 89
all 18863
imp 18864 89
spec 18863 1 4363
imp 2042 1199
imp 18867 89
imp 18868 89
imp 262 18869
imp 18870 89
imp 18871 89
all 18872
imp 18873 89
imp 18874 89
all 18875
imp 18876 89
imp 18877 18854
imp 18878 89
spec 1906 5 4363
mp 18877 4363 4363
mp 18853 18881 4363
intro 18882
mp 18879 18880 18883
intro 18884
mp 1908 18866 18885
intro 18886
mp 18865 4363 18887
intro 18888
gen 18889
mp 18855 18857 18890
intro 18891
dne 18892
mp 18850 4363 18893
intro 18894
gen 18895
mp 18846 18847 18896
intro 18897
dne 18898
gen 18899
gen 18900
mp 2086 18844 18901
intro 18902
imp 3614 89
= 25 51
imp 18905 89
all 18906
imp 18907 89
imp 18908 1468
imp 10302 1418
imp 18910 89
imp 18911 89
all 18912
imp 18913 89
imp 1234 3054
imp 2002 18915
imp 18916 89
imp 18914 18917
imp 18918 89
imp 18919 89
imp 11923 18920
imp 18921 89
imp 18922 89
imp 18909 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
imp 3614 18928
imp 18904 1468
imp 18930 89
imp 18929 18931
imp 18932 89
spec 2035 0 4363
mp 3614 4363 4363
intro 18935
dne 18936
intro 18937
mp 18929 4363 18938
mp 18930 18939 12090
intro 18940
mp 18933 18934 18941
intro 18942
mp 2037 4363 18943
intro 18944
imp 2028 89
all 18946
spec 1997 1 4363
spec 1996 5 18948
imp 1730 89
all 18950
imp 18951 89
spec 18950 1 4363
mp 2029 4363 12121
mp 2009 4363 4363
intro 18955
dne 18956
intro 18957
mp 2031 18954 18958
intro 18959
mp 2034 18953 18960
intro 18961
mp 18952 4363 18962
intro 18963
gen 18964
mp 18947 18949 18965
intro 18966
dne 18967
mp 2037 4363 18968
intro 18969
mp 18904 18945 18970
intro 18971
dne 18972
gen 18973
gen 18974
mp 2039 18903 18975
intro 18976
imp 11894 89
all 18978
imp 18979 89
spec 1997 5 4363
spec 18980 1 18981
imp 1657 89
all 18983
imp 18984 89
imp 2089 89
all 18986
imp 18987 89
spec 18986 5 4363
spec 1637 1 4363
mp 1444 18990 4363
intro 18991
mp 1639 18989 18992
intro 18993
mp 18988 4363 18994
intro 18995
gen 18996
mp 1992 4363 18997
intro 18998
dne 18999
mp 18985 4363 19000
intro 19001
gen 19002
mp 1995 18982 19003
intro 19004
dne 19005
gen 19006
gen 19007
mp 1998 18977 19008
intro 19009
imp 466 18980
all 19011
all 19012
= 7 6
imp 19014 89
all 19015
imp 19016 89
imp 18624 18980
imp 4477 89
all 19019
imp 19020 89
imp 466 19021
all 19022
spec 19023 208 4363
spec 19018 1 19024
spec 107 208 4363
mp 19017 19025 19026
gen 19027
intro 19028
all 19018
imp 19012 19030
all 19031
= 7 0
imp 19033 89
all 19034
imp 19035 89
imp 19036 1996
all 19037
ind 19012
imp 112 201
imp 266 19040
spec 11722 0 11723
spec 19041 1 19042
mp 19036 19043 4363
mp 112 19044 11823
mp 195 11709 19045
intro 19046
dne 19047
intro 19048
gen 19049
mp 19038 19039 19050
imp 1466 89
imp 1415 1468
imp 11937 1848
imp 19054 89
imp 19055 89
all 19056
imp 19057 89
imp 19058 2061
imp 19059 89
imp 19060 89
imp 19053 19061
imp 19062 89
imp 19063 89
imp 11922 19064
imp 19065 89
imp 19066 89
all 19067
imp 19068 89
spec 18978 0 4363
imp 1466 1468
imp 12095 968
imp 19072 89
imp 19073 89
imp 262 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
= 64 5
imp 19083 89
imp 19082 19084
imp 19085 89
imp 19086 89
all 19087
imp 19088 89
imp 207 1482
imp 1480 19090
imp 19091 89
imp 19089 19092
imp 19093 89
imp 19094 89
imp 16781 19095
imp 19096 89
imp 19097 89
imp 19071 19098
imp 19099 89
spec 19067 1 4363
mp 19071 4363 12090
imp 10291 306
imp 19103 89
imp 19104 89
imp 262 19105
imp 19106 89
imp 19107 89
all 19108
imp 19109 89
imp 19110 89
all 19111
imp 19112 89
imp 56 89
imp 19113 19114
imp 19115 89
spec 19087 51 4363
spec 317 17 4363
mp 19113 4363 19118
mp 56 19119 9000
intro 19120
mp 19116 19117 19121
intro 19122
mp 19089 4363 19123
mp 19091 19124 12122
intro 19125
mp 19094 16796 19126
intro 19127
mp 19097 19102 19128
intro 19129
mp 19100 19101 19130
intro 19131
mp 19069 19070 19132
intro 19133
mp 18980 4363 19134
intro 19135
imp 1586 1620
imp 19137 89
imp 19138 89
all 19139
imp 19140 89
imp 1387 1598
imp 1552 19142
imp 19143 89
imp 19141 19144
imp 19145 89
imp 19146 89
imp 1641 19147
imp 19148 89
imp 19149 89
imp 1571 19150
imp 19151 89
imp 19152 89
all 19153
imp 19154 89
imp 19155 89
all 19156
imp 19157 89
imp 2793 1418
imp 19159 89
imp 19160 89
all 19161
imp 19162 89
imp 19163 12179
imp 19164 89
imp 19165 89
imp 1417 19166
imp 19167 89
imp 19168 89
imp 2779 19169
imp 19170 89
imp 19171 89
all 19172
imp 19173 89
imp 19174 89
all 19175
imp 19176 89
imp 510 19177
spec 19178 1 4363
+ 249 1
= 19180 17
imp 19181 89
all 19182
imp 19183 89
= 7 249
imp 19185 89
all 19186
imp 19187 89
s 12107
= 184 19189
imp 19190 89
all 19191
imp 19192 89
+ 19189 1
= 19194 5
imp 19195 89
all 19196
imp 19197 89
imp 19198 201
imp 19193 19199
s 55
spec 11722 19201 11723
spec 19200 5 19202
= 208 19201
= 6 1
imp 19205 201
spec 125 208 4363
spec 19206 19201 19207
= 1 249
= 249 1
spec 15 1 4363
spec 14 51 19211
+ 5 51
= 1 19213
= 19213 1
s 4640
s 4647
= 19217 208
refl 19216
law 19219
subst 19218 4640 1 4650 19220
addS 1 0
law 19222
subst 19215 19216 208 19221 19223
refl 3469
law 19225
subst 19214 3469 208 19224 19226
= 249 208
refl 19201
law 19229
subst 19228 55 1 9000 19230
subst 19210 208 3469 19227 19231
subst 19210 3469 319 19212 19232
subst 19209 19201 319 19233 19230
subst 19205 3469 319 19212 19227
subst 19205 319 19201 19234 19235
mp 19204 19208 19236
mp 19188 19203 19237
= 2346 17
imp 19239 89
all 19240
imp 19241 89
= 19180 2242
imp 19243 89
all 19244
imp 19245 89
= 19194 15321
imp 19247 89
all 19248
imp 19249 89
= 16089 5
imp 19251 89
all 19252
imp 19253 89
imp 19254 19198
imp 19250 19255
* 51 127
s 19257
+ 19258 1
= 19259 17
imp 19260 89
all 19261
imp 19262 89
= 19259 5
imp 19264 89
all 19265
imp 19266 89
imp 123 19267
imp 19263 19268
all 19269
spec 140 19201 4363
spec 19270 341 19271
spec 19256 5 19272
= 19194 2210
imp 19274 89
all 19275
imp 19276 89
imp 123 19277
imp 328 19278
imp 1248 19279
= 19194 15330
imp 19281 89
all 19282
imp 19283 89
imp 123 19284
imp 328 19285
imp 1552 19286
all 19287
= 19194 163
imp 19289 89
all 19290
imp 19291 89
imp 123 19292
imp 328 19293
imp 1480 19294
all 19295
all 19296
spec 1989 51 4363
spec 19297 127 19298
spec 19288 1 19299
spec 19280 1 19300
imp 1414 89
imp 11808 89
imp 19303 2345
spec 646 127 4363
spec 19304 51 19305
mp 19302 19306 4363
mp 1427 19301 19307
= 1428 0
mul0 127
law 19310
subst 19309 0 1 11767 19311
subst 2351 341 0 19312 15385
mp 1415 4363 19313
intro 19314
mp 206 19315 11825
intro 19316
mp 7615 11824 19317
mp 332 19308 19318
spec 107 1 4363
mp 107 19319 19320
mp 19246 19273 19321
imp 18058 19254
spec 125 341 4363
spec 19323 5 19324
mp 928 19325 4363
mp 19242 19322 19326
mp 19184 19238 19327
mp 466 19179 19328
imp 2809 89
all 19330
imp 19331 89
imp 13011 89
all 19333
imp 19334 89
imp 13075 89
all 19336
imp 19337 89
= 386 0
imp 3829 19339
imp 2554 19339
= 184 3479
imp 19342 89
all 19343
imp 19344 89
imp 19345 3848
all 19346
all 19347
s 1296
* 19349 5
s 19350
= 752 19351
imp 19352 89
all 19353
imp 19354 89
* 1 19351
+ 19356 127
= 17 19357
imp 19358 89
all 19359
imp 19360 89
imp 19361 89
imp 19355 19362
imp 19363 89
imp 19364 89
imp 19348 19365
imp 19366 89
imp 19367 89
imp 262 19368
imp 19369 89
imp 19370 89
all 19371
imp 19372 89
imp 19373 89
all 19374
imp 19375 89
imp 19376 2759
imp 19377 89
imp 19378 89
all 19379
imp 19380 89
imp 19381 13000
imp 19382 89
imp 19383 89
imp 19341 19384
imp 19385 89
imp 19386 89
imp 19340 19387
imp 19388 89
imp 19389 89
all 19390
imp 19391 89
spec 19336 183 4363
= 183 0
imp 2560 19394
imp 1509 19394
imp 4548 2579
all 19397
all 19398
imp 19399 4568
imp 19400 89
imp 19401 89
imp 262 19402
imp 19403 89
imp 19404 89
all 19405
imp 19406 89
imp 19407 89
all 19408
imp 19409 89
= 1379 282
imp 19411 89
imp 19410 19412
imp 19413 89
imp 19414 89
all 19415
imp 19416 89
imp 1553 2606
imp 2542 19418
imp 19419 89
imp 19417 19420
imp 19421 89
imp 19422 89
imp 19396 19423
imp 19424 89
imp 19425 89
imp 19395 19426
imp 19427 89
spec 19390 5 4363
mp 2560 4363 4363
intro 19430
dne 19431
intro 19432
mp 19395 4363 19433
mp 1509 4363 4363
intro 19435
dne 19436
intro 19437
mp 19396 4363 19438
imp 10316 1527
all 19440
all 19441
s 17771
+ 19443 1
= 19444 10322
imp 19445 89
all 19446
imp 19447 89
+ 10327 17771
= 17 19449
imp 19450 89
all 19451
imp 19452 89
imp 19453 89
imp 19448 19454
imp 19455 89
imp 19456 89
imp 19442 19457
imp 19458 89
imp 19459 89
imp 262 19460
imp 19461 89
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
all 19466
imp 19467 89
* 9365 5
= 19469 142
imp 19470 89
imp 19468 19471
imp 19472 89
spec 19415 9365 4363
* 127 1249
s 19475
+ 19476 1
= 19477 4554
imp 19478 89
all 19479
imp 19480 89
+ 4559 19475
= 17 19482
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
imp 19481 19487
imp 19488 89
imp 19489 89
imp 19399 19490
imp 19491 89
imp 19492 89
imp 262 19493
imp 19494 89
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
imp 2632 19501
imp 880 3848
all 19503
all 19504
* 127 1511
s 19506
+ 19507 1
= 19508 889
imp 19509 89
all 19510
imp 19511 89
+ 894 19506
= 17 19513
imp 19514 89
all 19515
imp 19516 89
imp 19517 89
imp 19512 19518
imp 19519 89
imp 19520 89
imp 19505 19521
imp 19522 89
imp 19523 89
imp 262 19524
imp 19525 89
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
all 19530
imp 19531 89
imp 9428 19532
all 19533
spec 917 599 4363
spec 19534 17 19535
spec 19502 1 19536
mp 1586 19537 4363
mp 19468 4363 19538
* 845 17
= 19540 1
* 599 64
* 606 10094
= 19543 1
= 19543 2601
refl 19542
law 19546
subst 19545 64 127 4363 19547
subst 19544 14363 142 4363 19548
* 1 937
= 1 19543
* 1 15330
* 5 17444
= 19553 59
refl 19552
law 19555
subst 19554 15330 937 17447 19556
spec 17316 5 17317
* 1554 5
* 15881 17
= 19560 1379
refl 19559
law 19562
subst 19561 1554 9365 17322 19563
= 1 19560
spec 17329 5 17335
subst 19565 19559 19542 19566 19563
subst 19544 19559 19469 19564 19567
subst 19544 19469 19552 19558 19568
subst 19544 19552 19550 19557 19569
subst 19551 19542 19550 19570 19547
subst 19541 19552 19550 19557 19558
subst 19541 19550 19542 19571 19572
subst 19541 19542 142 19549 19573
mp 19470 19539 19574
intro 19575
mp 19473 19474 19576
intro 19577
mp 19417 4363 19578
mp 2542 4363 4363
= 2601 0
subst 1838 127 0 4363 5960
mul0 599
law 19583
subst 19581 0 127 19582 19584
* 606 142
= 1 19586
refl 14363
law 19588
subst 19587 14363 142 4363 19589
subst 4858 14363 0 19585 19590
mp 1509 4363 19591
intro 19592
mp 1387 19580 19593
intro 19594
intro 19595
mp 19419 19579 19596
intro 19597
mp 19422 19439 19598
intro 19599
mp 19425 19434 19600
intro 19601
mp 19428 19429 19602
intro 19603
mp 19392 19393 19604
intro 19605
intro 19606
mp 1280 4363 4363
intro 19608
intro 19609
mp 4459 4363 19610
intro 19611
dne 19612
mp 1280 19607 19613
intro 19614
mp 1586 4363 4363
intro 19616
intro 19617
mp 4459 4363 19618
intro 19619
dne 19620
mp 1586 19615 19621
intro 19622
mp 4460 19623 4363
mp 19338 4363 19624
intro 19625
gen 19626
mp 4462 4363 19627
intro 19628
dne 19629
intro 19630
mp 4465 4363 4363
intro 19632
intro 19633
mp 4467 4363 19634
intro 19635
dne 19636
mp 4465 19631 19637
intro 19638
mp 4463 4363 4363
intro 19640
intro 19641
mp 4467 4363 19642
intro 19643
dne 19644
mp 4463 19639 19645
intro 19646
mp 4468 4363 4363
intro 19648
intro 19649
mp 4470 4363 19650
intro 19651
dne 19652
mp 4468 19647 19653
intro 19654
mp 1417 4363 4363
intro 19656
intro 19657
mp 4470 4363 19658
intro 19659
dne 19660
mp 1417 19655 19661
intro 19662
mp 4471 4363 4363
intro 19664
intro 19665
mp 4473 4363 19666
intro 19667
dne 19668
mp 4471 19663 19669
intro 19670
mp 1571 4363 4363
intro 19672
intro 19673
mp 4473 4363 19674
intro 19675
dne 19676
mp 1571 19671 19677
intro 19678
mp 4474 19679 4363
mp 19335 4363 19680
intro 19681
gen 19682
mp 4476 4363 19683
intro 19684
dne 19685
mp 19332 4363 19686
intro 19687
gen 19688
mp 19020 19329 19689
intro 19690
dne 19691
mp 19158 4363 19692
intro 19693
gen 19694
mp 930 4363 19695
intro 19696
dne 19697
mp 18980 4363 19698
intro 19699
mp 1482 19136 19700
intro 19701
dne 19702
mp 18980 4363 19703
intro 19704
mp 206 4363 4363
intro 19706
dne 19707
intro 19708
intro 19709
mp 19091 19124 19710
intro 19711
mp 19094 16796 19712
intro 19713
mp 19097 19102 19714
intro 19715
mp 19100 19101 19716
intro 19717
mp 19069 19070 19718
intro 19719
mp 18980 4363 19720
intro 19721
mp 207 19705 19722
intro 19723
dne 19724
mp 18980 4363 19725
intro 19726
imp 722 3607
imp 1427 19728
spec 9843 17 9844
spec 19729 51 19730
mp 1480 19731 4363
mp 1466 19732 4363
mp 9833 9834 19733
intro 19734
dne 19735
intro 19736
intro 19737
mp 19091 19124 19738
intro 19739
mp 19094 16796 19740
intro 19741
mp 19097 19102 19742
intro 19743
mp 19100 19101 19744
intro 19745
mp 19069 19070 19746
intro 19747
mp 18980 4363 19748
intro 19749
mp 19052 19727 19750
intro 19751
dne 19752
intro 19753
imp 2304 19177
spec 19755 1 4363
imp 136 201
imp 827 19757
spec 11722 5 11723
spec 19758 17 19759
mp 466 19760 4363
= 752 6
imp 19762 89
all 19763
imp 19764 89
imp 19765 136
spec 355 5 4363
spec 19766 17 19767
mp 673 19768 4363
mp 462 19761 19769
mp 510 19756 19770
intro 19771
gen 19772
mp 19023 19754 19773
intro 19774
gen 19775
intro 19776
gen 19777
mp 19032 19051 19778
mp 19013 19029 19779
gen 19780
mp 1998 19010 19781
intro 19782
* 648 17
+ 19784 1
= 19785 163
imp 19786 89
all 19787
imp 19788 89
= 1979 19784
imp 19790 89
all 19791
imp 19792 89
* 650 127
= 1140 19794
imp 19795 89
all 19796
imp 19797 89
+ 19794 1
= 19799 5
imp 19800 89
all 19801
imp 19802 89
= 1140 5
imp 19804 89
all 19805
imp 19806 89
imp 19803 19807
imp 19798 19808
* 599 142
s 19810
+ 19811 1
= 19812 17
imp 19813 89
all 19814
imp 19815 89
= 19812 5
imp 19817 89
all 19818
imp 19819 89
imp 123 19820
imp 19816 19821
all 19822
s 163
spec 140 19824 4363
spec 19823 16554 19825
spec 19809 70 19826
+ 161 51
+ 19828 1
= 19829 19784
imp 19830 89
all 19831
imp 19832 89
= 1979 19828
imp 19834 89
all 19835
imp 19836 89
+ 1138 51
= 1140 19838
imp 19839 89
all 19840
imp 19841 89
+ 19838 1
= 19843 5
imp 19844 89
all 19845
imp 19846 89
imp 19847 19807
imp 19842 19848
+ 163 51
spec 19823 19850 19825
spec 19849 16554 19851
= 19824 19850
= 1978 1
imp 19854 19807
spec 125 19824 4363
spec 19855 19850 19856
+ 51 10104
= 1 19828
= 19828 1
+ 10104 51
+ 2459 1
+ 1 2459
= 19862 19863
spec 15 10104 4363
spec 19864 51 19865
= 19828 3469
spec 10596 5 10597
refl 19850
law 19869
subst 19867 163 10104 19868 19870
subst 19860 19861 19858 19866 19871
subst 19859 19850 19858 19872 19870
s 10104
+ 2459 51
= 1 19875
= 19875 1
+ 10104 0
s 19878
+ 2459 0
s 19880
= 19881 208
add0 10104
law 19883
refl 19879
law 19885
subst 19882 19878 10104 19884 19886
addS 10104 0
law 19888
subst 19877 19879 19874 19887 19889
refl 19861
law 19891
subst 19876 19861 19874 19890 19892
= 1978 208
refl 19824
law 19895
subst 19894 163 10104 19868 19896
subst 19854 19874 19861 19893 19897
subst 19854 19861 19858 19866 19898
subst 19854 19858 19850 19873 19899
mp 19853 19857 19900
mp 19837 19852 19901
+ 161 17
+ 19903 1
= 19904 19784
imp 19905 89
all 19906
imp 19907 89
= 19829 19903
imp 19909 89
all 19910
imp 19911 89
+ 1138 127
= 19843 19913
imp 19914 89
all 19915
imp 19916 89
+ 19913 1
= 19918 5
imp 19919 89
all 19920
imp 19921 89
imp 19922 19847
imp 19917 19923
+ 19810 51
+ 19925 1
= 19926 17
imp 19927 89
all 19928
imp 19929 89
= 19926 5
imp 19931 89
all 19932
imp 19933 89
imp 123 19934
imp 19930 19935
all 19936
+ 163 5
spec 140 19850 4363
spec 19937 19938 19939
spec 19924 16554 19940
= 162 161
imp 19942 89
all 19943
imp 19944 89
+ 1138 1
= 19946 1138
imp 19947 89
all 19948
imp 19949 89
+ 1138 5
= 19843 19951
imp 19952 89
all 19953
imp 19954 89
imp 332 19955
imp 19950 19956
+ 19810 1
= 19958 19810
imp 19959 89
all 19960
imp 19961 89
+ 19810 17
+ 19963 1
+ 19810 5
= 19964 19965
imp 19966 89
all 19967
imp 19968 89
imp 123 19969
imp 19962 19970
all 19971
* 606 282
+ 19973 1
= 19974 127
imp 19975 89
all 19976
imp 19977 89
+ 19973 17
+ 19979 1
= 19980 150
imp 19981 89
all 19982
imp 19983 89
imp 123 19984
imp 19978 19985
all 19986
all 19987
spec 159 163 4363
spec 19988 163 19989
spec 19972 51 19990
spec 19957 5 19991
spec 107 163 4363
mp 19945 19992 19993
mp 328 19994 4363
mp 19912 19941 19995
= 19938 16554
= 19903 1
imp 19998 19922
spec 125 19938 4363
spec 19999 16554 20000
+ 5 10104
= 1 19784
= 19784 1
* 7700 5
* 7662 17
= 20006 1
+ 248 163
+ 12107 161
= 20009 1
+ 5 163
+ 17 161
= 20012 25
refl 20011
law 20014
subst 20013 163 10104 19868 20015
+ 1 161
= 20009 20017
spec 56 5 4363
refl 20008
law 20020
subst 20018 248 5 20019 20021
subst 20010 20011 20002 20016 20022
* 7662 1
+ 55 1428
= 20024 20025
spec 8382 127 8383
spec 20026 5 20027
subst 20007 20008 20002 20023 20028
= 19784 1379
= 648 1
= 1 7651
= 7651 1
= 11613 208
refl 8425
law 20035
subst 20034 8424 127 16038 20036
addS 127 0
law 20038
subst 20033 8425 386 20037 20039
refl 7482
law 20041
subst 20032 7482 386 20040 20042
subst 20031 7482 7700 7725 20043
refl 16554
law 20045
subst 20030 386 7700 20044 20046
subst 20004 20005 20002 20029 20047
subst 20003 16554 20002 20048 20046
+ 10104 5
spec 19864 5 19865
= 19903 42
refl 19938
law 20053
subst 20052 163 10104 19868 20054
subst 19998 20050 20002 20051 20055
subst 19998 20002 16554 20049 20056
mp 19997 20001 20057
mp 19908 19996 20058
mp 19833 19902 20059
mp 19793 19827 20060
= 3330 142
imp 20062 89
all 20063
imp 20064 89
= 19799 2242
imp 20066 89
all 20067
imp 20068 89
imp 136 20069
imp 20065 20070
= 4376 282
imp 20072 89
all 20073
imp 20074 89
* 876 17
+ 20076 1
= 20077 2210
imp 20078 89
all 20079
imp 20080 89
imp 123 20081
imp 20075 20082
all 20083
= 8655 127
imp 20085 89
all 20086
imp 20087 89
+ 12219 1
= 20089 163
imp 20090 89
all 20091
imp 20092 89
imp 123 20093
imp 20088 20094
all 20095
all 20096
spec 172 386 4363
spec 20097 17 20098
spec 20084 5 20099
spec 20071 1 20100
mp 1977 20101 4363
mp 123 20102 4363
mp 19789 20061 20103
intro 20104
intro 20105
intro 20106
gen 20107
gen 20108
gen 20109
gen 20110
mp 1990 19783 20111
intro 20112
imp 1782 89
all 20114
imp 20115 89
imp 1972 20116
all 20117
imp 1766 89
all 20119
imp 20120 89
ind 1972
spec 20119 51 4363
mp 1925 20123 4363
intro 20124
mp 20121 20122 20125
imp 12853 89
all 20127
imp 20128 89
spec 20127 58 4363
s 19794
+ 20131 1
= 20132 10322
imp 20133 89
all 20134
imp 20135 89
+ 10327 19794
= 17 20137
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
imp 20136 20142
imp 20143 89
imp 20144 89
imp 12842 20145
imp 20146 89
imp 20147 89
imp 262 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
all 20154
imp 20155 89
imp 1796 20156
spec 1968 5 4363
spec 20157 1 20158
mp 1939 20159 4363
mp 1966 20130 20160
intro 20161
mp 20129 4363 20162
intro 20163
gen 20164
mp 1971 4363 20165
intro 20166
dne 20167
intro 20168
gen 20169
mp 20118 20126 20170
mp 1973 20113 20171
intro 20172
* 650 142
s 20174
+ 20175 1
= 20176 10322
imp 20177 89
all 20178
imp 20179 89
+ 10327 20174
= 17 20181
imp 20182 89
all 20183
imp 20184 89
imp 20185 89
imp 20180 20186
imp 20187 89
imp 20188 89
imp 12842 20189
imp 20190 89
imp 20191 89
imp 262 20192
imp 20193 89
imp 20194 89
all 20195
imp 20196 89
imp 20197 89
all 20198
imp 20199 89
* 876 282
s 20201
+ 20202 1
= 20203 4554
imp 20204 89
all 20205
imp 20206 89
+ 4559 20201
= 17 20208
imp 20209 89
all 20210
imp 20211 89
imp 20212 89
imp 20207 20213
imp 20214 89
imp 20215 89
imp 4551 20216
imp 20217 89
imp 20218 89
imp 262 20219
imp 20220 89
imp 20221 89
all 20222
imp 20223 89
imp 20224 89
all 20225
imp 20226 89
= 7 468
imp 20228 89
all 20229
imp 20230 89
* 1 468
+ 20232 5
= 599 20233
imp 20234 89
all 20235
imp 20236 89
imp 20237 89
imp 20231 20238
imp 20239 89
imp 20240 281
imp 4548 20241
all 20242
all 20243
imp 20244 89
imp 20215 20245
imp 20246 89
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
all 20251
imp 615 281
imp 19345 20253
all 20254
all 20255
imp 20256 89
imp 19364 20257
imp 20258 89
imp 20259 89
all 20260
imp 20261 89
imp 20262 89
all 20263
imp 20264 89
* 386 17
= 810 779
imp 20267 89
all 20268
imp 20269 89
imp 20270 89
imp 776 20271
imp 20272 89
imp 20273 281
imp 770 20274
all 20275
all 20276
imp 20277 89
imp 766 20278
imp 20279 89
imp 20280 89
all 20281
imp 20282 89
imp 20283 89
all 20284
imp 20285 89
all 20286
all 20287
spec 802 5 4363
spec 20288 1 20289
spec 800 386 20290
spec 20265 20266 20291
imp 19345 1752
all 20293
all 20294
* 1296 599
s 20296
+ 20297 1
= 20298 19351
imp 20299 89
all 20300
imp 20301 89
+ 19356 20296
= 17 20303
imp 20304 89
all 20305
imp 20306 89
imp 20307 89
imp 20302 20308
imp 20309 89
imp 20310 89
imp 20295 20311
imp 20312 89
imp 20313 89
imp 262 20314
imp 20315 89
imp 20316 89
all 20317
imp 20318 89
imp 20319 89
all 20320
imp 20321 89
* 2871 606
s 20323
+ 20324 1
= 20325 2963
imp 20326 89
all 20327
imp 20328 89
+ 2968 20323
= 17 20330
imp 20331 89
all 20332
imp 20333 89
imp 20334 89
imp 20329 20335
imp 20336 89
imp 20337 89
imp 2960 20338
imp 20339 89
imp 20340 89
imp 262 20341
imp 20342 89
imp 20343 89
all 20344
imp 20345 89
imp 20346 89
all 20347
imp 20348 89
= 127 255
imp 20350 89
all 20351
imp 20352 89
imp 20353 89
imp 253 20354
imp 20355 89
= 282 274
imp 20357 89
all 20358
imp 20359 89
imp 20360 89
imp 272 20361
imp 20362 89
= 282 1744
imp 20364 89
all 20365
imp 20366 89
imp 20367 89
imp 1743 20368
imp 20369 89
imp 20363 20370
imp 19345 20371
all 20372
all 20373
= 127 20303
imp 20375 89
all 20376
imp 20377 89
imp 20378 89
imp 20302 20379
imp 20380 89
imp 20381 89
imp 20374 20382
imp 20383 89
imp 20384 89
imp 20356 20385
imp 20386 89
imp 20387 89
all 20388
imp 20389 89
spec 20347 5 4363
spec 20388 1 4363
= 247 19258
imp 20393 89
all 20394
imp 20395 89
* 1 19258
+ 20397 51
= 142 20398
imp 20399 89
all 20400
imp 20401 89
imp 20402 89
imp 20396 20403
imp 20404 89
= 319 876
imp 20406 89
all 20407
imp 20408 89
* 51 142
s 20410
= 7 20411
imp 20412 89
all 20413
imp 20414 89
* 1 20411
+ 20416 5
= 282 20417
imp 20418 89
all 20419
imp 20420 89
imp 20421 89
imp 20415 20422
imp 20423 89
= 7 19189
imp 20425 89
all 20426
imp 20427 89
* 1 19189
+ 20429 5
= 127 20430
imp 20431 89
all 20432
imp 20433 89
imp 20434 89
imp 20428 20435
imp 20436 89
imp 20424 20437
imp 7613 20438
spec 20243 0 4363
spec 20439 51 20440
spec 323 282 4363
mp 20409 20441 20442
mp 20405 20443 4363
mp 262 4363 20444
= 5 606
imp 20446 89
* 286 282
s 20448
= 1739 20449
imp 20450 89
all 20451
imp 20452 89
* 1 20449
+ 20454 1737
= 599 20455
imp 20456 89
all 20457
imp 20458 89
imp 20459 89
imp 20453 20460
imp 20461 89
+ 286 1
= 20463 2871
imp 20464 89
all 20465
imp 20466 89
s 386
+ 20468 1
= 20469 3479
imp 20470 89
all 20471
imp 20472 89
* 20468 599
s 20474
= 7 20475
imp 20476 89
all 20477
imp 20478 89
* 1 20475
+ 20480 5
= 606 20481
imp 20482 89
all 20483
imp 20484 89
imp 20485 89
imp 20479 20486
imp 20487 89
* 20468 142
s 20489
= 7 20490
imp 20491 89
all 20492
imp 20493 89
* 1 20490
+ 20495 5
= 282 20496
imp 20497 89
all 20498
imp 20499 89
imp 20500 89
imp 20494 20501
imp 20502 89
imp 20488 20503
imp 20473 20504
imp 786 20240
imp 2957 20506
all 20507
spec 20508 6 4363
spec 20505 58 20509
= 20469 6
imp 20511 89
all 20512
imp 20513 89
imp 11719 20514
spec 190 6 4363
spec 20515 606 20516
mp 1180 20517 4363
mp 20467 20510 20518
* 386 599
s 20520
= 7 20521
imp 20522 89
all 20523
imp 20524 89
* 1 20521
+ 20526 5
= 606 20527
imp 20528 89
all 20529
imp 20530 89
imp 20531 89
imp 20525 20532
imp 20533 89
s 16554
+ 20535 1
= 20536 20475
imp 20537 89
all 20538
imp 20539 89
+ 20480 16554
= 606 20541
imp 20542 89
all 20543
imp 20544 89
imp 20545 89
imp 20540 20546
imp 20547 89
imp 20534 20548
imp 16351 20549
* 286 606
s 20551
= 1739 20552
imp 20553 89
all 20554
imp 20555 89
* 1 20552
+ 20557 1737
= 777 20558
imp 20559 89
all 20560
imp 20561 89
imp 20562 89
imp 20556 20563
imp 20564 89
imp 786 20565
imp 2867 20566
all 20567
spec 20568 5 4363
spec 20550 1 20569
mp 1180 20570 4363
all 20508
imp 5217 820
all 20573
all 20574
= 752 3479
imp 20576 89
all 20577
imp 20578 89
imp 711 20534
imp 20579 20580
imp 20575 20581
* 183 810
s 20583
= 7 20584
imp 20585 89
all 20586
imp 20587 89
* 1 20584
+ 20589 5
= 1249 20590
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
imp 20588 20595
imp 20596 89
imp 20597 786
imp 5337 20598
all 20599
all 20600
imp 20240 786
imp 2957 20602
imp 20601 20603
all 20604
* 183 1249
s 20606
= 7 20607
imp 20608 89
all 20609
imp 20610 89
* 1 20607
+ 20612 5
= 1511 20613
imp 20614 89
all 20615
imp 20616 89
imp 20617 89
imp 20611 20618
imp 20619 89
imp 20620 819
imp 598 20621
all 20622
all 20623
imp 615 819
imp 827 20625
imp 20624 20626
all 20627
all 20628
* 183 1511
s 20630
= 7 20631
imp 20632 89
all 20633
imp 20634 89
* 1 20631
+ 20636 5
= 2563 20637
imp 20638 89
all 20639
imp 20640 89
imp 20641 89
imp 20635 20642
imp 20643 89
= 1249 608
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
imp 605 20649
imp 20650 89
imp 20644 20651
imp 598 20652
all 20653
all 20654
= 777 730
imp 20656 89
all 20657
imp 20658 89
imp 20659 89
imp 728 20660
imp 20661 89
imp 20662 20597
imp 827 20663
imp 20655 20664
all 20665
all 20666
all 20667
* 183 2563
s 20669
= 7 20670
imp 20671 89
all 20672
imp 20673 89
* 1 20670
+ 20675 5
= 3832 20676
imp 20677 89
all 20678
imp 20679 89
imp 20680 89
imp 20674 20681
imp 20682 89
imp 20683 615
imp 598 20684
all 20685
all 20686
imp 834 20620
imp 827 20688
imp 20687 20689
all 20690
all 20691
all 20692
all 20693
= 4037 812
imp 20695 89
all 20696
imp 20697 89
imp 20698 89
imp 809 20699
imp 20700 89
imp 20701 615
imp 598 20702
all 20703
all 20704
= 2563 608
imp 20706 89
all 20707
imp 20708 89
imp 20709 89
imp 605 20710
imp 20711 89
imp 834 20712
imp 827 20713
imp 20705 20714
all 20715
all 20716
all 20717
all 20718
all 20719
spec 843 282 4363
spec 20720 142 20721
spec 20694 127 20722
spec 20668 17 20723
spec 20629 1296 20724
spec 20605 5 20725
spec 20582 1 20726
mp 20572 20727 4363
mp 4548 20728 4363
mp 281 20729 4363
mp 20240 20571 20730
mp 20462 20519 20731
intro 20732
= 25 777
imp 20734 89
all 20735
imp 20736 89
imp 2352 11719
imp 136 20738
spec 225 5 4363
spec 20739 606 20740
spec 19766 606 19767
mp 4548 20742 4363
mp 20737 20741 20743
mp 20447 20744 4363
mp 1180 20733 20745
mp 1751 4363 20746
intro 20747
* 6 17
s 20749
+ 20750 1
* 10420 142
s 20752
= 20751 20753
imp 20754 89
all 20755
imp 20756 89
* 1 20753
+ 20758 20749
= 282 20759
imp 20760 89
all 20761
imp 20762 89
imp 20763 89
imp 20757 20764
imp 20765 89
subst 2003 5 606 4363 7479
+ 3715 1
* 5221 142
s 20769
= 20768 20770
imp 20771 89
all 20772
imp 20773 89
* 1 20770
+ 20775 3714
= 282 20776
imp 20777 89
all 20778
imp 20779 89
imp 20780 89
imp 20774 20781
imp 20782 89
s 12222
= 7 20784
imp 20785 89
all 20786
imp 20787 89
* 1 20784
+ 20789 5
= 142 20790
imp 20791 89
all 20792
imp 20793 89
imp 20794 89
imp 20788 20795
imp 20796 89
= 8655 20784
imp 20798 89
all 20799
imp 20800 89
+ 20789 606
= 142 20802
imp 20803 89
all 20804
imp 20805 89
imp 20806 89
imp 20801 20807
imp 20808 89
= 8706 12647
imp 20810 89
all 20811
imp 20812 89
* 1 12647
+ 20814 777
= 282 20815
imp 20816 89
all 20817
imp 20818 89
imp 20819 89
imp 20813 20820
imp 20821 89
= 7 12647
imp 20823 89
all 20824
imp 20825 89
+ 20814 5
= 282 20827
imp 20828 89
all 20829
imp 20830 89
imp 20831 89
imp 20826 20832
imp 20833 89
imp 20834 16644
imp 20822 20835
s 12344
= 184 20837
imp 20838 89
all 20839
imp 20840 89
* 1 20837
+ 20842 17
= 599 20843
imp 20844 89
all 20845
imp 20846 89
imp 20847 89
imp 20841 20848
imp 20849 89
= 7 20837
imp 20851 89
all 20852
imp 20853 89
+ 20842 5
= 599 20855
imp 20856 89
all 20857
imp 20858 89
imp 20859 89
imp 20854 20860
imp 20861 89
imp 20862 119
imp 20850 20863
all 20864
= 184 20521
imp 20866 89
all 20867
imp 20868 89
+ 20526 17
= 606 20870
imp 20871 89
all 20872
imp 20873 89
imp 20874 89
imp 20869 20875
imp 20876 89
imp 20534 119
imp 20877 20878
all 20879
all 20880
= 777 549
imp 20882 89
all 20883
imp 20884 89
imp 20885 89
imp 547 20886
imp 20887 89
= 777 704
imp 20889 89
all 20890
imp 20891 89
imp 20892 89
imp 703 20893
imp 20894 89
imp 20895 119
imp 20888 20896
all 20897
all 20898
all 20899
spec 717 127 4363
spec 20900 17 20901
spec 20881 606 20902
spec 20865 599 20903
spec 20836 1 20904
* 2871 282
s 20906
= 8655 20907
imp 20908 89
all 20909
imp 20910 89
* 1 20907
+ 20912 606
= 599 20913
imp 20914 89
all 20915
imp 20916 89
imp 20917 89
imp 20911 20918
imp 20919 89
= 8706 2871
imp 20921 89
all 20922
imp 20923 89
+ 3479 1
= 20925 3479
imp 20926 89
all 20927
imp 20928 89
* 3479 599
s 20930
= 7 20931
imp 20932 89
all 20933
imp 20934 89
* 1 20931
+ 20936 5
= 606 20937
imp 20938 89
all 20939
imp 20940 89
imp 20941 89
imp 20935 20942
imp 20943 89
imp 20944 20834
imp 20929 20945
spec 20508 606 4363
spec 20946 599 20947
spec 107 1296 4363
mp 20924 20948 20949
mp 20920 20950 4363
mp 20809 20905 20951
= 184 512
imp 20953 89
all 20954
imp 20955 89
* 1 512
+ 20957 17
= 282 20958
imp 20959 89
all 20960
imp 20961 89
imp 20962 89
imp 20956 20963
imp 20964 89
subst 20965 5 606 4363 4363
mp 20797 20952 20966
subst 20783 599 1 20967 4363
subst 20766 606 5 20767 20968
mp 1751 4363 20969
intro 20970
mp 20447 20748 20971
intro 20972
dne 20973
intro 20974
intro 20975
gen 20976
gen 20977
mp 4551 4363 20978
mp 20215 20979 4363
intro 20980
mp 20218 20445 20981
intro 20982
mp 20221 20392 20983
intro 20984
mp 20390 20391 20985
intro 20986
intro 20987
mp 20244 4363 4363
intro 20989
intro 20990
mp 20246 4363 20991
intro 20992
dne 20993
mp 20244 20988 20994
intro 20995
mp 20215 4363 4363
intro 20997
intro 20998
mp 20246 4363 20999
intro 21000
dne 21001
mp 20215 20996 21002
intro 21003
mp 20247 21004 4363
mp 20349 4363 21005
intro 21006
gen 21007
mp 20249 4363 21008
intro 21009
dne 21010
mp 20322 4363 21011
intro 21012
gen 21013
mp 20252 20292 21014
intro 21015
dne 21016
intro 21017
mp 766 4363 4363
intro 21019
intro 21020
mp 1929 4363 21021
intro 21022
dne 21023
mp 766 21018 21024
intro 21025
mp 1928 4363 4363
intro 21027
intro 21028
mp 1929 4363 21029
intro 21030
dne 21031
mp 1928 21026 21032
intro 21033
mp 1930 4363 4363
intro 21035
intro 21036
mp 1932 4363 21037
intro 21038
dne 21039
mp 1930 21034 21040
intro 21041
mp 262 4363 4363
intro 21043
intro 21044
mp 1932 4363 21045
intro 21046
dne 21047
mp 262 21042 21048
intro 21049
mp 1933 21050 4363
mp 20227 4363 21051
intro 21052
gen 21053
mp 1935 4363 21054
intro 21055
dne 21056
mp 20200 4363 21057
intro 21058
gen 21059
mp 1938 4363 21060
intro 21061
dne 21062
intro 21063
gen 21064
gen 21065
mp 1969 20173 21066
intro 21067
= 51 255
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
imp 253 21073
imp 21074 89
= 51 274
imp 21076 89
all 21077
imp 21078 89
imp 21079 89
imp 272 21080
imp 21081 89
= 51 1744
imp 21083 89
all 21084
imp 21085 89
imp 21086 89
imp 1743 21087
imp 21088 89
imp 21082 21089
imp 266 21090
all 21091
all 21092
imp 21075 89
imp 21093 21094
imp 21095 89
imp 21096 89
imp 21075 21097
imp 21098 89
imp 21099 89
all 21100
imp 21101 89
spec 1923 51 4363
s 8341
= 247 21104
imp 21105 89
all 21106
imp 21107 89
* 1 21104
+ 21109 51
= 51 21110
imp 21111 89
all 21112
imp 21113 89
imp 21114 89
imp 21108 21115
imp 21116 89
* 183 51
s 21118
= 7 21119
imp 21120 89
all 21121
imp 21122 89
* 1 21119
+ 21124 5
= 51 21125
imp 21126 89
all 21127
imp 21128 89
imp 21129 89
imp 21123 21130
imp 21131 89
* 286 51
s 21133
= 1739 21134
imp 21135 89
all 21136
imp 21137 89
* 1 21134
+ 21139 1737
= 51 21140
imp 21141 89
all 21142
imp 21143 89
imp 21144 89
imp 21138 21145
imp 21146 89
imp 21132 21147
imp 266 21148
all 21149
all 21150
imp 21117 89
imp 21151 21152
imp 21153 89
imp 21154 89
imp 21117 21155
imp 21156 89
spec 21100 51 4363
+ 246 0
= 21159 21104
spec 21106 0 4363
= 21159 1
+ 51 51
= 1 21104
= 21104 1
= 1 21163
= 21163 1
+ 51 0
s 21168
= 21169 208
add0 51
law 21171
refl 21169
law 21173
subst 21170 21168 51 21172 21174
addS 51 0
law 21176
subst 21167 21169 246 21175 21177
refl 21163
law 21179
subst 21166 21163 246 21178 21180
= 21104 208
refl 21104
law 21183
subst 21182 8341 51 8356 21184
subst 21165 246 21163 21181 21185
subst 21164 21104 21163 21186 21184
+ 21163 0
add0 21163
law 21189
= 21159 4640
refl 21159
law 21192
subst 21191 246 21163 21181 21193
subst 21162 21188 21163 21190 21194
subst 21162 21163 21104 21187 21195
mp 21160 21161 21196
intro 21197
mp 21108 4363 21198
* 0 21104
+ 21200 51
= 51 21201
spec 21112 0 4363
= 1 21201
= 21201 1
+ 0 51
spec 3 51 4363
= 21201 3469
= 21200 1
* 0 21163
spec 49 21163 4363
= 21200 48
refl 21200
law 21213
subst 21212 21104 21163 21186 21214
subst 21209 21210 0 21211 21215
refl 21201
law 21217
subst 21208 21200 0 21216 21218
subst 21205 21206 51 21207 21219
subst 21204 21201 51 21220 21218
mp 21202 21203 21221
intro 21222
mp 21114 21199 21223
intro 21224
mp 21117 4363 21225
= 184 17
imp 21227 89
all 21228
imp 21229 89
spec 196 5 4363
= 2 17
imp 21232 89
all 21233
imp 21234 89
= 752 0
imp 21236 89
all 21237
imp 21238 89
imp 112 11719
imp 21239 21240
= 649 17
imp 21242 89
all 21243
imp 21244 89
imp 123 7467
imp 21245 21246
all 21247
spec 140 6 4363
spec 21248 0 21249
spec 21241 5 21250
mp 266 21251 4363
spec 112 5 4363
mp 21235 21252 21253
mp 21230 21231 21254
intro 21255
dne 21256
intro 21257
intro 21258
gen 21259
gen 21260
mp 21151 4363 21261
mp 21117 21262 21225
intro 21263
mp 21154 21226 21264
intro 21265
mp 21157 21158 21266
intro 21267
mp 21102 21103 21268
intro 21269
mp 1925 21068 21270
intro 21271
imp 2898 3010
imp 21273 89
imp 21274 89
all 21275
imp 2833 19174
imp 21277 2847
imp 21278 89
imp 21279 10775
imp 12195 21280
imp 3952 1620
imp 21282 89
imp 21283 89
all 21284
imp 21285 89
imp 21286 12323
imp 21287 89
imp 21288 89
imp 1351 21289
imp 21290 89
imp 21291 89
imp 3938 21292
imp 21293 89
imp 21294 89
all 21295
imp 21296 89
imp 2553 21297
imp 21298 3971
imp 21299 89
imp 12337 119
imp 21300 21301
all 21302
spec 1735 1 4363
spec 1734 142 21304
spec 21303 127 21305
spec 21281 17 21306
imp 12171 1848
imp 21308 89
imp 21309 89
all 21310
imp 21311 89
imp 21312 3151
imp 21313 89
imp 21314 89
imp 3831 21315
imp 21316 89
imp 21317 89
imp 12156 21318
imp 21319 89
imp 21320 89
all 21321
imp 21322 89
imp 2833 21323
imp 21324 12193
imp 21325 89
= 3330 3715
imp 21327 89
all 21328
imp 21329 89
+ 3720 282
= 17 21331
imp 21332 89
all 21333
imp 21334 89
imp 21335 89
imp 21330 21336
imp 21337 89
imp 21338 89
imp 3713 21339
imp 21340 89
imp 21341 89
imp 262 21342
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
imp 3740 2351
imp 21350 21351
= 649 3912
imp 21353 89
all 21354
imp 21355 89
+ 3917 142
= 17 21357
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
imp 21356 21362
imp 21363 89
imp 21364 89
imp 3910 21365
imp 21366 89
imp 21367 89
imp 262 21368
imp 21369 89
imp 21370 89
all 21371
imp 21372 89
imp 21373 89
all 21374
imp 21375 89
imp 3937 119
imp 21376 21377
all 21378
spec 1822 282 4363
spec 21379 5 21380
spec 21352 1 21381
mp 4458 21382 4363
mp 2898 21383 4363
subst 21326 5 1 21384 4363
mp 2946 21307 21385
mp 3009 21386 4363
intro 21387
mp 3009 4363 4363
intro 21389
intro 21390
mp 21273 4363 21391
intro 21392
dne 21393
mp 3009 21388 21394
intro 21395
mp 21273 4363 12802
intro 21397
dne 21398
mp 2898 21396 21399
intro 21400
mp 21274 21401 4363
mp 10774 4363 21402
intro 21403
gen 21404
mp 21276 4363 21405
intro 21406
dne 21407
intro 21408
mp 1874 4363 4363
intro 21410
intro 21411
mp 1876 4363 21412
intro 21413
dne 21414
mp 1874 21409 21415
intro 21416
mp 1837 4363 4363
intro 21418
intro 21419
mp 1876 4363 21420
intro 21421
dne 21422
mp 1837 21417 21423
intro 21424
mp 1877 21425 4363
mp 37 4363 21426
intro 21427
gen 21428
mp 1879 4363 21429
intro 21430
dne 21431
intro 21432
intro 21433
gen 21434
gen 21435
gen 21436
gen 21437
mp 1914 21272 21438
intro 21439
= 649 10322
imp 21441 89
all 21442
imp 21443 89
+ 10327 142
= 17 21445
imp 21446 89
all 21447
imp 21448 89
imp 21449 89
imp 21444 21450
imp 21451 89
imp 21452 89
imp 12842 21453
imp 21454 89
imp 21455 89
imp 262 21456
imp 21457 89
imp 21458 89
all 21459
imp 21460 89
imp 21461 89
all 21462
imp 21463 89
imp 12853 119
imp 21464 21465
all 21466
all 21467
imp 1822 21468
all 21469
= 649 249
imp 21471 89
all 21472
imp 21473 89
+ 254 142
= 17 21475
imp 21476 89
all 21477
imp 21478 89
imp 21479 89
imp 21474 21480
imp 21481 89
imp 21482 89
imp 1755 21483
imp 21484 89
imp 21485 89
imp 262 21486
imp 21487 89
imp 21488 89
all 21489
imp 21490 89
imp 21491 89
all 21492
imp 21493 89
imp 1766 119
imp 21494 21495
all 21496
all 21497
ind 1822
spec 1767 5 4363
mp 21494 21500 4363
subst 2351 51 1 12834 21501
intro 21502
intro 21503
gen 21504
gen 21505
mp 21498 21499 21506
= 17 391
imp 21508 89
imp 2053 21509
imp 21510 89
imp 21511 89
all 21512
= 5 658
imp 21514 89
imp 1837 21515
imp 21516 89
imp 21517 89
all 21518
imp 21519 89
imp 4579 21520
spec 1806 17 4363
spec 21521 5 21522
mp 21464 21523 4363
= 17 658
imp 21525 89
imp 1837 21526
imp 21527 89
imp 21528 89
all 21529
= 649 4554
imp 21531 89
all 21532
imp 21533 89
+ 4559 142
= 17 21535
imp 21536 89
all 21537
imp 21538 89
imp 21539 89
imp 21534 21540
imp 21541 89
imp 21542 89
imp 4551 21543
imp 21544 89
imp 21545 89
imp 262 21546
imp 21547 89
imp 21548 89
all 21549
imp 21550 89
imp 21551 89
all 21552
imp 21553 89
imp 20295 19365
imp 21555 89
imp 21556 89
imp 262 21557
imp 21558 89
imp 21559 89
all 21560
imp 21561 89
imp 21562 89
all 21563
imp 21564 89
* 650 1
= 5 21566
imp 21567 89
imp 2898 21568
imp 21569 89
imp 21570 89
all 21571
imp 21572 89
imp 21565 21573
spec 1806 127 4363
spec 21574 5 21575
mp 21554 21576 4363
* 650 17
= 21578 1
mp 21525 4363 4363
intro 21580
intro 21581
mp 21527 4363 21582
intro 21583
dne 21584
subst 1665 17 658 21585 5207
= 21578 21566
= 649 1298
imp 21588 89
all 21589
imp 21590 89
+ 1303 142
= 17 21592
imp 21593 89
all 21594
imp 21595 89
imp 21596 89
imp 21591 21597
imp 21598 89
imp 21599 89
imp 1826 21600
imp 21601 89
imp 21602 89
imp 262 21603
imp 21604 89
imp 21605 89
all 21606
imp 21607 89
imp 21608 89
all 21609
imp 21610 89
= 3330 2873
imp 21612 89
all 21613
imp 21614 89
+ 2878 282
= 17 21616
imp 21617 89
all 21618
imp 21619 89
imp 21620 89
imp 21615 21621
imp 21622 89
imp 21623 89
imp 2870 21624
imp 21625 89
imp 21626 89
imp 262 21627
imp 21628 89
imp 21629 89
all 21630
imp 21631 89
imp 21632 89
all 21633
imp 21634 89
imp 2898 2351
imp 21635 21636
imp 3740 119
imp 12634 21638
all 21639
spec 21640 5 4363
spec 21637 1 21641
= 127 655
imp 21643 89
imp 21611 21644
mp 21611 4363 4363
intro 21646
intro 21647
mp 21645 4363 21648
intro 21649
dne 21650
mp 21611 21642 21651
mp 21527 4363 21420
intro 21653
dne 21654
mp 1837 21652 21655
refl 655
law 21657
subst 21587 5 1 21656 21658
subst 21579 658 17 21586 21659
mp 21643 4363 4363
intro 21661
intro 21662
mp 21645 4363 21663
intro 21664
dne 21665
subst 10775 655 17 21660 21666
mp 10774 4363 21667
intro 21668
gen 21669
mp 21530 21577 21670
intro 21671
dne 21672
mp 37 4363 21673
intro 21674
gen 21675
mp 21513 21524 21676
intro 21677
dne 21678
intro 21679
intro 21680
gen 21681
gen 21682
intro 21683
gen 21684
mp 21470 21507 21685
mp 1823 21440 21686
intro 21687
imp 21513 89
= 127 658
imp 21690 89
imp 1837 21691
imp 21692 89
imp 21693 89
all 21694
imp 21695 89
s 21578
= 7 21697
imp 21698 89
all 21699
imp 21700 89
* 1 21697
+ 21702 5
= 127 21703
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
imp 21701 21708
imp 21709 89
imp 21710 89
all 21711
imp 20363 89
all 21713
imp 21714 89
all 21715
spec 423 5 4363
spec 21716 1 21717
spec 421 127 21718
= 142 21566
imp 21720 89
imp 2898 21721
imp 21722 89
imp 21723 89
all 21724
imp 21725 89
spec 21724 1 4363
= 142 255
imp 21728 89
all 21729
imp 21730 89
imp 21731 89
imp 253 21732
imp 21733 89
= 599 274
imp 21735 89
all 21736
imp 21737 89
imp 21738 89
imp 272 21739
imp 21740 89
= 599 1744
imp 21742 89
all 21743
imp 21744 89
imp 21745 89
imp 1743 21746
imp 21747 89
imp 21741 21748
imp 1180 21749
all 21750
all 21751
= 184 1185
imp 21753 89
all 21754
imp 21755 89
+ 1190 17
= 142 21757
imp 21758 89
all 21759
imp 21760 89
imp 21761 89
imp 21756 21762
imp 21763 89
imp 21764 89
imp 21752 21765
imp 21766 89
imp 21767 89
imp 21734 21768
imp 21769 89
imp 21770 89
all 21771
imp 21772 89
spec 1835 17 4363
= 247 19189
imp 21775 89
all 21776
imp 21777 89
+ 20429 51
= 127 21779
imp 21780 89
all 21781
imp 21782 89
imp 21783 89
imp 21778 21784
imp 21785 89
* 286 142
s 21787
= 1739 21788
imp 21789 89
all 21790
imp 21791 89
* 1 21788
+ 21793 1737
= 282 21794
imp 21795 89
all 21796
imp 21797 89
imp 21798 89
imp 21792 21799
imp 21800 89
imp 834 21801
imp 1011 21802
all 21803
all 21804
imp 21805 21711
imp 21806 89
imp 21807 89
imp 21786 21808
imp 21809 89
spec 21771 5 4363
mp 21786 4363 4363
= 752 2871
imp 21813 89
all 21814
imp 21815 89
= 7 471
imp 21817 89
all 21818
imp 21819 89
* 1 471
+ 21821 5
= 599 21822
imp 21823 89
all 21824
imp 21825 89
imp 21826 89
imp 21820 21827
imp 21828 89
* 20468 282
s 21830
= 20536 21831
imp 21832 89
all 21833
imp 21834 89
* 1 21831
+ 21836 16554
= 599 21837
imp 21838 89
all 21839
imp 21840 89
imp 21841 89
imp 21835 21842
imp 21843 89
imp 21829 21844
imp 21816 21845
* 286 599
s 21847
= 1739 21848
imp 21849 89
all 21850
imp 21851 89
* 1 21848
+ 21853 1737
= 606 21854
imp 21855 89
all 21856
imp 21857 89
imp 21858 89
imp 21852 21859
imp 21860 89
imp 615 21861
imp 19345 21862
all 21863
spec 21864 5 4363
spec 21846 1 21865
= 2556 1296
imp 21867 89
all 21868
imp 21869 89
imp 9838 11719
imp 7116 21871
spec 21248 599 21249
spec 21872 876 21873
mp 1011 21874 4363
spec 117 599 4363
mp 21870 21875 21876
mp 10316 21866 21877
mp 834 21878 4363
intro 21879
intro 21880
gen 21881
gen 21882
mp 21805 4363 21883
mp 21710 21884 4363
intro 21885
mp 21807 21812 21886
intro 21887
mp 21810 21811 21888
intro 21889
mp 21773 21774 21890
intro 21891
mp 1837 4363 21892
+ 1032 1
* 10320 17
s 21895
= 21894 21896
imp 21897 89
all 21898
imp 21899 89
* 1 21896
+ 21901 1031
= 127 21902
imp 21903 89
all 21904
imp 21905 89
imp 21906 89
imp 21900 21907
imp 21908 89
= 649 21896
imp 21910 89
all 21911
imp 21912 89
+ 21901 142
= 127 21914
imp 21915 89
all 21916
imp 21917 89
imp 21918 89
imp 21913 21919
imp 21920 89
* 4552 127
s 21922
= 3330 21923
imp 21924 89
all 21925
imp 21926 89
* 1 21923
+ 21928 282
= 142 21929
imp 21930 89
all 21931
imp 21932 89
imp 21933 89
imp 21927 21934
imp 21935 89
= 7 21923
imp 21937 89
all 21938
imp 21939 89
+ 21928 5
= 142 21941
imp 21942 89
all 21943
imp 21944 89
imp 21945 89
imp 21940 21946
imp 21947 89
imp 21948 10775
imp 21936 21949
* 19349 142
s 21951
= 184 21952
imp 21953 89
all 21954
imp 21955 89
* 1 21952
+ 21957 17
= 282 21958
imp 21959 89
all 21960
imp 21961 89
imp 21962 89
imp 21956 21963
imp 21964 89
= 7 21952
imp 21966 89
all 21967
imp 21968 89
+ 21957 5
= 282 21970
imp 21971 89
all 21972
imp 21973 89
imp 21974 89
imp 21969 21975
imp 21976 89
imp 21977 119
imp 21965 21978
all 21979
= 184 471
imp 21981 89
all 21982
imp 21983 89
+ 21821 17
= 599 21985
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
imp 21984 21990
imp 21991 89
imp 21829 119
imp 21992 21993
all 21994
all 21995
= 606 549
imp 21997 89
all 21998
imp 21999 89
imp 22000 89
imp 547 22001
imp 22002 89
= 606 704
imp 22004 89
all 22005
imp 22006 89
imp 22007 89
imp 703 22008
imp 22009 89
imp 22010 119
imp 22003 22011
all 22012
all 22013
all 22014
spec 717 17 4363
spec 22015 5 22016
spec 21996 648 22017
spec 21980 127 22018
spec 21950 658 22019
mp 21921 22020 4363
* 876 127
s 22022
= 7 22023
imp 22024 89
all 22025
imp 22026 89
* 1 22023
+ 22028 5
= 142 22029
imp 22030 89
all 22031
imp 22032 89
imp 22033 89
imp 22027 22034
imp 22035 89
+ 1185 1
= 22037 21923
imp 22038 89
all 22039
imp 22040 89
+ 21928 1184
= 142 22042
imp 22043 89
all 22044
imp 22045 89
imp 22046 89
imp 22041 22047
imp 22048 89
imp 22036 22049
imp 10885 22050
imp 10316 21802
all 22052
spec 22053 142 4363
spec 22051 1 22054
mp 10881 22055 10906
mp 21710 22056 4363
mp 21909 22021 22057
mp 21690 21893 22058
intro 22059
mp 21693 21727 22060
intro 22061
mp 21726 4363 22062
intro 22063
gen 22064
mp 21712 21719 22065
intro 22066
dne 22067
intro 22068
mp 995 4363 4363
intro 22070
intro 22071
mp 1772 4363 22072
intro 22073
dne 22074
mp 995 22069 22075
intro 22076
mp 1771 4363 4363
intro 22078
intro 22079
mp 1772 4363 22080
intro 22081
dne 22082
mp 1771 22077 22083
intro 22084
mp 1773 4363 4363
intro 22086
intro 22087
mp 1775 4363 22088
intro 22089
dne 22090
mp 1773 22085 22091
intro 22092
mp 1775 4363 21045
intro 22094
dne 22095
mp 262 22093 22096
intro 22097
mp 1776 22098 4363
mp 21696 4363 22099
intro 22100
gen 22101
mp 1778 4363 22102
intro 22103
dne 22104
mp 21689 4363 22105
intro 22106
gen 22107
mp 1781 4363 22108
intro 22109
dne 22110
intro 22111
gen 22112
gen 22113
mp 1807 21688 22114
intro 22115
= 5 51
= 17 51
= 649 19189
imp 22119 89
all 22120
imp 22121 89
+ 20429 142
= 127 22123
imp 22124 89
all 22125
imp 22126 89
imp 22127 89
imp 22122 22128
imp 22129 89
imp 20437 12920
imp 22130 22131
= 184 19258
imp 22133 89
all 22134
imp 22135 89
+ 20397 17
= 142 22137
imp 22138 89
all 22139
imp 22140 89
imp 22141 89
imp 22136 22142
imp 22143 89
= 7 19258
imp 22145 89
all 22146
imp 22147 89
+ 20397 5
= 142 22149
imp 22150 89
all 22151
imp 22152 89
imp 22153 89
imp 22148 22154
imp 22155 89
imp 22156 119
imp 22144 22157
all 22158
= 599 549
imp 22160 89
all 22161
imp 22162 89
imp 22163 89
imp 547 22164
imp 22165 89
= 599 704
imp 22167 89
all 22168
imp 22169 89
imp 22170 89
imp 703 22171
imp 22172 89
imp 22173 119
imp 22166 22174
all 22175
all 22176
all 22177
spec 717 5 4363
spec 22178 1 22179
spec 715 0 22180
spec 22159 17 22181
spec 22132 51 22182
mp 967 22183 4363
mp 262 22184 4363
intro 22185
mp 967 4363 4363
intro 22187
intro 22188
mp 1756 4363 22189
intro 22190
dne 22191
mp 967 22186 22192
intro 22193
mp 1755 4363 4363
intro 22195
intro 22196
mp 1756 4363 22197
intro 22198
dne 22199
mp 1755 22194 22200
intro 22201
mp 1757 4363 4363
intro 22203
intro 22204
mp 1759 4363 22205
intro 22206
dne 22207
mp 1757 22202 22208
intro 22209
mp 1759 4363 21045
intro 22211
dne 22212
mp 262 22210 22213
intro 22214
mp 1760 22215 4363
mp 22118 4363 22216
intro 22217
gen 22218
mp 1762 4363 22219
intro 22220
dne 22221
mp 22117 4363 22222
intro 22223
gen 22224
mp 1765 4363 22225
intro 22226
dne 22227
intro 22228
gen 22229
mp 1768 22116 22230
intro 22231
mp 1727 4363 4363
intro 22233
intro 22234
mp 1729 4363 22235
intro 22236
dne 22237
mp 1705 22238 4363
subst 3608 1 0 22239 7649
mp 1706 4363 4363
intro 22241
intro 22242
mp 1708 4363 22243
intro 22244
dne 22245
mp 1705 22246 4363
subst 2351 0 1 22240 22247
mp 119 4363 22248
intro 22249
imp 1323 2759
imp 22251 89
imp 22252 89
all 22253
imp 22254 89
imp 2555 1288
imp 1248 22256
imp 22257 89
imp 22255 22258
imp 22259 89
imp 22260 89
imp 2562 22261
imp 22262 89
imp 22263 89
imp 1845 22264
imp 22265 89
imp 22266 89
all 22267
imp 22268 89
imp 1279 2759
imp 22270 89
imp 22271 89
all 22272
imp 22273 89
imp 22274 22258
imp 22275 89
imp 22276 89
imp 3380 22277
imp 22278 89
imp 22279 89
imp 1640 22280
imp 22281 89
imp 22282 89
all 22283
imp 22284 89
imp 22285 2351
imp 22269 22286
imp 3671 8814
imp 22288 89
imp 22289 89
all 22290
imp 22291 89
imp 8820 1598
imp 1552 22293
imp 22294 89
imp 22292 22295
imp 22296 89
imp 22297 89
imp 9341 22298
imp 22299 89
imp 22300 89
imp 3657 22301
imp 22302 89
imp 22303 89
all 22304
imp 22305 89
imp 1586 8814
imp 22307 89
imp 22308 89
all 22309
imp 22310 89
imp 22311 22295
imp 22312 89
imp 22313 89
imp 8812 22314
imp 22315 89
imp 22316 89
imp 1571 22317
imp 22318 89
imp 22319 89
all 22320
imp 22321 89
imp 22322 119
imp 22306 22323
all 22324
imp 2632 1620
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
imp 1387 2642
imp 2542 22331
imp 22332 89
imp 22330 22333
imp 22334 89
imp 22335 89
imp 1351 22336
imp 22337 89
imp 22338 89
imp 2618 22339
imp 22340 89
imp 22341 89
all 22342
imp 22343 89
imp 2793 1620
imp 22345 89
imp 22346 89
all 22347
imp 22348 89
imp 22349 22333
imp 22350 89
imp 22351 89
imp 1641 22352
imp 22353 89
imp 22354 89
imp 2779 22355
imp 22356 89
imp 22357 89
all 22358
imp 22359 89
imp 22360 119
imp 22344 22361
all 22362
all 22363
spec 1662 17 4363
spec 22364 127 22365
spec 22325 5 22366
spec 22287 1 22367
mp 1704 4363 4363
intro 22369
intro 22370
mp 1708 4363 22371
intro 22372
dne 22373
mp 1671 22374 4363
mp 1703 22368 22375
mp 1726 4363 4363
intro 22377
intro 22378
mp 1729 4363 22379
intro 22380
dne 22381
mp 1671 22382 4363
mp 1725 22376 22383
mp 119 4363 22384
intro 22385
mp 1705 22250 22386
intro 22387
dne 22388
intro 22389
intro 22390
gen 22391
gen 22392
gen 22393
gen 22394
mp 1736 22232 22395
intro 22396
imp 3671 1588
imp 22398 89
imp 22399 89
all 22400
imp 22401 89
imp 22402 1601
imp 22403 89
imp 22404 89
imp 1673 22405
imp 22406 89
imp 22407 89
imp 3657 22408
imp 22409 89
imp 22410 89
all 22411
imp 1541 19412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
imp 18042 89
imp 1553 22418
imp 1552 22419
imp 22420 89
imp 22417 22421
imp 22422 89
imp 22423 89
imp 1510 22424
imp 22425 89
imp 22426 89
imp 1508 22427
imp 22428 89
imp 2593 2759
imp 22430 89
imp 22431 89
all 22432
imp 22433 89
imp 22434 2767
imp 22435 89
imp 22436 89
imp 2562 22437
imp 22438 89
imp 22439 89
imp 2561 22440
imp 22441 89
= 142 127
imp 22442 22443
imp 12010 22444
= 3261 606
imp 22446 89
imp 3862 22447
imp 22448 89
imp 22449 89
all 22450
imp 22451 89
= 3872 142
imp 22453 89
all 22454
imp 22455 89
imp 22456 89
imp 8820 22457
imp 3871 22458
imp 22459 89
imp 22452 22460
imp 22461 89
imp 22462 89
imp 10161 22463
imp 22464 89
imp 22465 89
imp 3830 22466
imp 22467 89
imp 8831 16325
imp 22468 22469
all 22470
imp 6226 5369
imp 6161 9393
imp 22473 89
imp 22474 89
all 22475
imp 22476 89
imp 22477 9406
imp 22478 89
imp 22479 89
imp 22472 22480
imp 22481 89
imp 22482 89
imp 6147 22483
imp 22484 89
imp 8894 16341
imp 22485 22486
all 22487
all 22488
spec 18799 127 18823
spec 22489 5 22490
spec 22471 17 22491
spec 22445 1 22492
mp 22429 22493 4363
mp 22410 22494 4363
mp 10774 4363 22495
intro 22496
gen 22497
mp 22412 4363 22498
intro 22499
dne 22500
mp 37 4363 22501
intro 22502
gen 22503
mp 1638 4363 22504
intro 22505
dne 22506
intro 22507
intro 22508
gen 22509
gen 22510
gen 22511
gen 22512
mp 1663 22397 22513
intro 22514
imp 1507 89
= 8 282
imp 22517 89
all 22518
imp 22519 89
imp 22520 10775
imp 11808 22521
spec 229 127 4363
spec 22522 5 22523
imp 1541 2444
all 22525
imp 22526 1329
imp 1329 22526
imp 22528 89
imp 22527 22529
imp 1586 1587
all 22531
imp 2632 2758
all 22533
imp 3531 2826
all 22535
imp 22536 16513
imp 16513 22536
imp 22538 89
imp 22537 22539
imp 22540 89
imp 2642 22541
imp 22534 22542
imp 2555 22543
imp 2542 22544
imp 4794 8813
all 22546
imp 3862 2546
all 22548
= 1503 17
imp 22550 89
all 22551
imp 22552 89
imp 22549 22553
imp 22553 22549
imp 22555 89
imp 22554 22556
imp 22557 89
imp 3877 22558
imp 22547 22559
imp 8820 22560
imp 3871 22561
all 22562
imp 5427 1280
all 22564
imp 6161 584
all 22566
= 2556 17
imp 22568 89
all 22569
imp 22570 89
imp 22567 22571
imp 22571 22567
imp 22573 89
imp 22572 22574
imp 22575 89
imp 4082 22576
imp 22565 22577
imp 1234 22578
imp 4076 22579
all 22580
all 22581
imp 5555 1280
all 22583
imp 4275 584
all 22585
imp 22586 1329
imp 1329 22586
imp 22588 89
imp 22587 22589
imp 22590 89
imp 4290 22591
imp 22584 22592
imp 1234 22593
imp 4284 22594
all 22595
all 22596
all 22597
spec 1342 282 4363
spec 22598 127 22599
spec 22582 142 22600
spec 22563 5 22601
spec 22545 1 22602
= 2556 5
imp 22604 89
all 22605
imp 22606 89
imp 22607 89
imp 22608 16319
spec 646 282 4363
spec 22609 51 22610
mp 22516 22611 4363
mp 1552 22603 22612
mp 1553 22613 4363
imp 2775 22534
imp 8831 22547
all 22616
imp 5427 1418
imp 22618 89
imp 22619 89
all 22620
imp 22621 89
imp 1234 4082
imp 4076 22623
imp 22624 89
imp 22622 22625
imp 22626 89
imp 22627 89
imp 1417 22628
imp 22629 89
imp 22630 89
imp 5413 22631
imp 22632 89
imp 22633 22565
all 22634
all 22635
spec 1449 282 4363
spec 22636 142 22637
spec 22617 5 22638
spec 22615 1 22639
mp 1609 22640 4363
mp 22532 22614 22641
imp 2775 2766
imp 8831 8822
all 22644
imp 22633 22624
all 22646
all 22647
spec 1454 282 4363
spec 22648 142 22649
spec 22645 5 22650
spec 22643 1 22651
mp 1609 22652 4363
mp 1552 22653 22612
mp 1553 22654 4363
mp 1598 22642 22655
mp 22527 4363 4363
intro 22657
intro 22658
mp 22530 22656 22659
intro 22660
dne 22661
imp 18760 22536
imp 4794 2546
all 22664
imp 8831 22665
all 22666
imp 5427 584
all 22668
imp 22633 22669
all 22670
all 22671
spec 1461 282 4363
spec 22672 142 22673
spec 22667 127 22674
spec 22663 17 22675
mp 1570 22676 4363
mp 22526 22662 22677
mp 1329 22524 22678
imp 1586 2444
all 22680
imp 22681 15552
imp 15552 22681
imp 22683 89
imp 22682 22684
imp 1541 1542
all 22686
imp 3531 2758
all 22688
imp 2632 2826
all 22690
imp 22691 16509
imp 16509 22691
imp 22693 89
imp 22692 22694
imp 22695 89
imp 2642 22696
imp 22689 22697
imp 2555 22698
imp 2542 22699
imp 9056 2546
all 22701
imp 22702 1329
imp 1329 22702
imp 22704 89
imp 22703 22705
imp 22706 89
imp 3877 22707
imp 22547 22708
imp 8820 22709
imp 3871 22710
all 22711
imp 4919 584
all 22713
imp 22714 11804
imp 11804 22714
imp 22716 89
imp 22715 22717
imp 22718 89
imp 4082 22719
imp 22565 22720
imp 1234 22721
imp 4076 22722
all 22723
all 22724
spec 22598 5 22599
spec 22725 142 22726
spec 22712 127 22727
spec 22700 17 22728
mp 1552 22729 22612
mp 1553 22730 4363
imp 18760 22689
spec 22617 127 22638
spec 22732 17 22733
mp 1570 22734 4363
mp 22687 22731 22735
imp 18760 2766
spec 22645 127 22650
spec 22737 17 22738
mp 1570 22739 4363
mp 1552 22740 22612
mp 1553 22741 4363
mp 1559 22736 22742
mp 22682 4363 4363
intro 22744
intro 22745
mp 22685 22743 22746
intro 22747
dne 22748
imp 2775 22691
spec 22667 5 22674
spec 22750 1 22751
mp 1609 22752 4363
mp 22681 22749 22753
mp 15552 22679 22754
mp 1610 4363 22755
intro 22756
imp 1586 1471
imp 22758 89
imp 22759 89
all 22760
imp 22761 89
imp 1481 1598
imp 1552 22763
imp 22764 89
imp 22762 22765
imp 22766 89
imp 22767 89
imp 1469 22768
imp 22769 89
imp 22770 89
imp 1571 22771
imp 22772 89
imp 1468 1233
imp 2632 1471
imp 22775 89
imp 22776 89
all 22777
imp 22778 89
imp 1481 2642
imp 2542 22780
imp 22781 89
imp 22779 22782
imp 22783 89
imp 22784 89
imp 22774 22785
imp 22786 89
imp 22787 89
imp 2618 22788
imp 22789 89
imp 22790 1233
imp 4794 1471
imp 22792 89
imp 22793 89
all 22794
imp 22795 89
imp 1481 3877
imp 3871 22797
imp 22798 89
imp 22796 22799
imp 22800 89
imp 22801 89
imp 1469 22802
imp 22803 89
imp 22804 89
imp 4778 22805
imp 22806 89
imp 22807 1415
all 22808
spec 1496 282 4363
spec 22809 5 22810
spec 22791 1 22811
imp 206 1233
= 1379 5
imp 22814 89
imp 2632 22815
imp 22816 89
imp 22817 89
all 22818
imp 22819 89
imp 207 2606
imp 2542 22821
imp 22822 89
imp 22820 22823
imp 22824 89
imp 22825 89
imp 22813 22826
imp 22827 89
imp 22828 89
imp 2618 22829
imp 22830 89
subst 22831 142 0 4363 4363
mp 22773 22812 22832
subst 2003 5 0 22833 7479
imp 1468 1350
imp 15428 89
imp 1541 22836
imp 22837 89
imp 22838 89
all 22839
imp 22840 89
imp 1481 1559
imp 1552 22842
imp 22843 89
imp 22841 22844
imp 22845 89
imp 22846 89
imp 22835 22847
imp 22848 89
imp 22849 89
imp 1508 22850
imp 22851 89
imp 1468 1509
imp 3531 1471
imp 22854 89
imp 22855 89
all 22856
imp 22857 89
imp 22858 22782
imp 22859 89
imp 22860 89
imp 22853 22861
imp 22862 89
imp 22863 89
imp 3517 22864
imp 22865 89
imp 22866 1509
spec 22809 127 22810
spec 22867 17 22868
imp 206 1509
= 3261 5
imp 22871 89
imp 3531 22872
imp 22873 89
imp 22874 89
all 22875
imp 22876 89
imp 207 9818
imp 2542 22878
imp 22879 89
imp 22877 22880
imp 22881 89
imp 22882 89
imp 22870 22883
imp 22884 89
imp 22885 89
imp 3517 22886
imp 22887 89
subst 22888 142 0 4363 4363
mp 22852 22869 22889
subst 10775 0 5 22834 22890
mp 1610 4363 22891
intro 22892
mp 1553 22757 22893
intro 22894
dne 22895
mp 1610 4363 22896
intro 22897
imp 2775 2618
imp 8831 4778
all 22900
imp 22633 5413
all 22902
all 22903
spec 1501 282 4363
spec 22904 142 22905
spec 22901 5 22906
spec 22899 1 22907
mp 1609 22908 4363
mp 1507 22909 4363
subst 2003 5 0 22910 7479
imp 18760 3517
spec 22901 127 22906
spec 22912 17 22913
mp 1570 22914 4363
mp 1507 22915 4363
subst 10775 0 5 22911 22916
mp 1610 4363 22917
intro 22918
mp 22516 22898 22919
intro 22920
dne 22921
intro 22922
intro 22923
gen 22924
gen 22925
gen 22926
gen 22927
gen 22928
gen 22929
mp 1618 22515 22930
intro 22931
mp 1414 4363 4363
intro 22933
mp 1435 4363 4363
intro 22935
intro 22936
mp 1437 4363 22937
intro 22938
dne 22939
mp 1435 22934 22940
intro 22941
mp 1423 4363 4363
intro 22943
intro 22944
mp 1437 4363 22945
intro 22946
dne 22947
mp 1423 22942 22948
intro 22949
mp 1438 4363 4363
intro 22951
intro 22952
mp 1440 4363 22953
intro 22954
dne 22955
mp 1438 22950 22956
intro 22957
mp 1440 4363 19658
intro 22959
dne 22960
mp 1417 22958 22961
intro 22962
mp 1441 4363 4363
intro 22964
intro 22965
mp 1443 4363 22966
intro 22967
dne 22968
mp 1441 22963 22969
intro 22970
mp 1416 4363 4363
intro 22972
intro 22973
mp 1443 4363 22974
intro 22975
dne 22976
mp 1416 22971 22977
intro 22978
mp 1444 22979 4363
intro 22980
intro 22981
gen 22982
gen 22983
gen 22984
gen 22985
mp 1502 22932 22986
intro 22987
mp 1468 4363 9912
intro 22989
mp 1484 4363 4363
intro 22991
intro 22992
mp 1486 4363 22993
intro 22994
dne 22995
mp 1484 22990 22996
intro 22997
mp 1476 4363 4363
intro 22999
intro 23000
mp 1486 4363 23001
intro 23002
dne 23003
mp 1476 22998 23004
intro 23005
mp 1487 4363 4363
intro 23007
intro 23008
mp 1489 4363 23009
intro 23010
dne 23011
mp 1487 23006 23012
intro 23013
mp 1469 4363 4363
intro 23015
intro 23016
mp 1489 4363 23017
intro 23018
dne 23019
mp 1469 23014 23020
intro 23021
mp 1490 4363 4363
intro 23023
intro 23024
mp 1492 4363 23025
intro 23026
dne 23027
mp 1490 23022 23028
intro 23029
mp 1467 4363 4363
intro 23031
intro 23032
mp 1492 4363 23033
intro 23034
dne 23035
mp 1467 23030 23036
intro 23037
mp 1493 23038 4363
intro 23039
gen 23040
gen 23041
gen 23042
mp 1497 22988 23043
intro 23044
spec 582 5 4363
imp 1378 1380
imp 1570 23047
imp 3531 2595
imp 23049 89
imp 23050 89
all 23051
imp 23052 89
imp 23053 2609
imp 23054 89
imp 23055 89
imp 10142 23056
imp 23057 89
imp 23058 89
imp 3517 23059
imp 23060 89
imp 1541 1587
imp 23061 23062
all 23063
imp 2793 2758
imp 9364 23065
all 23066
all 23067
imp 4158 1381
imp 23069 89
imp 23070 89
all 23071
imp 23072 89
= 4077 17
imp 23074 89
all 23075
imp 23076 89
imp 23077 89
imp 1387 23078
imp 4076 23079
imp 23080 89
imp 23073 23081
imp 23082 89
imp 23083 89
imp 1351 23084
imp 23085 89
imp 23086 89
imp 4144 23087
imp 23088 89
imp 4794 1280
imp 23089 23090
all 23091
all 23092
all 23093
spec 1409 142 4363
spec 23094 127 23095
spec 23068 17 23096
spec 23064 5 23097
spec 23048 1 23098
mp 1403 23099 4363
mp 1224 23100 4363
mp 1280 23046 23101
intro 23102
intro 23103
gen 23104
intro 23105
gen 23106
gen 23107
gen 23108
gen 23109
mp 1462 23045 23110
intro 23111
mp 1427 4363 4363
mp 1234 23113 4363
intro 23114
mp 1435 23115 22940
intro 23116
mp 1423 23117 22948
intro 23118
mp 1438 23119 22956
intro 23120
mp 1417 23121 22961
intro 23122
mp 1441 23123 22969
intro 23124
mp 1416 23125 22977
intro 23126
mp 1444 23127 4363
intro 23128
intro 23129
intro 23130
gen 23131
gen 23132
gen 23133
gen 23134
mp 1455 23112 23135
intro 23136
intro 23101
gen 23138
intro 23139
gen 23140
gen 23141
gen 23142
gen 23143
mp 1450 23137 23144
intro 23145
= 10094 142
imp 1354 1199
imp 23148 89
imp 23149 89
imp 262 23150
imp 23151 89
imp 23152 89
all 23153
imp 23154 89
imp 23155 89
all 23156
imp 23157 89
imp 1530 21600
imp 23159 89
imp 23160 89
imp 262 23161
imp 23162 89
imp 23163 89
all 23164
imp 23165 89
imp 23166 89
all 23167
imp 23168 89
imp 1541 119
imp 23169 23170
imp 3520 4447
imp 23172 89
imp 23173 89
imp 262 23174
imp 23175 89
imp 23176 89
all 23177
imp 23178 89
imp 23179 89
all 23180
imp 23181 89
imp 3531 119
imp 23182 23183
all 23184
imp 4783 1082
imp 23186 89
imp 23187 89
imp 262 23188
imp 23189 89
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
all 23194
imp 23195 89
imp 4794 119
imp 23196 23197
all 23198
all 23199
spec 1098 282 4363
spec 23200 127 23201
spec 23185 1 23202
spec 23171 5 23203
mp 1378 23204 4363
mp 23158 23205 4363
subst 1542 1 5 23206 4363
intro 23207
mp 1380 4363 4363
intro 23209
intro 23210
mp 1382 4363 23211
intro 23212
dne 23213
mp 1380 23208 23214
intro 23215
mp 1378 4363 4363
intro 23217
intro 23218
mp 1382 4363 23219
intro 23220
dne 23221
mp 1378 23216 23222
intro 23223
mp 1383 23224 4363
mp 23147 4363 23225
intro 23226
gen 23227
mp 1385 4363 23228
intro 23229
dne 23230
intro 23231
mp 1394 4363 4363
intro 23233
intro 23234
mp 1396 4363 23235
intro 23236
dne 23237
mp 1394 23232 23238
intro 23239
mp 1386 4363 4363
intro 23241
intro 23242
mp 1396 4363 23243
intro 23244
dne 23245
mp 1386 23240 23246
intro 23247
mp 1397 4363 4363
intro 23249
intro 23250
mp 1399 4363 23251
intro 23252
dne 23253
mp 1397 23248 23254
intro 23255
mp 1351 4363 4363
intro 23257
intro 23258
mp 1399 4363 23259
intro 23260
dne 23261
mp 1351 23256 23262
intro 23263
mp 1400 4363 4363
intro 23265
intro 23266
mp 1402 4363 23267
intro 23268
dne 23269
mp 1400 23264 23270
intro 23271
mp 1349 4363 4363
intro 23273
intro 23274
mp 1402 4363 23275
intro 23276
dne 23277
mp 1349 23272 23278
intro 23279
mp 1403 23280 4363
intro 23281
intro 23282
gen 23283
gen 23284
gen 23285
gen 23286
gen 23287
mp 1410 23146 23288
intro 23289
imp 1279 89
all 23291
imp 770 1527
all 23293
all 23294
imp 23295 864
imp 23296 89
imp 23297 89
imp 262 23298
imp 23299 89
imp 23300 89
all 23301
imp 23302 89
imp 23303 89
all 23304
imp 23305 89
imp 23306 89
all 23307
imp 23308 89
spec 922 142 4363
spec 23309 5 23310
imp 2921 89
all 23312
imp 770 2579
all 23314
all 23315
imp 23316 864
imp 23317 89
imp 23318 89
imp 262 23319
imp 23320 89
imp 23321 89
all 23322
imp 23323 89
imp 23324 89
all 23325
imp 23326 89
imp 23327 89
all 23328
imp 23329 89
spec 922 282 4363
spec 23330 142 23331
= 17474 282
imp 23333 89
all 23334
imp 23335 89
= 17474 2464
imp 23337 89
all 23338
imp 23339 89
* 17639 1
= 23341 163
imp 23342 89
all 23343
imp 23344 89
imp 23345 3876
imp 1234 23346
* 161 1
= 23348 2242
imp 23349 89
all 23350
imp 23351 89
imp 23352 927
imp 1387 23353
all 23354
spec 1243 5 4363
spec 23355 599 23356
spec 23347 17 23357
subst 15427 10094 142 4363 15432
subst 4858 10094 0 15430 23359
mp 1509 4363 23360
intro 23361
mp 1854 23358 23362
= 23341 5
imp 23364 89
all 23365
imp 23366 89
subst 23367 142 10094 23359 4363
mp 23340 23363 23368
mp 11998 4363 23369
intro 23370
= 17474 5
imp 23372 89
all 23373
imp 23374 89
= 23341 17
imp 23376 89
all 23377
imp 23378 89
imp 927 23367
imp 23379 23380
* 17809 1
= 23382 17
imp 23383 89
all 23384
imp 23385 89
= 23382 5
imp 23387 89
all 23388
imp 23389 89
imp 927 23390
imp 23386 23391
all 23392
spec 935 937 4363
spec 23393 1 23394
spec 23381 142 23395
imp 4548 1527
all 23397
all 23398
s 17809
+ 23400 1
= 23401 4554
imp 23402 89
all 23403
imp 23404 89
+ 4559 17809
= 17 23406
imp 23407 89
all 23408
imp 23409 89
imp 23410 89
imp 23405 23411
imp 23412 89
imp 23413 89
imp 23399 23414
imp 23415 89
imp 23416 89
imp 262 23417
imp 23418 89
imp 23419 89
all 23420
imp 23421 89
imp 23422 89
all 23423
imp 23424 89
= 649 599
imp 23426 89
all 23427
imp 23428 89
imp 19345 2579
all 23430
all 23431
* 282 1249
s 23433
+ 23434 1
= 23435 19351
imp 23436 89
all 23437
imp 23438 89
+ 19356 23433
= 17 23440
imp 23441 89
all 23442
imp 23443 89
imp 23444 89
imp 23439 23445
imp 23446 89
imp 23447 89
imp 23432 23448
imp 23449 89
imp 23450 89
imp 262 23451
imp 23452 89
imp 23453 89
all 23454
imp 23455 89
imp 23456 89
all 23457
imp 23458 89
imp 12171 23367
imp 23459 23460
imp 10877 23461
= 4376 777
imp 23463 89
all 23464
imp 23465 89
imp 2957 3848
all 23467
all 23468
= 649 2963
imp 23470 89
all 23471
imp 23472 89
+ 2968 142
= 17 23474
imp 23475 89
all 23476
imp 23477 89
imp 23478 89
imp 23473 23479
imp 23480 89
imp 23481 89
imp 23469 23482
imp 23483 89
imp 23484 89
imp 262 23485
imp 23486 89
imp 23487 89
all 23488
imp 23489 89
imp 23490 89
all 23491
imp 23492 89
imp 3907 3848
all 23494
all 23495
imp 23496 3926
imp 23497 89
imp 23498 89
imp 262 23499
imp 23500 89
imp 23501 89
all 23502
imp 23503 89
imp 23504 89
all 23505
imp 23506 89
imp 23507 927
imp 23493 23508
imp 23466 23509
all 23510
imp 5217 4053
all 23512
all 23513
= 649 5223
imp 23515 89
all 23516
imp 23517 89
+ 5228 142
= 17 23519
imp 23520 89
all 23521
imp 23522 89
imp 23523 89
imp 23518 23524
imp 23525 89
imp 23526 89
imp 23514 23527
imp 23528 89
imp 23529 89
imp 262 23530
imp 23531 89
imp 23532 89
all 23533
imp 23534 89
imp 23535 89
all 23536
imp 23537 89
imp 5427 927
imp 23538 23539
imp 20088 23540
all 23541
all 23542
imp 4320 1199
imp 23544 89
imp 23545 89
imp 262 23546
imp 23547 89
imp 23548 89
all 23549
imp 23550 89
imp 23551 89
all 23552
imp 23553 89
imp 5555 927
imp 23554 23555
imp 147 23556
all 23557
all 23558
all 23559
spec 1231 599 4363
spec 23560 386 23561
spec 23543 282 23562
spec 23511 937 23563
spec 23462 1 23564
= 1503 142
imp 23566 89
all 23567
imp 23568 89
imp 23569 89
spec 22609 127 22610
mp 23570 23571 4363
mp 23429 23565 23572
imp 3660 1199
imp 23574 89
imp 23575 89
imp 262 23576
imp 23577 89
imp 23578 89
all 23579
imp 23580 89
imp 23581 89
all 23582
imp 23583 89
= 19477 19351
imp 23585 89
all 23586
imp 23587 89
+ 19356 19475
= 17 23589
imp 23590 89
all 23591
imp 23592 89
imp 23593 89
imp 23588 23594
imp 23595 89
imp 23596 89
imp 23432 23597
imp 23598 89
imp 23599 89
imp 262 23600
imp 23601 89
imp 23602 89
all 23603
imp 23604 89
imp 23605 89
all 23606
imp 23607 89
imp 2593 23608
spec 19534 127 19535
spec 23609 5 23610
mp 23584 23611 4363
mp 23425 23573 23612
mp 2921 23613 4363
mp 23375 23396 23614
imp 12171 2444
spec 23616 1 4363
mp 2921 23617 4363
mp 455 23615 23618
mp 23336 23371 23619
intro 23620
imp 2593 1542
spec 23622 5 4363
mp 23584 23623 4363
mp 23147 23621 23624
mp 89 4363 23625
intro 23626
gen 23627
mp 23313 23332 23628
intro 23629
dne 23630
mp 89 4363 23631
intro 23632
gen 23633
mp 23292 23311 23634
intro 23635
dne 23636
intro 23637
dne 23638
intro 23639
mp 1330 4363 23640
imp 3671 89
all 23642
spec 23330 17 23331
imp 927 1432
imp 18103 23645
all 23646
spec 935 5 4363
spec 23647 1 23648
spec 933 142 23649
imp 2910 4447
imp 23651 89
imp 23652 89
imp 262 23653
imp 23654 89
imp 23655 89
all 23656
imp 23657 89
imp 23658 89
all 23659
imp 23660 89
= 2556 282
imp 23662 89
all 23663
imp 23664 89
imp 12160 21339
imp 23666 89
imp 23667 89
imp 262 23668
imp 23669 89
imp 23670 89
all 23671
imp 23672 89
imp 23673 89
all 23674
imp 23675 89
imp 2593 931
imp 23676 23677
imp 23665 23678
= 3825 599
imp 23680 89
all 23681
imp 23682 89
imp 23496 21365
imp 23684 89
imp 23685 89
imp 262 23686
imp 23687 89
imp 23688 89
all 23689
imp 23690 89
imp 23691 89
all 23692
imp 23693 89
imp 12291 927
imp 23694 23695
imp 23683 23696
all 23697
= 4031 127
imp 23699 89
all 23700
imp 23701 89
imp 4112 4053
all 23703
all 23704
= 649 4118
imp 23706 89
all 23707
imp 23708 89
+ 4123 142
= 17 23710
imp 23711 89
all 23712
imp 23713 89
imp 23714 89
imp 23709 23715
imp 23716 89
imp 23717 89
imp 23705 23718
imp 23719 89
imp 23720 89
imp 262 23721
imp 23722 89
imp 23723 89
all 23724
imp 23725 89
imp 23726 89
all 23727
imp 23728 89
imp 23729 23539
imp 23702 23730
all 23731
all 23732
spec 23560 282 23561
spec 23733 127 23734
spec 23698 5 23735
spec 23679 1 23736
mp 23569 23737 4363
mp 23661 23738 4363
mp 3671 23739 4363
mp 927 23650 23740
spec 453 17 4363
spec 23622 1 4363
mp 3671 23743 4363
mp 1380 23742 23744
intro 23745
mp 455 23741 23746
mp 16946 4363 23747
intro 23748
gen 23749
mp 23643 23644 23750
intro 23751
dne 23752
intro 23753
gen 23754
intro 23755
mp 1331 23641 23756
intro 23757
intro 23758
intro 23759
intro 23760
intro 23761
gen 23762
gen 23763
gen 23764
gen 23765
gen 23766
mp 1343 23290 23767
intro 23768
spec 343 1 4363
= 142 208
imp 23771 89
all 23772
spec 213 127 4363
mp 1387 23774 4363
= 163 17
* 163 208
= 23777 235
* 161 208
* 127 208
= 23779 23780
= 161 127
imp 23781 23782
* 1138 208
= 23784 236
= 1138 5
imp 23785 23786
all 23787
spec 244 163 4363
spec 23788 17 23789
spec 23783 1 23790
= 23348 341
* 161 282
= 23793 1
* 2657 17
= 23795 1
= 1283 10370
spec 66 142 4363
spec 23797 17 23798
subst 23796 161 2459 23799 4363
= 1 23795
* 15256 17
= 23802 1
* 142 2454
= 23804 1
* 10104 142
spec 14567 142 14568
= 23793 10370
refl 15483
law 23809
subst 23808 163 10104 19868 23810
= 1 23793
* 142 70
= 23348 23813
spec 14554 5 14555
spec 23814 142 23815
subst 23812 15483 15474 23816 23810
subst 23805 15483 23806 23811 23817
subst 23805 23806 14506 23807 23818
* 142 15321
= 23820 1428
spec 23797 5 23798
refl 15497
law 23823
subst 23821 2242 10098 23822 23824
* 15256 1
* 142 1283
= 23826 23827
spec 14554 142 14555
spec 23828 5 23829
subst 23803 15497 15474 23825 23830
subst 23803 15474 14506 23819 23831
= 23795 1379
spec 23797 127 23798
refl 15457
law 23835
subst 23833 2336 9001 23834 23836
subst 23796 15471 14506 23832 23837
subst 23801 15457 14506 23838 23836
subst 23794 23806 14506 23807 23811
subst 23794 14506 15457 23839 23840
subst 23794 15457 2459 23800 23841
subst 23792 142 208 4363 23842
mp 23778 23791 23843
mp 23776 4363 23844
intro 23845
gen 23846
mp 23773 23775 23847
intro 23848
dne 23849
mp 924 23770 23850
intro 23851
mp 345 4363 23852
intro 23853
gen 23854
mp 1238 4363 23855
intro 23856
dne 23857
intro 23858
intro 23859
gen 23860
gen 23861
gen 23862
mp 1244 23769 23863
intro 23864
spec 23330 1 23331
= 3330 1298
imp 23867 89
all 23868
imp 23869 89
+ 1303 282
= 17 23871
imp 23872 89
all 23873
imp 23874 89
imp 23875 89
imp 23870 23876
imp 23877 89
imp 23878 89
imp 1530 23879
imp 23880 89
imp 23881 89
imp 262 23882
imp 23883 89
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
all 23888
imp 23889 89
= 14365 1298
imp 23891 89
all 23892
imp 23893 89
+ 1303 14363
= 17 23895
imp 23896 89
all 23897
imp 23898 89
imp 23899 89
imp 23894 23900
imp 23901 89
imp 23902 89
imp 1530 23903
imp 23904 89
imp 23905 89
imp 262 23906
imp 23907 89
imp 23908 89
all 23909
imp 23910 89
imp 23911 89
all 23912
imp 23913 89
s 19586
+ 23915 1
= 23916 2873
imp 23917 89
all 23918
imp 23919 89
+ 2878 19586
= 17 23921
imp 23922 89
all 23923
imp 23924 89
imp 23925 89
imp 23920 23926
imp 23927 89
imp 23928 89
imp 3520 23929
imp 23930 89
imp 23931 89
imp 262 23932
imp 23933 89
imp 23934 89
all 23935
imp 23936 89
imp 23937 89
all 23938
imp 23939 89
imp 3531 18058
imp 23940 23941
imp 3851 12623
imp 23943 89
imp 23944 89
imp 262 23945
imp 23946 89
imp 23947 89
all 23948
imp 23949 89
imp 23950 89
all 23951
imp 23952 89
imp 3862 119
imp 23953 23954
all 23955
imp 5416 1082
imp 23957 89
imp 23958 89
imp 262 23959
imp 23960 89
imp 23961 89
all 23962
imp 23963 89
imp 23964 89
all 23965
imp 23966 89
imp 5427 119
imp 23967 23968
all 23969
all 23970
spec 1098 599 4363
spec 23971 142 23972
spec 23956 341 23973
spec 23942 17 23974
imp 598 2579
all 23976
all 23977
= 23916 20535
imp 23979 89
all 23980
imp 23981 89
* 1 20535
+ 23983 19586
= 17 23984
imp 23985 89
all 23986
imp 23987 89
imp 23988 89
imp 23982 23989
imp 23990 89
imp 23991 89
imp 23978 23992
imp 23993 89
imp 23994 89
imp 262 23995
imp 23996 89
imp 23997 89
all 23998
imp 23999 89
imp 24000 89
all 24001
imp 24002 89
+ 1511 606
= 184 24004
imp 24005 89
all 24006
imp 24007 89
imp 24008 2579
all 24009
all 24010
s 17282
+ 24012 1
+ 810 282
s 24014
* 24015 5
s 24016
= 24013 24017
imp 24018 89
all 24019
imp 24020 89
* 1 24017
+ 24022 17282
= 17 24023
imp 24024 89
all 24025
imp 24026 89
imp 24027 89
imp 24021 24028
imp 24029 89
imp 24030 89
imp 24011 24031
imp 24032 89
imp 24033 89
imp 262 24034
imp 24035 89
imp 24036 89
all 24037
imp 24038 89
imp 24039 89
all 24040
imp 24041 89
imp 2793 24042
imp 10030 3848
all 24044
all 24045
s 16352
+ 24047 1
= 24048 10037
imp 24049 89
all 24050
imp 24051 89
+ 10042 16352
= 17 24053
imp 24054 89
all 24055
imp 24056 89
imp 24057 89
imp 24052 24058
imp 24059 89
imp 24060 89
imp 24046 24061
imp 24062 89
imp 24063 89
imp 262 24064
imp 24065 89
imp 24066 89
all 24067
imp 24068 89
imp 24069 89
all 24070
imp 24071 89
imp 9428 24072
all 24073
= 4376 2873
imp 24075 89
all 24076
imp 24077 89
+ 2878 599
= 17 24079
imp 24080 89
all 24081
imp 24082 89
imp 24083 89
imp 24078 24084
imp 24085 89
imp 24086 89
imp 2910 24087
imp 24088 89
imp 24089 89
imp 262 24090
imp 24091 89
imp 24092 89
all 24093
imp 24094 89
imp 24095 89
all 24096
imp 24097 89
imp 14407 4053
all 24099
all 24100
imp 24101 14428
imp 24102 89
imp 24103 89
imp 262 24104
imp 24105 89
imp 24106 89
all 24107
imp 24108 89
imp 24109 89
all 24110
imp 24111 89
imp 9508 24112
all 24113
all 24114
imp 12171 24115
spec 10085 282 10086
spec 24116 127 24117
mp 24098 24118 4363
spec 24074 5 24119
spec 24043 1 24120
mp 23306 24121 4363
subst 24003 562 142 4363 24122
mp 23914 23975 24123
mp 23890 24124 4363
= 341 341
= 1428 2242
imp 24127 89
spec 24128 1 4363
mp 24126 24129 15384
intro 24130
subst 1287 341 17 24125 24131
mp 2268 4363 24132
intro 24133
gen 24134
mp 23308 23866 24135
intro 24136
dne 24137
mp 345 4363 24138
intro 24139
gen 24140
mp 146 4363 24141
intro 24142
dne 24143
intro 24144
intro 24145
intro 24146
gen 24147
gen 24148
gen 24149
gen 24150
gen 24151
mp 1232 23865 24152
intro 24153
+ 777 876
= 184 24155
imp 24156 89
all 24157
imp 24158 89
imp 24159 1115
all 24160
all 24161
+ 599 648
s 24163
* 24164 5
s 24165
= 1140 24166
imp 24167 89
all 24168
imp 24169 89
* 1 24166
+ 24171 1138
= 17 24172
imp 24173 89
all 24174
imp 24175 89
imp 24176 89
imp 24170 24177
imp 24178 89
imp 24179 89
imp 24162 24180
imp 24181 89
imp 24182 89
imp 262 24183
imp 24184 89
imp 24185 89
all 24186
imp 24187 89
imp 24188 89
all 24189
imp 24190 89
imp 10369 24191
all 24192
imp 1171 24193
all 24194
= 184 8396
imp 24196 89
all 24197
imp 24198 89
imp 24199 1027
all 24200
all 24201
* 6020 5
s 24203
= 9961 24204
imp 24205 89
all 24206
imp 24207 89
* 1 24204
+ 24209 2336
= 17 24210
imp 24211 89
all 24212
imp 24213 89
imp 24214 89
imp 24208 24215
imp 24216 89
imp 24217 89
imp 24202 24218
imp 24219 89
imp 24220 89
imp 262 24221
imp 24222 89
imp 24223 89
all 24224
imp 24225 89
imp 24226 89
all 24227
imp 24228 89
imp 19082 24229
all 24230
ind 1171
+ 777 0
= 184 24233
imp 24234 89
all 24235
imp 24236 89
imp 24237 1115
all 24238
all 24239
* 6022 5
s 24241
= 752 24242
imp 24243 89
all 24244
imp 24245 89
* 1 24242
+ 24247 127
= 17 24248
imp 24249 89
all 24250
imp 24251 89
imp 24252 89
imp 24246 24253
imp 24254 89
imp 24255 89
imp 24240 24256
imp 24257 89
imp 24258 89
imp 262 24259
imp 24260 89
imp 24261 89
all 24262
imp 24263 89
imp 24264 89
all 24265
imp 24266 89
= 1 69
imp 11937 980
spec 982 127 4363
spec 24269 1 24270
mp 19082 24271 4363
subst 3608 1 51 24272 7649
spec 53 5 4363
subst 15590 51 1 24273 24274
refl 59
law 24276
subst 24268 59 5 24275 24277
imp 598 1115
all 24279
all 24280
= 3330 20535
imp 24282 89
all 24283
imp 24284 89
+ 23983 282
= 17 24286
imp 24287 89
all 24288
imp 24289 89
imp 24290 89
imp 24285 24291
imp 24292 89
imp 24293 89
imp 24281 24294
imp 24295 89
imp 24296 89
imp 262 24297
imp 24298 89
imp 24299 89
all 24300
imp 24301 89
imp 24302 89
all 24303
imp 24304 89
= 1 8424
refl 8422
law 24307
subst 24306 8422 17 8428 24308
subst 24305 17 8422 24309 4363
subst 24267 5 59 24278 24310
intro 24311
gen 24312
mp 24231 24232 24313
imp 10316 1265
all 24315
all 24316
imp 24317 10336
imp 24318 89
imp 24319 89
imp 262 24320
imp 24321 89
imp 24322 89
all 24323
imp 24324 89
imp 24325 89
all 24326
imp 24327 89
= 5 9365
imp 24329 89
imp 3671 24330
imp 24331 89
imp 24332 89
all 24333
imp 24334 89
imp 24328 24335
imp 880 1527
all 24337
all 24338
imp 24339 996
imp 24340 89
imp 24341 89
imp 262 24342
imp 24343 89
imp 24344 89
all 24345
imp 24346 89
imp 24347 89
all 24348
imp 24349 89
= 5 8233
imp 24351 89
imp 2793 24352
imp 24353 89
imp 24354 89
all 24355
imp 24356 89
imp 24350 24357
all 24358
spec 1068 142 4363
spec 24359 5 24360
spec 24336 1 24361
mp 10369 24362 4363
+ 810 1296
= 184 24364
imp 24365 89
all 24366
imp 24367 89
imp 24368 1265
all 24369
all 24370
+ 606 650
s 24372
* 24373 5
s 24374
= 19812 24375
imp 24376 89
all 24377
imp 24378 89
* 1 24375
+ 24380 19810
= 17 24381
imp 24382 89
all 24383
imp 24384 89
imp 24385 89
imp 24379 24386
imp 24387 89
imp 24388 89
imp 24371 24389
imp 24390 89
imp 24391 89
imp 262 24392
imp 24393 89
imp 24394 89
all 24395
imp 24396 89
imp 24397 89
all 24398
imp 24399 89
+ 1249 2871
= 184 24401
imp 24402 89
all 24403
imp 24404 89
imp 24405 1527
all 24406
all 24407
s 24155
* 24409 5
s 24410
= 752 24411
imp 24412 89
all 24413
imp 24414 89
* 1 24411
+ 24416 127
= 17 24417
imp 24418 89
all 24419
imp 24420 89
imp 24421 89
imp 24415 24422
imp 24423 89
imp 24424 89
imp 24408 24425
imp 24426 89
imp 24427 89
imp 262 24428
imp 24429 89
imp 24430 89
all 24431
imp 24432 89
imp 24433 89
all 24434
imp 24435 89
* 341 282
* 2242 599
= 24438 1
* 127 10370
* 142 937
= 24441 1428
subst 2003 5 10370 4363 7479
refl 24440
law 24444
subst 24442 10370 5 24443 24445
* 1 884
= 1 24441
= 24441 1
* 1058 282
spec 14537 282 14538
= 24438 9365
refl 24437
law 24453
subst 24452 341 1058 14543 24454
= 1 24438
spec 14550 282 14556
subst 24456 24437 24440 24457 24454
subst 24449 24437 24450 24455 24458
subst 24449 24450 24447 24451 24459
subst 24448 24440 24447 24460 24445
subst 24439 24450 24447 24451 24455
subst 24439 24447 24440 24461 24462
subst 24439 24440 163 24446 24463
imp 598 1527
all 24465
all 24466
* 19586 810
s 24468
+ 24469 1
= 24470 20535
imp 24471 89
all 24472
imp 24473 89
+ 23983 24468
= 17 24475
imp 24476 89
all 24477
imp 24478 89
imp 24479 89
imp 24474 24480
imp 24481 89
imp 24482 89
imp 24467 24483
imp 24484 89
imp 24485 89
imp 262 24486
imp 24487 89
imp 24488 89
all 24489
imp 24490 89
imp 24491 89
all 24492
imp 24493 89
s 148
+ 142 183
s 12150
= 24497 1
+ 51 12149
+ 282 386
= 1 24500
= 24500 1
+ 142 8250
+ 282 7700
= 24504 1
+ 51 148
+ 51 12150
= 24507 319
refl 24506
law 24509
subst 24508 148 12149 12152 24510
spec 7712 17 7718
subst 24505 24506 24499 24511 24512
= 24500 1344
refl 24496
law 24515
subst 24514 183 8250 8438 24516
subst 24502 24503 24499 24513 24517
subst 24501 24496 24499 24518 24516
+ 12149 51
+ 127 282
+ 24521 51
= 24522 1
+ 17 7662
spec 8454 142 8460
+ 17 7651
+ 127 6012
= 24527 128
refl 24526
law 24529
subst 24528 7651 7662 7678 24530
+ 24521 1
+ 127 1344
= 24532 24533
spec 8509 142 8510
spec 24534 51 24535
subst 24523 24526 24524 24531 24536
subst 24523 24524 24499 24525 24537
s 12149
= 1 24522
+ 12149 0
s 24541
+ 24521 0
s 24543
= 24544 208
add0 12149
law 24546
refl 24542
law 24548
subst 24545 24541 12149 24547 24549
addS 12149 0
law 24551
subst 24523 24542 24539 24550 24552
refl 24520
law 24554
subst 24540 24520 24539 24553 24555
= 24497 208
refl 24495
law 24558
subst 24557 148 12149 12152 24559
subst 24498 24539 24520 24556 24560
subst 24498 24520 24499 24538 24561
subst 24498 24499 24496 24519 24562
imp 3268 1265
all 24564
all 24565
= 14365 3275
imp 24567 89
all 24568
imp 24569 89
+ 3280 14363
= 17 24571
imp 24572 89
all 24573
imp 24574 89
imp 24575 89
imp 24570 24576
imp 24577 89
imp 24578 89
imp 24566 24579
imp 24580 89
imp 24581 89
imp 262 24582
imp 24583 89
imp 24584 89
all 24585
imp 24586 89
imp 24587 89
all 24588
imp 24589 89
imp 9774 1527
all 24591
all 24592
imp 24593 9794
imp 24594 89
imp 24595 89
imp 262 24596
imp 24597 89
imp 24598 89
all 24599
imp 24600 89
imp 24601 89
all 24602
imp 24603 89
s 9770
= 184 24605
imp 24606 89
all 24607
imp 24608 89
imp 24609 1527
all 24610
all 24611
s 9778
* 24613 5
s 24614
= 19444 24615
imp 24616 89
all 24617
imp 24618 89
* 1 24615
+ 24620 17771
= 17 24621
imp 24622 89
all 24623
imp 24624 89
imp 24625 89
imp 24619 24626
imp 24627 89
imp 24628 89
imp 24612 24629
imp 24630 89
imp 24631 89
imp 262 24632
imp 24633 89
imp 24634 89
all 24635
imp 24636 89
imp 24637 89
all 24638
imp 24639 89
imp 24604 24640
imp 880 2579
all 24642
all 24643
= 19477 889
imp 24645 89
all 24646
imp 24647 89
+ 894 19475
= 17 24649
imp 24650 89
all 24651
imp 24652 89
imp 24653 89
imp 24648 24654
imp 24655 89
imp 24656 89
imp 24644 24657
imp 24658 89
imp 24659 89
imp 262 24660
imp 24661 89
imp 24662 89
all 24663
imp 24664 89
imp 24665 89
all 24666
imp 24667 89
imp 23327 24668
all 24669
spec 917 282 4363
spec 24670 148 24671
spec 24641 341 24672
= 24013 9780
imp 24674 89
all 24675
imp 24676 89
+ 9785 17282
= 17 24678
imp 24679 89
all 24680
imp 24681 89
imp 24682 89
imp 24677 24683
imp 24684 89
imp 24685 89
imp 24593 24686
imp 24687 89
imp 24688 89
imp 262 24689
imp 24690 89
imp 24691 89
all 24692
imp 24693 89
imp 24694 89
all 24695
imp 24696 89
imp 3671 24697
spec 24698 1 4363
mp 1279 24699 4363
mp 24590 24673 24700
subst 24494 24495 24496 24563 24701
subst 24436 24437 163 24464 24702
intro 24703
mp 10371 4363 4363
intro 24705
intro 24706
mp 10373 4363 24707
intro 24708
dne 24709
mp 10371 24704 24710
intro 24711
mp 1279 4363 4363
intro 24713
intro 24714
mp 10373 4363 24715
intro 24716
dne 24717
mp 1279 24712 24718
intro 24719
mp 10374 24720 4363
mp 24400 4363 24721
intro 24722
gen 24723
mp 10376 24363 24724
intro 24725
dne 24726
intro 24727
gen 24728
intro 24729
gen 24730
mp 24195 24314 24731
intro 24732
gen 24733
gen 24734
gen 24735
mp 1176 24154 24736
intro 24737
imp 10319 21453
imp 24739 89
imp 24740 89
imp 262 24741
imp 24742 89
imp 24743 89
all 24744
imp 24745 89
imp 24746 89
all 24747
imp 24748 89
imp 10347 119
imp 24749 24750
all 24751
all 24752
imp 1097 24753
all 24754
imp 10291 21483
imp 24756 89
imp 24757 89
imp 262 24758
imp 24759 89
imp 24760 89
all 24761
imp 24762 89
imp 24763 89
all 24764
imp 24765 89
imp 10302 119
imp 24766 24767
all 24768
all 24769
ind 1097
imp 19082 980
spec 982 17 4363
spec 24772 1 24773
mp 10302 24774 4363
subst 3608 1 51 24775 7649
spec 24772 5 24773
mp 24766 24777 4363
subst 2351 51 1 24776 24778
intro 24779
intro 24780
gen 24781
gen 24782
mp 24770 24771 24783
= 17 3261
imp 24785 89
imp 1684 24786
imp 24787 89
imp 24788 89
all 24789
imp 4548 1115
all 24791
all 24792
imp 24793 4568
imp 24794 89
imp 24795 89
imp 262 24796
imp 24797 89
imp 24798 89
all 24799
imp 24800 89
imp 24801 89
all 24802
imp 24803 89
imp 1323 10372
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
imp 24804 24809
imp 880 1265
all 24811
all 24812
imp 24813 996
imp 24814 89
imp 24815 89
imp 262 24816
imp 24817 89
imp 24818 89
all 24819
imp 24820 89
imp 24821 89
all 24822
imp 24823 89
imp 1586 24330
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
imp 24824 24829
all 24830
spec 1068 127 4363
spec 24831 17 24832
spec 24810 5 24833
mp 24749 24834 4363
= 17 10370
imp 24836 89
imp 1323 24837
imp 24838 89
imp 24839 89
all 24840
imp 24793 21543
imp 24842 89
imp 24843 89
imp 262 24844
imp 24845 89
imp 24846 89
all 24847
imp 24848 89
imp 24849 89
all 24850
imp 24851 89
imp 19345 1265
all 24853
all 24854
imp 24855 19365
imp 24856 89
imp 24857 89
imp 262 24858
imp 24859 89
imp 24860 89
all 24861
imp 24862 89
imp 24863 89
all 24864
imp 24865 89
imp 2921 24330
imp 24867 89
imp 24868 89
all 24869
imp 24870 89
imp 24866 24871
spec 24359 127 24360
spec 24872 5 24873
mp 24852 24874 4363
= 8242 1
mp 24836 4363 4363
intro 24877
intro 24878
mp 24838 4363 24879
intro 24880
dne 24881
subst 1665 17 10370 24882 5207
= 8242 9365
imp 1295 21600
imp 24885 89
imp 24886 89
imp 262 24887
imp 24888 89
imp 24889 89
all 24890
imp 24891 89
imp 24892 89
all 24893
imp 24894 89
imp 2910 21624
imp 24896 89
imp 24897 89
imp 262 24898
imp 24899 89
imp 24900 89
all 24901
imp 24902 89
imp 24903 89
all 24904
imp 24905 89
imp 2921 2351
imp 24906 24907
imp 12160 12623
imp 24909 89
imp 24910 89
imp 262 24911
imp 24912 89
imp 24913 89
all 24914
imp 24915 89
imp 24916 89
all 24917
imp 24918 89
imp 12171 119
imp 24919 24920
all 24921
spec 24922 5 4363
spec 24908 1 24923
= 127 283
imp 24925 89
imp 24895 24926
mp 24895 4363 4363
intro 24928
intro 24929
mp 24927 4363 24930
intro 24931
dne 24932
mp 24895 24924 24933
mp 1323 4363 4363
intro 24935
intro 24936
mp 24838 4363 24937
intro 24938
dne 24939
mp 1323 24934 24940
subst 24884 5 1 24941 9921
subst 24876 10370 17 24883 24942
mp 24925 4363 4363
intro 24944
intro 24945
mp 24927 4363 24946
intro 24947
dne 24948
subst 10775 283 17 24943 24949
mp 10774 4363 24950
intro 24951
gen 24952
mp 24841 24875 24953
intro 24954
dne 24955
mp 37 4363 24956
intro 24957
gen 24958
mp 24790 24835 24959
intro 24960
dne 24961
intro 24962
intro 24963
gen 24964
gen 24965
intro 24966
gen 24967
mp 24755 24784 24968
gen 24969
mp 1099 24738 24970
intro 24971
imp 24790 89
= 127 10370
imp 24974 89
imp 1323 24975
imp 24976 89
imp 24977 89
all 24978
imp 24979 89
= 142 9365
imp 24981 89
imp 2921 24982
imp 24983 89
imp 24984 89
all 24985
imp 24986 89
spec 24985 1 4363
= 599 1107
imp 24989 89
all 24990
imp 24991 89
imp 24992 89
imp 1106 24993
imp 24994 89
imp 21741 24995
imp 1180 24996
all 24997
all 24998
imp 24999 21765
imp 25000 89
imp 25001 89
imp 21734 25002
imp 25003 89
imp 25004 89
all 25005
imp 25006 89
spec 1321 17 4363
= 1014 21788
imp 25009 89
all 25010
imp 25011 89
+ 21793 1012
= 282 25013
imp 25014 89
all 25015
imp 25016 89
imp 25017 89
imp 25012 25018
imp 25019 89
imp 834 25020
imp 1011 25021
all 25022
all 25023
imp 25024 21711
imp 25025 89
imp 25026 89
imp 21786 25027
imp 25028 89
spec 25005 5 4363
= 1102 21831
imp 25031 89
all 25032
imp 25033 89
+ 21836 1100
= 599 25035
imp 25036 89
all 25037
imp 25038 89
imp 25039 89
imp 25034 25040
imp 25041 89
imp 21829 25042
imp 21816 25043
= 1252 21848
imp 25045 89
all 25046
imp 25047 89
+ 21853 1250
= 606 25049
imp 25050 89
all 25051
imp 25052 89
imp 25053 89
imp 25048 25054
imp 25055 89
imp 615 25056
imp 19345 25057
all 25058
spec 25059 5 4363
spec 25044 1 25060
mp 10316 25061 21877
mp 834 25062 4363
intro 25063
intro 25064
gen 25065
gen 25066
mp 25024 4363 25067
mp 21710 25068 4363
intro 25069
mp 25026 21812 25070
intro 25071
mp 25029 25030 25072
intro 25073
mp 25007 25008 25074
intro 25075
mp 1323 4363 25076
= 939 21896
imp 25078 89
all 25079
imp 25080 89
+ 21901 937
= 127 25082
imp 25083 89
all 25084
imp 25085 89
imp 25086 89
imp 25081 25087
imp 25088 89
spec 21950 10370 22019
mp 21921 25090 4363
= 847 21923
imp 25092 89
all 25093
imp 25094 89
+ 21928 845
= 142 25096
imp 25097 89
all 25098
imp 25099 89
imp 25100 89
imp 25095 25101
imp 25102 89
imp 22036 25103
imp 10885 25104
imp 10316 25021
all 25106
spec 25107 142 4363
spec 25105 1 25108
mp 10881 25109 10906
mp 21710 25110 4363
mp 25089 25091 25111
mp 24974 25077 25112
intro 25113
mp 24977 24988 25114
intro 25115
mp 24987 4363 25116
intro 25117
gen 25118
mp 21712 21719 25119
intro 25120
dne 25121
intro 25122
mp 997 4363 22072
intro 25124
dne 25125
mp 995 25123 25126
intro 25127
mp 883 4363 4363
intro 25129
intro 25130
mp 997 4363 25131
intro 25132
dne 25133
mp 883 25128 25134
intro 25135
mp 998 4363 4363
intro 25137
intro 25138
mp 1000 4363 25139
intro 25140
dne 25141
mp 998 25136 25142
intro 25143
mp 1000 4363 21045
intro 25145
dne 25146
mp 262 25144 25147
intro 25148
mp 1001 25149 4363
mp 24980 4363 25150
intro 25151
gen 25152
mp 1003 4363 25153
intro 25154
dne 25155
mp 24973 4363 25156
intro 25157
gen 25158
mp 1006 4363 25159
intro 25160
dne 25161
intro 25162
gen 25163
gen 25164
gen 25165
mp 1069 24972 25166
intro 25167
mp 969 4363 22189
intro 25169
dne 25170
mp 967 22186 25171
intro 25172
mp 955 4363 4363
intro 25174
intro 25175
mp 969 4363 25176
intro 25177
dne 25178
mp 955 25173 25179
intro 25180
mp 970 4363 4363
intro 25182
intro 25183
mp 972 4363 25184
intro 25185
dne 25186
mp 970 25181 25187
intro 25188
mp 972 4363 21045
intro 25190
dne 25191
mp 262 25189 25192
intro 25193
mp 973 25194 4363
mp 22118 4363 25195
intro 25196
gen 25197
mp 975 4363 25198
intro 25199
dne 25200
mp 22117 4363 25201
intro 25202
gen 25203
mp 978 4363 25204
intro 25205
dne 25206
intro 25207
gen 25208
gen 25209
mp 983 25168 25210
intro 25211
= 14549 17
spec 18126 59 4363
* 282 69
= 25215 1
* 15321 5
= 25217 1
= 25217 64
refl 14548
law 25220
subst 25219 2242 127 4363 25221
subst 25218 341 17 4363 25222
= 1 25217
* 282 70
= 15322 25225
* 15330 1
* 599 59
= 25227 25228
all 25229
spec 86 142 4363
spec 25230 5 25231
spec 25226 1 25232
subst 25224 14548 14549 25233 25221
subst 25216 14548 17 25223 25234
mp 25213 25214 25235
intro 25236
mp 18128 4363 25237
intro 25238
gen 25239
mp 344 4363 25240
intro 25241
dne 25242
mp 18103 4363 25243
intro 25244
gen 25245
mp 344 4363 25246
intro 25247
dne 25248
intro 25249
intro 25250
gen 25251
gen 25252
gen 25253
mp 936 25212 25254
intro 25255
imp 1007 89
all 25257
imp 25258 89
imp 921 25259
all 25260
imp 979 89
all 25262
imp 25263 89
ind 921
spec 25262 51 4363
mp 317 25266 9032
intro 25267
mp 25264 25265 25268
imp 10347 89
all 25270
imp 25271 89
spec 25270 1379 4363
s 8786
+ 25274 1
= 25275 10322
imp 25276 89
all 25277
imp 25278 89
+ 10327 8786
= 17 25280
imp 25281 89
all 25282
imp 25283 89
imp 25284 89
imp 25279 25285
imp 25286 89
imp 25287 89
imp 10319 25288
imp 25289 89
imp 25290 89
imp 262 25291
imp 25292 89
imp 25293 89
all 25294
imp 25295 89
imp 25296 89
all 25297
imp 25298 89
imp 1057 25299
s 8257
+ 25301 1
= 25302 889
imp 25303 89
all 25304
imp 25305 89
+ 894 8257
= 17 25307
imp 25308 89
all 25309
imp 25310 89
imp 25311 89
imp 25306 25312
imp 25313 89
imp 25314 89
imp 10358 25315
imp 25316 89
imp 25317 89
imp 262 25318
imp 25319 89
imp 25320 89
all 25321
imp 25322 89
imp 25323 89
all 25324
imp 25325 89
imp 1129 25326
all 25327
spec 917 17 4363
spec 25328 5 25329
spec 25300 1 25330
mp 875 25331 4363
mp 914 25273 25332
intro 25333
mp 25272 4363 25334
intro 25335
gen 25336
mp 920 4363 25337
intro 25338
dne 25339
intro 25340
gen 25341
mp 25261 25269 25342
gen 25343
mp 923 25256 25344
intro 25345
s 3357
+ 25347 1
= 25348 10322
imp 25349 89
all 25350
imp 25351 89
+ 10327 3357
= 17 25353
imp 25354 89
all 25355
imp 25356 89
imp 25357 89
imp 25352 25358
imp 25359 89
imp 25360 89
imp 10319 25361
imp 25362 89
imp 25363 89
imp 262 25364
imp 25365 89
imp 25366 89
all 25367
imp 25368 89
imp 25369 89
all 25370
imp 25371 89
s 9057
+ 25373 1
= 25374 4554
imp 25375 89
all 25376
imp 25377 89
+ 4559 9057
= 17 25379
imp 25380 89
all 25381
imp 25382 89
imp 25383 89
imp 25378 25384
imp 25385 89
imp 25386 89
imp 24793 25387
imp 25388 89
imp 25389 89
imp 262 25390
imp 25391 89
imp 25392 89
all 25393
imp 25394 89
imp 25395 89
all 25396
imp 25397 89
imp 25386 20245
imp 25399 89
imp 25400 89
all 25401
imp 25402 89
imp 25403 89
all 25404
spec 20265 2459 20291
s 9082
+ 25407 1
= 25408 19351
imp 25409 89
all 25410
imp 25411 89
+ 19356 9082
= 17 25413
imp 25414 89
all 25415
imp 25416 89
imp 25417 89
imp 25412 25418
imp 25419 89
imp 25420 89
imp 24855 25421
imp 25422 89
imp 25423 89
imp 262 25424
imp 25425 89
imp 25426 89
all 25427
imp 25428 89
imp 25429 89
all 25430
imp 25431 89
imp 2957 1527
all 25433
all 25434
s 9216
+ 25436 1
= 25437 2963
imp 25438 89
all 25439
imp 25440 89
+ 2968 9216
= 17 25442
imp 25443 89
all 25444
imp 25445 89
imp 25446 89
imp 25441 25447
imp 25448 89
imp 25449 89
imp 25435 25450
imp 25451 89
imp 25452 89
imp 262 25453
imp 25454 89
imp 25455 89
all 25456
imp 25457 89
imp 25458 89
all 25459
imp 25460 89
= 282 1257
imp 25462 89
all 25463
imp 25464 89
imp 25465 89
imp 1256 25466
imp 25467 89
imp 20363 25468
imp 19345 25469
all 25470
all 25471
= 127 25413
imp 25473 89
all 25474
imp 25475 89
imp 25476 89
imp 25412 25477
imp 25478 89
imp 25479 89
imp 25472 25480
imp 25481 89
imp 25482 89
imp 20356 25483
imp 25484 89
imp 25485 89
all 25486
imp 25487 89
spec 25459 5 4363
spec 25486 1 4363
= 1102 20449
imp 25491 89
all 25492
imp 25493 89
+ 20454 1100
= 599 25495
imp 25496 89
all 25497
imp 25498 89
imp 25499 89
imp 25494 25500
imp 25501 89
spec 20505 9511 20509
mp 20467 25503 20518
= 1252 20475
imp 25505 89
all 25506
imp 25507 89
+ 20480 1250
= 606 25509
imp 25510 89
all 25511
imp 25512 89
imp 25513 89
imp 25508 25514
imp 25515 89
imp 20534 25516
imp 16351 25517
= 1514 20552
imp 25519 89
all 25520
imp 25521 89
+ 20557 1512
= 777 25523
imp 25524 89
all 25525
imp 25526 89
imp 25527 89
imp 25522 25528
imp 25529 89
imp 786 25530
imp 2867 25531
all 25532
spec 25533 5 4363
spec 25518 1 25534
mp 1180 25535 4363
mp 20240 25536 20730
mp 25502 25504 25537
intro 25538
mp 1180 25539 20745
mp 1114 4363 25540
intro 25541
* 17 1249
s 25543
+ 25544 1
= 25545 20753
imp 25546 89
all 25547
imp 25548 89
+ 20758 25543
= 282 25550
imp 25551 89
all 25552
imp 25553 89
imp 25554 89
imp 25549 25555
imp 25556 89
= 1252 20770
imp 25558 89
all 25559
imp 25560 89
+ 20775 1250
= 282 25562
imp 25563 89
all 25564
imp 25565 89
imp 25566 89
imp 25561 25567
imp 25568 89
subst 25569 599 1 20967 4363
subst 25557 606 5 20767 25570
mp 1114 4363 25571
intro 25572
mp 20447 25542 25573
intro 25574
dne 25575
intro 25576
intro 25577
gen 25578
gen 25579
mp 24793 4363 25580
mp 25386 25581 4363
intro 25582
mp 25389 20445 25583
intro 25584
mp 25392 25490 25585
intro 25586
mp 25488 25489 25587
intro 25588
intro 25589
mp 25399 4363 20991
intro 25591
dne 25592
mp 20244 25590 25593
intro 25594
mp 25386 4363 4363
intro 25596
intro 25597
mp 25399 4363 25598
intro 25599
dne 25600
mp 25386 25595 25601
intro 25602
mp 25400 25603 4363
mp 25461 4363 25604
intro 25605
gen 25606
mp 25402 4363 25607
intro 25608
dne 25609
mp 25432 4363 25610
intro 25611
gen 25612
mp 25405 25406 25613
intro 25614
dne 25615
intro 25616
mp 865 4363 21021
intro 25618
dne 25619
mp 766 25617 25620
intro 25621
mp 863 4363 4363
intro 25623
intro 25624
mp 865 4363 25625
intro 25626
dne 25627
mp 863 25622 25628
intro 25629
mp 866 4363 4363
intro 25631
intro 25632
mp 868 4363 25633
intro 25634
dne 25635
mp 866 25630 25636
intro 25637
mp 868 4363 21045
intro 25639
dne 25640
mp 262 25638 25641
intro 25642
mp 869 25643 4363
mp 25398 4363 25644
intro 25645
gen 25646
mp 871 4363 25647
intro 25648
dne 25649
mp 25372 4363 25650
intro 25651
gen 25652
mp 874 4363 25653
intro 25654
dne 25655
intro 25656
gen 25657
gen 25658
gen 25659
mp 918 25346 25660
intro 25661
s 8238
= 7 25663
imp 25664 89
all 25665
imp 25666 89
* 1 25663
+ 25668 5
= 777 25669
imp 25670 89
all 25671
imp 25672 89
imp 25673 89
imp 25667 25674
imp 25675 89
imp 25676 89
all 25677
imp 819 89
all 25679
imp 25680 89
= 1249 274
imp 25682 89
all 25683
imp 25684 89
imp 25685 89
imp 272 25686
imp 25687 89
imp 25688 89
all 25689
imp 25690 89
all 25691
spec 423 599 4363
spec 25692 282 25693
spec 25681 5 25694
= 184 25663
imp 25696 89
all 25697
imp 25698 89
+ 25668 17
= 777 25700
imp 25701 89
all 25702
imp 25703 89
imp 25704 89
imp 25699 25705
imp 25706 89
* 648 777
s 25708
= 7 25709
imp 25710 89
all 25711
imp 25712 89
* 1 25709
+ 25714 5
= 810 25715
imp 25716 89
all 25717
imp 25718 89
imp 25719 89
imp 25713 25720
imp 25721 89
* 648 599
s 25723
= 184 25724
imp 25725 89
all 25726
imp 25727 89
* 1 25724
+ 25729 17
= 606 25730
imp 25731 89
all 25732
imp 25733 89
imp 25734 89
imp 25728 25735
imp 25736 89
= 7 25724
imp 25738 89
all 25739
imp 25740 89
+ 25729 5
= 606 25742
imp 25743 89
all 25744
imp 25745 89
imp 25746 89
imp 25741 25747
imp 25748 89
imp 25749 119
imp 25737 25750
* 650 606
s 25752
= 184 25753
imp 25754 89
all 25755
imp 25756 89
* 1 25753
+ 25758 17
= 777 25759
imp 25760 89
all 25761
imp 25762 89
imp 25763 89
imp 25757 25764
imp 25765 89
= 7 25753
imp 25767 89
all 25768
imp 25769 89
+ 25758 5
= 777 25771
imp 25772 89
all 25773
imp 25774 89
imp 25775 89
imp 25770 25776
imp 25777 89
imp 25778 119
imp 25766 25779
all 25780
* 386 777
s 25782
= 184 25783
imp 25784 89
all 25785
imp 25786 89
* 1 25783
+ 25788 17
= 810 25789
imp 25790 89
all 25791
imp 25792 89
imp 25793 89
imp 25787 25794
imp 25795 89
= 7 25783
imp 25797 89
all 25798
imp 25799 89
+ 25788 5
= 810 25801
imp 25802 89
all 25803
imp 25804 89
imp 25805 89
imp 25800 25806
imp 25807 89
imp 25808 119
imp 25796 25809
all 25810
all 25811
= 1249 549
imp 25813 89
all 25814
imp 25815 89
imp 25816 89
imp 547 25817
imp 25818 89
= 1249 704
imp 25820 89
all 25821
imp 25822 89
imp 25823 89
imp 703 25824
imp 25825 89
imp 25826 119
imp 25819 25827
all 25828
all 25829
all 25830
spec 717 282 4363
spec 25831 142 25832
spec 25812 17 25833
spec 25781 1 25834
spec 25751 5 25835
= 752 142
imp 25837 89
all 25838
imp 25839 89
= 649 282
imp 25841 89
all 25842
imp 25843 89
imp 25722 25749
imp 25844 25845
imp 770 20598
all 25847
spec 25848 17 4363
spec 25846 1 25849
mp 25840 25850 4363
mp 25676 25851 4363
mp 21829 25836 25852
mp 21992 25853 4363
subst 25722 1 5 25854 4363
mp 25707 4363 25855
intro 25856
gen 25857
mp 25678 25695 25858
intro 25859
dne 25860
intro 25861
intro 25862
intro 25863
gen 25864
gen 25865
gen 25866
gen 25867
gen 25868
gen 25869
gen 25870
mp 844 25662 25871
intro 25872
imp 451 371
imp 332 25874
all 25875
+ 282 17
+ 25877 1
= 25878 5
imp 25879 89
all 25880
imp 25881 89
imp 25882 89
imp 25876 25883
imp 25884 89
imp 25885 89
imp 332 25886
imp 25887 89
imp 25888 89
all 25889
+ 599 127
+ 25891 1
= 25892 5
imp 25893 89
all 25894
imp 25895 89
imp 25896 89
imp 374 25897
imp 25898 89
imp 25899 89
imp 332 25900
imp 25901 89
imp 25902 89
all 25903
imp 25904 89
spec 384 128 4363
spec 25905 5 25906
imp 819 281
imp 1011 25908
all 25909
all 25910
imp 25911 89
imp 1081 25912
imp 25913 89
imp 25914 89
all 25915
imp 25916 89
imp 25917 89
all 25918
imp 25919 89
imp 786 737
imp 770 25921
all 25922
all 25923
imp 25924 89
all 25925
imp 22520 371
imp 332 25927
all 25928
imp 819 737
imp 1011 25930
all 25931
all 25932
imp 25933 89
all 25934
imp 25935 89
imp 16517 25936
imp 25929 25937
imp 332 25938
imp 20597 737
imp 598 25940
all 25941
all 25942
imp 25943 89
all 25944
imp 25945 89
imp 22607 25946
imp 374 25947
imp 332 25948
all 25949
= 1511 608
imp 25951 89
all 25952
imp 25953 89
imp 25954 89
imp 605 25955
imp 25956 89
imp 25957 737
imp 598 25958
all 25959
all 25960
imp 25961 89
all 25962
imp 25963 89
imp 9838 25964
imp 374 25965
imp 332 25966
all 25967
all 25968
spec 750 142 4363
spec 25969 127 25970
spec 25950 17 25971
spec 25939 1 25972
mp 332 25973 4363
mp 25876 25974 4363
= 1344 25877
imp 25976 89
all 25977
imp 25978 89
= 1503 25891
imp 25980 89
all 25981
imp 25982 89
imp 25896 16517
imp 25983 25984
imp 123 22607
imp 22571 25986
all 25987
spec 140 142 4363
spec 25988 8506 25989
spec 25985 1 25990
= 8506 8506
spec 25977 5 4363
refl 8506
law 25994
mp 25992 25993 25995
intro 25996
mp 25979 25991 25997
mp 25882 25998 4363
mp 11808 25975 25999
imp 20597 281
imp 1180 26001
all 26002
all 26003
imp 26004 89
imp 3342 26005
imp 26006 89
imp 26007 89
all 26008
imp 26009 89
imp 26010 89
all 26011
imp 26012 89
= 649 20131
imp 26014 89
all 26015
imp 26016 89
* 1 20131
+ 26018 142
= 5 26019
imp 26020 89
all 26021
imp 26022 89
imp 26023 89
imp 26017 26024
imp 26025 89
= 142 20233
imp 26027 89
all 26028
imp 26029 89
imp 26030 89
imp 20231 26031
imp 26032 89
= 127 20233
imp 26034 89
all 26035
imp 26036 89
imp 26037 89
imp 20231 26038
imp 26039 89
imp 26033 26040
imp 1011 26041
all 26042
all 26043
imp 26044 89
imp 26026 26045
imp 26046 89
imp 26047 89
all 26048
imp 22520 503
imp 332 26050
all 26051
imp 16521 584
imp 332 26053
all 26054
* 876 142
s 26056
= 184 26057
imp 26058 89
all 26059
imp 26060 89
* 1 26057
+ 26062 17
= 5 26063
imp 26064 89
all 26065
imp 26066 89
imp 26067 89
imp 26061 26068
imp 26069 89
= 282 608
imp 26071 89
all 26072
imp 26073 89
imp 26074 89
imp 605 26075
imp 26076 89
imp 26077 622
imp 1180 26078
all 26079
all 26080
imp 26081 89
imp 26070 26082
imp 26083 89
imp 26084 89
all 26085
imp 26086 89
imp 367 26087
imp 26055 26088
imp 580 26089
imp 367 455
imp 332 26091
all 26092
= 5 21985
imp 26094 89
all 26095
imp 26096 89
imp 26097 89
imp 21984 26098
imp 26099 89
= 599 779
imp 26101 89
all 26102
imp 26103 89
imp 26104 89
imp 776 26105
imp 26106 89
= 127 779
imp 26108 89
all 26109
imp 26110 89
imp 26111 89
imp 776 26112
imp 26113 89
imp 26107 26114
imp 598 26115
all 26116
all 26117
imp 26118 89
imp 26100 26119
imp 26120 89
imp 26121 89
all 26122
imp 26123 89
imp 451 26124
imp 26093 26125
imp 447 26126
all 26127
spec 638 1 4363
spec 637 5 26129
spec 26128 127 26130
spec 26090 17 26131
mp 328 26132 4363
mp 26052 26133 4363
= 25892 17
imp 26135 89
all 26136
imp 26137 89
= 128 25891
imp 26139 89
all 26140
imp 26141 89
+ 606 142
= 143 26143
imp 26144 89
all 26145
imp 26146 89
+ 26143 1
= 26148 5
imp 26149 89
all 26150
imp 26151 89
imp 26152 722
imp 26147 26153
spec 11811 25877 11812
spec 26154 5 26155
= 9105 25877
spec 26140 282 4363
spec 8417 282 8418
mp 26157 26158 26159
intro 26160
mp 26142 26156 26161
mp 26138 26162 4363
mp 132 26134 26163
imp 20620 281
imp 1292 26165
all 26166
all 26167
imp 26168 89
imp 9328 26169
imp 26170 89
imp 26171 89
all 26172
imp 26173 89
imp 26174 89
all 26175
imp 26176 89
spec 26175 1 4363
imp 819 26040
imp 1011 26179
all 26180
all 26181
imp 26182 89
imp 26026 26183
imp 26184 89
spec 26008 17 4363
mp 26026 4363 4363
= 282 20527
imp 26188 89
all 26189
imp 26190 89
imp 26191 89
imp 20525 26192
imp 26193 89
= 142 20527
imp 26195 89
all 26196
imp 26197 89
imp 26198 89
imp 20525 26199
imp 26200 89
imp 26194 26201
imp 7116 26202
= 282 779
imp 26204 89
all 26205
imp 26206 89
imp 26207 89
imp 776 26208
imp 26209 89
imp 26107 26210
imp 1292 26211
all 26212
spec 26213 5 4363
spec 26203 1 26214
mp 1011 26215 4363
* 386 810
s 26217
= 7 26218
imp 26219 89
all 26220
imp 26221 89
* 1 26218
+ 26223 5
= 1249 26224
imp 26225 89
all 26226
imp 26227 89
imp 26228 89
imp 26222 26229
imp 26230 89
imp 26231 26194
imp 7116 26232
imp 20620 26107
imp 1292 26234
all 26235
spec 26236 5 4363
spec 26233 1 26237
mp 1011 26238 4363
mp 819 26239 4363
mp 26033 26216 26240
intro 26241
intro 26242
gen 26243
gen 26244
mp 26182 26187 26245
intro 26246
mp 26185 26186 26247
intro 26248
mp 26010 26178 26249
intro 26250
intro 26251
mp 26044 4363 4363
intro 26253
intro 26254
mp 26046 4363 26255
intro 26256
dne 26257
mp 26044 26252 26258
intro 26259
intro 26187
intro 26261
mp 26046 4363 26262
intro 26263
dne 26264
mp 26026 26260 26265
intro 26266
mp 26047 26267 4363
mp 26177 4363 26268
intro 26269
gen 26270
mp 26049 26164 26271
intro 26272
dne 26273
mp 26013 4363 26274
intro 26275
gen 26276
mp 25926 26000 26277
intro 26278
dne 26279
intro 26280
mp 25882 4363 4363
intro 26282
intro 26283
mp 25884 4363 26284
intro 26285
dne 26286
mp 25882 26281 26287
intro 26288
mp 25876 4363 4363
intro 26290
intro 26291
mp 25884 4363 26292
intro 26293
dne 26294
mp 25876 26289 26295
intro 26296
mp 25885 4363 4363
intro 26298
intro 26299
mp 25887 4363 26300
intro 26301
dne 26302
mp 25885 26297 26303
intro 26304
mp 332 4363 4363
intro 26306
intro 26307
mp 25887 4363 26308
intro 26309
dne 26310
mp 332 26305 26311
intro 26312
mp 25888 26313 4363
mp 25920 4363 26314
intro 26315
gen 26316
mp 25890 25907 26317
intro 26318
dne 26319
gen 26320
gen 26321
gen 26322
gen 26323
mp 803 25873 26324
intro 26325
imp 786 26040
imp 2393 26327
all 26328
all 26329
imp 26330 89
all 26331
imp 26332 89
imp 367 26333
all 26334
spec 26334 5 4363
mp 15533 26336 15558
intro 26337
= 184 648
imp 26339 89
all 26340
imp 26341 89
imp 26342 26327
all 26343
all 26344
imp 26345 89
all 26346
imp 26347 89
imp 510 26348
imp 26334 26349
all 26350
imp 266 738
all 26352
all 26353
imp 26354 89
all 26355
imp 26356 89
imp 21235 26357
ind 26334
= 0 274
imp 26360 89
all 26361
imp 26362 89
imp 26363 89
imp 272 26364
imp 26365 89
imp 20240 26366
imp 266 26367
all 26368
all 26369
spec 26355 0 4363
mp 26370 26371 21261
intro 26372
intro 26373
mp 26358 26359 26374
mp 367 4363 4363
= 184 650
imp 26377 89
all 26378
imp 26379 89
imp 819 622
imp 26380 26381
all 26382
all 26383
imp 26384 89
all 26385
imp 26386 89
imp 20534 89
all 26388
imp 786 89
all 26390
imp 26391 89
= 810 274
imp 26393 89
all 26394
imp 26395 89
imp 26396 89
imp 272 26397
imp 26398 89
imp 26399 89
all 26400
imp 26401 89
all 26402
spec 423 282 4363
spec 26403 142 26404
spec 26392 5 26405
imp 20597 26114
imp 880 26407
all 26408
all 26409
imp 26410 89
all 26411
imp 26412 89
* 648 282
s 26414
= 184 26415
imp 26416 89
all 26417
imp 26418 89
* 1 26415
+ 26420 17
= 5 26421
imp 26422 89
all 26423
imp 26424 89
imp 26425 89
imp 26419 26426
imp 26427 89
imp 26210 26114
imp 770 26429
all 26430
all 26431
imp 26432 89
imp 26428 26433
imp 26434 89
imp 26435 89
all 26436
imp 22520 2444
imp 332 26438
all 26439
* 650 599
s 26441
= 184 26442
imp 26443 89
all 26444
imp 26445 89
* 1 26442
+ 26447 17
= 5 26448
imp 26449 89
all 26450
imp 26451 89
imp 26452 89
imp 26446 26453
imp 26454 89
= 599 812
imp 26456 89
all 26457
imp 26458 89
imp 26459 89
imp 809 26460
imp 26461 89
= 127 812
imp 26463 89
all 26464
imp 26465 89
imp 26466 89
imp 809 26467
imp 26468 89
imp 26462 26469
imp 1011 26470
all 26471
all 26472
imp 26473 89
imp 26455 26474
imp 26475 89
imp 26476 89
all 26477
imp 26478 89
imp 22520 26479
imp 26440 26480
imp 6743 26481
imp 367 2826
imp 332 26483
all 26484
= 5 25700
imp 26486 89
all 26487
imp 26488 89
imp 26489 89
imp 25699 26490
imp 26491 89
= 606 20590
imp 26493 89
all 26494
imp 26495 89
imp 26496 89
imp 20588 26497
imp 26498 89
= 127 20590
imp 26500 89
all 26501
imp 26502 89
imp 26503 89
imp 20588 26504
imp 26505 89
imp 26499 26506
imp 598 26507
all 26508
all 26509
imp 26510 89
imp 26492 26511
imp 26512 89
imp 26513 89
all 26514
imp 26515 89
imp 16521 26516
imp 26485 26517
imp 9863 26518
all 26519
= 777 608
imp 26521 89
all 26522
imp 26523 89
imp 26524 89
imp 605 26525
imp 26526 89
imp 26527 622
imp 598 26528
all 26529
all 26530
imp 26531 89
imp 594 26532
imp 26533 89
imp 26534 89
all 26535
imp 26536 89
imp 367 26537
imp 587 26538
imp 580 26539
all 26540
all 26541
spec 638 5 4363
spec 26542 127 26543
spec 26520 17 26544
spec 26482 1 26545
mp 447 26546 4363
= 8 606
imp 26548 89
all 26549
imp 26550 89
imp 26551 2444
imp 332 26552
spec 26553 1 4363
mp 332 26554 4363
= 143 599
imp 26556 89
all 26557
imp 26558 89
imp 11808 123
imp 15638 26560
spec 140 1 4363
spec 139 127 26562
spec 26561 282 26563
mp 451 26564 4363
mp 26559 26565 4363
mp 16521 26555 26566
intro 26567
intro 26568
gen 26569
mp 458 26547 26570
= 2556 142
imp 26572 89
all 26573
imp 26574 89
imp 9838 123
imp 20737 26576
spec 139 599 26562
spec 26577 127 26578
* 648 606
s 26580
= 7 26581
imp 26582 89
all 26583
imp 26584 89
* 1 26581
+ 26586 5
= 777 26587
imp 26588 89
all 26589
imp 26590 89
imp 26591 89
imp 26585 26592
imp 26593 89
= 8 777
imp 26595 89
all 26596
imp 26597 89
imp 26594 26598
= 8 810
imp 26600 89
all 26601
imp 26602 89
imp 819 26603
all 26604
= 8 1249
imp 26606 89
all 26607
imp 26608 89
imp 25688 26609
all 26610
all 26611
spec 643 599 4363
spec 26612 282 26613
spec 26605 17 26614
spec 26599 1 26615
mp 20534 26616 4363
mp 26551 26579 26617
mp 26575 26618 4363
mp 451 26571 26619
imp 20620 26469
imp 10316 26621
all 26622
all 26623
imp 26624 89
all 26625
imp 26626 89
spec 26625 1 4363
= 5 282
imp 26629 89
= 752 606
imp 26631 89
all 26632
imp 26633 89
= 599 25801
imp 26635 89
all 26636
imp 26637 89
imp 26638 89
imp 25800 26639
imp 26640 89
= 142 25801
imp 26642 89
all 26643
imp 26644 89
imp 26645 89
imp 25800 26646
imp 26647 89
imp 26641 26648
imp 26634 26649
= 282 20590
imp 26651 89
all 26652
imp 26653 89
imp 26654 89
imp 20588 26655
imp 26656 89
imp 26499 26657
imp 1180 26658
all 26659
spec 26660 5 4363
spec 26650 1 26661
mp 770 26662 4363
* 386 1249
s 26664
= 7 26665
imp 26666 89
all 26667
imp 26668 89
* 1 26665
+ 26670 5
= 1511 26671
imp 26672 89
all 26673
imp 26674 89
imp 26675 89
imp 26669 26676
imp 26677 89
imp 26678 26641
imp 26634 26679
imp 20644 26499
imp 1180 26681
all 26682
spec 26683 5 4363
spec 26680 1 26684
mp 770 26685 4363
mp 20597 26686 4363
mp 26210 26663 26687
intro 26688
spec 20739 282 20740
spec 19766 282 19767
mp 880 26691 4363
mp 15643 26690 26692
mp 26630 26693 4363
mp 770 26689 26694
mp 26114 4363 26695
intro 26696
* 6 777
s 26698
= 184 26699
imp 26700 89
all 26701
imp 26702 89
* 1 26699
+ 26704 17
= 142 26705
imp 26706 89
all 26707
imp 26708 89
imp 26709 89
imp 26703 26710
imp 26711 89
subst 2003 5 282 4363 7479
* 876 810
s 26714
= 7 26715
imp 26716 89
all 26717
imp 26718 89
* 1 26715
+ 26720 5
= 1249 26721
imp 26722 89
all 26723
imp 26724 89
imp 26725 89
imp 26719 26726
imp 26727 89
* 1296 777
s 26729
= 7 26730
imp 26731 89
all 26732
imp 26733 89
* 1 26730
+ 26735 5
= 142 26736
imp 26737 89
all 26738
imp 26739 89
imp 26740 89
imp 26734 26741
imp 26742 89
= 649 26715
imp 26744 89
all 26745
imp 26746 89
+ 26720 142
= 1249 26748
imp 26749 89
all 26750
imp 26751 89
imp 26752 89
imp 26747 26753
imp 26754 89
* 1296 1249
s 26756
= 3330 26757
imp 26758 89
all 26759
imp 26760 89
* 1 26757
+ 26762 282
= 1511 26763
imp 26764 89
all 26765
imp 26766 89
imp 26767 89
imp 26761 26768
imp 26769 89
= 7 26757
imp 26771 89
all 26772
imp 26773 89
+ 26762 5
= 1511 26775
imp 26776 89
all 26777
imp 26778 89
imp 26779 89
imp 26774 26780
imp 26781 89
imp 26782 10775
imp 26770 26783
* 2871 1511
s 26785
= 184 26786
imp 26787 89
all 26788
imp 26789 89
* 1 26786
+ 26791 17
= 2563 26792
imp 26793 89
all 26794
imp 26795 89
imp 26796 89
imp 26790 26797
imp 26798 89
= 7 26786
imp 26800 89
all 26801
imp 26802 89
+ 26791 5
= 2563 26804
imp 26805 89
all 26806
imp 26807 89
imp 26808 89
imp 26803 26809
imp 26810 89
imp 26811 119
imp 26799 26812
all 26813
* 386 2563
s 26815
= 184 26816
imp 26817 89
all 26818
imp 26819 89
* 1 26816
+ 26821 17
= 3832 26822
imp 26823 89
all 26824
imp 26825 89
imp 26826 89
imp 26820 26827
imp 26828 89
= 7 26816
imp 26830 89
all 26831
imp 26832 89
+ 26821 5
= 3832 26834
imp 26835 89
all 26836
imp 26837 89
imp 26838 89
imp 26833 26839
imp 26840 89
imp 26841 119
imp 26829 26842
all 26843
all 26844
= 4037 549
imp 26846 89
all 26847
imp 26848 89
imp 26849 89
imp 547 26850
imp 26851 89
= 4037 704
imp 26853 89
all 26854
imp 26855 89
imp 26856 89
imp 703 26857
imp 26858 89
imp 26859 119
imp 26852 26860
all 26861
all 26862
all 26863
spec 717 810 4363
spec 26864 777 26865
spec 26845 282 26866
spec 26814 127 26867
spec 26784 1 26868
mp 26755 26869 4363
mp 26728 26870 4363
subst 26743 127 1 26871 4363
intro 26872
* 6 1249
s 26874
= 184 26875
imp 26876 89
all 26877
imp 26878 89
* 1 26875
+ 26880 17
= 1511 26881
imp 26882 89
all 26883
imp 26884 89
imp 26885 89
imp 26879 26886
imp 26887 89
refl 282
law 26889
subst 2827 282 5 26713 26890
subst 26888 5 282 26891 4363
mp 26728 26873 26892
subst 26712 282 5 26713 26893
mp 26114 4363 26894
intro 26895
mp 26630 26697 26896
intro 26897
dne 26898
intro 26899
intro 26900
gen 26901
gen 26902
mp 26410 26628 26903
intro 26904
intro 26905
mp 26432 4363 4363
intro 26907
intro 26908
mp 26434 4363 26909
intro 26910
dne 26911
mp 26432 26906 26912
intro 26913
mp 26428 4363 4363
intro 26915
intro 26916
mp 26434 4363 26917
intro 26918
dne 26919
mp 26428 26914 26920
intro 26921
mp 26435 26922 4363
mp 26627 4363 26923
intro 26924
gen 26925
mp 26437 26620 26926
intro 26927
dne 26928
mp 26413 4363 26929
intro 26930
gen 26931
mp 26389 26406 26932
intro 26933
dne 26934
mp 26387 4363 26935
intro 26936
gen 26937
mp 26332 26376 26938
intro 26939
dne 26940
intro 26941
= 25 183
imp 26943 89
all 26944
imp 26945 89
imp 201 123
imp 26946 26947
spec 139 208 26562
spec 26948 17 26949
spec 117 1 4363
mp 117 26950 26951
mp 510 26952 4363
mp 367 26942 26953
intro 26954
intro 26955
gen 26956
mp 26351 26375 26957
mp 26335 26338 26958
intro 26959
intro 26960
intro 26961
gen 26962
gen 26963
gen 26964
gen 26965
mp 751 26326 26966
intro 26967
+ 557 5
= 26969 282
imp 26970 89
all 26971
imp 26972 89
imp 26973 89
imp 703 26974
imp 26975 89
+ 557 17
= 26977 282
imp 26978 89
all 26979
imp 26980 89
imp 26981 89
imp 547 26982
imp 26983 89
= 752 26415
imp 26985 89
all 26986
imp 26987 89
* 26415 1
+ 26989 127
= 26990 599
imp 26991 89
all 26992
imp 26993 89
imp 26994 89
imp 26988 26995
imp 26996 89
= 7 26415
imp 26998 89
all 26999
imp 27000 89
+ 26989 5
= 27002 599
imp 27003 89
all 27004
imp 27005 89
imp 27006 89
imp 27001 27007
imp 27008 89
imp 27009 2351
imp 26997 27010
* 26442 1
+ 27012 17
= 27013 606
imp 27014 89
all 27015
imp 27016 89
imp 27017 89
imp 26446 27018
imp 27019 89
= 7 26442
imp 27021 89
all 27022
imp 27023 89
+ 27012 5
= 27025 606
imp 27026 89
all 27027
imp 27028 89
imp 27029 89
imp 27024 27030
imp 27031 89
imp 27032 119
imp 27020 27033
all 27034
= 674 777
imp 27036 89
all 27037
imp 27038 89
imp 27039 89
imp 673 27040
imp 27041 89
= 392 777
imp 27043 89
all 27044
imp 27045 89
imp 27046 89
imp 390 27047
imp 27048 89
imp 27049 119
imp 27042 27050
all 27051
all 27052
spec 693 142 4363
spec 27053 267 27054
spec 27035 5 27055
spec 27011 1 27056
+ 26420 5
= 599 27058
imp 27059 89
all 27060
imp 27061 89
imp 27062 89
imp 27001 27063
imp 27064 89
imp 27065 27009
* 601 1
+ 27067 5
= 27068 606
imp 27069 89
all 27070
imp 27071 89
imp 27072 89
imp 605 27073
imp 27074 89
imp 615 27075
all 27076
= 777 274
imp 27078 89
all 27079
imp 27080 89
imp 27081 89
imp 272 27082
imp 27083 89
= 406 777
imp 27085 89
all 27086
imp 27087 89
imp 27088 89
imp 272 27089
imp 27090 89
imp 27084 27091
all 27092
all 27093
spec 698 142 4363
spec 27094 127 27095
spec 27077 17 27096
spec 27066 5 27097
mp 556 27098 4363
mp 26984 27057 27099
spec 27066 1 27097
mp 711 27101 4363
mp 26976 27100 27102
intro 27103
intro 27104
gen 27105
gen 27106
gen 27107
gen 27108
gen 27109
mp 718 26968 27110
intro 27111
mp 272 4363 4363
intro 27113
intro 27114
mp 280 4363 27115
intro 27116
dne 27117
mp 272 4363 27118
mp 278 4363 4363
intro 27120
intro 27121
mp 280 4363 27122
intro 27123
dne 27124
spec 26979 1 4363
* 515 5
+ 27127 17
= 27128 1
subst 2899 142 274 4363 16647
= 27128 42
= 557 548
spec 66 268 4363
spec 27132 1 27133
refl 406
law 27135
subst 27131 405 273 27134 27136
subst 27129 274 142 27130 27137
mp 407 27126 27138
intro 27139
mp 26981 4363 27140
intro 27141
gen 27142
mp 277 27125 27143
intro 27144
dne 27145
mp 410 27119 27146
intro 27147
intro 27148
gen 27149
gen 27150
gen 27151
gen 27152
mp 699 27112 27153
intro 27154
imp 660 89
all 27156
+ 655 17
= 656 27158
= 7722 3397
imp 27160 22443
spec 16639 17 16640
spec 27161 655 27162
+ 21578 142
= 27164 1
+ 21566 127
+ 21578 127
= 27166 27167
imp 367 2351
imp 136 27169
spec 229 5 4363
spec 27170 1 27171
= 752 650
imp 27173 89
all 27174
imp 27175 89
= 649 876
imp 27177 89
all 27178
imp 27179 89
+ 1031 127
= 27181 599
+ 21566 142
= 27183 599
imp 27184 219
imp 27182 27185
imp 27180 27186
= 3330 1296
imp 27188 89
all 27189
imp 27190 89
+ 1184 142
= 27192 606
* 876 1
+ 27194 282
= 27195 606
imp 27196 219
imp 27193 27197
imp 27191 27198
all 27199
= 4376 2871
imp 27201 89
all 27202
imp 27203 89
+ 1297 282
= 27205 777
* 1296 1
+ 27207 17
= 27208 777
imp 27209 219
imp 27206 27210
imp 27204 27211
all 27212
all 27213
= 649 3479
imp 27215 89
all 27216
imp 27217 89
+ 2872 127
= 27219 810
* 2871 1
+ 27221 17
= 27222 810
imp 27223 219
imp 27220 27224
imp 27218 27225
all 27226
all 27227
all 27228
all 16570
spec 668 282 4363
spec 27230 142 27231
spec 27229 17 27232
spec 27214 127 27233
spec 27200 1 27234
spec 27187 5 27235
mp 27176 27236 4363
mp 660 27237 4363
mp 657 27238 4363
mp 123 27172 27239
= 3330 876
imp 27241 89
all 27242
imp 27243 89
= 27164 599
= 27166 599
imp 27246 367
imp 27245 27247
imp 27244 27248
= 4376 1296
imp 27250 89
all 27251
imp 27252 89
+ 1184 282
= 27254 606
+ 27194 142
= 27256 606
imp 27257 219
imp 27255 27258
imp 27253 27259
all 27260
= 8655 2871
imp 27262 89
all 27263
imp 27264 89
+ 1297 599
= 27266 777
imp 27267 27210
imp 27265 27268
all 27269
all 27270
spec 27229 127 27232
spec 27271 17 27272
spec 27261 5 27273
spec 27249 1 27274
mp 654 27275 4363
mp 657 27276 4363
mp 660 27277 4363
mp 219 27240 27278
subst 2003 5 1 27279 7479
subst 3608 1 5 27280 7649
refl 27158
law 27282
subst 27168 5 1 27281 27283
= 1 27181
refl 659
law 27286
subst 27285 659 282 4363 27287
subst 6928 659 27158 27284 27288
subst 27165 282 27158 27289 4363
mp 27159 27163 27290
mp 10774 4363 27291
intro 27292
gen 27293
mp 27157 4363 27294
intro 27295
dne 27296
mp 37 4363 27297
intro 27298
gen 27299
mp 677 4363 27300
intro 27301
dne 27302
intro 27303
mp 685 4363 4363
intro 27305
intro 27306
mp 687 4363 27307
intro 27308
dne 27309
mp 685 27304 27310
intro 27311
mp 390 4363 4363
intro 27313
intro 27314
mp 687 4363 27315
intro 27316
dne 27317
mp 390 27312 27318
intro 27319
mp 688 27320 4363
intro 27321
mp 678 4363 4363
intro 27323
intro 27324
mp 680 4363 27325
intro 27326
dne 27327
mp 678 27322 27328
intro 27329
intro 18667
intro 27331
mp 680 4363 27332
intro 27333
dne 27334
mp 673 27330 27335
intro 27336
mp 681 27337 4363
intro 27338
intro 27339
gen 27340
gen 27341
gen 27342
gen 27343
mp 694 27155 27344
intro 27345
s 27164
+ 27347 1
= 27348 27164
imp 27349 89
all 27350
imp 27351 89
spec 196 656 4363
+ 27181 1
= 27354 27164
imp 27355 89
all 27356
imp 27357 89
= 27348 27181
imp 27359 89
all 27360
imp 27361 89
+ 22022 282
s 27363
+ 27364 1
+ 20076 142
= 27365 27366
imp 27367 89
all 27368
imp 27369 89
+ 27366 1
= 27371 5
imp 27372 89
all 27373
imp 27374 89
= 27365 5
imp 27376 89
all 27377
imp 27378 89
imp 27375 27379
imp 27370 27380
* 1296 142
+ 27382 599
s 27383
+ 27384 1
= 27385 17
imp 27386 89
all 27387
imp 27388 89
= 27385 5
imp 27390 89
all 27391
imp 27392 89
imp 123 27393
imp 27389 27394
all 27395
s 656
spec 140 27397 4363
spec 27396 659 27398
spec 27381 656 27399
+ 21578 650
+ 27401 1
= 27402 27181
imp 27403 89
all 27404
imp 27405 89
= 27348 27401
imp 27407 89
all 27408
imp 27409 89
+ 22022 876
= 27365 27411
imp 27412 89
all 27413
imp 27414 89
+ 27411 1
= 27416 5
imp 27417 89
all 27418
imp 27419 89
imp 27420 27379
imp 27415 27421
+ 655 648
spec 27396 27423 27398
spec 27422 659 27424
+ 21578 648
+ 27426 1
= 27427 27401
imp 27428 89
all 27429
imp 27430 89
= 27348 27426
imp 27432 89
all 27433
imp 27434 89
+ 22022 650
= 27365 27436
imp 27437 89
all 27438
imp 27439 89
+ 27436 1
= 27441 5
imp 27442 89
all 27443
imp 27444 89
imp 27445 27379
imp 27440 27446
+ 655 386
spec 27396 27448 27398
spec 27447 27423 27449
= 27397 27448
= 27347 1
imp 27452 27379
spec 125 27397 4363
spec 27453 27448 27454
= 1 27426
addS 655 127
law 27457
refl 27448
law 27459
subst 27456 27448 27397 27458 27460
mp 27451 27455 27461
mp 27435 27450 27462
+ 21578 1
= 27464 21578
imp 27465 89
all 27466
imp 27467 89
+ 22022 1
= 27469 22022
imp 27470 89
all 27471
imp 27472 89
+ 22022 5
= 27441 27474
imp 27475 89
all 27476
imp 27477 89
imp 16703 27478
imp 27473 27479
+ 27382 1
= 27481 27382
imp 27482 89
all 27483
imp 27484 89
+ 27382 17
+ 27486 1
+ 27382 5
= 27487 27488
imp 27489 89
all 27490
imp 27491 89
imp 123 27492
imp 27485 27493
all 27494
+ 20906 1
= 27496 127
imp 27497 89
all 27498
imp 27499 89
+ 20906 17
+ 27501 1
= 27502 150
imp 27503 89
all 27504
imp 27505 89
imp 123 27506
imp 27500 27507
all 27508
all 27509
spec 159 655 4363
spec 27510 655 27511
spec 27495 386 27512
spec 27480 648 27513
spec 107 655 4363
mp 27468 27514 27515
mp 654 27516 4363
mp 27431 27463 27517
mp 27410 27425 27518
+ 1031 1
= 27520 27181
imp 27521 89
all 27522
imp 27523 89
= 27402 1031
imp 27525 89
all 27526
imp 27527 89
= 27416 20076
imp 27529 89
all 27530
imp 27531 89
= 20077 5
imp 27533 89
all 27534
imp 27535 89
imp 27536 27420
imp 27532 27537
+ 27382 1296
+ 27539 1
= 27540 17
imp 27541 89
all 27542
imp 27543 89
= 27540 5
imp 27545 89
all 27546
imp 27547 89
imp 123 27548
imp 27544 27549
all 27550
spec 140 27423 4363
spec 27551 658 27552
spec 27538 659 27553
* 650 183
+ 27555 1
= 27556 1031
imp 27557 89
all 27558
imp 27559 89
= 27402 27555
imp 27561 89
all 27562
imp 27563 89
* 876 386
= 27416 27565
imp 27566 89
all 27567
imp 27568 89
+ 27565 1
= 27570 5
imp 27571 89
all 27572
imp 27573 89
imp 27574 27420
imp 27569 27575
* 648 6
spec 27551 27577 27552
spec 27576 658 27578
= 27423 27577
= 27401 1
imp 27581 27420
spec 125 27423 4363
spec 27582 27577 27583
= 1 27555
mulS 648 5
law 27586
refl 27577
law 27588
subst 27585 27577 27423 27587 27589
mp 27580 27584 27590
mp 27564 27579 27591
= 27570 1184
imp 27593 89
all 27594
imp 27595 89
imp 11719 27596
imp 10885 27597
= 8655 1296
imp 27599 89
all 27600
imp 27601 89
= 20089 1297
imp 27603 89
all 27604
imp 27605 89
imp 123 27606
imp 27602 27607
all 27608
= 8706 127
imp 27610 89
all 27611
imp 27612 89
* 2871 17
+ 27614 1
= 27615 163
imp 27616 89
all 27617
imp 27618 89
imp 123 27619
imp 27613 27620
all 27621
all 27622
spec 172 648 4363
spec 27623 648 27624
spec 27609 6 27625
spec 27598 1 27626
mp 10881 27627 10906
mp 201 27628 4363
mp 27560 27592 27629
mp 27528 27554 27630
= 659 659
spec 27522 17 4363
mp 27632 27633 27287
intro 27634
mp 27524 27631 27635
mp 27406 27519 27636
mp 27362 27400 27637
= 659 656
= 27181 1
imp 27640 27375
spec 125 659 4363
spec 27641 656 27642
= 1 27164
refl 656
law 27645
subst 27644 656 282 4363 27646
subst 27640 282 656 27647 4363
mp 27639 27643 27648
mp 27358 27638 27649
mp 27352 27353 27650
intro 27651
imp 219 89
spec 646 1 4363
spec 645 5 27654
mp 27653 27655 4363
mp 201 27652 27656
intro 27657
dne 27658
intro 27659
intro 27660
intro 27661
gen 27662
gen 27663
gen 27664
gen 27665
gen 27666
gen 27667
mp 669 27346 27668
intro 27669
imp 3608 89
spec 225 1 4363
spec 224 5 27672
mp 219 27673 18376
imp 2351 136
spec 125 5 4363
spec 27675 1 27676
subst 3608 1 5 4363 7649
mp 119 27677 27678
mp 123 4363 27679
intro 27680
mp 27671 27674 27681
intro 27682
gen 27683
gen 27684
mp 647 27670 27685
intro 27686
+ 5 273
= 27688 142
spec 15636 273 4363
* 5 515
+ 17 27691
= 27692 1
spec 6040 273 6041
subst 27693 274 142 27130 27694
mp 27689 27690 27695
intro 27696
mp 15638 4363 27697
intro 27698
gen 27699
mp 277 27125 27700
intro 27701
dne 27702
intro 27703
gen 27704
gen 27705
gen 27706
gen 27707
mp 644 27687 27708
intro 27709
s 16594
* 27711 1
* 26415 17
s 27713
= 27712 27714
imp 27715 89
all 27716
imp 27717 89
imp 2304 27718
all 27719
imp 27720 89
all 27721
imp 219 455
imp 332 27723
all 27724
* 6 599
s 27726
* 27727 1
* 20521 17
s 27729
= 27728 27730
imp 27731 89
all 27732
imp 27733 89
imp 510 27734
all 27735
imp 27736 89
all 27737
imp 27738 89
imp 27725 27739
imp 447 27740
spec 529 17 4363
spec 27741 5 27742
mp 580 27743 4363
mp 587 27744 4363
+ 26420 127
= 5 27746
imp 27747 89
all 27748
imp 27749 89
imp 27750 89
imp 26988 27751
imp 27752 89
imp 786 26114
imp 770 27754
all 27755
all 27756
imp 27757 89
imp 27753 27758
imp 27759 89
imp 27760 89
all 27761
imp 27762 89
s 27127
* 514 282
+ 27765 17
* 27764 27766
+ 282 27767
= 27768 549
imp 27769 89
all 27770
imp 27771 89
imp 27772 89
imp 547 27773
imp 27774 89
* 26442 127
s 27776
* 26441 606
+ 27778 142
* 27777 27779
+ 606 27780
= 27781 608
imp 27782 89
all 27783
imp 27784 89
imp 27785 89
imp 605 27786
imp 27787 89
imp 615 27788
imp 598 27789
all 27790
all 27791
imp 27792 89
imp 27775 27793
imp 27794 89
s 405
* 267 142
+ 27797 5
* 27796 27798
+ 142 27799
spec 27761 27800 4363
= 25 514
imp 27802 89
all 27803
imp 27804 89
imp 136 19765
spec 190 5 4363
spec 27806 267 27807
= 143 514
imp 27809 89
all 27810
imp 27811 89
imp 11808 136
imp 16509 27813
imp 123 722
imp 1329 27815
all 27816
spec 140 5 4363
spec 27817 127 27818
spec 27814 267 27819
mp 15552 27820 4363
+ 20410 1
= 27822 514
imp 27823 89
all 27824
imp 27825 89
= 143 20410
imp 27827 89
all 27828
imp 27829 89
* 51 282
= 1344 27831
imp 27832 89
all 27833
imp 27834 89
+ 27831 1
= 27836 5
imp 27837 89
all 27838
imp 27839 89
imp 27840 11808
imp 27835 27841
imp 123 16517
imp 22553 27843
all 27844
spec 140 127 4363
spec 27845 19257 27846
spec 27842 267 27847
= 127 19257
spec 18247 19257 18248
= 1 20410
spec 56 127 4363
refl 19257
law 27853
subst 27851 19257 127 27852 27854
mp 27849 27850 27855
mp 27830 27848 27856
= 143 142
imp 27858 89
all 27859
imp 27860 89
= 27836 655
imp 27862 89
all 27863
imp 27864 89
imp 11808 27865
imp 12873 27866
+ 12107 1
= 27868 1031
imp 27869 89
all 27870
imp 27871 89
imp 123 27872
imp 10967 27873
all 27874
= 27868 163
imp 27876 89
all 27877
imp 27878 89
imp 123 27879
imp 580 27880
all 27881
all 27882
spec 172 51 4363
spec 27883 183 27884
spec 27875 127 27885
spec 27867 127 27886
mp 12869 27887 12882
spec 107 127 4363
mp 27861 27888 27889
mp 27826 27857 27890
mp 27812 27821 27891
mp 27805 27808 27892
mp 547 4363 27893
* 1 27798
+ 27895 142
* 27896 268
+ 27897 5
= 27800 27898
spec 27770 27896 4363
s 557
* 27901 27766
+ 282 27902
* 1 27766
+ 27904 282
* 27905 515
+ 27906 17
= 27903 27907
s 26989
* 26414 599
+ 27910 5
* 27909 27911
+ 599 27912
* 1 27911
+ 27914 599
* 27915 26415
+ 27916 5
= 27913 27917
all 27918
s 27012
* 26441 17
+ 27921 5
* 27920 27922
+ 17 27923
* 1 27922
+ 27925 17
* 27926 26442
+ 27927 5
= 27924 27928
all 27929
all 27930
spec 542 267 4363
spec 27931 142 27932
spec 27919 5 27933
spec 27908 1 27934
mp 27899 27900 27935
intro 27936
mp 27772 27894 27937
intro 27938
mp 27775 4363 27939
= 27067 27780
imp 27941 89
all 27942
imp 27943 89
* 25663 1
= 27945 5
imp 27946 89
all 27947
imp 27948 89
+ 777 5
= 27950 25700
imp 27951 89
all 27952
imp 27953 89
imp 27954 89
imp 25699 27955
imp 27956 89
imp 27949 27957
imp 25707 27958
+ 27910 127
* 27714 27960
= 184 25709
imp 27962 89
all 27963
imp 27964 89
+ 25714 17
= 810 27966
imp 27967 89
all 27968
imp 27969 89
imp 27970 89
imp 27965 27971
imp 27972 89
* 25709 1
= 27974 5
imp 27975 89
all 27976
imp 27977 89
+ 810 5
= 27979 27966
imp 27980 89
all 27981
imp 27982 89
imp 27983 89
imp 27965 27984
imp 27985 89
imp 27978 27986
imp 27973 27987
all 27988
= 184 26218
imp 27990 89
all 27991
imp 27992 89
+ 26223 17
= 1249 27994
imp 27995 89
all 27996
imp 27997 89
imp 27998 89
imp 27993 27999
imp 28000 89
* 26218 1
= 28002 5
imp 28003 89
all 28004
imp 28005 89
+ 1249 5
= 28007 27994
imp 28008 89
all 28009
imp 28010 89
imp 28011 89
imp 27993 28012
imp 28013 89
imp 28006 28014
imp 28001 28015
all 28016
all 28017
= 1511 549
imp 28019 89
all 28020
imp 28021 89
imp 28022 89
imp 547 28023
imp 28024 89
+ 1511 5
= 28026 549
imp 28027 89
all 28028
imp 28029 89
imp 28030 89
imp 547 28031
imp 28032 89
imp 561 28033
imp 28025 28034
all 28035
all 28036
all 28037
spec 575 599 4363
spec 28038 282 28039
spec 28018 5 28040
spec 27989 1 28041
spec 27959 27961 28042
mp 615 28043 4363
= 27067 27777
imp 28045 89
all 28046
imp 28047 89
* 876 606
s 28049
* 28050 142
s 28051
= 27945 28052
imp 28053 89
all 28054
imp 28055 89
* 28052 5
= 27945 28057
imp 28058 89
all 28059
imp 28060 89
imp 28056 28061
= 27974 17
imp 28063 89
all 28064
imp 28065 89
= 27974 69
imp 28067 89
all 28068
imp 28069 89
imp 28066 28070
all 28071
spec 352 27711 4363
spec 28072 27714 28073
spec 28062 27960 28074
* 6 606
s 28076
* 28077 1
= 28078 28052
imp 28079 89
all 28080
imp 28081 89
imp 16088 28082
spec 28083 5 4363
mp 598 28084 4363
mp 28048 28075 28085
mp 27944 28044 28086
intro 28087
intro 28088
gen 28089
gen 28090
mp 27792 27940 28091
intro 28092
mp 27795 27801 28093
intro 28094
mp 27763 4363 28095
intro 28096
gen 28097
mp 27722 27745 28098
intro 28099
dne 28100
intro 28101
intro 28102
intro 28103
gen 28104
gen 28105
gen 28106
gen 28107
mp 639 27710 28108
intro 28109
mp 547 4363 4363
intro 28111
intro 28112
mp 555 4363 28113
intro 28114
dne 28115
mp 547 4363 28116
mp 553 4363 4363
intro 28118
intro 28119
mp 555 4363 28120
intro 28121
dne 28122
= 8545 27746
imp 28124 89
all 28125
imp 28126 89
= 26989 17
imp 28128 89
all 28129
+ 26447 142
= 8547 28131
imp 28132 89
all 28133
imp 28134 89
* 8 26415
+ 28136 127
= 8545 28137
spec 28133 8 4363
* 18 26442
+ 28140 142
= 3397 28141
* 5 26415
+ 28143 127
refl 599
law 28145
subst 2547 599 28144 4363 28146
* 17 26442
+ 28148 142
+ 28149 1
= 28150 28141
* 26442 5
= 1 28152
refl 26989
law 28154
subst 28153 26989 17 4363 28155
subst 1665 17 26989 28156 5207
+ 28149 28152
= 28158 1
* 1 15256
* 5 15256
+ 283 127
+ 28161 28162
+ 5 28163
+ 10370 28164
+ 28160 28165
+ 1 28166
= 1 28141
= 28141 1
+ 28161 283
+ 5 28170
+ 10370 28171
+ 28160 28172
+ 1 28173
+ 28174 127
* 5 11511
* 17 11511
+ 28177 8242
+ 17 28178
+ 937 28179
+ 28176 28180
+ 5 28181
+ 28182 142
= 28183 1
+ 28173 127
+ 1 28185
+ 28181 142
+ 5 28187
= 28188 8
= 28187 1
+ 28172 127
+ 28160 28191
+ 28180 142
+ 28176 28193
+ 28176 1
= 28194 28195
= 28193 1
+ 28171 127
+ 10370 28198
+ 28179 142
+ 937 28200
+ 937 1
= 28201 28202
= 28200 1
+ 28170 127
+ 5 28205
+ 28178 142
+ 17 28207
= 28208 25
+ 28178 1
+ 8242 1
+ 28177 28211
= 28210 28212
* 127 11517
+ 28214 5
+ 28215 1
+ 28214 8
= 28216 28217
all 28218
spec 23 28161 4363
spec 28219 283 28220
spec 28213 127 28221
refl 28206
law 28223
subst 28209 28205 28163 28222 28224
+ 28179 1
+ 17 28210
= 28226 28227
spec 6069 28170 6070
spec 28228 127 28229
subst 28204 28206 28164 28225 28230
refl 28199
law 28232
subst 28203 28198 28164 28231 28233
+ 28180 1
+ 937 28226
= 28235 28236
+ 17423 5
+ 28238 1
+ 17423 8
= 28239 28240
all 28241
spec 23 10370 4363
spec 28242 28171 28243
spec 28237 127 28244
subst 28197 28199 28165 28234 28245
refl 28192
law 28247
subst 28196 28191 28165 28246 28248
+ 28181 1
+ 28176 28235
= 28250 28251
* 17 11517
+ 28253 5
+ 28254 1
+ 28253 8
= 28255 28256
all 28257
spec 23 28160 4363
spec 28258 28172 28259
spec 28252 127 28260
subst 28190 28192 28166 28249 28261
refl 28186
law 28263
subst 28189 28185 28166 28262 28264
+ 28182 1
+ 5 28250
= 28266 28267
spec 22 28173 6003
spec 28268 127 28269
subst 28184 28186 28167 28265 28270
= 28141 7722
= 28140 1
+ 15256 282
+ 51 28274
* 13 28275
+ 11511 599
+ 51 28277
* 5971 28278
= 28279 1
+ 28160 10370
+ 1 28281
+ 28282 28171
+ 28176 937
+ 5 28284
+ 28285 28179
= 28286 1
+ 28281 28171
+ 1 28288
+ 28284 28179
+ 5 28290
= 28291 8
+ 28284 1
+ 28176 28202
= 28293 28294
spec 28258 10370 28259
spec 28295 28171 28296
refl 28289
law 28298
subst 28292 28288 28173 28297 28299
+ 28285 1
+ 5 28293
= 28301 28302
spec 22 28281 6003
spec 28303 28171 28304
subst 28287 28289 28174 28300 28305
* 1 28275
* 5 28275
+ 28307 28308
* 5 28278
* 17 28278
+ 28310 28311
= 28312 1
+ 28282 28308
+ 28285 28311
= 28315 28301
= 28311 1
* 5 51
* 5 28274
+ 28318 28319
* 17 28277
+ 8314 28321
= 28322 1
+ 5 28319
+ 17 28321
= 28325 25
+ 11511 1
* 17 28327
+ 28177 70
= 28328 28329
* 127 8
+ 163 341
= 28331 28332
all 28333
spec 74 5 4363
spec 28334 15256 28335
spec 28330 282 28336
refl 28324
law 28338
subst 28326 28319 28170 28337 28339
+ 1 28321
= 28322 28341
refl 28320
law 28343
subst 28342 28318 5 24274 28344
subst 28323 28324 28171 28340 28345
* 17 319
+ 8314 70
= 28347 28348
spec 28334 51 28335
spec 28349 28274 28350
subst 28317 28320 28171 28346 28351
refl 28314
law 28353
subst 28316 28308 28171 28352 28354
+ 1 28311
= 28312 28356
= 28310 1
* 1 28274
+ 52 28359
* 5 28277
+ 28318 28361
= 28362 1
+ 1 28359
+ 5 28361
= 28365 8
* 5 28327
+ 28176 59
= 28367 28368
spec 74 1 4363
spec 73 15256 28370
spec 28369 282 28371
refl 28364
law 28373
subst 28366 28359 28281 28372 28374
+ 1 28361
= 28362 28376
spec 53 1 4363
refl 28360
law 28379
subst 28377 52 1 28378 28380
subst 28363 28364 28282 28375 28381
* 5 319
+ 28318 59
= 28383 28384
spec 73 51 28370
spec 28385 28274 28386
subst 28358 28360 28282 28382 28387
refl 28309
law 28389
subst 28357 28307 28282 28388 28390
subst 28313 28314 28283 28355 28391
* 5971 1
+ 59 70
= 28393 28394
spec 80 1 4363
spec 79 5 28396
spec 28395 28275 28397
subst 28280 28309 28283 28392 28398
subst 28280 28283 28174 28306 28399
* 13 26415
* 5971 26442
= 28402 28393
= 26442 1
+ 28274 51
+ 28277 51
= 28406 1
+ 15256 5969
+ 11511 319
+ 51 28327
= 28409 28410
+ 11517 8
+ 5 11529
= 28412 28413
all 28414
spec 34 15256 4363
spec 28415 51 28416
spec 28411 282 28417
+ 15256 6012
+ 11511 6016
= 28420 28327
refl 28419
law 28422
subst 28421 6012 5969 6015 28423
+ 28277 1
+ 11511 1503
= 28425 28426
+ 11517 5
+ 28428 1
= 28429 28412
all 28430
spec 23 15256 4363
spec 28431 282 28432
spec 28427 51 28433
subst 28407 28419 28408 28424 28434
subst 28407 28408 28275 28418 28435
s 28274
= 1 28406
+ 28274 0
s 28439
+ 28277 0
s 28441
= 28442 208
add0 28274
law 28444
refl 28440
law 28446
subst 28443 28439 28274 28445 28447
addS 28274 0
law 28449
subst 28407 28440 28437 28448 28450
refl 28405
law 28452
subst 28438 28405 28437 28451 28453
= 26442 208
= 26441 1
* 7662 282
* 5969 599
= 28458 1
+ 282 15256
spec 6013 15256 6014
+ 27831 15256
+ 8342 11511
+ 1 11511
= 28463 28464
spec 56 282 4363
refl 28462
law 28467
subst 28465 27831 282 28466 28468
* 5969 1
+ 55 1283
= 28470 28471
spec 8382 142 8383
spec 28472 282 28473
subst 28459 28462 28460 28469 28474
subst 28459 28460 28274 28461 28475
= 26441 9365
refl 26414
law 28478
subst 28477 648 7662 11626 28479
subst 28456 28457 28274 28476 28480
refl 26415
law 28482
subst 28455 26414 28274 28481 28483
subst 28404 28437 28405 28454 28484
subst 28404 28405 28275 28436 28485
refl 28401
law 28487
subst 28403 26415 28275 28486 28488
= 28140 26447
refl 28136
law 28491
subst 28490 8 13 6042 28492
subst 28273 28401 28276 28489 28493
subst 28273 28276 28174 28400 28494
refl 28137
law 28496
subst 28272 28136 28174 28495 28497
subst 28169 28175 28167 28271 28498
subst 28168 28137 28167 28499 28497
+ 28164 28282
+ 8242 142
+ 28177 28502
+ 17 28503
+ 28504 28285
= 28505 1
+ 10370 28163
+ 28160 28507
+ 1 28508
+ 5 28509
+ 937 28503
+ 28176 28511
+ 5 28512
+ 17 28513
= 28514 1
+ 5 28508
+ 1 28516
+ 17 28512
+ 5 28518
= 28519 8
= 28518 1
+ 5 28507
+ 28160 28522
+ 17 28511
+ 28176 28524
= 28525 28195
+ 17 28202
+ 937 25
= 28527 28528
spec 5994 10370 5995
spec 28529 28163 28530
refl 28523
law 28532
subst 28526 28522 28165 28531 28533
+ 17 28195
+ 28176 25
= 28535 28536
spec 5994 28160 5995
spec 28537 28507 28538
subst 28521 28523 28166 28534 28539
refl 28517
law 28541
subst 28520 28516 28166 28540 28542
spec 32 28508 6090
subst 28515 28517 28167 28543 28544
+ 28163 28282
+ 5 28546
+ 28503 28285
+ 17 28548
= 28549 25
= 28548 1
+ 10370 28162
+ 28160 28552
+ 1 28553
+ 28161 28554
+ 937 28502
+ 28176 28556
+ 5 28557
+ 28177 28558
= 28559 1
+ 28161 28553
+ 1 28561
+ 28177 28557
+ 5 28563
= 28564 8
= 28563 1
+ 28161 28552
+ 28160 28567
+ 28177 28556
+ 28176 28569
= 28570 28195
+ 28177 28202
+ 28177 1
+ 937 28573
= 28572 28574
+ 28214 1
+ 5 28576
= 28217 28577
all 28578
spec 34 28161 4363
spec 28579 10370 28580
spec 28575 28162 28581
refl 28568
law 28583
subst 28571 28567 28507 28582 28584
+ 28177 28195
+ 28176 28573
= 28586 28587
spec 28579 28160 28580
spec 28588 28552 28589
subst 28566 28568 28508 28585 28590
refl 28562
law 28592
subst 28565 28561 28508 28591 28593
+ 28177 8
+ 5 28573
= 28595 28596
spec 28579 1 28580
spec 28597 28553 28598
subst 28560 28562 28509 28594 28599
+ 28162 28282
+ 28161 28601
+ 28502 28285
+ 28177 28603
= 28604 28573
= 28603 1
+ 10370 127
+ 28160 28607
+ 1 28608
+ 283 28609
+ 937 142
+ 28176 28611
+ 5 28612
+ 8242 28613
= 28614 1
+ 283 28608
+ 1 28616
+ 8242 28612
+ 5 28618
= 28619 8
= 28618 1
+ 283 28607
+ 28160 28622
+ 8242 28611
+ 28176 28624
= 28625 28195
+ 8242 28202
+ 937 28211
= 28627 28628
+ 8257 8
+ 5 8470
= 28630 28631
all 28632
spec 34 283 4363
spec 28633 10370 28634
spec 28629 127 28635
refl 28623
law 28637
subst 28626 28622 28552 28636 28638
+ 8242 28195
+ 28176 28211
= 28640 28641
spec 28633 28160 28634
spec 28642 28607 28643
subst 28621 28623 28553 28639 28644
refl 28617
law 28646
subst 28620 28616 28553 28645 28647
+ 8242 8
+ 5 28211
= 28649 28650
spec 28633 1 28634
spec 28651 28608 28652
subst 28615 28617 28554 28648 28653
+ 127 28282
+ 283 28655
+ 142 28285
+ 8242 28657
= 28658 28211
= 28657 1
+ 127 28281
+ 1 28661
+ 142 28284
+ 5 28663
= 28664 8
= 28663 1
+ 127 10370
+ 28160 28667
+ 142 937
+ 28176 28669
= 28670 28195
spec 7723 10370 7724
refl 28668
law 28673
subst 28671 28667 28607 28672 28674
+ 142 28195
+ 28176 143
= 28676 28677
spec 7669 28160 7670
spec 28678 10370 28679
subst 28666 28668 28608 28675 28680
refl 28662
law 28682
subst 28665 28661 28608 28681 28683
spec 7669 1 7670
spec 8457 28281 28685
subst 28660 28662 28609 28684 28686
refl 28656
law 28688
subst 28659 28655 28609 28687 28689
+ 28502 1
+ 8242 143
= 28691 28692
+ 8257 5
+ 28694 1
= 28695 28630
all 28696
spec 23 283 4363
spec 28697 127 28698
spec 28693 28282 28699
subst 28606 28656 28610 28690 28700
subst 28606 28610 28554 28654 28701
refl 28602
law 28703
subst 28605 28601 28554 28702 28704
+ 28503 1
+ 28177 28691
= 28706 28707
spec 28219 28162 28220
spec 28708 28282 28709
subst 28551 28602 28555 28705 28710
subst 28551 28555 28509 28600 28711
refl 28547
law 28713
subst 28550 28546 28509 28712 28714
+ 28504 1
+ 17 28706
= 28716 28717
spec 6069 28163 6070
spec 28718 28282 28719
subst 28506 28547 28510 28715 28720
subst 28506 28510 28167 28545 28721
+ 28164 26989
+ 28504 28152
= 28724 28716
= 28152 1
* 28275 1
* 28278 5
= 28728 1
* 28274 1
+ 55 28730
* 28277 5
+ 248 28732
= 28733 1
+ 1 28730
+ 5 28732
= 28736 8
= 28732 1
+ 23826 1283
* 11511 5
+ 28740 15330
= 28741 1
+ 28160 1283
+ 28176 15330
= 28744 28195
= 1554 9365
spec 66 282 4363
spec 28746 1 28747
refl 28743
law 28749
subst 28745 1283 10370 28748 28750
= 28741 18396
= 28740 1
* 142 10370
* 282 937
= 28755 1
* 3261 282
* 283 1
* 5 1283
= 28758 28759
spec 85 142 10111
spec 28760 282 28761
* 1428 282
* 2210 599
= 28764 9365
spec 23797 1 23798
refl 28763
law 28767
subst 28765 1428 3261 28766 28768
= 1 28764
spec 25230 1 25231
spec 14553 282 28771
subst 28770 28763 28754 28772 28768
subst 28756 28763 28757 28769 28773
subst 28756 28757 28160 28762 28774
* 282 15330
= 28776 1283
refl 23827
law 28778
subst 28777 1283 10370 28748 28779
* 11511 1
* 282 1554
= 28781 28782
spec 25230 282 25231
spec 28783 1 28784
subst 28753 23827 28754 28780 28785
subst 28753 28754 28160 28775 28786
refl 28739
law 28788
subst 28752 23826 28160 28787 28789
subst 28742 28743 28281 28751 28790
* 28277 1
+ 28781 1554
= 28792 28793
* 28428 1
* 11517 1
+ 28796 59
= 28795 28797
all 28798
spec 80 15256 4363
spec 28799 282 28800
spec 28794 1 28801
subst 28738 28739 28281 28791 28802
refl 28735
law 28804
subst 28737 28730 28281 28803 28805
+ 1 28732
= 28733 28807
refl 28731
law 28809
subst 28808 55 1 9000 28810
subst 28734 28735 28282 28806 28811
* 28278 1
+ 55 28792
= 28813 28814
spec 8382 28274 8383
spec 28815 1 28816
subst 28729 28731 28282 28812 28817
= 28152 64
subst 28819 26415 28275 28486 28155
subst 28726 28727 28282 28818 28820
refl 28723
law 28822
subst 28725 26989 28282 28821 28823
+ 1 28152
= 28158 28825
= 28149 1
= 28149 7722
= 28148 1
= 28148 70
refl 28143
law 28831
subst 28830 26415 28275 28486 28832
subst 28829 28308 28171 28352 28833
refl 28144
law 28835
subst 28828 28143 28171 28834 28836
subst 28827 28198 28164 28231 28837
+ 28144 26989
refl 28839
law 28840
subst 28826 28144 28164 28838 28841
subst 28159 28723 28501 28824 28842
subst 28159 28501 28167 28722 28843
subst 28159 28167 28137 28500 28844
subst 28151 26989 17 28157 28845
subst 28142 28144 599 28147 28846
mp 28138 28139 28847
intro 28848
mp 28135 4363 28849
intro 28850
gen 28851
mp 28130 4363 28852
intro 28853
dne 28854
mp 28127 4363 28855
intro 28856
gen 28857
mp 552 28123 28858
intro 28859
dne 28860
mp 566 28117 28861
intro 28862
intro 28863
intro 28864
gen 28865
gen 28866
gen 28867
gen 28868
gen 28869
mp 576 28110 28870
intro 28871
* 753 2337
+ 127 28873
= 28874 1
* 127 127
* 17 28876
* 1 28877
+ 17 2464
+ 5 28879
+ 28878 28880
+ 14504 28881
+ 10105 28882
+ 64 28883
* 5 2337
+ 28885 127
* 28886 648
+ 28887 17
= 1 28888
= 28888 1
+ 28878 28879
+ 14504 28891
+ 10105 28892
+ 64 28893
+ 28894 5
* 5 2459
* 142 142
* 127 28897
* 5 28898
+ 127 9001
+ 28899 28900
+ 14506 28901
+ 28896 28902
+ 10094 28903
+ 28904 17
= 28905 1
+ 28893 5
+ 64 28907
+ 28903 17
+ 10094 28909
+ 10094 1
= 28910 28911
= 28909 1
+ 28892 5
+ 10105 28914
+ 28902 17
+ 28896 28916
+ 28896 1
= 28917 28918
= 28916 1
+ 28891 5
+ 14504 28921
+ 28901 17
+ 14506 28923
+ 14506 1
= 28924 28925
= 28923 1
+ 28879 5
+ 28878 28928
+ 28900 17
+ 28899 28930
+ 28899 1
= 28931 28932
= 28930 1
+ 5 2464
+ 17 28935
+ 127 25
+ 17 128
= 28937 28938
spec 8458 5 8459
spec 28939 2464 28940
+ 2464 5
+ 17 28942
+ 9001 17
+ 127 28944
= 28945 128
+ 9001 1
+ 1 9001
= 28947 28948
spec 15 2464 4363
spec 28949 5 28950
refl 28943
law 28952
subst 28946 28942 28935 28951 28953
+ 28900 1
+ 127 28947
= 28955 28956
spec 8509 2464 8510
spec 28957 5 28958
subst 28934 28943 28936 28954 28959
subst 28934 28936 28880 28941 28960
refl 28929
law 28962
subst 28933 28928 28880 28961 28963
+ 28901 1
+ 28899 28955
= 28965 28966
* 282 282
* 142 28968
* 17 28969
+ 28970 5
+ 28971 1
+ 28970 8
= 28972 28973
all 28974
spec 23 28878 4363
spec 28975 28879 28976
spec 28967 5 28977
subst 28927 28929 28881 28964 28978
refl 28922
law 28980
subst 28926 28921 28881 28979 28981
+ 28902 1
+ 14506 28965
= 28983 28984
* 17 15256
+ 28986 5
+ 28987 1
+ 28986 8
= 28988 28989
all 28990
spec 23 14504 4363
spec 28991 28891 28992
spec 28985 5 28993
subst 28920 28922 28882 28982 28994
refl 28915
law 28996
subst 28919 28914 28882 28995 28997
+ 28903 1
+ 28896 28983
= 28999 29000
* 17 884
+ 29002 5
+ 29003 1
+ 29002 8
= 29004 29005
all 29006
spec 23 10105 4363
spec 29007 28892 29008
spec 29001 5 29009
subst 28913 28915 28883 28998 29010
refl 28908
law 29012
subst 28912 28907 28883 29011 29013
+ 28904 1
+ 10094 28999
= 29015 29016
+ 28942 1
+ 2464 8
= 29018 29019
all 29020
spec 23 64 4363
spec 29021 28893 29022
spec 29017 5 29023
subst 28906 28908 28884 29014 29024
= 28888 42
= 28887 1
+ 14504 17
+ 64 29028
* 29029 7700
+ 14506 127
+ 10094 29031
* 29032 7662
= 29033 1
+ 64 10105
+ 29035 28892
+ 10094 28896
+ 29037 1
+ 10094 28918
= 29038 29039
spec 29021 10105 29022
spec 29040 28892 29041
* 64 7700
* 29028 7700
+ 29043 29044
* 10094 7662
* 29031 7662
+ 29046 29047
= 29048 1
+ 29035 29044
+ 29037 29047
= 29051 29038
= 29047 1
+ 14504 28878
+ 29054 28879
+ 14506 28899
+ 29056 1
+ 14506 28932
= 29057 29058
spec 28991 28878 28992
spec 29059 28879 29060
* 14504 7700
* 17 7700
+ 29062 29063
* 14506 7662
* 127 7662
+ 29065 29066
= 29067 1
+ 29054 29063
+ 29056 29066
= 29070 29057
= 29066 1
+ 8314 2464
+ 8316 9001
= 29074 28948
refl 29073
law 29076
subst 29075 8314 17 8320 29077
spec 8326 127 8332
subst 29072 29073 28879 29078 29079
refl 29069
law 29081
subst 29071 29063 28879 29080 29082
+ 1 29066
= 29067 29084
= 29065 1
* 14504 51
* 14504 127
+ 29087 29088
* 14506 51
* 14506 142
+ 29090 29091
= 29092 1
+ 14504 29088
+ 14506 29091
= 29095 28925
= 29091 1
* 2464 127
* 1 29098
* 9001 142
* 5 29100
= 29101 59
spec 15504 127 15505
refl 29099
law 29104
subst 29102 29098 28877 29103 29105
* 14506 1
* 5 15502
= 29107 29108
spec 85 2464 10111
spec 29109 127 29110
subst 29097 29099 28878 29106 29111
refl 29094
law 29113
subst 29096 29088 28878 29112 29114
+ 1 29091
= 29092 29116
spec 53 14504 4363
refl 29089
law 29119
subst 29117 29087 14504 29118 29120
subst 29093 29094 29054 29115 29121
* 14506 319
+ 29090 29107
= 29123 29124
* 28986 8
* 28986 5
* 28986 1
+ 29127 29128
= 29126 29129
all 29130
spec 74 14504 4363
spec 29131 51 29132
spec 29125 127 29133
subst 29086 29089 29054 29122 29134
refl 29064
law 29136
subst 29085 29062 29054 29135 29137
subst 29068 29069 29055 29083 29138
* 29031 1
+ 29107 341
= 29140 29141
* 28987 1
+ 29128 59
= 29143 29144
all 29145
spec 80 14504 4363
spec 29146 17 29147
spec 29142 7700 29148
subst 29053 29064 29055 29139 29149
subst 29053 29055 28892 29061 29150
refl 29050
law 29152
subst 29052 29044 28892 29151 29153
+ 1 29047
= 29048 29155
= 29046 1
* 64 51
+ 29158 9954
* 10094 51
+ 29160 10095
= 29161 1
+ 64 9954
+ 10094 10095
= 29164 28911
refl 29163
law 29166
subst 29165 9954 10105 10113 29167
+ 1 10095
= 29161 29169
spec 53 64 4363
refl 29159
law 29172
subst 29170 29158 64 29171 29173
subst 29162 29163 29035 29168 29174
* 10094 319
+ 29160 10108
= 29176 29177
* 2464 8
* 2464 5
+ 29180 15470
= 29179 29181
all 29182
spec 74 64 4363
spec 29183 51 29184
spec 29178 127 29185
subst 29157 29159 29035 29175 29186
refl 29045
law 29188
subst 29156 29043 29035 29187 29189
subst 29049 29050 29036 29154 29190
* 29032 1
+ 10108 29140
= 29192 29193
* 28942 1
+ 15470 59
= 29195 29196
all 29197
spec 80 64 4363
spec 29198 29028 29199
spec 29194 7700 29200
subst 29034 29045 29036 29191 29201
subst 29034 29036 28894 29042 29202
* 29029 386
* 29032 648
= 29205 29192
refl 29204
law 29207
subst 29206 386 7700 20044 29208
* 1 648
= 28887 29210
= 28886 1
+ 64 14504
+ 29213 17
+ 10094 14506
+ 29215 1
+ 10094 28925
= 29216 29217
spec 29021 14504 29022
spec 29218 17 29219
= 28886 3397
= 28885 1
* 1 28935
* 5 25
+ 10094 59
= 29224 29225
spec 73 5 28370
spec 29226 2464 29227
= 28885 59
= 2337 1
= 2337 42
refl 532
law 29232
subst 29231 436 2464 10598 29233
subst 29230 28942 28935 28951 29234
refl 535
law 29236
subst 29229 532 28935 29235 29237
subst 29222 29223 29213 29228 29238
refl 536
law 29240
subst 29221 535 29213 29239 29241
subst 29212 29214 29029 29220 29242
refl 537
law 29244
subst 29211 536 29029 29243 29245
subst 29027 29204 29030 29209 29246
subst 29027 29030 28894 29203 29247
refl 538
law 29249
subst 29026 537 28894 29248 29250
subst 28890 28895 28884 29025 29251
subst 28889 538 28884 29252 29250
+ 28878 28935
+ 14504 29254
+ 10105 29255
+ 64 29256
+ 17 29257
+ 17 9001
+ 28899 29259
+ 14506 29260
+ 28896 29261
+ 10094 29262
+ 127 29263
= 29264 1
+ 17 29256
+ 64 29266
+ 127 29262
+ 10094 29268
= 29269 28911
= 29268 1
+ 17 29255
+ 10105 29272
+ 127 29261
+ 28896 29274
= 29275 28918
= 29274 1
+ 17 29254
+ 14504 29278
+ 127 29260
+ 14506 29280
= 29281 28925
= 29280 1
+ 28878 28936
+ 127 29259
+ 28899 29285
= 29286 28932
refl 29284
law 29288
subst 29287 28936 28880 28941 29289
+ 127 28932
+ 28899 128
= 29291 29292
spec 8458 28878 8459
spec 29293 28935 29294
subst 29283 29284 28881 29290 29295
refl 29279
law 29297
subst 29282 29278 28881 29296 29298
+ 127 28925
+ 14506 128
= 29300 29301
spec 8458 14504 8459
spec 29302 29254 29303
subst 29277 29279 28882 29299 29304
refl 29273
law 29306
subst 29276 29272 28882 29305 29307
+ 127 28918
+ 28896 128
= 29309 29310
spec 8458 10105 8459
spec 29311 29255 29312
subst 29271 29273 28883 29308 29313
refl 29267
law 29315
subst 29270 29266 28883 29314 29316
+ 127 28911
+ 10094 128
= 29318 29319
spec 8458 64 8459
spec 29320 29256 29321
subst 29265 29267 28884 29317 29322
= 28874 128
= 28873 1
+ 1 1058
+ 51 29326
* 29327 28935
+ 5 10098
+ 51 29329
* 29330 29259
= 29331 1
+ 10105 29054
+ 64 29333
+ 28935 29334
+ 28896 29056
+ 10094 29336
+ 29259 29337
= 29338 1
+ 28878 2464
+ 14504 29340
+ 10105 29341
+ 64 29342
+ 5 29343
+ 28899 9001
+ 14506 29345
+ 28896 29346
+ 10094 29347
+ 17 29348
= 29349 1
+ 5 29342
+ 64 29351
+ 17 29347
+ 10094 29353
= 29354 28911
= 29353 1
+ 5 29341
+ 10105 29357
+ 17 29346
+ 28896 29359
= 29360 28918
= 29359 1
+ 5 29340
+ 14504 29363
+ 17 29345
+ 14506 29365
= 29366 28925
+ 17 28932
+ 28899 25
= 29368 29369
spec 5994 28878 5995
spec 29370 2464 29371
refl 29364
law 29373
subst 29367 29363 29254 29372 29374
+ 17 28925
+ 14506 25
= 29376 29377
spec 5994 14504 5995
spec 29378 29340 29379
subst 29362 29364 29255 29375 29380
refl 29358
law 29382
subst 29361 29357 29255 29381 29383
+ 17 28918
+ 28896 25
= 29385 29386
spec 5994 10105 5995
spec 29387 29341 29388
subst 29356 29358 29256 29384 29389
refl 29352
law 29391
subst 29355 29351 29256 29390 29392
+ 17 28911
+ 10094 25
= 29394 29395
spec 5994 64 5995
spec 29396 29342 29397
subst 29350 29352 29257 29393 29398
+ 2464 29334
+ 5 29400
+ 9001 29337
+ 17 29402
= 29403 25
= 29402 1
+ 2464 29333
+ 64 29406
+ 9001 29336
+ 10094 29408
= 29409 28911
= 29408 1
+ 2464 29054
+ 10105 29412
+ 9001 29056
+ 28896 29414
= 29415 28918
= 29414 1
+ 2464 28878
+ 14504 29418
+ 9001 28899
+ 14506 29420
= 29421 28925
spec 28949 28878 28950
refl 29419
law 29424
subst 29422 29418 29340 29423 29425
+ 9001 28925
+ 14506 28947
= 29427 29428
+ 15256 8
+ 15256 1
+ 5 29431
= 29430 29432
all 29433
spec 34 2464 4363
spec 29434 14504 29435
spec 29429 28878 29436
subst 29417 29419 29341 29426 29437
refl 29413
law 29439
subst 29416 29412 29341 29438 29440
+ 9001 28918
+ 28896 28947
= 29442 29443
spec 29434 10105 29435
spec 29444 29054 29445
subst 29411 29413 29342 29441 29446
refl 29407
law 29448
subst 29410 29406 29342 29447 29449
+ 9001 28911
+ 10094 28947
= 29451 29452
spec 29434 64 29435
spec 29453 29333 29454
subst 29405 29407 29343 29450 29455
refl 29401
law 29457
subst 29404 29400 29343 29456 29458
+ 29259 1
+ 17 28947
= 29460 29461
spec 6069 2464 6070
spec 29462 29334 29463
subst 29339 29401 29344 29459 29464
subst 29339 29344 29257 29399 29465
* 51 28935
* 29326 28935
+ 29467 29468
* 51 29259
* 29329 29259
+ 29470 29471
= 29472 1
+ 28935 29468
+ 29259 29471
= 29475 29460
= 29471 1
+ 10105 28878
+ 29213 29478
+ 28896 28899
+ 29215 29480
= 29481 1
+ 14504 29478
+ 64 29483
+ 14506 29480
+ 10094 29485
= 29486 28911
+ 14506 28918
+ 28896 28925
= 29488 29489
+ 28986 1
+ 5 29491
= 28989 29492
all 29493
spec 34 14504 4363
spec 29494 10105 29495
spec 29490 28878 29496
refl 29484
law 29498
subst 29487 29483 29333 29497 29499
spec 29218 29478 29219
subst 29482 29484 29334 29500 29501
* 1058 28935
+ 29223 29503
* 5 29259
* 10098 29259
+ 29505 29506
= 29507 1
+ 29213 29503
+ 29215 29506
= 29510 29216
= 29506 1
* 1058 5
* 1058 2464
+ 29513 29514
* 10098 17
* 10098 9001
+ 29516 29517
= 29518 1
+ 10105 29514
+ 28896 29517
= 29521 28918
= 29517 1
* 127 2464
* 1 29524
* 142 9001
* 5 29526
= 29527 59
= 29526 1
* 436 127
* 2336 142
= 29531 3261
refl 29530
law 29533
subst 29532 436 2464 10598 29534
= 1 29531
* 142 341
= 15451 29537
spec 14554 17 14555
spec 29538 127 29539
subst 29536 29530 29524 29540 29534
subst 29529 29530 29098 29535 29541
subst 29529 29098 28877 29103 29542
refl 29525
law 29544
subst 29528 29524 28877 29543 29545
spec 14537 2464 14538
subst 29523 29525 28878 29546 29547
refl 29520
law 29549
subst 29522 29514 28878 29548 29550
+ 1 29517
= 29518 29552
= 29516 1
* 5 161
= 29555 59
refl 13552
law 29557
subst 29556 163 10104 19868 29558
spec 14537 5 14538
subst 29554 13552 10105 29559 29560
refl 29515
law 29562
subst 29553 29513 10105 29561 29563
subst 29519 29520 29478 29551 29564
* 10098 25
+ 29516 14535
= 29566 29567
* 2454 8
* 2454 5
* 2454 1
+ 29570 29571
= 29569 29572
all 29573
spec 74 1058 4363
spec 29574 5 29575
spec 29568 2464 29576
subst 29512 29515 29478 29565 29577
refl 29509
law 29579
subst 29511 29503 29478 29578 29580
+ 1 29506
= 29507 29582
refl 29504
law 29584
subst 29583 29223 29213 29228 29585
subst 29508 29509 29479 29581 29586
* 29329 1
+ 59 14535
= 29588 29589
spec 79 1058 28396
spec 29590 28935 29591
subst 29477 29504 29479 29587 29592
subst 29477 29479 29334 29502 29593
refl 29474
law 29595
subst 29476 29468 29334 29594 29596
+ 1 29471
= 29472 29598
= 29470 1
* 51 2464
+ 248 29601
* 51 9001
+ 12107 29603
= 29604 1
+ 5 29601
+ 17 29603
= 29607 25
spec 56 2464 4363
refl 29606
law 29610
subst 29608 29601 2464 29609 29611
+ 1 29603
= 29604 29613
refl 29602
law 29615
subst 29614 248 5 20019 29616
subst 29605 29606 28935 29612 29617
* 51 25
+ 12107 55
= 29619 29620
spec 8367 5 8368
spec 29621 2464 29622
subst 29600 29602 28935 29618 29623
refl 29469
law 29625
subst 29599 29467 28935 29624 29626
subst 29473 29474 29335 29597 29627
* 29330 1
+ 55 29588
= 29629 29630
spec 8382 29326 8383
spec 29631 28935 29632
subst 29332 29469 29335 29628 29633
subst 29332 29335 29257 29466 29634
* 29327 532
* 29330 2337
= 29637 29629
refl 29636
law 29639
subst 29638 532 28935 29235 29640
* 1 2337
= 28873 29642
= 753 1
+ 29326 51
+ 29329 51
= 29646 1
+ 51 1058
+ 1 29648
spec 5979 1058 5981
+ 1058 51
+ 1 29651
+ 10098 51
+ 5 29653
= 29654 8
+ 10098 1
+ 1 10098
= 29656 29657
spec 15 1058 4363
spec 29658 51 29659
refl 29652
law 29661
subst 29655 29651 29648 29660 29662
+ 29329 1
+ 5 29656
= 29664 29665
spec 22 1058 6003
spec 29666 51 29667
subst 29647 29652 29649 29663 29668
subst 29647 29649 29327 29650 29669
s 29326
= 1 29646
+ 29326 0
s 29673
+ 29329 0
s 29675
= 29676 208
add0 29326
law 29678
refl 29674
law 29680
subst 29677 29673 29326 29679 29681
addS 29326 0
law 29683
subst 29647 29674 29671 29682 29684
refl 29645
law 29686
subst 29672 29645 29671 29685 29687
= 753 208
= 655 1
* 7662 5
= 29691 1
+ 248 2242
= 29693 1
+ 1 341
+ 5 2242
= 29696 8
refl 29695
law 29698
subst 29697 341 1058 14543 29699
+ 1 2242
= 29693 29701
refl 8377
law 29703
subst 29702 55 1 9000 29704
subst 29694 29695 29326 29700 29705
spec 20026 1 20027
subst 29692 8377 29326 29706 29707
= 655 64
refl 391
law 29710
subst 29709 386 7700 20044 29711
subst 29690 8376 29326 29708 29712
refl 531
law 29714
subst 29689 391 29326 29713 29715
subst 29644 29671 29645 29688 29716
subst 29644 29645 29327 29670 29717
refl 533
law 29719
subst 29643 531 29327 29718 29720
subst 29325 29636 29328 29641 29721
subst 29325 29328 29257 29635 29722
refl 534
law 29724
subst 29324 533 29257 29723 29725
subst 28875 29258 28884 29323 29726
subst 28875 28884 538 29253 29727
gen 29728
gen 29729
gen 29730
gen 29731
mp 543 28872 29732
intro 29733
imp 510 27718
all 29735
imp 29736 89
all 29737
imp 29738 89
imp 219 29739
all 29740
spec 29740 1 4363
mp 107 29742 19320
intro 29743
imp 390 27718
all 29745
imp 29746 89
all 29747
imp 29748 89
imp 466 29749
imp 29740 29750
all 29751
imp 19036 521
all 29753
imp 29754 89
all 29755
imp 29756 89
imp 112 29757
ind 29740
s 16530
* 29760 1
* 268 0
s 29762
= 29761 29763
imp 29764 89
all 29765
imp 29766 89
imp 19036 29767
all 29768
spec 29755 0 4363
mp 29769 29770 19050
intro 29771
intro 29772
mp 29758 29759 29773
spec 26948 5 26949
mp 117 29775 26951
mp 466 29776 4363
mp 219 4363 29777
* 26442 17
s 29779
= 27728 29780
imp 29781 89
all 29782
imp 29783 89
imp 15651 29784
all 29785
imp 29786 89
all 29787
imp 29788 89
* 471 5
= 29790 27909
imp 29791 89
all 29792
imp 29793 89
imp 29794 89
all 29795
* 601 5
= 29797 27920
imp 29798 89
all 29799
imp 29800 89
imp 29801 89
all 29802
imp 29803 89
imp 2304 29804
imp 27861 29805
imp 26440 29806
imp 6743 29807
imp 16521 2826
imp 332 29809
all 29810
* 772 5
s 27945
= 29812 29813
imp 29814 89
all 29815
imp 29816 89
imp 29817 89
all 29818
imp 29819 89
imp 466 29820
imp 15638 29821
imp 29811 29822
imp 9863 29823
all 29824
imp 451 2546
imp 332 29826
all 29827
* 805 5
* 25783 1
s 29830
= 29829 29831
imp 29832 89
all 29833
imp 29834 89
imp 29835 89
all 29836
imp 29837 89
imp 466 29838
imp 462 29839
imp 29828 29840
imp 9889 29841
all 29842
all 29843
spec 487 127 4363
spec 29844 17 29845
spec 29825 17 29846
spec 29808 5 29847
mp 447 29848 4363
mp 458 29849 4363
spec 107 17 4363
mp 15536 29850 29851
mp 827 29852 4363
* 28050 17
s 29854
= 28078 29855
imp 29856 89
all 29857
imp 29858 89
imp 18651 29859
all 29860
imp 29861 89
all 29862
imp 29863 89
= 7 876
imp 29865 89
all 29866
imp 29867 89
* 26699 1
* 26730 17
s 29870
= 29869 29871
imp 29872 89
all 29873
imp 29874 89
imp 29868 29875
all 29876
imp 29877 89
all 29878
imp 29879 89
* 142 29855
+ 29881 17
* 28050 29882
s 29883
= 28078 29884
imp 29885 89
all 29886
imp 29887 89
imp 18651 29888
all 29889
* 17 27909
+ 29891 1
spec 29878 29892 4363
* 805 1
= 29894 5
imp 29895 89
all 29896
imp 29897 89
s 28152
* 27777 29899
* 127 29899
+ 29901 5
* 26442 29902
s 29903
= 1 29884
* 28050 1
s 29906
* 142 29907
+ 29908 1
* 28050 29909
s 29910
* 28052 29907
= 29911 29912
* 26730 1
s 29914
* 5 29915
+ 29916 1
* 26730 29917
s 29918
* 26730 5
s 29920
* 29921 29915
= 29919 29922
all 29923
spec 498 26442 4363
spec 29924 127 29925
spec 29913 5 29926
refl 29904
law 29928
subst 29905 29904 29900 29927 29929
imp 1838 89
* 28052 29855
= 28078 29932
imp 29933 89
all 29934
imp 29935 89
* 26730 282
s 29937
= 29894 29938
imp 29939 89
all 29940
imp 29941 89
* 29938 5
= 29894 29943
imp 29944 89
all 29945
imp 29946 89
imp 29942 29947
= 28002 17
imp 29949 89
all 29950
imp 29951 89
= 28002 69
imp 29953 89
all 29954
imp 29955 89
imp 29952 29956
all 29957
* 208 599
s 29959
spec 352 29960 4363
spec 29958 27777 29961
spec 29948 29899 29962
= 29869 29938
imp 29964 89
all 29965
imp 29966 89
imp 16088 29967
spec 29968 1 4363
spec 224 142 27672
spec 354 142 15652
mp 18651 29971 4363
mp 22520 29970 29972
mp 29931 29973 4363
mp 2345 29969 29974
mp 28082 29963 29975
mp 29936 4363 29976
intro 29977
* 26730 127
s 29979
* 29938 29980
= 29869 29981
imp 29982 89
all 29983
imp 29984 89
subst 3608 1 142 4363 7649
* 876 777
s 29987
* 29988 1
= 29989 5
imp 29990 89
all 29991
imp 29992 89
* 29899 27777
= 1 29932
* 28052 1
* 1 28052
= 29996 29997
spec 66 27777 4363
spec 29998 29899 29999
refl 29900
law 30001
subst 29995 29900 29994 30000 30002
* 25753 1
= 30004 29855
imp 30005 89
all 30006
imp 30007 89
= 29989 29980
imp 30009 89
all 30010
imp 30011 89
* 29980 5
= 29989 30013
imp 30014 89
all 30015
imp 30016 89
imp 30012 30017
* 1296 810
s 30019
* 30020 1
= 30021 17
imp 30022 89
all 30023
imp 30024 89
= 30021 69
imp 30026 89
all 30027
imp 30028 89
imp 30025 30029
all 30030
spec 352 25724 4363
spec 30031 29899 30032
spec 30018 27777 30033
* 25724 17
= 30035 29899
spec 30006 17 4363
mp 30036 30037 4363
intro 30038
mp 30008 30034 30039
subst 29993 29994 29900 30003 30040
subst 29985 142 1 29986 30041
mp 29936 4363 30042
intro 30043
mp 29931 29978 30044
intro 30045
dne 30046
subst 29898 29900 29904 29930 30047
intro 30048
gen 30049
mp 29890 29893 30050
intro 30051
mp 29880 4363 30052
intro 30053
gen 30054
mp 29793 4363 30055
intro 30056
dne 30057
mp 29864 4363 30058
intro 30059
gen 30060
mp 29796 29853 30061
intro 30062
dne 30063
mp 29789 4363 30064
intro 30065
gen 30066
mp 29738 29778 30067
intro 30068
dne 30069
intro 30070
intro 30071
gen 30072
mp 29752 29774 30073
mp 29741 29744 30074
intro 30075
intro 30076
gen 30077
gen 30078
mp 530 29734 30079
intro 30080
* 17 19824
+ 30082 5
* 127 30083
s 30084
= 30085 1
* 17 17
* 5 30087
* 1 30088
+ 1379 10094
+ 30089 30090
+ 51 30091
s 436
* 30093 19824
= 1 30094
= 30094 1
+ 51 10094
+ 51 1379
* 30097 30098
+ 51 2464
* 30100 19858
= 30101 1
+ 30089 10094
+ 30098 30103
* 5 28877
+ 30105 2464
+ 19858 30106
= 30107 1
+ 1379 30103
+ 51 30109
+ 10104 30106
+ 51 30111
= 30112 319
+ 30105 1
+ 10104 30114
+ 10104 1
+ 30105 30116
= 30115 30117
+ 2459 8
+ 5 19862
= 30119 30120
all 30121
spec 34 1379 4363
spec 30122 30089 30123
spec 30118 10094 30124
refl 30110
law 30126
subst 30113 30109 30091 30125 30127
+ 19858 1
+ 51 30116
= 30129 30130
spec 8298 1379 8299
spec 30131 30103 30132
subst 30108 30110 30092 30128 30133
* 51 30098
* 10094 30098
+ 30135 30136
* 51 19858
* 2464 19858
+ 30138 30139
= 30140 1
+ 30098 30136
+ 19858 30139
= 30143 30129
= 30139 1
+ 10094 30089
+ 2464 1
+ 1 2464
= 30147 30148
spec 15 10094 4363
spec 30149 30089 30150
* 10094 1379
+ 29160 30152
* 2464 51
* 2464 10104
+ 30154 30155
= 30156 1
+ 10094 30152
+ 2464 30155
= 30159 30147
= 30155 1
* 1 30087
* 5 30162
* 5 28876
* 17 30164
= 30165 1
* 64 30087
spec 10110 30087 10112
* 59 30087
* 69 28876
* 1 28876
= 30170 30171
refl 30169
law 30173
subst 30172 59 64 10119 30174
= 1 30170
spec 84 30087 10129
subst 30176 30169 30163 30177 30174
subst 30166 30169 30167 30175 30178
subst 30166 30167 30089 30168 30179
* 17 1379
* 5 30181
* 127 10104
* 17 30183
= 30184 70
= 30183 1
* 1379 17
spec 15479 17 15480
* 70 17
* 163 127
= 30190 1058
refl 30189
law 30192
subst 30191 70 1379 15113 30193
= 1 30190
spec 10126 17 15491
subst 30195 30189 30181 30196 30193
subst 30186 30189 30187 30194 30197
subst 30186 30187 30162 30188 30198
refl 30182
law 30200
subst 30185 30181 30162 30199 30201
spec 17427 1379 17428
subst 30161 30182 30163 30202 30203
subst 30161 30163 30089 30180 30204
refl 30158
law 30206
subst 30160 30152 30089 30205 30207
+ 1 30155
= 30156 30209
spec 53 10094 4363
refl 30153
law 30212
subst 30210 29160 10094 30211 30213
subst 30157 30158 30146 30208 30214
* 2464 319
+ 30154 15470
= 30216 30217
* 9001 8
+ 15471 15502
= 30219 30220
all 30221
spec 74 10094 4363
spec 30222 51 30223
spec 30218 1379 30224
subst 30145 30153 30146 30215 30225
subst 30145 30146 30103 30151 30226
refl 30142
law 30228
subst 30144 30136 30103 30227 30229
+ 1 30139
= 30140 30231
= 30138 1
* 51 1379
+ 8341 30234
* 51 10104
+ 8341 30236
= 30237 1
+ 51 30234
+ 51 30236
= 30240 319
spec 56 1379 4363
refl 30239
law 30243
subst 30241 30234 1379 30242 30244
+ 1 30236
= 30237 30246
refl 30235
law 30248
subst 30247 8341 51 8356 30249
subst 30238 30239 30098 30245 30250
spec 8363 1379 8369
subst 30233 30235 30098 30251 30252
refl 30137
law 30254
subst 30232 30135 30098 30253 30255
subst 30141 30142 30104 30230 30256
* 30100 1
+ 55 15470
= 30258 30259
spec 8382 10094 8383
spec 30260 30098 30261
subst 30102 30137 30104 30257 30262
subst 30102 30104 30092 30134 30263
* 30097 489
* 30100 19824
= 30266 30258
= 19824 1
+ 1379 51
+ 1 10104
= 30116 30270
spec 15 1379 4363
spec 30271 51 30272
s 1379
= 1 19861
= 19861 1
+ 1379 0
s 30277
= 19879 208
add0 1379
law 30280
refl 30278
law 30282
subst 30279 30277 1379 30281 30283
addS 1379 0
law 30285
subst 30276 30278 30274 30284 30286
refl 30269
law 30288
subst 30275 30269 30274 30287 30289
= 19824 208
refl 489
law 30292
subst 30291 70 1379 15113 30293
subst 30268 30274 30269 30290 30294
subst 30268 30269 30098 30273 30295
refl 30265
law 30297
subst 30267 489 30098 30296 30298
* 1 19824
= 30094 30300
= 30093 1
+ 10094 51
spec 30149 51 30150
s 10094
+ 2464 51
= 1 30306
= 30306 1
+ 10094 0
s 30309
s 10602
= 30311 208
add0 10094
law 30313
refl 30310
law 30315
subst 30312 30309 10094 30314 30316
addS 10094 0
law 30318
subst 30308 30310 30305 30317 30319
refl 30303
law 30321
subst 30307 30303 30305 30320 30322
= 30093 208
refl 494
law 30325
subst 30324 69 10094 15003 30326
subst 30302 30305 30303 30323 30327
subst 30302 30303 30097 30304 30328
refl 495
law 30330
subst 30301 494 30097 30329 30331
subst 30096 30265 30099 30299 30332
subst 30096 30099 30092 30264 30333
subst 30095 495 30092 30334 30331
+ 30091 51
+ 10104 2464
+ 30105 30337
+ 30338 51
= 30339 1
+ 51 30090
+ 30089 30341
+ 30105 319
+ 51 30114
= 30343 30344
* 17 28898
+ 30346 8
+ 30346 1
+ 5 30348
= 30347 30349
all 30350
spec 34 30089 4363
spec 30351 51 30352
spec 30345 30090 30353
+ 30090 51
+ 30089 30355
+ 30337 51
+ 30105 30357
= 30358 30114
= 30357 1
+ 1379 30097
+ 10104 319
= 30362 30130
spec 30122 51 30123
spec 30363 10094 30364
+ 1379 30303
+ 10104 30306
= 30367 30116
refl 30366
law 30369
subst 30368 30303 30097 30304 30370
+ 30337 1
+ 10104 30147
= 30372 30373
+ 2459 5
+ 30375 1
= 30376 30119
all 30377
spec 23 1379 4363
spec 30378 10094 30379
spec 30374 51 30380
subst 30360 30366 30361 30371 30381
subst 30360 30361 30341 30365 30382
refl 30356
law 30384
subst 30359 30355 30341 30383 30385
+ 30338 1
+ 30105 30372
= 30387 30388
+ 30346 5
+ 30390 1
= 30391 30347
all 30392
spec 23 30089 4363
spec 30393 30090 30394
spec 30389 51 30395
subst 30340 30356 30342 30386 30396
subst 30340 30342 30092 30354 30397
s 30091
= 1 30339
+ 30091 0
s 30401
+ 30338 0
s 30403
= 30404 208
add0 30091
law 30406
refl 30402
law 30408
subst 30405 30401 30091 30407 30409
addS 30091 0
law 30411
subst 30340 30402 30399 30410 30412
refl 30336
law 30414
subst 30400 30336 30399 30413 30415
= 30085 208
= 30084 1
* 1 10094
+ 30419 5
+ 1 30420
* 17 30421
+ 14501 17
+ 5 30423
* 127 30424
= 30425 1
* 17 30420
+ 70 30427
* 127 30423
+ 163 30429
= 30430 1
+ 1379 30427
+ 10104 30429
= 30433 30116
= 30429 1
* 17 30419
+ 30436 69
* 127 14501
+ 30438 436
= 30439 1
+ 30089 69
+ 30105 436
= 30442 30114
refl 30441
law 30444
subst 30443 69 10094 15003 30445
+ 1 436
= 30439 30447
= 30438 1
* 17 10094
* 1 30450
* 5 29524
= 30452 59
= 29524 1
* 10094 17
spec 17427 17 17428
* 69 17
= 29530 1058
refl 30457
law 30459
subst 30458 69 10094 15003 30460
= 1 29530
spec 17437 17 17438
subst 30462 30457 30450 30463 30460
subst 30454 30457 30455 30461 30464
subst 30454 30455 30088 30456 30465
refl 30451
law 30467
subst 30453 30450 30088 30466 30468
* 1379 10094
spec 15479 10094 15480
* 70 10094
* 163 2464
= 30473 14504
refl 30472
law 30475
subst 30474 70 1379 15113 30476
= 1 30473
spec 10126 10094 15491
subst 30478 30472 30436 30479 30476
subst 30449 30472 30470 30477 30480
subst 30449 30470 30451 30471 30481
subst 30449 30451 30089 30469 30482
refl 30437
law 30484
subst 30448 30436 30089 30483 30485
subst 30440 30441 30103 30446 30486
+ 14501 1
* 127 30488
+ 30438 341
= 30489 30490
spec 8330 30419 8331
spec 30491 5 30492
subst 30435 30437 30103 30487 30493
refl 30432
law 30495
subst 30434 30427 30103 30494 30496
+ 1 30429
= 30430 30498
refl 30428
law 30500
subst 30499 70 1379 15113 30501
subst 30431 30432 30109 30497 30502
spec 8330 1 8331
spec 28333 30420 30504
subst 30426 30428 30109 30503 30505
subst 30426 30109 30091 30125 30506
= 30084 341
= 30083 1
+ 30420 1
+ 30423 5
= 30511 1
+ 30419 13
+ 14501 8
+ 5 30488
= 30514 30515
* 17 9001
+ 30517 8
+ 30517 1
+ 5 30519
= 30518 30520
all 30521
spec 34 30419 4363
spec 30522 1 30523
spec 30516 5 30524
+ 30419 8
+ 14501 18
= 30527 30488
refl 30526
law 30529
subst 30528 8 13 6042 30530
+ 30423 1
+ 14501 25
= 30532 30533
+ 30517 5
+ 30535 1
= 30536 30518
all 30537
spec 23 30419 4363
spec 30538 5 30539
spec 30534 1 30540
subst 30512 30526 30513 30531 30541
subst 30512 30513 30421 30525 30542
= 30083 13
= 30082 1
* 5 30098
* 17 19858
= 30547 1
+ 5 30419
spec 6040 30419 6041
* 5 1379
+ 28318 30551
* 17 10104
+ 8314 30553
= 30554 1
+ 5 30551
+ 17 30553
= 30557 25
= 30553 1
* 64 17
spec 10110 17 10112
* 59 17
* 69 127
= 30563 1058
refl 30562
law 30565
subst 30564 59 64 10119 30566
= 1 30563
spec 84 17 10129
subst 30568 30562 30551 30569 30566
subst 30559 30562 30560 30567 30570
subst 30559 30560 30419 30561 30571
refl 30556
law 30573
subst 30558 30551 30419 30572 30574
+ 1 30553
= 30554 30576
refl 30552
law 30578
subst 30577 28318 5 24274 30579
subst 30555 30556 30549 30575 30580
spec 28349 1379 28350
subst 30548 30552 30549 30581 30582
subst 30548 30549 30420 30550 30583
= 30082 70
refl 490
law 30586
subst 30585 489 30098 30296 30587
subst 30545 30546 30420 30584 30588
refl 491
law 30590
subst 30544 490 30420 30589 30591
subst 30509 30510 30421 30543 30592
refl 492
law 30594
subst 30508 491 30421 30593 30595
subst 30418 30422 30091 30507 30596
refl 493
law 30598
subst 30417 492 30091 30597 30599
subst 30086 30399 30336 30416 30600
subst 30086 30336 30092 30398 30601
subst 30086 30092 495 30335 30602
gen 30603
gen 30604
gen 30605
mp 499 30081 30606
intro 30607
* 20521 5
* 25724 1
s 30610
= 30609 30611
imp 30612 89
all 30613
imp 30614 89
imp 30615 89
all 30616
imp 30617 89
= 58 282
imp 30619 89
all 30620
spec 26439 208 4363
spec 323 1 4363
mp 323 30622 30623
= 128 142
imp 30625 89
all 30626
imp 30627 89
spec 11711 127 11724
+ 208 5
= 30630 17
spec 508 5 4363
+ 6 17
= 30633 1
+ 51 13
+ 183 5
= 1 30636
= 30636 1
+ 8250 5
= 30639 1
+ 51 18
= 30641 319
refl 5978
law 30643
subst 30642 8 13 6042 30644
+ 8250 1
= 30646 5989
spec 8298 5 8299
spec 30647 1 30648
subst 30640 5978 30635 30645 30649
= 30636 13
= 183 1
spec 6040 51 6041
= 1 8416
= 8416 1
= 8423 208
refl 19217
law 30657
subst 30656 4647 5 17219 30658
addS 5 0
law 30660
subst 30655 19217 6 30659 30661
refl 19213
law 30663
subst 30654 19213 6 30662 30664
subst 30652 19213 8295 30653 30665
refl 7
law 30667
subst 30651 6 8295 30666 30668
subst 30638 8296 30635 30650 30669
subst 30637 7 30635 30670 30668
+ 319 5
spec 8298 1 8299
spec 8297 5 30673
= 30633 42
refl 30630
law 30676
subst 30675 208 319 19235 30677
subst 30634 30672 30635 30674 30678
subst 30634 30635 7 30671 30679
subst 30634 7 17 4363 30680
mp 30631 30632 30681
intro 30682
mp 510 30629 30683
mp 30628 30684 4363
mp 2304 30624 30685
* 26581 5
s 30004
= 30687 30688
imp 30689 89
all 30690
imp 30691 89
imp 30692 89
all 30693
imp 30694 89
* 20521 1
* 20520 20520
* 20520 30697
s 30698
= 30696 30699
imp 30700 89
all 30701
= 319 20520
imp 30703 89
all 30704
imp 30705 89
spec 434 467 4363
spec 12879 282 12880
mp 12869 30708 12882
mp 9863 30709 4363
mp 30706 30707 30710
* 650 777
s 30712
* 30713 5
s 29989
= 30714 30715
imp 30716 89
all 30717
imp 30718 89
imp 30719 89
all 30720
imp 30721 89
* 648 26580
* 19784 30723
+ 30724 5
* 26581 30725
= 30726 30688
imp 30727 89
all 30728
imp 30729 89
* 386 20520
* 16554 30731
+ 30732 1
spec 30720 30733 4363
* 20521 30733
* 25724 30732
s 30736
= 30735 30737
spec 30728 30732 4363
= 30726 1
* 20521 30732
+ 30741 30696
* 26581 30724
+ 30743 30687
= 30744 1
+ 30741 30699
* 26580 26580
* 26580 30747
s 30748
+ 30743 30749
= 30750 1
* 600 30732
s 30752
+ 30741 30753
* 8238 30724
s 30755
+ 30743 30756
= 30757 1
+ 20521 600
* 30759 30732
s 30760
+ 26581 8238
* 30762 30724
s 30763
* 1 30724
s 30765
= 30764 30766
= 1 25753
= 25753 1
+ 386 183
* 30770 599
s 30771
+ 648 386
* 30773 606
s 30774
= 30775 1
+ 20520 600
s 30777
= 1 30762
+ 26581 1
+ 26580 1
s 30781
= 30780 30782
spec 11 20520 4363
spec 30783 600 30784
refl 30759
law 30786
subst 30779 30759 30778 30785 30787
= 30775 208
* 30773 1
+ 658 391
= 30790 30791
+ 650 5
* 30793 1
+ 21566 59
= 30794 30795
all 30796
spec 80 386 4363
spec 30797 183 30798
spec 30792 599 30799
refl 30772
law 30801
subst 30789 30771 30777 30800 30802
subst 30776 30778 30759 30788 30803
s 8233
= 25753 30805
+ 386 17
s 30807
= 1 30773
addS 386 17
law 30810
refl 30770
law 30812
subst 30809 30770 30808 30811 30813
= 650 208
+ 648 127
= 1 30816
refl 30807
law 30818
subst 30817 30807 142 4363 30819
refl 648
law 30821
subst 30815 142 30807 30820 30822
subst 11609 30808 30770 30814 30823
refl 25724
law 30825
subst 30806 648 30770 30824 30826
subst 30769 30772 30759 30804 30827
subst 30768 25724 30759 30828 30826
refl 30761
law 30830
subst 30767 30759 25724 30829 30831
+ 30741 30752
s 30833
+ 30743 30755
s 30835
= 30836 208
= 1 30763
* 30762 1
* 26581 1
* 8238 1
+ 30840 30841
= 30839 30842
+ 30713 5
* 30844 1
* 30713 1
+ 30846 59
= 30845 30847
all 30848
spec 80 20521 4363
spec 30849 600 30850
spec 30843 30732 30851
refl 30760
law 30853
subst 30838 30760 30833 30852 30854
refl 30834
law 30856
subst 30837 30833 30760 30855 30857
addS 30741 30752
law 30859
subst 30758 30834 30761 30858 30860
subst 30758 30761 30737 30832 30861
+ 30743 208
= 30750 30863
= 1 30755
= 30755 1
* 183 16554
* 599 30731
* 30867 30868
* 606 30723
* 1 30870
= 30871 30748
* 386 19784
= 1 30873
= 30873 1
* 386 1737
* 648 20266
= 30877 658
refl 30876
law 30879
subst 30878 1737 599 4363 30880
+ 14501 10104
+ 10094 30882
+ 5 30883
= 1 30877
= 30877 1
+ 5 10094
* 7700 30887
* 7662 28879
= 30889 1
+ 30887 30882
+ 28879 1
+ 17 30147
= 30892 30893
spec 6069 10094 6070
spec 30894 30882 30895
* 51 30887
* 127 30887
+ 30897 30898
* 51 28879
* 142 28879
+ 30900 30901
= 30902 1
+ 30887 30898
+ 28879 30901
= 30905 30892
= 30901 1
+ 10104 14501
spec 19864 14501 19865
* 127 10094
+ 163 30910
* 142 2464
+ 161 30912
= 30913 1
+ 10104 30910
+ 2459 30912
= 30916 19862
= 30912 1
* 5 436
* 17 2336
= 30920 70
refl 30919
law 30922
subst 30921 436 2464 10598 30923
* 10104 17
spec 14567 17 14568
* 163 17
* 161 127
= 30928 1058
refl 30927
law 30930
subst 30929 163 10104 19868 30931
= 1 30928
spec 23814 17 23815
subst 30933 30927 30910 30934 30931
subst 30918 30927 30925 30932 30935
subst 30918 30925 30919 30926 30936
subst 30918 30919 14501 30924 30937
refl 30915
law 30939
subst 30917 30910 14501 30938 30940
+ 1 30912
= 30913 30942
refl 30911
law 30944
subst 30943 163 10104 19868 30945
subst 30914 30915 30908 30941 30946
* 142 25
+ 161 1428
= 30948 30949
* 282 8
+ 2210 1283
= 30951 30952
all 30953
spec 74 127 4363
spec 30954 5 30955
spec 30950 10094 30956
subst 30907 30911 30908 30947 30957
subst 30907 30908 30882 30909 30958
refl 30904
law 30960
subst 30906 30898 30882 30959 30961
+ 1 30901
= 30902 30963
= 30900 1
* 51 10094
+ 248 30966
+ 12107 29601
= 30968 1
+ 5 30966
+ 17 29601
= 30971 25
spec 56 10094 4363
refl 30970
law 30974
subst 30972 30966 10094 30973 30975
+ 1 29601
= 30968 30977
refl 30967
law 30979
subst 30978 248 5 20019 30980
subst 30969 30970 30887 30976 30981
spec 29621 10094 29622
subst 30965 30967 30887 30982 30983
refl 30899
law 30985
subst 30964 30897 30887 30984 30986
subst 30903 30904 30891 30962 30987
spec 20026 30887 20027
subst 30890 30899 30891 30988 30989
subst 30890 30891 30884 30896 30990
* 7700 1737
* 7662 20266
= 30993 20024
= 20266 1
* 8250 5
* 7700 17
= 30997 1
+ 248 69
+ 12107 436
= 31000 1
+ 5 69
+ 17 436
= 31003 25
refl 31002
law 31005
subst 31004 69 10094 15003 31006
= 31000 30447
refl 30999
law 31009
subst 31008 248 5 20019 31010
subst 31001 31002 30887 31007 31011
spec 8378 5 8384
subst 30998 30999 30887 31012 31013
= 20266 1379
refl 1737
law 31016
subst 31015 183 8250 8438 31017
subst 30995 30996 30887 31014 31018
refl 30992
law 31020
subst 30994 1737 30887 31019 31021
* 1 20266
= 30877 31023
subst 31024 386 7700 20044 30880
subst 30886 30992 30888 31022 31025
subst 30886 30888 30884 30991 31026
subst 30885 30876 30884 31027 30880
* 8250 20002
+ 17 2459
* 7700 31030
= 31031 1
+ 10094 14501
+ 20002 31033
+ 2464 30517
+ 31030 31035
= 31036 1
+ 10104 31033
+ 5 31038
+ 2459 31035
+ 17 31040
= 31041 25
= 31040 1
+ 10094 30908
+ 2459 30517
+ 2464 31045
= 31046 30147
refl 31044
law 31048
subst 31047 30908 30882 30909 31049
+ 2459 30147
+ 2464 19862
= 31051 31052
+ 884 8
+ 884 1
+ 5 31055
= 31054 31056
all 31057
spec 34 10104 4363
spec 31058 10094 31059
spec 31053 14501 31060
subst 31043 31044 30883 31050 31061
refl 31039
law 31063
subst 31042 31038 30883 31062 31064
+ 31030 1
+ 17 19862
= 31066 31067
spec 6069 10104 6070
spec 31068 31033 31069
subst 31037 31039 30884 31065 31070
* 51 20002
* 17 20002
+ 31072 31073
* 51 31030
* 127 31030
+ 31075 31076
= 31077 1
+ 20002 31073
+ 31030 31076
= 31080 31066
= 31076 1
+ 69 30553
* 127 2459
+ 436 31084
= 31085 1
+ 10094 30553
+ 2464 31084
= 31088 30147
= 31084 1
* 10094 127
spec 17427 127 17428
* 436 142
= 31093 3261
refl 30563
law 31095
subst 31094 69 10094 15003 31096
= 1 31093
spec 17437 127 17438
subst 31098 30563 30553 31099 31096
subst 31090 30563 31091 31097 31100
subst 31090 31091 14501 31092 31101
refl 31087
law 31103
subst 31089 30553 14501 31102 31104
+ 1 31084
= 31085 31106
refl 31083
law 31108
subst 31107 69 10094 15003 31109
subst 31086 31087 31033 31105 31110
* 127 25
+ 436 341
= 31112 31113
spec 8330 5 8331
spec 31114 10104 31115
subst 31082 31083 31033 31111 31116
refl 31079
law 31118
subst 31081 31073 31033 31117 31119
+ 1 31076
= 31077 31121
= 31075 1
+ 248 30236
* 51 2459
+ 12107 31125
= 31126 1
+ 5 30236
+ 17 31125
= 31129 25
spec 56 10104 4363
refl 31128
law 31132
subst 31130 30236 10104 31131 31133
+ 1 31125
= 31126 31135
refl 31124
law 31137
subst 31136 248 5 20019 31138
subst 31127 31128 20002 31134 31139
spec 29621 10104 29622
subst 31123 31124 20002 31140 31141
refl 31074
law 31143
subst 31122 31072 20002 31142 31144
subst 31078 31079 31034 31120 31145
spec 8378 20002 8384
subst 31032 31074 31034 31146 31147
subst 31032 31034 30884 31071 31148
* 8250 16554
* 7700 19784
= 31151 8376
refl 31150
law 31153
subst 31152 16554 20002 20048 31154
* 1 19784
= 30873 31156
refl 30867
law 31158
subst 31157 183 8250 8438 31159
subst 30875 31150 31029 31155 31160
subst 30875 31029 30884 31149 31161
subst 30875 30884 30876 31028 31162
subst 30875 30876 20520 30881 31163
subst 30874 30867 20520 31164 31159
* 26580 1
= 31166 30748
= 1 30870
= 30870 1
* 599 386
* 31170 20520
* 606 648
* 31172 26580
* 1 26580
= 31173 31174
spec 11571 386 11572
refl 31171
law 31177
subst 31175 31170 20520 31176 31178
= 1 31173
* 31172 1
* 606 658
= 31181 31182
spec 17333 386 17334
spec 31183 20520 31184
subst 31180 31171 30868 31185 31178
subst 31169 31171 30697 31179 31186
refl 30868
law 31188
subst 31168 30868 30697 31187 31189
refl 30698
law 31191
subst 31167 30697 30868 31190 31192
subst 30872 20520 30867 31165 31193
* 19784 1
* 8238 31195
* 30873 2601
= 31196 31197
* 25708 59
* 655 3872
= 31199 31200
all 31201
* 21578 59
* 1031 70
= 31203 31204
all 31205
all 31206
spec 442 183 4363
spec 31207 599 31208
spec 31202 16554 31209
spec 31198 30731 31210
subst 30866 30869 30698 31194 31211
refl 30752
law 31213
subst 30865 30752 30698 31212 31214
refl 30746
law 31216
subst 30864 30698 30752 31215 31217
subst 30751 30754 30737 30862 31218
+ 30743 1
= 30744 31220
refl 30742
law 31222
subst 31221 30696 30699 4363 31223
subst 30745 30746 30737 31219 31224
+ 30724 1
* 26581 31226
+ 30743 30840
= 31227 31228
* 30713 8
+ 30714 30846
= 31230 31231
all 31232
spec 74 20521 4363
spec 31233 30732 31234
spec 31229 1 31235
subst 30740 30742 30737 31225 31236
mp 30738 30739 31237
intro 31238
mp 30730 30734 31239
intro 31240
mp 30722 4363 31241
intro 31242
gen 31243
mp 30702 30711 31244
intro 31245
dne 31246
mp 30695 4363 31247
intro 31248
gen 31249
mp 30621 30686 31250
intro 31251
dne 31252
mp 30618 4363 31253
intro 31254
gen 31255
mp 465 4363 31256
intro 31257
dne 31258
intro 31259
intro 31260
intro 31261
intro 31262
gen 31263
gen 31264
gen 31265
gen 31266
mp 488 30608 31267
intro 31268
* 2336 69
= 31270 1
* 127 83
* 127 69
* 142 31273
= 31274 1
* 127 10109
* 161 163
= 1 31277
spec 23814 70 23815
refl 438
law 31280
subst 31278 438 31276 31279 31281
= 31274 1428
= 31273 1
* 17 163
= 1 31285
= 31285 1
= 31285 70
refl 10109
law 31289
subst 31288 70 1379 15113 31290
subst 31287 30551 30419 30572 31291
subst 31286 10109 30419 31292 31290
* 17 64
= 30910 1
= 30919 59
refl 2697
law 31297
subst 31296 69 10094 15003 31298
* 1379 5
spec 15479 5 15480
* 70 5
= 30927 1379
refl 31302
law 31304
subst 31303 70 1379 15113 31305
= 1 30927
spec 10126 5 15491
subst 31307 31302 31294 31308 31305
subst 31295 31302 31300 31306 31309
subst 31295 31300 2697 31301 31310
subst 31295 2697 30419 31299 31311
= 31273 341
refl 83
law 31314
subst 31313 59 64 10119 31315
subst 31284 31294 30419 31312 31316
subst 31284 30419 10109 31293 31317
refl 31272
law 31319
subst 31283 83 10109 31318 31320
subst 31275 31276 438 31282 31321
spec 29538 59 29539
subst 31271 31272 438 31322 31323
gen 31324
gen 31325
gen 31326
gen 31327
mp 443 31269 31328
intro 31329
* 17 30087
s 31331
= 1797 31332
imp 31333 89
all 31334
imp 31335 89
s 59
* 6 31337
= 31338 429
spec 31334 31337 4363
s 64
* 208 31341
* 1 1
* 1 31343
s 31344
= 31342 31345
* 6 5
s 31347
* 10420 31348
= 31349 1
+ 31343 31344
+ 31343 31351
+ 31343 31352
+ 1 31353
+ 1 31354
+ 1 31355
+ 51 31356
+ 51 31357
* 208 208
* 208 31359
s 31360
* 6 6
* 6 31362
s 31363
= 1 31364
= 31364 1
+ 31357 51
+ 427 428
+ 427 31368
+ 427 31369
+ 5 31370
+ 5 31371
+ 5 31372
+ 51 31373
+ 31374 51
= 31375 1
+ 31356 51
+ 51 31377
+ 31373 51
+ 51 31379
= 31380 319
= 31379 1
+ 51 31355
+ 1 31383
spec 5979 31355 5981
+ 31355 51
+ 1 31386
+ 31372 51
+ 5 31388
= 31389 8
= 31388 1
+ 51 31354
+ 1 31392
spec 5979 31354 5981
+ 31354 51
+ 1 31395
+ 31371 51
+ 5 31397
= 31398 8
= 31397 1
+ 51 31353
+ 1 31401
spec 5979 31353 5981
+ 31353 51
+ 1 31404
+ 31370 51
+ 5 31406
= 31407 8
= 31406 1
+ 51 31352
+ 31343 31410
+ 427 319
+ 427 1
+ 51 31413
= 31412 31414
+ 30087 8
+ 30087 1
+ 5 31417
= 31416 31418
all 31419
spec 34 31343 4363
spec 31420 51 31421
spec 31415 31352 31422
+ 31352 51
+ 31343 31424
+ 31369 51
+ 427 31426
= 31427 31413
= 31426 1
+ 51 31351
+ 31343 31430
spec 31415 31351 31422
+ 31351 51
+ 31343 31433
+ 31368 51
+ 427 31435
= 31436 31413
= 31435 1
+ 51 31344
+ 31343 31439
spec 31415 31344 31422
+ 31344 51
+ 31343 31442
+ 428 51
+ 427 31444
= 31445 31413
+ 428 1
+ 1 428
= 31447 31448
spec 15 31344 4363
spec 31449 51 31450
refl 31443
law 31452
subst 31446 31442 31439 31451 31453
+ 31368 1
+ 427 31447
= 31455 31456
+ 30087 5
+ 31458 1
= 31459 31416
all 31460
spec 23 31343 4363
spec 31461 31344 31462
spec 31457 51 31463
subst 31438 31443 31440 31454 31464
subst 31438 31440 31430 31441 31465
refl 31434
law 31467
subst 31437 31433 31430 31466 31468
+ 31369 1
+ 427 31455
= 31470 31471
spec 31461 31351 31462
spec 31472 51 31473
subst 31429 31434 31431 31469 31474
subst 31429 31431 31410 31432 31475
refl 31425
law 31477
subst 31428 31424 31410 31476 31478
+ 31370 1
+ 427 31470
= 31480 31481
spec 31461 31352 31462
spec 31482 51 31483
subst 31409 31425 31411 31479 31484
subst 31409 31411 31401 31423 31485
refl 31405
law 31487
subst 31408 31404 31401 31486 31488
+ 31371 1
+ 5 31480
= 31490 31491
spec 22 31353 6003
spec 31492 51 31493
subst 31400 31405 31402 31489 31494
subst 31400 31402 31392 31403 31495
refl 31396
law 31497
subst 31399 31395 31392 31496 31498
+ 31372 1
+ 5 31490
= 31500 31501
spec 22 31354 6003
spec 31502 51 31503
subst 31391 31396 31393 31499 31504
subst 31391 31393 31383 31394 31505
refl 31387
law 31507
subst 31390 31386 31383 31506 31508
+ 31373 1
+ 5 31500
= 31510 31511
spec 22 31355 6003
spec 31512 51 31513
subst 31382 31387 31384 31509 31514
subst 31382 31384 31357 31385 31515
refl 31378
law 31517
subst 31381 31377 31357 31516 31518
+ 31374 1
+ 51 31510
= 31520 31521
spec 8298 31356 8299
spec 31522 51 31523
subst 31376 31378 31358 31519 31524
s 31357
= 1 31375
+ 31357 0
s 31528
+ 31374 0
s 31530
= 31531 208
add0 31357
law 31533
refl 31529
law 31535
subst 31532 31528 31357 31534 31536
addS 31357 0
law 31538
subst 31376 31529 31526 31537 31539
refl 31367
law 31541
subst 31527 31367 31526 31540 31542
= 31364 208
= 31363 1
+ 1 31343
+ 1 31546
+ 51 31547
* 319 31548
+ 5 427
+ 5 31550
+ 51 31551
* 8295 31552
= 31553 1
+ 1 31352
+ 31548 31555
+ 5 31369
+ 31552 31557
= 31558 1
+ 31547 31555
+ 51 31560
+ 31551 31557
+ 51 31562
= 31563 319
= 31562 1
+ 31546 31555
+ 1 31566
+ 31550 31557
+ 5 31568
= 31569 8
= 31568 1
+ 31343 31555
+ 1 31572
+ 427 31557
+ 5 31574
= 31575 8
+ 427 8
+ 5 31413
= 31577 31578
spec 31420 1 31421
spec 31579 31352 31580
refl 31573
law 31582
subst 31576 31572 31354 31581 31583
+ 31550 1
= 31585 31578
spec 22 31343 6003
spec 31586 31555 31587
subst 31571 31573 31355 31584 31588
refl 31567
law 31590
subst 31570 31566 31355 31589 31591
+ 31551 1
+ 5 31585
= 31593 31594
spec 22 31546 6003
spec 31595 31555 31596
subst 31565 31567 31356 31592 31597
refl 31561
law 31599
subst 31564 31560 31356 31598 31600
+ 31552 1
+ 51 31593
= 31602 31603
spec 8298 31547 8299
spec 31604 31555 31605
subst 31559 31561 31357 31601 31606
* 51 31548
* 1 31548
+ 31608 31609
* 51 31552
* 5 31552
+ 31611 31612
= 31613 1
+ 31548 31609
+ 31552 31612
= 31616 31602
= 31612 1
* 1 31547
+ 52 31619
* 5 31551
+ 28318 31621
= 31622 1
+ 1 31619
+ 5 31621
= 31625 8
= 31621 1
* 1 31546
+ 31343 31628
* 5 31550
+ 427 31630
= 31631 31413
* 5 8
+ 427 59
= 31633 31634
spec 73 1 28370
spec 31635 31343 31636
refl 31629
law 31638
subst 31632 31628 31351 31637 31639
spec 31635 31546 31636
subst 31627 31629 31352 31640 31641
refl 31624
law 31643
subst 31626 31619 31352 31642 31644
+ 1 31621
= 31622 31646
refl 31620
law 31648
subst 31647 52 1 28378 31649
subst 31623 31624 31555 31645 31650
spec 28385 31547 28386
subst 31618 31620 31555 31651 31652
refl 31615
law 31654
subst 31617 31609 31555 31653 31655
+ 1 31612
= 31613 31657
= 31611 1
* 51 31547
+ 8341 31660
* 51 31551
+ 8341 31662
= 31663 1
+ 51 31660
+ 51 31662
= 31666 319
= 31662 1
* 51 31546
+ 55 31669
* 51 31550
+ 248 31671
= 31672 1
+ 1 31669
+ 5 31671
= 31675 8
= 31671 1
* 51 31343
+ 55 31678
* 51 427
+ 248 31680
= 31681 1
+ 1 31678
+ 5 31680
= 31684 8
spec 56 31343 4363
refl 31683
law 31687
subst 31685 31678 31343 31686 31688
+ 1 31680
= 31681 31690
refl 31679
law 31692
subst 31691 55 1 9000 31693
subst 31682 31683 31546 31689 31694
spec 8367 1 8368
spec 8366 31343 31696
subst 31677 31679 31546 31695 31697
refl 31674
law 31699
subst 31676 31669 31546 31698 31700
+ 1 31671
= 31672 31702
refl 31670
law 31704
subst 31703 55 1 9000 31705
subst 31673 31674 31547 31701 31706
spec 8366 31546 31696
subst 31668 31670 31547 31707 31708
refl 31665
law 31710
subst 31667 31660 31547 31709 31711
+ 1 31662
= 31663 31713
refl 31661
law 31715
subst 31714 8341 51 8356 31716
subst 31664 31665 31548 31712 31717
spec 8363 31547 8369
subst 31659 31661 31548 31718 31719
refl 31610
law 31721
subst 31658 31608 31548 31720 31722
subst 31614 31615 31556 31656 31723
spec 8382 1 8383
spec 8381 31548 31725
subst 31554 31610 31556 31724 31726
subst 31554 31556 31357 31607 31727
* 319 31359
* 8295 31362
= 31730 8379
= 31362 1
* 319 319
* 8295 8295
= 31734 1
+ 319 31546
spec 8297 31546 30673
* 1 319
+ 8361 31738
* 51 8295
* 5 8295
+ 31740 31741
= 31742 1
+ 319 31738
+ 8295 31741
= 31745 8296
= 31741 1
+ 52 31343
+ 28318 427
+ 1 427
= 31749 31750
refl 31748
law 31752
subst 31751 52 1 28378 31753
spec 28385 1 28386
subst 31747 31748 31546 31754 31755
refl 31744
law 31757
subst 31746 31738 31546 31756 31758
+ 1 31741
= 31742 31760
= 31740 1
+ 8341 248
= 31763 1
+ 51 55
+ 51 248
= 31766 319
refl 31765
law 31768
subst 31767 55 1 9000 31769
+ 1 248
= 31763 31771
refl 8362
law 31773
subst 31772 8341 51 8356 31774
subst 31764 31765 319 31770 31775
spec 8363 1 8369
subst 31762 8362 319 31776 31777
refl 31739
law 31779
subst 31761 8361 319 31778 31780
subst 31743 31744 31736 31759 31781
spec 8381 319 31725
subst 31735 31739 31736 31782 31783
subst 31735 31736 31548 31737 31784
* 319 208
* 8295 6
= 31787 8379
refl 31786
law 31789
subst 31788 208 319 19235 31790
* 1 6
= 31362 31792
refl 31359
law 31794
subst 31793 208 319 19235 31795
subst 31732 31786 31733 31791 31796
subst 31732 31733 31548 31785 31797
refl 31729
law 31799
subst 31731 31359 31548 31798 31800
* 1 31362
= 31363 31802
refl 31360
law 31804
subst 31803 208 319 19235 31805
subst 31545 31729 31549 31801 31806
subst 31545 31549 31357 31728 31807
refl 31361
law 31809
subst 31544 31360 31357 31808 31810
subst 31366 31526 31367 31543 31811
subst 31366 31367 31358 31525 31812
subst 31365 31361 31358 31813 31810
+ 51 319
+ 51 31546
* 31815 31816
+ 51 8295
+ 51 31550
* 31818 31819
= 31820 1
+ 1 31555
+ 51 31822
+ 31816 31823
+ 5 31557
+ 51 31825
+ 31819 31826
= 31827 1
+ 31546 31823
+ 51 31829
+ 31550 31826
+ 51 31831
= 31832 319
= 31831 1
+ 31343 31823
+ 1 31835
+ 427 31826
+ 5 31837
= 31838 8
= 31837 1
+ 31343 31822
+ 51 31841
+ 427 31825
+ 51 31843
= 31844 319
= 31843 1
spec 31579 31555 31580
subst 31846 31573 31355 31584 31847
refl 31842
law 31849
subst 31845 31841 31355 31848 31850
spec 31415 31822 31422
subst 31840 31842 31383 31851 31852
refl 31836
law 31854
subst 31839 31835 31383 31853 31855
spec 31586 31823 31587
subst 31834 31836 31384 31856 31857
subst 31834 31384 31357 31385 31858
refl 31830
law 31860
subst 31833 31829 31357 31859 31861
+ 31819 1
+ 51 31585
= 31863 31864
spec 8298 31546 8299
spec 31865 31823 31866
subst 31828 31830 31358 31862 31867
* 51 31816
* 319 31816
+ 31869 31870
* 51 31819
* 8295 31819
+ 31872 31873
= 31874 1
+ 31816 31870
+ 31819 31873
= 31877 31863
= 31873 1
+ 1 31351
+ 31816 31880
+ 5 31368
+ 31819 31882
= 31883 1
+ 31546 31880
+ 51 31885
+ 31550 31882
+ 51 31887
= 31888 319
= 31887 1
+ 31343 31880
+ 1 31891
+ 427 31882
+ 5 31893
= 31894 8
spec 31579 31351 31580
refl 31892
law 31897
subst 31895 31891 31555 31896 31898
spec 31586 31880 31587
subst 31890 31892 31822 31899 31900
refl 31886
law 31902
subst 31889 31885 31822 31901 31903
spec 31865 31880 31866
subst 31884 31886 31823 31904 31905
* 1 31816
+ 31869 31907
* 5 31819
+ 31872 31909
= 31910 1
+ 31816 31907
+ 31819 31909
= 31913 31863
= 31909 1
+ 52 31628
+ 28318 31630
= 31917 1
+ 1 31628
+ 5 31630
= 31920 8
refl 31919
law 31922
subst 31921 31628 31351 31637 31923
+ 1 31630
= 31917 31925
refl 31916
law 31927
subst 31926 52 1 28378 31928
subst 31918 31919 31880 31924 31929
spec 28385 31546 28386
subst 31915 31916 31880 31930 31931
refl 31912
law 31933
subst 31914 31907 31880 31932 31934
+ 1 31909
= 31910 31936
= 31872 1
+ 8341 31669
+ 8341 31671
= 31940 1
+ 51 31669
+ 51 31671
= 31943 319
refl 31942
law 31945
subst 31944 31669 31546 31698 31946
= 31940 31702
refl 31939
law 31949
subst 31948 8341 51 8356 31950
subst 31941 31942 31816 31947 31951
spec 8363 31546 8369
subst 31938 31939 31816 31952 31953
refl 31908
law 31955
subst 31937 31869 31816 31954 31956
subst 31911 31912 31881 31935 31957
spec 8381 31816 31725
subst 31879 31908 31881 31958 31959
subst 31879 31881 31823 31906 31960
refl 31876
law 31962
subst 31878 31870 31823 31961 31963
+ 1 31873
= 31874 31965
refl 31871
law 31967
subst 31966 31869 31816 31954 31968
subst 31875 31876 31824 31964 31969
* 31818 1
+ 55 8379
= 31971 31972
spec 8382 319 8383
spec 31973 31816 31974
subst 31821 31871 31824 31970 31975
subst 31821 31824 31358 31868 31976
* 208 1
s 31978
* 31815 31979
* 31818 31348
= 31981 31971
= 31348 1
+ 31546 51
+ 31550 51
= 31985 1
+ 51 31343
+ 1 31987
spec 5979 31343 5981
+ 31343 51
+ 1 31990
+ 427 51
+ 5 31992
= 31993 8
= 31413 31750
spec 15 31343 4363
spec 31995 51 31996
refl 31991
law 31998
subst 31994 31990 31987 31997 31999
spec 31586 51 31587
subst 31986 31991 31988 32000 32001
subst 31986 31988 31816 31989 32002
s 31546
= 1 31985
+ 31546 0
s 32006
+ 31550 0
s 32008
= 32009 208
add0 31546
law 32011
refl 32007
law 32013
subst 32010 32006 31546 32012 32014
addS 31546 0
law 32016
subst 31986 32007 32004 32015 32017
refl 31984
law 32019
subst 32005 31984 32004 32018 32020
= 31348 208
= 31347 1
* 319 1
* 8295 5
= 32025 1
+ 55 31343
+ 248 427
= 32028 31750
refl 32027
law 32030
subst 32029 55 1 9000 32031
spec 8381 1 31725
subst 32026 32027 31546 32032 32033
= 31347 64
refl 31978
law 32036
subst 32035 208 319 19235 32037
subst 32023 32024 31546 32034 32038
refl 31979
law 32040
subst 32022 31978 31546 32039 32041
subst 31983 32004 31984 32021 32042
subst 31983 31984 31816 32003 32043
refl 31980
law 32045
subst 31982 31979 31816 32044 32046
* 1 31348
= 31349 32048
s 208
= 10420 1
+ 319 51
+ 8295 51
= 32053 1
+ 51 3469
+ 51 19213
= 32056 319
refl 32055
law 32058
subst 32057 3469 319 19212 32059
spec 8297 51 30673
subst 32054 32055 31815 32060 32061
s 319
= 1 32053
+ 319 0
s 32065
+ 8295 0
s 32067
= 32068 208
add0 319
law 32070
refl 32066
law 32072
subst 32069 32065 319 32071 32073
addS 319 0
law 32075
subst 32054 32066 32063 32074 32076
refl 32052
law 32078
subst 32064 32052 32063 32077 32079
= 10420 208
refl 32050
law 32082
subst 32081 208 319 19235 32083
subst 32051 32063 32052 32080 32084
subst 32051 32052 31815 32062 32085
* 32050 31979
refl 32087
law 32088
subst 32049 32050 31815 32086 32089
subst 31350 31980 31817 32047 32090
subst 31350 31817 31358 31977 32091
subst 31350 31358 31361 31814 32092
subst 31346 208 5 18620 32093
mp 31339 31340 32094
intro 32095
mp 31336 4363 32096
intro 32097
gen 32098
mp 211 18613 32099
intro 32100
dne 32101
intro 32102
gen 32103
mp 435 31330 32104
intro 32105
spec 213 1 4363
mp 207 32107 11769
intro 32108
gen 32109
mp 426 32106 32110
intro 32111
imp 413 89
all 32113
= 26969 17
imp 32115 89
all 32116
imp 32117 89
imp 32118 89
imp 703 32119
imp 32120 89
imp 32121 89
all 32122
imp 32123 89
* 208 5
spec 403 32125 4363
spec 32124 17 32126
imp 711 89
all 32128
imp 32129 89
spec 32128 1 4363
imp 26976 711
* 468 1
+ 32133 5
= 32134 599
imp 32135 89
all 32136
imp 32137 89
imp 32138 89
imp 20231 32139
imp 32140 89
imp 32141 20240
all 32142
= 406 606
imp 32144 89
all 32145
imp 32146 89
imp 32147 89
imp 272 32148
imp 32149 89
= 606 274
imp 32151 89
all 32152
imp 32153 89
imp 32154 89
imp 272 32155
imp 32156 89
imp 32150 32157
all 32158
all 32159
spec 417 127 4363
spec 32160 17 32161
spec 32143 5 32162
spec 32132 1 32163
mp 413 32164 4363
mp 281 32131 32165
intro 32166
mp 32130 4363 32167
intro 32168
gen 32169
mp 32114 32127 32170
intro 32171
dne 32172
gen 32173
gen 32174
gen 32175
mp 424 32112 32176
intro 32177
mp 412 4363 27115
intro 32179
dne 32180
mp 272 4363 32181
mp 410 4363 4363
intro 32183
intro 32184
mp 412 4363 32185
intro 32186
dne 32187
spec 551 1 4363
= 1 27128
subst 32190 406 142 4363 27136
subst 4858 406 274 27137 32191
mp 275 32189 32192
intro 32193
mp 553 4363 32194
intro 32195
gen 32196
mp 409 32188 32197
intro 32198
dne 32199
mp 278 32182 32200
intro 32201
intro 32202
gen 32203
gen 32204
gen 32205
gen 32206
mp 418 32178 32207
intro 32208
= 392 183
imp 32210 89
all 32211
imp 32212 89
imp 32213 89
imp 390 32214
imp 32215 89
imp 32216 89
all 32217
imp 32218 89
imp 402 32219
all 32220
= 18625 0
imp 32222 89
all 32223
imp 32224 89
imp 32225 89
imp 18624 32226
imp 32227 89
imp 32228 89
all 32229
imp 32230 89
ind 402
+ 58 0
= 32233 0
imp 32234 89
all 32235
imp 32236 89
imp 32237 89
imp 323 32238
imp 32239 89
spec 32229 0 4363
mp 323 4363 30623
* 208 0
+ 32243 0
= 32244 0
spec 32235 0 4363
* 6 0
+ 32247 0
= 32248 1
mul0 208
law 32250
add0 32243
law 32252
subst 32249 32243 0 32251 32253
mp 32245 32246 32254
intro 32255
mp 32237 32242 32256
intro 32257
mp 32240 32241 32258
intro 32259
mp 32231 32232 32260
+ 658 5
= 32262 386
imp 32263 89
all 32264
imp 32265 89
imp 32266 89
imp 15651 32267
imp 32268 89
imp 32269 89
all 32270
imp 32271 89
mp 396 4363 4363
intro 32273
intro 32274
mp 398 4363 32275
intro 32276
dne 32277
+ 21566 5
= 32279 648
imp 32280 89
all 32281
imp 32282 89
imp 32283 89
imp 18651 32284
imp 32285 89
imp 32286 89
all 32287
imp 32288 89
= 6 386
imp 32290 89
= 20463 648
imp 32292 89
all 32293
imp 32294 89
+ 658 183
= 32296 386
imp 32297 89
all 32298
imp 32299 89
imp 32300 89
imp 32295 32301
imp 32302 89
spec 32287 6 4363
imp 30652 89
= 20469 5
imp 32306 89
all 32307
imp 32308 89
imp 32305 32309
imp 11719 32310
spec 225 6 4363
spec 32311 386 32312
mp 26342 32313 4363
mp 32291 32314 4363
mp 32295 4363 32315
+ 391 6
= 32317 183
spec 32298 1 4363
+ 655 183
= 32320 1
s 392
s 27158
= 32323 208
refl 32322
law 32325
subst 32324 392 17 4363 32326
addS 391 5
law 32328
subst 32321 32322 183 32327 32329
mp 32318 32319 32330
intro 32331
mp 32300 32316 32332
intro 32333
mp 32303 32304 32334
intro 32335
mp 32289 4363 32336
intro 32337
+ 658 0
= 32339 386
imp 32340 89
all 32341
imp 32342 89
imp 32343 89
imp 12873 32344
imp 32345 89
spec 32287 0 4363
spec 323 127 4363
mp 12873 4363 32348
* 386 208
+ 32350 0
= 32351 183
spec 32341 208 4363
+ 27577 0
= 32354 1
+ 391 386
= 27423 1
+ 64 1
+ 64 183
= 32358 32359
= 1 648
= 1 183
refl 6
law 32363
subst 32362 6 386 4363 32364
refl 386
law 32366
subst 32361 386 6 32365 32367
+ 58 6
refl 32369
law 32370
subst 32360 6 386 32368 32371
subst 32357 32317 183 32330 32372
mulS 386 1
law 32374
add0 32350
law 32376
subst 32355 32350 32356 32375 32377
subst 32355 32356 183 32373 32378
mp 32352 32353 32379
intro 32380
mp 32343 32349 32381
intro 32382
mp 32346 32347 32383
intro 32384
mp 32289 4363 32385
intro 32386
mp 32291 32338 32387
intro 32388
dne 32389
mp 32289 4363 32390
intro 32391
gen 32392
mp 395 32278 32393
intro 32394
dne 32395
intro 32396
mp 398 4363 27315
intro 32398
dne 32399
mp 390 32397 32400
mp 32272 4363 32401
intro 32402
gen 32403
mp 401 4363 32404
intro 32405
dne 32406
intro 32407
gen 32408
mp 32221 32261 32409
gen 32410
mp 404 32209 32411
intro 32412
= 8 386
imp 32414 89
all 32415
imp 32416 89
imp 32417 371
imp 332 32418
all 32419
imp 32420 375
imp 32421 89
imp 32422 89
imp 332 32423
imp 32424 89
imp 32425 89
all 32426
imp 32427 89
imp 383 32428
all 32429
imp 2099 371
imp 332 32431
all 32432
imp 32433 215
imp 32434 89
imp 32435 89
imp 332 32436
imp 32437 89
imp 32438 89
all 32439
imp 32440 89
ind 383
= 59 183
imp 32443 89
all 32444
imp 32445 89
imp 2099 32446
imp 332 32447
all 32448
imp 117 89
imp 32449 32450
imp 32451 89
imp 32452 89
imp 323 32453
imp 32454 89
spec 32439 208 4363
= 319 0
imp 32457 89
all 32458
imp 32459 89
spec 196 0 4363
spec 6753 1 6754
spec 6752 0 32462
mp 332 32463 4363
mp 2099 32464 4363
mp 32460 32461 32465
intro 32466
dne 32467
intro 32468
intro 32469
gen 32470
mp 32449 4363 32471
mp 117 32472 26951
intro 32473
mp 32452 32242 32474
intro 32475
mp 32455 32456 32476
intro 32477
mp 32441 32442 32478
= 8 648
imp 32480 89
all 32481
imp 32482 89
imp 32483 371
imp 332 32484
all 32485
imp 722 89
imp 32486 32487
imp 32488 89
imp 32489 89
imp 332 32490
imp 32491 89
imp 32492 89
all 32493
imp 32494 89
* 5 183
= 319 32496
imp 32497 89
all 32498
imp 32499 89
* 17 386
= 59 32501
imp 32502 89
all 32503
imp 32504 89
imp 32417 32505
imp 332 32506
all 32507
= 128 32496
imp 32509 89
all 32510
imp 32511 89
imp 32512 89
imp 32508 32513
imp 32514 89
imp 32515 89
imp 32500 32516
imp 32517 89
spec 32493 31792 4363
spec 338 6 10391
mp 332 32520 4363
spec 323 5 4363
mp 16816 32521 32522
mp 32500 4363 32523
imp 32362 89
spec 15014 183 15016
imp 451 503
imp 332 32527
spec 32528 1 4363
mp 332 32529 4363
spec 354 17 15652
spec 224 183 27672
mp 32417 32532 4363
mp 32525 32533 4363
mp 390 32531 32534
mp 367 32530 32535
mp 371 32526 32536
mp 32505 4363 32537
intro 32538
= 64 32496
spec 32503 5 4363
= 1379 32501
subst 3608 1 183 4363 7649
* 1 386
= 391 32544
spec 66 183 4363
spec 32545 5 32546
subst 32542 183 1 32543 32547
mp 32540 32541 32548
intro 32549
mp 32505 4363 32550
intro 32551
mp 32525 32539 32552
intro 32553
dne 32554
intro 32555
intro 32556
gen 32557
mp 32508 4363 32558
= 8 32496
imp 32560 89
all 32561
imp 32562 89
spec 11811 1 11812
spec 27816 31792 32564
mp 136 32565 4363
spec 362 1 4363
spec 361 6 32567
mp 16816 32568 32522
mp 32563 32566 32569
mp 32512 32559 32570
intro 32571
mp 32515 32524 32572
intro 32573
mp 32518 32519 32574
intro 32575
intro 32576
mp 136 4363 4363
intro 32578
intro 32579
mp 376 4363 32580
intro 32581
dne 32582
mp 136 32577 32583
intro 32584
mp 374 4363 4363
intro 32586
intro 32587
mp 376 4363 32588
intro 32589
dne 32590
mp 374 32585 32591
intro 32592
mp 377 4363 4363
intro 32594
intro 32595
mp 379 4363 32596
intro 32597
dne 32598
mp 377 32593 32599
intro 32600
mp 379 4363 26308
intro 32602
dne 32603
mp 332 32601 32604
intro 32605
mp 380 32606 4363
mp 32495 4363 32607
intro 32608
gen 32609
mp 382 4363 32610
intro 32611
dne 32612
intro 32613
gen 32614
mp 32430 32479 32615
gen 32616
mp 385 32413 32617
intro 32618
+ 8314 1
= 32620 69
imp 32621 89
all 32622
imp 32623 89
= 25 8314
imp 32625 89
all 32626
imp 32627 89
= 128 8316
imp 32629 89
all 32630
imp 32631 89
+ 8316 1
= 32633 5
imp 32634 89
all 32635
imp 32636 89
imp 32637 136
imp 32632 32638
spec 27817 28318 27818
spec 32639 59 32640
= 5 28318
spec 27675 28318 27676
= 1 8314
refl 28318
law 32645
subst 32644 28318 5 24274 32646
mp 32642 32643 32647
mp 32628 32641 32648
= 32633 163
imp 32650 89
all 32651
imp 32652 89
imp 332 32653
imp 15536 32654
= 162 2242
imp 32656 89
all 32657
imp 32658 89
imp 123 32659
imp 27861 32660
all 32661
= 16089 163
imp 32663 89
all 32664
imp 32665 89
imp 123 32666
imp 16513 32667
all 32668
all 32669
spec 172 5 4363
spec 32670 5 32671
spec 32662 51 32672
spec 32655 1 32673
mp 15533 32674 15558
mp 332 32675 4363
mp 32624 32649 32676
intro 32677
gen 32678
gen 32679
mp 363 32619 32680
intro 32681
+ 8416 1
= 32683 19213
imp 32684 89
all 32685
imp 32686 89
= 8507 18
imp 32688 89
all 32689
imp 32690 89
imp 32691 1329
all 32692
spec 181 5 4363
spec 32693 1 32694
spec 179 51 32695
= 184 19213
imp 32697 89
all 32698
imp 32699 89
= 32683 183
imp 32701 89
all 32702
imp 32703 89
+ 7482 1
= 32705 386
imp 32706 89
all 32707
imp 32708 89
= 32705 5
imp 32710 89
all 32711
imp 32712 89
imp 11719 32713
imp 32709 32714
+ 7651 1
= 32716 17
imp 32717 89
all 32718
imp 32719 89
= 32716 5
imp 32721 89
all 32722
imp 32723 89
imp 123 32724
imp 32720 32725
all 32726
spec 140 19213 4363
spec 32727 6 32728
spec 32715 3469 32729
= 19213 6
imp 30655 32713
spec 125 19213 4363
spec 32732 6 32733
subst 32362 6 8295 30666 32364
subst 30655 8295 6 32735 30653
mp 32731 32734 32736
mp 32704 32730 32737
= 7 19213
imp 32739 89
all 32740
imp 32741 89
imp 201 11719
imp 16529 32743
spec 21248 208 21249
spec 32744 3469 32745
mp 188 32746 4363
= 208 3469
spec 19206 3469 19207
subst 19214 3469 319 19212 19226
subst 19205 319 3469 32750 19235
mp 32748 32749 32751
mp 32742 32747 32752
mp 32700 32738 32753
mp 32687 32696 32754
intro 32755
gen 32756
gen 32757
mp 356 32682 32758
intro 32759
= 1428 436
imp 32761 89
all 32762
imp 32763 89
* 127 64
= 32765 69
spec 32762 64 4363
* 142 10094
= 32768 1
* 341 5
* 2242 17
= 32771 1379
refl 32770
law 32773
subst 32772 341 17 4363 32774
= 1 32771
spec 14550 5 14556
subst 32776 32770 32765 32777 32774
subst 32769 32770 69 32775 32778
mp 32766 32767 32779
intro 32780
mp 32764 4363 32781
intro 32782
gen 32783
mp 344 4363 32784
intro 32785
dne 32786
intro 32787
gen 32788
gen 32789
gen 32790
mp 353 32760 32791
intro 32792
+ 8341 1
= 32794 69
imp 32795 89
all 32796
imp 32797 89
= 319 8341
imp 32799 89
all 32800
imp 32801 89
= 32794 5
imp 32803 89
all 32804
imp 32805 89
imp 32806 332
imp 32802 32807
spec 6753 8341 6754
spec 32808 59 32809
= 51 8341
= 51 1
imp 32812 332
spec 125 51 4363
spec 32813 8341 32814
= 1 8341
refl 8341
law 32817
subst 32816 8341 51 8356 32818
mp 32811 32815 32819
mp 32802 32810 32820
= 32794 163
imp 32822 89
all 32823
imp 32824 89
imp 332 32825
imp 580 32826
= 27868 2242
imp 32828 89
all 32829
imp 32830 89
imp 123 32831
imp 447 32832
all 32833
spec 27883 5 27884
spec 32834 51 32835
spec 32827 1 32836
mp 328 32837 4363
mp 332 32838 4363
mp 32798 32821 32839
intro 32840
intro 32841
gen 32842
gen 32843
mp 340 32793 32844
intro 32845
gen 16822
mp 324 32846 32847
intro 32848
s 10098
+ 32850 1
= 32851 288
imp 32852 89
all 32853
imp 32854 89
+ 293 10098
= 51 32856
imp 32857 89
all 32858
imp 32859 89
imp 32860 89
imp 32855 32861
imp 32862 89
imp 21082 32863
imp 266 32864
all 32865
all 32866
imp 32867 21094
imp 32868 89
imp 32869 89
imp 21075 32870
imp 32871 89
imp 32872 89
all 32873
imp 32874 89
spec 315 51 4363
+ 19874 1
= 32877 21134
imp 32878 89
all 32879
imp 32880 89
+ 21139 10104
= 51 32882
imp 32883 89
all 32884
imp 32885 89
imp 32886 89
imp 32881 32887
imp 32888 89
imp 21132 32889
imp 266 32890
all 32891
all 32892
imp 32893 21152
imp 32894 89
imp 32895 89
imp 21117 32896
imp 32897 89
spec 32873 51 4363
mp 32893 4363 21261
mp 21117 32900 21225
intro 32901
mp 32895 21226 32902
intro 32903
mp 32898 32899 32904
intro 32905
mp 32875 32876 32906
intro 32907
gen 32908
mp 318 32849 32909
intro 32910
imp 132 89
= 236 235
= 235 23780
imp 32914 15701
imp 30628 32915
= 23780 236
imp 32917 1610
imp 1329 32918
all 32919
spec 241 5 4363
spec 32920 17 32921
spec 32916 1 32922
imp 32487 451
spec 221 17 4363
spec 32924 5 32925
mp 32912 32926 4363
mp 462 32923 32927
* 127 6
= 1 32929
refl 235
law 32931
subst 32930 235 236 4363 32932
mp 32913 32928 32933
subst 2003 5 17 32934 7479
mp 37 4363 32935
intro 32936
= 23780 235
imp 32938 10774
imp 147 32939
* 142 208
= 32941 236
imp 32942 12011
imp 11804 32943
all 32944
spec 241 17 4363
spec 32945 5 32946
spec 32940 1 32947
mp 132 32948 4363
mp 237 32949 4363
mp 37 4363 32950
intro 32951
mp 32912 32937 32952
intro 32953
dne 32954
intro 32955
gen 32956
gen 32957
gen 32958
mp 245 32911 32959
intro 32960
= 31792 0
= 142 143
= 1 11612
refl 8424
law 32965
subst 32964 8424 127 16038 32966
subst 32963 0 1 11767 32967
subst 10775 128 17 4363 32968
intro 32969
= 32358 0
= 28911 0
imp 32972 206
spec 233 64 4363
spec 32973 1 32974
+ 10094 5
= 32976 1
= 1 32496
mulS 1 5
law 32979
refl 31792
law 32981
subst 32978 31792 32358 32980 32982
subst 32977 31792 0 4363 32983
mp 32971 32975 32984
mp 206 32970 32985
intro 32986
+ 32929 31792
+ 32929 0
= 32988 32989
+ 1 32496
= 32991 4640
= 32496 0
imp 32992 32993
+ 1 32501
= 32995 13
= 32501 5
imp 32996 32997
all 32998
spec 46 31792 4363
spec 32999 0 33000
spec 32994 32929 33001
* 142 183
+ 33003 32496
= 33004 1
* 128 6
* 8506 183
= 33007 1
* 17 6
* 127 183
= 33010 1
+ 33003 0
= 1 33012
add0 32929
law 33014
refl 32989
law 33016
subst 33013 32989 32929 33015 33017
= 1 33003
refl 32929
law 33020
subst 33019 32929 33009 4363 33021
subst 33011 32929 32989 33018 33022
* 1 183
= 33007 33024
refl 33006
law 33026
subst 33025 128 17 4363 33027
subst 33008 33009 32989 33023 33028
+ 10104 127
+ 64 33030
+ 1 33031
= 1 33007
* 3397 8295
* 9038 8250
= 33035 1
+ 1 64
+ 33037 33030
+ 30887 1
+ 5 28911
= 33039 33040
spec 22 64 6003
spec 33041 33030 33042
* 1 8295
* 127 8295
+ 33044 33045
* 5 8250
* 142 8250
+ 33047 33048
= 33049 1
+ 33037 33045
+ 30887 33048
= 33052 33039
= 33048 1
+ 127 10104
spec 7723 10104 7724
+ 8316 163
+ 15059 161
= 33058 1
+ 127 163
+ 142 161
= 33061 143
refl 33060
law 33063
subst 33062 163 10104 19868 33064
= 33058 20017
spec 53 127 4363
refl 33057
law 33068
subst 33066 8316 127 33067 33069
subst 33059 33060 33055 33065 33070
* 142 319
+ 15059 1428
= 33072 33073
spec 30954 51 30955
spec 33074 5 33075
subst 33054 33057 33055 33071 33076
subst 33054 33055 33030 33056 33077
refl 33051
law 33079
subst 33053 33045 33030 33078 33080
+ 1 33048
= 33049 33082
= 33047 1
+ 52 64
+ 28318 10094
+ 1 10094
= 33086 33087
refl 33085
law 33089
subst 33088 52 1 28378 33090
spec 28385 5 28386
subst 33084 33085 33037 33091 33092
refl 33046
law 33094
subst 33083 33044 33037 33093 33095
subst 33050 33051 33038 33081 33096
* 9038 1
+ 59 1428
= 33098 33099
spec 79 127 28396
spec 33100 8295 33101
subst 33036 33046 33038 33097 33102
subst 33036 33038 33032 33043 33103
* 3397 6
* 9038 183
= 33106 33098
refl 33105
law 33108
subst 33107 6 8295 30666 33109
spec 7723 1 7724
subst 33025 128 3397 33111 33027
subst 33008 33105 33034 33110 33112
subst 33008 33034 33032 33104 33113
subst 33033 33006 33032 33114 33027
+ 33030 33037
+ 2459 142
+ 33117 30887
= 33118 1
+ 64 127
+ 1 33120
+ 10104 33121
+ 10094 142
+ 5 33123
+ 2459 33124
= 33125 1
+ 10104 33120
+ 1 33127
+ 2459 33123
+ 5 33129
= 33130 8
+ 2459 28911
+ 10094 19862
= 33132 33133
spec 31058 64 31059
spec 33134 127 33135
refl 33128
law 33137
subst 33131 33127 33031 33136 33138
spec 31058 1 31059
spec 30121 33120 33140
subst 33126 33128 33032 33139 33141
+ 127 33037
+ 10104 33143
+ 142 30887
+ 2459 33145
= 33146 19862
= 33145 1
+ 127 64
+ 1 33149
+ 142 10094
+ 5 33151
= 33152 8
spec 7723 64 7724
refl 33150
law 33155
subst 33153 33149 33120 33154 33156
spec 8457 64 28685
subst 33148 33150 33121 33157 33158
refl 33144
law 33160
subst 33147 33143 33121 33159 33161
+ 33117 1
+ 2459 143
= 33163 33164
+ 884 5
+ 33166 1
= 33167 31054
all 33168
spec 23 10104 4363
spec 33169 127 33170
spec 33165 33037 33171
subst 33119 33144 33122 33162 33172
subst 33119 33122 33032 33142 33173
+ 33030 31792
+ 33117 32496
= 33176 33163
= 32496 1
= 32496 59
subst 33179 6 8295 30666 32982
subst 33178 33044 33037 33093 33180
refl 33175
law 33182
subst 33177 31792 33037 33181 33183
= 33004 32991
= 33003 1
= 33003 1428
subst 33187 6 8295 30666 33021
subst 33186 33045 33030 33078 33188
refl 32988
law 33190
subst 33185 32929 33030 33189 33191
subst 33005 33175 33116 33184 33192
subst 33005 33116 33032 33174 33193
subst 33005 33032 33006 33115 33194
subst 33005 33006 32989 33029 33195
mp 32990 33002 33196
mp 32962 32987 33197
mp 10774 4363 33198
intro 33199
gen 33200
mp 131 4363 33201
intro 33202
dne 33203
intro 33204
intro 33205
gen 33206
gen 33207
gen 33208
mp 242 32961 33209
intro 33210
+ 5 208
= 33212 0
= 208 0
imp 33213 33214
imp 232 33215
all 33216
= 4640 0
imp 33218 1468
ind 232
mp 33219 33220 12090
= 9 0
nz 8
law 33223
s 18
= 33225 1
+ 17 6
= 1 33227
addS 5 1
law 33229
refl 33212
law 33231
subst 33228 33212 9 33230 33232
subst 33226 33212 0 4363 33233
mp 33222 33224 33234
intro 33235
dne 33236
intro 33237
intro 33238
gen 33239
mp 33217 33221 33240
gen 33241
mp 234 33211 33242
intro 33243
spec 21248 1 21249
spec 11721 5 33245
spec 20739 1 20740
mp 123 33247 4363
mp 202 33248 4363
mp 201 33246 33249
mp 219 33250 4363
mp 21230 21231 33251
intro 33252
dne 33253
intro 33254
intro 33255
gen 33256
gen 33257
mp 230 33244 33258
intro 33259
mp 207 32107 4363
spec 1975 1 4363
+ 648 5
= 33263 1
= 1 148
refl 150
law 33266
subst 33265 150 17 4363 33267
subst 1665 17 150 33268 5207
= 33263 143
+ 51 3397
+ 127 208
+ 142 6
= 1 33273
= 33273 1
+ 142 8295
= 33276 1
+ 51 8506
= 33278 319
refl 8453
law 33280
subst 33279 128 3397 33111 33281
spec 7666 1 7671
subst 33277 8453 33271 33282 33283
= 33273 143
refl 33272
law 33286
subst 33285 208 319 19235 33287
subst 33275 8452 33271 33284 33288
subst 33274 33272 33271 33289 33287
+ 7700 1
+ 7662 5
= 33292 1
+ 7662 1
= 33294 7665
spec 8298 127 8299
spec 33295 1 33296
subst 33293 8453 33271 33282 33297
= 33263 13
refl 752
law 33300
subst 33299 386 7700 20044 33301
subst 33264 33291 33271 33298 33302
subst 33264 33271 33272 33290 33303
subst 33270 208 5 18620 33304
subst 33264 150 17 33269 33305
mp 11712 33262 33306
intro 33307
mp 1977 4363 33308
intro 33309
gen 33310
mp 211 33261 33311
intro 33312
dne 33313
mp 11715 4363 33314
intro 33315
= 127 128
subst 33317 0 1 11767 24309
subst 12920 25 5 4363 33318
mp 37 4363 33319
intro 33320
dne 33321
mp 11715 4363 33322
intro 33323
mp 207 33316 33324
intro 33325
dne 33326
mp 11715 4363 33327
intro 33328
gen 33329
mp 122 4363 33330
intro 33331
dne 33332
intro 33333
intro 33334
gen 33335
gen 33336
mp 226 33260 33337
intro 33338
imp 201 89
= 8 183
imp 33341 89
all 33342
imp 33343 89
imp 33340 33344
all 33345
imp 221 33346
all 33347
imp 112 89
imp 33349 2099
all 33350
ind 221
mp 112 4363 11823
intro 33353
dne 33354
intro 33355
gen 33356
mp 33351 33352 33357
spec 190 1 4363
spec 189 17 33359
spec 32924 1 4363
imp 722 16493
spec 190 17 4363
spec 33362 1 33363
mp 136 33364 4363
subst 7467 208 5 18620 33365
mp 11715 4363 33366
intro 33367
mp 375 33361 33368
mp 367 33360 33369
subst 32483 208 5 18620 33370
mp 15567 4363 33371
intro 33372
gen 33373
mp 211 33261 33374
intro 33375
dne 33376
mp 33344 4363 33377
intro 33378
spec 112 6 4363
subst 32417 0 1 11767 33380
mp 33344 4363 33381
intro 33382
mp 207 33379 33383
intro 33384
dne 33385
intro 33386
gen 33387
intro 33388
gen 33389
mp 33348 33358 33390
mp 222 33339 33391
intro 33392
imp 33214 89
= 6 208
imp 33395 89
all 33396
imp 33397 89
imp 33394 33398
imp 213 33399
all 33400
= 0 208
imp 33402 89
all 33403
imp 33404 89
imp 1481 33405
ind 213
dne 22990
intro 33408
mp 33406 33407 33409
= 208 208
spec 33396 1 4363
refl 208
law 33413
mp 33411 33412 33414
intro 33415
intro 33416
intro 33417
gen 33418
mp 33401 33410 33419
mp 214 33393 33420
intro 33421
mp 201 33246 4363
spec 125 1 4363
spec 124 5 33424
subst 2003 5 1 4363 7479
mp 3608 33425 33426
mp 219 33423 33427
mp 21230 21231 33428
intro 33429
intro 33430
gen 33431
gen 33432
mp 205 33422 33433
intro 33434
nz 1
law 33436
= 33212 4647
+ 1 6
= 33439 4640
= 6 0
imp 33440 33441
= 4585 13
= 183 5
imp 33443 33444
all 33445
spec 46 208 4363
spec 33446 0 33447
spec 33442 5 33448
= 33227 1
= 1 8422
refl 4647
law 33452
subst 33451 4647 5 17219 33453
subst 30638 5 4647 33454 4363
+ 17 8295
= 33456 1
spec 5990 1 5996
subst 33457 5978 30635 30645 33458
= 33227 25
subst 33460 208 319 19235 33232
subst 33450 5977 30635 33459 33461
subst 33450 30635 7 30671 33462
subst 33450 7 4647 33455 33463
mp 33438 33449 33464
mp 33214 33437 33465
mp 89 4363 33466
intro 33467
gen 33468
mp 194 4363 33469
intro 33470
dne 33471
intro 33472
gen 33473
mp 197 33435 33474
intro 33475
spec 16527 1 4363
+ 386 5
= 33478 208
= 1 150
refl 25
law 33481
subst 33480 25 5 4363 33482
subst 2003 5 25 33483 7479
= 33478 1
+ 51 42
s 25
s 150
= 1 33488
= 33488 1
+ 42 51
+ 17662 51
= 33492 1
+ 1 8250
spec 5979 17 5981
+ 1 8416
+ 5 7482
= 33497 8
refl 33496
law 33499
subst 33498 8416 8250 8419 33500
+ 17662 1
= 33502 5992
spec 22 17 6003
spec 33503 51 33504
subst 33493 33496 33494 33501 33505
subst 33493 33494 33486 33495 33506
s 42
= 1 33492
+ 42 0
s 33510
+ 17662 0
s 33512
= 33513 208
add0 42
law 33515
refl 33511
law 33517
subst 33514 33510 42 33516 33518
addS 42 0
law 33520
subst 33493 33511 33508 33519 33521
refl 33491
law 33523
subst 33509 33491 33508 33522 33524
= 33488 208
refl 33487
law 33527
subst 33526 25 42 17696 33528
subst 33490 33508 33491 33525 33529
subst 33490 33491 33486 33507 33530
subst 33489 33487 33486 33531 33528
+ 7700 5
= 33533 1
+ 51 150
= 33535 319
refl 5989
law 33537
subst 33536 25 42 17696 33538
= 33291 8453
spec 8298 17 8299
spec 33540 1 33541
subst 33534 5989 33486 33539 33542
= 33478 13
refl 184
law 33545
subst 33544 183 8250 8438 33546
subst 33485 30646 33486 33543 33547
subst 33485 33486 33487 33532 33548
subst 33479 25 5 33484 33549
mp 185 33477 33550
intro 33551
mp 16529 4363 33552
intro 33553
gen 33554
mp 122 4363 33555
intro 33556
dne 33557
intro 33558
gen 33559
gen 33560
mp 191 33476 33561
intro 33562
spec 145 1 4363
+ 128 5
= 33565 18
= 8507 128
= 8506 127
imp 33567 33568
= 25878 8
= 25877 5
imp 33570 33571
all 33572
spec 40 128 4363
spec 33573 17 33574
spec 33569 5 33575
+ 8506 17
= 33577 1
+ 1 17662
+ 148 5
= 1 33580
= 33580 1
+ 12149 5
= 33583 1
+ 5 3397
spec 32 127 6090
+ 17 8506
= 33587 25
refl 5992
law 33589
subst 33588 128 3397 33111 33590
+ 12149 1
+ 17 143
= 33592 33593
spec 6069 127 6070
spec 33594 1 33595
subst 33584 5992 33585 33591 33596
subst 33584 33585 33579 33586 33597
= 33580 13
refl 174
law 33600
subst 33599 150 17662 17969 33601
subst 33582 33502 33579 33598 33602
subst 33581 174 33579 33603 33601
+ 3397 5
+ 9038 17
= 33606 1
+ 1 150
+ 5 148
= 33609 8
refl 33608
law 33611
subst 33610 150 17662 17969 33612
+ 9038 1
= 33614 8456
spec 22 127 6003
spec 33615 5 33616
subst 33607 33608 33579 33613 33617
= 33577 42
refl 33565
law 33620
subst 33619 128 3397 33111 33621
subst 33578 33605 33579 33618 33622
subst 33578 33579 174 33604 33623
subst 33578 174 18 4363 33624
mp 33566 33576 33625
mp 129 33564 33626
intro 33627
mp 147 4363 33628
intro 33629
gen 33630
mp 177 4363 33631
intro 33632
dne 33633
intro 33634
gen 33635
gen 33636
gen 33637
mp 182 33563 33638
intro 33639
= 19946 161
imp 33641 89
all 33642
imp 33643 89
= 19958 1138
imp 33645 89
all 33646
imp 33647 89
+ 10104 1428
+ 1138 33649
= 33650 161
spec 33646 33649 4363
+ 2459 64
+ 19810 33653
= 33654 1058
= 1 8545
refl 562
law 33657
subst 33656 562 142 4363 33658
subst 2899 142 562 33659 16647
* 8545 5
+ 2459 33661
+ 19810 33662
* 8545 1
= 33663 33664
= 1 8506
refl 128
law 33667
subst 33666 128 17 4363 33668
subst 1665 17 128 33669 5207
= 33663 1
+ 10104 884
+ 10370 33672
+ 64 33673
* 562 128
* 8545 8506
= 1 33676
= 33676 1
* 4863 3397
* 5209 9038
= 33680 1
+ 64 10104
+ 10370 884
+ 33682 33683
+ 10094 2459
+ 937 3357
+ 33685 33686
= 33687 1
+ 10104 33683
+ 64 33689
+ 2459 33686
+ 10094 33691
= 33692 28911
+ 2459 28202
+ 937 19862
= 33694 33695
spec 31058 10370 31059
spec 33696 884 33697
refl 33690
law 33699
subst 33693 33689 33673 33698 33700
+ 33685 1
= 33702 33133
spec 29021 10104 29022
spec 33703 33683 33704
subst 33688 33690 33674 33701 33705
* 5 3397
* 282 3397
+ 33707 33708
* 17 9038
* 599 9038
+ 33710 33711
= 33712 1
+ 33682 33708
+ 33685 33711
= 33715 33702
= 33711 1
+ 1283 1138
+ 15330 19810
= 33719 1
+ 10370 1138
+ 937 19810
= 33722 28202
spec 28746 127 28747
refl 33721
law 33725
subst 33723 1138 884 33724 33726
+ 1 19810
= 33719 33728
refl 33718
law 33730
subst 33729 1283 10370 28748 33731
subst 33720 33721 33683 33727 33732
* 599 8
+ 15330 1554
= 33734 33735
spec 18427 1 18428
spec 33736 127 33737
subst 33717 33718 33683 33733 33738
refl 33714
law 33740
subst 33716 33708 33683 33739 33741
+ 1 33711
= 33712 33743
= 33710 1
+ 59 10104
+ 69 2459
= 33747 19863
refl 33746
law 33749
subst 33748 59 64 10119 33750
spec 28334 1 28335
spec 72 127 33752
subst 33745 33746 33682 33751 33753
refl 33709
law 33755
subst 33744 33707 33682 33754 33756
subst 33713 33714 33684 33742 33757
* 5209 1
+ 70 1554
= 33759 33760
* 150 1
+ 341 59
= 33762 33763
all 33764
spec 80 5 4363
spec 33765 282 33766
spec 33761 3397 33767
subst 33681 33709 33684 33758 33768
subst 33681 33684 33674 33706 33769
* 4863 128
* 5209 8506
= 33772 33759
refl 33771
law 33774
subst 33773 128 3397 33111 33775
* 1 8506
= 33676 33777
spec 6013 5 6014
refl 33675
law 33780
subst 33778 562 4863 33779 33781
subst 33678 33771 33679 33776 33782
subst 33678 33679 33674 33770 33783
subst 33677 33675 33674 33784 33781
+ 10370 10104
+ 64 33786
+ 884 33787
+ 937 2459
+ 10094 33789
+ 3357 33790
= 33791 1
+ 884 33786
+ 64 33793
+ 3357 33789
+ 10094 33795
= 33796 28911
= 33795 1
+ 884 10104
+ 10370 33799
+ 3357 2459
+ 937 33801
= 33802 28202
+ 3357 1
+ 1 3357
= 33804 33805
spec 15 884 4363
spec 33806 10104 33807
refl 33800
law 33809
subst 33803 33799 33672 33808 33810
+ 3357 28202
+ 937 33804
= 33812 33813
+ 9057 8
+ 9057 1
+ 5 33816
= 33815 33817
all 33818
spec 34 884 4363
spec 33819 10370 33820
spec 33814 10104 33821
subst 33798 33800 33673 33811 33822
refl 33794
law 33824
subst 33797 33793 33673 33823 33825
+ 3357 28911
+ 10094 33804
= 33827 33828
spec 33819 64 33820
spec 33829 33786 33830
subst 33792 33794 33674 33826 33831
* 562 1
+ 10104 33833
+ 884 33834
+ 3357 33662
= 33836 33804
= 33662 1
+ 64 10370
+ 10104 33839
+ 10094 937
+ 2459 33841
= 33842 1
+ 10104 10370
+ 64 33844
+ 2459 937
+ 10094 33846
= 33847 28911
spec 19864 10370 19865
refl 33845
law 33850
subst 33848 33844 33786 33849 33851
spec 33134 10370 33135
subst 33843 33845 33787 33852 33853
= 33662 19862
= 33661 1
* 4863 1
* 5209 5
= 33858 1
+ 59 1283
+ 69 15330
= 33861 1
+ 64 1283
+ 10094 15330
= 33864 28911
refl 33863
law 33866
subst 33865 1283 10370 28748 33867
= 33861 18396
refl 33860
law 33870
subst 33869 59 64 10119 33871
subst 33862 33863 33839 33868 33872
spec 33761 1 33767
subst 33859 33860 33839 33873 33874
= 33661 64
refl 33833
law 33877
subst 33876 562 4863 33779 33878
subst 33856 33857 33839 33875 33879
refl 33834
law 33881
subst 33855 33833 33839 33880 33882
subst 33838 33840 33787 33854 33883
refl 33835
law 33885
subst 33837 33834 33787 33884 33886
+ 1 33662
= 33663 33888
+ 1138 33834
refl 33890
law 33891
subst 33889 1138 884 33724 33892
subst 33671 33835 33788 33887 33893
subst 33671 33788 33674 33832 33894
subst 33671 33674 33675 33785 33895
subst 33665 128 17 33670 33896
subst 33655 562 142 33660 33897
mp 33651 33652 33898
intro 33899
mp 33648 4363 33900
intro 33901
gen 33902
mp 131 4363 33903
intro 33904
dne 33905
mp 33644 4363 33906
intro 33907
gen 33908
mp 146 4363 33909
intro 33910
dne 33911
intro 33912
intro 33913
gen 33914
gen 33915
gen 33916
gen 33917
mp 173 33640 33918
intro 33919
+ 12150 1
= 33921 148
imp 33922 89
all 33923
imp 33924 89
+ 1141 1
= 33926 12150
imp 33927 89
all 33928
imp 33929 89
+ 12150 8
= 33931 148
spec 33928 8 4363
+ 1141 18
= 33934 3397
+ 8545 1
= 33934 33936
= 33934 1
+ 5 24521
+ 1 33939
+ 562 128
+ 8545 8506
= 1 33942
= 33942 1
+ 4863 3397
+ 5209 9038
= 33946 1
+ 1 24521
+ 5 33948
spec 32 24521 6090
+ 282 3397
+ 5 33951
+ 599 9038
+ 17 33953
= 33954 25
= 33953 1
+ 1 12150
+ 5 1141
= 33958 8
spec 6013 127 6014
refl 33957
law 33961
subst 33959 12150 24521 33960 33962
+ 606 8
+ 5 2556
= 33964 33965
all 33966
spec 34 282 4363
spec 33967 1 33968
spec 7715 127 33969
subst 33956 33957 33948 33963 33970
refl 33952
law 33972
subst 33955 33951 33948 33971 33973
spec 6067 3397 6071
subst 33947 33952 33949 33974 33975
subst 33947 33949 33940 33950 33976
+ 4863 128
+ 5209 8506
= 33979 6065
refl 33978
law 33981
subst 33980 128 3397 33111 33982
+ 1 8506
= 33942 33984
refl 33941
law 33986
subst 33985 562 4863 33779 33987
subst 33944 33978 33945 33983 33988
subst 33944 33945 33940 33977 33989
subst 33943 33941 33940 33990 33987
+ 24521 13
+ 142 599
+ 33993 5971
= 33994 1
+ 127 5963
+ 142 6050
= 33997 1
+ 127 4863
+ 1 33999
+ 142 5209
+ 5 34001
= 34002 8
+ 142 25
= 34004 33593
spec 7669 5 7670
spec 34005 282 34006
refl 34000
law 34008
subst 34003 33999 33939 34007 34009
spec 8457 4863 28685
subst 33998 34000 33940 34010 34011
+ 282 13
+ 127 34013
+ 599 5971
+ 142 34015
= 34016 143
= 34015 1
+ 1 562
+ 5 8545
= 34020 8
refl 34019
law 34022
subst 34021 562 4863 33779 34023
spec 7715 5 33969
subst 34018 34019 5963 34024 34025
refl 34014
law 34027
subst 34017 34013 5963 34026 34028
+ 33993 1
+ 142 1503
= 34030 34031
spec 7687 282 7688
spec 34032 13 34033
subst 33995 34014 33996 34029 34034
subst 33995 33996 33940 34012 34035
+ 24521 8
+ 33993 18
= 34038 34030
refl 34037
law 34040
subst 34039 8 13 6042 34041
+ 1 18
= 33934 34043
refl 33931
law 34045
subst 34044 12150 24521 33960 34046
subst 33938 34037 33992 34042 34047
subst 33938 33992 33940 34036 34048
subst 33938 33940 33941 33991 34049
subst 33937 128 17 33670 34050
subst 33935 562 142 33660 34051
mp 33932 33933 34052
intro 34053
mp 33930 4363 34054
intro 34055
gen 34056
mp 131 4363 34057
intro 34058
dne 34059
mp 33925 4363 34060
intro 34061
gen 34062
mp 146 4363 34063
intro 34064
dne 34065
intro 34066
intro 34067
gen 34068
gen 34069
gen 34070
gen 34071
mp 160 33920 34072
intro 34073
= 8455 17
spec 16511 8 4363
+ 282 18
= 34077 1
= 34077 13
= 1 25877
subst 34080 8506 127 4363 25995
subst 1838 127 8506 34081 5960
+ 1 9038
+ 25877 5
= 1 34084
= 34084 1
+ 9105 5
= 34087 1
+ 5 7722
spec 32 142 6090
+ 17 562
= 34091 25
spec 7676 1 7677
refl 8456
law 34094
subst 34092 143 7722 34093 34095
+ 9105 1
+ 17 1344
= 34097 34098
spec 6069 142 6070
spec 34099 1 34100
subst 34088 8456 34089 34096 34101
subst 34088 34089 34083 34090 34102
= 34084 13
spec 7676 5 7677
refl 8507
law 34106
subst 34104 8506 9038 34105 34107
subst 34086 33614 34083 34103 34108
subst 34085 8507 34083 34109 34107
+ 142 13
+ 282 5971
= 34112 1
+ 5 25877
= 34114 8
refl 33984
law 34116
subst 34115 8506 9038 34105 34117
spec 7716 1 7717
spec 7668 5 34119
subst 34113 33984 34083 34118 34120
= 34077 1344
refl 8455
law 34123
subst 34122 8 13 6042 34124
subst 34078 34111 34083 34121 34125
subst 34078 34083 8507 34110 34126
subst 34079 8506 127 34082 34127
subst 34078 128 17 33670 34128
mp 34075 34076 34129
intro 34130
mp 16513 4363 34131
intro 34132
gen 34133
mp 131 4363 34134
intro 34135
dne 34136
mp 1329 4363 34137
intro 34138
gen 34139
mp 131 4363 34140
intro 34141
dne 34142
intro 34143
intro 34144
gen 34145
gen 34146
gen 34147
mp 141 34074 34148
intro 34149
= 4647 1
spec 121 0 4363
= 8422 1
subst 34153 5 1 4363 17219
mp 34151 34152 34154
intro 34155
intro 34156
gen 34157
gen 34158
mp 126 34150 34159
intro 34160
= 3469 208
spec 115 51 4363
= 1 6
subst 34164 208 319 19235 33414
subst 19215 319 208 34165 19212
mp 34162 34163 34166
intro 34167
gen 34168
mp 118 34161 34169
intro 34170
spec 110 1 4363
mp 3 34172 16233
intro 34173
gen 34174
mp 113 34171 34175
intro 34176
= 4640 1
spec 105 0 4363
mp 34178 34179 4650
intro 34180
gen 34181
mp 108 34177 34182
intro 34183
* 1 0
= 34185 0
spec 100 0 4363
mul0 1
law 34188
mp 34186 34187 34189
intro 34190
gen 34191
mp 103 34184 34192
intro 34193
spec 95 1 4363
mp 56 34195 9000
intro 34196
gen 34197
mp 98 34194 34198
intro 34199
spec 90 51 4363
mp 53 34201 28378
intro 34202
gen 34203
mp 93 34200 34204
intro 34205
* 69 208
* 17 236
= 34207 34208
imp 84 34209
all 34210
* 59 0
* 5 34185
= 34212 34213
ind 84
* 69 0
= 34216 1
= 4697 70
= 1 16782
refl 34185
law 34220
subst 34219 34185 0 34189 34221
refl 16782
law 34223
subst 34218 0 34185 34222 34224
= 1 4697
mul0 5
law 34227
subst 34226 16782 0 34228 34224
subst 7614 16782 34213 34225 34229
mul0 59
law 34231
subst 34217 0 34213 34230 34232
mp 34214 34215 34233
* 436 6
= 34235 1
+ 82 69
* 436 5
+ 34238 436
= 34239 1
+ 83 69
+ 31273 436
= 34242 1
+ 59 5
* 17 34244
+ 69 17
* 127 34246
= 34247 341
= 1 33009
mulS 5 1
law 34250
refl 236
law 34252
subst 34249 236 34244 34251 34253
refl 34245
law 34255
subst 34248 34244 236 34254 34256
= 1 34247
* 127 2112
+ 31273 341
= 34259 34260
spec 8330 59 8331
spec 34261 5 34262
subst 34258 34245 34241 34263 34256
subst 34243 34245 34208 34257 34264
= 34239 30447
refl 34237
law 34267
subst 34266 82 83 4363 34268
subst 34240 34241 34208 34265 34269
mulS 69 1
law 34271
subst 34236 34237 34208 34270 34272
intro 34273
gen 34274
mp 34211 34234 34275
gen 34276
gen 34277
mp 87 34206 34278
intro 34279
* 2654 5
= 34281 1
* 1 18
* 5 2654
= 34284 1
+ 1379 64
+ 10104 10094
= 34287 1
+ 70 64
+ 163 10094
= 34290 11782
spec 66 1 4363
spec 65 5 34292
refl 34289
law 34294
subst 34291 64 59 34293 34295
= 34287 33087
spec 65 17 34292
refl 34286
law 34299
subst 34297 1379 70 34298 34300
subst 34288 34289 77 34296 34301
* 5 128
+ 10104 59
= 34303 34304
spec 73 17 28370
spec 34305 5 34306
subst 34285 34286 77 34302 34307
* 2654 1
* 1 2654
= 34309 34310
spec 66 18 4363
spec 34311 1 34312
subst 34282 34283 77 34308 34313
gen 34314
gen 34315
gen 34316
mp 81 34280 34317
intro 34318
* 17 33212
+ 69 235
= 34320 34321
imp 72 34322
all 34323
* 5 4640
+ 59 16782
= 34325 34326
ind 72
* 17 4647
= 34329 1
= 69 1
+ 59 0
+ 69 0
= 34333 2112
refl 34332
law 34335
subst 34334 0 16782 34229 34336
= 1 34333
add0 59
law 34339
subst 34338 34332 59 34340 34336
subst 34331 34332 34326 34337 34341
= 34329 70
refl 34325
law 34344
subst 34343 4640 1 4650 34345
subst 34330 59 34326 34342 34346
mp 34327 34328 34347
* 127 33227
= 34349 1
* 17 9
* 127 33225
= 34352 1
+ 68 17
* 127 18
+ 34355 127
= 34356 1
+ 71 17
+ 436 163
+ 34359 127
= 34360 1
+ 70 17
+ 69 34362
+ 163 127
+ 436 34364
= 34365 2305
mulS 17 1
law 34367
subst 32930 235 34362 34368 32932
refl 34363
law 34370
subst 34366 34362 235 34369 34371
+ 34359 1
+ 436 11782
= 34373 34374
+ 11739 1
+ 2336 8
= 34376 34377
all 34378
spec 23 69 4363
spec 34379 70 34380
spec 34375 17 34381
subst 34361 34363 34321 34372 34382
= 34356 3397
refl 34354
law 34385
subst 34384 68 71 4363 34386
subst 34357 34358 34321 34383 34387
mulS 17 8
law 34389
subst 34353 34354 34321 34388 34390
= 34349 341
refl 34320
law 34393
subst 34392 33212 9 33230 34394
subst 34350 34351 34321 34391 34395
intro 34396
gen 34397
mp 34324 34348 34398
gen 34399
gen 34400
mp 75 34319 34401
intro 34402
= 236 32125
imp 65 34404
all 34405
= 34185 48
ind 65
= 16782 1
= 1 16236
spec 49 1 4363
refl 48
law 34412
subst 34410 48 0 34411 34413
subst 34409 0 48 34414 34189
mp 34407 34408 34415
= 33009 1
= 34246 1
+ 64 5
= 1 20749
spec 62 1 4363
spec 61 5 34421
refl 32125
law 34423
subst 34420 32125 34419 34422 34424
= 34246 42
refl 34244
law 34427
subst 34426 59 64 4363 34428
subst 34418 34419 32125 34425 34429
subst 34417 34244 32125 34430 34251
intro 34431
gen 34432
mp 34406 34416 34433
gen 34434
mp 67 34403 34435
intro 34436
* 6 208
+ 236 208
= 34438 34439
imp 61 34440
all 34441
+ 34185 0
= 32243 34443
ind 61
= 32247 1
+ 16782 0
= 1 34447
add0 34185
law 34449
refl 34443
law 34451
subst 34448 34443 34185 34450 34452
subst 7614 34185 34443 34453 34222
subst 34446 0 34443 34454 32251
mp 34444 34445 34455
* 183 6
= 34457 1
+ 1737 183
= 34459 1
+ 60 6
+ 69 5
+ 34462 183
= 34463 1
+ 60 5
s 34465
+ 34462 17
s 34467
= 34468 1
+ 34244 1
s 34470
+ 34246 5
s 34472
= 34473 1
+ 34244 208
+ 34246 6
= 34476 33439
refl 34475
law 34478
subst 34477 34244 236 34254 34479
= 1 34476
addS 34244 1
law 34482
subst 34481 34475 34471 34483 34479
subst 34474 34475 34439 34480 34484
= 34468 208
+ 34462 1
+ 2112 5
= 34487 34488
+ 532 1
+ 2305 5
= 34490 34491
all 34492
spec 29 59 4363
spec 34493 1 34494
spec 34489 5 34495
refl 34466
law 34497
subst 34486 34465 34470 34496 34498
subst 34469 34471 34439 34485 34499
addS 60 5
law 34501
subst 34464 34466 34439 34500 34502
= 34459 4585
subst 34504 58 60 4363 32371
subst 34460 34461 34439 34503 34505
mulS 6 1
law 34507
subst 34458 32369 34439 34506 34508
intro 34509
gen 34510
mp 34442 34456 34511
gen 34512
mp 63 34437 34513
intro 34514
* 51 208
= 34516 208
imp 56 34517
all 34518
* 51 0
= 34520 0
ind 56
mul0 51
law 34523
mp 34521 34522 34524
* 51 6
= 34526 1
+ 55 51
+ 248 51
= 34529 1
+ 55 0
s 34531
+ 248 0
s 34533
= 34534 1
subst 19228 55 1 4363 19230
= 34534 208
add0 55
law 34538
refl 34532
law 34540
subst 34537 34531 55 34539 34541
subst 34535 19201 208 34536 34542
addS 55 0
law 34544
subst 34530 34532 208 34543 34545
mulS 51 1
law 34547
subst 34527 34528 208 34546 34548
intro 34549
gen 34550
mp 34519 34525 34551
mp 57 34515 34552
intro 34553
= 28318 1
+ 34185 1
+ 16782 5
= 34557 1
= 34557 13
refl 34556
law 34560
subst 34559 34185 0 34189 34561
subst 34558 2 1 16233 34562
mulS 1 0
law 34564
subst 34555 34556 1 34563 34565
gen 34566
mp 54 34554 34567
intro 34568
* 0 208
= 34570 0
imp 49 34571
all 34572
* 0 0
= 34574 0
ind 49
mul0 0
law 34577
mp 34575 34576 34578
* 0 6
= 34580 1
+ 48 0
+ 16236 0
= 34583 1
add0 48
law 34585
subst 34584 48 0 4363 34586
mulS 0 1
law 34588
subst 34581 34582 0 34587 34589
intro 34590
gen 34591
mp 34573 34579 34592
mp 50 34569 34593
intro 34594
= 128 25
imp 34596 10774
= 143 8
imp 34598 12011
all 34599
spec 40 17 4363
spec 34600 5 34601
spec 34597 1 34602
= 150 1
= 17662 1
spec 14 5 19211
subst 34605 13 8 34606 4363
subst 34604 42 8 34607 17696
mp 36 34603 34608
intro 34609
gen 34610
gen 34611
gen 34612
mp 47 34595 34613
intro 34614
+ 17 208
= 34616 33212
imp 34617 37
imp 38 34618
all 34619
= 4647 4640
imp 34621 119
ind 38
subst 34153 4640 1 4650 4363
subst 2351 4647 1 34624 33454
intro 34625
mp 34622 34623 34626
= 33487 9
inj 25 8
law 34629
+ 127 6
= 34631 1
subst 34632 33212 9 33230 4363
= 1 34631
addS 17 1
law 34635
refl 34616
law 34637
subst 34634 34616 33487 34636 34638
subst 33490 34616 9 34633 34639
mp 34628 34630 34640
mp 36 4363 34641
intro 34642
intro 34643
gen 34644
mp 34620 34627 34645
gen 34646
gen 34647
mp 41 34615 34648
intro 34649
+ 127 18
= 34651 1
+ 2654 5
= 34653 1
+ 18204 1
= 34655 28938
spec 6069 17 6070
spec 34656 1 34657
= 34653 13
spec 8417 5 8418
refl 19
law 34661
subst 34659 18 5971 34660 34662
subst 34654 6001 31 34658 34663
= 1 34653
+ 2654 1
= 34666 28937
spec 8509 5 8510
spec 34667 1 34668
subst 34665 19 20 34669 34662
subst 34652 19 31 34664 34670
gen 34671
gen 34672
gen 34673
mp 35 34650 34674
intro 34675
+ 17 13
+ 150 17
= 1 34678
spec 8509 1 8510
spec 6068 5 34680
refl 26
law 34682
subst 34679 26 34677 34681 34683
= 34651 128
refl 20
law 34686
subst 34685 8 13 6042 34687
subst 34652 34677 26 34684 34688
subst 34654 20 26 34689 34669
gen 34690
gen 34691
gen 34692
mp 30 34676 34693
intro 34694
+ 18 208
+ 17 33212
= 34696 34697
imp 21 34698
all 34699
+ 8 0
+ 5 4640
= 34701 34702
ind 21
+ 18 0
= 34705 1
= 18 25
subst 34707 1 4640 4653 12945
add0 8
law 34709
subst 34706 8 34702 34708 34710
mp 34703 34704 34711
+ 2654 6
= 34713 1
s 19
s 34653
= 34716 1
s 20
s 34651
= 34719 1
+ 17 9
+ 127 33225
= 34722 128
refl 34721
law 34724
subst 34723 9 33212 33233 34725
= 1 34722
addS 17 8
law 34728
subst 34727 34721 34718 34729 34725
subst 34720 34721 34697 34726 34730
= 34716 208
refl 34715
law 34733
subst 34732 19 20 4363 34734
subst 34717 34718 34697 34731 34735
addS 18 1
law 34737
subst 34714 34715 34697 34736 34738
intro 34739
gen 34740
mp 34700 34712 34741
gen 34742
gen 34743
mp 24 34695 34744
intro 34745
= 33212 30630
imp 14 34747
all 34748
= 4640 2
ind 14
= 1 18148
refl 2
law 34753
subst 34752 2 1 16233 34754
subst 34151 1 2 34755 4650
mp 34750 34751 34756
s 13
= 1 30633
spec 11 1 4363
spec 10 5 34760
subst 34759 30630 34758 34761 30677
= 33225 208
refl 9
law 34764
subst 34763 8 13 4363 34765
subst 33226 34758 30630 34762 34766
subst 33450 9 30630 34767 33230
intro 34768
gen 34769
mp 34749 34757 34770
gen 34771
mp 16 34746 34772
intro 34773
+ 6 208
s 33212
= 34775 34776
imp 10 34777
all 34778
+ 208 0
= 34780 19216
ind 10
+ 6 0
= 34783 1
subst 33395 1 4640 4653 33414
add0 208
law 34786
subst 34784 208 19216 34785 34787
mp 34781 34782 34788
+ 183 6
= 34790 1
s 7
s 30636
= 34793 1
s 9
s 33225
= 34796 208
refl 34795
law 34798
subst 34797 9 33212 33233 34799
= 34793 208
refl 34792
law 34802
subst 34801 7 9 4363 34803
subst 34794 34795 34776 34800 34804
addS 6 1
law 34806
subst 34791 34792 34776 34805 34807
intro 34808
gen 34809
mp 34779 34789 34810
gen 34811
mp 12 34774 34812
intro 34813
+ 0 208
= 34815 208
imp 3 34816
all 34817
+ 0 0
= 34819 0
ind 3
mp 34820 34821 12941
+ 0 6
= 34823 1
s 2
s 18148
= 34826 208
refl 34825
law 34828
subst 34827 2 1 4363 34829
addS 0 1
law 34831
subst 34824 34825 208 34830 34832
intro 34833
gen 34834
mp 34818 34822 34835
mp 4 34814 34836"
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
noncomputable def part18 := take Peanis.Theory.pa part17.rest 7
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 4
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 2
theorem result20 : part20.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part20.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part17.rest 7 result18
    (link Peanis.Theory.pa target part18.rest 4 result19
    (link Peanis.Theory.pa target part19.rest 2 result20 bodyOk)))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n1 * n0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (n1 * n0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n1 * n0)) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n1 + n7) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n1) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n1 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n1 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n4 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n4) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n1) → False)) → False) → (((n4 = 0) → False) → (((∀ n7 : Nat, (((n1 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → (n3 = (n5 + n0))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n1 * n0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (n1 * n0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n1 * n0)) * n7))) + n2)))))))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n1)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n1 + n7) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n1)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n1 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n1)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1))))) → False) → (n3 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n1)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n1 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n4 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n4))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n1)) → (((n4 = 0) → False) → ((∃ n7 : Nat, ((n1 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n1)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1))))) → False) → (n5 = 0))) → (n3 = (n5 + n0))))))))))))) :=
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
