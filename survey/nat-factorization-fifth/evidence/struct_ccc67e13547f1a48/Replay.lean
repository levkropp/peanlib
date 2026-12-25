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
v n10
v n9
* 44 45
= 43 46
imp 47 7
all 48
imp 49 7
s 11
+ 51 3
* 42 13
s 53
= 52 54
imp 55 7
all 56
imp 57 7
v n4
* 3 54
+ 60 11
= 59 61
imp 62 7
all 63
imp 64 7
imp 65 7
imp 58 66
imp 67 7
* 42 11
s 69
+ 70 3
s 42
* 72 13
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
imp 50 88
all 89
all 90
v n6
s 92
+ 93 3
v n8
v n7
* 95 96
s 97
* 98 11
s 99
= 94 100
imp 101 7
all 102
imp 103 7
* 3 100
+ 105 92
= 5 106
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
imp 41 117
imp 118 7
imp 119 7
all 120
imp 121 7
imp 122 7
all 123
imp 124 7
+ 96 3
= 126 1
imp 127 7
all 128
imp 129 7
= 13 0
imp 130 131
= 59 0
imp 133 131
= 43 45
imp 135 7
all 136
imp 137 7
v n12
* 11 139
s 140
+ 141 3
= 142 74
imp 143 7
all 144
imp 145 7
+ 79 140
= 59 147
imp 148 7
all 149
imp 150 7
imp 151 7
imp 146 152
imp 153 7
imp 68 154
imp 138 155
all 156
all 157
s 13
+ 159 3
s 96
* 161 11
s 162
= 160 163
imp 164 7
all 165
imp 166 7
* 3 163
+ 168 13
= 5 169
imp 170 7
all 171
imp 172 7
imp 173 7
imp 167 174
imp 175 7
imp 176 7
imp 158 177
imp 178 7
imp 179 7
imp 41 180
imp 181 7
imp 182 7
all 183
imp 184 7
imp 185 7
all 186
imp 187 7
* 3 11
v n5
= 189 190
imp 191 7
imp 188 192
imp 193 7
imp 194 7
all 195
imp 196 7
= 4 96
imp 198 7
all 199
imp 200 7
imp 133 7
* 96 3
= 203 11
imp 204 7
all 205
imp 206 7
imp 207 7
imp 202 208
imp 201 209
imp 210 7
imp 197 211
imp 212 7
imp 213 7
imp 134 214
imp 215 7
imp 216 7
imp 132 217
imp 218 7
imp 219 7
all 220
imp 221 7
imp 138 88
all 223
all 224
s 59
+ 226 3
= 227 163
imp 228 7
all 229
imp 230 7
+ 168 59
= 5 232
imp 233 7
all 234
imp 235 7
imp 236 7
imp 231 237
imp 238 7
imp 239 7
imp 225 240
imp 241 7
imp 242 7
imp 41 243
imp 244 7
imp 245 7
all 246
imp 247 7
imp 248 7
all 249
imp 250 7
= 11 0
imp 130 252
= 5 0
imp 254 252
= 43 96
imp 256 7
all 257
imp 258 7
imp 259 155
all 260
all 261
s 190
* 263 11
s 264
= 160 265
imp 266 7
all 267
imp 268 7
* 3 265
+ 270 13
= 5 271
imp 272 7
all 273
imp 274 7
imp 275 7
imp 269 276
imp 277 7
imp 278 7
imp 262 279
imp 280 7
imp 281 7
imp 41 282
imp 283 7
imp 284 7
all 285
imp 286 7
imp 287 7
all 288
imp 289 7
= 189 13
imp 291 7
imp 290 292
imp 293 7
imp 294 7
all 295
imp 296 7
imp 254 7
imp 298 208
imp 201 299
imp 300 7
imp 297 301
imp 302 7
imp 303 7
imp 255 304
imp 305 7
imp 306 7
imp 253 307
imp 308 7
imp 309 7
all 310
imp 311 7
+ 3 59
= 5 313
imp 312 314
imp 251 315
imp 222 316
imp 125 317
all 318
all 319
all 320
all 321
imp 26 322
all 323
all 324"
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
+ 777 1
= 3707 51
imp 3708 89
all 3709
imp 3710 89
imp 3711 1233
v n13
* 5 3713
s 3714
+ 3715 1
= 3716 288
imp 3717 89
all 3718
imp 3719 89
+ 293 3714
= 142 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3720 3726
imp 3727 89
imp 281 3728
imp 1180 3729
all 3730
all 3731
imp 3732 1367
imp 3733 89
imp 3734 89
imp 262 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 1848
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
= 247 777
imp 3749 89
all 3750
imp 3751 89
* 777 1
= 3753 5
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 1854 3758
imp 3752 3759
imp 3760 89
imp 3748 3761
imp 3762 89
imp 3763 89
imp 1881 3764
imp 3765 89
imp 3766 89
imp 3712 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 2553 3772
imp 2553 89
imp 3774 1415
imp 3775 89
imp 3773 3776
imp 3777 89
imp 3778 89
imp 2898 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
* 1511 1249
= 184 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 1752
all 3790
all 3791
s 3615
* 3793 5
s 3794
= 752 3795
imp 3796 89
all 3797
imp 3798 89
* 1 3795
+ 3800 127
= 17 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3799 3806
imp 3807 89
imp 3808 89
imp 3792 3809
imp 3810 89
imp 3811 89
imp 262 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3711 1509
imp 2867 3729
all 3822
all 3823
imp 3824 2887
imp 3825 89
imp 3826 89
imp 262 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 1848
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 3761
imp 3841 89
imp 3842 89
imp 2907 3843
imp 3844 89
imp 3845 89
imp 3821 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 2553 3851
imp 3774 1350
imp 3853 89
imp 3852 3854
imp 3855 89
imp 3856 89
imp 3820 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
* 2563 1511
= 184 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 1752
all 3868
all 3869
s 3105
* 3871 5
s 3872
= 752 3873
imp 3874 89
all 3875
imp 3876 89
* 1 3873
+ 3878 127
= 17 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3877 3884
imp 3885 89
imp 3886 89
imp 3870 3887
imp 3888 89
imp 3889 89
imp 262 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
= 59 810
imp 3899 89
all 3900
imp 3901 89
= 1 777
imp 1664 3903
imp 3902 3904
all 3905
imp 3906 89
imp 3752 3907
imp 3908 89
+ 810 1
= 3910 51
imp 3911 89
all 3912
imp 3913 89
imp 3914 2554
imp 1415 2554
= 184 1511
imp 3917 89
all 3918
imp 3919 89
v n14
* 5 3921
s 3922
+ 3923 1
= 3924 288
imp 3925 89
all 3926
imp 3927 89
+ 293 3922
= 142 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3928 3934
imp 3935 89
imp 281 3936
imp 3920 3937
all 3938
all 3939
* 3479 5
s 3941
= 752 3942
imp 3943 89
all 3944
imp 3945 89
* 1 3942
+ 3947 127
= 17 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
imp 3946 3953
imp 3954 89
imp 3955 89
imp 3940 3956
imp 3957 89
imp 3958 89
imp 262 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 1848
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
= 247 810
imp 3973 89
all 3974
imp 3975 89
* 810 1
= 3977 5
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 1854 3982
imp 3976 3983
imp 3984 89
imp 3972 3985
imp 3986 89
imp 3987 89
imp 3916 3988
imp 3989 89
imp 3990 89
imp 3915 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3909 3996
imp 3909 89
imp 3998 1509
imp 3999 89
imp 3997 4000
imp 4001 89
imp 4002 89
imp 3898 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 3920 1752
all 4009
all 4010
imp 4011 3956
imp 4012 89
imp 4013 89
imp 262 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 3914 1233
imp 1180 3937
all 4024
all 4025
imp 4026 1367
imp 4027 89
imp 4028 89
imp 262 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 1848
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 3985
imp 4043 89
imp 4044 89
imp 1881 4045
imp 4046 89
imp 4047 89
imp 4023 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 3909 4053
imp 3998 1415
imp 4055 89
imp 4054 4056
imp 4057 89
imp 4058 89
imp 4022 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
+ 1 282
= 127 4065
imp 4064 4066
imp 4008 4067
* 3713 2563
= 184 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 1752
all 4074
all 4075
s 3785
* 4077 5
s 4078
= 752 4079
imp 4080 89
all 4081
imp 4082 89
* 1 4079
+ 4084 127
= 17 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 4083 4090
imp 4091 89
imp 4092 89
imp 4076 4093
imp 4094 89
imp 4095 89
imp 262 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
= 59 1249
imp 4105 89
all 4106
imp 4107 89
= 1 810
imp 1664 4109
imp 4108 4110
all 4111
imp 4112 89
imp 3976 4113
imp 4114 89
+ 1249 1
= 4116 51
imp 4117 89
all 4118
imp 4119 89
imp 4120 1350
v n15
* 5 4122
s 4123
+ 4124 1
= 4125 288
imp 4126 89
all 4127
imp 4128 89
+ 293 4123
= 142 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4129 4135
imp 4136 89
imp 281 4137
imp 1292 4138
all 4139
all 4140
imp 4141 1312
imp 4142 89
imp 4143 89
imp 262 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 1848
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
= 247 1249
imp 4158 89
all 4159
imp 4160 89
* 1249 1
= 4162 5
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 1854 4167
imp 4161 4168
imp 4169 89
imp 4157 4170
imp 4171 89
imp 4172 89
imp 1846 4173
imp 4174 89
imp 4175 89
imp 4121 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4115 4181
imp 4115 89
imp 4183 1233
imp 4184 89
imp 4182 4185
imp 4186 89
imp 4187 89
imp 4104 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
= 184 2563
imp 4194 89
all 4195
imp 4196 89
imp 4197 1752
all 4198
all 4199
* 2953 5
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
imp 4200 4216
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
imp 4120 1233
imp 1180 4138
all 4229
all 4230
imp 4231 1367
imp 4232 89
imp 4233 89
imp 262 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 1848
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 4170
imp 4248 89
imp 4249 89
imp 1881 4250
imp 4251 89
imp 4252 89
imp 4228 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4115 4258
imp 4183 1415
imp 4260 89
imp 4259 4261
imp 4262 89
imp 4263 89
imp 4227 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
+ 1 599
= 5 4270
imp 4269 4271
imp 4193 4272
all 4273
* 3921 777
= 184 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 1752
all 4280
all 4281
* 2563 599
s 4283
* 4284 5
s 4285
= 752 4286
imp 4287 89
all 4288
imp 4289 89
* 1 4286
+ 4291 127
= 17 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4290 4297
imp 4298 89
imp 4299 89
imp 4282 4300
imp 4301 89
imp 4302 89
imp 262 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
= 59 1511
imp 4312 89
all 4313
imp 4314 89
= 1 1249
imp 1664 4316
imp 4315 4317
all 4318
imp 4319 89
imp 4161 4320
imp 4321 89
+ 1511 1
= 4323 51
imp 4324 89
all 4325
imp 4326 89
imp 4327 1350
v n16
* 5 4329
s 4330
+ 4331 1
= 4332 288
imp 4333 89
all 4334
imp 4335 89
+ 293 4330
= 142 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4336 4342
imp 4343 89
imp 281 4344
imp 1292 4345
all 4346
all 4347
imp 4348 1312
imp 4349 89
imp 4350 89
imp 262 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 1848
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
= 247 1511
imp 4365 89
all 4366
imp 4367 89
* 1511 1
= 4369 5
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 1854 4374
imp 4368 4375
imp 4376 89
imp 4364 4377
imp 4378 89
imp 4379 89
imp 1846 4380
imp 4381 89
imp 4382 89
imp 4328 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4322 4388
imp 4322 89
imp 4390 1233
imp 4391 89
imp 4389 4392
imp 4393 89
imp 4394 89
imp 4311 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4327 1233
imp 1180 4345
all 4402
all 4403
imp 4404 1367
imp 4405 89
imp 4406 89
imp 262 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 1848
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 4377
imp 4421 89
imp 4422 89
imp 1881 4423
imp 4424 89
imp 4425 89
imp 4401 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4322 4431
imp 4390 1415
imp 4433 89
imp 4432 4434
imp 4435 89
imp 4436 89
imp 2053 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 3699
imp 4400 4443
all 4444
all 4445
hyp
spec 3705 282 4447
mp 2833 4448 4447
spec 4446 142 4449
spec 4274 17 4450
spec 4068 1 4451
+ 876 1
= 4453 3181
imp 4454 89
all 4455
imp 4456 89
+ 3186 599
= 17 4458
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 4457 4463
imp 4464 89
imp 4465 89
imp 3178 4466
imp 4467 89
imp 4468 89
imp 262 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 2593 1588
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 2645
imp 4483 89
imp 4484 89
imp 1510 4485
imp 4486 89
imp 4487 89
imp 2561 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 2833 4493
imp 4494 2837
imp 4495 89
imp 4496 89
imp 4477 4497
imp 4498 89
spec 3860 127 4447
mp 4477 4447 4447
intro 4447
mp 4494 4447 4502
mp 2833 4447 4447
intro 4504
dne 4505
intro 4506
mp 2836 4503 4507
intro 4508
mp 4496 4501 4509
intro 4510
mp 4499 4500 4511
intro 4512
mp 3862 4452 4513
= 649 1298
imp 4515 89
all 4516
imp 4517 89
+ 1303 142
= 17 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 4518 4524
imp 4525 89
imp 4526 89
imp 1826 4527
imp 4528 89
imp 4529 89
imp 262 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 2793 1418
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 1234 2642
imp 2542 4544
imp 4545 89
imp 4543 4546
imp 4547 89
imp 4548 89
imp 1417 4549
imp 4550 89
imp 4551 89
imp 2779 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 2833 4557
imp 4558 2847
imp 4559 89
imp 4560 89
imp 4538 4561
imp 4562 89
spec 3782 5 4447
mp 4538 4447 4447
mp 4558 4447 4502
mp 2846 4566 4507
intro 4567
mp 4560 4565 4568
intro 4569
mp 4563 4564 4570
intro 4571
mp 3784 4514 4572
intro 4573
intro 4574
intro 4575
intro 4576
gen 4577
gen 4578
gen 4579
gen 4580
intro 4581
gen 4582
gen 4583
intro 4584
* 810 2871
= 184 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 1752
all 4591
all 4592
* 606 876
s 4594
* 4595 5
s 4596
= 752 4597
imp 4598 89
all 4599
imp 4600 89
* 1 4597
+ 4602 127
= 17 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4601 4608
imp 4609 89
imp 4610 89
imp 4593 4611
imp 4612 89
imp 4613 89
imp 262 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 3010
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
= 184 2871
imp 4628 89
all 4629
imp 4630 89
imp 4631 1752
all 4632
all 4633
s 876
* 4635 5
s 4636
= 752 4637
imp 4638 89
all 4639
imp 4640 89
* 1 4637
+ 4642 127
= 17 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4641 4648
imp 4649 89
imp 4650 89
imp 4634 4651
imp 4652 89
imp 4653 89
imp 262 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 3693
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
+ 1 183
= 5 4668
imp 4667 4669
imp 4627 4670
all 4671
all 4672
imp 3703 4673
all 4674
* 777 0
= 184 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 1752
all 4681
all 4682
* 599 0
s 4684
* 4685 5
s 4686
= 752 4687
imp 4688 89
all 4689
imp 4690 89
* 1 4687
+ 4692 127
= 17 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4691 4698
imp 4699 89
imp 4700 89
imp 4683 4701
imp 4702 89
imp 4703 89
imp 262 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 1875
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 1766 1903
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
+ 1 0
= 5 4723
imp 4722 4724
imp 4717 4725
all 4726
all 4727
ind 3703
+ 5 0
= 1 4730
add0 1
law 4732
refl 4723
law 4734
subst 4731 4723 1 4733 4735
imp 1766 1875
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 1766 2947
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 1766 3693
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 2351
imp 4746 4752
imp 1766 3166
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 1766 3226
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 119
imp 4758 4764
all 4765
imp 4722 119
imp 4741 4767
all 4768
all 4769
spec 1913 0 4447
spec 4770 17 4771
spec 4766 5 4772
spec 4753 1 4773
imp 1939 2947
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
* 17 0
mul0 17
law 4781
subst 4779 4780 0 4782 4447
mp 4741 4774 4783
mp 4722 4784 4447
subst 2351 1 4723 4736 4785
intro 4786
intro 4787
gen 4788
gen 4789
mp 4728 4729 4790
imp 3231 89
all 4792
imp 3820 2076
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
spec 2085 436 4447
spec 4801 127 4802
+ 5 386
= 17 4804
imp 3784 89
all 4806
imp 4022 2076
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
spec 2085 127 4447
spec 4815 142 4816
+ 17 648
= 127 4818
imp 3711 1415
= 876 0
imp 4821 1415
imp 1011 3729
all 4823
all 4824
imp 4825 1046
imp 4826 89
imp 4827 89
imp 262 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
= 64 1296
imp 4837 89
imp 4836 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4821 89
imp 4844 3758
imp 3752 4845
imp 4846 89
imp 4843 4847
imp 4848 89
imp 4849 89
imp 4822 4850
imp 4851 89
imp 4852 89
imp 4820 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 2553 4858
imp 3774 206
imp 4860 89
imp 4859 4861
imp 4862 89
imp 4863 89
all 4864
= 1296 0
imp 4866 1415
= 64 2871
imp 4868 89
imp 1057 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4866 89
imp 4875 1482
imp 1480 4876
imp 4877 89
imp 4874 4878
imp 4879 89
imp 4880 89
imp 4867 4881
imp 4882 89
imp 4883 89
imp 1467 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 2009 4889
imp 4890 2032
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
spec 2038 648 4447
spec 4895 282 4896
+ 127 650
= 142 4898
= 282 1
+ 25 51
+ 13 51
+ 142 876
= 4902 4903
+ 5 282
imp 3914 1350
imp 1292 3937
all 4907
all 4908
imp 4909 1312
imp 4910 89
imp 4911 89
imp 262 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 1848
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 3985
imp 4926 89
imp 4927 89
imp 1846 4928
imp 4929 89
imp 4930 89
imp 4906 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 3909 4936
imp 3998 1233
imp 4938 89
imp 4937 4939
imp 4940 89
imp 4941 89
imp 4022 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 3914 1509
imp 2867 3937
all 4949
all 4950
imp 4951 2887
imp 4952 89
imp 4953 89
imp 262 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 1848
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 3985
imp 4968 89
imp 4969 89
imp 2907 4970
imp 4971 89
imp 4972 89
imp 4948 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 3909 4978
imp 3998 1350
imp 4980 89
imp 4979 4981
imp 4982 89
imp 4983 89
imp 3898 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4120 2554
imp 3920 4138
all 4991
all 4992
imp 4993 3956
imp 4994 89
imp 4995 89
imp 262 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 1848
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 4170
imp 5010 89
imp 5011 89
imp 3916 5012
imp 5013 89
imp 5014 89
imp 4990 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 4115 5020
imp 4183 1509
imp 5022 89
imp 5021 5023
imp 5024 89
imp 5025 89
imp 4104 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
= 127 4270
imp 4269 5032
imp 5031 5033
* 3921 3713
= 184 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 1752
all 5040
all 5041
s 3863
* 5043 5
s 5044
= 752 5045
imp 5046 89
all 5047
imp 5048 89
* 1 5045
+ 5050 127
= 17 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5049 5056
imp 5057 89
imp 5058 89
imp 5042 5059
imp 5060 89
imp 5061 89
imp 262 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 4395
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
= 184 3713
imp 5076 89
all 5077
imp 5078 89
imp 5079 1752
all 5080
all 5081
s 1511
* 5083 5
s 5084
= 752 5085
imp 5086 89
all 5087
imp 5088 89
* 1 5085
+ 5090 127
= 17 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5089 5096
imp 5097 89
imp 5098 89
imp 5082 5099
imp 5100 89
imp 5101 89
imp 262 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 4437
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
+ 1 606
= 5 5116
imp 5115 5117
imp 5075 5118
all 5119
spec 5120 17 4447
spec 5034 5 5121
mp 4989 5122 4447
mp 4947 5123 4447
refl 17
law 5125
subst 1665 17 4905 5124 5126
+ 17 599
+ 5128 5
+ 5129 51
+ 1 876
= 5130 5131
= 184 5083
imp 5133 89
all 5134
imp 5135 89
imp 5136 1752
all 5137
all 5138
s 3479
* 5140 5
s 5141
= 752 5142
imp 5143 89
all 5144
imp 5145 89
* 1 5142
+ 5147 127
= 17 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5146 5153
imp 5154 89
imp 5155 89
imp 5139 5156
imp 5157 89
imp 5158 89
imp 262 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 4003
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 4120 1509
imp 2867 4138
all 5174
all 5175
imp 5176 2887
imp 5177 89
imp 5178 89
imp 262 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 1848
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 4170
imp 5193 89
imp 5194 89
imp 2907 5195
imp 5196 89
imp 5197 89
imp 5173 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 4115 5203
imp 4183 1350
imp 5205 89
imp 5204 5206
imp 5207 89
imp 5208 89
imp 4227 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
s 2563
= 184 5215
imp 5216 89
all 5217
imp 5218 89
imp 5219 1752
all 5220
all 5221
s 2953
* 5223 5
s 5224
= 752 5225
imp 5226 89
all 5227
imp 5228 89
* 1 5225
+ 5230 127
= 17 5231
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 5229 5236
imp 5237 89
imp 5238 89
imp 5222 5239
imp 5240 89
imp 5241 89
imp 262 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
= 599 0
imp 4120 5251
imp 1415 5251
imp 4197 4138
all 5254
all 5255
imp 5256 4216
imp 5257 89
imp 5258 89
imp 262 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 1848
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 4170
imp 5273 89
imp 5274 89
imp 5253 5275
imp 5276 89
imp 5277 89
imp 5252 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 4115 5283
imp 4183 2554
imp 5285 89
imp 5284 5286
imp 5287 89
imp 5288 89
imp 5250 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 3914 1415
imp 1011 3937
all 5296
all 5297
imp 5298 1046
imp 5299 89
imp 5300 89
imp 262 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 4869
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 4875 3982
imp 3976 5315
imp 5316 89
imp 5314 5317
imp 5318 89
imp 5319 89
imp 4867 5320
imp 5321 89
imp 5322 89
imp 5295 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 3909 5328
imp 3998 206
imp 5330 89
imp 5329 5331
imp 5332 89
= 142 25
imp 5333 5334
imp 5294 5335
imp 5214 5336
imp 4327 2554
imp 3920 4345
all 5339
all 5340
imp 5341 3956
imp 5342 89
imp 5343 89
imp 262 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 1848
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5357 4377
imp 5358 89
imp 5359 89
imp 3916 5360
imp 5361 89
imp 5362 89
imp 5338 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 4322 5368
imp 4390 1509
imp 5370 89
imp 5369 5371
imp 5372 89
imp 5373 89
imp 5110 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
s 3713
= 184 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 1752
all 5385
all 5386
s 5083
* 5388 5
s 5389
= 752 5390
imp 5391 89
all 5392
imp 5393 89
* 1 5390
+ 5395 127
= 17 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5394 5401
imp 5402 89
imp 5403 89
imp 5387 5404
imp 5405 89
imp 5406 89
imp 262 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 4395
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 4120 1415
= 2871 0
imp 5422 1415
imp 1011 4138
all 5424
all 5425
imp 5426 1046
imp 5427 89
imp 5428 89
imp 262 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
= 64 3479
imp 5438 89
imp 5437 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5422 89
imp 5445 4167
imp 4161 5446
imp 5447 89
imp 5444 5448
imp 5449 89
imp 5450 89
imp 5423 5451
imp 5452 89
imp 5453 89
imp 5421 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 4115 5459
imp 4183 206
imp 5461 89
imp 5460 5462
imp 5463 89
= 5 128
imp 5464 5465
imp 5420 5466
imp 5379 5467
all 5468
= 184 3921
imp 5470 89
all 5471
imp 5472 89
imp 5473 1752
all 5474
all 5475
* 5215 5
s 5477
= 752 5478
imp 5479 89
all 5480
imp 5481 89
* 1 5478
+ 5483 127
= 17 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 5482 5489
imp 5490 89
imp 5491 89
imp 5476 5492
imp 5493 89
imp 5494 89
imp 262 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
= 59 2563
imp 5504 89
all 5505
imp 5506 89
= 1 1511
imp 1664 5508
imp 5507 5509
all 5510
imp 5511 89
imp 4368 5512
imp 5513 89
+ 2563 1
= 5515 51
imp 5516 89
all 5517
imp 5518 89
imp 5519 1509
v n17
* 5 5521
s 5522
+ 5523 1
= 5524 288
imp 5525 89
all 5526
imp 5527 89
+ 293 5522
= 142 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5528 5534
imp 5535 89
imp 281 5536
imp 2867 5537
all 5538
all 5539
imp 5540 2887
imp 5541 89
imp 5542 89
imp 262 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 1848
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
= 247 2563
imp 5557 89
all 5558
imp 5559 89
* 2563 1
= 5561 5
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 1854 5566
imp 5560 5567
imp 5568 89
imp 5556 5569
imp 5570 89
imp 5571 89
imp 2907 5572
imp 5573 89
imp 5574 89
imp 5520 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5514 5580
imp 5514 89
imp 5582 1350
imp 5583 89
imp 5581 5584
imp 5585 89
imp 5586 89
imp 5503 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
s 3921
= 184 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 1752
all 5598
all 5599
s 5215
* 5601 5
s 5602
= 752 5603
imp 5604 89
all 5605
imp 5606 89
* 1 5603
+ 5608 127
= 17 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5607 5614
imp 5615 89
imp 5616 89
imp 5600 5617
imp 5618 89
imp 5619 89
imp 262 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5519 1350
imp 1292 5537
all 5630
all 5631
imp 5632 1312
imp 5633 89
imp 5634 89
imp 262 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 1848
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 5569
imp 5649 89
imp 5650 89
imp 1846 5651
imp 5652 89
imp 5653 89
imp 5629 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5514 5659
imp 5582 1233
imp 5661 89
imp 5660 5662
imp 5663 89
imp 5664 89
imp 5628 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 4327 1415
= 3479 0
imp 5672 1415
imp 1011 4345
all 5674
all 5675
imp 5676 1046
imp 5677 89
imp 5678 89
imp 262 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
= 64 2953
imp 5688 89
imp 5687 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5672 89
imp 5695 4374
imp 4368 5696
imp 5697 89
imp 5694 5698
imp 5699 89
imp 5700 89
imp 5673 5701
imp 5702 89
imp 5703 89
imp 5671 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 4322 5709
imp 4390 206
imp 5711 89
imp 5710 5712
imp 5713 89
imp 5714 3045
imp 5670 5715
imp 5592 5716
all 5717
all 5718
= 184 4122
imp 5720 89
all 5721
imp 5722 89
imp 5723 1752
all 5724
all 5725
* 5380 5
s 5727
= 752 5728
imp 5729 89
all 5730
imp 5731 89
* 1 5728
+ 5733 127
= 17 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5732 5739
imp 5740 89
imp 5741 89
imp 5726 5742
imp 5743 89
imp 5744 89
imp 262 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 2947
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
s 4122
= 184 5759
imp 5760 89
all 5761
imp 5762 89
imp 5763 1752
all 5764
all 5765
s 5380
* 5767 5
s 5768
= 752 5769
imp 5770 89
all 5771
imp 5772 89
* 1 5769
+ 5774 127
= 17 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5773 5780
imp 5781 89
imp 5782 89
imp 5766 5783
imp 5784 89
imp 5785 89
imp 262 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 3010
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
= 2953 0
imp 5800 1415
= 64 5083
imp 5802 89
imp 1279 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5800 89
imp 5809 1288
imp 1248 5810
imp 5811 89
imp 5808 5812
imp 5813 89
imp 5814 89
imp 5801 5815
imp 5816 89
imp 5817 89
imp 1640 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 1844 5823
imp 5824 3042
imp 5825 89
imp 5826 3045
imp 5799 5827
imp 5758 5828
all 5829
all 5830
all 5831
spec 3052 282 4447
spec 5832 599 5833
spec 5719 5 5834
spec 5469 127 5835
spec 5337 1 5836
mp 4947 5837 4447
mp 5172 5838 4447
mp 4863 5839 4447
refl 127
law 5841
subst 1838 127 8 5840 5842
= 5130 1
+ 1 4905
+ 51 5845
+ 8 650
+ 18 876
= 1 5848
= 5848 1
+ 51 282
+ 13 5851
+ 5 17
+ 51 599
+ 5853 5854
= 5855 1
+ 51 4905
+ 1 5857
+ 5 319
+ 51 8
= 5859 5860
spec 34 1 4447
spec 33 51 5862
spec 5861 4905 5863
+ 5 5851
+ 1 5865
+ 17 5854
+ 5 5867
= 5868 8
+ 17 319
+ 51 25
= 5870 5871
+ 127 8
+ 5 128
= 5873 5874
all 5875
spec 34 5 4447
spec 5876 51 5877
spec 5872 282 5878
refl 5866
law 5880
subst 5869 5865 5857 5879 5881
+ 5853 1
= 5883 31
spec 23 1 4447
spec 22 5 5885
spec 5884 5851 5886
subst 5856 5866 5858 5882 5887
subst 5856 5858 5846 5864 5888
+ 13 650
+ 5853 876
= 5891 5883
= 876 1
+ 282 51
= 1503 4270
spec 15 282 4447
spec 5895 51 5896
+ 599 51
= 1 5898
= 5898 1
+ 282 0
s 5901
+ 599 0
s 5903
= 5904 208
add0 282
law 5906
refl 5902
law 5908
subst 5905 5901 282 5907 5909
addS 282 0
law 5911
subst 5900 5902 650 5910 5912
refl 5894
law 5914
subst 5899 5894 650 5913 5915
subst 5893 5894 5851 5897 5916
refl 5890
law 5918
subst 5892 650 5851 5917 5919
= 5848 5131
= 25 42
spec 15 5 4447
spec 5922 1 5923
refl 5847
law 5925
subst 5921 8 13 5924 5926
subst 5850 5890 5852 5920 5927
subst 5850 5852 5846 5889 5928
subst 5849 5847 5846 5929 5926
+ 5845 51
+ 5 5128
+ 5932 51
= 5933 1
+ 4905 51
+ 1 5935
+ 5128 51
+ 5 5937
= 5938 8
= 5937 1
+ 5 5894
+ 17 5898
= 5942 25
refl 5941
law 5944
subst 5943 5894 5851 5897 5945
+ 5128 1
+ 17 1503
= 5947 5948
= 174 5873
all 5950
spec 23 5 4447
spec 5951 282 5952
spec 5949 51 5953
subst 5940 5941 5865 5946 5954
subst 5940 5865 5857 5879 5955
refl 5936
law 5957
subst 5939 5935 5857 5956 5958
+ 5932 1
+ 5 5947
= 5960 5961
spec 22 4905 5885
spec 5962 51 5963
subst 5934 5936 5858 5959 5964
subst 5934 5858 5846 5864 5965
= 5130 3469
+ 4905 1
= 5129 1
+ 5 4065
spec 5876 1 5877
spec 32 282 5971
+ 5 1344
+ 599 5
+ 17 5974
= 5975 25
spec 5895 1 5896
refl 5973
law 5978
subst 5976 1344 4065 5977 5979
spec 5949 1 5953
subst 5969 5973 5970 5980 5981
subst 5969 5970 5845 5972 5982
+ 5968 51
refl 5984
law 5985
subst 5967 5968 5845 5983 5986
subst 5844 5931 5846 5966 5987
subst 5844 5846 5847 5930 5988
subst 5132 8 127 5843 5989
subst 4904 4905 17 5127 5990
* 2563 5083
= 184 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 1752
all 5997
all 5998
s 3480
* 6000 5
s 6001
= 752 6002
imp 6003 89
all 6004
imp 6005 89
* 1 6002
+ 6007 127
= 17 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6006 6013
imp 6014 89
imp 6015 89
imp 5999 6016
imp 6017 89
imp 6018 89
imp 262 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 3914 5251
imp 4197 3937
all 6029
all 6030
imp 6031 4216
imp 6032 89
imp 6033 89
imp 262 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 1848
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 3985
imp 6048 89
imp 6049 89
imp 5253 6050
imp 6051 89
imp 6052 89
imp 6028 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 3909 6058
imp 3998 2554
imp 6060 89
imp 6059 6061
imp 6062 89
imp 6063 89
imp 6027 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
* 3713 5215
= 184 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 1752
all 6075
all 6076
* 1511 2953
s 6078
* 6079 5
s 6080
= 752 6081
imp 6082 89
all 6083
imp 6084 89
* 1 6081
+ 6086 127
= 17 6087
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 6085 6092
imp 6093 89
imp 6094 89
imp 6077 6095
imp 6096 89
imp 6097 89
imp 262 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
= 606 0
imp 4120 6107
imp 1415 6107
imp 5079 4138
all 6110
all 6111
imp 6112 5099
imp 6113 89
imp 6114 89
imp 262 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 1848
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 6128 4170
imp 6129 89
imp 6130 89
imp 6109 6131
imp 6132 89
imp 6133 89
imp 6108 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 4115 6139
imp 4183 5251
imp 6141 89
imp 6140 6142
imp 6143 89
imp 6144 89
imp 6106 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
+ 128 51
= 282 6151
imp 5333 6152
imp 5031 6153
imp 6150 6154
* 3921 5380
= 184 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 1752
all 6161
all 6162
s 5992
* 6164 5
s 6165
= 752 6166
imp 6167 89
all 6168
imp 6169 89
* 1 6166
+ 6171 127
= 17 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6170 6177
imp 6178 89
imp 6179 89
imp 6163 6180
imp 6181 89
imp 6182 89
imp 262 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
all 6189
imp 6190 89
= 777 0
imp 4327 6192
imp 1415 6192
imp 5473 4345
all 6195
all 6196
imp 6197 5492
imp 6198 89
imp 6199 89
imp 262 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 1848
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 6213 4377
imp 6214 89
imp 6215 89
imp 6194 6216
imp 6217 89
imp 6218 89
imp 6193 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 4322 6224
imp 4390 6107
imp 6226 89
imp 6225 6227
imp 6228 89
imp 6229 89
imp 6191 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
= 599 3593
imp 5464 6236
imp 5075 6237
imp 6235 6238
all 6239
* 4122 5593
= 184 6241
imp 6242 89
all 6243
imp 6244 89
imp 6245 1752
all 6246
all 6247
s 6070
* 6249 5
s 6250
= 752 6251
imp 6252 89
all 6253
imp 6254 89
* 1 6251
+ 6256 127
= 17 6257
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 6255 6262
imp 6263 89
imp 6264 89
imp 6248 6265
imp 6266 89
imp 6267 89
imp 262 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 5587
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
* 4122 3921
= 184 6282
imp 6283 89
all 6284
imp 6285 89
imp 6286 1752
all 6287
all 6288
s 4069
* 6290 5
s 6291
= 752 6292
imp 6293 89
all 6294
imp 6295 89
* 1 6292
+ 6297 127
= 17 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6296 6303
imp 6304 89
imp 6305 89
imp 6289 6306
imp 6307 89
imp 6308 89
imp 262 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 5665
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 5714 3594
imp 6322 6323
imp 6281 6324
all 6325
all 6326
* 4329 3479
= 184 6328
imp 6329 89
all 6330
imp 6331 89
imp 6332 1752
all 6333
all 6334
* 3921 1296
s 6336
* 6337 5
s 6338
= 752 6339
imp 6340 89
all 6341
imp 6342 89
* 1 6339
+ 6344 127
= 17 6345
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6343 6350
imp 6351 89
imp 6352 89
imp 6335 6353
imp 6354 89
imp 6355 89
imp 262 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
= 59 3713
imp 6365 89
all 6366
imp 6367 89
= 1 2563
imp 1664 6369
imp 6368 6370
all 6371
imp 6372 89
imp 5560 6373
imp 6374 89
+ 3713 1
= 6376 51
imp 6377 89
all 6378
imp 6379 89
imp 6380 1509
v n18
* 5 6382
s 6383
+ 6384 1
= 6385 288
imp 6386 89
all 6387
imp 6388 89
+ 293 6383
= 142 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 6389 6395
imp 6396 89
imp 281 6397
imp 2867 6398
all 6399
all 6400
imp 6401 2887
imp 6402 89
imp 6403 89
imp 262 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 1848
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
= 247 3713
imp 6418 89
all 6419
imp 6420 89
* 3713 1
= 6422 5
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 1854 6427
imp 6421 6428
imp 6429 89
imp 6417 6430
imp 6431 89
imp 6432 89
imp 2907 6433
imp 6434 89
imp 6435 89
imp 6381 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6375 6441
imp 6375 89
imp 6443 1350
imp 6444 89
imp 6442 6445
imp 6446 89
imp 6447 89
imp 6364 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
* 4329 810
= 184 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 1752
all 6459
all 6460
* 3921 606
s 6462
* 6463 5
s 6464
= 752 6465
imp 6466 89
all 6467
imp 6468 89
* 1 6465
+ 6470 127
= 17 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6469 6476
imp 6477 89
imp 6478 89
imp 6461 6479
imp 6480 89
imp 6481 89
imp 262 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6380 1350
imp 1292 6398
all 6492
all 6493
imp 6494 1312
imp 6495 89
imp 6496 89
imp 262 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 1848
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 6430
imp 6511 89
imp 6512 89
imp 1846 6513
imp 6514 89
imp 6515 89
imp 6491 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6375 6521
imp 6443 1233
imp 6523 89
imp 6522 6524
imp 6525 89
imp 6526 89
imp 6490 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 5519 1415
imp 1011 5537
all 6534
all 6535
imp 6536 1046
imp 6537 89
imp 6538 89
imp 262 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 3567
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 3573 5566
imp 5560 6553
imp 6554 89
imp 6552 6555
imp 6556 89
imp 6557 89
imp 3565 6558
imp 6559 89
imp 6560 89
imp 6533 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 5514 6566
imp 5582 206
imp 6568 89
imp 6567 6569
imp 6570 89
imp 6571 3594
imp 6532 6572
imp 6453 6573
all 6574
all 6575
all 6576
imp 3909 6577
spec 3602 599 4447
spec 6578 282 6579
mp 2553 6580 4447
spec 6327 142 6581
spec 6240 17 6582
spec 6155 1 6583
mp 6069 6584 4447
mp 4989 6585 4447
mp 4863 6586 4447
subst 4900 4901 4898 5991 6587
mp 4899 4447 6588
intro 6589
gen 6590
mp 4865 4897 6591
intro 6592
dne 6593
mp 4819 4447 6594
intro 6595
gen 6596
mp 4807 4817 6597
intro 6598
dne 6599
mp 4805 4447 6600
intro 6601
gen 6602
mp 4793 4803 6603
intro 6604
dne 6605
intro 6606
intro 6607
gen 6608
gen 6609
intro 6610
gen 6611
mp 4675 4791 6612
intro 6613
gen 6614
mp 3706 4585 6615
intro 6616
= 282 208
imp 6618 89
all 6619
= 319 282
imp 6621 89
all 6622
imp 6623 89
spec 425 142 4447
= 319 246
imp 6626 89
all 6627
imp 6628 89
imp 3607 332
imp 6629 6630
imp 123 332
imp 328 6632
all 6633
spec 140 51 4447
spec 6634 246 6635
spec 6631 142 6636
spec 117 51 4447
mp 6629 6637 6638
mp 1248 4447 4447
intro 6640
intro 6641
mp 2904 4447 6642
intro 6643
dne 6644
mp 1248 6639 6645
mp 6624 6625 6646
+ 18 51
= 127 6648
+ 3863 606
= 184 6650
imp 6651 89
all 6652
imp 6653 89
imp 6654 1752
all 6655
all 6656
+ 3105 282
s 6658
* 6659 5
s 6660
= 752 6661
imp 6662 89
all 6663
imp 6664 89
* 1 6661
+ 6666 127
= 17 6667
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 6665 6672
imp 6673 89
imp 6674 89
imp 6657 6675
imp 6676 89
imp 6677 89
imp 262 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 4059
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
+ 4069 777
= 184 6694
imp 6695 89
all 6696
imp 6697 89
imp 6698 1752
all 6699
all 6700
+ 3785 599
s 6702
* 6703 5
s 6704
= 752 6705
imp 6706 89
all 6707
imp 6708 89
* 1 6705
+ 6710 127
= 17 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6709 6716
imp 6717 89
imp 6718 89
imp 6701 6719
imp 6720 89
imp 6721 89
imp 262 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 2076
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
+ 2657 1
spec 2085 6739 4447
spec 6738 282 6740
+ 2654 51
= 142 6742
= 3488 0
imp 6744 1415
= 64 4586
imp 6746 89
imp 5309 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6744 89
imp 6753 3982
imp 3976 6754
imp 6755 89
imp 6752 6756
imp 6757 89
imp 6758 89
imp 6745 6759
imp 6760 89
imp 6761 89
imp 5295 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 3909 6767
imp 6768 5331
imp 6769 89
imp 6770 89
all 6771
= 4586 0
imp 6773 1415
= 64 3480
imp 6775 89
imp 1057 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6773 89
imp 6782 1482
imp 1480 6783
imp 6784 89
imp 6781 6785
imp 6786 89
imp 6787 89
imp 6774 6788
imp 6789 89
imp 6790 89
imp 1467 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 2009 6796
imp 6797 2032
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
* 599 650
spec 2038 6803 4447
spec 6802 599 6804
+ 142 127
+ 6806 51
= 282 6807
= 599 1
+ 282 142
+ 6810 51
= 13 6811
imp 4104 5289
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6730 4188
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
+ 5035 810
= 184 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 1752
all 6828
all 6829
s 6650
* 6831 5
s 6832
= 752 6833
imp 6834 89
all 6835
imp 6836 89
* 1 6833
+ 6838 127
= 17 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
imp 6846 89
imp 6830 6847
imp 6848 89
imp 6849 89
imp 262 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 4327 1509
imp 2867 4345
all 6860
all 6861
imp 6862 2887
imp 6863 89
imp 6864 89
imp 262 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 1848
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 4377
imp 6879 89
imp 6880 89
imp 2907 6881
imp 6882 89
imp 6883 89
imp 6859 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 4322 6889
imp 4390 1350
imp 6891 89
imp 6890 6892
imp 6893 89
imp 6894 89
imp 6858 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 5070 4437
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 2351
imp 6900 6906
+ 6282 1249
= 184 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 1752
all 6913
all 6914
s 6694
* 6916 5
s 6917
= 752 6918
imp 6919 89
all 6920
imp 6921 89
* 1 6918
+ 6923 127
= 17 6924
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
imp 6922 6929
imp 6930 89
imp 6931 89
imp 6915 6932
imp 6933 89
imp 6934 89
imp 262 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 5665
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 5519 1233
imp 1180 5537
all 6950
all 6951
imp 6952 1367
imp 6953 89
imp 6954 89
imp 262 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 1848
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 5569
imp 6969 89
imp 6970 89
imp 1881 6971
imp 6972 89
imp 6973 89
imp 6949 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 5514 6979
imp 5582 1415
imp 6981 89
imp 6980 6982
imp 6983 89
imp 6984 89
imp 6317 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 119
imp 6948 6991
all 6992
= 752 777
imp 6994 89
all 6995
imp 6996 89
= 7 810
imp 6998 89
all 6999
imp 7000 89
* 4329 4122
+ 7002 777
= 184 7003
imp 7004 89
all 7005
imp 7006 89
imp 7007 1752
all 7008
all 7009
+ 5035 599
s 7011
* 7012 5
s 7013
= 752 7014
imp 7015 89
all 7016
imp 7017 89
* 1 7014
+ 7019 127
= 17 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7018 7025
imp 7026 89
imp 7027 89
imp 7010 7028
imp 7029 89
imp 7030 89
imp 262 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 6527
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
= 184 7002
imp 7045 89
all 7046
imp 7047 89
imp 7048 1752
all 7049
all 7050
s 5035
* 7052 5
s 7053
= 752 7054
imp 7055 89
all 7056
imp 7057 89
* 1 7054
+ 7059 127
= 17 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 7058 7065
imp 7066 89
imp 7067 89
imp 7051 7068
imp 7069 89
imp 7070 89
imp 262 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 6380 1233
imp 1180 6398
all 7081
all 7082
imp 7083 1367
imp 7084 89
imp 7085 89
imp 262 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 1848
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 6430
imp 7100 89
imp 7101 89
imp 1881 7102
imp 7103 89
imp 7104 89
imp 7080 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 6375 7110
imp 6443 1415
imp 7112 89
imp 7111 7113
imp 7114 89
imp 7115 89
imp 7079 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7121 119
imp 7044 7122
all 7123
all 7124
imp 7001 7125
= 7 1249
imp 7127 89
all 7128
imp 7129 89
* 5521 810
+ 7131 777
= 184 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 1752
all 7137
all 7138
* 4122 606
+ 7140 599
s 7141
* 7142 5
s 7143
= 752 7144
imp 7145 89
all 7146
imp 7147 89
* 1 7144
+ 7149 127
= 17 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7148 7155
imp 7156 89
imp 7157 89
imp 7139 7158
imp 7159 89
imp 7160 89
imp 262 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
= 59 3921
imp 7170 89
all 7171
imp 7172 89
= 1 3713
imp 1664 7174
imp 7173 7175
all 7176
imp 7177 89
imp 6421 7178
imp 7179 89
+ 3921 1
= 7181 51
imp 7182 89
all 7183
imp 7184 89
imp 7185 1350
v n19
* 5 7187
s 7188
+ 7189 1
= 7190 288
imp 7191 89
all 7192
imp 7193 89
+ 293 7188
= 142 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
imp 7194 7200
imp 7201 89
imp 281 7202
imp 1292 7203
all 7204
all 7205
imp 7206 1312
imp 7207 89
imp 7208 89
imp 262 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 1848
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
= 247 3921
imp 7223 89
all 7224
imp 7225 89
* 3921 1
= 7227 5
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 1854 7232
imp 7226 7233
imp 7234 89
imp 7222 7235
imp 7236 89
imp 7237 89
imp 1846 7238
imp 7239 89
imp 7240 89
imp 7186 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7180 7246
imp 7180 89
imp 7248 1233
imp 7249 89
imp 7247 7250
imp 7251 89
imp 7252 89
imp 7169 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
= 184 7131
imp 7259 89
all 7260
imp 7261 89
imp 7262 1752
all 7263
all 7264
s 7140
* 7266 5
s 7267
= 752 7268
imp 7269 89
all 7270
imp 7271 89
* 1 7268
+ 7273 127
= 17 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7272 7279
imp 7280 89
imp 7281 89
imp 7265 7282
imp 7283 89
imp 7284 89
imp 262 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7185 1233
imp 1180 7203
all 7295
all 7296
imp 7297 1367
imp 7298 89
imp 7299 89
imp 262 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 1848
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7313 7235
imp 7314 89
imp 7315 89
imp 1881 7316
imp 7317 89
imp 7318 89
imp 7294 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7180 7324
imp 7248 1415
imp 7326 89
imp 7325 7327
imp 7328 89
imp 7329 89
imp 7293 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 119
imp 7258 7336
all 7337
all 7338
imp 7130 7339
all 7340
spec 3238 606 4447
spec 7341 599 7342
spec 7126 17 7343
= 649 5
imp 7345 89
all 7346
imp 7347 89
refl 606
law 7349
subst 3903 606 183 4447 7350
spec 107 183 4447
subst 7348 183 606 7351 7352
mp 6997 7344 7353
spec 6993 5 7354
spec 6907 142 7355
mp 6822 7356 4447
mp 6817 7357 4447
refl 5
law 7359
subst 2003 5 142 7358 7360
= 1344 6811
+ 127 51
imp 4866 1509
imp 4962 4869
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 5317
imp 7370 89
imp 7371 89
imp 7364 7372
imp 7373 89
imp 7374 89
imp 4948 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 6773 1233
imp 4242 6776
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 6782 4167
imp 4161 7387
imp 7388 89
imp 7386 7389
imp 7390 89
imp 7391 89
imp 7381 7392
imp 7393 89
imp 7394 89
imp 4228 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 5459 3470
imp 7400 7401
= 3480 0
imp 7403 1233
= 64 6078
imp 7405 89
imp 4415 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7403 89
imp 7412 4374
imp 4368 7413
imp 7414 89
imp 7411 7415
imp 7416 89
imp 7417 89
imp 7404 7418
imp 7419 89
imp 7420 89
imp 4401 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 5709 3470
imp 7426 7427
all 7428
* 1511 127
= 7430 0
imp 7431 1233
* 2563 142
= 64 7433
imp 7434 89
imp 6963 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7431 89
imp 7441 5566
imp 5560 7442
imp 7443 89
imp 7440 7444
imp 7445 89
imp 7446 89
imp 7432 7447
imp 7448 89
imp 7449 89
imp 6949 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 6547 1620
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 1387 5566
imp 5560 7461
imp 7462 89
imp 7460 7463
imp 7464 89
imp 7465 89
imp 1641 7466
imp 7467 89
imp 7468 89
imp 6533 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7474 3470
imp 7455 7475
all 7476
all 7477
imp 207 7478
imp 3976 7479
spec 3477 606 4447
spec 7480 876 7481
mp 3752 4447 4447
intro 7483
intro 7484
mp 3908 4447 7485
intro 7486
dne 7487
mp 3752 7482 7488
= 0 876
= 319 1296
imp 7491 89
all 7492
imp 7493 89
= 0 1
imp 7495 89
imp 332 7496
spec 204 0 4447
spec 7497 876 7498
spec 323 599 4447
mp 7494 7499 7500
= 1 1296
refl 876
law 7503
subst 7502 876 0 4447 7504
mp 7490 7501 7505
intro 7506
mp 4844 7489 7507
spec 7429 1 7508
spec 7402 127 7509
mp 6768 4447 4447
intro 7511
intro 7512
mp 6769 4447 7513
intro 7514
dne 7515
mp 3909 7516 4447
mp 6767 7510 7517
imp 3909 7380
imp 7519 4981
mp 7519 4447 4447
intro 7521
intro 7522
mp 7520 4447 7523
intro 7524
dne 7525
mp 3909 7526 4447
mp 7380 7518 7527
refl 1
law 7529
subst 3608 1 7363 7528 7530
+ 142 51
+ 282 7532
= 7533 1
+ 127 142
+ 51 7535
= 1 6811
= 6811 1
+ 7535 51
+ 142 282
+ 7540 51
= 7541 1
+ 51 142
+ 127 7543
+ 142 319
+ 51 143
= 7545 7546
+ 282 8
= 7548 5973
all 7549
spec 34 127 4447
spec 7550 51 7551
spec 7547 142 7552
+ 127 7532
+ 142 5894
= 7555 143
= 1344 4065
spec 15 142 4447
spec 7557 51 7558
refl 7554
law 7560
subst 7556 7532 7543 7559 7561
+ 7540 1
+ 142 1344
= 7563 7564
+ 562 1
= 7566 7548
all 7567
spec 23 127 4447
spec 7568 142 7569
spec 7565 51 7570
subst 7542 7554 7544 7562 7571
subst 7542 7544 7536 7553 7572
= 6811 3469
spec 7557 127 7558
refl 6807
law 7576
subst 7574 6806 7535 7575 7577
subst 7538 7539 7536 7573 7578
subst 7537 6807 7536 7579 7577
+ 51 127
+ 142 7581
+ 282 7543
= 7583 1
+ 51 6806
+ 51 6810
= 7586 319
refl 7585
law 7588
subst 7587 6806 7535 7575 7589
+ 282 319
+ 51 1344
= 7591 7592
+ 599 8
+ 5 1503
= 7594 7595
all 7596
spec 34 142 4447
spec 7597 51 7598
spec 7593 127 7599
subst 7584 7585 7536 7590 7600
= 7533 1344
+ 1 142
= 143 7603
spec 15 127 4447
spec 7604 51 7605
+ 142 7363
refl 7607
law 7608
subst 7602 7363 7581 7606 7609
subst 7534 7582 7536 7601 7610
subst 7534 7536 6807 7580 7611
subst 7362 7363 1 7531 7612
subst 6812 142 5 7361 7613
+ 3114 127
s 7615
= 7616 0
imp 7617 1415
+ 3615 142
s 7619
= 64 7620
imp 7621 89
imp 5309 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7617 89
imp 7628 3982
imp 3976 7629
imp 7630 89
imp 7627 7631
imp 7632 89
imp 7633 89
imp 7618 7634
imp 7635 89
imp 7636 89
imp 5295 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 3909 7642
imp 7643 5331
imp 7644 89
= 184 6916
imp 7646 89
all 7647
imp 7648 89
imp 7649 1752
all 7650
all 7651
s 6703
* 7653 5
s 7654
= 752 7655
imp 7656 89
all 7657
imp 7658 89
* 1 7655
+ 7660 127
= 17 7661
imp 7662 89
all 7663
imp 7664 89
imp 7665 89
imp 7659 7666
imp 7667 89
imp 7668 89
imp 7652 7669
imp 7670 89
imp 7671 89
imp 262 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 6145
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
s 6823
= 184 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 1752
all 7691
all 7692
s 6831
* 7694 5
s 7695
= 752 7696
imp 7697 89
all 7698
imp 7699 89
* 1 7696
+ 7701 127
= 17 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7700 7707
imp 7708 89
imp 7709 89
imp 7693 7710
imp 7711 89
imp 7712 89
imp 262 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7721 6230
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
= 7620 0
imp 7727 1415
= 64 6659
imp 7729 89
imp 5437 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7727 89
imp 7736 4167
imp 4161 7737
imp 7738 89
imp 7735 7739
imp 7740 89
imp 7741 89
imp 7728 7742
imp 7743 89
imp 7744 89
imp 5421 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 4115 7750
imp 7751 5462
imp 7752 89
= 599 25
imp 7753 7754
imp 7726 7755
imp 6900 7756
imp 5519 2554
imp 3920 5537
all 7759
all 7760
imp 7761 3956
imp 7762 89
imp 7763 89
imp 262 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 1848
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 7777 5569
imp 7778 89
imp 7779 89
imp 3916 7780
imp 7781 89
imp 7782 89
imp 7758 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 5514 7788
imp 5582 1509
imp 7790 89
imp 7789 7791
imp 7792 89
imp 7793 89
imp 6943 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
s 6908
= 184 7800
imp 7801 89
all 7802
imp 7803 89
imp 7804 1752
all 7805
all 7806
s 6916
* 7808 5
s 7809
= 752 7810
imp 7811 89
all 7812
imp 7813 89
* 1 7810
+ 7815 127
= 17 7816
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 7814 7821
imp 7822 89
imp 7823 89
imp 7807 7824
imp 7825 89
imp 7826 89
imp 262 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7835 5665
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
= 6659 0
imp 7841 1415
= 64 6703
imp 7843 89
imp 5687 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7841 89
imp 7850 4374
imp 4368 7851
imp 7852 89
imp 7849 7853
imp 7854 89
imp 7855 89
imp 7842 7856
imp 7857 89
imp 7858 89
imp 5671 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 4322 7864
imp 7865 5712
imp 7866 89
imp 7867 5465
imp 7840 7868
imp 7799 7869
all 7870
+ 7002 1511
= 184 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 1752
all 7877
all 7878
* 7686 5
s 7880
= 752 7881
imp 7882 89
all 7883
imp 7884 89
* 1 7881
+ 7886 127
= 17 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7885 7892
imp 7893 89
imp 7894 89
imp 7879 7895
imp 7896 89
imp 7897 89
imp 262 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 6448
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
s 7872
= 184 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 1752
all 7917
all 7918
s 7686
* 7920 5
s 7921
= 752 7922
imp 7923 89
all 7924
imp 7925 89
* 1 7922
+ 7927 127
= 17 7928
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 7926 7933
imp 7934 89
imp 7935 89
imp 7919 7936
imp 7937 89
imp 7938 89
imp 262 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 7947 6527
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
= 6703 0
imp 7953 1415
= 64 6831
imp 7955 89
imp 6547 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7953 89
imp 7962 5566
imp 5560 7963
imp 7964 89
imp 7961 7965
imp 7966 89
imp 7967 89
imp 7954 7968
imp 7969 89
imp 7970 89
imp 6533 7971
imp 7972 89
imp 7973 89
all 7974
imp 7975 89
imp 5514 7976
imp 7977 6569
imp 7978 89
imp 7979 3045
imp 7952 7980
imp 7911 7981
all 7982
all 7983
* 5521 4329
+ 7985 2563
= 184 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 1752
all 7991
all 7992
* 7800 5
s 7994
= 752 7995
imp 7996 89
all 7997
imp 7998 89
* 1 7995
+ 8000 127
= 17 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
imp 7999 8006
imp 8007 89
imp 8008 89
imp 7993 8009
imp 8010 89
imp 8011 89
imp 262 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 2947
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
s 7986
= 184 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 1752
all 8031
all 8032
s 7800
* 8034 5
s 8035
= 752 8036
imp 8037 89
all 8038
imp 8039 89
* 1 8036
+ 8041 127
= 17 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8040 8047
imp 8048 89
imp 8049 89
imp 8033 8050
imp 8051 89
imp 8052 89
imp 262 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 3010
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
= 6831 0
imp 8067 1415
= 64 6916
imp 8069 89
imp 1279 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8067 89
imp 8076 1288
imp 1248 8077
imp 8078 89
imp 8075 8079
imp 8080 89
imp 8081 89
imp 8068 8082
imp 8083 89
imp 8084 89
imp 1640 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 1844 8090
imp 8091 3042
imp 8092 89
imp 8093 3045
imp 8066 8094
imp 8025 8095
all 8096
all 8097
all 8098
+ 3623 17
spec 3052 8100 4447
spec 8099 606 8101
spec 7984 5 8102
spec 7871 282 8103
spec 7757 1 8104
mp 6822 8105 4447
imp 1939 6230
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
s 8100
= 1 7616
* 1 606
+ 8114 127
s 8115
* 1 1296
= 8116 8117
* 386 606
+ 8119 127
s 8120
= 8121 1
* 17 599
+ 8123 599
+ 17 8124
+ 51 8125
* 183 876
* 386 1296
= 1 8128
= 8128 1
+ 51 17
* 8131 5854
+ 51 606
* 7581 8133
= 8134 1
+ 17 8123
+ 5854 8136
* 127 606
+ 127 8138
+ 8133 8139
= 8140 1
+ 599 8136
+ 51 8142
+ 606 8139
+ 51 8144
= 8145 319
= 8144 1
+ 599 8123
+ 17 8148
+ 606 8138
+ 127 8150
= 8151 128
= 2556 5116
spec 15 599 4447
spec 8153 8123 8154
refl 8149
law 8156
subst 8152 8148 8124 8155 8157
+ 606 128
+ 127 2556
= 8159 8160
+ 777 8
+ 5 3707
= 8162 8163
all 8164
spec 34 599 4447
spec 8165 17 8166
spec 8161 8123 8167
subst 8147 8149 8125 8158 8168
refl 8143
law 8170
subst 8146 8142 8125 8169 8171
+ 8133 1
+ 51 2556
= 8173 8174
+ 51 5
+ 8176 1
= 8177 5860
all 8178
spec 23 51 4447
spec 8179 599 8180
spec 8175 8136 8181
subst 8141 8143 8126 8172 8182
* 51 5854
* 17 5854
+ 8184 8185
* 51 8133
* 127 8133
+ 8187 8188
= 8189 1
+ 5854 8185
+ 8133 8188
= 8192 8173
= 8188 1
* 17 51
+ 8195 8123
* 127 51
+ 8197 8138
+ 1 8138
= 8198 8199
spec 53 17 4447
refl 8196
law 8202
subst 8200 8195 17 8201 8203
* 127 319
+ 8197 341
= 8205 8206
* 142 8
+ 2242 1428
= 8208 8209
all 8210
spec 74 17 4447
spec 8211 51 8212
spec 8207 599 8213
subst 8194 8196 8136 8204 8214
refl 8191
law 8216
subst 8193 8185 8136 8215 8217
+ 1 8188
= 8189 8219
= 8187 1
* 51 51
* 51 599
+ 8222 8223
* 51 606
+ 8222 8225
= 8226 1
+ 51 8223
+ 51 8225
= 8229 319
spec 56 599 4447
refl 8228
law 8232
subst 8230 8223 599 8231 8233
+ 1 8225
= 8226 8235
spec 56 51 4447
refl 8224
law 8238
subst 8236 8222 51 8237 8239
subst 8227 8228 5854 8234 8240
* 51 319
+ 8222 55
= 8242 8243
* 51 8
+ 248 55
= 8245 8246
all 8247
spec 74 51 4447
spec 8248 51 8249
spec 8244 599 8250
subst 8221 8224 5854 8241 8251
refl 8186
law 8253
subst 8220 8184 5854 8252 8254
subst 8190 8191 8137 8218 8255
* 7581 1
+ 55 341
= 8257 8258
* 8176 1
+ 55 59
= 8260 8261
all 8262
spec 80 51 4447
spec 8263 17 8264
spec 8259 5854 8265
subst 8135 8186 8137 8256 8266
subst 8135 8137 8126 8183 8267
* 8131 876
* 7581 1296
= 8270 8257
= 1296 1
spec 8153 51 8154
+ 606 51
= 1 8274
= 8274 1
+ 606 0
s 8277
= 8278 208
add0 599
law 8280
refl 5904
law 8282
subst 8279 5903 599 8281 8283
addS 599 0
law 8285
subst 8276 5904 876 8284 8286
refl 5898
law 8288
subst 8275 5898 876 8287 8289
subst 8272 5898 5854 8273 8290
refl 8269
law 8292
subst 8271 876 5854 8291 8293
= 8128 8117
= 386 1
+ 17 51
= 128 3397
spec 15 17 4447
spec 8298 51 8299
= 1 7363
= 7363 1
+ 17 0
s 8303
+ 127 0
s 8305
= 8306 208
add0 17
law 8308
refl 8304
law 8310
subst 8307 8303 17 8309 8311
addS 17 0
law 8313
subst 8302 8304 183 8312 8314
refl 8297
law 8316
subst 8301 8297 183 8315 8317
subst 8296 8297 8131 8300 8318
refl 8127
law 8320
subst 8295 183 8131 8319 8321
subst 8130 8269 8132 8294 8322
subst 8130 8132 8126 8268 8323
subst 8129 8127 8126 8324 8321
+ 8125 51
+ 8138 606
+ 127 8327
+ 8328 51
= 8329 1
+ 51 8124
+ 17 8331
+ 127 319
+ 51 128
= 8333 8334
+ 142 8
+ 5 143
= 8336 8337
all 8338
spec 34 17 4447
spec 8339 51 8340
spec 8335 8124 8341
+ 8124 51
+ 17 8343
+ 8327 51
+ 127 8345
= 8346 128
= 8345 1
+ 8123 5854
+ 8138 319
+ 8138 1
+ 51 8351
= 8350 8352
* 142 777
+ 8354 8
+ 8354 1
+ 5 8356
= 8355 8357
all 8358
spec 34 8123 4447
spec 8359 51 8360
spec 8353 599 8361
+ 8123 5898
+ 8138 8274
= 8364 8351
refl 8363
law 8366
subst 8365 5898 5854 8273 8367
+ 8327 1
+ 8138 2556
= 8369 8370
+ 8354 5
+ 8372 1
= 8373 8355
all 8374
spec 23 8123 4447
spec 8375 599 8376
spec 8371 51 8377
subst 8348 8363 8349 8368 8378
subst 8348 8349 8331 8362 8379
refl 8344
law 8381
subst 8347 8343 8331 8380 8382
+ 8328 1
+ 127 8369
= 8384 8385
+ 142 5
+ 8387 1
= 8388 8336
all 8389
spec 23 17 4447
spec 8390 8124 8391
spec 8386 51 8392
subst 8330 8344 8332 8383 8393
subst 8330 8332 8126 8342 8394
s 8125
= 1 8329
+ 8125 0
s 8398
+ 8328 0
s 8400
= 8401 208
add0 8125
law 8403
refl 8399
law 8405
subst 8402 8398 8125 8404 8406
addS 8125 0
law 8408
subst 8330 8399 8396 8407 8409
refl 8326
law 8411
subst 8397 8326 8396 8410 8412
= 8121 208
+ 600 17
= 8120 1
+ 8124 17
+ 8327 127
= 8418 1
+ 8123 5128
+ 8138 128
+ 127 8351
= 8421 8422
spec 8359 17 8360
spec 8423 599 8424
+ 599 17
+ 8123 8426
+ 606 127
+ 8138 8428
= 8429 8351
spec 8153 17 8154
refl 8427
law 8432
subst 8430 8426 5128 8431 8433
spec 8371 17 8377
subst 8419 8427 8420 8434 8435
subst 8419 8420 8125 8425 8436
= 8120 3397
= 8119 1
* 8131 599
* 7581 606
= 8441 1
+ 8223 8123
+ 8225 8138
= 8444 8199
refl 8443
law 8446
subst 8445 8223 599 8231 8447
spec 8259 599 8265
subst 8442 8443 8148 8448 8449
subst 8442 8148 8124 8155 8450
= 8119 8114
refl 600
law 8453
subst 8452 183 8131 8319 8454
subst 8439 8440 8124 8451 8455
refl 8415
law 8457
subst 8438 600 8124 8456 8458
subst 8416 8417 8125 8437 8459
s 8415
refl 8461
law 8462
subst 8414 8415 8125 8460 8463
subst 8122 8396 8326 8413 8464
subst 8122 8326 8126 8395 8465
subst 8122 8126 8127 8325 8466
subst 8118 183 606 7351 8467
refl 8112
law 8469
subst 8113 8112 4594 8468 8470
subst 8111 4594 8112 8471 4447
mp 7685 8106 8472
subst 4263 4594 8112 8471 4447
mp 7645 8473 8474
subst 6809 8 6807 7614 8475
mp 6808 4447 8476
intro 8477
gen 8478
mp 6772 6805 8479
intro 8480
dne 8481
mp 6743 4447 8482
intro 8483
gen 8484
mp 6693 6741 8485
intro 8486
dne 8487
mp 6649 4447 8488
intro 8489
gen 8490
mp 6620 6647 8491
intro 8492
dne 8493
intro 8494
intro 8495
intro 8496
gen 8497
gen 8498
gen 8499
intro 8500
gen 8501
gen 8502
mp 3603 6617 8503
intro 8504
imp 3413 1027
all 8506
all 8507
= 4453 3418
imp 8509 89
all 8510
imp 8511 89
+ 3423 599
= 17 8513
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
imp 8512 8518
imp 8519 89
imp 8520 89
imp 8508 8521
imp 8522 89
imp 8523 89
imp 262 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 3413 1115
all 8533
all 8534
+ 1296 1
= 8536 3418
imp 8537 89
all 8538
imp 8539 89
+ 3423 606
= 17 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8540 8546
imp 8547 89
imp 8548 89
imp 8535 8549
imp 8550 89
imp 8551 89
imp 262 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 1541 2737
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 2706 1598
imp 1552 8566
imp 8567 89
imp 8565 8568
imp 8569 89
imp 8570 89
imp 2735 8571
imp 8572 89
imp 8573 89
imp 1508 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
= 17 3469
imp 2089 8580
imp 8579 8581
imp 8560 8582
imp 3413 1265
all 8584
all 8585
+ 2871 1
= 8587 3418
imp 8588 89
all 8589
imp 8590 89
+ 3423 777
= 17 8592
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 8591 8597
imp 8598 89
imp 8599 89
imp 8586 8600
imp 8601 89
imp 8602 89
imp 262 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
= 2698 0
imp 8612 1233
= 64 3623
imp 8614 89
imp 2632 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 8612 89
imp 8621 2642
imp 2542 8622
imp 8623 89
imp 8620 8624
imp 8625 89
imp 8626 89
imp 8613 8627
imp 8628 89
imp 8629 89
imp 2618 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 3396 3470
imp 8635 8636
imp 8611 8637
all 8638
imp 3413 1527
all 8640
all 8641
= 3330 3418
imp 8643 89
all 8644
imp 8645 89
+ 3423 282
= 17 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 8646 8652
imp 8653 89
imp 8654 89
imp 8642 8655
imp 8656 89
imp 8657 89
imp 262 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
* 127 599
= 8667 0
imp 8668 1233
* 142 606
= 64 8670
imp 8671 89
imp 3743 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8668 89
imp 8678 3758
imp 3752 8679
imp 8680 89
imp 8677 8681
imp 8682 89
imp 8683 89
imp 8669 8684
imp 8685 89
imp 8686 89
imp 3712 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 5251 1415
= 64 606
imp 8694 89
imp 4836 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 5251 89
imp 8701 3758
imp 3752 8702
imp 8703 89
imp 8700 8704
imp 8705 89
imp 8706 89
imp 8693 8707
imp 8708 89
imp 8709 89
imp 4820 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 8715 3470
imp 8692 8716
imp 8666 8717
all 8718
all 8719
imp 2621 3343
imp 8721 89
imp 8722 89
imp 262 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
= 8138 0
imp 8732 1233
= 64 8354
imp 8734 89
imp 4037 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8732 89
imp 8741 3982
imp 3976 8742
imp 8743 89
imp 8740 8744
imp 8745 89
imp 8746 89
imp 8733 8747
imp 8748 89
imp 8749 89
imp 4023 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 6107 1415
= 64 777
imp 8757 89
imp 5309 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 6107 89
imp 8764 3982
imp 3976 8765
imp 8766 89
imp 8763 8767
imp 8768 89
imp 8769 89
imp 8756 8770
imp 8771 89
imp 8772 89
imp 5295 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 3398
imp 8755 8779
imp 8731 8780
all 8781
all 8782
all 8783
imp 1387 8784
imp 1248 8785
imp 3732 3343
imp 8787 89
imp 8788 89
imp 262 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 4242 3359
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 3365 4167
imp 4161 8803
imp 8804 89
imp 8802 8805
imp 8806 89
imp 8807 89
imp 3356 8808
imp 8809 89
imp 8810 89
imp 4228 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 5437 2759
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 2555 4167
imp 4161 8822
imp 8823 89
imp 8821 8824
imp 8825 89
imp 8826 89
imp 3380 8827
imp 8828 89
imp 8829 89
imp 5421 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 3398
imp 8816 8836
imp 8797 8837
all 8838
all 8839
all 8840
imp 1854 8841
imp 1552 8842
all 8843
spec 3408 127 4447
spec 8844 17 8845
spec 8786 51 8846
mp 1427 8847 4447
mp 1234 8848 4447
spec 8720 127 8849
spec 8639 5 8850
spec 8583 1 8851
spec 3443 127 4447
mp 8532 8852 8853
mp 3468 8854 4447
mp 1657 8855 4447
intro 8856
intro 8857
gen 8858
gen 8859
intro 8860
intro 8861
gen 8862
gen 8863
mp 3478 8505 8864
intro 8865
imp 3413 952
all 8867
all 8868
imp 8869 3432
imp 8870 89
imp 8871 89
imp 262 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
spec 56 1 4447
* 127 142
s 8882
+ 8883 1
= 8884 3418
imp 8885 89
all 8886
imp 8887 89
+ 3423 8882
= 17 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 8888 8894
imp 8895 89
imp 8896 89
imp 8869 8897
imp 8898 89
imp 8899 89
imp 262 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 979 8908
spec 917 1 4447
spec 916 0 8910
spec 8909 51 8911
spec 317 1 4447
mp 317 8912 8913
subst 8880 55 1 8881 8914
gen 8915
mp 3444 8866 8916
intro 8917
+ 5 142
= 17 8919
imp 3711 1350
= 3357 0
imp 8922 1350
imp 1292 3729
all 8924
all 8925
imp 8926 1312
imp 8927 89
imp 8928 89
imp 262 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
* 282 606
= 64 8938
imp 8939 89
imp 8937 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8922 89
imp 8946 3758
imp 3752 8947
imp 8948 89
imp 8945 8949
imp 8950 89
imp 8951 89
imp 8923 8952
imp 8953 89
imp 8954 89
imp 8921 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
= 8938 0
imp 8961 1415
* 599 777
= 64 8963
imp 8964 89
imp 5309 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8961 89
imp 8971 3982
imp 3976 8972
imp 8973 89
imp 8970 8974
imp 8975 89
imp 8976 89
imp 8962 8977
imp 8978 89
imp 8979 89
imp 5295 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
+ 17 282
= 1 8986
imp 8985 8987
= 8919 0
imp 2560 8989
imp 3355 8989
+ 606 1249
= 184 8992
imp 8993 89
all 8994
imp 8995 89
imp 8996 2579
all 8997
all 8998
+ 282 777
s 9000
* 9001 5
s 9002
= 752 9003
imp 9004 89
all 9005
imp 9006 89
* 1 9003
+ 9008 127
= 17 9009
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
imp 9007 9014
imp 9015 89
imp 9016 89
imp 8999 9017
imp 9018 89
imp 9019 89
imp 262 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 3359
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 3368
imp 9034 89
imp 9035 89
imp 8991 9036
imp 9037 89
imp 9038 89
imp 8990 9039
imp 9040 89
= 8986 0
imp 3711 9042
imp 8922 9042
+ 777 1511
= 184 9045
imp 9046 89
all 9047
imp 9048 89
imp 9049 3729
all 9050
all 9051
+ 599 810
s 9053
* 9054 5
s 9055
= 752 9056
imp 9057 89
all 9058
imp 9059 89
* 1 9056
+ 9061 127
= 17 9062
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
imp 9060 9067
imp 9068 89
imp 9069 89
imp 9052 9070
imp 9071 89
imp 9072 89
imp 262 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 9081 8940
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 8949
imp 9087 89
imp 9088 89
imp 9044 9089
imp 9090 89
imp 9091 89
imp 9043 9092
imp 9093 89
= 8963 0
imp 9095 1415
* 606 810
= 64 9097
imp 9098 89
imp 5437 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
imp 9095 89
imp 9105 4167
imp 4161 9106
imp 9107 89
imp 9104 9108
imp 9109 89
imp 9110 89
imp 9096 9111
imp 9112 89
imp 9113 89
imp 5421 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
+ 127 599
= 1 9120
imp 9119 9121
all 9122
imp 9094 9123
= 9097 0
imp 9125 1415
* 777 1249
= 64 9127
imp 9128 89
imp 5687 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 9125 89
imp 9135 4374
imp 4368 9136
imp 9137 89
imp 9134 9138
imp 9139 89
imp 9140 89
imp 9126 9141
imp 9142 89
imp 9143 89
imp 5671 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
imp 9149 2003
all 9150
imp 8982 9151
all 9152
imp 5437 1418
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 1234 4167
imp 4161 9159
imp 9160 89
imp 9158 9161
imp 9162 89
imp 9163 89
imp 1417 9164
imp 9165 89
imp 9166 89
imp 5421 9167
imp 9168 89
imp 6547 1588
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 1553 5566
imp 5560 9175
imp 9176 89
imp 9174 9177
imp 9178 89
imp 9179 89
imp 1572 9180
imp 9181 89
imp 9182 89
imp 6533 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 9188 2003
all 9189
imp 9169 9190
all 9191
all 9192
spec 2095 599 4447
spec 9193 884 9194
spec 9153 8919 9195
spec 9124 1 9196
= 4453 1298
imp 9198 89
all 9199
imp 9200 89
+ 1303 599
= 17 9202
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
imp 9201 9207
imp 9208 89
imp 9209 89
imp 1530 9210
imp 9211 89
imp 9212 89
imp 262 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 5251 1233
= 1379 606
imp 9223 89
imp 3743 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
= 3753 17
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
imp 8701 9234
imp 3752 9235
imp 9236 89
imp 9229 9237
imp 9238 89
imp 9239 89
imp 9222 9240
imp 9241 89
imp 9242 89
imp 3712 9243
imp 9244 89
* 1 599
= 9246 0
imp 9247 9042
= 1379 845
imp 9249 89
imp 9081 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 9247 89
imp 9256 9234
imp 3752 9257
imp 9258 89
imp 9255 9259
imp 9260 89
imp 9261 89
imp 9248 9262
imp 9263 89
imp 9264 89
imp 9043 9265
imp 9266 89
imp 3531 9267
imp 9245 9268
imp 8701 9269
imp 3752 9270
imp 6107 1350
= 1058 777
imp 9273 89
imp 4920 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
= 3977 127
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 8764 9284
imp 3976 9285
imp 9286 89
imp 9279 9287
imp 9288 89
imp 9289 89
imp 9272 9290
imp 9291 89
imp 9292 89
imp 4906 9293
imp 9294 89
imp 770 3729
all 9296
all 9297
imp 9298 864
imp 9299 89
imp 9300 89
imp 262 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 3914 3259
= 8114 0
imp 9311 3259
imp 3268 3937
all 9313
all 9314
imp 9315 3289
imp 9316 89
imp 9317 89
imp 262 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
= 1058 1012
imp 9327 89
imp 9326 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9311 89
imp 9334 9284
imp 3976 9335
imp 9336 89
imp 9333 9337
imp 9338 89
imp 9339 89
imp 9312 9340
imp 9341 89
imp 9342 89
imp 9310 9343
imp 9344 89
imp 9309 9345
imp 9295 9346
imp 8764 9347
imp 3976 9348
all 9349
imp 6192 89
imp 6192 1509
= 1058 810
imp 9353 89
imp 5187 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
= 4162 127
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
imp 9351 9364
imp 4161 9365
imp 9366 89
imp 9359 9367
imp 9368 89
imp 9369 89
imp 9352 9370
imp 9371 89
imp 9372 89
imp 5173 9373
imp 9374 89
imp 770 3937
all 9376
all 9377
imp 9378 864
imp 9379 89
imp 9380 89
imp 262 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
all 9387
imp 9388 89
= 8387 0
imp 4120 9390
* 1 777
= 9392 0
imp 9393 9390
+ 1249 606
= 184 9395
imp 9396 89
all 9397
imp 9398 89
imp 9399 4138
all 9400
all 9401
+ 777 282
s 9403
* 9404 5
s 9405
= 752 9406
imp 9407 89
all 9408
imp 9409 89
* 1 9406
+ 9411 127
= 17 9412
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 9410 9417
imp 9418 89
imp 9419 89
imp 9402 9420
imp 9421 89
imp 9422 89
imp 262 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
= 1058 1100
imp 9432 89
imp 9431 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
imp 9393 89
imp 9439 9364
imp 4161 9440
imp 9441 89
imp 9438 9442
imp 9443 89
imp 9444 89
imp 9394 9445
imp 9446 89
imp 9447 89
imp 9391 9448
imp 9449 89
imp 9389 9450
imp 9375 9451
imp 9351 9452
imp 4161 9453
all 9454
all 9455
= 810 0
imp 9457 89
imp 9457 1350
= 1058 1249
imp 9460 89
imp 4359 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
= 4369 127
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 9458 9471
imp 4368 9472
imp 9473 89
imp 9466 9474
imp 9475 89
imp 9476 89
imp 9459 9477
imp 9478 89
imp 9479 89
imp 4328 9480
imp 9481 89
imp 770 4138
all 9483
all 9484
imp 9485 864
imp 9486 89
imp 9487 89
imp 262 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 4327 3259
* 1 810
= 9498 0
imp 9499 3259
imp 3268 4345
all 9501
all 9502
imp 9503 3289
imp 9504 89
imp 9505 89
imp 262 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
= 1058 1250
imp 9515 89
imp 9514 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 9499 89
imp 9522 9471
imp 4368 9523
imp 9524 89
imp 9521 9525
imp 9526 89
imp 9527 89
imp 9500 9528
imp 9529 89
imp 9530 89
imp 9497 9531
imp 9532 89
imp 9496 9533
imp 9482 9534
imp 9458 9535
imp 4368 9536
all 9537
all 9538
all 9539
imp 5643 1543
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
= 5561 127
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 1553 9550
imp 5560 9551
imp 9552 89
imp 9545 9553
imp 9554 89
imp 9555 89
imp 1510 9556
imp 9557 89
imp 9558 89
imp 5629 9559
imp 9560 89
imp 770 4345
all 9562
all 9563
imp 9564 864
imp 9565 89
imp 9566 89
imp 262 9567
imp 9568 89
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
imp 5519 3259
imp 3268 5537
all 9577
all 9578
imp 9579 3289
imp 9580 89
imp 9581 89
imp 262 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 3302
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 3308 9550
imp 5560 9596
imp 9597 89
imp 9595 9598
imp 9599 89
imp 9600 89
imp 3263 9601
imp 9602 89
imp 9603 89
imp 9576 9604
imp 9605 89
imp 9575 9606
imp 9561 9607
imp 1553 9608
imp 5560 9609
all 9610
all 9611
all 9612
all 9613
spec 3328 599 4447
spec 9614 282 9615
spec 9540 5 9616
spec 9456 1 9617
spec 9350 142 9618
spec 9271 127 9619
mp 2542 9620 4447
mp 2555 9621 4447
mp 3393 9622 4447
mp 9221 9623 4447
mp 9041 9197 9624
spec 8988 17 9625
mp 8960 9626 4447
mp 8920 4447 9627
intro 9628
gen 9629
mp 3395 4447 9630
intro 9631
dne 9632
intro 9633
intro 9634
intro 9635
gen 9636
gen 9637
gen 9638
intro 9639
intro 9640
gen 9641
gen 9642
gen 9643
mp 3409 8918 9644
intro 9645
= 148 0
imp 2560 9647
= 283 0
imp 9649 9647
+ 1249 777
= 184 9651
imp 9652 89
all 9653
imp 9654 89
imp 9655 2579
all 9656
all 9657
s 1130
* 9659 5
s 9660
= 752 9661
imp 9662 89
all 9663
imp 9664 89
* 1 9661
+ 9666 127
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
imp 262 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
= 3261 8123
imp 9687 89
imp 9686 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9649 89
= 2601 142
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
imp 9694 9699
imp 2542 9700
imp 9701 89
imp 9693 9702
imp 9703 89
imp 9704 89
imp 9650 9705
imp 9706 89
imp 9707 89
imp 9648 9708
imp 9709 89
= 247 51
imp 9711 89
all 9712
imp 9713 89
spec 196 51 4447
= 3707 5
imp 9716 89
all 9717
imp 9718 89
imp 9719 3607
imp 3752 9720
imp 123 3607
imp 2002 9722
all 9723
spec 140 246 4447
spec 9724 599 9725
spec 9721 51 9726
mp 2542 9727 4447
mp 2560 9728 4447
mp 9714 9715 9729
intro 9730
dne 9731
intro 9732
mp 9648 4447 9733
= 0 283
= 319 8123
imp 9736 89
all 9737
imp 9738 89
spec 7497 283 7498
= 319 599
imp 9741 89
all 9742
imp 9743 89
= 319 163
imp 9745 89
all 9746
imp 9747 89
imp 332 9748
imp 580 9749
spec 339 5 4447
spec 9750 282 9751
imp 1575 1082
imp 9753 89
imp 9754 89
imp 262 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 2632 332
imp 9309 332
all 9765
= 319 606
imp 9767 89
all 9768
imp 9769 89
spec 3243 599 4447
spec 6631 599 6636
mp 6629 9772 6638
mp 2542 9773 4447
mp 9770 9771 9774
spec 9766 17 9775
spec 9764 5 9776
mp 9763 9777 4447
mp 328 9752 9778
= 0 282
imp 9780 89
= 2 599
imp 9782 89
all 9783
imp 9784 89
imp 7496 332
imp 112 9786
spec 225 0 4447
spec 9787 282 9788
spec 112 282 4447
mp 9785 9789 9790
refl 0
law 9792
subst 206 0 282 4447 9793
mp 2554 4447 9794
intro 9795
mp 9781 9791 9796
mp 9744 9779 9797
mp 9739 9740 9798
= 1 8123
refl 283
law 9801
subst 9800 283 0 4447 9802
mp 9735 9799 9803
intro 9804
mp 9649 9805 4447
intro 9806
dne 9807
intro 9808
mp 9650 4447 9809
= 8884 3275
imp 9811 89
all 9812
imp 9813 89
+ 3280 8882
= 17 9815
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
imp 9814 9820
imp 9821 89
imp 9822 89
imp 3271 9823
imp 9824 89
imp 9825 89
imp 262 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
* 64 127
= 9835 283
imp 9836 89
imp 9834 9837
imp 9838 89
spec 9691 64 4447
s 2336
+ 9841 1
= 9842 9661
imp 9843 89
all 9844
imp 9845 89
+ 9666 2336
= 17 9847
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 9846 9852
imp 9853 89
imp 9854 89
imp 9658 9855
imp 9856 89
imp 9857 89
imp 262 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 2632 9866
+ 1511 599
= 184 9868
imp 9869 89
all 9870
imp 9871 89
imp 9872 3729
all 9873
all 9874
+ 810 142
s 9876
* 9877 5
s 9878
= 1140 9879
imp 9880 89
all 9881
imp 9882 89
* 1 9879
+ 9884 1138
= 17 9885
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
imp 9883 9890
imp 9891 89
imp 9892 89
imp 9875 9893
imp 9894 89
imp 9895 89
imp 262 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9309 9904
all 9905
+ 2563 599
= 184 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 3937
all 9912
all 9913
+ 1249 142
s 9915
* 9916 5
s 9917
= 1140 9918
imp 9919 89
all 9920
imp 9921 89
* 1 9918
+ 9923 1138
= 17 9924
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
imp 9922 9929
imp 9930 89
imp 9931 89
imp 9914 9932
imp 9933 89
imp 9934 89
imp 262 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 9389 9943
all 9944
all 9945
imp 3531 9946
imp 1134 4138
all 9948
all 9949
imp 9950 1158
imp 9951 89
imp 9952 89
imp 262 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9496 9961
all 9962
all 9963
imp 9309 9964
all 9965
spec 1175 599 4447
spec 9966 142 9967
spec 9947 1 9968
mp 1541 9969 4447
spec 9906 17 9970
spec 9867 5 9971
mp 9763 9972 4447
mp 9834 4447 9973
* 5 17
* 9975 142
= 9976 1
* 5 1058
* 5 142
* 17 9979
= 9980 70
refl 9978
law 9982
subst 9981 1058 282 4447 9983
* 5 127
* 1 9985
= 1 9980
= 9980 1
* 9975 1
* 5 70
= 9989 9990
spec 86 1 4447
spec 85 5 9992
spec 9991 127 9993
* 59 127
* 69 142
= 9996 3261
= 70 1379
spec 66 5 4447
spec 9998 1 9999
refl 9995
law 10001
subst 9997 59 64 10000 10002
= 1 9996
* 163 1
* 127 59
= 10005 10006
all 10007
spec 86 5 4447
spec 10008 1 10009
spec 84 127 10010
subst 10004 9995 9978 10011 10002
subst 9988 9995 9835 10003 10012
subst 9988 9835 9986 9994 10013
subst 9987 9978 9986 10014 9983
subst 9977 9986 9978 10015 9994
subst 9977 9978 283 9984 10016
mp 9836 9974 10017
intro 10018
mp 9839 9840 10019
intro 10020
mp 9693 4447 10021
imp 2554 1509
= 3261 599
imp 10024 89
imp 3531 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 2555 9699
imp 2542 10031
imp 10032 89
imp 10030 10033
imp 10034 89
imp 10035 89
imp 10023 10036
imp 10037 89
imp 10038 89
imp 3517 10039
imp 10040 89
imp 3711 2554
imp 5251 2554
imp 3920 3729
all 10044
all 10045
imp 10046 3956
imp 10047 89
imp 10048 89
imp 262 10049
imp 10050 89
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
all 10055
imp 10056 89
imp 10057 8695
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 10062 8704
imp 10063 89
imp 10064 89
imp 10043 10065
imp 10066 89
imp 10067 89
imp 10042 10068
imp 10069 89
imp 10070 8703
imp 8775 8766
all 10072
imp 9169 9160
all 10074
all 10075
spec 1454 599 4447
spec 10076 282 10077
spec 10073 142 10078
spec 10071 127 10079
mp 10041 10080 4447
mp 2542 10081 4447
mp 2555 10082 4447
intro 10083
intro 10084
mp 9701 10022 10085
intro 10086
mp 9704 9810 10087
intro 10088
mp 9707 9734 10089
intro 10090
intro 10091
mp 1542 4447 4447
intro 10093
intro 10094
mp 1544 4447 10095
intro 10096
dne 10097
mp 1542 10092 10098
intro 10099
mp 1541 4447 4447
intro 10101
intro 10102
mp 1544 4447 10103
intro 10104
dne 10105
mp 1541 10100 10106
intro 10107
mp 1545 10108 4447
mp 9710 4447 10109
intro 10110
gen 10111
mp 1547 4447 10112
intro 10113
dne 10114
intro 10115
mp 1561 4447 4447
intro 10117
intro 10118
mp 1563 4447 10119
intro 10120
dne 10121
mp 1561 10116 10122
intro 10123
mp 1548 4447 4447
intro 10125
intro 10126
mp 1563 4447 10127
intro 10128
dne 10129
mp 1548 10124 10130
intro 10131
mp 1564 4447 4447
intro 10133
intro 10134
mp 1566 4447 10135
intro 10136
dne 10137
mp 1564 10132 10138
intro 10139
mp 1510 4447 4447
intro 10141
intro 10142
mp 1566 4447 10143
intro 10144
dne 10145
mp 1510 10140 10146
intro 10147
mp 1567 4447 4447
intro 10149
intro 10150
mp 1569 4447 10151
intro 10152
dne 10153
mp 1567 10148 10154
intro 10155
mp 1508 4447 4447
intro 10157
intro 10158
mp 1569 4447 10159
intro 10160
dne 10161
mp 1508 10156 10162
intro 10163
mp 1570 10164 4447
intro 10165
intro 10166
intro 10167
intro 10168
gen 10169
gen 10170
gen 10171
gen 10172
gen 10173
gen 10174
mp 3329 9646 10175
intro 10176
imp 1007 332
all 10178
imp 3241 10179
all 10180
imp 979 332
all 10182
ind 3241
imp 266 860
all 10185
all 10186
imp 10187 968
imp 10188 89
imp 10189 89
imp 262 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 980
spec 982 5 4447
spec 10199 1 10200
mp 979 10201 4447
subst 3608 1 51 10202 7530
spec 107 51 4447
subst 332 51 1 10203 10204
intro 10205
gen 10206
mp 10183 10184 10207
= 184 1296
imp 10209 89
all 10210
imp 10211 89
imp 10212 1027
all 10213
all 10214
s 650
* 10216 5
s 10217
= 752 10218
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
imp 10215 10232
imp 10233 89
imp 10234 89
imp 262 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
= 5 3261
imp 10244 89
imp 1684 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
imp 10243 10250
imp 880 1115
all 10252
all 10253
imp 10254 996
imp 10255 89
imp 10256 89
imp 262 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
* 1 282
= 5 10266
imp 10267 89
imp 1279 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10265 10273
all 10274
spec 1068 17 4447
spec 10275 5 10276
spec 10251 1 10277
mp 1007 10278 4447
mp 1059 4447 4447
intro 10280
intro 10281
mp 1061 4447 10282
intro 10283
dne 10284
subst 2003 5 1058 10285 7360
spec 339 1 4447
spec 338 127 10287
imp 1684 332
spec 10289 1 4447
mp 1057 4447 4447
intro 10291
intro 10292
mp 1061 4447 10293
intro 10294
dne 10295
mp 1057 10290 10296
mp 332 10288 10297
mp 447 10298 4447
subst 332 1058 5 10286 10299
mp 328 4447 10300
intro 10301
gen 10302
mp 1064 10279 10303
intro 10304
dne 10305
intro 10306
gen 10307
intro 10308
gen 10309
mp 10181 10208 10310
intro 10311
gen 10312
mp 3244 10177 10313
intro 10314
s 6
+ 10316 1
= 10317 127
imp 10318 89
all 10319
imp 10320 89
+ 3105 2871
= 184 10322
imp 10323 89
all 10324
imp 10325 89
imp 10326 1752
all 10327
all 10328
+ 3114 876
s 10330
* 10331 5
s 10332
= 752 10333
imp 10334 89
all 10335
imp 10336 89
* 1 10333
+ 10338 127
= 17 10339
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
imp 10337 10344
imp 10345 89
imp 10346 89
imp 10329 10347
imp 10348 89
imp 10349 89
imp 262 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
all 10356
imp 10357 89
imp 10358 3166
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 3232
all 10364
all 10365
imp 10321 10366
imp 3236 10367
all 10368
+ 3615 0
= 184 10370
imp 10371 89
all 10372
imp 10373 89
imp 10374 1752
all 10375
all 10376
+ 3623 0
s 10378
* 10379 5
s 10380
= 752 10381
imp 10382 89
all 10383
imp 10384 89
* 1 10381
+ 10386 127
= 17 10387
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 10385 10392
imp 10393 89
imp 10394 89
imp 10377 10395
imp 10396 89
imp 10397 89
imp 262 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 10406 3010
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 3651 3693
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10416 119
imp 10411 10417
all 10418
all 10419
imp 328 10420
ind 3236
imp 3206 3553
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 3231 2351
imp 10427 10428
imp 8937 1848
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 10434 3761
imp 10435 89
imp 10436 89
imp 1846 10437
imp 10438 89
imp 10439 89
imp 8921 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 2553 10445
imp 3774 1233
imp 10447 89
imp 10446 10448
imp 10449 89
imp 10450 89
imp 3820 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
imp 3820 3779
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10461 119
imp 10456 10462
all 10463
imp 3898 1875
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 3898 1903
imp 10470 89
imp 10471 89
all 10472
imp 10473 89
imp 10474 119
imp 10469 10475
all 10476
all 10477
spec 1913 436 4447
spec 10478 127 10479
spec 10464 5 10480
spec 10429 1 10481
imp 1939 3553
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
+ 436 0
+ 2336 0
= 10489 1
= 1 2336
= 1428 3261
spec 66 127 4447
spec 10492 17 10493
refl 436
law 10495
subst 10491 436 2464 10494 10496
+ 2464 0
add0 2464
law 10499
= 10489 4723
refl 10488
law 10502
subst 10501 436 2464 10494 10503
subst 10490 10498 2464 10500 10504
subst 10490 2464 436 10497 10505
subst 10487 10488 436 10506 4447
mp 3656 10482 10507
mp 10416 10508 4447
intro 10509
intro 10510
gen 10511
gen 10512
intro 10513
mp 10421 10422 10514
+ 3785 810
= 184 10516
imp 10517 89
all 10518
imp 10519 89
imp 10520 1752
all 10521
all 10522
+ 3615 606
s 10524
* 10525 5
s 10526
= 752 10527
imp 10528 89
all 10529
imp 10530 89
* 1 10527
+ 10532 127
= 17 10533
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
imp 10531 10538
imp 10539 89
imp 10540 89
imp 10523 10541
imp 10542 89
imp 10543 89
imp 262 10544
imp 10545 89
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 10552 3779
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
+ 3863 1249
= 184 10560
imp 10561 89
all 10562
imp 10563 89
imp 10564 1752
all 10565
all 10566
s 3106
* 10568 5
s 10569
= 752 10570
imp 10571 89
all 10572
imp 10573 89
* 1 10570
+ 10575 127
= 17 10576
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
imp 10574 10581
imp 10582 89
imp 10583 89
imp 10567 10584
imp 10585 89
imp 10586 89
imp 262 10587
imp 10588 89
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
imp 10595 2076
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
spec 2085 2337 4447
spec 10603 142 10604
+ 3623 650
= 10606 0
imp 10607 1415
= 64 10330
imp 10609 89
imp 4836 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10607 89
imp 10616 3758
imp 3752 10617
imp 10618 89
imp 10615 10619
imp 10620 89
imp 10621 89
imp 10608 10622
imp 10623 89
imp 10624 89
imp 4820 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 2553 10630
imp 10631 4861
imp 10632 89
imp 10633 89
all 10634
= 10330 0
imp 10636 1415
+ 3615 1296
= 64 10638
imp 10639 89
imp 1057 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10636 89
imp 10646 1482
imp 1480 10647
imp 10648 89
imp 10645 10649
imp 10650 89
imp 10651 89
imp 10637 10652
imp 10653 89
imp 10654 89
imp 1467 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 2009 10660
imp 10661 2032
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
+ 2657 386
spec 2038 10667 4447
spec 10666 282 10668
= 127 17
= 142 1
= 13 127
imp 10595 4942
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
+ 4069 1511
= 184 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 1752
all 10683
all 10684
s 10516
* 10686 5
s 10687
= 752 10688
imp 10689 89
all 10690
imp 10691 89
* 1 10688
+ 10693 127
= 17 10694
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
imp 10692 10699
imp 10700 89
imp 10701 89
imp 10685 10702
imp 10703 89
imp 10704 89
imp 262 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10713 5209
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 4104 4264
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 2351
imp 10718 10724
+ 5035 2563
= 184 10726
imp 10727 89
all 10728
imp 10729 89
imp 10730 1752
all 10731
all 10732
s 10560
* 10734 5
s 10735
= 752 10736
imp 10737 89
all 10738
imp 10739 89
* 1 10736
+ 10741 127
= 17 10742
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
imp 10740 10747
imp 10748 89
imp 10749 89
imp 10733 10750
imp 10751 89
imp 10752 89
imp 262 10753
imp 10754 89
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10761 4395
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
imp 6905 119
imp 10766 10767
all 10768
= 3330 606
imp 10770 89
all 10771
imp 10772 89
= 3330 650
imp 10774 89
all 10775
imp 10776 89
= 4453 876
imp 10778 89
all 10779
imp 10780 89
= 4453 5
imp 10782 89
all 10783
imp 10784 89
imp 10785 10785
imp 10781 10786
= 8536 17
imp 10788 89
all 10789
imp 10790 89
= 8536 5
imp 10792 89
all 10793
imp 10794 89
imp 123 10795
imp 10791 10796
all 10797
spec 140 648 4447
spec 10798 648 10799
spec 10787 599 10800
spec 107 648 4447
mp 10777 10801 10802
+ 10216 1
= 10804 606
imp 10805 89
all 10806
imp 10807 89
= 3330 10216
imp 10809 89
all 10810
imp 10811 89
= 4453 4635
imp 10813 89
all 10814
imp 10815 89
+ 4635 1
= 10817 5
imp 10818 89
all 10819
imp 10820 89
imp 10821 10785
imp 10816 10822
spec 10798 887 10799
spec 10823 599 10824
spec 117 648 4447
mp 10812 10825 10826
mp 10808 10827 4447
mp 10773 10803 10828
mp 10773 4447 10829
spec 10769 5 10830
spec 10725 17 10831
mp 10677 10832 4447
mp 4989 10833 4447
subst 2003 5 17 10834 7360
= 128 127
imp 5309 10640
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
imp 10646 3982
imp 3976 10842
imp 10843 89
imp 10841 10844
imp 10845 89
imp 10846 89
imp 10637 10847
imp 10848 89
imp 10849 89
imp 5295 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 3909 10855
imp 10856 5331
imp 10857 89
imp 10858 206
= 319 650
imp 10860 89
all 10861
imp 10862 89
= 7 777
imp 10864 89
all 10865
imp 10866 89
+ 3615 17
= 10868 0
imp 10869 1415
+ 3105 127
= 64 10871
imp 10872 89
imp 5437 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
imp 10869 89
imp 10879 4167
imp 4161 10880
imp 10881 89
imp 10878 10882
imp 10883 89
imp 10884 89
imp 10870 10885
imp 10886 89
imp 10887 89
imp 5421 10888
imp 10889 89
imp 10890 89
all 10891
imp 10892 89
imp 4115 10893
imp 10894 5462
imp 10895 89
imp 10896 206
all 10897
imp 10867 10898
imp 332 10899
* 1249 127
+ 10901 17
= 10902 0
imp 10903 1415
* 1511 142
+ 10905 127
= 64 10906
imp 10907 89
imp 5687 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 10903 89
imp 10914 4374
imp 4368 10915
imp 10916 89
imp 10913 10917
imp 10918 89
imp 10919 89
imp 10904 10920
imp 10921 89
imp 10922 89
imp 5671 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 4322 10928
imp 10929 5712
imp 10930 89
imp 10931 206
all 10932
imp 7001 10933
imp 332 10934
all 10935
spec 3103 599 4447
spec 10936 282 10937
spec 10900 648 10938
spec 323 142 4447
mp 10863 10939 10940
mp 10808 10941 4447
spec 10859 1 10942
mp 10633 10943 4447
subst 3608 1 0 10944 7530
subst 10836 0 1 10945 8309
subst 10672 17 5 10835 10946
+ 3623 282
s 10948
= 10949 0
imp 10950 1415
= 64 3116
imp 10952 89
imp 4836 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 10950 89
imp 10959 3758
imp 3752 10960
imp 10961 89
imp 10958 10962
imp 10963 89
imp 10964 89
imp 10951 10965
imp 10966 89
imp 10967 89
imp 4820 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
imp 2553 10973
imp 10974 4861
imp 10975 89
= 184 10734
imp 10977 89
all 10978
imp 10979 89
imp 10980 1752
all 10981
all 10982
s 10568
* 10984 5
s 10985
= 752 10986
imp 10987 89
all 10988
imp 10989 89
* 1 10986
+ 10991 127
= 17 10992
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
imp 10990 10997
imp 10998 89
imp 10999 89
imp 10983 11000
imp 11001 89
imp 11002 89
imp 262 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
all 11009
imp 11010 89
imp 11011 4003
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
s 10678
= 184 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 1752
all 11022
all 11023
s 10686
* 11025 5
s 11026
= 752 11027
imp 11028 89
all 11029
imp 11030 89
* 1 11027
+ 11032 127
= 17 11033
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 11031 11038
imp 11039 89
imp 11040 89
imp 11024 11041
imp 11042 89
imp 11043 89
imp 262 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 11052 5289
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
= 3116 0
imp 11058 1415
= 64 10525
imp 11060 89
imp 5309 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11058 89
imp 11067 3982
imp 3976 11068
imp 11069 89
imp 11066 11070
imp 11071 89
imp 11072 89
imp 11059 11073
imp 11074 89
imp 11075 89
imp 5295 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
imp 3909 11081
imp 11082 5331
imp 11083 89
imp 11084 5334
imp 11057 11085
imp 10718 11086
imp 10761 5374
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
s 10726
= 184 11093
imp 11094 89
all 11095
imp 11096 89
imp 11097 1752
all 11098
all 11099
s 10734
* 11101 5
s 11102
= 752 11103
imp 11104 89
all 11105
imp 11106 89
* 1 11103
+ 11108 127
= 17 11109
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
imp 11107 11114
imp 11115 89
imp 11116 89
imp 11100 11117
imp 11118 89
imp 11119 89
imp 262 11120
imp 11121 89
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 11128 4395
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
= 10525 0
imp 11134 1415
= 64 10568
imp 11136 89
imp 5437 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11134 89
imp 11143 4167
imp 4161 11144
imp 11145 89
imp 11142 11146
imp 11147 89
imp 11148 89
imp 11135 11149
imp 11150 89
imp 11151 89
imp 5421 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 4115 11157
imp 11158 5462
imp 11159 89
imp 11160 5465
imp 11133 11161
imp 11092 11162
all 11163
+ 6282 3713
= 184 11165
imp 11166 89
all 11167
imp 11168 89
imp 11169 1752
all 11170
all 11171
* 11017 5
s 11173
= 752 11174
imp 11175 89
all 11176
imp 11177 89
* 1 11174
+ 11179 127
= 17 11180
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
imp 11178 11185
imp 11186 89
imp 11187 89
imp 11172 11188
imp 11189 89
imp 11190 89
imp 262 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 5587
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
s 11165
= 184 11205
imp 11206 89
all 11207
imp 11208 89
imp 11209 1752
all 11210
all 11211
s 11017
* 11213 5
s 11214
= 752 11215
imp 11216 89
all 11217
imp 11218 89
* 1 11215
+ 11220 127
= 17 11221
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
imp 11219 11226
imp 11227 89
imp 11228 89
imp 11212 11229
imp 11230 89
imp 11231 89
imp 262 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 5665
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
= 10568 0
imp 11246 1415
= 64 10686
imp 11248 89
imp 5687 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 11246 89
imp 11255 4374
imp 4368 11256
imp 11257 89
imp 11254 11258
imp 11259 89
imp 11260 89
imp 11247 11261
imp 11262 89
imp 11263 89
imp 5671 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 4322 11269
imp 11270 5712
imp 11271 89
imp 11272 3045
imp 11245 11273
imp 11204 11274
all 11275
all 11276
+ 7002 3921
= 184 11278
imp 11279 89
all 11280
imp 11281 89
imp 11282 1752
all 11283
all 11284
* 11093 5
s 11286
= 752 11287
imp 11288 89
all 11289
imp 11290 89
* 1 11287
+ 11292 127
= 17 11293
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
imp 11291 11298
imp 11299 89
imp 11300 89
imp 11285 11301
imp 11302 89
imp 11303 89
imp 262 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
imp 11312 2947
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
s 11278
= 184 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 1752
all 11323
all 11324
s 11093
* 11326 5
s 11327
= 752 11328
imp 11329 89
all 11330
imp 11331 89
* 1 11328
+ 11333 127
= 17 11334
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
imp 11332 11339
imp 11340 89
imp 11341 89
imp 11325 11342
imp 11343 89
imp 11344 89
imp 262 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 3010
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
= 10686 0
imp 11359 1415
= 64 10734
imp 11361 89
imp 1279 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 11359 89
imp 11368 1288
imp 1248 11369
imp 11370 89
imp 11367 11371
imp 11372 89
imp 11373 89
imp 11360 11374
imp 11375 89
imp 11376 89
imp 1640 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 1844 11382
imp 11383 3042
imp 11384 89
imp 11385 3045
imp 11358 11386
imp 11317 11387
all 11388
all 11389
all 11390
+ 2698 142
spec 3052 11392 4447
spec 11391 599 11393
spec 11277 5 11394
spec 11164 127 11395
spec 11087 1 11396
mp 10677 11397 4447
imp 1939 5289
imp 11399 89
imp 11400 89
all 11401
imp 11402 89
+ 2698 648
s 11392
= 10606 1
* 282 599
+ 142 11407
+ 51 11408
= 1 10949
= 10949 1
+ 11408 51
* 599 606
+ 282 11413
+ 11414 51
= 11415 1
+ 51 11407
+ 142 11417
spec 7593 11407 7599
+ 11407 51
+ 142 11420
+ 11413 51
+ 282 11422
= 11423 1344
+ 11413 1
+ 1 11413
= 11425 11426
spec 15 11407 4447
spec 11427 51 11428
refl 11421
law 11430
subst 11424 11420 11417 11429 11431
+ 11414 1
+ 282 11425
= 11433 11434
+ 5974 1
= 11436 7594
all 11437
spec 23 142 4447
spec 11438 11407 11439
spec 11435 51 11440
subst 11416 11421 11418 11432 11441
subst 11416 11418 11409 11419 11442
s 11408
= 1 11415
+ 11408 0
s 11446
+ 11414 0
s 11448
= 11449 208
add0 11408
law 11451
refl 11447
law 11453
subst 11450 11446 11408 11452 11454
addS 11408 0
law 11456
subst 11416 11447 11444 11455 11457
refl 11412
law 11459
subst 11445 11412 11444 11458 11460
= 10949 208
= 10948 1
+ 11407 142
spec 11427 142 11428
= 10948 4065
= 2601 8114
spec 66 599 4447
spec 11467 282 11468
refl 11392
law 11470
subst 11466 2698 11407 11469 11471
subst 11463 11464 11408 11465 11472
refl 11405
law 11474
subst 11462 11392 11408 11473 11475
subst 11411 11444 11412 11461 11476
subst 11411 11412 11409 11443 11477
subst 11410 11405 11409 11478 11475
+ 11407 7543
+ 11413 5851
= 11481 1
+ 51 11464
+ 11413 282
+ 51 11484
= 11485 319
refl 11483
law 11487
subst 11486 11464 11408 11465 11488
+ 11413 319
+ 51 11425
= 11490 11491
* 606 777
+ 11493 8
+ 11493 1
+ 5 11495
= 11494 11496
all 11497
spec 34 11407 4447
spec 11498 51 11499
spec 11492 142 11500
subst 11482 11483 11409 11489 11501
+ 11407 648
+ 11413 650
= 11504 11425
= 650 1
= 1 5894
= 5894 1
+ 142 0
s 11509
= 5902 208
add0 142
law 11512
refl 11510
law 11514
subst 11511 11509 142 11513 11515
addS 142 0
law 11517
subst 11508 11510 648 11516 11518
refl 7532
law 11520
subst 11507 7532 648 11519 11521
subst 11506 7532 7543 7559 11522
refl 11503
law 11524
subst 11505 648 7543 11523 11525
+ 1 650
= 10606 11527
refl 11404
law 11529
subst 11528 2698 11407 11469 11530
subst 11406 11503 11480 11526 11531
subst 11406 11480 11409 11502 11532
subst 11406 11409 11405 11479 11533
subst 11403 11404 11405 11534 4447
mp 11016 11398 11535
subst 4058 11404 11405 11534 4447
mp 10976 11536 11537
subst 10671 8 17 10947 11538
mp 10670 4447 11539
intro 11540
gen 11541
mp 10635 10669 11542
intro 11543
dne 11544
mp 37 4447 11545
intro 11546
gen 11547
mp 10559 10605 11548
intro 11549
dne 11550
intro 11551
intro 11552
gen 11553
gen 11554
intro 11555
intro 11556
gen 11557
mp 10369 10515 11558
gen 11559
gen 11560
mp 3239 10315 11561
intro 11562
= 341 532
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
= 59 2337
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
= 3072 0
imp 11574 1415
= 64 11392
imp 11576 89
imp 1057 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
imp 11574 89
imp 11583 1482
imp 1480 11584
imp 11585 89
imp 11582 11586
imp 11587 89
imp 11588 89
imp 11575 11589
imp 11590 89
imp 11591 89
imp 1467 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 2009 11597
imp 11598 2032
imp 11599 89
imp 11600 206
all 11601
imp 11573 11602
spec 3064 2112 4447
spec 11603 17 11604
spec 196 1 4447
imp 722 201
imp 2393 11607
= 752 17
imp 11609 89
all 11610
imp 11611 89
= 752 5
imp 11613 89
all 11614
imp 11615 89
imp 123 11616
imp 11612 11617
all 11618
spec 140 208 4447
spec 11619 17 11620
spec 11608 1 11621
mp 510 11622 4447
imp 207 722
imp 1432 11624
spec 3068 17 4447
spec 11625 1 11626
= 341 436
imp 11628 89
all 11629
imp 11630 89
= 1428 2336
imp 11632 89
all 11633
imp 11634 89
+ 2336 5
= 1428 11636
imp 11637 89
all 11638
imp 11639 89
imp 11640 1432
imp 11635 11641
= 1283 18
imp 11643 89
all 11644
imp 11645 89
imp 11646 1287
imp 1391 11647
all 11648
spec 2191 17 4447
spec 11649 69 11650
spec 11642 1 11651
= 69 69
spec 11629 5 4447
refl 69
law 11655
mp 11653 11654 11656
intro 11657
mp 11631 11652 11658
mp 11567 11659 4447
mp 931 11627 11660
spec 7497 1 7498
mp 332 11662 4447
subst 3608 1 0 4447 7530
mp 7495 11663 11664
intro 11665
mp 207 11661 11666
mp 136 11623 11667
mp 195 11606 11668
intro 11669
mp 11568 11605 11670
intro 11671
intro 11672
gen 11673
gen 11674
gen 11675
mp 3104 11563 11676
intro 11677
+ 163 1
= 11679 17
imp 11680 89
all 11681
imp 11682 89
= 128 163
imp 11684 89
all 11685
imp 11686 89
= 143 161
imp 11688 89
all 11689
imp 11690 89
= 162 5
imp 11692 89
all 11693
imp 11694 89
imp 11695 722
imp 11691 11696
= 1344 17
imp 11698 89
all 11699
imp 11700 89
= 1344 5
imp 11702 89
all 11703
imp 11704 89
imp 123 11705
imp 11701 11706
all 11707
spec 140 17 4447
spec 11708 70 11709
spec 11697 5 11710
= 143 2242
imp 11712 89
all 11713
imp 11714 89
imp 332 11715
spec 362 17 4447
spec 11716 1 11717
spec 9787 1 9788
spec 112 1 4447
mp 112 11719 11720
subst 206 0 1 4447 9793
mp 206 4447 11722
intro 11723
mp 7496 11721 11724
mp 332 11718 11725
mp 11687 11711 11726
= 163 1
imp 11728 11695
spec 125 70 4447
spec 11729 5 11730
mp 924 11731 4447
mp 11683 11727 11732
intro 11733
= 163 341
refl 70
law 11736
subst 11735 1 0 4447 11737
subst 11728 4780 0 4782 11738
= 1 163
subst 11740 70 5 4447 11737
subst 2351 70 0 11739 11741
mp 1415 4447 11742
intro 11743
mp 207 11734 11744
mp 132 4447 11745
intro 11746
gen 11747
mp 926 4447 11748
intro 11749
dne 11750
intro 11751
intro 11752
gen 11753
gen 11754
mp 3069 11678 11755
intro 11756
mp 2031 4447 4447
intro 11758
intro 11759
mp 2033 4447 11760
intro 11761
dne 11762
mp 2030 11763 4447
mp 206 4447 11764
intro 11765
imp 1725 206
= 70 127
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
imp 1279 1418
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 1234 1288
imp 1248 11778
imp 11779 89
imp 11777 11780
imp 11781 89
imp 11782 89
imp 1417 11783
imp 11784 89
imp 11785 89
imp 1640 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 11791 206
all 11792
imp 1482 11793
spec 3058 5 4447
spec 11794 17 11795
mp 11772 11796 4447
spec 11767 1 11797
mp 2029 4447 4447
intro 11799
intro 11800
mp 2033 4447 11801
intro 11802
dne 11803
mp 2009 11804 4447
mp 2028 11798 11805
mp 206 4447 11806
intro 11807
mp 2030 11766 11808
intro 11809
dne 11810
intro 11811
gen 11812
intro 11813
gen 11814
gen 11815
mp 3065 11757 11816
intro 11817
imp 1414 1468
imp 1233 1468
imp 266 1115
all 11821
all 11822
imp 11823 968
imp 11824 89
imp 11825 89
imp 262 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
= 1058 127
imp 11835 89
imp 11834 11836
imp 11837 89
imp 11838 89
all 11839
imp 11840 89
imp 2268 89
imp 1234 11842
imp 1427 11843
imp 11844 89
imp 11841 11845
imp 11846 89
imp 11847 89
imp 11820 11848
imp 11849 89
imp 11850 89
imp 11819 11851
imp 11852 89
imp 1348 1468
imp 1350 1468
imp 266 1265
all 11856
all 11857
imp 11858 968
imp 11859 89
imp 11860 89
imp 262 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
imp 11869 1620
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11874 1628
imp 11875 89
imp 11876 89
imp 11855 11877
imp 11878 89
imp 11879 89
imp 11854 11880
imp 11881 89
imp 11882 1233
imp 1403 11883
= 1058 599
imp 11885 89
imp 3531 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
= 2601 127
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
imp 2555 11896
imp 2542 11897
imp 11898 89
imp 11891 11899
imp 11900 89
imp 11901 89
imp 10023 11902
imp 11903 89
imp 11904 89
imp 3517 11905
imp 11906 89
= 142 5
imp 3393 11908
imp 11907 11909
all 11910
all 11911
imp 5251 1350
= 1058 606
imp 11914 89
imp 8937 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
= 3753 127
imp 11921 89
all 11922
imp 11923 89
imp 11924 89
imp 8701 11925
imp 3752 11926
imp 11927 89
imp 11920 11928
imp 11929 89
imp 11930 89
imp 11913 11931
imp 11932 89
imp 11933 89
imp 8921 11934
imp 11935 89
imp 8712 1610
imp 11936 11937
all 11938
all 11939
all 11940
imp 4920 1543
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 1553 9284
imp 3976 11947
imp 11948 89
imp 11946 11949
imp 11950 89
imp 11951 89
imp 1510 11952
imp 11953 89
imp 11954 89
imp 4906 11955
imp 11956 89
imp 5309 1588
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 1553 3982
imp 3976 11963
imp 11964 89
imp 11962 11965
imp 11966 89
imp 11967 89
imp 1572 11968
imp 11969 89
imp 11970 89
imp 5295 11971
imp 11972 89
imp 11973 1610
imp 11957 11974
all 11975
all 11976
all 11977
all 11978
spec 1617 127 4447
spec 11979 17 11980
spec 11941 5 11981
spec 11912 1 11982
spec 1613 0 11983
spec 11884 17 11984
mp 1444 11985 4447
intro 9793
mp 11819 4447 11987
mp 11820 4447 11987
imp 266 1027
all 11990
all 11991
imp 11992 306
imp 11993 89
imp 11994 89
imp 262 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
all 12001
imp 12002 89
* 51 17
= 12004 17
imp 12005 89
imp 12003 12006
imp 12007 89
spec 11839 51 4447
spec 317 127 4447
mp 12003 4447 12010
spec 56 17 4447
mp 12005 12011 12012
intro 12013
mp 12008 12009 12014
intro 12015
mp 11841 4447 12016
intro 4502
mp 11844 12017 12018
intro 12019
mp 11847 11989 12020
intro 12021
mp 11850 11988 12022
intro 12023
mp 11853 11986 12024
mp 1415 4447 12025
intro 12026
gen 12027
mp 1992 4447 12028
intro 12029
dne 12030
intro 12031
gen 12032
intro 12033
gen 12034
gen 12035
mp 3059 11818 12036
intro 12037
= 17 150
imp 5167 3553
imp 12040 89
imp 12041 89
all 12042
= 127 148
+ 17 142
+ 282 127
= 1 12046
spec 7557 17 7558
refl 148
law 12049
subst 12047 148 12045 12048 12050
imp 2560 2554
imp 1233 2554
imp 3920 2579
all 12054
all 12055
imp 12056 3956
imp 12057 89
imp 12058 89
imp 262 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
all 12065
imp 12066 89
imp 12067 1418
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 12072 4546
imp 12073 89
imp 12074 89
imp 12053 12075
imp 12076 89
imp 12077 89
imp 12052 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 2833 12083
imp 2835 1509
imp 12085 89
imp 12084 12086
imp 12087 89
imp 4866 1350
imp 2593 4869
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 4875 2642
imp 2542 12095
imp 12096 89
imp 12094 12097
imp 12098 89
imp 12099 89
imp 12089 12100
imp 12101 89
imp 12102 89
imp 2561 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
imp 2833 12108
imp 12109 2837
imp 12110 89
* 1296 17
= 12112 0
imp 12113 1509
* 2871 127
= 64 12115
imp 12116 89
imp 3531 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 12113 89
imp 12123 2642
imp 2542 12124
imp 12125 89
imp 12122 12126
imp 12127 89
imp 12128 89
imp 12114 12129
imp 12130 89
imp 12131 89
imp 3517 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 2833 12137
imp 12138 3550
imp 12139 89
= 12115 0
imp 12141 2554
* 3479 142
= 64 12143
imp 12144 89
imp 10057 12145
imp 12146 89
imp 12147 89
all 12148
imp 12149 89
imp 12141 89
imp 12151 3758
imp 3752 12152
imp 12153 89
imp 12150 12154
imp 12155 89
imp 12156 89
imp 12142 12157
imp 12158 89
imp 12159 89
imp 10042 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 2553 12165
imp 3774 1509
imp 12167 89
imp 12166 12168
imp 12169 89
imp 5422 1509
imp 3835 5439
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 5445 3758
imp 3752 12177
imp 12178 89
imp 12176 12179
imp 12180 89
imp 12181 89
imp 12171 12182
imp 12183 89
imp 12184 89
imp 3821 12185
imp 12186 89
imp 12187 89
all 12188
imp 12189 89
imp 2553 12190
imp 12191 3854
imp 12192 89
imp 4836 1620
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
imp 1387 3758
imp 3752 12199
imp 12200 89
imp 12198 12201
imp 12202 89
imp 12203 89
imp 1641 12204
imp 12205 89
imp 12206 89
imp 4820 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
imp 2553 12212
imp 12213 4861
imp 12214 89
= 142 128
imp 12215 12216
imp 12193 12217
imp 12170 12218
= 12143 0
imp 12220 5251
* 2953 282
= 64 12222
imp 12223 89
imp 6042 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 12220 89
imp 12230 3982
imp 3976 12231
imp 12232 89
imp 12229 12233
imp 12234 89
imp 12235 89
imp 12221 12236
imp 12237 89
imp 12238 89
imp 6028 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 3909 12244
imp 12245 6061
imp 12246 89
imp 5672 1233
imp 4037 5689
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 5695 3982
imp 3976 12254
imp 12255 89
imp 12253 12256
imp 12257 89
imp 12258 89
imp 12248 12259
imp 12260 89
imp 12261 89
imp 4023 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
imp 3909 12267
imp 12268 4056
imp 12269 89
imp 11973 89
all 12271
imp 12272 89
imp 3909 12273
imp 12274 5331
imp 12275 89
= 282 8
imp 12276 12277
imp 12270 12278
imp 12247 12279
all 12280
= 12222 0
imp 12282 1350
* 5083 599
= 64 12284
imp 12285 89
imp 4152 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
imp 12282 89
imp 12292 4167
imp 4161 12293
imp 12294 89
imp 12291 12295
imp 12296 89
imp 12297 89
imp 12283 12298
imp 12299 89
imp 12300 89
imp 4121 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 4115 12306
imp 12307 4185
imp 12308 89
imp 5800 1233
imp 4242 5803
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
imp 5809 4167
imp 4161 12316
imp 12317 89
imp 12315 12318
imp 12319 89
imp 12320 89
imp 12310 12321
imp 12322 89
imp 12323 89
imp 4228 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
imp 4115 12329
imp 12330 4261
imp 12331 89
imp 4115 8835
imp 12333 5462
imp 12334 89
imp 12335 2810
imp 12332 12336
imp 12309 12337
all 12338
all 12339
* 5083 142
= 12341 0
imp 12342 1350
* 5215 282
= 64 12344
imp 12345 89
imp 4359 12346
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 12342 89
imp 12352 4374
imp 4368 12353
imp 12354 89
imp 12351 12355
imp 12356 89
imp 12357 89
imp 12343 12358
imp 12359 89
imp 12360 89
imp 4328 12361
imp 12362 89
imp 12363 89
all 12364
imp 12365 89
imp 4322 12366
imp 12367 4392
imp 12368 89
= 5083 0
imp 12370 1233
= 64 5215
imp 12372 89
imp 4415 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
imp 12370 89
imp 12379 4374
imp 4368 12380
imp 12381 89
imp 12378 12382
imp 12383 89
imp 12384 89
imp 12371 12385
imp 12386 89
imp 12387 89
imp 4401 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 4322 12393
imp 12394 4434
imp 12395 89
imp 5687 1588
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
imp 1553 4374
imp 4368 12402
imp 12403 89
imp 12401 12404
imp 12405 89
imp 12406 89
imp 1572 12407
imp 12408 89
imp 12409 89
imp 5671 12410
imp 12411 89
imp 12412 89
all 12413
imp 12414 89
imp 4322 12415
imp 12416 5712
imp 12417 89
imp 12418 2810
imp 12396 12419
imp 12369 12420
all 12421
all 12422
all 12423
imp 207 12424
imp 4875 12425
imp 5643 2737
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
imp 2706 5566
imp 5560 12432
imp 12433 89
imp 12431 12434
imp 12435 89
imp 12436 89
imp 2735 12437
imp 12438 89
imp 12439 89
imp 5629 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 5514 12445
imp 12446 5662
imp 12447 89
imp 6963 2759
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 2555 5566
imp 5560 12454
imp 12455 89
imp 12453 12456
imp 12457 89
imp 12458 89
imp 2757 12459
imp 12460 89
imp 12461 89
imp 6949 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
imp 5514 12467
imp 12468 6982
imp 12469 89
imp 5514 9188
imp 12471 6569
imp 12472 89
imp 12473 2810
imp 12470 12474
imp 12448 12475
all 12476
all 12477
all 12478
imp 207 12479
imp 1854 12480
all 12481
spec 2859 282 4447
spec 12482 876 12483
spec 12426 5 12484
mp 4844 12485 7507
= 0 5
spec 7497 5 7498
= 649 3942
imp 12489 89
all 12490
imp 12491 89
+ 3947 142
= 17 12493
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
imp 12492 12498
imp 12499 89
imp 12500 89
imp 4011 12501
imp 12502 89
imp 12503 89
imp 262 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
all 12510
imp 12511 89
imp 4227 332
spec 2862 599 4447
spec 12513 5 12514
mp 12512 12515 4447
mp 328 12488 12516
subst 2003 5 0 4447 7360
mp 12487 12517 12518
intro 12519
mp 1854 12486 12520
spec 12340 127 12521
spec 12281 17 12522
spec 12219 142 12523
imp 10057 1848
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
imp 12529 3761
imp 12530 89
imp 12531 89
imp 3916 12532
imp 12533 89
imp 12534 89
imp 10042 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 2553 12540
imp 12541 12168
imp 12542 89
s 12143
+ 12544 1
= 12545 5142
imp 12546 89
all 12547
imp 12548 89
+ 5147 12143
= 17 12550
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
imp 12549 12555
imp 12556 89
imp 12557 89
imp 5139 12558
imp 12559 89
imp 12560 89
imp 262 12561
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
all 12567
imp 12568 89
= 649 5225
imp 12570 89
all 12571
imp 12572 89
+ 5230 142
= 17 12574
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
imp 12573 12579
imp 12580 89
imp 12581 89
imp 5222 12582
imp 12583 89
imp 12584 89
imp 262 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
imp 5250 119
imp 12593 12594
= 649 5390
imp 12596 89
all 12597
imp 12598 89
+ 5395 142
= 17 12600
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
imp 12599 12605
imp 12606 89
imp 12607 89
imp 5387 12608
imp 12609 89
imp 12610 89
imp 262 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
all 12617
imp 12618 89
imp 5415 119
imp 12619 12620
all 12621
spec 1822 876 4447
spec 12622 1 12623
spec 12595 1184 12624
mp 5167 12625 4447
* 2953 127
s 12627
+ 12628 1
= 12629 5225
imp 12630 89
all 12631
imp 12632 89
+ 5230 12627
= 17 12634
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
imp 12633 12639
imp 12640 89
imp 12641 89
imp 5222 12642
imp 12643 89
imp 12644 89
imp 262 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 4227 12653
spec 1968 599 4447
spec 12654 5 12655
mp 12512 12656 4447
mp 12569 12626 12657
subst 12543 1 1184 12658 4447
mp 12140 12524 12659
mp 12111 12660 4447
mp 12088 12661 4447
subst 10671 12045 148 12051 12662
intro 12663
mp 3552 4447 4447
intro 12665
intro 12666
mp 12040 4447 12667
intro 12668
dne 12669
mp 3552 12664 12670
intro 12671
mp 5167 4447 4447
intro 12673
intro 12674
mp 12040 4447 12675
intro 12676
dne 12677
mp 5167 12672 12678
intro 12679
mp 12041 12680 4447
mp 12044 4447 12681
intro 12682
gen 12683
mp 12043 4447 12684
intro 12685
dne 12686
intro 12687
mp 2946 4447 4447
intro 12689
intro 12690
mp 2948 4447 12691
intro 12692
dne 12693
mp 2946 12688 12694
intro 12695
mp 2898 4447 4447
intro 12697
intro 12698
mp 2948 4447 12699
intro 12700
dne 12701
mp 2898 12696 12702
intro 12703
mp 2949 12704 4447
mp 12039 4447 12705
intro 12706
gen 12707
mp 2951 4447 12708
intro 12709
dne 12710
intro 12711
intro 12712
intro 12713
gen 12714
gen 12715
gen 12716
gen 12717
gen 12718
mp 3053 12038 12719
intro 12720
imp 1782 332
all 12722
imp 2862 12723
all 12724
imp 1766 332
all 12726
ind 2862
spec 1767 1 4447
mp 1766 12729 4447
subst 3608 1 51 12730 7530
spec 323 0 4447
subst 332 51 1 12731 12732
intro 12733
gen 12734
mp 12727 12728 12735
imp 10212 1752
all 12737
all 12738
imp 12739 10232
imp 12740 89
imp 12741 89
imp 262 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
all 12748
imp 12749 89
= 5 391
imp 12751 89
imp 2053 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12750 12757
spec 1806 5 4447
spec 12758 1 12759
mp 1782 12760 4447
subst 2003 5 1797 4447 7360
= 319 386
imp 12763 89
all 12764
imp 12765 89
= 319 648
imp 12767 89
all 12768
imp 12769 89
= 319 655
imp 12771 89
all 12772
imp 12773 89
imp 332 12774
imp 12770 12775
spec 339 183 4447
spec 12776 1 12777
spec 323 17 4447
mp 12766 12778 12779
imp 2053 332
spec 12781 1 4447
mp 1796 12782 4447
mp 332 12780 12783
subst 332 1797 5 12762 12784
intro 12785
mp 1798 4447 4447
intro 12787
intro 12788
mp 1800 4447 12789
intro 12790
dne 12791
mp 1798 12786 12792
intro 12793
mp 1796 4447 4447
intro 12795
intro 12796
mp 1800 4447 12797
intro 12798
dne 12799
mp 1796 12794 12800
intro 12801
mp 1801 12802 4447
mp 328 4447 12803
intro 12804
gen 12805
mp 1803 12761 12806
intro 12807
dne 12808
intro 12809
gen 12810
intro 12811
gen 12812
mp 12725 12736 12813
mp 2863 12721 12814
intro 12815
= 127 1
= 1 18
= 13 0
mp 2841 4447 4447
intro 12820
intro 12821
mp 2843 4447 12822
intro 12823
dne 12824
mp 2835 12825 4447
subst 2003 5 0 12826 7360
= 2 0
mp 2846 4447 4447
intro 12829
intro 12830
mp 2848 4447 12831
intro 12832
dne 12833
mp 2835 12834 4447
subst 3608 1 0 12835 7530
add0 0
law 12837
subst 12828 0 1 12836 12838
subst 12819 0 5 12827 12839
refl 8
law 12841
subst 12818 8 0 12840 12842
mp 2836 4447 4447
intro 12844
intro 12845
mp 2838 4447 12846
intro 12847
dne 12848
mp 2835 12849 4447
subst 12817 0 8 12843 12850
mp 2810 4447 12851
intro 12852
imp 8612 1509
imp 3835 8615
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 8621 3758
imp 3752 12860
imp 12861 89
imp 12859 12862
imp 12863 89
imp 12864 89
imp 12854 12865
imp 12866 89
imp 12867 89
imp 3821 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
imp 8937 8695
imp 12874 89
imp 12875 89
all 12876
imp 12877 89
imp 12878 8704
imp 12879 89
imp 12880 89
imp 11913 12881
imp 12882 89
imp 12883 89
imp 8921 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
imp 4836 2759
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 2555 3758
imp 3752 12895
imp 12896 89
imp 12894 12897
imp 12898 89
imp 12899 89
imp 3380 12900
imp 12901 89
imp 12902 89
imp 4820 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
= 127 25
imp 12908 12909
imp 12889 12910
imp 12873 12911
= 3623 0
imp 12913 2554
= 64 3114
imp 12915 89
imp 3967 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
imp 12913 89
imp 12922 3982
imp 3976 12923
imp 12924 89
imp 12921 12925
imp 12926 89
imp 12927 89
imp 12914 12928
imp 12929 89
imp 12930 89
imp 3915 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 6107 1233
imp 4037 8758
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12942 8767
imp 12943 89
imp 12944 89
imp 12937 12945
imp 12946 89
imp 12947 89
imp 4023 12948
imp 12949 89
imp 12950 89
all 12951
imp 12952 89
imp 5309 8695
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
imp 8701 3982
imp 3976 12959
imp 12960 89
imp 12958 12961
imp 12962 89
imp 12963 89
imp 8693 12964
imp 12965 89
imp 12966 89
imp 5295 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
= 142 8
imp 12972 12973
imp 12953 12974
imp 12936 12975
all 12976
= 3114 0
imp 12978 1350
= 64 3615
imp 12980 89
imp 4152 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
imp 12978 89
imp 12987 4167
imp 4161 12988
imp 12989 89
imp 12986 12990
imp 12991 89
imp 12992 89
imp 12979 12993
imp 12994 89
imp 12995 89
imp 4121 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 6192 1233
= 64 810
imp 13003 89
imp 4242 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 9351 4167
imp 4161 13010
imp 13011 89
imp 13009 13012
imp 13013 89
imp 13014 89
imp 13002 13015
imp 13016 89
imp 13017 89
imp 4228 13018
imp 13019 89
imp 13020 89
all 13021
imp 13022 89
imp 5437 8758
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 8764 4167
imp 4161 13029
imp 13030 89
imp 13028 13031
imp 13032 89
imp 13033 89
imp 8756 13034
imp 13035 89
imp 13036 89
imp 5421 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
imp 13042 2810
imp 13023 13043
imp 13001 13044
all 13045
all 13046
* 810 142
= 13048 0
imp 13049 1350
* 1249 282
= 64 13051
imp 13052 89
imp 4359 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13049 89
imp 13059 4374
imp 4368 13060
imp 13061 89
imp 13058 13062
imp 13063 89
imp 13064 89
imp 13050 13065
imp 13066 89
imp 13067 89
imp 4328 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 9457 1233
= 64 1249
imp 13075 89
imp 4415 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
imp 9458 4374
imp 4368 13082
imp 13083 89
imp 13081 13084
imp 13085 89
imp 13086 89
imp 13074 13087
imp 13088 89
imp 13089 89
imp 4401 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 12415 2810
imp 13095 13096
imp 13073 13097
all 13098
all 13099
all 13100
imp 207 13101
imp 2555 13102
imp 2553 13103
imp 9188 2810
imp 12467 13105
imp 12445 13106
all 13107
all 13108
all 13109
imp 207 13110
imp 1854 13111
imp 3909 13112
all 13113
spec 2821 282 4447
spec 13114 142 13115
spec 13104 127 13116
mp 2833 13117 4447
mp 1553 13118 4447
mp 1387 13119 4447
spec 13047 17 13120
spec 12977 5 13121
spec 12912 1 13122
mp 2834 4447 4447
intro 13124
intro 13125
mp 2838 4447 13126
intro 13127
dne 13128
mp 2833 13129 4447
mp 2756 13123 13130
mp 2840 4447 4447
intro 13132
intro 13133
mp 2843 4447 13134
intro 13135
dne 13136
mp 2833 13137 4447
mp 2778 13131 13138
mp 2845 4447 4447
intro 13140
intro 13141
mp 2848 4447 13142
intro 13143
dne 13144
mp 2833 13145 4447
mp 2809 13139 13146
mp 2810 4447 13147
intro 13148
mp 2835 12853 13149
intro 13150
dne 13151
intro 13152
intro 13153
intro 13154
gen 13155
gen 13156
gen 13157
intro 13158
intro 13159
gen 13160
gen 13161
gen 13162
mp 2860 12816 13163
intro 13164
= 127 18
imp 3743 2759
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
imp 13171 12897
imp 13172 89
imp 13173 89
imp 2757 13174
imp 13175 89
imp 13176 89
imp 3712 13177
imp 13178 89
imp 13179 89
all 13180
= 142 2654
imp 12978 1415
imp 5437 12981
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 13188 12990
imp 13189 89
imp 13190 89
imp 13183 13191
imp 13192 89
imp 13193 89
imp 5421 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
= 1 6806
imp 13199 13200
imp 3711 2655
imp 8612 2655
imp 2664 3729
all 13204
all 13205
imp 13206 2685
imp 13207 89
imp 13208 89
imp 262 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
= 2697 3623
imp 13218 89
imp 13217 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
= 3753 69
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
imp 8621 13229
imp 3752 13230
imp 13231 89
imp 13224 13232
imp 13233 89
imp 13234 89
imp 13203 13235
imp 13236 89
imp 13237 89
imp 13202 13238
imp 13239 89
= 6806 0
imp 3914 13241
imp 12913 13241
+ 1249 810
= 184 13244
imp 13245 89
all 13246
imp 13247 89
imp 13248 3937
all 13249
all 13250
+ 777 606
s 13252
* 13253 5
s 13254
= 752 13255
imp 13256 89
all 13257
imp 13258 89
* 1 13255
+ 13260 127
= 17 13261
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 13259 13266
imp 13267 89
imp 13268 89
imp 13251 13269
imp 13270 89
imp 13271 89
imp 262 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
all 13278
imp 13279 89
imp 13280 12916
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
imp 13285 12925
imp 13286 89
imp 13287 89
imp 13243 13288
imp 13289 89
imp 13290 89
imp 13242 13291
imp 13292 89
= 3615 0
imp 13294 1415
= 64 3105
imp 13296 89
imp 5687 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13294 89
imp 13303 4374
imp 4368 13304
imp 13305 89
imp 13302 13306
imp 13307 89
imp 13308 89
imp 13295 13309
imp 13310 89
imp 13311 89
imp 5671 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
= 1 6810
imp 13317 13318
all 13319
imp 13293 13320
= 3105 0
imp 13322 1415
= 64 3785
imp 13324 89
imp 6547 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 13322 89
imp 13331 5566
imp 5560 13332
imp 13333 89
imp 13330 13334
imp 13335 89
imp 13336 89
imp 13323 13337
imp 13338 89
imp 13339 89
imp 6533 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 13345 2003
all 13346
imp 13196 13347
all 13348
imp 5687 1418
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
imp 1234 4374
imp 4368 13355
imp 13356 89
imp 13354 13357
imp 13358 89
imp 13359 89
imp 1417 13360
imp 13361 89
imp 13362 89
imp 5671 13363
imp 13364 89
imp 6380 1415
imp 1011 6398
all 13367
all 13368
imp 13369 1046
imp 13370 89
imp 13371 89
imp 262 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
all 13378
imp 13379 89
imp 13380 1588
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
imp 1553 6427
imp 6421 13386
imp 13387 89
imp 13385 13388
imp 13389 89
imp 13390 89
imp 1572 13391
imp 13392 89
imp 13393 89
imp 13366 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 13399 2003
all 13400
imp 13365 13401
all 13402
all 13403
spec 2095 606 4447
spec 13404 2698 13405
spec 13349 2654 13406
spec 13321 59 13407
imp 8937 9224
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
imp 13413 9237
imp 13414 89
imp 13415 89
imp 11913 13416
imp 13417 89
imp 13418 89
imp 8921 13419
imp 13420 89
imp 6107 1509
imp 4962 9274
imp 13423 89
imp 13424 89
all 13425
imp 13426 89
imp 13427 9287
imp 13428 89
imp 13429 89
imp 13422 13430
imp 13431 89
imp 13432 89
imp 4948 13433
imp 13434 89
imp 4920 8695
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
imp 13440 12961
imp 13441 89
imp 13442 89
imp 11913 13443
imp 13444 89
imp 13445 89
imp 4906 13446
imp 13447 89
* 1 163
= 13449 3114
imp 13450 89
imp 13280 13451
imp 13452 89
imp 13453 89
all 13454
imp 13455 89
= 3977 163
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
imp 12922 13461
imp 3976 13462
imp 13463 89
imp 13456 13464
imp 13465 89
imp 13466 89
imp 13243 13467
imp 13468 89
imp 13469 89
imp 13242 13470
imp 13471 89
imp 13448 13472
imp 13435 13473
imp 8701 13474
imp 8764 13475
imp 4115 13476
imp 6192 2554
= 1379 810
imp 13479 89
imp 5004 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
= 4162 17
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
imp 9351 13490
imp 4161 13491
imp 13492 89
imp 13485 13493
imp 13494 89
imp 13495 89
imp 13478 13496
imp 13497 89
imp 13498 89
imp 4990 13499
imp 13500 89
imp 5187 8758
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 13506 13031
imp 13507 89
imp 13508 89
imp 13422 13509
imp 13510 89
imp 13511 89
imp 5173 13512
imp 13513 89
= 6810 0
imp 4120 13515
imp 12978 13515
+ 1511 1249
= 184 13518
imp 13519 89
all 13520
imp 13521 89
imp 13522 4138
all 13523
all 13524
s 2660
* 13526 5
s 13527
= 752 13528
imp 13529 89
all 13530
imp 13531 89
* 1 13528
+ 13533 127
= 17 13534
imp 13535 89
all 13536
imp 13537 89
imp 13538 89
imp 13532 13539
imp 13540 89
imp 13541 89
imp 13525 13542
imp 13543 89
imp 13544 89
imp 262 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
imp 13550 89
all 13551
imp 13552 89
= 2697 3615
imp 13554 89
imp 13553 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
= 4162 69
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 12987 13565
imp 4161 13566
imp 13567 89
imp 13560 13568
imp 13569 89
imp 13570 89
imp 13517 13571
imp 13572 89
imp 13573 89
imp 13516 13574
imp 13575 89
imp 13514 13576
imp 13501 13577
imp 8764 13578
imp 9351 13579
imp 4322 13580
all 13581
imp 4327 5251
imp 9457 5251
imp 4197 4345
all 13585
all 13586
imp 13587 4216
imp 13588 89
imp 13589 89
imp 262 13590
imp 13591 89
imp 13592 89
all 13593
imp 13594 89
imp 13595 89
all 13596
imp 13597 89
= 1379 1249
imp 13599 89
imp 13598 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
= 4369 17
imp 13606 89
all 13607
imp 13608 89
imp 13609 89
imp 9458 13610
imp 4368 13611
imp 13612 89
imp 13605 13613
imp 13614 89
imp 13615 89
imp 13584 13616
imp 13617 89
imp 13618 89
imp 13583 13619
imp 13620 89
imp 4415 13004
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
imp 9351 4374
imp 4368 13627
imp 13628 89
imp 13626 13629
imp 13630 89
imp 13631 89
imp 13002 13632
imp 13633 89
imp 13634 89
imp 4401 13635
imp 13636 89
= 8426 0
imp 4327 13638
imp 13294 13638
+ 2563 777
= 184 13641
imp 13642 89
all 13643
imp 13644 89
imp 13645 4345
all 13646
all 13647
+ 1249 599
s 13649
* 13650 5
s 13651
= 752 13652
imp 13653 89
all 13654
imp 13655 89
* 1 13652
+ 13657 127
= 17 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 13656 13663
imp 13664 89
imp 13665 89
imp 13648 13666
imp 13667 89
imp 13668 89
imp 262 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
= 2697 3105
imp 13678 89
imp 13677 13679
imp 13680 89
imp 13681 89
all 13682
imp 13683 89
= 4369 69
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
imp 13303 13689
imp 4368 13690
imp 13691 89
imp 13684 13692
imp 13693 89
imp 13694 89
imp 13640 13695
imp 13696 89
imp 13697 89
imp 13639 13698
imp 13699 89
imp 13637 13700
imp 13621 13701
imp 9351 13702
imp 9458 13703
imp 5514 13704
all 13705
all 13706
= 1249 0
imp 13708 89
imp 13708 1350
= 1379 1511
imp 13711 89
imp 5643 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
= 5561 17
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
imp 13709 13722
imp 5560 13723
imp 13724 89
imp 13717 13725
imp 13726 89
imp 13727 89
imp 13710 13728
imp 13729 89
imp 13730 89
imp 5629 13731
imp 13732 89
imp 6963 13076
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
imp 9458 5566
imp 5560 13739
imp 13740 89
imp 13738 13741
imp 13742 89
imp 13743 89
imp 13074 13744
imp 13745 89
imp 13746 89
imp 6949 13747
imp 13748 89
imp 5519 2655
imp 13322 2655
imp 2664 5537
all 13752
all 13753
imp 13754 2685
imp 13755 89
imp 13756 89
imp 262 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
all 13763
imp 13764 89
= 2697 3785
imp 13766 89
imp 13765 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
= 5561 69
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
imp 13331 13777
imp 5560 13778
imp 13779 89
imp 13772 13780
imp 13781 89
imp 13782 89
imp 13751 13783
imp 13784 89
imp 13785 89
imp 13750 13786
imp 13787 89
imp 13749 13788
imp 13733 13789
imp 9458 13790
imp 13709 13791
imp 6375 13792
all 13793
all 13794
all 13795
= 1511 0
imp 13797 89
imp 13797 1350
= 1379 2563
imp 13800 89
imp 6505 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
= 6422 17
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
imp 13798 13811
imp 6421 13812
imp 13813 89
imp 13806 13814
imp 13815 89
imp 13816 89
imp 13799 13817
imp 13818 89
imp 13819 89
imp 6491 13820
imp 13821 89
imp 7094 1588
imp 13823 89
imp 13824 89
all 13825
imp 13826 89
imp 13827 13388
imp 13828 89
imp 13829 89
imp 1673 13830
imp 13831 89
imp 13832 89
imp 7080 13833
imp 13834 89
imp 6380 2655
= 10905 0
imp 13837 2655
imp 2664 6398
all 13839
all 13840
imp 13841 2685
imp 13842 89
imp 13843 89
imp 262 13844
imp 13845 89
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
* 2563 282
= 2697 13853
imp 13854 89
imp 13852 13855
imp 13856 89
imp 13857 89
all 13858
imp 13859 89
imp 13837 89
= 6422 69
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 13861 13866
imp 6421 13867
imp 13868 89
imp 13860 13869
imp 13870 89
imp 13871 89
imp 13838 13872
imp 13873 89
imp 13874 89
imp 13836 13875
imp 13876 89
imp 13835 13877
imp 13822 13878
imp 1553 13879
imp 13798 13880
imp 7180 13881
all 13882
all 13883
all 13884
all 13885
= 59 4122
imp 13887 89
all 13888
imp 13889 89
= 1 3921
imp 1664 13891
imp 13890 13892
all 13893
imp 13894 89
imp 7226 13895
imp 13896 89
imp 7217 2595
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
= 7227 17
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
imp 2555 13907
imp 7226 13908
imp 13909 89
imp 13902 13910
imp 13911 89
imp 13912 89
imp 2562 13913
imp 13914 89
imp 13915 89
imp 7186 13916
imp 13917 89
imp 7308 1588
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
imp 1553 7232
imp 7226 13924
imp 13925 89
imp 13923 13926
imp 13927 89
imp 13928 89
imp 1673 13929
imp 13930 89
imp 13931 89
imp 7294 13932
imp 13933 89
imp 7185 2655
imp 2664 7203
all 13936
all 13937
imp 13938 2685
imp 13939 89
imp 13940 89
imp 262 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 13949 2700
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
= 7227 69
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
imp 2706 13959
imp 7226 13960
imp 13961 89
imp 13954 13962
imp 13963 89
imp 13964 89
imp 2659 13965
imp 13966 89
imp 13967 89
imp 13935 13968
imp 13969 89
imp 13934 13970
imp 13918 13971
imp 1553 13972
imp 2555 13973
imp 13897 13974
all 13975
all 13976
all 13977
all 13978
all 13979
spec 2733 606 4447
spec 13980 599 13981
spec 13886 282 13982
spec 13796 127 13983
spec 13707 17 13984
spec 13582 5 13985
spec 13477 1 13986
mp 3909 13987 4447
mp 8701 13988 4447
mp 2555 13989 4447
mp 13421 13990 4447
mp 13179 13991 4447
mp 13240 13408 13992
spec 13201 142 13993
mp 12936 13994 4447
mp 13182 4447 13995
intro 13996
gen 13997
mp 13181 4447 13998
intro 13999
dne 14000
mp 13166 4447 14001
intro 14002
gen 14003
mp 2777 4447 14004
intro 14005
dne 14006
intro 14007
intro 14008
intro 14009
gen 14010
gen 14011
gen 14012
intro 14013
intro 14014
intro 14015
gen 14016
gen 14017
gen 14018
mp 2822 13165 14019
intro 14020
imp 3711 13241
imp 8612 13241
imp 13248 3729
all 14024
all 14025
imp 14026 13269
imp 14027 89
imp 14028 89
imp 262 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
* 1 436
= 14038 3623
imp 14039 89
imp 14037 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
= 3753 436
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
imp 8621 14050
imp 3752 14051
imp 14052 89
imp 14045 14053
imp 14054 89
imp 14055 89
imp 14023 14056
imp 14057 89
imp 14058 89
imp 14022 14059
imp 14060 89
imp 8937 2595
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 2555 9234
imp 3752 14067
imp 14068 89
imp 14066 14069
imp 14070 89
imp 14071 89
imp 2562 14072
imp 14073 89
imp 14074 89
imp 8921 14075
imp 14076 89
imp 3914 13515
imp 12913 13515
imp 13522 3937
all 14080
all 14081
imp 14082 13542
imp 14083 89
imp 14084 89
imp 262 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
* 1 2336
= 14094 3114
imp 14095 89
imp 14093 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
= 3977 2336
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 12922 14106
imp 3976 14107
imp 14108 89
imp 14101 14109
imp 14110 89
imp 14111 89
imp 14079 14112
imp 14113 89
imp 14114 89
imp 14078 14115
imp 14116 89
= 4116 5
imp 14118 89
all 14119
imp 14120 89
imp 14121 3607
imp 4161 14122
spec 9724 777 9725
spec 14123 51 14124
mp 3976 4447 4447
intro 14126
intro 14127
mp 4114 4447 14128
intro 14129
dne 14130
mp 3976 14125 14131
mp 3914 14132 4447
mp 9714 9715 14133
intro 14134
dne 14135
intro 14136
mp 14078 4447 14137
= 0 3623
= 319 3114
imp 14140 89
all 14141
imp 14142 89
spec 7497 3623 7498
= 319 777
imp 14145 89
all 14146
imp 14147 89
= 319 810
imp 14149 89
all 14150
imp 14151 89
* 810 5
= 319 14153
imp 14154 89
all 14155
imp 14156 89
imp 332 14157
imp 14152 14158
spec 339 606 4447
spec 14159 599 14160
= 0 606
imp 14162 89
= 2 777
imp 14164 89
all 14165
imp 14166 89
spec 9787 606 9788
spec 112 606 4447
mp 14167 14168 14169
subst 206 0 606 4447 9793
mp 6107 4447 14171
intro 14172
mp 14163 14170 14173
mp 14148 14161 14174
= 0 599
imp 14176 89
= 2 606
imp 14178 89
all 14179
imp 14180 89
spec 9787 599 9788
spec 112 599 4447
mp 14181 14182 14183
subst 206 0 599 4447 9793
mp 5251 4447 14185
intro 14186
mp 14177 14184 14187
mp 9770 14175 14188
mp 14143 14144 14189
= 1 3114
refl 3623
law 14192
subst 14191 3623 0 4447 14193
mp 14139 14190 14194
intro 14195
mp 12913 14196 4447
intro 14197
dne 14198
intro 14199
mp 14079 4447 14200
= 9842 13255
imp 14202 89
all 14203
imp 14204 89
+ 13260 2336
= 17 14206
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 14205 14211
imp 14212 89
imp 14213 89
imp 14026 14214
imp 14215 89
imp 14216 89
imp 262 14217
imp 14218 89
imp 14219 89
all 14220
imp 14221 89
imp 14222 89
all 14223
imp 14224 89
* 59 436
= 14226 3623
imp 14227 89
imp 14225 14228
imp 14229 89
spec 14099 59 4447
= 1140 13528
imp 14232 89
all 14233
imp 14234 89
+ 13533 1138
= 17 14236
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
imp 14235 14241
imp 14242 89
imp 14243 89
imp 14082 14244
imp 14245 89
imp 14246 89
imp 262 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
imp 4962 14255
imp 9911 4138
all 14257
all 14258
* 599 127
s 14260
+ 14261 1
= 14262 9918
imp 14263 89
all 14264
imp 14265 89
+ 9923 14260
= 17 14267
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
imp 14266 14272
imp 14273 89
imp 14274 89
imp 14259 14275
imp 14276 89
imp 14277 89
imp 262 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 9496 14286
all 14287
= 649 2873
imp 14289 89
all 14290
imp 14291 89
+ 2878 142
= 17 14293
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
imp 14292 14298
imp 14299 89
imp 14300 89
imp 3824 14301
imp 14302 89
imp 14303 89
imp 262 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
+ 3713 599
= 184 14313
imp 14314 89
all 14315
imp 14316 89
imp 14317 4345
all 14318
all 14319
+ 1511 142
s 14321
* 14322 5
s 14323
= 1140 14324
imp 14325 89
all 14326
imp 14327 89
* 1 14324
+ 14329 1138
= 17 14330
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
imp 14328 14335
imp 14336 89
imp 14337 89
imp 14320 14338
imp 14339 89
imp 14340 89
imp 262 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
all 14347
imp 14348 89
imp 9575 14349
all 14350
all 14351
imp 3967 14352
imp 770 5537
all 14354
all 14355
imp 14356 864
imp 14357 89
imp 14358 89
imp 262 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 1134 5537
all 14368
all 14369
imp 14370 1158
imp 14371 89
imp 14372 89
imp 262 14373
imp 14374 89
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
imp 14367 14381
all 14382
all 14383
imp 9496 14384
all 14385
spec 1175 777 4447
spec 14386 282 14387
spec 14353 5 14388
mp 14312 14389 4447
spec 14288 142 14390
spec 14256 1 14391
mp 8937 14392 4447
mp 14225 4447 14393
* 69 2336
= 14395 1
* 9985 1379
* 2459 9985
= 14398 1
* 606 1379
* 777 9985
= 14401 3753
refl 14400
law 14403
subst 14402 1379 599 4447 14404
= 14398 9986
refl 14397
law 14407
subst 14406 9985 606 4447 14408
subst 14399 14400 3623 14405 14409
* 5 2464
* 1 14411
= 1 14398
* 1 2464
* 5 14414
* 5 8882
* 17 14416
= 14417 1
* 64 2464
spec 9991 2464 9993
* 59 2464
* 69 8882
* 1 8882
= 14422 14423
refl 14421
law 14425
subst 14424 59 64 10000 14426
= 1 14422
spec 84 2464 10010
subst 14428 14421 14415 14429 14426
subst 14418 14421 14419 14427 14430
subst 14418 14419 14412 14420 14431
* 127 1379
* 5 14433
* 142 9985
* 17 14435
= 14436 70
= 14435 1
* 5 2336
= 14439 59
refl 14038
law 14441
subst 14440 436 2464 10494 14442
* 1058 17
* 9979 1
* 5 1428
= 14445 14446
spec 85 127 9992
spec 14447 17 14448
* 341 17
* 2242 127
= 14451 1058
spec 10492 1 10493
refl 14450
law 14454
subst 14452 341 1058 14453 14455
= 1 14451
* 2242 1
* 142 59
= 14458 14459
* 2210 1
* 282 59
= 14461 14462
all 14463
spec 86 127 4447
spec 14464 1 14465
spec 14460 17 14466
subst 14457 14450 14433 14467 14455
subst 14438 14450 14444 14456 14468
subst 14438 14444 14038 14449 14469
subst 14438 14038 14414 14443 14470
refl 14434
law 14472
subst 14437 14433 14414 14471 14473
* 2459 1
* 17 1428
= 14475 14476
spec 10008 127 10009
spec 14477 1379 14478
subst 14399 14434 14415 14474 14479
subst 14399 14415 14412 14432 14480
subst 14413 14397 14412 14481 14408
* 64 436
* 9975 2336
= 14484 9989
refl 14483
law 14486
subst 14485 436 2464 10494 14487
= 14395 14094
refl 14226
law 14490
subst 14489 59 64 10000 14491
subst 14396 14483 14419 14488 14492
subst 14396 14419 14412 14420 14493
subst 14396 14412 14397 14482 14494
subst 14396 14397 3623 14410 14495
mp 14227 14394 14496
intro 14497
mp 14230 14231 14498
intro 14499
mp 14101 4447 14500
= 3977 142
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
= 4162 282
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
= 4162 2210
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
imp 4167 14516
imp 14511 14517
imp 4322 14518
imp 4374 13689
imp 13610 14520
imp 5514 14521
all 14522
spec 2537 777 4447
spec 14523 127 14524
spec 14519 17 14525
mp 4115 14526 4447
imp 6107 2554
= 3261 777
imp 14529 89
imp 3967 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
imp 8764 14506
imp 3976 14536
imp 14537 89
imp 14535 14538
imp 14539 89
imp 14540 89
imp 14528 14541
imp 14542 89
imp 14543 89
imp 3915 14544
imp 14545 89
imp 6192 5251
imp 5267 13004
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
imp 14552 13012
imp 14553 89
imp 14554 89
imp 14547 14555
imp 14556 89
imp 14557 89
imp 5252 14558
imp 14559 89
imp 14560 13011
imp 9457 1415
imp 5687 13076
imp 14563 89
imp 14564 89
all 14565
imp 14566 89
imp 14567 13084
imp 14568 89
imp 14569 89
imp 14562 14570
imp 14571 89
imp 14572 89
imp 5671 14573
imp 14574 89
imp 14575 13083
all 14576
imp 6547 1418
imp 14578 89
imp 14579 89
all 14580
imp 14581 89
imp 1234 5566
imp 5560 14583
imp 14584 89
imp 14582 14585
imp 14586 89
imp 14587 89
imp 1417 14588
imp 14589 89
imp 14590 89
imp 6533 14591
imp 14592 89
imp 14593 14584
all 14594
all 14595
spec 1454 777 4447
spec 14596 606 14597
spec 14577 282 14598
spec 14561 127 14599
mp 14546 14600 4447
mp 3976 14601 14131
mp 8764 14602 4447
mp 14506 14527 14603
imp 5251 1509
imp 4962 11915
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
imp 8701 9284
imp 3976 14611
imp 14612 89
imp 14610 14613
imp 14614 89
imp 14615 89
imp 14605 14616
imp 14617 89
imp 14618 89
imp 4948 14619
imp 14620 89
imp 5004 8758
imp 14622 89
imp 14623 89
all 14624
imp 14625 89
imp 14626 13031
imp 14627 89
imp 14628 89
imp 14528 14629
imp 14630 89
imp 14631 89
imp 4990 14632
imp 14633 89
imp 14634 13030
imp 6192 1415
imp 5687 13004
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 14641 13629
imp 14642 89
imp 14643 89
imp 14636 14644
imp 14645 89
imp 14646 89
imp 5671 14647
imp 14648 89
imp 14649 13628
all 14650
spec 14596 599 14597
spec 14651 142 14652
spec 14635 17 14653
mp 14621 14654 4447
mp 3976 14655 14131
mp 8701 14656 4447
mp 9284 14604 14657
intro 14658
intro 14659
mp 14108 14501 14660
intro 14661
mp 14111 14201 14662
intro 14663
mp 14114 14138 14664
intro 14665
intro 14666
mp 2594 4447 4447
intro 14668
intro 14669
mp 14062 4447 14670
intro 14671
dne 14672
mp 2594 14667 14673
intro 14674
mp 8937 4447 4447
intro 14676
intro 14677
mp 14062 4447 14678
intro 14679
dne 14680
mp 8937 14675 14681
intro 14682
mp 14063 14683 4447
mp 14117 4447 14684
intro 14685
gen 14686
mp 14065 4447 14687
intro 14688
dne 14689
intro 14690
mp 14068 4447 4447
intro 14692
intro 14693
mp 14070 4447 14694
intro 14695
dne 14696
mp 14068 14691 14697
intro 14698
mp 14066 4447 4447
intro 14700
intro 14701
mp 14070 4447 14702
intro 14703
dne 14704
mp 14066 14699 14705
intro 14706
mp 14071 4447 4447
intro 14708
intro 14709
mp 14073 4447 14710
intro 14711
dne 14712
mp 14071 14707 14713
intro 14714
mp 2562 4447 4447
intro 14716
intro 14717
mp 14073 4447 14718
intro 14719
dne 14720
mp 2562 14715 14721
intro 14722
mp 14074 4447 4447
intro 14724
intro 14725
mp 14076 4447 14726
intro 14727
dne 14728
mp 14074 14723 14729
intro 14730
mp 8921 4447 4447
intro 14732
intro 14733
mp 14076 4447 14734
intro 14735
dne 14736
mp 8921 14731 14737
intro 14738
mp 14077 14739 4447
intro 14740
mp 2596 4447 14670
intro 14742
dne 14743
mp 2594 14741 14744
intro 14745
mp 2593 4447 4447
intro 14747
intro 14748
mp 2596 4447 14749
intro 14750
dne 14751
mp 2593 14746 14752
intro 14753
mp 2597 14754 4447
mp 14061 4447 14755
intro 14756
gen 14757
mp 2599 4447 14758
intro 14759
dne 14760
intro 14761
mp 2608 4447 4447
intro 14763
intro 14764
mp 2610 4447 14765
intro 14766
dne 14767
mp 2608 14762 14768
intro 14769
mp 2600 4447 4447
intro 14771
intro 14772
mp 2610 4447 14773
intro 14774
dne 14775
mp 2600 14770 14776
intro 14777
mp 2611 4447 4447
intro 14779
intro 14780
mp 2613 4447 14781
intro 14782
dne 14783
mp 2611 14778 14784
intro 14785
mp 2613 4447 14718
intro 14787
dne 14788
mp 2562 14786 14789
intro 14790
mp 2614 4447 4447
intro 14792
intro 14793
mp 2616 4447 14794
intro 14795
dne 14796
mp 2614 14791 14797
intro 14798
mp 2561 4447 4447
intro 14800
intro 14801
mp 2616 4447 14802
intro 14803
dne 14804
mp 2561 14799 14805
intro 14806
mp 2617 14807 4447
intro 14808
intro 14809
intro 14810
intro 14811
intro 14812
gen 14813
gen 14814
gen 14815
gen 14816
gen 14817
gen 14818
gen 14819
mp 2734 14021 14820
intro 14821
imp 349 931
imp 931 349
imp 14824 89
imp 14823 14825
imp 584 2503
all 14827
imp 455 980
imp 371 14829
all 14830
= 59 161
imp 14832 89
all 14833
imp 14834 89
imp 14835 371
imp 371 14835
imp 14837 89
imp 14836 14838
imp 14839 89
imp 14831 14840
all 14841
spec 2529 5 4447
spec 14842 1 14843
spec 2527 17 14844
mp 1841 4447 4447
intro 14846
intro 14847
mp 1843 4447 14848
intro 14849
dne 14850
spec 1840 1 14851
mp 584 14852 4447
mp 1664 14853 4447
subst 584 1 127 14854 4447
mp 2268 4447 14855
intro 14856
dne 14857
intro 14858
intro 14859
gen 14860
mp 14828 14845 14861
mp 14823 4447 4447
intro 14863
intro 14864
mp 14826 14862 14865
intro 14866
dne 14867
mp 349 14868 4447
mp 931 4447 14869
intro 14870
intro 14871
intro 14872
intro 14873
gen 14874
gen 14875
gen 14876
mp 2538 14822 14877
intro 14878
imp 2468 371
imp 371 2468
imp 14881 89
imp 14880 14882
= 59 8882
imp 14884 89
all 14885
imp 14886 89
imp 14887 503
imp 503 14887
imp 14889 89
imp 14888 14890
imp 14891 89
imp 14831 14892
imp 14835 584
imp 584 14835
imp 14895 89
imp 14894 14896
imp 14897 89
imp 2505 14898
all 14899
spec 2517 5 4447
spec 14900 17 14901
spec 14893 1 14902
mp 2521 14903 4447
mp 14880 4447 4447
intro 14905
intro 14906
mp 14883 14904 14907
intro 14908
dne 14909
= 341 1058
spec 66 17 4447
spec 14911 5 14912
subst 927 69 9975 14913 4447
mp 2468 14910 14914
intro 14915
mp 2522 4447 14916
= 1 436
subst 14918 69 9975 14913 11656
= 70 163
imp 14920 89
all 14921
imp 14922 89
imp 11771 14923
spec 352 1 4447
spec 351 5 14925
spec 14924 17 14926
mp 371 14927 4447
subst 927 9975 69 14919 14928
intro 14929
mp 2523 14917 14930
intro 14931
intro 14932
gen 14933
gen 14934
gen 14935
mp 2530 14879 14936
intro 14937
= 59 163
imp 14939 89
all 14940
imp 14941 89
imp 503 2490
imp 371 14943
all 14944
imp 14945 89
imp 2486 14946
imp 14947 89
imp 14948 89
imp 97 14949
imp 14950 89
= 55 127
imp 14952 89
all 14953
imp 14954 89
imp 584 2490
imp 503 14956
all 14957
imp 14958 89
imp 14955 14959
imp 14960 89
imp 14961 89
imp 2486 14962
imp 14963 89
= 59 2336
imp 14965 89
all 14966
imp 14967 89
* 142 51
= 59 14969
imp 14970 89
all 14971
imp 14972 89
imp 14968 14973
imp 14835 14974
imp 14964 14975
= 55 142
imp 14977 89
all 14978
imp 14979 89
imp 455 2490
imp 584 14981
all 14982
imp 14983 89
imp 14980 14984
imp 14985 89
imp 14986 89
imp 14955 14987
imp 14988 89
= 59 8195
imp 14990 89
all 14991
imp 14992 89
imp 2463 14993
imp 2468 14994
imp 14989 14995
all 14996
imp 2444 584
imp 455 14998
all 14999
imp 15000 89
imp 2436 15001
imp 15002 89
imp 15003 89
imp 2440 15004
imp 15005 89
imp 2458 2468
imp 2463 15007
imp 15006 15008
all 15009
all 15010
spec 2475 1 4447
spec 2474 5 15012
spec 15011 51 15013
spec 14997 17 15014
spec 14976 1 15015
spec 2501 1 4447
spec 2500 5 15017
mp 2505 15018 4447
mp 14951 15016 15019
= 1379 70
spec 14940 17 4447
spec 14911 1 14912
subst 11740 70 1379 15023 11737
mp 15021 15022 15024
intro 15025
mp 14942 15020 15026
mp 2509 15027 4447
subst 927 8195 17 8201 15028
intro 15029
mp 2510 4447 15030
= 70 142
imp 15032 89
all 15033
imp 15034 89
= 70 2242
imp 15036 89
all 15037
imp 15038 89
imp 15035 15039
spec 351 17 14925
spec 15040 5 15041
mp 503 15042 4447
intro 15043
mp 2511 15031 15044
intro 15045
intro 15046
gen 15047
gen 15048
gen 15049
mp 2518 14938 15050
intro 15051
spec 97 5 4447
mp 2486 4447 15053
spec 97 1 4447
mp 97 4447 15055
spec 2478 1 4447
spec 2477 51 15057
spec 14827 1 4447
mp 503 15059 4447
mp 371 15060 4447
mp 980 15058 15061
intro 15062
intro 15063
gen 15064
mp 2493 15056 15065
intro 15066
mp 2496 15054 15067
intro 15068
intro 15069
gen 15070
gen 15071
mp 2502 15052 15072
intro 15073
spec 92 5 4447
subst 931 5 1 4447 15075
intro 15076
gen 15077
gen 15078
mp 2479 15074 15079
intro 15080
= 59 8667
imp 15082 89
all 15083
imp 15084 89
= 59 884
imp 15086 89
all 15087
imp 15088 89
= 59 8670
imp 15090 89
all 15091
imp 15092 89
= 59 3357
imp 15094 89
all 15095
imp 15096 89
imp 15097 371
imp 15093 15098
all 15099
imp 15100 89
imp 15089 15101
imp 15102 89
imp 15103 89
imp 15085 15104
imp 15105 89
imp 15106 89
all 15107
* 282 777
= 59 15109
imp 15110 89
all 15111
imp 15112 89
imp 15113 2162
all 15114
imp 15115 89
imp 371 15116
imp 15117 89
imp 15118 89
imp 15093 15119
imp 15120 89
imp 15121 89
all 15122
imp 15123 89
spec 2427 9979 4447
spec 15124 9985 15125
= 70 8882
imp 15127 89
all 15128
imp 15129 89
= 341 884
imp 15131 89
all 15132
imp 15133 89
= 341 8667
imp 15135 89
all 15136
imp 15137 89
mp 15103 4447 4447
intro 15139
intro 15140
mp 15105 4447 15141
intro 15142
dne 15143
mp 15100 4447 4447
intro 15145
intro 15146
mp 15102 15144 15147
intro 15148
dne 15149
spec 15099 17 15150
= 2454 2454
spec 15136 282 4447
refl 2454
law 15154
mp 15152 15153 15155
intro 15156
mp 15138 15151 15157
= 2459 2459
spec 15132 142 4447
refl 2459
law 15161
mp 15159 15160 15162
intro 15163
mp 15134 15158 15164
* 142 282
= 341 15166
imp 15167 89
all 15168
imp 15169 89
= 70 15166
imp 15171 89
all 15172
imp 15173 89
imp 931 1432
imp 2268 15175
imp 927 1287
imp 1391 15177
all 15178
spec 935 17 4447
spec 15179 5 15180
spec 15176 8882 15181
= 341 3357
imp 15183 89
all 15184
imp 15185 89
= 341 8670
imp 15187 89
all 15188
imp 15189 89
= 59 8938
imp 15191 89
all 15192
imp 15193 89
imp 15194 503
imp 15113 15195
= 70 3357
imp 15197 89
all 15198
imp 15199 89
all 15196
imp 15201 89
imp 15200 15202
= 70 8670
imp 15204 89
all 15205
imp 15206 89
imp 15203 89
imp 15208 89
imp 15207 15209
mp 15208 4447 4447
intro 15211
intro 15212
mp 15210 4447 15213
intro 15214
dne 15215
mp 15201 4447 4447
intro 15217
intro 15218
mp 15203 15216 15219
intro 15220
dne 15221
spec 15196 17 15222
mp 15190 15223 4447
mp 15186 15224 4447
mp 345 15182 15225
= 59 11407
imp 15227 89
all 15228
imp 15229 89
* 282 17
* 15231 1
= 15232 2210
imp 15233 89
all 15234
imp 15235 89
imp 927 15236
* 599 17
* 15238 1
* 599 5
= 15239 15240
imp 15241 89
all 15242
imp 15243 89
imp 927 15244
all 15245
spec 2431 127 4447
spec 15246 1 15247
spec 15237 142 15248
imp 2826 2444
imp 2546 15250
= 1283 599
imp 15252 89
all 15253
imp 15254 89
all 15251
imp 15256 89
imp 15255 15257
= 1283 606
imp 15259 89
all 15260
imp 15261 89
imp 15258 89
imp 15263 89
imp 15262 15264
mp 15263 4447 4447
intro 15266
intro 15267
mp 15265 4447 15268
intro 15269
dne 15270
mp 15256 4447 4447
intro 15272
intro 15273
mp 15258 15271 15274
intro 15275
dne 15276
spec 15251 1 15277
= 14458 8670
imp 15279 89
all 15280
imp 15281 89
imp 15236 927
imp 1553 15283
imp 15244 927
imp 2555 15285
all 15286
spec 1243 127 4447
spec 15287 1 15288
spec 15284 599 15289
mp 1387 15290 4447
= 1 2242
refl 341
law 15293
subst 15292 341 5 4447 15294
mp 15207 4447 4447
intro 15296
intro 15297
mp 15210 4447 15298
intro 15299
dne 15300
subst 15113 5 341 15295 15301
mp 15282 15291 15302
mp 2826 15278 15303
= 14458 3357
imp 15305 89
all 15306
imp 15307 89
spec 15284 282 15289
mp 1387 15309 4447
mp 15200 4447 4447
intro 15311
intro 15312
mp 15203 15216 15313
intro 15314
dne 15315
subst 15194 5 341 15295 15316
mp 15308 15310 15317
mp 2444 15304 15318
mp 455 15249 15319
subst 15230 341 5 4447 15320
mp 15174 15226 15321
mp 15170 4447 15322
intro 15323
gen 15324
mp 930 15165 15325
intro 15326
dne 15327
mp 15130 4447 15328
intro 15329
gen 15330
mp 15108 15126 15331
intro 15332
dne 15333
mp 2468 4447 15334
intro 15335
= 1 2464
= 1058 0
spec 49 17 4447
subst 15338 0 5 12518 15339
refl 9975
law 15341
subst 15337 9975 0 15340 15342
spec 102 1 4447
subst 927 0 9975 15343 15344
mp 2468 4447 15345
intro 15346
mp 1854 15336 15347
intro 15348
dne 15349
intro 15350
intro 15351
intro 15352
gen 15353
gen 15354
gen 15355
gen 15356
gen 15357
mp 2476 15081 15358
intro 15359
* 2336 1
= 15361 161
imp 15362 89
all 15363
imp 15364 89
spec 15363 1 4447
* 2336 5
= 15367 1
* 127 70
* 142 163
= 15370 1428
refl 15369
law 15372
subst 15371 70 5 4447 15373
= 1 15370
= 15370 1
subst 15371 70 1379 15023 15373
subst 15376 14433 14414 14471 15377
subst 15375 15369 14414 15378 15373
* 2464 1
* 8882 5
= 15381 1
* 17 1058
* 127 9979
= 15384 1
* 1379 127
* 9985 1
* 5 341
= 15387 15388
spec 85 17 9992
spec 15389 127 15390
* 70 127
* 163 142
= 15393 3261
refl 15392
law 15395
subst 15394 70 1379 15023 15396
= 1 15393
all 14460
spec 86 17 4447
spec 15399 1 15400
spec 10007 127 15401
subst 15398 15392 15383 15402 15396
subst 15385 15392 15386 15397 15403
subst 15385 15386 14414 15391 15404
* 17 341
* 127 2242
= 15407 341
refl 15406
law 15409
subst 15408 341 1058 14453 15410
* 8882 1
* 127 1428
= 15412 15413
spec 15399 127 15400
spec 15414 1 15415
subst 15382 15406 15383 15411 15416
subst 15382 15383 14414 15405 15417
= 15367 64
refl 1235
law 15420
subst 15419 436 2464 10494 15421
subst 15368 15380 14414 15418 15422
subst 15368 14414 15369 15379 15423
subst 15368 15369 163 15374 15424
mp 1236 15366 15425
intro 15426
mp 15365 4447 15427
intro 15428
gen 15429
mp 926 4447 15430
intro 15431
dne 15432
intro 15433
gen 15434
gen 15435
gen 15436
mp 2432 15360 15437
intro 15438
= 25 17
imp 15440 89
all 15441
imp 15442 89
imp 10836 89
all 15444
imp 15445 89
imp 455 2162
all 15447
imp 15448 89
imp 371 15449
imp 15450 89
imp 15451 89
imp 584 15452
imp 15453 89
imp 15454 89
all 15455
imp 15456 89
imp 15446 15457
= 25 142
imp 15459 89
all 15460
imp 15461 89
imp 15462 2422
all 15463
spec 2425 5 4447
spec 15464 5 15465
spec 15458 1 15466
spec 107 5 4447
mp 15443 15467 15468
gen 15469
gen 15470
mp 2428 15439 15471
intro 15472
= 25 386
imp 15474 89
all 15475
imp 15476 89
imp 15477 2422
all 15478
all 15479
imp 2425 15480
all 15481
= 25 0
imp 15483 89
all 15484
imp 15485 89
imp 15486 2422
all 15487
all 15488
ind 2425
imp 503 2102
all 15491
imp 15492 89
imp 92 15493
imp 15494 89
imp 15495 89
imp 371 15496
imp 15497 89
spec 2420 1 4447
= 70 17
imp 15500 89
all 15501
imp 15502 89
imp 503 503
imp 371 15504
all 15505
imp 15506 89
imp 15503 15507
imp 15508 89
imp 15509 89
imp 927 15510
imp 15511 89
spec 2100 5 4447
mp 15486 15513 4447
subst 2003 5 0 15514 7360
spec 2110 1 4447
subst 15512 0 5 15515 15516
mp 15498 15499 15517
intro 15518
intro 15519
gen 15520
gen 15521
mp 15489 15490 15522
imp 1233 3608
= 2127 17
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
imp 510 15529
imp 15530 89
imp 580 15531
imp 15532 89
imp 15524 15533
imp 15534 89
imp 15535 89
all 15536
spec 2160 1 4447
spec 2159 5 15538
imp 2413 89
all 15540
imp 15541 89
imp 2294 89
all 15543
= 25 282
imp 15545 89
all 15546
imp 15547 89
imp 15548 2422
= 25 599
imp 15550 89
all 15551
imp 15552 89
imp 15553 2422
all 15554
spec 15555 1 4447
spec 15549 17 15556
= 7 648
imp 15558 89
all 15559
imp 15560 89
spec 355 1 4447
spec 354 127 15562
= 128 648
imp 15564 89
all 15565
imp 15566 89
spec 11608 386 11621
mp 15532 4447 4447
intro 15569
intro 15570
mp 15534 4447 15571
intro 15572
dne 15573
= 0 17
imp 15575 89
= 2 127
imp 15577 89
all 15578
imp 15579 89
spec 9787 17 9788
spec 112 17 4447
mp 15580 15581 15582
subst 206 0 17 4447 9793
mp 1233 4447 15584
intro 15585
mp 15576 15583 15586
mp 580 15574 15587
mp 510 4447 4447
intro 15589
intro 15590
mp 15530 15588 15591
intro 15592
dne 15593
mp 510 15568 15594
mp 15567 15595 4447
mp 15561 15563 15596
mp 451 15557 15597
imp 2444 2278
all 15599
imp 15600 89
imp 584 15601
imp 15602 89
imp 15603 89
imp 455 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
spec 15607 1 4447
= 17 127
imp 1509 15611
+ 1283 127
= 15613 142
imp 15614 89
all 15615
imp 15616 89
imp 15617 89
imp 2335 15618
imp 15619 89
imp 6624 15620
imp 15621 89
imp 15612 15622
imp 15623 89
imp 2444 371
imp 584 15625
all 15626
imp 15627 89
imp 455 15628
imp 15629 89
imp 15630 89
imp 503 15631
imp 15632 89
imp 15633 15606
imp 15624 15634
= 5 142
imp 2554 15636
+ 1554 17
= 15638 282
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
imp 770 15643
imp 15644 89
imp 9744 15645
imp 15646 89
imp 15637 15647
imp 15648 89
imp 2826 371
imp 503 15650
all 15651
imp 15652 89
imp 2444 15653
imp 15654 89
imp 15655 89
imp 371 15656
imp 15657 89
imp 2826 15625
all 15659
imp 15660 89
imp 455 15661
imp 15662 89
imp 15663 89
imp 2444 15664
imp 15665 89
imp 15658 15666
imp 15649 15667
all 15668
imp 5251 2388
+ 2601 17
= 15671 127
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
imp 1011 15676
imp 15677 89
imp 9770 15678
imp 15679 89
imp 15670 15680
imp 15681 89
imp 2546 371
imp 503 15683
all 15684
imp 15685 89
imp 2826 15686
imp 15687 89
imp 15688 89
imp 371 15689
imp 15690 89
imp 2546 2171
all 15692
imp 15693 89
imp 503 15694
imp 15695 89
imp 15696 89
imp 2826 15697
imp 15698 89
imp 15691 15699
imp 15682 15700
all 15701
all 15702
spec 2418 127 4447
spec 15703 17 15704
spec 15669 5 15705
spec 15635 1 15706
mp 2405 15707 4447
mp 2294 15708 4447
mp 2413 15610 15709
intro 15710
mp 15609 4447 15711
intro 15712
gen 15713
mp 15544 15598 15714
intro 15715
dne 15716
mp 15542 4447 15717
intro 15718
gen 15719
mp 15537 15539 15720
intro 15721
dne 15722
mp 2422 4447 15723
intro 15724
subst 15512 0 5 12518 15516
mp 15498 15499 15726
intro 15727
mp 2422 4447 15728
intro 15729
mp 1854 15725 15730
intro 15731
dne 15732
intro 15733
gen 15734
gen 15735
intro 15736
gen 15737
mp 15482 15523 15738
mp 2426 15473 15739
intro 15740
imp 455 15625
all 15742
imp 15743 89
imp 455 15744
imp 15745 89
imp 15746 89
imp 584 15747
imp 15748 89
imp 15749 15606
imp 2444 2162
all 15751
imp 15752 89
imp 371 15753
imp 15754 89
imp 15755 89
imp 455 15756
imp 15757 89
imp 503 15625
all 15759
imp 15760 89
imp 455 15761
imp 15762 89
imp 15763 89
imp 371 15764
imp 15765 89
imp 15758 15766
all 15767
spec 2182 17 4447
spec 15768 127 15769
spec 15750 1 15770
+ 142 1283
= 2220 15772
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
all 15777
imp 15778 89
+ 142 15240
+ 282 1554
= 15780 15781
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 15633 15749
imp 15788 15789
* 606 5
+ 282 15791
+ 127 2601
= 15792 15793
imp 15794 89
all 15795
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
imp 455 15650
all 15801
imp 15802 89
imp 2444 15803
imp 15804 89
imp 15805 89
imp 584 15806
imp 15807 89
imp 15808 15658
imp 15800 15809
all 15810
* 777 5
+ 142 15812
+ 127 3753
= 15813 15814
imp 15815 89
all 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
imp 584 15683
all 15822
imp 15823 89
imp 2826 15824
imp 15825 89
imp 15826 89
imp 503 15827
imp 15828 89
imp 15829 15691
imp 15821 15830
all 15831
all 15832
spec 2299 127 4447
spec 15833 5 15834
spec 15811 17 15835
spec 15790 1 15836
imp 1509 1665
+ 1283 5
= 15839 142
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
imp 2345 15844
imp 15845 89
imp 6624 15846
imp 15847 89
imp 15838 15848
imp 15849 89
+ 17 15240
= 15851 15781
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
imp 15850 15858
imp 1415 1838
= 2145 282
imp 15861 89
all 15862
imp 15863 89
imp 15864 89
imp 466 15865
imp 15866 89
imp 328 15867
imp 15868 89
imp 15860 15869
imp 15870 89
+ 599 341
= 2198 15872
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
all 15877
imp 15878 89
imp 15871 15879
all 15880
spec 2386 17 4447
spec 15881 127 15882
spec 15859 5 15883
mp 2405 15884 4447
mp 15779 15837 15885
mp 2294 15886 4447
mp 2286 15771 15887
intro 15888
intro 15889
gen 15890
gen 15891
gen 15892
gen 15893
mp 2419 15741 15894
intro 15895
imp 1233 206
= 11679 142
imp 15898 89
imp 2304 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
imp 580 15904
imp 15905 89
imp 15897 15906
imp 15907 89
imp 15908 89
all 15909
= 2112 282
imp 15911 89
imp 510 15912
imp 15913 89
imp 15914 89
all 15915
imp 15916 89
imp 328 15917
imp 15918 89
imp 2322 15919
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
spec 2330 17 4447
spec 15924 5 15925
+ 282 1428
= 2243 15927
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
all 15932
imp 15933 89
spec 15932 1 4447
+ 5 70
+ 127 4780
= 15936 15937
spec 2378 0 4447
= 2198 1
+ 163 17
= 15941 1
* 127 0
+ 142 15943
= 1 15944
= 15944 1
add0 127
law 15947
= 15944 143
refl 15937
law 15950
subst 15949 4780 0 4782 15951
subst 15946 8305 127 15948 15952
subst 15945 15937 127 15953 15951
= 5 127
imp 1233 15955
+ 341 17
= 15957 142
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
imp 827 15962
imp 15963 89
imp 580 15964
imp 15965 89
imp 15956 15966
imp 15967 89
= 162 282
imp 15969 89
imp 2345 15970
imp 15971 89
imp 15972 89
all 15973
imp 15974 89
imp 447 15975
imp 15976 89
imp 1641 15977
imp 15978 89
imp 1350 1838
+ 1428 5
= 15981 282
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 2304 15986
imp 15987 89
imp 447 15988
imp 15989 89
imp 15980 15990
imp 15991 89
imp 15992 15898
imp 15979 15993
= 7 599
imp 15995 89
all 15996
imp 15997 89
+ 15231 1
= 15999 599
imp 16000 89
imp 15998 16001
imp 16002 89
imp 16003 89
all 16004
imp 16005 89
imp 6624 16006
imp 16007 89
imp 1572 16008
imp 16009 89
imp 1509 2899
= 15839 599
imp 16012 89
all 16013
imp 16014 89
imp 16015 89
imp 2345 16016
imp 16017 89
imp 6624 16018
imp 16019 89
imp 16011 16020
imp 16021 89
imp 16022 2347
imp 16010 16023
all 16024
= 2305 606
imp 16026 89
imp 2304 16027
imp 16028 89
imp 16029 89
all 16030
imp 16031 89
imp 580 16032
imp 16033 89
imp 1417 16034
imp 16035 89
imp 1233 2827
= 2127 606
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
imp 510 16042
imp 16043 89
imp 580 16044
imp 16045 89
imp 16037 16046
imp 16047 89
= 2112 599
imp 16048 16049
imp 16036 16050
all 16051
all 16052
spec 2374 127 4447
spec 16053 17 16054
spec 16025 1 16055
spec 15994 5 16056
mp 15908 16057 4447
mp 15968 16058 4447
subst 15942 127 15937 15954 16059
+ 1379 5
= 1 15941
= 15941 42
refl 2145
law 16064
subst 16063 70 1379 15023 16065
subst 16062 2145 16061 16066 16065
+ 5 1379
spec 5922 1379 5923
= 2198 25
refl 15936
law 16071
subst 16070 70 1379 15023 16072
subst 15940 16068 16061 16069 16073
subst 15940 16061 2145 16067 16074
subst 15940 2145 15937 16060 16075
mp 15938 15939 16076
intro 16077
mp 2380 15935 16078
intro 16079
mp 15934 4447 16080
intro 16081
gen 16082
mp 15910 15926 16083
intro 16084
dne 16085
intro 16086
gen 16087
gen 16088
gen 16089
mp 2387 15896 16090
intro 16091
+ 2336 1
= 16093 282
imp 16094 89
imp 2345 16095
imp 16096 89
imp 16097 89
all 16098
imp 16099 89
imp 447 16100
imp 16101 89
imp 1351 16102
imp 16103 89
imp 15992 2309
imp 16104 16105
imp 447 16106
imp 16022 2350
imp 16010 16108
imp 6624 16109
all 16110
imp 16049 89
imp 510 16112
imp 16113 89
imp 16048 16114
imp 16036 16115
imp 580 16116
all 16117
all 16118
spec 2368 127 4447
spec 16119 17 16120
spec 16111 5 16121
spec 16107 1 16122
mp 580 16123 15587
mp 2316 16124 4447
mp 2138 16125 4447
mp 2113 4447 4447
intro 16127
intro 16128
mp 2115 16126 16129
intro 16130
dne 16131
mp 2113 4447 16132
intro 16133
= 532 1
mp 2126 4447 4447
intro 16136
intro 16137
mp 2137 4447 16138
intro 16139
dne 16140
mp 1233 16141 4447
spec 3 1 4447
= 532 13
= 436 1
* 0 5
spec 49 5 4447
= 436 1379
subst 16148 17 0 4447 11656
subst 16145 16146 0 16147 16149
refl 2112
law 16151
subst 16144 69 0 16150 16152
subst 16135 2 1 16143 16153
subst 16135 1 127 16142 16154
mp 2113 4447 16155
intro 16156
mp 1234 16134 16157
intro 16158
dne 16159
intro 16160
intro 16161
gen 16162
gen 16163
gen 16164
gen 16165
mp 2375 16092 16166
intro 16167
mp 2313 4447 4447
intro 16169
intro 16170
mp 2315 4447 16171
intro 16172
dne 16173
mp 580 16174 4447
= 532 142
imp 16176 89
imp 2393 16177
imp 16178 89
= 2394 282
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
imp 2393 16184
imp 16185 89
imp 2335 16181
imp 16187 89
= 6739 599
imp 16189 89
imp 15998 16190
imp 16191 89
imp 2388 89
imp 12817 16193
= 11636 282
imp 16195 89
imp 598 16196
imp 16197 89
= 752 599
imp 16199 89
all 16200
imp 16201 89
+ 2657 17
= 16203 599
imp 16204 89
imp 16202 16205
imp 16206 89
+ 2210 1
= 16208 599
imp 16209 89
imp 15998 16210
imp 16211 89
imp 11908 2352
imp 16213 89
imp 16212 16214
imp 16207 16215
= 649 606
imp 16217 89
all 16218
imp 16219 89
+ 2698 127
= 16221 606
imp 16222 89
imp 16220 16223
imp 16224 89
= 7 606
imp 16226 89
all 16227
imp 16228 89
+ 15240 1
= 16230 606
imp 16231 89
imp 16229 16232
imp 16233 89
= 282 5
imp 12817 89
imp 16235 16236
imp 16237 89
imp 16234 16238
imp 16225 16239
all 16240
= 8100 777
imp 16242 89
imp 6997 16243
imp 16244 89
+ 15791 1
= 16246 777
imp 16247 89
imp 10867 16248
imp 16249 89
= 599 5
imp 16251 2352
imp 16252 89
imp 16250 16253
imp 16245 16254
all 16255
all 16256
= 752 810
imp 16258 89
all 16259
imp 16260 89
* 777 127
+ 16262 17
= 16263 810
imp 16264 89
imp 16261 16265
imp 16266 89
+ 15812 1
= 16268 810
imp 16269 89
imp 7001 16270
imp 16271 89
imp 16272 2354
imp 16267 16273
all 16274
all 16275
all 16276
= 2337 1249
imp 16278 89
imp 2335 16279
imp 16280 89
= 2346 1249
imp 16282 89
imp 2345 16283
imp 16284 89
imp 16285 2354
imp 16281 16286
all 16287
all 16288
all 16289
all 16290
spec 2361 282 4447
spec 16291 142 16292
spec 16277 127 16293
spec 16257 5 16294
spec 16241 1 16295
spec 16216 17 16296
mp 16198 16297 4447
mp 16188 16298 4447
mp 2388 4447 4447
intro 16300
intro 16301
mp 16194 16299 16302
intro 16303
dne 16304
subst 16192 5 17 16305 4447
intro 16306
mp 2335 4447 4447
mp 16180 16308 4447
intro 16309
mp 16188 16307 16310
mp 2341 4447 16311
intro 16312
gen 16313
mp 16182 4447 16314
intro 16315
dne 16316
intro 16317
mp 16183 4447 4447
intro 16319
intro 16320
mp 16185 4447 16321
intro 16322
dne 16323
mp 16183 16318 16324
intro 16325
mp 2393 4447 4447
intro 16327
intro 16328
mp 16185 4447 16329
intro 16330
dne 16331
mp 2393 16326 16332
intro 16333
imp 1350 15636
imp 447 16186
imp 16336 89
imp 16335 16337
mp 16336 4447 4447
intro 16339
intro 16340
mp 16338 4447 16341
intro 16342
dne 16343
mp 447 16344 4447
mp 16186 16334 16345
intro 16346
mp 2306 4447 4447
intro 16348
intro 16349
mp 2308 4447 16350
intro 16351
dne 16352
mp 2306 16347 16353
intro 16354
mp 2304 4447 4447
intro 16356
intro 16357
mp 2308 4447 16358
intro 16359
dne 16360
mp 2304 16355 16361
intro 16362
mp 2309 16363 4447
mp 16179 4447 16364
intro 16365
gen 16366
mp 2311 16175 16367
intro 16368
dne 16369
intro 16370
intro 16371
intro 16372
gen 16373
gen 16374
gen 16375
gen 16376
mp 2369 16168 16377
intro 16378
imp 7348 332
imp 12770 16380
spec 6634 183 6635
spec 16381 142 16382
imp 112 323
spec 190 0 4447
spec 16384 17 16385
mp 15580 16386 15582
mp 12766 16383 16387
intro 16308
intro 16389
mp 2340 4447 16390
intro 16391
dne 16392
mp 2335 16388 16393
mp 6624 6625 16394
= 142 17
imp 1610 89
imp 16396 16397
imp 16398 89
= 649 6
imp 16400 89
all 16401
imp 16402 89
* 208 142
+ 16404 127
= 16405 599
imp 16406 89
imp 16403 16407
imp 16408 89
* 208 17
+ 16410 5
= 16411 599
imp 16412 89
imp 188 16413
imp 16414 89
= 128 282
imp 16416 89
all 16417
imp 16418 89
= 1344 127
imp 16420 89
all 16421
imp 16422 89
= 1503 5
imp 16424 89
all 16425
imp 16426 89
= 8 599
imp 16428 89
all 16429
imp 16430 89
imp 16431 4900
imp 16427 16432
spec 229 142 4447
spec 16433 17 16434
= 752 183
imp 16436 89
all 16437
imp 16438 89
* 6 127
+ 16440 17
= 16441 606
+ 58 142
= 16443 606
imp 16444 451
imp 16442 16445
imp 16439 16446
= 649 386
imp 16448 89
all 16449
imp 16450 89
+ 1737 127
= 16452 777
+ 1797 282
= 16454 777
imp 16455 219
imp 16453 16456
imp 16451 16457
all 16458
= 3330 648
imp 16460 89
all 16461
imp 16462 89
* 386 5
+ 16464 142
= 16465 810
= 674 810
imp 16467 219
imp 16466 16468
imp 16463 16469
all 16470
all 16471
= 656 1249
= 659 1249
imp 16474 219
imp 16473 16475
imp 654 16476
all 16477
all 16478
all 16479
= 656 1511
= 659 1511
imp 16482 219
imp 16481 16483
imp 654 16484
all 16485
all 16486
all 16487
all 16488
spec 668 599 4447
spec 16489 1 16490
spec 16480 5 16491
spec 16472 127 16492
spec 16459 17 16493
spec 16447 142 16494
mp 188 16495 4447
mp 16412 16496 4447
mp 16406 16497 4447
mp 16423 16435 16498
= 3330 183
imp 16500 89
all 16501
imp 16502 89
* 6 282
+ 16504 142
= 16505 606
+ 58 17
= 16507 606
imp 16508 16431
imp 16506 16509
imp 16503 16510
= 4453 386
imp 16512 89
all 16513
imp 16514 89
+ 1737 282
= 16516 777
+ 1797 127
= 16518 777
imp 16519 219
imp 16517 16520
imp 16515 16521
all 16522
= 8536 648
imp 16524 89
all 16525
imp 16526 89
+ 16464 599
= 16528 810
imp 16529 16468
imp 16527 16530
all 16531
all 16532
spec 16480 127 16491
spec 16533 5 16534
spec 16523 142 16535
spec 16511 17 16536
mp 16403 16537 4447
mp 16406 16538 4447
mp 16412 16539 4447
mp 16419 16499 16540
mp 16396 4447 16541
+ 16404 5
= 16405 16543
= 7603 42
imp 16545 16396
= 4065 13
imp 16547 16235
all 16548
spec 46 127 4447
spec 16549 5 16550
spec 16546 16404 16551
= 16505 1
= 606 1
= 16441 16507
refl 142
law 16556
subst 2899 142 17 16541 16557
refl 16411
law 16559
subst 16555 17 142 16558 16560
= 1 16441
subst 16562 16411 599 4447 16560
subst 16554 16411 16543 16561 16563
subst 16553 599 16543 16564 4447
mp 16544 16552 16565
mp 1610 16542 16566
intro 16567
intro 16568
mp 16412 4447 4447
intro 16570
intro 16571
mp 16414 4447 16572
intro 16573
dne 16574
mp 16412 16569 16575
intro 16576
mp 188 4447 4447
intro 16578
intro 16579
mp 16414 4447 16580
intro 16581
dne 16582
mp 188 16577 16583
intro 16584
+ 1058 17
= 16586 606
imp 16587 89
imp 11616 16588
imp 16589 89
subst 16590 282 208 4447 4447
mp 16415 16585 16591
intro 16592
mp 16406 4447 4447
intro 16594
intro 16595
mp 16408 4447 16596
intro 16597
dne 16598
mp 16406 16593 16599
intro 16600
mp 16403 4447 4447
intro 16602
intro 16603
mp 16408 4447 16604
intro 16605
dne 16606
mp 16403 16601 16607
intro 16608
= 3330 5
imp 16610 89
all 16611
imp 16612 89
+ 10266 142
= 16614 606
imp 16615 89
imp 16613 16616
imp 16617 89
subst 16618 282 208 4447 4447
mp 16409 16609 16619
mp 16399 4447 16620
intro 16621
gen 16622
mp 6620 16395 16623
intro 16624
dne 16625
intro 16626
intro 16627
gen 16628
gen 16629
gen 16630
gen 16631
gen 16632
gen 16633
mp 2362 16379 16634
intro 16635
= 2112 142
imp 16637 89
imp 510 16638
imp 16639 89
imp 16640 89
all 16641
imp 16642 89
imp 16643 89
all 16644
imp 16645 89
imp 332 16646
spec 2124 5 4447
spec 16647 1 16648
mp 332 16649 11725
imp 15910 89
imp 1350 206
imp 2350 89
all 16653
imp 16654 89
imp 447 16655
imp 16656 89
imp 16652 16657
imp 16658 89
imp 16659 89
all 16660
imp 16661 89
spec 16660 5 4447
imp 2309 16104
imp 2350 16010
all 16665
imp 16114 16036
all 16667
all 16668
spec 2320 127 4447
spec 16669 17 16670
spec 16666 5 16671
spec 16664 1 16672
mp 2116 16673 4447
mp 2316 16663 16674
intro 16675
mp 16662 4447 16676
intro 16677
gen 16678
mp 2118 4447 16679
intro 16680
dne 16681
mp 16651 4447 16682
intro 16683
gen 16684
mp 2121 16650 16685
intro 16686
dne 16687
mp 2329 4447 16688
intro 16689
imp 206 1468
* 5 0
+ 16692 1
= 16693 17
imp 16694 89
imp 466 16695
imp 16696 89
imp 16697 89
all 16698
imp 16699 89
imp 332 16700
imp 16701 89
imp 16691 16702
imp 16703 89
spec 2327 0 4447
mp 16691 4447 11987
dne 11666
intro 16707
mp 16701 16706 16708
intro 16709
mp 16704 16705 16710
intro 16711
mp 2329 4447 16712
intro 16713
mp 207 16690 16714
intro 16715
dne 16716
gen 16717
gen 16718
mp 2331 16636 16719
intro 16720
spec 7497 17 7498
= 319 183
imp 16723 89
all 16724
imp 16725 89
imp 201 332
imp 16726 16727
spec 6634 208 6635
spec 16728 17 16729
spec 16384 1 16385
mp 112 16731 11720
mp 323 16730 16732
mp 2115 4447 15591
intro 16734
dne 16735
mp 510 16733 16736
mp 580 16722 16737
subst 1665 17 0 4447 5126
mp 15575 16738 16739
intro 16740
dne 16741
intro 16742
mp 1417 4447 16743
spec 2310 1 4447
mp 2116 16745 4447
intro 16746
intro 16747
mp 2313 16744 16748
intro 16749
intro 16750
gen 16751
gen 16752
gen 16753
gen 16754
mp 2321 16721 16755
intro 16756
+ 127 69
+ 0 70
= 16758 16759
imp 16760 89
all 16761
imp 16762 89
imp 16763 89
all 16764
imp 16765 89
spec 2208 1 4447
spec 2207 5 16767
+ 142 69
= 16769 16759
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
all 16774
imp 16775 89
+ 142 70
= 16758 16777
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
all 16782
imp 16783 89
+ 142 163
+ 282 341
= 16785 16786
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
+ 282 163
+ 17 341
= 16794 16795
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
= 16785 16795
imp 16803 89
all 16804
imp 16805 89
imp 16806 89
all 16807
imp 16808 89
imp 16802 16809
imp 16793 16810
+ 282 2242
= 16812 2253
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
= 16812 2244
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
imp 2251 16826
imp 16819 16827
all 16828
spec 2240 1 4447
spec 2239 5 16830
spec 16829 17 16831
spec 16811 0 16832
+ 127 70
= 16769 16834
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
all 16839
imp 16840 89
= 2198 16786
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 16802 16848
spec 2263 1 4447
spec 2262 17 16850
spec 16849 5 16851
= 70 282
imp 16853 89
all 16854
imp 16855 89
+ 282 15240
+ 17 1554
= 16857 16858
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
all 16863
imp 16864 89
imp 16865 16802
imp 16856 16866
= 341 599
imp 16868 89
all 16869
imp 16870 89
+ 127 15791
+ 17 2601
= 16872 16873
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
all 16878
imp 16879 89
imp 16880 2251
imp 16871 16881
all 16882
spec 2273 1 4447
spec 2272 127 16884
spec 16883 17 16885
spec 16867 5 16886
mp 2283 4447 4447
intro 16888
intro 16889
mp 2285 4447 16890
intro 16891
dne 16892
mp 584 4447 4447
intro 16894
intro 16895
mp 2282 16893 16896
intro 16897
dne 16898
mp 584 16887 16899
mp 2219 16900 4447
mp 16841 16852 16901
mp 16784 16833 16902
spec 2276 1 4447
spec 2275 17 16904
mp 503 4447 4447
intro 16906
intro 16907
mp 2285 4447 16908
intro 16909
dne 16910
mp 503 16905 16911
mp 16776 16903 16912
mp 16766 16768 16913
mp 371 4447 16914
mp 584 4447 16899
imp 2444 503
imp 455 16917
all 16918
imp 16919 89
imp 16856 16920
imp 16921 89
imp 16922 89
imp 15035 16923
mp 16922 4447 4447
intro 16925
intro 16926
mp 16924 4447 16927
intro 16928
dne 16929
mp 16919 4447 4447
intro 16931
intro 16932
mp 16921 16930 16933
intro 16934
dne 16935
spec 16918 1 16936
+ 282 69
= 16938 16759
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
spec 2207 127 16767
= 16938 16777
imp 16947 89
all 16948
imp 16949 89
imp 16950 89
all 16951
imp 16952 89
+ 599 163
= 16954 16786
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
= 16954 16795
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
all 16966
imp 16967 89
imp 16802 16968
imp 16961 16969
+ 606 2242
= 16971 2253
imp 16972 89
all 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
= 16971 2244
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
imp 2251 16985
imp 16978 16986
all 16987
spec 2239 127 16830
spec 16988 17 16989
spec 16970 0 16990
+ 282 70
= 16769 16992
imp 16993 89
all 16994
imp 16995 89
imp 16996 89
all 16997
imp 16998 89
spec 16849 127 16851
= 70 599
imp 17001 89
all 17002
imp 17003 89
= 15792 16873
imp 17005 89
all 17006
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
imp 17011 16802
imp 17004 17012
= 341 606
imp 17014 89
all 17015
imp 17016 89
+ 127 15812
+ 17 3753
= 17018 17019
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 17026 2251
imp 17017 17027
all 17028
spec 2272 142 16884
spec 17029 17 17030
spec 17013 127 17031
mp 455 17032 4447
+ 142 1554
= 16857 17034
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
+ 599 15791
= 17042 16873
imp 17043 89
all 17044
imp 17045 89
imp 17046 89
all 17047
imp 17048 89
+ 17 15791
+ 599 2601
= 17050 17051
imp 17052 89
all 17053
imp 17054 89
imp 17055 89
all 17056
imp 17057 89
imp 17049 17058
+ 17 15812
= 17060 15814
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
all 17065
imp 17066 89
imp 17026 17067
all 17068
spec 2263 142 4447
spec 17069 127 17070
spec 17059 17 17071
mp 17041 17072 4447
mp 15788 17033 17073
mp 16999 17000 17074
mp 16953 16991 17075
mp 503 16905 4447
mp 16776 17076 17077
mp 16945 16946 17078
mp 584 16937 17079
mp 455 17080 4447
intro 17081
intro 17082
gen 17083
mp 2288 16916 17084
intro 17085
mp 2291 16915 17086
intro 17087
intro 17088
intro 17089
gen 17090
gen 17091
gen 17092
gen 17093
mp 2300 16757 17094
intro 17095
+ 0 1428
= 2243 17097
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
+ 17 15943
= 17105 2199
imp 17106 89
all 17107
imp 17108 89
spec 17102 0 4447
+ 5 4780
= 17111 16759
spec 17107 1 4447
= 17105 1
+ 0 163
= 1 17115
= 17115 1
+ 0 1379
spec 3 1379 4447
= 17115 2
refl 16759
law 17121
subst 17120 70 1379 15023 17122
subst 17117 17118 1379 17119 17123
subst 17116 16759 1379 17124 17122
subst 11728 1379 16759 17125 15023
subst 2351 70 16759 17126 11741
add0 5
law 17128
= 17105 25
refl 17111
law 17131
subst 17130 4780 0 4782 17132
subst 17114 4730 5 17129 17133
subst 17114 5 16759 17127 17134
mp 17112 17113 17135
intro 17136
mp 17109 17110 17137
intro 17138
mp 17104 4447 17139
intro 17140
gen 17141
mp 926 4447 17142
intro 17143
dne 17144
intro 17145
gen 17146
gen 17147
mp 2277 17096 17148
intro 17149
+ 127 1554
= 15780 17151
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
all 17156
imp 17157 89
+ 142 2601
= 15792 17159
imp 17160 89
all 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
+ 599 15812
+ 282 3753
= 17167 17168
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
all 17173
imp 17174 89
* 606 436
+ 282 17176
= 17177 17159
imp 17178 89
all 17179
imp 17180 89
spec 17173 69 4447
* 599 69
+ 142 17183
* 599 70
+ 127 17185
= 17184 17186
spec 17179 70 4447
= 17177 1
* 15238 5
+ 142 17190
* 606 127
* 17192 17
+ 282 17193
= 17194 1
+ 282 15238
= 17196 1
= 15780 1
+ 127 15239
* 17192 5
+ 142 17200
= 17201 1
* 1 8123
+ 17203 127
* 606 163
+ 142 17205
= 1 17206
= 17206 1
+ 127 17203
spec 7604 17203 7605
= 17206 143
= 17205 1
* 599 1379
* 606 9985
= 17214 1
* 1 15238
* 5 17192
= 17217 59
spec 11467 17 11468
refl 17216
law 17220
subst 17218 15238 8123 17219 17221
* 9246 17
* 845 1
* 5 2601
= 17224 17225
spec 85 599 9992
spec 17226 17 17227
* 1554 17
* 15791 127
= 17230 1058
spec 11467 1 11468
refl 17229
law 17233
subst 17231 1554 9246 17232 17234
= 1 17230
* 15791 1
* 606 59
= 17237 17238
* 15812 1
* 777 59
= 17240 17241
all 17242
spec 86 599 4447
spec 17243 1 17244
spec 17239 17 17245
subst 17236 17229 17213 17246 17234
subst 17215 17229 17223 17235 17247
subst 17215 17223 17216 17228 17248
subst 17215 17216 17203 17222 17249
= 17205 2601
refl 17185
law 17252
subst 17251 70 1379 15023 17253
subst 17212 17213 17203 17250 17254
refl 17186
law 17256
subst 17211 17185 17203 17255 17257
subst 17208 17209 17204 17210 17258
subst 17207 17186 17204 17259 17257
= 17201 143
= 17200 1
* 8123 1
* 8138 5
= 17264 1
* 17 9246
* 127 845
= 17267 1
* 1379 599
spec 15389 599 15390
* 70 599
* 163 606
= 17272 8114
refl 17271
law 17274
subst 17273 70 1379 15023 17275
= 1 17272
spec 10007 599 15401
subst 17277 17271 17266 17278 17275
subst 17268 17271 17269 17276 17279
subst 17268 17269 17203 17270 17280
* 17 1554
* 127 15791
= 17283 341
refl 17282
law 17285
subst 17284 1554 9246 17232 17286
* 8138 1
* 127 2601
= 17288 17289
spec 15399 599 15400
spec 17290 1 17291
subst 17265 17282 17266 17287 17292
subst 17265 17266 17203 17281 17293
= 17200 64
refl 15239
law 17296
subst 17295 15238 8123 17219 17297
subst 17262 17263 17203 17294 17298
refl 17199
law 17300
subst 17261 15239 17203 17299 17301
subst 17202 17209 17204 17210 17302
subst 17202 17204 17186 17260 17303
+ 142 64
= 15780 17305
= 1 17192
refl 15238
law 17308
subst 17307 15238 282 4447 17309
refl 2212
law 17311
subst 17306 282 15238 17310 17312
subst 17198 17199 17186 17304 17313
subst 17197 2212 17186 17314 4447
+ 282 1379
= 17194 17316
refl 17191
law 17318
subst 17317 15238 282 4447 17319
subst 17195 2211 17186 17315 17320
* 5 8123
+ 17322 142
= 1 17194
+ 142 17322
spec 7557 17322 7558
= 17194 1344
= 17193 1
* 8123 5
* 8138 17
= 17330 1
* 17 937
* 17 606
* 127 17333
= 17334 1
* 9975 599
= 15380 15406
spec 10008 17 10009
spec 17337 599 17338
* 69 599
* 436 606
= 17341 8114
refl 17340
law 17343
subst 17342 69 9975 14913 17344
= 1 17341
= 1235 15369
spec 15399 5 15400
spec 17347 599 17348
subst 17346 17340 17332 17349 17344
subst 17335 17340 17336 17345 17350
subst 17335 17336 17322 17339 17351
* 17 15240
* 606 17
* 127 17354
= 17355 341
spec 11467 5 11468
refl 17353
law 17358
subst 17356 15240 937 17357 17359
spec 17290 5 17291
subst 17331 17353 17332 17360 17361
subst 17331 17332 17322 17352 17362
= 17193 1379
refl 17190
law 17365
subst 17364 15238 8123 17219 17366
subst 17328 17329 17322 17363 17367
subst 17327 17190 17322 17368 17319
subst 17195 17325 17323 17326 17369
subst 17324 17191 17323 17370 17319
= 17177 1344
= 17176 1
* 599 9975
* 606 2464
= 17375 1
* 5 15238
* 17 17192
= 17378 70
refl 17377
law 17380
subst 17379 15238 8123 17219 17381
* 937 17
* 17333 1
* 17 2601
= 17384 17385
spec 10008 599 10009
spec 17386 17 17387
* 15240 17
* 17354 127
= 17390 1058
refl 17389
law 17392
subst 17391 15240 937 17357 17393
= 1 17390
* 17354 1
* 606 70
= 17396 17397
spec 17243 5 17244
spec 17398 17 17399
subst 17395 17389 17374 17400 17393
subst 17376 17389 17383 17394 17401
subst 17376 17383 17377 17388 17402
subst 17376 17377 17322 17382 17403
= 17176 2601
refl 17183
law 17406
subst 17405 69 9975 14913 17407
subst 17373 17374 17322 17404 17408
refl 17184
law 17410
subst 17372 17183 17322 17409 17411
subst 17189 17325 17323 17326 17412
subst 17189 17323 17191 17371 17413
subst 17189 17191 17186 17321 17414
mp 17187 17188 17415
intro 17416
mp 17181 17182 17417
intro 17418
mp 17175 4447 17419
intro 17420
gen 17421
mp 2215 4447 17422
intro 17423
dne 17424
mp 17166 4447 17425
intro 17426
gen 17427
mp 2218 4447 17428
intro 17429
dne 17430
mp 17158 4447 17431
intro 17432
gen 17433
mp 2267 4447 17434
intro 17435
dne 17436
intro 17437
intro 17438
gen 17439
gen 17440
gen 17441
gen 17442
mp 2274 17150 17443
intro 17444
spec 15786 1 4447
= 2244 2243
spec 15774 5 4447
+ 142 15231
= 1 17449
refl 2243
law 17451
subst 17450 2243 2244 4447 17452
mp 17447 17448 17453
intro 17454
mp 15776 17446 17455
intro 17456
mp 15788 4447 17457
intro 17458
gen 17459
mp 2247 4447 17460
intro 17461
dne 17462
mp 15779 4447 17463
intro 17464
gen 17465
mp 2250 4447 17466
intro 17467
dne 17468
intro 17469
gen 17470
gen 17471
gen 17472
mp 2264 17445 17473
intro 17474
= 16857 17151
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
all 17480
imp 17481 89
= 17042 17159
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
all 17487
imp 17488 89
+ 606 15812
= 17490 17168
imp 17491 89
all 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
+ 777 14153
+ 599 3977
= 17498 17499
imp 17500 89
all 17501
imp 17502 89
imp 17503 89
all 17504
imp 17505 89
* 777 148
+ 606 17507
= 17508 17168
imp 17509 89
all 17510
imp 17511 89
spec 17504 150 4447
* 606 150
+ 599 17514
* 606 25
+ 142 17516
= 17515 17517
spec 17510 25 4447
= 17508 1
+ 599 17192
+ 17521 15791
* 777 142
+ 606 17523
* 777 17
+ 17524 17525
= 17526 1
+ 282 17354
+ 17528 15791
+ 599 16262
+ 17530 17525
= 17531 1
+ 15792 17354
+ 599 17525
+ 17534 16262
= 17535 1
+ 17159 17354
+ 282 15812
+ 17538 16262
= 17539 1
+ 17333 142
+ 8114 17541
* 777 150
+ 282 17543
= 1 17544
= 17544 1
+ 8114 17333
+ 142 17547
* 127 777
+ 1012 17549
+ 282 17550
= 17551 1
+ 142 17333
+ 8114 17553
+ 282 17549
+ 1012 17555
+ 1012 1
= 17556 17557
spec 7557 17333 7558
refl 17554
law 17560
subst 17558 17553 17541 17559 17561
+ 282 17557
+ 1012 1344
= 17563 17564
spec 7597 8114 7598
spec 17565 17333 17566
subst 17552 17554 17542 17562 17567
= 17544 1344
= 17543 1
* 606 42
+ 5 127
* 777 17572
= 17573 1
+ 2601 17354
+ 15812 16262
= 17576 1
+ 8114 17354
+ 1012 16262
= 17579 17557
= 3753 9392
spec 66 606 4447
spec 17581 17 17582
refl 17578
law 17584
subst 17580 17354 17333 17583 17585
+ 1 16262
= 17576 17587
spec 17581 1 17582
refl 17575
law 17590
subst 17588 2601 8114 17589 17591
subst 17577 17578 17547 17586 17592
* 777 8
+ 15812 3753
= 17594 17595
* 810 8
+ 14153 3977
= 17597 17598
all 17599
spec 74 606 4447
spec 17600 1 17601
spec 17596 17 17602
subst 17574 17575 17547 17593 17603
= 17543 3753
spec 8298 1 8299
refl 17516
law 17607
subst 17605 25 42 17606 17608
subst 17570 17571 17547 17604 17609
refl 17517
law 17611
subst 17569 17516 17547 17610 17612
subst 17546 17548 17542 17568 17613
subst 17545 17517 17542 17614 17612
+ 8114 142
+ 17616 17333
+ 1012 282
+ 17618 17549
= 17619 1
+ 17618 1
= 17621 17564
* 17 810
+ 17623 5
+ 17624 1
+ 17623 8
= 17625 17626
all 17627
spec 23 8114 4447
spec 17628 142 17629
spec 17622 17333 17630
subst 17620 17554 17542 17562 17631
+ 17616 17354
+ 17618 16262
= 17634 17621
refl 17633
law 17636
subst 17635 17354 17333 17583 17637
= 17539 17587
= 17538 1
+ 142 8114
spec 7557 8114 7558
= 17538 1344
refl 17159
law 17644
subst 17643 2601 8114 17589 17645
subst 17640 17641 17616 17642 17646
refl 17537
law 17648
subst 17639 17159 17616 17647 17649
subst 17540 17633 17617 17638 17650
subst 17540 17617 17542 17632 17651
subst 17540 17542 17517 17615 17652
= 17535 17587
refl 17533
law 17655
subst 17654 15792 17159 4447 17656
subst 17536 17537 17517 17653 17657
+ 17333 282
+ 845 17659
= 1 17535
+ 845 282
+ 17662 17333
* 17 777
+ 17664 599
+ 17665 17549
= 17666 1
+ 282 17333
+ 845 17668
+ 599 17549
+ 17664 17670
+ 17664 1
= 17671 17672
spec 5895 17333 5896
refl 17669
law 17675
subst 17673 17668 17659 17674 17676
+ 17665 1
+ 17664 1503
= 17678 17679
* 127 810
+ 17681 5
+ 17682 1
+ 17681 8
= 17683 17684
all 17685
spec 23 845 4447
spec 17686 282 17687
spec 17680 17333 17688
subst 17667 17669 17660 17677 17689
+ 17662 17354
+ 17665 16262
= 17692 17678
refl 17691
law 17694
subst 17693 17354 17333 17583 17695
= 17534 1
+ 282 845
spec 5895 845 5896
= 17534 1503
spec 17581 5 17582
refl 15792
law 17702
subst 17700 15791 845 17701 17703
subst 17697 17698 17662 17699 17704
subst 17654 15792 17662 17705 17656
subst 17536 17691 17663 17696 17706
subst 17536 17663 17660 17690 17707
subst 17661 17533 17660 17708 17656
+ 17659 845
+ 17549 599
+ 17711 17664
= 17712 1
+ 17333 17662
+ 17549 17672
+ 17549 1
+ 17664 17716
= 17715 17717
* 142 810
+ 17719 8
+ 17719 1
+ 5 17721
= 17720 17722
all 17723
spec 34 17333 4447
spec 17724 845 17725
spec 17718 282 17726
+ 17333 17698
+ 599 17664
+ 17549 17729
= 17730 17716
refl 17728
law 17732
subst 17731 17698 17662 17699 17733
+ 17711 1
+ 17549 1503
= 17735 17736
+ 17719 5
+ 17738 1
= 17739 17720
all 17740
spec 23 17333 4447
spec 17741 282 17742
spec 17737 845 17743
subst 17713 17728 17714 17734 17744
subst 17713 17714 17660 17727 17745
+ 17659 15791
+ 17711 17525
= 17748 17735
refl 17747
law 17750
subst 17749 15791 845 17701 17751
+ 1 17525
= 17531 17753
= 17530 1
= 17530 1503
refl 17528
law 17757
subst 17756 17354 17333 17583 17758
subst 17755 17668 17659 17674 17759
refl 17529
law 17761
subst 17754 17528 17659 17760 17762
subst 17532 17747 17710 17752 17763
subst 17532 17710 17660 17746 17764
subst 17532 17660 17533 17709 17765
subst 17532 17533 17517 17658 17766
= 17526 17753
refl 17522
law 17769
subst 17768 17521 17528 4447 17770
subst 17527 17529 17517 17767 17771
+ 8138 599
+ 845 17773
= 1 17526
+ 17773 845
+ 8354 606
+ 17777 17664
= 17778 1
+ 845 599
+ 8138 17780
+ 8354 17672
+ 17664 8356
= 17782 17783
* 282 810
+ 17785 8
+ 17785 1
+ 5 17787
= 17786 17788
all 17789
spec 34 8138 4447
spec 17790 845 17791
spec 17784 599 17792
+ 599 845
+ 8138 17794
+ 606 17664
+ 8354 17796
= 17797 8356
spec 8153 845 8154
refl 17795
law 17800
subst 17798 17794 17780 17799 17801
+ 17777 1
+ 8354 2556
= 17803 17804
+ 17785 5
+ 17806 1
= 17807 17786
all 17808
spec 23 8138 4447
spec 17809 599 17810
spec 17805 845 17811
subst 17779 17795 17781 17802 17812
subst 17779 17781 17774 17793 17813
+ 17773 15791
+ 17777 17525
= 17816 17803
refl 17815
law 17818
subst 17817 15791 845 17701 17819
= 17524 1
+ 599 8138
spec 8153 8138 8154
= 17524 2556
spec 17581 127 17582
refl 17521
law 17826
subst 17824 17192 8138 17825 17827
subst 17821 17822 17773 17823 17828
subst 17768 17521 17773 17829 17770
subst 17527 17815 17776 17820 17830
subst 17527 17776 17774 17814 17831
subst 17775 17522 17774 17832 17770
+ 845 8138
+ 599 17834
+ 17664 8354
+ 606 17836
= 17837 1
+ 845 17822
+ 606 8354
+ 17664 17840
= 17841 17672
refl 17839
law 17843
subst 17842 17822 17773 17823 17844
+ 606 17672
+ 17664 2556
= 17846 17847
spec 8165 845 8166
spec 17848 8138 17849
subst 17838 17839 17774 17845 17850
= 17508 2556
= 17507 1
* 606 17572
* 777 12045
= 17855 1
+ 15791 17192
+ 17525 17523
= 17858 1
+ 845 17192
+ 17664 17523
= 17861 17672
refl 17860
law 17863
subst 17862 17192 8138 17825 17864
+ 1 17523
= 17858 17866
refl 17857
law 17868
subst 17867 15791 845 17701 17869
subst 17859 17860 17834 17865 17870
* 777 25
+ 17525 3753
= 17872 17873
spec 17600 5 17601
spec 17874 127 17875
subst 17856 17857 17834 17871 17876
= 17507 3753
spec 7604 5 7605
refl 17514
law 17880
subst 17878 150 17572 17879 17881
subst 17853 17854 17834 17877 17882
refl 17515
law 17884
subst 17852 17514 17834 17883 17885
subst 17520 17835 17774 17851 17886
subst 17520 17774 17522 17833 17887
subst 17520 17522 17517 17772 17888
mp 17518 17519 17889
intro 17890
mp 17512 17513 17891
intro 17892
mp 17506 4447 17893
intro 17894
gen 17895
mp 17162 4447 17896
intro 17897
dne 17898
mp 17497 4447 17899
intro 17900
gen 17901
mp 17165 4447 17902
intro 17903
dne 17904
mp 17489 4447 17905
intro 17906
gen 17907
mp 2215 4447 17908
intro 17909
dne 17910
mp 17482 4447 17911
intro 17912
gen 17913
mp 2218 4447 17914
intro 17915
dne 17916
intro 17917
intro 17918
gen 17919
gen 17920
gen 17921
gen 17922
mp 2241 17475 17923
intro 17924
+ 127 161
= 1428 17926
imp 17927 89
all 17928
imp 17929 89
= 1428 161
imp 17931 89
all 17932
imp 17933 89
= 1283 8387
imp 17935 89
all 17936
imp 17937 89
= 1283 142
imp 17939 89
all 17940
imp 17941 89
imp 17938 17942
imp 1287 17943
= 1554 18
imp 17945 89
all 17946
imp 17947 89
= 1554 17
imp 17949 89
all 17950
imp 17951 89
imp 17948 17952
imp 1597 17953
all 17954
spec 2196 127 4447
spec 17955 17 17956
spec 17944 163 17957
= 163 163
spec 17932 5 4447
refl 163
law 17961
mp 17959 17960 17962
intro 17963
mp 17934 17958 17964
= 341 2198
spec 17928 1 4447
= 2242 1
= 1 17926
refl 2198
law 17970
subst 17969 2198 2199 4447 17971
+ 0 2242
= 1 17973
= 17973 1
+ 0 1058
spec 3 1058 4447
= 17973 2
refl 2199
law 17979
subst 17978 341 1058 14453 17980
subst 17975 17976 1058 17977 17981
subst 17974 2199 1058 17982 17980
subst 17968 1058 2199 17983 14453
subst 17968 2199 2198 17972 17984
mp 17966 17967 17985
intro 17986
mp 17930 17965 17987
mp 2268 4447 17988
intro 17989
gen 17990
mp 2202 4447 17991
intro 17992
dne 17993
mp 345 4447 17994
intro 17995
gen 17996
mp 2205 4447 17997
intro 17998
dne 17999
intro 18000
gen 18001
gen 18002
mp 2209 17925 18003
intro 18004
= 341 5853
imp 18006 89
all 18007
imp 18008 89
= 1428 17
imp 18010 89
all 18011
imp 18012 89
= 1428 18
imp 18014 89
all 18015
imp 18016 89
imp 18017 1432
imp 18013 18018
spec 11649 1 11650
spec 18019 5 18020
mp 931 18021 4447
subst 1432 8 13 5924 4447
mp 18009 18022 18023
intro 18024
intro 18025
gen 18026
gen 18027
gen 18028
mp 2197 18005 18029
intro 18030
= 1428 2654
imp 18032 89
all 18033
= 1283 127
imp 18035 89
all 18036
imp 18037 89
+ 6806 1
= 18039 142
imp 18040 89
all 18041
imp 18042 89
spec 102 142 4447
subst 1597 0 17 16739 18044
intro 18045
= 128 0
imp 18047 89
all 18048
imp 18049 89
spec 2100 17 4447
+ 7535 1
+ 0 142
= 18052 18053
imp 18054 89
all 18055
imp 18056 89
+ 0 5
= 8388 18058
imp 18059 89
all 18060
imp 18061 89
= 143 0
imp 18063 89
all 18064
imp 18065 89
imp 18062 18066
= 7566 18
imp 18068 89
all 18069
imp 18070 89
imp 18071 11701
all 18072
spec 181 17 4447
spec 18073 0 18074
spec 18067 127 18075
= 18039 18053
imp 18077 89
all 18078
imp 18079 89
= 18052 6806
imp 18081 89
all 18082
imp 18083 89
= 7563 6810
imp 18085 89
all 18086
imp 18087 89
+ 6810 1
= 18089 5
imp 18090 89
all 18091
imp 18092 89
= 7563 5
imp 18094 89
all 18095
imp 18096 89
imp 18093 18097
imp 18088 18098
+ 0 127
+ 282 599
+ 18101 1
= 18102 17
imp 18103 89
all 18104
imp 18105 89
= 18102 5
imp 18107 89
all 18108
imp 18109 89
imp 123 18110
imp 18106 18111
all 18112
+ 17 127
spec 140 18114 4447
spec 18113 2654 18115
spec 18099 18100 18116
= 18114 2654
= 7535 1
imp 18119 18097
spec 125 18114 4447
spec 18120 2654 18121
spec 7604 17 7605
refl 2654
law 18124
subst 13200 2654 18114 18123 18125
mp 18118 18122 18126
mp 18084 18117 18127
= 143 18053
imp 18129 89
all 18130
imp 18131 89
= 18089 282
imp 18133 89
all 18134
imp 18135 89
imp 11705 18093
imp 18136 18137
+ 599 282
+ 18139 1
= 18140 17
imp 18141 89
all 18142
imp 18143 89
= 18140 5
imp 18145 89
all 18146
imp 18147 89
imp 123 18148
imp 18144 18149
all 18150
spec 140 2654 4447
spec 18151 127 18152
spec 18138 18100 18153
mp 18043 18154 4447
= 127 18100
imp 10671 11705
spec 125 127 4447
spec 18157 18100 18158
= 1 18053
spec 3 127 4447
refl 18100
law 18162
subst 18160 18100 127 18161 18163
mp 18156 18159 18164
mp 18132 18155 18165
mp 18080 18128 18166
mp 18057 18076 18167
mp 18050 18051 18168
mp 1233 18046 18169
intro 18170
= 16208 142
imp 18172 89
all 18173
imp 18174 89
= 18039 2210
imp 18176 89
all 18177
imp 18178 89
= 18089 15238
imp 18180 89
all 18181
imp 18182 89
+ 15238 1
= 18184 5
imp 18185 89
all 18186
imp 18187 89
imp 18188 18093
imp 18183 18189
spec 18151 1428 18152
spec 18190 127 18191
= 2654 1428
= 6806 1
imp 18194 18093
spec 125 2654 4447
spec 18195 1428 18196
= 1 2210
refl 1428
law 18199
subst 18198 1428 2654 4447 18200
mp 18193 18197 18201
mp 18179 18192 18202
= 15999 142
imp 18204 89
all 18205
imp 18206 89
= 16208 15231
imp 18208 89
all 18209
imp 18210 89
= 18184 14260
imp 18212 89
all 18213
imp 18214 89
+ 14260 1
= 18216 5
imp 18217 89
all 18218
imp 18219 89
imp 18220 18188
imp 18215 18221
+ 17192 1
= 18223 17
imp 18224 89
all 18225
imp 18226 89
= 18223 5
imp 18228 89
all 18229
imp 18230 89
imp 123 18231
imp 18227 18232
all 18233
spec 140 1428 4447
spec 18234 2242 18235
spec 18222 127 18236
= 1344 282
imp 18238 89
all 18239
imp 18240 89
= 1503 599
imp 18242 89
all 18243
imp 18244 89
= 18184 15240
imp 18246 89
all 18247
imp 18248 89
imp 123 18249
imp 18245 18250
= 2556 606
imp 18252 89
all 18253
imp 18254 89
+ 17354 1
= 18256 15791
imp 18257 89
all 18258
imp 18259 89
imp 123 18260
imp 18255 18261
all 18262
= 3707 127
imp 18264 89
all 18265
imp 18266 89
+ 17525 1
= 18268 163
imp 18269 89
all 18270
imp 18271 89
imp 123 18272
imp 18267 18273
all 18274
all 18275
spec 172 142 4447
spec 18276 142 18277
spec 18263 1 18278
spec 18251 5 18279
spec 107 142 4447
mp 18241 18280 18281
imp 375 367
spec 221 5 4447
spec 18283 1 18284
mp 215 18285 4447
mp 219 18282 18286
mp 18211 18237 18287
= 2242 127
= 15231 1
imp 18290 18220
spec 125 2242 4447
spec 18291 127 18292
mp 18289 18293 4447
mp 18207 18288 18294
mp 18175 18203 18295
mp 18043 18171 18296
mp 18038 4447 18297
intro 18298
= 1554 142
imp 18300 89
all 18301
imp 18302 89
spec 18301 1 4447
= 15772 6806
+ 1 15240
= 18306 7603
= 15240 142
imp 18307 18308
+ 1 17354
= 18310 13
= 17354 5
imp 18311 18312
all 18313
spec 46 1283 4447
spec 18314 127 18315
spec 18309 142 18316
= 16857 1
+ 15231 1283
+ 14260 15240
= 18320 1
* 282 25
* 599 150
= 18323 1
= 18323 1554
refl 18322
law 18326
subst 18325 25 5 4447 18327
subst 18324 2210 6806 4447 18328
= 1 18323
* 599 128
+ 14260 1554
= 18331 18332
* 606 8
+ 15791 2601
= 18334 18335
all 18336
spec 74 282 4447
spec 18337 17 18338
spec 18333 1 18339
subst 18330 18322 18319 18340 18327
subst 18321 18322 6806 18329 18341
= 16857 18306
= 1 14260
refl 15231
law 18345
subst 18344 15231 142 4447 18346
refl 15772
law 18348
subst 18343 142 15231 18347 18349
subst 18318 18319 6806 18342 18350
mp 18305 18317 18351
mp 18035 18304 18352
intro 18353
mp 18303 4447 18354
intro 18355
gen 18356
mp 122 4447 18357
intro 18358
dne 18359
mp 18038 4447 18360
intro 18361
mp 215 18299 18362
intro 18363
dne 18364
mp 18038 4447 18365
intro 18366
gen 18367
mp 18034 4447 18368
intro 18369
dne 18370
mp 18013 4447 18371
intro 18372
gen 18373
mp 344 4447 18374
intro 18375
dne 18376
intro 18377
intro 18378
gen 18379
gen 18380
gen 18381
mp 2192 18031 18382
intro 18383
mp 2167 4447 4447
intro 18385
intro 18386
mp 2169 4447 18387
intro 18388
dne 18389
mp 371 4447 4447
intro 18391
intro 18392
mp 2166 18390 18393
intro 18394
dne 18395
mp 371 4447 18396
mp 2169 4447 16908
intro 18398
dne 18399
mp 503 4447 18400
imp 584 503
imp 455 18402
all 18403
imp 18404 89
imp 11771 18405
imp 18406 89
imp 18407 89
imp 15035 18408
mp 18407 4447 4447
intro 18410
intro 18411
mp 18409 4447 18412
intro 18413
dne 18414
mp 18404 4447 4447
intro 18416
intro 18417
mp 18406 18415 18418
intro 18419
dne 18420
spec 18403 1 18421
mp 584 18422 4447
mp 503 18423 4447
intro 18424
intro 18425
gen 18426
mp 2173 18401 18427
intro 18428
mp 2176 18397 18429
intro 18430
intro 18431
gen 18432
gen 18433
gen 18434
mp 2183 18384 18435
intro 18436
imp 2138 89
all 18438
imp 18439 89
imp 15992 89
all 18441
imp 18442 89
spec 18441 1 4447
imp 2309 15992
imp 2350 16022
all 18446
imp 16114 16048
all 18448
all 18449
spec 2142 127 4447
spec 18450 17 18451
spec 18447 5 18452
spec 18445 1 18453
mp 2116 18454 4447
mp 2138 18444 18455
intro 18456
mp 18443 4447 18457
intro 18458
gen 18459
mp 2118 4447 18460
intro 18461
dne 18462
mp 18440 4447 18463
intro 18464
gen 18465
mp 2121 16650 18466
intro 18467
dne 18468
mp 2159 4447 18469
intro 18470
= 5 5
imp 206 18472
+ 59 17
= 18474 17
imp 18475 89
all 18476
imp 18477 89
imp 18478 89
imp 201 18479
imp 18480 89
imp 332 18481
imp 18482 89
imp 18473 18483
imp 18484 89
spec 2157 5 4447
intro 7360
mp 18473 4447 18487
mp 18482 18488 16708
intro 18489
mp 18485 18486 18490
intro 18491
mp 2159 4447 18492
intro 18493
mp 207 18471 18494
intro 18495
dne 18496
gen 18497
gen 18498
mp 2161 18437 18499
intro 18500
mp 2126 4447 16743
mp 510 4447 16736
spec 2129 5 4447
mp 2115 4447 16129
intro 18505
dne 18506
mp 2113 18504 18507
intro 18508
mp 2131 18503 18509
intro 18510
intro 18511
mp 2135 18502 18512
intro 18513
intro 18514
gen 18515
gen 18516
gen 18517
gen 18518
mp 2143 18501 18519
intro 18520
spec 425 1 4447
mp 332 18522 4447
imp 15904 89
all 18524
imp 18525 89
imp 15917 89
all 18527
imp 18528 89
subst 2003 5 208 4447 7360
= 7 183
imp 18531 89
all 18532
imp 18533 89
+ 1797 5
= 18535 142
imp 18536 89
all 18537
imp 18538 89
imp 18539 89
imp 18534 18540
imp 18541 89
imp 18542 89
all 18543
spec 403 1 4447
spec 402 17 18545
+ 16464 1
= 18547 282
imp 18548 89
imp 15561 18549
imp 18550 89
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
all 18555
imp 18556 89
= 7 650
imp 18558 89
all 18559
imp 18560 89
+ 655 1
= 18562 599
imp 18563 89
imp 18561 18564
imp 18565 89
imp 18566 89
all 18567
imp 18568 89
imp 18569 89
all 18570
imp 18571 89
spec 18570 1 4447
imp 673 18537
imp 18574 89
spec 18552 5 4447
mp 673 4447 4447
mp 18536 18577 4447
intro 18578
mp 18575 18576 18579
intro 18580
mp 18554 18573 18581
intro 18582
mp 18572 4447 18583
intro 18584
gen 18585
mp 18538 4447 18586
intro 18587
dne 18588
intro 18589
mp 18539 4447 4447
intro 18591
intro 18592
mp 18541 4447 18593
intro 18594
dne 18595
mp 18539 18590 18596
intro 18597
mp 18534 4447 4447
intro 18599
intro 18600
mp 18541 4447 18601
intro 18602
dne 18603
mp 18534 18598 18604
intro 18605
mp 18542 18606 4447
mp 18557 4447 18607
intro 18608
gen 18609
mp 18544 18546 18610
intro 18611
dne 18612
subst 18529 208 5 18530 18613
mp 18526 4447 18614
intro 18615
gen 18616
mp 211 18523 18617
intro 18618
dne 18619
intro 18620
gen 18621
gen 18622
mp 2125 18521 18623
intro 18624
mp 102 4447 15344
spec 92 1 4447
mp 92 4447 18627
gen 12018
mp 2104 18628 18629
intro 18630
mp 2107 18626 18631
intro 18632
gen 18633
mp 2111 18625 18634
intro 18635
spec 229 1 4447
spec 228 0 18637
mp 2099 18638 4447
mp 112 18639 11720
intro 18640
gen 18641
mp 2101 18636 18642
intro 18643
imp 2632 2595
imp 18645 89
imp 18646 89
all 18647
imp 18648 89
imp 18649 2609
imp 18650 89
imp 18651 89
imp 2757 18652
imp 18653 89
imp 18654 89
imp 2618 18655
imp 18656 89
imp 3531 2759
imp 18658 89
imp 18659 89
all 18660
imp 18661 89
imp 18662 2767
imp 18663 89
imp 18664 89
imp 10023 18665
imp 18666 89
imp 18667 89
imp 3517 18668
imp 18669 89
= 17 142
imp 18670 18671
imp 18657 18672
imp 8775 11908
imp 13435 18674
all 18675
all 18676
imp 6192 1350
imp 4152 9354
imp 18679 89
imp 18680 89
all 18681
imp 18682 89
imp 18683 9367
imp 18684 89
imp 18685 89
imp 18678 18686
imp 18687 89
imp 18688 89
imp 4121 18689
imp 18690 89
imp 5437 13004
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
imp 18696 13012
imp 18697 89
imp 18698 89
imp 14636 18699
imp 18700 89
imp 18701 89
imp 5421 18702
imp 18703 89
imp 18704 1610
imp 18691 18705
all 18706
all 18707
all 18708
imp 4359 1543
imp 18710 89
imp 18711 89
all 18712
imp 18713 89
imp 1553 9471
imp 4368 18715
imp 18716 89
imp 18714 18717
imp 18718 89
imp 18719 89
imp 1510 18720
imp 18721 89
imp 18722 89
imp 4328 18723
imp 18724 89
imp 12412 1610
imp 18725 18726
all 18727
all 18728
all 18729
all 18730
spec 1617 282 4447
spec 18731 142 18732
spec 18709 5 18733
spec 18677 1 18734
spec 11939 127 18735
spec 18673 17 18736
mp 1609 18737 4447
mp 1570 18738 4447
mp 15955 4447 18739
intro 18740
gen 18741
mp 2088 4447 18742
intro 18743
dne 18744
intro 18745
gen 18746
intro 18747
gen 18748
gen 18749
gen 18750
gen 18751
mp 2096 18644 18752
intro 18753
imp 1796 89
all 18755
spec 1972 5 4447
imp 1908 89
all 18758
imp 18759 89
imp 1671 1993
imp 18761 1728
imp 18762 89
imp 18763 89
all 18764
spec 2038 1 4447
spec 2037 5 18766
imp 2898 3693
imp 18768 89
imp 18769 89
all 18770
imp 18771 89
imp 18772 89
all 18773
imp 18774 89
spec 18773 1 4447
imp 2042 1199
imp 18777 89
imp 18778 89
imp 262 18779
imp 18780 89
imp 18781 89
all 18782
imp 18783 89
imp 18784 89
all 18785
imp 18786 89
imp 18787 18764
imp 18788 89
spec 1906 5 4447
mp 18787 4447 4447
mp 18763 18791 4447
intro 18792
mp 18789 18790 18793
intro 18794
mp 1908 18776 18795
intro 18796
mp 18775 4447 18797
intro 18798
gen 18799
mp 18765 18767 18800
intro 18801
dne 18802
mp 18760 4447 18803
intro 18804
gen 18805
mp 18756 18757 18806
intro 18807
dne 18808
gen 18809
gen 18810
mp 2086 18754 18811
intro 18812
imp 3614 89
= 25 51
imp 18815 89
all 18816
imp 18817 89
imp 18818 1468
imp 10198 1418
imp 18820 89
imp 18821 89
all 18822
imp 18823 89
imp 1234 3054
imp 2002 18825
imp 18826 89
imp 18824 18827
imp 18828 89
imp 18829 89
imp 11820 18830
imp 18831 89
imp 18832 89
imp 18819 18833
imp 18834 89
imp 18835 89
all 18836
imp 18837 89
imp 3614 18838
imp 18814 1468
imp 18840 89
imp 18839 18841
imp 18842 89
spec 2035 0 4447
mp 3614 4447 4447
intro 18845
dne 18846
intro 18847
mp 18839 4447 18848
mp 18840 18849 11987
intro 18850
mp 18843 18844 18851
intro 18852
mp 2037 4447 18853
intro 18854
imp 2028 89
all 18856
spec 1997 1 4447
spec 1996 5 18858
imp 1730 89
all 18860
imp 18861 89
spec 18860 1 4447
mp 2029 4447 4502
mp 2009 4447 4447
intro 18865
dne 18866
intro 18867
mp 2031 18864 18868
intro 18869
mp 2034 18863 18870
intro 18871
mp 18862 4447 18872
intro 18873
gen 18874
mp 18857 18859 18875
intro 18876
dne 18877
mp 2037 4447 18878
intro 18879
mp 18814 18855 18880
intro 18881
dne 18882
gen 18883
gen 18884
mp 2039 18813 18885
intro 18886
imp 11791 89
all 18888
imp 18889 89
spec 1997 5 4447
spec 18890 1 18891
imp 1657 89
all 18893
imp 18894 89
imp 2089 89
all 18896
imp 18897 89
spec 18896 5 4447
spec 1637 1 4447
mp 1444 18900 4447
intro 18901
mp 1639 18899 18902
intro 18903
mp 18898 4447 18904
intro 18905
gen 18906
mp 1992 4447 18907
intro 18908
dne 18909
mp 18895 4447 18910
intro 18911
gen 18912
mp 1995 18892 18913
intro 18914
dne 18915
gen 18916
gen 18917
mp 1998 18887 18918
intro 18919
imp 466 18890
all 18921
all 18922
= 7 6
imp 18924 89
all 18925
imp 18926 89
imp 18534 18890
imp 1586 1418
imp 18929 89
imp 18930 89
all 18931
imp 18932 89
imp 1234 1598
imp 1552 18934
imp 18935 89
imp 18933 18936
imp 18937 89
imp 18938 89
imp 1417 18939
imp 18940 89
imp 18941 89
imp 1571 18942
imp 18943 89
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
all 18948
imp 18949 89
imp 466 18950
all 18951
spec 18952 208 4447
spec 18928 1 18953
spec 107 208 4447
mp 18927 18954 18955
gen 18956
intro 18957
all 18928
imp 18922 18959
all 18960
= 7 0
imp 18962 89
all 18963
imp 18964 89
imp 18965 1996
all 18966
ind 18922
imp 112 201
imp 266 18969
spec 11619 0 11620
spec 18970 1 18971
mp 18965 18972 4447
mp 112 18973 11720
mp 195 11606 18974
intro 18975
dne 18976
intro 18977
gen 18978
mp 18967 18968 18979
imp 1466 89
imp 1415 1468
imp 11834 1848
imp 18983 89
imp 18984 89
all 18985
imp 18986 89
imp 18987 2061
imp 18988 89
imp 18989 89
imp 18982 18990
imp 18991 89
imp 18992 89
imp 11819 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
spec 18888 0 4447
imp 1466 1468
imp 11992 968
imp 19001 89
imp 19002 89
imp 262 19003
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
imp 19008 89
all 19009
imp 19010 89
= 64 5
imp 19012 89
imp 19011 19013
imp 19014 89
imp 19015 89
all 19016
imp 19017 89
imp 207 1482
imp 1480 19019
imp 19020 89
imp 19018 19021
imp 19022 89
imp 19023 89
imp 16691 19024
imp 19025 89
imp 19026 89
imp 19000 19027
imp 19028 89
spec 18996 1 4447
mp 19000 4447 11987
imp 10187 306
imp 19032 89
imp 19033 89
imp 262 19034
imp 19035 89
imp 19036 89
all 19037
imp 19038 89
imp 19039 89
all 19040
imp 19041 89
imp 56 89
imp 19042 19043
imp 19044 89
spec 19016 51 4447
spec 317 17 4447
mp 19042 4447 19047
mp 56 19048 8881
intro 19049
mp 19045 19046 19050
intro 19051
mp 19018 4447 19052
mp 19020 19053 12018
intro 19054
mp 19023 16706 19055
intro 19056
mp 19026 19031 19057
intro 19058
mp 19029 19030 19059
intro 19060
mp 18998 18999 19061
intro 19062
mp 18890 4447 19063
intro 19064
imp 1586 1620
imp 19066 89
imp 19067 89
all 19068
imp 19069 89
imp 1387 1598
imp 1552 19071
imp 19072 89
imp 19070 19073
imp 19074 89
imp 19075 89
imp 1641 19076
imp 19077 89
imp 19078 89
imp 1571 19079
imp 19080 89
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
all 19085
imp 19086 89
imp 4557 89
all 19088
imp 19089 89
imp 510 19090
spec 19091 1 4447
+ 249 1
= 19093 17
imp 19094 89
all 19095
imp 19096 89
= 7 249
imp 19098 89
all 19099
imp 19100 89
s 12004
= 184 19102
imp 19103 89
all 19104
imp 19105 89
+ 19102 1
= 19107 5
imp 19108 89
all 19109
imp 19110 89
imp 19111 201
imp 19106 19112
s 55
spec 11619 19114 11620
spec 19113 5 19115
= 208 19114
= 6 1
imp 19118 201
spec 125 208 4447
spec 19119 19114 19120
= 1 249
= 249 1
spec 15 1 4447
spec 14 51 19124
+ 5 51
= 1 19126
= 19126 1
s 4723
s 4730
= 19130 208
refl 19129
law 19132
subst 19131 4723 1 4733 19133
addS 1 0
law 19135
subst 19128 19129 208 19134 19136
refl 3469
law 19138
subst 19127 3469 208 19137 19139
= 249 208
refl 19114
law 19142
subst 19141 55 1 8881 19143
subst 19123 208 3469 19140 19144
subst 19123 3469 319 19125 19145
subst 19122 19114 319 19146 19143
subst 19118 3469 319 19125 19140
subst 19118 319 19114 19147 19148
mp 19117 19121 19149
mp 19101 19116 19150
= 2346 17
imp 19152 89
all 19153
imp 19154 89
= 19093 2242
imp 19156 89
all 19157
imp 19158 89
= 19107 15231
imp 19160 89
all 19161
imp 19162 89
= 15999 5
imp 19164 89
all 19165
imp 19166 89
imp 19167 19111
imp 19163 19168
* 51 127
s 19170
+ 19171 1
= 19172 17
imp 19173 89
all 19174
imp 19175 89
= 19172 5
imp 19177 89
all 19178
imp 19179 89
imp 123 19180
imp 19176 19181
all 19182
spec 140 19114 4447
spec 19183 341 19184
spec 19169 5 19185
= 19107 2210
imp 19187 89
all 19188
imp 19189 89
imp 123 19190
imp 328 19191
imp 1248 19192
= 19107 15240
imp 19194 89
all 19195
imp 19196 89
imp 123 19197
imp 328 19198
imp 1552 19199
all 19200
= 19107 163
imp 19202 89
all 19203
imp 19204 89
imp 123 19205
imp 328 19206
imp 1480 19207
all 19208
all 19209
spec 1989 51 4447
spec 19210 127 19211
spec 19201 1 19212
spec 19193 1 19213
imp 1414 89
imp 11705 89
imp 19216 2345
spec 646 127 4447
spec 19217 51 19218
mp 19215 19219 4447
mp 1427 19214 19220
= 1428 0
mul0 127
law 19223
subst 19222 0 1 11664 19224
subst 2351 341 0 19225 15295
mp 1415 4447 19226
intro 19227
mp 206 19228 11722
intro 19229
mp 7496 11721 19230
mp 332 19221 19231
spec 107 1 4447
mp 107 19232 19233
mp 19159 19186 19234
imp 17968 19167
spec 125 341 4447
spec 19236 5 19237
mp 928 19238 4447
mp 19155 19235 19239
mp 19097 19151 19240
mp 466 19092 19241
imp 2809 89
all 19243
imp 19244 89
imp 12908 89
all 19246
imp 19247 89
imp 12972 89
all 19249
imp 19250 89
= 386 0
imp 3711 19252
imp 2554 19252
= 184 3479
imp 19255 89
all 19256
imp 19257 89
imp 19258 3729
all 19259
all 19260
s 1296
* 19262 5
s 19263
= 752 19264
imp 19265 89
all 19266
imp 19267 89
* 1 19264
+ 19269 127
= 17 19270
imp 19271 89
all 19272
imp 19273 89
imp 19274 89
imp 19268 19275
imp 19276 89
imp 19277 89
imp 19261 19278
imp 19279 89
imp 19280 89
imp 262 19281
imp 19282 89
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
imp 19289 2759
imp 19290 89
imp 19291 89
all 19292
imp 19293 89
imp 19294 12897
imp 19295 89
imp 19296 89
imp 19254 19297
imp 19298 89
imp 19299 89
imp 19253 19300
imp 19301 89
imp 19302 89
all 19303
imp 19304 89
spec 19249 183 4447
= 183 0
imp 2560 19307
imp 1509 19307
imp 4631 2579
all 19310
all 19311
imp 19312 4651
imp 19313 89
imp 19314 89
imp 262 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
imp 19320 89
all 19321
imp 19322 89
= 1379 282
imp 19324 89
imp 19323 19325
imp 19326 89
imp 19327 89
all 19328
imp 19329 89
imp 1553 2606
imp 2542 19331
imp 19332 89
imp 19330 19333
imp 19334 89
imp 19335 89
imp 19309 19336
imp 19337 89
imp 19338 89
imp 19308 19339
imp 19340 89
spec 19303 5 4447
mp 2560 4447 4447
intro 19343
dne 19344
intro 19345
mp 19308 4447 19346
mp 1509 4447 4447
intro 19348
dne 19349
intro 19350
mp 19309 4447 19351
imp 10212 1527
all 19353
all 19354
s 17681
+ 19356 1
= 19357 10218
imp 19358 89
all 19359
imp 19360 89
+ 10223 17681
= 17 19362
imp 19363 89
all 19364
imp 19365 89
imp 19366 89
imp 19361 19367
imp 19368 89
imp 19369 89
imp 19355 19370
imp 19371 89
imp 19372 89
imp 262 19373
imp 19374 89
imp 19375 89
all 19376
imp 19377 89
imp 19378 89
all 19379
imp 19380 89
* 9246 5
= 19382 142
imp 19383 89
imp 19381 19384
imp 19385 89
spec 19328 9246 4447
* 127 1249
s 19388
+ 19389 1
= 19390 4637
imp 19391 89
all 19392
imp 19393 89
+ 4642 19388
= 17 19395
imp 19396 89
all 19397
imp 19398 89
imp 19399 89
imp 19394 19400
imp 19401 89
imp 19402 89
imp 19312 19403
imp 19404 89
imp 19405 89
imp 262 19406
imp 19407 89
imp 19408 89
all 19409
imp 19410 89
imp 19411 89
all 19412
imp 19413 89
imp 2632 19414
imp 880 3729
all 19416
all 19417
* 127 1511
s 19419
+ 19420 1
= 19421 889
imp 19422 89
all 19423
imp 19424 89
+ 894 19419
= 17 19426
imp 19427 89
all 19428
imp 19429 89
imp 19430 89
imp 19425 19431
imp 19432 89
imp 19433 89
imp 19418 19434
imp 19435 89
imp 19436 89
imp 262 19437
imp 19438 89
imp 19439 89
all 19440
imp 19441 89
imp 19442 89
all 19443
imp 19444 89
imp 9309 19445
all 19446
spec 917 599 4447
spec 19447 17 19448
spec 19415 1 19449
mp 1586 19450 4447
mp 19381 4447 19451
* 845 17
= 19453 1
* 599 64
* 606 9975
= 19456 1
= 19456 2601
refl 19455
law 19459
subst 19458 64 127 4447 19460
subst 19457 14260 142 4447 19461
* 1 937
= 1 19456
* 1 15240
* 5 17354
= 19466 59
refl 19465
law 19468
subst 19467 15240 937 17357 19469
spec 17226 5 17227
* 1554 5
* 15791 17
= 19473 1379
refl 19472
law 19475
subst 19474 1554 9246 17232 19476
= 1 19473
spec 17239 5 17245
subst 19478 19472 19455 19479 19476
subst 19457 19472 19382 19477 19480
subst 19457 19382 19465 19471 19481
subst 19457 19465 19463 19470 19482
subst 19464 19455 19463 19483 19460
subst 19454 19465 19463 19470 19471
subst 19454 19463 19455 19484 19485
subst 19454 19455 142 19462 19486
mp 19383 19452 19487
intro 19488
mp 19386 19387 19489
intro 19490
mp 19330 4447 19491
mp 2542 4447 4447
= 2601 0
subst 1838 127 0 4447 5842
mul0 599
law 19496
subst 19494 0 127 19495 19497
* 606 142
= 1 19499
refl 14260
law 19501
subst 19500 14260 142 4447 19502
subst 4900 14260 0 19498 19503
mp 1509 4447 19504
intro 19505
mp 1387 19493 19506
intro 19507
intro 19508
mp 19332 19492 19509
intro 19510
mp 19335 19352 19511
intro 19512
mp 19338 19347 19513
intro 19514
mp 19341 19342 19515
intro 19516
mp 19305 19306 19517
intro 19518
intro 19519
mp 1280 4447 4447
intro 19521
intro 19522
mp 18929 4447 19523
intro 19524
dne 19525
mp 1280 19520 19526
intro 19527
mp 1586 4447 4447
intro 19529
intro 19530
mp 18929 4447 19531
intro 19532
dne 19533
mp 1586 19528 19534
intro 19535
mp 18930 19536 4447
mp 19251 4447 19537
intro 19538
gen 19539
mp 18932 4447 19540
intro 19541
dne 19542
intro 19543
mp 18935 4447 4447
intro 19545
intro 19546
mp 18937 4447 19547
intro 19548
dne 19549
mp 18935 19544 19550
intro 19551
mp 18933 4447 4447
intro 19553
intro 19554
mp 18937 4447 19555
intro 19556
dne 19557
mp 18933 19552 19558
intro 19559
mp 18938 4447 4447
intro 19561
intro 19562
mp 18940 4447 19563
intro 19564
dne 19565
mp 18938 19560 19566
intro 19567
mp 1417 4447 4447
intro 19569
intro 19570
mp 18940 4447 19571
intro 19572
dne 19573
mp 1417 19568 19574
intro 19575
mp 18941 4447 4447
intro 19577
intro 19578
mp 18943 4447 19579
intro 19580
dne 19581
mp 18941 19576 19582
intro 19583
mp 1571 4447 4447
intro 19585
intro 19586
mp 18943 4447 19587
intro 19588
dne 19589
mp 1571 19584 19590
intro 19591
mp 18944 19592 4447
mp 19248 4447 19593
intro 19594
gen 19595
mp 18946 4447 19596
intro 19597
dne 19598
mp 19245 4447 19599
intro 19600
gen 19601
mp 18949 19242 19602
intro 19603
dne 19604
mp 19087 4447 19605
intro 19606
gen 19607
mp 930 4447 19608
intro 19609
dne 19610
mp 18890 4447 19611
intro 19612
mp 1482 19065 19613
intro 19614
dne 19615
mp 18890 4447 19616
intro 19617
mp 206 4447 4447
intro 19619
dne 19620
intro 19621
intro 19622
mp 19020 19053 19623
intro 19624
mp 19023 16706 19625
intro 19626
mp 19026 19031 19627
intro 19628
mp 19029 19030 19629
intro 19630
mp 18998 18999 19631
intro 19632
mp 18890 4447 19633
intro 19634
mp 207 19618 19635
intro 19636
dne 19637
mp 18890 4447 19638
intro 19639
imp 722 3607
imp 1427 19641
spec 9724 17 9725
spec 19642 51 19643
mp 1480 19644 4447
mp 1466 19645 4447
mp 9714 9715 19646
intro 19647
dne 19648
intro 19649
intro 19650
mp 19020 19053 19651
intro 19652
mp 19023 16706 19653
intro 19654
mp 19026 19031 19655
intro 19656
mp 19029 19030 19657
intro 19658
mp 18998 18999 19659
intro 19660
mp 18890 4447 19661
intro 19662
mp 18981 19640 19663
intro 19664
dne 19665
intro 19666
imp 2304 19090
spec 19668 1 4447
imp 136 201
imp 827 19670
spec 11619 5 11620
spec 19671 17 19672
mp 466 19673 4447
= 752 6
imp 19675 89
all 19676
imp 19677 89
imp 19678 136
spec 355 5 4447
spec 19679 17 19680
mp 673 19681 4447
mp 462 19674 19682
mp 510 19669 19683
intro 19684
gen 19685
mp 18952 19667 19686
intro 19687
gen 19688
intro 19689
gen 19690
mp 18961 18980 19691
mp 18923 18958 19692
gen 19693
mp 1998 18920 19694
intro 19695
* 648 17
+ 19697 1
= 19698 163
imp 19699 89
all 19700
imp 19701 89
= 1979 19697
imp 19703 89
all 19704
imp 19705 89
* 650 127
= 1140 19707
imp 19708 89
all 19709
imp 19710 89
+ 19707 1
= 19712 5
imp 19713 89
all 19714
imp 19715 89
= 1140 5
imp 19717 89
all 19718
imp 19719 89
imp 19716 19720
imp 19711 19721
* 599 142
s 19723
+ 19724 1
= 19725 17
imp 19726 89
all 19727
imp 19728 89
= 19725 5
imp 19730 89
all 19731
imp 19732 89
imp 123 19733
imp 19729 19734
all 19735
s 163
spec 140 19737 4447
spec 19736 16464 19738
spec 19722 70 19739
+ 161 51
+ 19741 1
= 19742 19697
imp 19743 89
all 19744
imp 19745 89
= 1979 19741
imp 19747 89
all 19748
imp 19749 89
+ 1138 51
= 1140 19751
imp 19752 89
all 19753
imp 19754 89
+ 19751 1
= 19756 5
imp 19757 89
all 19758
imp 19759 89
imp 19760 19720
imp 19755 19761
+ 163 51
spec 19736 19763 19738
spec 19762 16464 19764
= 19737 19763
= 1978 1
imp 19767 19720
spec 125 19737 4447
spec 19768 19763 19769
+ 51 9985
= 1 19741
= 19741 1
+ 9985 51
+ 2459 1
+ 1 2459
= 19775 19776
spec 15 9985 4447
spec 19777 51 19778
= 19741 3469
spec 10492 5 10493
refl 19763
law 19782
subst 19780 163 9985 19781 19783
subst 19773 19774 19771 19779 19784
subst 19772 19763 19771 19785 19783
s 9985
+ 2459 51
= 1 19788
= 19788 1
+ 9985 0
s 19791
+ 2459 0
s 19793
= 19794 208
add0 9985
law 19796
refl 19792
law 19798
subst 19795 19791 9985 19797 19799
addS 9985 0
law 19801
subst 19790 19792 19787 19800 19802
refl 19774
law 19804
subst 19789 19774 19787 19803 19805
= 1978 208
refl 19737
law 19808
subst 19807 163 9985 19781 19809
subst 19767 19787 19774 19806 19810
subst 19767 19774 19771 19779 19811
subst 19767 19771 19763 19786 19812
mp 19766 19770 19813
mp 19750 19765 19814
+ 161 17
+ 19816 1
= 19817 19697
imp 19818 89
all 19819
imp 19820 89
= 19742 19816
imp 19822 89
all 19823
imp 19824 89
+ 1138 127
= 19756 19826
imp 19827 89
all 19828
imp 19829 89
+ 19826 1
= 19831 5
imp 19832 89
all 19833
imp 19834 89
imp 19835 19760
imp 19830 19836
+ 19723 51
+ 19838 1
= 19839 17
imp 19840 89
all 19841
imp 19842 89
= 19839 5
imp 19844 89
all 19845
imp 19846 89
imp 123 19847
imp 19843 19848
all 19849
+ 163 5
spec 140 19763 4447
spec 19850 19851 19852
spec 19837 16464 19853
= 162 161
imp 19855 89
all 19856
imp 19857 89
+ 1138 1
= 19859 1138
imp 19860 89
all 19861
imp 19862 89
+ 1138 5
= 19756 19864
imp 19865 89
all 19866
imp 19867 89
imp 332 19868
imp 19863 19869
+ 19723 1
= 19871 19723
imp 19872 89
all 19873
imp 19874 89
+ 19723 17
+ 19876 1
+ 19723 5
= 19877 19878
imp 19879 89
all 19880
imp 19881 89
imp 123 19882
imp 19875 19883
all 19884
* 606 282
+ 19886 1
= 19887 127
imp 19888 89
all 19889
imp 19890 89
+ 19886 17
+ 19892 1
= 19893 150
imp 19894 89
all 19895
imp 19896 89
imp 123 19897
imp 19891 19898
all 19899
all 19900
spec 159 163 4447
spec 19901 163 19902
spec 19885 51 19903
spec 19870 5 19904
spec 107 163 4447
mp 19858 19905 19906
mp 328 19907 4447
mp 19825 19854 19908
= 19851 16464
= 19816 1
imp 19911 19835
spec 125 19851 4447
spec 19912 16464 19913
+ 5 9985
= 1 19697
= 19697 1
* 7581 5
* 7543 17
= 19919 1
+ 248 163
+ 12004 161
= 19922 1
+ 5 163
+ 17 161
= 19925 25
refl 19924
law 19927
subst 19926 163 9985 19781 19928
+ 1 161
= 19922 19930
spec 56 5 4447
refl 19921
law 19933
subst 19931 248 5 19932 19934
subst 19923 19924 19915 19929 19935
* 7543 1
+ 55 1428
= 19937 19938
spec 8263 127 8264
spec 19939 5 19940
subst 19920 19921 19915 19936 19941
= 19697 1379
= 648 1
= 1 7532
= 7532 1
= 11510 208
refl 8306
law 19948
subst 19947 8305 127 15948 19949
addS 127 0
law 19951
subst 19946 8306 386 19950 19952
refl 7363
law 19954
subst 19945 7363 386 19953 19955
subst 19944 7363 7581 7606 19956
refl 16464
law 19958
subst 19943 386 7581 19957 19959
subst 19917 19918 19915 19942 19960
subst 19916 16464 19915 19961 19959
+ 9985 5
spec 19777 5 19778
= 19816 42
refl 19851
law 19966
subst 19965 163 9985 19781 19967
subst 19911 19963 19915 19964 19968
subst 19911 19915 16464 19962 19969
mp 19910 19914 19970
mp 19821 19909 19971
mp 19746 19815 19972
mp 19706 19740 19973
= 3330 142
imp 19975 89
all 19976
imp 19977 89
= 19712 2242
imp 19979 89
all 19980
imp 19981 89
imp 136 19982
imp 19978 19983
= 4453 282
imp 19985 89
all 19986
imp 19987 89
* 876 17
+ 19989 1
= 19990 2210
imp 19991 89
all 19992
imp 19993 89
imp 123 19994
imp 19988 19995
all 19996
= 8536 127
imp 19998 89
all 19999
imp 20000 89
+ 12112 1
= 20002 163
imp 20003 89
all 20004
imp 20005 89
imp 123 20006
imp 20001 20007
all 20008
all 20009
spec 172 386 4447
spec 20010 17 20011
spec 19997 5 20012
spec 19984 1 20013
mp 1977 20014 4447
mp 123 20015 4447
mp 19702 19974 20016
intro 20017
intro 20018
intro 20019
gen 20020
gen 20021
gen 20022
gen 20023
mp 1990 19696 20024
intro 20025
imp 1782 89
all 20027
imp 20028 89
imp 1972 20029
all 20030
imp 1766 89
all 20032
imp 20033 89
ind 1972
spec 20032 51 4447
mp 1925 20036 4447
intro 20037
mp 20034 20035 20038
imp 12750 89
all 20040
imp 20041 89
spec 20040 58 4447
s 19707
+ 20044 1
= 20045 10218
imp 20046 89
all 20047
imp 20048 89
+ 10223 19707
= 17 20050
imp 20051 89
all 20052
imp 20053 89
imp 20054 89
imp 20049 20055
imp 20056 89
imp 20057 89
imp 12739 20058
imp 20059 89
imp 20060 89
imp 262 20061
imp 20062 89
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
all 20067
imp 20068 89
imp 1796 20069
spec 1968 5 4447
spec 20070 1 20071
mp 1939 20072 4447
mp 1966 20043 20073
intro 20074
mp 20042 4447 20075
intro 20076
gen 20077
mp 1971 4447 20078
intro 20079
dne 20080
intro 20081
gen 20082
mp 20031 20039 20083
mp 1973 20026 20084
intro 20085
* 650 142
s 20087
+ 20088 1
= 20089 10218
imp 20090 89
all 20091
imp 20092 89
+ 10223 20087
= 17 20094
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
imp 20093 20099
imp 20100 89
imp 20101 89
imp 12739 20102
imp 20103 89
imp 20104 89
imp 262 20105
imp 20106 89
imp 20107 89
all 20108
imp 20109 89
imp 20110 89
all 20111
imp 20112 89
* 876 282
s 20114
+ 20115 1
= 20116 4637
imp 20117 89
all 20118
imp 20119 89
+ 4642 20114
= 17 20121
imp 20122 89
all 20123
imp 20124 89
imp 20125 89
imp 20120 20126
imp 20127 89
imp 20128 89
imp 4634 20129
imp 20130 89
imp 20131 89
imp 262 20132
imp 20133 89
imp 20134 89
all 20135
imp 20136 89
imp 20137 89
all 20138
imp 20139 89
= 7 468
imp 20141 89
all 20142
imp 20143 89
* 1 468
+ 20145 5
= 599 20146
imp 20147 89
all 20148
imp 20149 89
imp 20150 89
imp 20144 20151
imp 20152 89
imp 20153 281
imp 4631 20154
all 20155
all 20156
imp 20157 89
imp 20128 20158
imp 20159 89
imp 20160 89
all 20161
imp 20162 89
imp 20163 89
all 20164
imp 615 281
imp 19258 20166
all 20167
all 20168
imp 20169 89
imp 19277 20170
imp 20171 89
imp 20172 89
all 20173
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
* 386 17
= 810 779
imp 20180 89
all 20181
imp 20182 89
imp 20183 89
imp 776 20184
imp 20185 89
imp 20186 281
imp 770 20187
all 20188
all 20189
imp 20190 89
imp 766 20191
imp 20192 89
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
all 20197
imp 20198 89
all 20199
all 20200
spec 802 5 4447
spec 20201 1 20202
spec 800 386 20203
spec 20178 20179 20204
imp 19258 1752
all 20206
all 20207
* 1296 599
s 20209
+ 20210 1
= 20211 19264
imp 20212 89
all 20213
imp 20214 89
+ 19269 20209
= 17 20216
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
imp 20215 20221
imp 20222 89
imp 20223 89
imp 20208 20224
imp 20225 89
imp 20226 89
imp 262 20227
imp 20228 89
imp 20229 89
all 20230
imp 20231 89
imp 20232 89
all 20233
imp 20234 89
* 2871 606
s 20236
+ 20237 1
= 20238 2963
imp 20239 89
all 20240
imp 20241 89
+ 2968 20236
= 17 20243
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
imp 20242 20248
imp 20249 89
imp 20250 89
imp 2960 20251
imp 20252 89
imp 20253 89
imp 262 20254
imp 20255 89
imp 20256 89
all 20257
imp 20258 89
imp 20259 89
all 20260
imp 20261 89
= 127 255
imp 20263 89
all 20264
imp 20265 89
imp 20266 89
imp 253 20267
imp 20268 89
= 282 274
imp 20270 89
all 20271
imp 20272 89
imp 20273 89
imp 272 20274
imp 20275 89
= 282 1744
imp 20277 89
all 20278
imp 20279 89
imp 20280 89
imp 1743 20281
imp 20282 89
imp 20276 20283
imp 19258 20284
all 20285
all 20286
= 127 20216
imp 20288 89
all 20289
imp 20290 89
imp 20291 89
imp 20215 20292
imp 20293 89
imp 20294 89
imp 20287 20295
imp 20296 89
imp 20297 89
imp 20269 20298
imp 20299 89
imp 20300 89
all 20301
imp 20302 89
spec 20260 5 4447
spec 20301 1 4447
= 247 19171
imp 20306 89
all 20307
imp 20308 89
* 1 19171
+ 20310 51
= 142 20311
imp 20312 89
all 20313
imp 20314 89
imp 20315 89
imp 20309 20316
imp 20317 89
= 319 876
imp 20319 89
all 20320
imp 20321 89
* 51 142
s 20323
= 7 20324
imp 20325 89
all 20326
imp 20327 89
* 1 20324
+ 20329 5
= 282 20330
imp 20331 89
all 20332
imp 20333 89
imp 20334 89
imp 20328 20335
imp 20336 89
= 7 19102
imp 20338 89
all 20339
imp 20340 89
* 1 19102
+ 20342 5
= 127 20343
imp 20344 89
all 20345
imp 20346 89
imp 20347 89
imp 20341 20348
imp 20349 89
imp 20337 20350
imp 7494 20351
spec 20156 0 4447
spec 20352 51 20353
spec 323 282 4447
mp 20322 20354 20355
mp 20318 20356 4447
mp 262 4447 20357
= 5 606
imp 20359 89
* 286 282
s 20361
= 1739 20362
imp 20363 89
all 20364
imp 20365 89
* 1 20362
+ 20367 1737
= 599 20368
imp 20369 89
all 20370
imp 20371 89
imp 20372 89
imp 20366 20373
imp 20374 89
+ 286 1
= 20376 2871
imp 20377 89
all 20378
imp 20379 89
s 386
+ 20381 1
= 20382 3479
imp 20383 89
all 20384
imp 20385 89
* 20381 599
s 20387
= 7 20388
imp 20389 89
all 20390
imp 20391 89
* 1 20388
+ 20393 5
= 606 20394
imp 20395 89
all 20396
imp 20397 89
imp 20398 89
imp 20392 20399
imp 20400 89
* 20381 142
s 20402
= 7 20403
imp 20404 89
all 20405
imp 20406 89
* 1 20403
+ 20408 5
= 282 20409
imp 20410 89
all 20411
imp 20412 89
imp 20413 89
imp 20407 20414
imp 20415 89
imp 20401 20416
imp 20386 20417
imp 786 20153
imp 2957 20419
all 20420
spec 20421 6 4447
spec 20418 58 20422
= 20382 6
imp 20424 89
all 20425
imp 20426 89
imp 11616 20427
spec 190 6 4447
spec 20428 606 20429
mp 1180 20430 4447
mp 20380 20423 20431
* 386 599
s 20433
= 7 20434
imp 20435 89
all 20436
imp 20437 89
* 1 20434
+ 20439 5
= 606 20440
imp 20441 89
all 20442
imp 20443 89
imp 20444 89
imp 20438 20445
imp 20446 89
s 16464
+ 20448 1
= 20449 20388
imp 20450 89
all 20451
imp 20452 89
+ 20393 16464
= 606 20454
imp 20455 89
all 20456
imp 20457 89
imp 20458 89
imp 20453 20459
imp 20460 89
imp 20447 20461
imp 16261 20462
* 286 606
s 20464
= 1739 20465
imp 20466 89
all 20467
imp 20468 89
* 1 20465
+ 20470 1737
= 777 20471
imp 20472 89
all 20473
imp 20474 89
imp 20475 89
imp 20469 20476
imp 20477 89
imp 786 20478
imp 2867 20479
all 20480
spec 20481 5 4447
spec 20463 1 20482
mp 1180 20483 4447
all 20421
imp 5136 820
all 20486
all 20487
= 752 3479
imp 20489 89
all 20490
imp 20491 89
imp 711 20447
imp 20492 20493
imp 20488 20494
* 183 810
s 20496
= 7 20497
imp 20498 89
all 20499
imp 20500 89
* 1 20497
+ 20502 5
= 1249 20503
imp 20504 89
all 20505
imp 20506 89
imp 20507 89
imp 20501 20508
imp 20509 89
imp 20510 786
imp 5219 20511
all 20512
all 20513
imp 20153 786
imp 2957 20515
imp 20514 20516
all 20517
* 183 1249
s 20519
= 7 20520
imp 20521 89
all 20522
imp 20523 89
* 1 20520
+ 20525 5
= 1511 20526
imp 20527 89
all 20528
imp 20529 89
imp 20530 89
imp 20524 20531
imp 20532 89
imp 20533 819
imp 598 20534
all 20535
all 20536
imp 615 819
imp 827 20538
imp 20537 20539
all 20540
all 20541
* 183 1511
s 20543
= 7 20544
imp 20545 89
all 20546
imp 20547 89
* 1 20544
+ 20549 5
= 2563 20550
imp 20551 89
all 20552
imp 20553 89
imp 20554 89
imp 20548 20555
imp 20556 89
= 1249 608
imp 20558 89
all 20559
imp 20560 89
imp 20561 89
imp 605 20562
imp 20563 89
imp 20557 20564
imp 598 20565
all 20566
all 20567
= 777 730
imp 20569 89
all 20570
imp 20571 89
imp 20572 89
imp 728 20573
imp 20574 89
imp 20575 20510
imp 827 20576
imp 20568 20577
all 20578
all 20579
all 20580
* 183 2563
s 20582
= 7 20583
imp 20584 89
all 20585
imp 20586 89
* 1 20583
+ 20588 5
= 3713 20589
imp 20590 89
all 20591
imp 20592 89
imp 20593 89
imp 20587 20594
imp 20595 89
imp 20596 615
imp 598 20597
all 20598
all 20599
imp 834 20533
imp 827 20601
imp 20600 20602
all 20603
all 20604
all 20605
all 20606
= 3921 812
imp 20608 89
all 20609
imp 20610 89
imp 20611 89
imp 809 20612
imp 20613 89
imp 20614 615
imp 598 20615
all 20616
all 20617
= 2563 608
imp 20619 89
all 20620
imp 20621 89
imp 20622 89
imp 605 20623
imp 20624 89
imp 834 20625
imp 827 20626
imp 20618 20627
all 20628
all 20629
all 20630
all 20631
all 20632
spec 843 282 4447
spec 20633 142 20634
spec 20607 127 20635
spec 20581 17 20636
spec 20542 1296 20637
spec 20518 5 20638
spec 20495 1 20639
mp 20485 20640 4447
mp 4631 20641 4447
mp 281 20642 4447
mp 20153 20484 20643
mp 20375 20432 20644
intro 20645
= 25 777
imp 20647 89
all 20648
imp 20649 89
imp 2352 11616
imp 136 20651
spec 225 5 4447
spec 20652 606 20653
spec 19679 606 19680
mp 4631 20655 4447
mp 20650 20654 20656
mp 20360 20657 4447
mp 1180 20646 20658
mp 1751 4447 20659
intro 20660
* 6 17
s 20662
+ 20663 1
* 10316 142
s 20665
= 20664 20666
imp 20667 89
all 20668
imp 20669 89
* 1 20666
+ 20671 20662
= 282 20672
imp 20673 89
all 20674
imp 20675 89
imp 20676 89
imp 20670 20677
imp 20678 89
subst 2003 5 606 4447 7360
+ 3942 1
* 5140 142
s 20682
= 20681 20683
imp 20684 89
all 20685
imp 20686 89
* 1 20683
+ 20688 3941
= 282 20689
imp 20690 89
all 20691
imp 20692 89
imp 20693 89
imp 20687 20694
imp 20695 89
s 12115
= 7 20697
imp 20698 89
all 20699
imp 20700 89
* 1 20697
+ 20702 5
= 142 20703
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
imp 20701 20708
imp 20709 89
= 8536 20697
imp 20711 89
all 20712
imp 20713 89
+ 20702 606
= 142 20715
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 20714 20720
imp 20721 89
= 8587 12544
imp 20723 89
all 20724
imp 20725 89
* 1 12544
+ 20727 777
= 282 20728
imp 20729 89
all 20730
imp 20731 89
imp 20732 89
imp 20726 20733
imp 20734 89
= 7 12544
imp 20736 89
all 20737
imp 20738 89
+ 20727 5
= 282 20740
imp 20741 89
all 20742
imp 20743 89
imp 20744 89
imp 20739 20745
imp 20746 89
imp 20747 16554
imp 20735 20748
s 12222
= 184 20750
imp 20751 89
all 20752
imp 20753 89
* 1 20750
+ 20755 17
= 599 20756
imp 20757 89
all 20758
imp 20759 89
imp 20760 89
imp 20754 20761
imp 20762 89
= 7 20750
imp 20764 89
all 20765
imp 20766 89
+ 20755 5
= 599 20768
imp 20769 89
all 20770
imp 20771 89
imp 20772 89
imp 20767 20773
imp 20774 89
imp 20775 119
imp 20763 20776
all 20777
= 184 20434
imp 20779 89
all 20780
imp 20781 89
+ 20439 17
= 606 20783
imp 20784 89
all 20785
imp 20786 89
imp 20787 89
imp 20782 20788
imp 20789 89
imp 20447 119
imp 20790 20791
all 20792
all 20793
= 777 549
imp 20795 89
all 20796
imp 20797 89
imp 20798 89
imp 547 20799
imp 20800 89
= 777 704
imp 20802 89
all 20803
imp 20804 89
imp 20805 89
imp 703 20806
imp 20807 89
imp 20808 119
imp 20801 20809
all 20810
all 20811
all 20812
spec 717 127 4447
spec 20813 17 20814
spec 20794 606 20815
spec 20778 599 20816
spec 20749 1 20817
* 2871 282
s 20819
= 8536 20820
imp 20821 89
all 20822
imp 20823 89
* 1 20820
+ 20825 606
= 599 20826
imp 20827 89
all 20828
imp 20829 89
imp 20830 89
imp 20824 20831
imp 20832 89
= 8587 2871
imp 20834 89
all 20835
imp 20836 89
+ 3479 1
= 20838 3479
imp 20839 89
all 20840
imp 20841 89
* 3479 599
s 20843
= 7 20844
imp 20845 89
all 20846
imp 20847 89
* 1 20844
+ 20849 5
= 606 20850
imp 20851 89
all 20852
imp 20853 89
imp 20854 89
imp 20848 20855
imp 20856 89
imp 20857 20747
imp 20842 20858
spec 20421 606 4447
spec 20859 599 20860
spec 107 1296 4447
mp 20837 20861 20862
mp 20833 20863 4447
mp 20722 20818 20864
= 184 512
imp 20866 89
all 20867
imp 20868 89
* 1 512
+ 20870 17
= 282 20871
imp 20872 89
all 20873
imp 20874 89
imp 20875 89
imp 20869 20876
imp 20877 89
subst 20878 5 606 4447 4447
mp 20710 20865 20879
subst 20696 599 1 20880 4447
subst 20679 606 5 20680 20881
mp 1751 4447 20882
intro 20883
mp 20360 20661 20884
intro 20885
dne 20886
intro 20887
intro 20888
gen 20889
gen 20890
mp 4634 4447 20891
mp 20128 20892 4447
intro 20893
mp 20131 20358 20894
intro 20895
mp 20134 20305 20896
intro 20897
mp 20303 20304 20898
intro 20899
intro 20900
mp 20157 4447 4447
intro 20902
intro 20903
mp 20159 4447 20904
intro 20905
dne 20906
mp 20157 20901 20907
intro 20908
mp 20128 4447 4447
intro 20910
intro 20911
mp 20159 4447 20912
intro 20913
dne 20914
mp 20128 20909 20915
intro 20916
mp 20160 20917 4447
mp 20262 4447 20918
intro 20919
gen 20920
mp 20162 4447 20921
intro 20922
dne 20923
mp 20235 4447 20924
intro 20925
gen 20926
mp 20165 20205 20927
intro 20928
dne 20929
intro 20930
mp 766 4447 4447
intro 20932
intro 20933
mp 1929 4447 20934
intro 20935
dne 20936
mp 766 20931 20937
intro 20938
mp 1928 4447 4447
intro 20940
intro 20941
mp 1929 4447 20942
intro 20943
dne 20944
mp 1928 20939 20945
intro 20946
mp 1930 4447 4447
intro 20948
intro 20949
mp 1932 4447 20950
intro 20951
dne 20952
mp 1930 20947 20953
intro 20954
mp 262 4447 4447
intro 20956
intro 20957
mp 1932 4447 20958
intro 20959
dne 20960
mp 262 20955 20961
intro 20962
mp 1933 20963 4447
mp 20140 4447 20964
intro 20965
gen 20966
mp 1935 4447 20967
intro 20968
dne 20969
mp 20113 4447 20970
intro 20971
gen 20972
mp 1938 4447 20973
intro 20974
dne 20975
intro 20976
gen 20977
gen 20978
mp 1969 20086 20979
intro 20980
= 51 255
imp 20982 89
all 20983
imp 20984 89
imp 20985 89
imp 253 20986
imp 20987 89
= 51 274
imp 20989 89
all 20990
imp 20991 89
imp 20992 89
imp 272 20993
imp 20994 89
= 51 1744
imp 20996 89
all 20997
imp 20998 89
imp 20999 89
imp 1743 21000
imp 21001 89
imp 20995 21002
imp 266 21003
all 21004
all 21005
imp 20988 89
imp 21006 21007
imp 21008 89
imp 21009 89
imp 20988 21010
imp 21011 89
imp 21012 89
all 21013
imp 21014 89
spec 1923 51 4447
s 8222
= 247 21017
imp 21018 89
all 21019
imp 21020 89
* 1 21017
+ 21022 51
= 51 21023
imp 21024 89
all 21025
imp 21026 89
imp 21027 89
imp 21021 21028
imp 21029 89
* 183 51
s 21031
= 7 21032
imp 21033 89
all 21034
imp 21035 89
* 1 21032
+ 21037 5
= 51 21038
imp 21039 89
all 21040
imp 21041 89
imp 21042 89
imp 21036 21043
imp 21044 89
* 286 51
s 21046
= 1739 21047
imp 21048 89
all 21049
imp 21050 89
* 1 21047
+ 21052 1737
= 51 21053
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
imp 21051 21058
imp 21059 89
imp 21045 21060
imp 266 21061
all 21062
all 21063
imp 21030 89
imp 21064 21065
imp 21066 89
imp 21067 89
imp 21030 21068
imp 21069 89
spec 21013 51 4447
+ 246 0
= 21072 21017
spec 21019 0 4447
= 21072 1
+ 51 51
= 1 21017
= 21017 1
= 1 21076
= 21076 1
+ 51 0
s 21081
= 21082 208
add0 51
law 21084
refl 21082
law 21086
subst 21083 21081 51 21085 21087
addS 51 0
law 21089
subst 21080 21082 246 21088 21090
refl 21076
law 21092
subst 21079 21076 246 21091 21093
= 21017 208
refl 21017
law 21096
subst 21095 8222 51 8237 21097
subst 21078 246 21076 21094 21098
subst 21077 21017 21076 21099 21097
+ 21076 0
add0 21076
law 21102
= 21072 4723
refl 21072
law 21105
subst 21104 246 21076 21094 21106
subst 21075 21101 21076 21103 21107
subst 21075 21076 21017 21100 21108
mp 21073 21074 21109
intro 21110
mp 21021 4447 21111
* 0 21017
+ 21113 51
= 51 21114
spec 21025 0 4447
= 1 21114
= 21114 1
+ 0 51
spec 3 51 4447
= 21114 3469
= 21113 1
* 0 21076
spec 49 21076 4447
= 21113 48
refl 21113
law 21126
subst 21125 21017 21076 21099 21127
subst 21122 21123 0 21124 21128
refl 21114
law 21130
subst 21121 21113 0 21129 21131
subst 21118 21119 51 21120 21132
subst 21117 21114 51 21133 21131
mp 21115 21116 21134
intro 21135
mp 21027 21112 21136
intro 21137
mp 21030 4447 21138
= 184 17
imp 21140 89
all 21141
imp 21142 89
spec 196 5 4447
= 2 17
imp 21145 89
all 21146
imp 21147 89
= 752 0
imp 21149 89
all 21150
imp 21151 89
imp 112 11616
imp 21152 21153
= 649 17
imp 21155 89
all 21156
imp 21157 89
imp 123 7348
imp 21158 21159
all 21160
spec 140 6 4447
spec 21161 0 21162
spec 21154 5 21163
mp 266 21164 4447
spec 112 5 4447
mp 21148 21165 21166
mp 21143 21144 21167
intro 21168
dne 21169
intro 21170
intro 21171
gen 21172
gen 21173
mp 21064 4447 21174
mp 21030 21175 21138
intro 21176
mp 21067 21139 21177
intro 21178
mp 21070 21071 21179
intro 21180
mp 21015 21016 21181
intro 21182
mp 1925 20981 21183
intro 21184
imp 2898 3010
imp 21186 89
imp 21187 89
all 21188
imp 4560 10671
imp 12088 21190
imp 3743 1620
imp 21192 89
imp 21193 89
all 21194
imp 21195 89
imp 21196 12201
imp 21197 89
imp 21198 89
imp 1351 21199
imp 21200 89
imp 21201 89
imp 3712 21202
imp 21203 89
imp 21204 89
all 21205
imp 21206 89
imp 2553 21207
imp 21208 3776
imp 21209 89
imp 12215 119
imp 21210 21211
all 21212
spec 1735 1 4447
spec 1734 142 21214
spec 21213 127 21215
spec 21191 17 21216
imp 12067 1848
imp 21218 89
imp 21219 89
all 21220
imp 21221 89
imp 21222 3151
imp 21223 89
imp 21224 89
imp 3916 21225
imp 21226 89
imp 21227 89
imp 12052 21228
imp 21229 89
imp 21230 89
all 21231
imp 21232 89
imp 2833 21233
imp 21234 12086
imp 21235 89
imp 2870 14301
imp 21237 89
imp 21238 89
imp 262 21239
imp 21240 89
imp 21241 89
all 21242
imp 21243 89
imp 21244 89
all 21245
imp 21246 89
= 3330 3942
imp 21248 89
all 21249
imp 21250 89
+ 3947 282
= 17 21252
imp 21253 89
all 21254
imp 21255 89
imp 21256 89
imp 21251 21257
imp 21258 89
imp 21259 89
imp 4011 21260
imp 21261 89
imp 21262 89
imp 262 21263
imp 21264 89
imp 21265 89
all 21266
imp 21267 89
imp 21268 89
all 21269
imp 21270 89
imp 4022 2351
imp 21271 21272
= 649 4202
imp 21274 89
all 21275
imp 21276 89
+ 4207 142
= 17 21278
imp 21279 89
all 21280
imp 21281 89
imp 21282 89
imp 21277 21283
imp 21284 89
imp 21285 89
imp 4200 21286
imp 21287 89
imp 21288 89
imp 262 21289
imp 21290 89
imp 21291 89
all 21292
imp 21293 89
imp 21294 89
all 21295
imp 21296 89
imp 4227 119
imp 21297 21298
all 21299
spec 1822 282 4447
spec 21300 5 21301
spec 21273 1 21302
mp 21247 21303 4447
mp 2898 21304 4447
subst 21236 5 1 21305 4447
mp 2946 21217 21306
mp 3009 21307 4447
intro 21308
mp 3009 4447 4447
intro 21310
intro 21311
mp 21186 4447 21312
intro 21313
dne 21314
mp 3009 21309 21315
intro 21316
mp 21186 4447 12699
intro 21318
dne 21319
mp 2898 21317 21320
intro 21321
mp 21187 21322 4447
mp 10670 4447 21323
intro 21324
gen 21325
mp 21189 4447 21326
intro 21327
dne 21328
intro 21329
mp 1874 4447 4447
intro 21331
intro 21332
mp 1876 4447 21333
intro 21334
dne 21335
mp 1874 21330 21336
intro 21337
mp 1837 4447 4447
intro 21339
intro 21340
mp 1876 4447 21341
intro 21342
dne 21343
mp 1837 21338 21344
intro 21345
mp 1877 21346 4447
mp 37 4447 21347
intro 21348
gen 21349
mp 1879 4447 21350
intro 21351
dne 21352
intro 21353
intro 21354
gen 21355
gen 21356
gen 21357
gen 21358
mp 1914 21185 21359
intro 21360
= 649 10218
imp 21362 89
all 21363
imp 21364 89
+ 10223 142
= 17 21366
imp 21367 89
all 21368
imp 21369 89
imp 21370 89
imp 21365 21371
imp 21372 89
imp 21373 89
imp 12739 21374
imp 21375 89
imp 21376 89
imp 262 21377
imp 21378 89
imp 21379 89
all 21380
imp 21381 89
imp 21382 89
all 21383
imp 21384 89
imp 12750 119
imp 21385 21386
all 21387
all 21388
imp 1822 21389
all 21390
= 649 249
imp 21392 89
all 21393
imp 21394 89
+ 254 142
= 17 21396
imp 21397 89
all 21398
imp 21399 89
imp 21400 89
imp 21395 21401
imp 21402 89
imp 21403 89
imp 1755 21404
imp 21405 89
imp 21406 89
imp 262 21407
imp 21408 89
imp 21409 89
all 21410
imp 21411 89
imp 21412 89
all 21413
imp 21414 89
imp 1766 119
imp 21415 21416
all 21417
all 21418
ind 1822
spec 1767 5 4447
mp 21415 21421 4447
subst 2351 51 1 12731 21422
intro 21423
intro 21424
gen 21425
gen 21426
mp 21419 21420 21427
= 17 391
imp 21429 89
imp 2053 21430
imp 21431 89
imp 21432 89
all 21433
= 5 658
imp 21435 89
imp 1837 21436
imp 21437 89
imp 21438 89
all 21439
imp 21440 89
imp 4662 21441
spec 1806 17 4447
spec 21442 5 21443
mp 21385 21444 4447
= 17 658
imp 21446 89
imp 1837 21447
imp 21448 89
imp 21449 89
all 21450
= 649 4637
imp 21452 89
all 21453
imp 21454 89
+ 4642 142
= 17 21456
imp 21457 89
all 21458
imp 21459 89
imp 21460 89
imp 21455 21461
imp 21462 89
imp 21463 89
imp 4634 21464
imp 21465 89
imp 21466 89
imp 262 21467
imp 21468 89
imp 21469 89
all 21470
imp 21471 89
imp 21472 89
all 21473
imp 21474 89
imp 20208 19278
imp 21476 89
imp 21477 89
imp 262 21478
imp 21479 89
imp 21480 89
all 21481
imp 21482 89
imp 21483 89
all 21484
imp 21485 89
* 650 1
= 5 21487
imp 21488 89
imp 2898 21489
imp 21490 89
imp 21491 89
all 21492
imp 21493 89
imp 21486 21494
spec 1806 127 4447
spec 21495 5 21496
mp 21475 21497 4447
* 650 17
= 21499 1
mp 21446 4447 4447
intro 21501
intro 21502
mp 21448 4447 21503
intro 21504
dne 21505
subst 1665 17 658 21506 5126
= 21499 21487
= 3330 2873
imp 21509 89
all 21510
imp 21511 89
+ 2878 282
= 17 21513
imp 21514 89
all 21515
imp 21516 89
imp 21517 89
imp 21512 21518
imp 21519 89
imp 21520 89
imp 2870 21521
imp 21522 89
imp 21523 89
imp 262 21524
imp 21525 89
imp 21526 89
all 21527
imp 21528 89
imp 21529 89
all 21530
imp 21531 89
imp 2898 2351
imp 21532 21533
imp 4022 119
imp 12512 21535
all 21536
spec 21537 5 4447
spec 21534 1 21538
= 127 655
imp 21540 89
imp 4538 21541
intro 4565
intro 21543
mp 21542 4447 21544
intro 21545
dne 21546
mp 4538 21539 21547
mp 21448 4447 21341
intro 21549
dne 21550
mp 1837 21548 21551
refl 655
law 21553
subst 21508 5 1 21552 21554
subst 21500 658 17 21507 21555
mp 21540 4447 4447
intro 21557
intro 21558
mp 21542 4447 21559
intro 21560
dne 21561
subst 10671 655 17 21556 21562
mp 10670 4447 21563
intro 21564
gen 21565
mp 21451 21498 21566
intro 21567
dne 21568
mp 37 4447 21569
intro 21570
gen 21571
mp 21434 21445 21572
intro 21573
dne 21574
intro 21575
intro 21576
gen 21577
gen 21578
intro 21579
gen 21580
mp 21391 21428 21581
mp 1823 21361 21582
intro 21583
imp 21434 89
= 127 658
imp 21586 89
imp 1837 21587
imp 21588 89
imp 21589 89
all 21590
imp 21591 89
s 21499
= 7 21593
imp 21594 89
all 21595
imp 21596 89
* 1 21593
+ 21598 5
= 127 21599
imp 21600 89
all 21601
imp 21602 89
imp 21603 89
imp 21597 21604
imp 21605 89
imp 21606 89
all 21607
imp 20276 89
all 21609
imp 21610 89
all 21611
spec 423 5 4447
spec 21612 1 21613
spec 421 127 21614
= 142 21487
imp 21616 89
imp 2898 21617
imp 21618 89
imp 21619 89
all 21620
imp 21621 89
spec 21620 1 4447
= 142 255
imp 21624 89
all 21625
imp 21626 89
imp 21627 89
imp 253 21628
imp 21629 89
= 599 274
imp 21631 89
all 21632
imp 21633 89
imp 21634 89
imp 272 21635
imp 21636 89
= 599 1744
imp 21638 89
all 21639
imp 21640 89
imp 21641 89
imp 1743 21642
imp 21643 89
imp 21637 21644
imp 1180 21645
all 21646
all 21647
= 184 1185
imp 21649 89
all 21650
imp 21651 89
+ 1190 17
= 142 21653
imp 21654 89
all 21655
imp 21656 89
imp 21657 89
imp 21652 21658
imp 21659 89
imp 21660 89
imp 21648 21661
imp 21662 89
imp 21663 89
imp 21630 21664
imp 21665 89
imp 21666 89
all 21667
imp 21668 89
spec 1835 17 4447
= 247 19102
imp 21671 89
all 21672
imp 21673 89
+ 20342 51
= 127 21675
imp 21676 89
all 21677
imp 21678 89
imp 21679 89
imp 21674 21680
imp 21681 89
* 286 142
s 21683
= 1739 21684
imp 21685 89
all 21686
imp 21687 89
* 1 21684
+ 21689 1737
= 282 21690
imp 21691 89
all 21692
imp 21693 89
imp 21694 89
imp 21688 21695
imp 21696 89
imp 834 21697
imp 1011 21698
all 21699
all 21700
imp 21701 21607
imp 21702 89
imp 21703 89
imp 21682 21704
imp 21705 89
spec 21667 5 4447
mp 21682 4447 4447
= 752 2871
imp 21709 89
all 21710
imp 21711 89
= 7 471
imp 21713 89
all 21714
imp 21715 89
* 1 471
+ 21717 5
= 599 21718
imp 21719 89
all 21720
imp 21721 89
imp 21722 89
imp 21716 21723
imp 21724 89
* 20381 282
s 21726
= 20449 21727
imp 21728 89
all 21729
imp 21730 89
* 1 21727
+ 21732 16464
= 599 21733
imp 21734 89
all 21735
imp 21736 89
imp 21737 89
imp 21731 21738
imp 21739 89
imp 21725 21740
imp 21712 21741
* 286 599
s 21743
= 1739 21744
imp 21745 89
all 21746
imp 21747 89
* 1 21744
+ 21749 1737
= 606 21750
imp 21751 89
all 21752
imp 21753 89
imp 21754 89
imp 21748 21755
imp 21756 89
imp 615 21757
imp 19258 21758
all 21759
spec 21760 5 4447
spec 21742 1 21761
= 2556 1296
imp 21763 89
all 21764
imp 21765 89
imp 9719 11616
imp 6997 21767
spec 21161 599 21162
spec 21768 876 21769
mp 1011 21770 4447
spec 117 599 4447
mp 21766 21771 21772
mp 10212 21762 21773
mp 834 21774 4447
intro 21775
intro 21776
gen 21777
gen 21778
mp 21701 4447 21779
mp 21606 21780 4447
intro 21781
mp 21703 21708 21782
intro 21783
mp 21706 21707 21784
intro 21785
mp 21669 21670 21786
intro 21787
mp 1837 4447 21788
+ 1032 1
* 10216 17
s 21791
= 21790 21792
imp 21793 89
all 21794
imp 21795 89
* 1 21792
+ 21797 1031
= 127 21798
imp 21799 89
all 21800
imp 21801 89
imp 21802 89
imp 21796 21803
imp 21804 89
= 649 21792
imp 21806 89
all 21807
imp 21808 89
+ 21797 142
= 127 21810
imp 21811 89
all 21812
imp 21813 89
imp 21814 89
imp 21809 21815
imp 21816 89
* 4635 127
s 21818
= 3330 21819
imp 21820 89
all 21821
imp 21822 89
* 1 21819
+ 21824 282
= 142 21825
imp 21826 89
all 21827
imp 21828 89
imp 21829 89
imp 21823 21830
imp 21831 89
= 7 21819
imp 21833 89
all 21834
imp 21835 89
+ 21824 5
= 142 21837
imp 21838 89
all 21839
imp 21840 89
imp 21841 89
imp 21836 21842
imp 21843 89
imp 21844 10671
imp 21832 21845
* 19262 142
s 21847
= 184 21848
imp 21849 89
all 21850
imp 21851 89
* 1 21848
+ 21853 17
= 282 21854
imp 21855 89
all 21856
imp 21857 89
imp 21858 89
imp 21852 21859
imp 21860 89
= 7 21848
imp 21862 89
all 21863
imp 21864 89
+ 21853 5
= 282 21866
imp 21867 89
all 21868
imp 21869 89
imp 21870 89
imp 21865 21871
imp 21872 89
imp 21873 119
imp 21861 21874
all 21875
= 184 471
imp 21877 89
all 21878
imp 21879 89
+ 21717 17
= 599 21881
imp 21882 89
all 21883
imp 21884 89
imp 21885 89
imp 21880 21886
imp 21887 89
imp 21725 119
imp 21888 21889
all 21890
all 21891
= 606 549
imp 21893 89
all 21894
imp 21895 89
imp 21896 89
imp 547 21897
imp 21898 89
= 606 704
imp 21900 89
all 21901
imp 21902 89
imp 21903 89
imp 703 21904
imp 21905 89
imp 21906 119
imp 21899 21907
all 21908
all 21909
all 21910
spec 717 17 4447
spec 21911 5 21912
spec 21892 648 21913
spec 21876 127 21914
spec 21846 658 21915
mp 21817 21916 4447
* 876 127
s 21918
= 7 21919
imp 21920 89
all 21921
imp 21922 89
* 1 21919
+ 21924 5
= 142 21925
imp 21926 89
all 21927
imp 21928 89
imp 21929 89
imp 21923 21930
imp 21931 89
+ 1185 1
= 21933 21819
imp 21934 89
all 21935
imp 21936 89
+ 21824 1184
= 142 21938
imp 21939 89
all 21940
imp 21941 89
imp 21942 89
imp 21937 21943
imp 21944 89
imp 21932 21945
imp 10781 21946
imp 10212 21698
all 21948
spec 21949 142 4447
spec 21947 1 21950
mp 10777 21951 10802
mp 21606 21952 4447
mp 21805 21917 21953
mp 21586 21789 21954
intro 21955
mp 21589 21623 21956
intro 21957
mp 21622 4447 21958
intro 21959
gen 21960
mp 21608 21615 21961
intro 21962
dne 21963
intro 21964
mp 995 4447 4447
intro 21966
intro 21967
mp 1772 4447 21968
intro 21969
dne 21970
mp 995 21965 21971
intro 21972
mp 1771 4447 4447
intro 21974
intro 21975
mp 1772 4447 21976
intro 21977
dne 21978
mp 1771 21973 21979
intro 21980
mp 1773 4447 4447
intro 21982
intro 21983
mp 1775 4447 21984
intro 21985
dne 21986
mp 1773 21981 21987
intro 21988
mp 1775 4447 20958
intro 21990
dne 21991
mp 262 21989 21992
intro 21993
mp 1776 21994 4447
mp 21592 4447 21995
intro 21996
gen 21997
mp 1778 4447 21998
intro 21999
dne 22000
mp 21585 4447 22001
intro 22002
gen 22003
mp 1781 4447 22004
intro 22005
dne 22006
intro 22007
gen 22008
gen 22009
mp 1807 21584 22010
intro 22011
= 5 51
= 17 51
= 649 19102
imp 22015 89
all 22016
imp 22017 89
+ 20342 142
= 127 22019
imp 22020 89
all 22021
imp 22022 89
imp 22023 89
imp 22018 22024
imp 22025 89
imp 20350 12817
imp 22026 22027
= 184 19171
imp 22029 89
all 22030
imp 22031 89
+ 20310 17
= 142 22033
imp 22034 89
all 22035
imp 22036 89
imp 22037 89
imp 22032 22038
imp 22039 89
= 7 19171
imp 22041 89
all 22042
imp 22043 89
+ 20310 5
= 142 22045
imp 22046 89
all 22047
imp 22048 89
imp 22049 89
imp 22044 22050
imp 22051 89
imp 22052 119
imp 22040 22053
all 22054
= 599 549
imp 22056 89
all 22057
imp 22058 89
imp 22059 89
imp 547 22060
imp 22061 89
= 599 704
imp 22063 89
all 22064
imp 22065 89
imp 22066 89
imp 703 22067
imp 22068 89
imp 22069 119
imp 22062 22070
all 22071
all 22072
all 22073
spec 717 5 4447
spec 22074 1 22075
spec 715 0 22076
spec 22055 17 22077
spec 22028 51 22078
mp 967 22079 4447
mp 262 22080 4447
intro 22081
mp 967 4447 4447
intro 22083
intro 22084
mp 1756 4447 22085
intro 22086
dne 22087
mp 967 22082 22088
intro 22089
mp 1755 4447 4447
intro 22091
intro 22092
mp 1756 4447 22093
intro 22094
dne 22095
mp 1755 22090 22096
intro 22097
mp 1757 4447 4447
intro 22099
intro 22100
mp 1759 4447 22101
intro 22102
dne 22103
mp 1757 22098 22104
intro 22105
mp 1759 4447 20958
intro 22107
dne 22108
mp 262 22106 22109
intro 22110
mp 1760 22111 4447
mp 22014 4447 22112
intro 22113
gen 22114
mp 1762 4447 22115
intro 22116
dne 22117
mp 22013 4447 22118
intro 22119
gen 22120
mp 1765 4447 22121
intro 22122
dne 22123
intro 22124
gen 22125
mp 1768 22012 22126
intro 22127
mp 1727 4447 4447
intro 22129
intro 22130
mp 1729 4447 22131
intro 22132
dne 22133
mp 1705 22134 4447
subst 3608 1 0 22135 7530
mp 1706 4447 4447
intro 22137
intro 22138
mp 1708 4447 22139
intro 22140
dne 22141
mp 1705 22142 4447
subst 2351 0 1 22136 22143
mp 119 4447 22144
intro 22145
imp 1323 2759
imp 22147 89
imp 22148 89
all 22149
imp 22150 89
imp 2555 1288
imp 1248 22152
imp 22153 89
imp 22151 22154
imp 22155 89
imp 22156 89
imp 2562 22157
imp 22158 89
imp 22159 89
imp 1845 22160
imp 22161 89
imp 22162 89
all 22163
imp 22164 89
imp 1279 2759
imp 22166 89
imp 22167 89
all 22168
imp 22169 89
imp 22170 22154
imp 22171 89
imp 22172 89
imp 3380 22173
imp 22174 89
imp 22175 89
imp 1640 22176
imp 22177 89
imp 22178 89
all 22179
imp 22180 89
imp 22181 2351
imp 22165 22182
imp 3671 8695
imp 22184 89
imp 22185 89
all 22186
imp 22187 89
imp 8701 1598
imp 1552 22189
imp 22190 89
imp 22188 22191
imp 22192 89
imp 22193 89
imp 9222 22194
imp 22195 89
imp 22196 89
imp 3657 22197
imp 22198 89
imp 22199 89
all 22200
imp 22201 89
imp 1586 8695
imp 22203 89
imp 22204 89
all 22205
imp 22206 89
imp 22207 22191
imp 22208 89
imp 22209 89
imp 8693 22210
imp 22211 89
imp 22212 89
imp 1571 22213
imp 22214 89
imp 22215 89
all 22216
imp 22217 89
imp 22218 119
imp 22202 22219
all 22220
imp 2632 1620
imp 22222 89
imp 22223 89
all 22224
imp 22225 89
imp 1387 2642
imp 2542 22227
imp 22228 89
imp 22226 22229
imp 22230 89
imp 22231 89
imp 1351 22232
imp 22233 89
imp 22234 89
imp 2618 22235
imp 22236 89
imp 22237 89
all 22238
imp 22239 89
imp 2793 1620
imp 22241 89
imp 22242 89
all 22243
imp 22244 89
imp 22245 22229
imp 22246 89
imp 22247 89
imp 1641 22248
imp 22249 89
imp 22250 89
imp 2779 22251
imp 22252 89
imp 22253 89
all 22254
imp 22255 89
imp 22256 119
imp 22240 22257
all 22258
all 22259
spec 1662 17 4447
spec 22260 127 22261
spec 22221 5 22262
spec 22183 1 22263
mp 1704 4447 4447
intro 22265
intro 22266
mp 1708 4447 22267
intro 22268
dne 22269
mp 1671 22270 4447
mp 1703 22264 22271
mp 1726 4447 4447
intro 22273
intro 22274
mp 1729 4447 22275
intro 22276
dne 22277
mp 1671 22278 4447
mp 1725 22272 22279
mp 119 4447 22280
intro 22281
mp 1705 22146 22282
intro 22283
dne 22284
intro 22285
intro 22286
gen 22287
gen 22288
gen 22289
gen 22290
mp 1736 22128 22291
intro 22292
imp 3671 1588
imp 22294 89
imp 22295 89
all 22296
imp 22297 89
imp 22298 1601
imp 22299 89
imp 22300 89
imp 1673 22301
imp 22302 89
imp 22303 89
imp 3657 22304
imp 22305 89
imp 22306 89
all 22307
imp 1541 19325
imp 22309 89
imp 22310 89
all 22311
imp 22312 89
imp 17952 89
imp 1553 22314
imp 1552 22315
imp 22316 89
imp 22313 22317
imp 22318 89
imp 22319 89
imp 1510 22320
imp 22321 89
imp 22322 89
imp 1508 22323
imp 22324 89
imp 2593 2759
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
imp 22330 2767
imp 22331 89
imp 22332 89
imp 2562 22333
imp 22334 89
imp 22335 89
imp 2561 22336
imp 22337 89
= 142 127
imp 22338 22339
imp 11907 22340
= 3261 606
imp 22342 89
imp 10057 22343
imp 22344 89
imp 22345 89
all 22346
imp 22347 89
= 3753 142
imp 22349 89
all 22350
imp 22351 89
imp 22352 89
imp 8701 22353
imp 3752 22354
imp 22355 89
imp 22348 22356
imp 22357 89
imp 22358 89
imp 10043 22359
imp 22360 89
imp 22361 89
imp 10042 22362
imp 22363 89
imp 8712 16235
imp 22364 22365
all 22366
imp 6107 5251
imp 6042 9274
imp 22369 89
imp 22370 89
all 22371
imp 22372 89
imp 22373 9287
imp 22374 89
imp 22375 89
imp 22368 22376
imp 22377 89
imp 22378 89
imp 6028 22379
imp 22380 89
imp 8775 16251
imp 22381 22382
all 22383
all 22384
spec 18709 127 18733
spec 22385 5 22386
spec 22367 17 22387
spec 22341 1 22388
mp 22325 22389 4447
mp 22306 22390 4447
mp 10670 4447 22391
intro 22392
gen 22393
mp 22308 4447 22394
intro 22395
dne 22396
mp 37 4447 22397
intro 22398
gen 22399
mp 1638 4447 22400
intro 22401
dne 22402
intro 22403
intro 22404
gen 22405
gen 22406
gen 22407
gen 22408
mp 1663 22293 22409
intro 22410
imp 1507 89
= 8 282
imp 22413 89
all 22414
imp 22415 89
imp 22416 10671
imp 11705 22417
spec 229 127 4447
spec 22418 5 22419
imp 1541 2444
all 22421
imp 22422 1329
imp 1329 22422
imp 22424 89
imp 22423 22425
imp 1586 1587
all 22427
imp 2632 2758
all 22429
imp 3531 2826
all 22431
imp 22432 16423
imp 16423 22432
imp 22434 89
imp 22433 22435
imp 22436 89
imp 2642 22437
imp 22430 22438
imp 2555 22439
imp 2542 22440
imp 4836 8694
all 22442
imp 10057 2546
all 22444
= 1503 17
imp 22446 89
all 22447
imp 22448 89
imp 22445 22449
imp 22449 22445
imp 22451 89
imp 22450 22452
imp 22453 89
imp 3758 22454
imp 22443 22455
imp 8701 22456
imp 3752 22457
all 22458
imp 5309 1280
all 22460
imp 6042 584
all 22462
= 2556 17
imp 22464 89
all 22465
imp 22466 89
imp 22463 22467
imp 22467 22463
imp 22469 89
imp 22468 22470
imp 22471 89
imp 3982 22472
imp 22461 22473
imp 1234 22474
imp 3976 22475
all 22476
all 22477
imp 5437 1280
all 22479
imp 4152 584
all 22481
imp 22482 1329
imp 1329 22482
imp 22484 89
imp 22483 22485
imp 22486 89
imp 4167 22487
imp 22480 22488
imp 1234 22489
imp 4161 22490
all 22491
all 22492
all 22493
spec 1342 282 4447
spec 22494 127 22495
spec 22478 142 22496
spec 22459 5 22497
spec 22441 1 22498
= 2556 5
imp 22500 89
all 22501
imp 22502 89
imp 22503 89
imp 22504 16229
spec 646 282 4447
spec 22505 51 22506
mp 22412 22507 4447
mp 1552 22499 22508
mp 1553 22509 4447
imp 2775 22430
imp 8712 22443
all 22512
imp 5309 1418
imp 22514 89
imp 22515 89
all 22516
imp 22517 89
imp 1234 3982
imp 3976 22519
imp 22520 89
imp 22518 22521
imp 22522 89
imp 22523 89
imp 1417 22524
imp 22525 89
imp 22526 89
imp 5295 22527
imp 22528 89
imp 22529 22461
all 22530
all 22531
spec 1449 282 4447
spec 22532 142 22533
spec 22513 5 22534
spec 22511 1 22535
mp 1609 22536 4447
mp 22428 22510 22537
imp 2775 2766
imp 8712 8703
all 22540
imp 22529 22520
all 22542
all 22543
spec 1454 282 4447
spec 22544 142 22545
spec 22541 5 22546
spec 22539 1 22547
mp 1609 22548 4447
mp 1552 22549 22508
mp 1553 22550 4447
mp 1598 22538 22551
mp 22423 4447 4447
intro 22553
intro 22554
mp 22426 22552 22555
intro 22556
dne 22557
imp 18670 22432
imp 4836 2546
all 22560
imp 8712 22561
all 22562
imp 5309 584
all 22564
imp 22529 22565
all 22566
all 22567
spec 1461 282 4447
spec 22568 142 22569
spec 22563 127 22570
spec 22559 17 22571
mp 1570 22572 4447
mp 22422 22558 22573
mp 1329 22420 22574
imp 1586 2444
all 22576
imp 22577 15462
imp 15462 22577
imp 22579 89
imp 22578 22580
imp 1541 1542
all 22582
imp 3531 2758
all 22584
imp 2632 2826
all 22586
imp 22587 16419
imp 16419 22587
imp 22589 89
imp 22588 22590
imp 22591 89
imp 2642 22592
imp 22585 22593
imp 2555 22594
imp 2542 22595
imp 8937 2546
all 22597
imp 22598 1329
imp 1329 22598
imp 22600 89
imp 22599 22601
imp 22602 89
imp 3758 22603
imp 22443 22604
imp 8701 22605
imp 3752 22606
all 22607
imp 4962 584
all 22609
imp 22610 11701
imp 11701 22610
imp 22612 89
imp 22611 22613
imp 22614 89
imp 3982 22615
imp 22461 22616
imp 1234 22617
imp 3976 22618
all 22619
all 22620
spec 22494 5 22495
spec 22621 142 22622
spec 22608 127 22623
spec 22596 17 22624
mp 1552 22625 22508
mp 1553 22626 4447
imp 18670 22585
spec 22513 127 22534
spec 22628 17 22629
mp 1570 22630 4447
mp 22583 22627 22631
imp 18670 2766
spec 22541 127 22546
spec 22633 17 22634
mp 1570 22635 4447
mp 1552 22636 22508
mp 1553 22637 4447
mp 1559 22632 22638
mp 22578 4447 4447
intro 22640
intro 22641
mp 22581 22639 22642
intro 22643
dne 22644
imp 2775 22587
spec 22563 5 22570
spec 22646 1 22647
mp 1609 22648 4447
mp 22577 22645 22649
mp 15462 22575 22650
mp 1610 4447 22651
intro 22652
imp 1586 1471
imp 22654 89
imp 22655 89
all 22656
imp 22657 89
imp 1481 1598
imp 1552 22659
imp 22660 89
imp 22658 22661
imp 22662 89
imp 22663 89
imp 1469 22664
imp 22665 89
imp 22666 89
imp 1571 22667
imp 22668 89
imp 1468 1233
imp 2632 1471
imp 22671 89
imp 22672 89
all 22673
imp 22674 89
imp 1481 2642
imp 2542 22676
imp 22677 89
imp 22675 22678
imp 22679 89
imp 22680 89
imp 22670 22681
imp 22682 89
imp 22683 89
imp 2618 22684
imp 22685 89
imp 22686 1233
imp 4836 1471
imp 22688 89
imp 22689 89
all 22690
imp 22691 89
imp 1481 3758
imp 3752 22693
imp 22694 89
imp 22692 22695
imp 22696 89
imp 22697 89
imp 1469 22698
imp 22699 89
imp 22700 89
imp 4820 22701
imp 22702 89
imp 22703 1415
all 22704
spec 1496 282 4447
spec 22705 5 22706
spec 22687 1 22707
imp 206 1233
= 1379 5
imp 22710 89
imp 2632 22711
imp 22712 89
imp 22713 89
all 22714
imp 22715 89
imp 207 2606
imp 2542 22717
imp 22718 89
imp 22716 22719
imp 22720 89
imp 22721 89
imp 22709 22722
imp 22723 89
imp 22724 89
imp 2618 22725
imp 22726 89
subst 22727 142 0 4447 4447
mp 22669 22708 22728
subst 2003 5 0 22729 7360
imp 1468 1350
imp 15338 89
imp 1541 22732
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
imp 1481 1559
imp 1552 22738
imp 22739 89
imp 22737 22740
imp 22741 89
imp 22742 89
imp 22731 22743
imp 22744 89
imp 22745 89
imp 1508 22746
imp 22747 89
imp 1468 1509
imp 3531 1471
imp 22750 89
imp 22751 89
all 22752
imp 22753 89
imp 22754 22678
imp 22755 89
imp 22756 89
imp 22749 22757
imp 22758 89
imp 22759 89
imp 3517 22760
imp 22761 89
imp 22762 1509
spec 22705 127 22706
spec 22763 17 22764
imp 206 1509
= 3261 5
imp 22767 89
imp 3531 22768
imp 22769 89
imp 22770 89
all 22771
imp 22772 89
imp 207 9699
imp 2542 22774
imp 22775 89
imp 22773 22776
imp 22777 89
imp 22778 89
imp 22766 22779
imp 22780 89
imp 22781 89
imp 3517 22782
imp 22783 89
subst 22784 142 0 4447 4447
mp 22748 22765 22785
subst 10671 0 5 22730 22786
mp 1610 4447 22787
intro 22788
mp 1553 22653 22789
intro 22790
dne 22791
mp 1610 4447 22792
intro 22793
imp 2775 2618
imp 8712 4820
all 22796
imp 22529 5295
all 22798
all 22799
spec 1501 282 4447
spec 22800 142 22801
spec 22797 5 22802
spec 22795 1 22803
mp 1609 22804 4447
mp 1507 22805 4447
subst 2003 5 0 22806 7360
imp 18670 3517
spec 22797 127 22802
spec 22808 17 22809
mp 1570 22810 4447
mp 1507 22811 4447
subst 10671 0 5 22807 22812
mp 1610 4447 22813
intro 22814
mp 22412 22794 22815
intro 22816
dne 22817
intro 22818
intro 22819
gen 22820
gen 22821
gen 22822
gen 22823
gen 22824
gen 22825
mp 1618 22411 22826
intro 22827
mp 1414 4447 4447
intro 22829
mp 1435 4447 4447
intro 22831
intro 22832
mp 1437 4447 22833
intro 22834
dne 22835
mp 1435 22830 22836
intro 22837
mp 1423 4447 4447
intro 22839
intro 22840
mp 1437 4447 22841
intro 22842
dne 22843
mp 1423 22838 22844
intro 22845
mp 1438 4447 4447
intro 22847
intro 22848
mp 1440 4447 22849
intro 22850
dne 22851
mp 1438 22846 22852
intro 22853
mp 1440 4447 19571
intro 22855
dne 22856
mp 1417 22854 22857
intro 22858
mp 1441 4447 4447
intro 22860
intro 22861
mp 1443 4447 22862
intro 22863
dne 22864
mp 1441 22859 22865
intro 22866
mp 1416 4447 4447
intro 22868
intro 22869
mp 1443 4447 22870
intro 22871
dne 22872
mp 1416 22867 22873
intro 22874
mp 1444 22875 4447
intro 22876
intro 22877
gen 22878
gen 22879
gen 22880
gen 22881
mp 1502 22828 22882
intro 22883
mp 1468 4447 9793
intro 22885
mp 1484 4447 4447
intro 22887
intro 22888
mp 1486 4447 22889
intro 22890
dne 22891
mp 1484 22886 22892
intro 22893
mp 1476 4447 4447
intro 22895
intro 22896
mp 1486 4447 22897
intro 22898
dne 22899
mp 1476 22894 22900
intro 22901
mp 1487 4447 4447
intro 22903
intro 22904
mp 1489 4447 22905
intro 22906
dne 22907
mp 1487 22902 22908
intro 22909
mp 1469 4447 4447
intro 22911
intro 22912
mp 1489 4447 22913
intro 22914
dne 22915
mp 1469 22910 22916
intro 22917
mp 1490 4447 4447
intro 22919
intro 22920
mp 1492 4447 22921
intro 22922
dne 22923
mp 1490 22918 22924
intro 22925
mp 1467 4447 4447
intro 22927
intro 22928
mp 1492 4447 22929
intro 22930
dne 22931
mp 1467 22926 22932
intro 22933
mp 1493 22934 4447
intro 22935
gen 22936
gen 22937
gen 22938
mp 1497 22884 22939
intro 22940
spec 582 5 4447
imp 1378 1380
imp 1570 22943
imp 3531 2595
imp 22945 89
imp 22946 89
all 22947
imp 22948 89
imp 22949 2609
imp 22950 89
imp 22951 89
imp 10023 22952
imp 22953 89
imp 22954 89
imp 3517 22955
imp 22956 89
imp 1541 1587
imp 22957 22958
all 22959
imp 2793 2758
imp 9245 22961
all 22962
all 22963
imp 4037 1381
imp 22965 89
imp 22966 89
all 22967
imp 22968 89
= 3977 17
imp 22970 89
all 22971
imp 22972 89
imp 22973 89
imp 1387 22974
imp 3976 22975
imp 22976 89
imp 22969 22977
imp 22978 89
imp 22979 89
imp 1351 22980
imp 22981 89
imp 22982 89
imp 4023 22983
imp 22984 89
imp 4836 1280
imp 22985 22986
all 22987
all 22988
all 22989
spec 1409 142 4447
spec 22990 127 22991
spec 22964 17 22992
spec 22960 5 22993
spec 22944 1 22994
mp 1403 22995 4447
mp 1224 22996 4447
mp 1280 22942 22997
intro 22998
intro 22999
gen 23000
intro 23001
gen 23002
gen 23003
gen 23004
gen 23005
mp 1462 22941 23006
intro 23007
mp 1427 4447 4447
mp 1234 23009 4447
intro 23010
mp 1435 23011 22836
intro 23012
mp 1423 23013 22844
intro 23014
mp 1438 23015 22852
intro 23016
mp 1417 23017 22857
intro 23018
mp 1441 23019 22865
intro 23020
mp 1416 23021 22873
intro 23022
mp 1444 23023 4447
intro 23024
intro 23025
intro 23026
gen 23027
gen 23028
gen 23029
gen 23030
mp 1455 23008 23031
intro 23032
intro 22997
gen 23034
intro 23035
gen 23036
gen 23037
gen 23038
gen 23039
mp 1450 23033 23040
intro 23041
= 9975 142
imp 1354 1199
imp 23044 89
imp 23045 89
imp 262 23046
imp 23047 89
imp 23048 89
all 23049
imp 23050 89
imp 23051 89
all 23052
imp 23053 89
imp 1530 4527
imp 23055 89
imp 23056 89
imp 262 23057
imp 23058 89
imp 23059 89
all 23060
imp 23061 89
imp 23062 89
all 23063
imp 23064 89
imp 1541 119
imp 23065 23066
imp 3520 14301
imp 23068 89
imp 23069 89
imp 262 23070
imp 23071 89
imp 23072 89
all 23073
imp 23074 89
imp 23075 89
all 23076
imp 23077 89
imp 3531 119
imp 23078 23079
all 23080
imp 4825 1082
imp 23082 89
imp 23083 89
imp 262 23084
imp 23085 89
imp 23086 89
all 23087
imp 23088 89
imp 23089 89
all 23090
imp 23091 89
imp 4836 119
imp 23092 23093
all 23094
all 23095
spec 1098 282 4447
spec 23096 127 23097
spec 23081 1 23098
spec 23067 5 23099
mp 1378 23100 4447
mp 23054 23101 4447
subst 1542 1 5 23102 4447
intro 23103
mp 1380 4447 4447
intro 23105
intro 23106
mp 1382 4447 23107
intro 23108
dne 23109
mp 1380 23104 23110
intro 23111
mp 1378 4447 4447
intro 23113
intro 23114
mp 1382 4447 23115
intro 23116
dne 23117
mp 1378 23112 23118
intro 23119
mp 1383 23120 4447
mp 23043 4447 23121
intro 23122
gen 23123
mp 1385 4447 23124
intro 23125
dne 23126
intro 23127
mp 1394 4447 4447
intro 23129
intro 23130
mp 1396 4447 23131
intro 23132
dne 23133
mp 1394 23128 23134
intro 23135
mp 1386 4447 4447
intro 23137
intro 23138
mp 1396 4447 23139
intro 23140
dne 23141
mp 1386 23136 23142
intro 23143
mp 1397 4447 4447
intro 23145
intro 23146
mp 1399 4447 23147
intro 23148
dne 23149
mp 1397 23144 23150
intro 23151
mp 1351 4447 4447
intro 23153
intro 23154
mp 1399 4447 23155
intro 23156
dne 23157
mp 1351 23152 23158
intro 23159
mp 1400 4447 4447
intro 23161
intro 23162
mp 1402 4447 23163
intro 23164
dne 23165
mp 1400 23160 23166
intro 23167
mp 1349 4447 4447
intro 23169
intro 23170
mp 1402 4447 23171
intro 23172
dne 23173
mp 1349 23168 23174
intro 23175
mp 1403 23176 4447
intro 23177
intro 23178
gen 23179
gen 23180
gen 23181
gen 23182
gen 23183
mp 1410 23042 23184
intro 23185
imp 1279 89
all 23187
imp 770 1527
all 23189
all 23190
imp 23191 864
imp 23192 89
imp 23193 89
imp 262 23194
imp 23195 89
imp 23196 89
all 23197
imp 23198 89
imp 23199 89
all 23200
imp 23201 89
imp 23202 89
all 23203
imp 23204 89
spec 922 142 4447
spec 23205 5 23206
imp 2921 89
all 23208
imp 770 2579
all 23210
all 23211
imp 23212 864
imp 23213 89
imp 23214 89
imp 262 23215
imp 23216 89
imp 23217 89
all 23218
imp 23219 89
imp 23220 89
all 23221
imp 23222 89
imp 23223 89
all 23224
imp 23225 89
spec 922 282 4447
spec 23226 142 23227
= 17384 282
imp 23229 89
all 23230
imp 23231 89
= 17384 2464
imp 23233 89
all 23234
imp 23235 89
* 17549 1
= 23237 163
imp 23238 89
all 23239
imp 23240 89
imp 23241 3757
imp 1234 23242
* 161 1
= 23244 2242
imp 23245 89
all 23246
imp 23247 89
imp 23248 927
imp 1387 23249
all 23250
spec 1243 5 4447
spec 23251 599 23252
spec 23243 17 23253
subst 15337 9975 142 4447 15342
subst 4900 9975 0 15340 23255
mp 1509 4447 23256
intro 23257
mp 1854 23254 23258
= 23237 5
imp 23260 89
all 23261
imp 23262 89
subst 23263 142 9975 23255 4447
mp 23236 23259 23264
mp 11895 4447 23265
intro 23266
= 17384 5
imp 23268 89
all 23269
imp 23270 89
= 23237 17
imp 23272 89
all 23273
imp 23274 89
imp 927 23263
imp 23275 23276
* 17719 1
= 23278 17
imp 23279 89
all 23280
imp 23281 89
= 23278 5
imp 23283 89
all 23284
imp 23285 89
imp 927 23286
imp 23282 23287
all 23288
spec 935 937 4447
spec 23289 1 23290
spec 23277 142 23291
imp 4631 1527
all 23293
all 23294
s 17719
+ 23296 1
= 23297 4637
imp 23298 89
all 23299
imp 23300 89
+ 4642 17719
= 17 23302
imp 23303 89
all 23304
imp 23305 89
imp 23306 89
imp 23301 23307
imp 23308 89
imp 23309 89
imp 23295 23310
imp 23311 89
imp 23312 89
imp 262 23313
imp 23314 89
imp 23315 89
all 23316
imp 23317 89
imp 23318 89
all 23319
imp 23320 89
= 649 599
imp 23322 89
all 23323
imp 23324 89
imp 19258 2579
all 23326
all 23327
* 282 1249
s 23329
+ 23330 1
= 23331 19264
imp 23332 89
all 23333
imp 23334 89
+ 19269 23329
= 17 23336
imp 23337 89
all 23338
imp 23339 89
imp 23340 89
imp 23335 23341
imp 23342 89
imp 23343 89
imp 23328 23344
imp 23345 89
imp 23346 89
imp 262 23347
imp 23348 89
imp 23349 89
all 23350
imp 23351 89
imp 23352 89
all 23353
imp 23354 89
imp 12067 23263
imp 23355 23356
imp 10773 23357
= 4453 777
imp 23359 89
all 23360
imp 23361 89
imp 2957 3729
all 23363
all 23364
= 649 2963
imp 23366 89
all 23367
imp 23368 89
+ 2968 142
= 17 23370
imp 23371 89
all 23372
imp 23373 89
imp 23374 89
imp 23369 23375
imp 23376 89
imp 23377 89
imp 23365 23378
imp 23379 89
imp 23380 89
imp 262 23381
imp 23382 89
imp 23383 89
all 23384
imp 23385 89
imp 23386 89
all 23387
imp 23388 89
imp 4197 3729
all 23390
all 23391
imp 23392 4216
imp 23393 89
imp 23394 89
imp 262 23395
imp 23396 89
imp 23397 89
all 23398
imp 23399 89
imp 23400 89
all 23401
imp 23402 89
imp 23403 927
imp 23389 23404
imp 23362 23405
all 23406
imp 5136 3937
all 23408
all 23409
= 649 5142
imp 23411 89
all 23412
imp 23413 89
+ 5147 142
= 17 23415
imp 23416 89
all 23417
imp 23418 89
imp 23419 89
imp 23414 23420
imp 23421 89
imp 23422 89
imp 23410 23423
imp 23424 89
imp 23425 89
imp 262 23426
imp 23427 89
imp 23428 89
all 23429
imp 23430 89
imp 23431 89
all 23432
imp 23433 89
imp 5309 927
imp 23434 23435
imp 20001 23436
all 23437
all 23438
imp 4231 1199
imp 23440 89
imp 23441 89
imp 262 23442
imp 23443 89
imp 23444 89
all 23445
imp 23446 89
imp 23447 89
all 23448
imp 23449 89
imp 5437 927
imp 23450 23451
imp 147 23452
all 23453
all 23454
all 23455
spec 1231 599 4447
spec 23456 386 23457
spec 23439 282 23458
spec 23407 937 23459
spec 23358 1 23460
= 1503 142
imp 23462 89
all 23463
imp 23464 89
imp 23465 89
spec 22505 127 22506
mp 23466 23467 4447
mp 23325 23461 23468
imp 3660 1199
imp 23470 89
imp 23471 89
imp 262 23472
imp 23473 89
imp 23474 89
all 23475
imp 23476 89
imp 23477 89
all 23478
imp 23479 89
= 19390 19264
imp 23481 89
all 23482
imp 23483 89
+ 19269 19388
= 17 23485
imp 23486 89
all 23487
imp 23488 89
imp 23489 89
imp 23484 23490
imp 23491 89
imp 23492 89
imp 23328 23493
imp 23494 89
imp 23495 89
imp 262 23496
imp 23497 89
imp 23498 89
all 23499
imp 23500 89
imp 23501 89
all 23502
imp 23503 89
imp 2593 23504
spec 19447 127 19448
spec 23505 5 23506
mp 23480 23507 4447
mp 23321 23469 23508
mp 2921 23509 4447
mp 23271 23292 23510
imp 12067 2444
spec 23512 1 4447
mp 2921 23513 4447
mp 455 23511 23514
mp 23232 23267 23515
intro 23516
imp 2593 1542
spec 23518 5 4447
mp 23480 23519 4447
mp 23043 23517 23520
mp 89 4447 23521
intro 23522
gen 23523
mp 23209 23228 23524
intro 23525
dne 23526
mp 89 4447 23527
intro 23528
gen 23529
mp 23188 23207 23530
intro 23531
dne 23532
intro 23533
dne 23534
intro 23535
mp 1330 4447 23536
imp 3671 89
all 23538
spec 23226 17 23227
imp 927 1432
imp 18013 23541
all 23542
spec 935 5 4447
spec 23543 1 23544
spec 933 142 23545
imp 2910 14301
imp 23547 89
imp 23548 89
imp 262 23549
imp 23550 89
imp 23551 89
all 23552
imp 23553 89
imp 23554 89
all 23555
imp 23556 89
= 2556 282
imp 23558 89
all 23559
imp 23560 89
imp 12056 21260
imp 23562 89
imp 23563 89
imp 262 23564
imp 23565 89
imp 23566 89
all 23567
imp 23568 89
imp 23569 89
all 23570
imp 23571 89
imp 2593 931
imp 23572 23573
imp 23561 23574
= 3707 599
imp 23576 89
all 23577
imp 23578 89
imp 23392 21286
imp 23580 89
imp 23581 89
imp 262 23582
imp 23583 89
imp 23584 89
all 23585
imp 23586 89
imp 23587 89
all 23588
imp 23589 89
imp 3835 927
imp 23590 23591
imp 23579 23592
all 23593
= 3910 127
imp 23595 89
all 23596
imp 23597 89
imp 5079 3937
all 23599
all 23600
= 649 5085
imp 23602 89
all 23603
imp 23604 89
+ 5090 142
= 17 23606
imp 23607 89
all 23608
imp 23609 89
imp 23610 89
imp 23605 23611
imp 23612 89
imp 23613 89
imp 23601 23614
imp 23615 89
imp 23616 89
imp 262 23617
imp 23618 89
imp 23619 89
all 23620
imp 23621 89
imp 23622 89
all 23623
imp 23624 89
imp 23625 23435
imp 23598 23626
all 23627
all 23628
spec 23456 282 23457
spec 23629 127 23630
spec 23594 5 23631
spec 23575 1 23632
mp 23465 23633 4447
mp 23557 23634 4447
mp 3671 23635 4447
mp 927 23546 23636
spec 453 17 4447
spec 23518 1 4447
mp 3671 23639 4447
mp 1380 23638 23640
intro 23641
mp 455 23637 23642
mp 16856 4447 23643
intro 23644
gen 23645
mp 23539 23540 23646
intro 23647
dne 23648
intro 23649
gen 23650
intro 23651
mp 1331 23537 23652
intro 23653
intro 23654
intro 23655
intro 23656
intro 23657
gen 23658
gen 23659
gen 23660
gen 23661
gen 23662
mp 1343 23186 23663
intro 23664
spec 343 1 4447
= 142 208
imp 23667 89
all 23668
spec 213 127 4447
mp 1387 23670 4447
= 163 17
* 163 208
= 23673 235
* 161 208
* 127 208
= 23675 23676
= 161 127
imp 23677 23678
* 1138 208
= 23680 236
= 1138 5
imp 23681 23682
all 23683
spec 244 163 4447
spec 23684 17 23685
spec 23679 1 23686
= 23244 341
* 161 282
= 23689 1
* 2657 17
= 23691 1
= 1283 10266
spec 66 142 4447
spec 23693 17 23694
subst 23692 161 2459 23695 4447
= 1 23691
* 15166 17
= 23698 1
* 142 2454
= 23700 1
* 9985 142
spec 14477 142 14478
= 23689 10266
refl 15393
law 23705
subst 23704 163 9985 19781 23706
= 1 23689
* 142 70
= 23244 23709
spec 14464 5 14465
spec 23710 142 23711
subst 23708 15393 15384 23712 23706
subst 23701 15393 23702 23707 23713
subst 23701 23702 14416 23703 23714
* 142 15231
= 23716 1428
spec 23693 5 23694
refl 15407
law 23719
subst 23717 2242 9979 23718 23720
* 15166 1
* 142 1283
= 23722 23723
spec 14464 142 14465
spec 23724 5 23725
subst 23699 15407 15384 23721 23726
subst 23699 15384 14416 23715 23727
= 23691 1379
spec 23693 127 23694
refl 15367
law 23731
subst 23729 2336 8882 23730 23732
subst 23692 15381 14416 23728 23733
subst 23697 15367 14416 23734 23732
subst 23690 23702 14416 23703 23707
subst 23690 14416 15367 23735 23736
subst 23690 15367 2459 23696 23737
subst 23688 142 208 4447 23738
mp 23674 23687 23739
mp 23672 4447 23740
intro 23741
gen 23742
mp 23669 23671 23743
intro 23744
dne 23745
mp 924 23666 23746
intro 23747
mp 345 4447 23748
intro 23749
gen 23750
mp 1238 4447 23751
intro 23752
dne 23753
intro 23754
intro 23755
gen 23756
gen 23757
gen 23758
mp 1244 23665 23759
intro 23760
spec 23226 1 23227
= 3330 1298
imp 23763 89
all 23764
imp 23765 89
+ 1303 282
= 17 23767
imp 23768 89
all 23769
imp 23770 89
imp 23771 89
imp 23766 23772
imp 23773 89
imp 23774 89
imp 1530 23775
imp 23776 89
imp 23777 89
imp 262 23778
imp 23779 89
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
all 23784
imp 23785 89
= 14262 1298
imp 23787 89
all 23788
imp 23789 89
+ 1303 14260
= 17 23791
imp 23792 89
all 23793
imp 23794 89
imp 23795 89
imp 23790 23796
imp 23797 89
imp 23798 89
imp 1530 23799
imp 23800 89
imp 23801 89
imp 262 23802
imp 23803 89
imp 23804 89
all 23805
imp 23806 89
imp 23807 89
all 23808
imp 23809 89
s 19499
+ 23811 1
= 23812 2873
imp 23813 89
all 23814
imp 23815 89
+ 2878 19499
= 17 23817
imp 23818 89
all 23819
imp 23820 89
imp 23821 89
imp 23816 23822
imp 23823 89
imp 23824 89
imp 3520 23825
imp 23826 89
imp 23827 89
imp 262 23828
imp 23829 89
imp 23830 89
all 23831
imp 23832 89
imp 23833 89
all 23834
imp 23835 89
imp 3531 17968
imp 23836 23837
imp 10046 12501
imp 23839 89
imp 23840 89
imp 262 23841
imp 23842 89
imp 23843 89
all 23844
imp 23845 89
imp 23846 89
all 23847
imp 23848 89
imp 10057 119
imp 23849 23850
all 23851
imp 5298 1082
imp 23853 89
imp 23854 89
imp 262 23855
imp 23856 89
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
all 23861
imp 23862 89
imp 5309 119
imp 23863 23864
all 23865
all 23866
spec 1098 599 4447
spec 23867 142 23868
spec 23852 341 23869
spec 23838 17 23870
imp 598 2579
all 23872
all 23873
= 23812 20448
imp 23875 89
all 23876
imp 23877 89
* 1 20448
+ 23879 19499
= 17 23880
imp 23881 89
all 23882
imp 23883 89
imp 23884 89
imp 23878 23885
imp 23886 89
imp 23887 89
imp 23874 23888
imp 23889 89
imp 23890 89
imp 262 23891
imp 23892 89
imp 23893 89
all 23894
imp 23895 89
imp 23896 89
all 23897
imp 23898 89
+ 1511 606
= 184 23900
imp 23901 89
all 23902
imp 23903 89
imp 23904 2579
all 23905
all 23906
s 17192
+ 23908 1
+ 810 282
s 23910
* 23911 5
s 23912
= 23909 23913
imp 23914 89
all 23915
imp 23916 89
* 1 23913
+ 23918 17192
= 17 23919
imp 23920 89
all 23921
imp 23922 89
imp 23923 89
imp 23917 23924
imp 23925 89
imp 23926 89
imp 23907 23927
imp 23928 89
imp 23929 89
imp 262 23930
imp 23931 89
imp 23932 89
all 23933
imp 23934 89
imp 23935 89
all 23936
imp 23937 89
imp 2793 23938
imp 9911 3729
all 23940
all 23941
s 16262
+ 23943 1
= 23944 9918
imp 23945 89
all 23946
imp 23947 89
+ 9923 16262
= 17 23949
imp 23950 89
all 23951
imp 23952 89
imp 23953 89
imp 23948 23954
imp 23955 89
imp 23956 89
imp 23942 23957
imp 23958 89
imp 23959 89
imp 262 23960
imp 23961 89
imp 23962 89
all 23963
imp 23964 89
imp 23965 89
all 23966
imp 23967 89
imp 9309 23968
all 23969
= 4453 2873
imp 23971 89
all 23972
imp 23973 89
+ 2878 599
= 17 23975
imp 23976 89
all 23977
imp 23978 89
imp 23979 89
imp 23974 23980
imp 23981 89
imp 23982 89
imp 2910 23983
imp 23984 89
imp 23985 89
imp 262 23986
imp 23987 89
imp 23988 89
all 23989
imp 23990 89
imp 23991 89
all 23992
imp 23993 89
imp 14317 3937
all 23995
all 23996
imp 23997 14338
imp 23998 89
imp 23999 89
imp 262 24000
imp 24001 89
imp 24002 89
all 24003
imp 24004 89
imp 24005 89
all 24006
imp 24007 89
imp 9389 24008
all 24009
all 24010
imp 12067 24011
spec 9966 282 9967
spec 24012 127 24013
mp 23994 24014 4447
spec 23970 5 24015
spec 23939 1 24016
mp 23202 24017 4447
subst 23899 562 142 4447 24018
mp 23810 23871 24019
mp 23786 24020 4447
= 341 341
= 1428 2242
imp 24023 89
spec 24024 1 4447
mp 24022 24025 15294
intro 24026
subst 1287 341 17 24021 24027
mp 2268 4447 24028
intro 24029
gen 24030
mp 23204 23762 24031
intro 24032
dne 24033
mp 345 4447 24034
intro 24035
gen 24036
mp 146 4447 24037
intro 24038
dne 24039
intro 24040
intro 24041
intro 24042
gen 24043
gen 24044
gen 24045
gen 24046
gen 24047
mp 1232 23761 24048
intro 24049
+ 777 876
= 184 24051
imp 24052 89
all 24053
imp 24054 89
imp 24055 1115
all 24056
all 24057
+ 599 648
s 24059
* 24060 5
s 24061
= 1140 24062
imp 24063 89
all 24064
imp 24065 89
* 1 24062
+ 24067 1138
= 17 24068
imp 24069 89
all 24070
imp 24071 89
imp 24072 89
imp 24066 24073
imp 24074 89
imp 24075 89
imp 24058 24076
imp 24077 89
imp 24078 89
imp 262 24079
imp 24080 89
imp 24081 89
all 24082
imp 24083 89
imp 24084 89
all 24085
imp 24086 89
imp 10265 24087
all 24088
imp 1171 24089
all 24090
= 184 8277
imp 24092 89
all 24093
imp 24094 89
imp 24095 1027
all 24096
all 24097
* 5902 5
s 24099
= 9842 24100
imp 24101 89
all 24102
imp 24103 89
* 1 24100
+ 24105 2336
= 17 24106
imp 24107 89
all 24108
imp 24109 89
imp 24110 89
imp 24104 24111
imp 24112 89
imp 24113 89
imp 24098 24114
imp 24115 89
imp 24116 89
imp 262 24117
imp 24118 89
imp 24119 89
all 24120
imp 24121 89
imp 24122 89
all 24123
imp 24124 89
imp 19011 24125
all 24126
ind 1171
+ 777 0
= 184 24129
imp 24130 89
all 24131
imp 24132 89
imp 24133 1115
all 24134
all 24135
* 5904 5
s 24137
= 752 24138
imp 24139 89
all 24140
imp 24141 89
* 1 24138
+ 24143 127
= 17 24144
imp 24145 89
all 24146
imp 24147 89
imp 24148 89
imp 24142 24149
imp 24150 89
imp 24151 89
imp 24136 24152
imp 24153 89
imp 24154 89
imp 262 24155
imp 24156 89
imp 24157 89
all 24158
imp 24159 89
imp 24160 89
all 24161
imp 24162 89
= 1 69
imp 11834 980
spec 982 127 4447
spec 24165 1 24166
mp 19011 24167 4447
subst 3608 1 51 24168 7530
spec 53 5 4447
subst 15500 51 1 24169 24170
refl 59
law 24172
subst 24164 59 5 24171 24173
imp 598 1115
all 24175
all 24176
= 3330 20448
imp 24178 89
all 24179
imp 24180 89
+ 23879 282
= 17 24182
imp 24183 89
all 24184
imp 24185 89
imp 24186 89
imp 24181 24187
imp 24188 89
imp 24189 89
imp 24177 24190
imp 24191 89
imp 24192 89
imp 262 24193
imp 24194 89
imp 24195 89
all 24196
imp 24197 89
imp 24198 89
all 24199
imp 24200 89
= 1 8305
refl 8303
law 24203
subst 24202 8303 17 8309 24204
subst 24201 17 8303 24205 4447
subst 24163 5 59 24174 24206
intro 24207
gen 24208
mp 24127 24128 24209
imp 10212 1265
all 24211
all 24212
imp 24213 10232
imp 24214 89
imp 24215 89
imp 262 24216
imp 24217 89
imp 24218 89
all 24219
imp 24220 89
imp 24221 89
all 24222
imp 24223 89
= 5 9246
imp 24225 89
imp 3671 24226
imp 24227 89
imp 24228 89
all 24229
imp 24230 89
imp 24224 24231
imp 880 1527
all 24233
all 24234
imp 24235 996
imp 24236 89
imp 24237 89
imp 262 24238
imp 24239 89
imp 24240 89
all 24241
imp 24242 89
imp 24243 89
all 24244
imp 24245 89
= 5 8114
imp 24247 89
imp 2793 24248
imp 24249 89
imp 24250 89
all 24251
imp 24252 89
imp 24246 24253
all 24254
spec 1068 142 4447
spec 24255 5 24256
spec 24232 1 24257
mp 10265 24258 4447
+ 810 1296
= 184 24260
imp 24261 89
all 24262
imp 24263 89
imp 24264 1265
all 24265
all 24266
+ 606 650
s 24268
* 24269 5
s 24270
= 19725 24271
imp 24272 89
all 24273
imp 24274 89
* 1 24271
+ 24276 19723
= 17 24277
imp 24278 89
all 24279
imp 24280 89
imp 24281 89
imp 24275 24282
imp 24283 89
imp 24284 89
imp 24267 24285
imp 24286 89
imp 24287 89
imp 262 24288
imp 24289 89
imp 24290 89
all 24291
imp 24292 89
imp 24293 89
all 24294
imp 24295 89
+ 1249 2871
= 184 24297
imp 24298 89
all 24299
imp 24300 89
imp 24301 1527
all 24302
all 24303
s 24051
* 24305 5
s 24306
= 752 24307
imp 24308 89
all 24309
imp 24310 89
* 1 24307
+ 24312 127
= 17 24313
imp 24314 89
all 24315
imp 24316 89
imp 24317 89
imp 24311 24318
imp 24319 89
imp 24320 89
imp 24304 24321
imp 24322 89
imp 24323 89
imp 262 24324
imp 24325 89
imp 24326 89
all 24327
imp 24328 89
imp 24329 89
all 24330
imp 24331 89
* 341 282
* 2242 599
= 24334 1
* 127 10266
* 142 937
= 24337 1428
subst 2003 5 10266 4447 7360
refl 24336
law 24340
subst 24338 10266 5 24339 24341
* 1 884
= 1 24337
= 24337 1
* 1058 282
spec 14447 282 14448
= 24334 9246
refl 24333
law 24349
subst 24348 341 1058 14453 24350
= 1 24334
spec 14460 282 14466
subst 24352 24333 24336 24353 24350
subst 24345 24333 24346 24351 24354
subst 24345 24346 24343 24347 24355
subst 24344 24336 24343 24356 24341
subst 24335 24346 24343 24347 24351
subst 24335 24343 24336 24357 24358
subst 24335 24336 163 24342 24359
imp 598 1527
all 24361
all 24362
* 19499 810
s 24364
+ 24365 1
= 24366 20448
imp 24367 89
all 24368
imp 24369 89
+ 23879 24364
= 17 24371
imp 24372 89
all 24373
imp 24374 89
imp 24375 89
imp 24370 24376
imp 24377 89
imp 24378 89
imp 24363 24379
imp 24380 89
imp 24381 89
imp 262 24382
imp 24383 89
imp 24384 89
all 24385
imp 24386 89
imp 24387 89
all 24388
imp 24389 89
s 148
+ 142 183
s 12046
= 24393 1
+ 51 12045
+ 282 386
= 1 24396
= 24396 1
+ 142 8131
+ 282 7581
= 24400 1
+ 51 148
+ 51 12046
= 24403 319
refl 24402
law 24405
subst 24404 148 12045 12048 24406
spec 7593 17 7599
subst 24401 24402 24395 24407 24408
= 24396 1344
refl 24392
law 24411
subst 24410 183 8131 8319 24412
subst 24398 24399 24395 24409 24413
subst 24397 24392 24395 24414 24412
+ 12045 51
+ 127 282
+ 24417 51
= 24418 1
+ 17 7543
spec 8335 142 8341
+ 17 7532
+ 127 5894
= 24423 128
refl 24422
law 24425
subst 24424 7532 7543 7559 24426
+ 24417 1
+ 127 1344
= 24428 24429
spec 8390 142 8391
spec 24430 51 24431
subst 24419 24422 24420 24427 24432
subst 24419 24420 24395 24421 24433
s 12045
= 1 24418
+ 12045 0
s 24437
+ 24417 0
s 24439
= 24440 208
add0 12045
law 24442
refl 24438
law 24444
subst 24441 24437 12045 24443 24445
addS 12045 0
law 24447
subst 24419 24438 24435 24446 24448
refl 24416
law 24450
subst 24436 24416 24435 24449 24451
= 24393 208
refl 24391
law 24454
subst 24453 148 12045 12048 24455
subst 24394 24435 24416 24452 24456
subst 24394 24416 24395 24434 24457
subst 24394 24395 24392 24415 24458
imp 3268 1265
all 24460
all 24461
= 14262 3275
imp 24463 89
all 24464
imp 24465 89
+ 3280 14260
= 17 24467
imp 24468 89
all 24469
imp 24470 89
imp 24471 89
imp 24466 24472
imp 24473 89
imp 24474 89
imp 24462 24475
imp 24476 89
imp 24477 89
imp 262 24478
imp 24479 89
imp 24480 89
all 24481
imp 24482 89
imp 24483 89
all 24484
imp 24485 89
imp 9655 1527
all 24487
all 24488
imp 24489 9675
imp 24490 89
imp 24491 89
imp 262 24492
imp 24493 89
imp 24494 89
all 24495
imp 24496 89
imp 24497 89
all 24498
imp 24499 89
s 9651
= 184 24501
imp 24502 89
all 24503
imp 24504 89
imp 24505 1527
all 24506
all 24507
s 9659
* 24509 5
s 24510
= 19357 24511
imp 24512 89
all 24513
imp 24514 89
* 1 24511
+ 24516 17681
= 17 24517
imp 24518 89
all 24519
imp 24520 89
imp 24521 89
imp 24515 24522
imp 24523 89
imp 24524 89
imp 24508 24525
imp 24526 89
imp 24527 89
imp 262 24528
imp 24529 89
imp 24530 89
all 24531
imp 24532 89
imp 24533 89
all 24534
imp 24535 89
imp 24500 24536
imp 880 2579
all 24538
all 24539
= 19390 889
imp 24541 89
all 24542
imp 24543 89
+ 894 19388
= 17 24545
imp 24546 89
all 24547
imp 24548 89
imp 24549 89
imp 24544 24550
imp 24551 89
imp 24552 89
imp 24540 24553
imp 24554 89
imp 24555 89
imp 262 24556
imp 24557 89
imp 24558 89
all 24559
imp 24560 89
imp 24561 89
all 24562
imp 24563 89
imp 23223 24564
all 24565
spec 917 282 4447
spec 24566 148 24567
spec 24537 341 24568
= 23909 9661
imp 24570 89
all 24571
imp 24572 89
+ 9666 17192
= 17 24574
imp 24575 89
all 24576
imp 24577 89
imp 24578 89
imp 24573 24579
imp 24580 89
imp 24581 89
imp 24489 24582
imp 24583 89
imp 24584 89
imp 262 24585
imp 24586 89
imp 24587 89
all 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
imp 3671 24593
spec 24594 1 4447
mp 1279 24595 4447
mp 24486 24569 24596
subst 24390 24391 24392 24459 24597
subst 24332 24333 163 24360 24598
intro 24599
mp 10267 4447 4447
intro 24601
intro 24602
mp 10269 4447 24603
intro 24604
dne 24605
mp 10267 24600 24606
intro 24607
mp 1279 4447 4447
intro 24609
intro 24610
mp 10269 4447 24611
intro 24612
dne 24613
mp 1279 24608 24614
intro 24615
mp 10270 24616 4447
mp 24296 4447 24617
intro 24618
gen 24619
mp 10272 24259 24620
intro 24621
dne 24622
intro 24623
gen 24624
intro 24625
gen 24626
mp 24091 24210 24627
intro 24628
gen 24629
gen 24630
gen 24631
mp 1176 24050 24632
intro 24633
imp 10215 21374
imp 24635 89
imp 24636 89
imp 262 24637
imp 24638 89
imp 24639 89
all 24640
imp 24641 89
imp 24642 89
all 24643
imp 24644 89
imp 10243 119
imp 24645 24646
all 24647
all 24648
imp 1097 24649
all 24650
imp 10187 21404
imp 24652 89
imp 24653 89
imp 262 24654
imp 24655 89
imp 24656 89
all 24657
imp 24658 89
imp 24659 89
all 24660
imp 24661 89
imp 10198 119
imp 24662 24663
all 24664
all 24665
ind 1097
imp 19011 980
spec 982 17 4447
spec 24668 1 24669
mp 10198 24670 4447
subst 3608 1 51 24671 7530
spec 24668 5 24669
mp 24662 24673 4447
subst 2351 51 1 24672 24674
intro 24675
intro 24676
gen 24677
gen 24678
mp 24666 24667 24679
= 17 3261
imp 24681 89
imp 1684 24682
imp 24683 89
imp 24684 89
all 24685
imp 4631 1115
all 24687
all 24688
imp 24689 4651
imp 24690 89
imp 24691 89
imp 262 24692
imp 24693 89
imp 24694 89
all 24695
imp 24696 89
imp 24697 89
all 24698
imp 24699 89
imp 1323 10268
imp 24701 89
imp 24702 89
all 24703
imp 24704 89
imp 24700 24705
imp 880 1265
all 24707
all 24708
imp 24709 996
imp 24710 89
imp 24711 89
imp 262 24712
imp 24713 89
imp 24714 89
all 24715
imp 24716 89
imp 24717 89
all 24718
imp 24719 89
imp 1586 24226
imp 24721 89
imp 24722 89
all 24723
imp 24724 89
imp 24720 24725
all 24726
spec 1068 127 4447
spec 24727 17 24728
spec 24706 5 24729
mp 24645 24730 4447
= 17 10266
imp 24732 89
imp 1323 24733
imp 24734 89
imp 24735 89
all 24736
imp 24689 21464
imp 24738 89
imp 24739 89
imp 262 24740
imp 24741 89
imp 24742 89
all 24743
imp 24744 89
imp 24745 89
all 24746
imp 24747 89
imp 19258 1265
all 24749
all 24750
imp 24751 19278
imp 24752 89
imp 24753 89
imp 262 24754
imp 24755 89
imp 24756 89
all 24757
imp 24758 89
imp 24759 89
all 24760
imp 24761 89
imp 2921 24226
imp 24763 89
imp 24764 89
all 24765
imp 24766 89
imp 24762 24767
spec 24255 127 24256
spec 24768 5 24769
mp 24748 24770 4447
= 8123 1
mp 24732 4447 4447
intro 24773
intro 24774
mp 24734 4447 24775
intro 24776
dne 24777
subst 1665 17 10266 24778 5126
= 8123 9246
imp 1295 4527
imp 24781 89
imp 24782 89
imp 262 24783
imp 24784 89
imp 24785 89
all 24786
imp 24787 89
imp 24788 89
all 24789
imp 24790 89
imp 2910 21521
imp 24792 89
imp 24793 89
imp 262 24794
imp 24795 89
imp 24796 89
all 24797
imp 24798 89
imp 24799 89
all 24800
imp 24801 89
imp 2921 2351
imp 24802 24803
imp 12056 12501
imp 24805 89
imp 24806 89
imp 262 24807
imp 24808 89
imp 24809 89
all 24810
imp 24811 89
imp 24812 89
all 24813
imp 24814 89
imp 12067 119
imp 24815 24816
all 24817
spec 24818 5 4447
spec 24804 1 24819
= 127 283
imp 24821 89
imp 24791 24822
mp 24791 4447 4447
intro 24824
intro 24825
mp 24823 4447 24826
intro 24827
dne 24828
mp 24791 24820 24829
mp 1323 4447 4447
intro 24831
intro 24832
mp 24734 4447 24833
intro 24834
dne 24835
mp 1323 24830 24836
subst 24780 5 1 24837 9802
subst 24772 10266 17 24779 24838
mp 24821 4447 4447
intro 24840
intro 24841
mp 24823 4447 24842
intro 24843
dne 24844
subst 10671 283 17 24839 24845
mp 10670 4447 24846
intro 24847
gen 24848
mp 24737 24771 24849
intro 24850
dne 24851
mp 37 4447 24852
intro 24853
gen 24854
mp 24686 24731 24855
intro 24856
dne 24857
intro 24858
intro 24859
gen 24860
gen 24861
intro 24862
gen 24863
mp 24651 24680 24864
gen 24865
mp 1099 24634 24866
intro 24867
imp 24686 89
= 127 10266
imp 24870 89
imp 1323 24871
imp 24872 89
imp 24873 89
all 24874
imp 24875 89
= 142 9246
imp 24877 89
imp 2921 24878
imp 24879 89
imp 24880 89
all 24881
imp 24882 89
spec 24881 1 4447
= 599 1107
imp 24885 89
all 24886
imp 24887 89
imp 24888 89
imp 1106 24889
imp 24890 89
imp 21637 24891
imp 1180 24892
all 24893
all 24894
imp 24895 21661
imp 24896 89
imp 24897 89
imp 21630 24898
imp 24899 89
imp 24900 89
all 24901
imp 24902 89
spec 1321 17 4447
= 1014 21684
imp 24905 89
all 24906
imp 24907 89
+ 21689 1012
= 282 24909
imp 24910 89
all 24911
imp 24912 89
imp 24913 89
imp 24908 24914
imp 24915 89
imp 834 24916
imp 1011 24917
all 24918
all 24919
imp 24920 21607
imp 24921 89
imp 24922 89
imp 21682 24923
imp 24924 89
spec 24901 5 4447
= 1102 21727
imp 24927 89
all 24928
imp 24929 89
+ 21732 1100
= 599 24931
imp 24932 89
all 24933
imp 24934 89
imp 24935 89
imp 24930 24936
imp 24937 89
imp 21725 24938
imp 21712 24939
= 1252 21744
imp 24941 89
all 24942
imp 24943 89
+ 21749 1250
= 606 24945
imp 24946 89
all 24947
imp 24948 89
imp 24949 89
imp 24944 24950
imp 24951 89
imp 615 24952
imp 19258 24953
all 24954
spec 24955 5 4447
spec 24940 1 24956
mp 10212 24957 21773
mp 834 24958 4447
intro 24959
intro 24960
gen 24961
gen 24962
mp 24920 4447 24963
mp 21606 24964 4447
intro 24965
mp 24922 21708 24966
intro 24967
mp 24925 24926 24968
intro 24969
mp 24903 24904 24970
intro 24971
mp 1323 4447 24972
= 939 21792
imp 24974 89
all 24975
imp 24976 89
+ 21797 937
= 127 24978
imp 24979 89
all 24980
imp 24981 89
imp 24982 89
imp 24977 24983
imp 24984 89
spec 21846 10266 21915
mp 21817 24986 4447
= 847 21819
imp 24988 89
all 24989
imp 24990 89
+ 21824 845
= 142 24992
imp 24993 89
all 24994
imp 24995 89
imp 24996 89
imp 24991 24997
imp 24998 89
imp 21932 24999
imp 10781 25000
imp 10212 24917
all 25002
spec 25003 142 4447
spec 25001 1 25004
mp 10777 25005 10802
mp 21606 25006 4447
mp 24985 24987 25007
mp 24870 24973 25008
intro 25009
mp 24873 24884 25010
intro 25011
mp 24883 4447 25012
intro 25013
gen 25014
mp 21608 21615 25015
intro 25016
dne 25017
intro 25018
mp 997 4447 21968
intro 25020
dne 25021
mp 995 25019 25022
intro 25023
mp 883 4447 4447
intro 25025
intro 25026
mp 997 4447 25027
intro 25028
dne 25029
mp 883 25024 25030
intro 25031
mp 998 4447 4447
intro 25033
intro 25034
mp 1000 4447 25035
intro 25036
dne 25037
mp 998 25032 25038
intro 25039
mp 1000 4447 20958
intro 25041
dne 25042
mp 262 25040 25043
intro 25044
mp 1001 25045 4447
mp 24876 4447 25046
intro 25047
gen 25048
mp 1003 4447 25049
intro 25050
dne 25051
mp 24869 4447 25052
intro 25053
gen 25054
mp 1006 4447 25055
intro 25056
dne 25057
intro 25058
gen 25059
gen 25060
gen 25061
mp 1069 24868 25062
intro 25063
mp 969 4447 22085
intro 25065
dne 25066
mp 967 22082 25067
intro 25068
mp 955 4447 4447
intro 25070
intro 25071
mp 969 4447 25072
intro 25073
dne 25074
mp 955 25069 25075
intro 25076
mp 970 4447 4447
intro 25078
intro 25079
mp 972 4447 25080
intro 25081
dne 25082
mp 970 25077 25083
intro 25084
mp 972 4447 20958
intro 25086
dne 25087
mp 262 25085 25088
intro 25089
mp 973 25090 4447
mp 22014 4447 25091
intro 25092
gen 25093
mp 975 4447 25094
intro 25095
dne 25096
mp 22013 4447 25097
intro 25098
gen 25099
mp 978 4447 25100
intro 25101
dne 25102
intro 25103
gen 25104
gen 25105
mp 983 25064 25106
intro 25107
= 14459 17
spec 18036 59 4447
* 282 69
= 25111 1
* 15231 5
= 25113 1
= 25113 64
refl 14458
law 25116
subst 25115 2242 127 4447 25117
subst 25114 341 17 4447 25118
= 1 25113
* 282 70
= 15232 25121
* 15240 1
* 599 59
= 25123 25124
all 25125
spec 86 142 4447
spec 25126 5 25127
spec 25122 1 25128
subst 25120 14458 14459 25129 25117
subst 25112 14458 17 25119 25130
mp 25109 25110 25131
intro 25132
mp 18038 4447 25133
intro 25134
gen 25135
mp 344 4447 25136
intro 25137
dne 25138
mp 18013 4447 25139
intro 25140
gen 25141
mp 344 4447 25142
intro 25143
dne 25144
intro 25145
intro 25146
gen 25147
gen 25148
gen 25149
mp 936 25108 25150
intro 25151
imp 1007 89
all 25153
imp 25154 89
imp 921 25155
all 25156
imp 979 89
all 25158
imp 25159 89
ind 921
spec 25158 51 4447
mp 317 25162 8913
intro 25163
mp 25160 25161 25164
imp 10243 89
all 25166
imp 25167 89
spec 25166 1379 4447
s 8667
+ 25170 1
= 25171 10218
imp 25172 89
all 25173
imp 25174 89
+ 10223 8667
= 17 25176
imp 25177 89
all 25178
imp 25179 89
imp 25180 89
imp 25175 25181
imp 25182 89
imp 25183 89
imp 10215 25184
imp 25185 89
imp 25186 89
imp 262 25187
imp 25188 89
imp 25189 89
all 25190
imp 25191 89
imp 25192 89
all 25193
imp 25194 89
imp 1057 25195
s 8138
+ 25197 1
= 25198 889
imp 25199 89
all 25200
imp 25201 89
+ 894 8138
= 17 25203
imp 25204 89
all 25205
imp 25206 89
imp 25207 89
imp 25202 25208
imp 25209 89
imp 25210 89
imp 10254 25211
imp 25212 89
imp 25213 89
imp 262 25214
imp 25215 89
imp 25216 89
all 25217
imp 25218 89
imp 25219 89
all 25220
imp 25221 89
imp 1129 25222
all 25223
spec 917 17 4447
spec 25224 5 25225
spec 25196 1 25226
mp 875 25227 4447
mp 914 25169 25228
intro 25229
mp 25168 4447 25230
intro 25231
gen 25232
mp 920 4447 25233
intro 25234
dne 25235
intro 25236
gen 25237
mp 25157 25165 25238
gen 25239
mp 923 25152 25240
intro 25241
s 3357
+ 25243 1
= 25244 10218
imp 25245 89
all 25246
imp 25247 89
+ 10223 3357
= 17 25249
imp 25250 89
all 25251
imp 25252 89
imp 25253 89
imp 25248 25254
imp 25255 89
imp 25256 89
imp 10215 25257
imp 25258 89
imp 25259 89
imp 262 25260
imp 25261 89
imp 25262 89
all 25263
imp 25264 89
imp 25265 89
all 25266
imp 25267 89
s 8938
+ 25269 1
= 25270 4637
imp 25271 89
all 25272
imp 25273 89
+ 4642 8938
= 17 25275
imp 25276 89
all 25277
imp 25278 89
imp 25279 89
imp 25274 25280
imp 25281 89
imp 25282 89
imp 24689 25283
imp 25284 89
imp 25285 89
imp 262 25286
imp 25287 89
imp 25288 89
all 25289
imp 25290 89
imp 25291 89
all 25292
imp 25293 89
imp 25282 20158
imp 25295 89
imp 25296 89
all 25297
imp 25298 89
imp 25299 89
all 25300
spec 20178 2459 20204
s 8963
+ 25303 1
= 25304 19264
imp 25305 89
all 25306
imp 25307 89
+ 19269 8963
= 17 25309
imp 25310 89
all 25311
imp 25312 89
imp 25313 89
imp 25308 25314
imp 25315 89
imp 25316 89
imp 24751 25317
imp 25318 89
imp 25319 89
imp 262 25320
imp 25321 89
imp 25322 89
all 25323
imp 25324 89
imp 25325 89
all 25326
imp 25327 89
imp 2957 1527
all 25329
all 25330
s 9097
+ 25332 1
= 25333 2963
imp 25334 89
all 25335
imp 25336 89
+ 2968 9097
= 17 25338
imp 25339 89
all 25340
imp 25341 89
imp 25342 89
imp 25337 25343
imp 25344 89
imp 25345 89
imp 25331 25346
imp 25347 89
imp 25348 89
imp 262 25349
imp 25350 89
imp 25351 89
all 25352
imp 25353 89
imp 25354 89
all 25355
imp 25356 89
= 282 1257
imp 25358 89
all 25359
imp 25360 89
imp 25361 89
imp 1256 25362
imp 25363 89
imp 20276 25364
imp 19258 25365
all 25366
all 25367
= 127 25309
imp 25369 89
all 25370
imp 25371 89
imp 25372 89
imp 25308 25373
imp 25374 89
imp 25375 89
imp 25368 25376
imp 25377 89
imp 25378 89
imp 20269 25379
imp 25380 89
imp 25381 89
all 25382
imp 25383 89
spec 25355 5 4447
spec 25382 1 4447
= 1102 20362
imp 25387 89
all 25388
imp 25389 89
+ 20367 1100
= 599 25391
imp 25392 89
all 25393
imp 25394 89
imp 25395 89
imp 25390 25396
imp 25397 89
spec 20418 9392 20422
mp 20380 25399 20431
= 1252 20388
imp 25401 89
all 25402
imp 25403 89
+ 20393 1250
= 606 25405
imp 25406 89
all 25407
imp 25408 89
imp 25409 89
imp 25404 25410
imp 25411 89
imp 20447 25412
imp 16261 25413
= 1514 20465
imp 25415 89
all 25416
imp 25417 89
+ 20470 1512
= 777 25419
imp 25420 89
all 25421
imp 25422 89
imp 25423 89
imp 25418 25424
imp 25425 89
imp 786 25426
imp 2867 25427
all 25428
spec 25429 5 4447
spec 25414 1 25430
mp 1180 25431 4447
mp 20153 25432 20643
mp 25398 25400 25433
intro 25434
mp 1180 25435 20658
mp 1114 4447 25436
intro 25437
* 17 1249
s 25439
+ 25440 1
= 25441 20666
imp 25442 89
all 25443
imp 25444 89
+ 20671 25439
= 282 25446
imp 25447 89
all 25448
imp 25449 89
imp 25450 89
imp 25445 25451
imp 25452 89
= 1252 20683
imp 25454 89
all 25455
imp 25456 89
+ 20688 1250
= 282 25458
imp 25459 89
all 25460
imp 25461 89
imp 25462 89
imp 25457 25463
imp 25464 89
subst 25465 599 1 20880 4447
subst 25453 606 5 20680 25466
mp 1114 4447 25467
intro 25468
mp 20360 25438 25469
intro 25470
dne 25471
intro 25472
intro 25473
gen 25474
gen 25475
mp 24689 4447 25476
mp 25282 25477 4447
intro 25478
mp 25285 20358 25479
intro 25480
mp 25288 25386 25481
intro 25482
mp 25384 25385 25483
intro 25484
intro 25485
mp 25295 4447 20904
intro 25487
dne 25488
mp 20157 25486 25489
intro 25490
mp 25282 4447 4447
intro 25492
intro 25493
mp 25295 4447 25494
intro 25495
dne 25496
mp 25282 25491 25497
intro 25498
mp 25296 25499 4447
mp 25357 4447 25500
intro 25501
gen 25502
mp 25298 4447 25503
intro 25504
dne 25505
mp 25328 4447 25506
intro 25507
gen 25508
mp 25301 25302 25509
intro 25510
dne 25511
intro 25512
mp 865 4447 20934
intro 25514
dne 25515
mp 766 25513 25516
intro 25517
mp 863 4447 4447
intro 25519
intro 25520
mp 865 4447 25521
intro 25522
dne 25523
mp 863 25518 25524
intro 25525
mp 866 4447 4447
intro 25527
intro 25528
mp 868 4447 25529
intro 25530
dne 25531
mp 866 25526 25532
intro 25533
mp 868 4447 20958
intro 25535
dne 25536
mp 262 25534 25537
intro 25538
mp 869 25539 4447
mp 25294 4447 25540
intro 25541
gen 25542
mp 871 4447 25543
intro 25544
dne 25545
mp 25268 4447 25546
intro 25547
gen 25548
mp 874 4447 25549
intro 25550
dne 25551
intro 25552
gen 25553
gen 25554
gen 25555
mp 918 25242 25556
intro 25557
s 8119
= 7 25559
imp 25560 89
all 25561
imp 25562 89
* 1 25559
+ 25564 5
= 777 25565
imp 25566 89
all 25567
imp 25568 89
imp 25569 89
imp 25563 25570
imp 25571 89
imp 25572 89
all 25573
imp 819 89
all 25575
imp 25576 89
= 1249 274
imp 25578 89
all 25579
imp 25580 89
imp 25581 89
imp 272 25582
imp 25583 89
imp 25584 89
all 25585
imp 25586 89
all 25587
spec 423 599 4447
spec 25588 282 25589
spec 25577 5 25590
= 184 25559
imp 25592 89
all 25593
imp 25594 89
+ 25564 17
= 777 25596
imp 25597 89
all 25598
imp 25599 89
imp 25600 89
imp 25595 25601
imp 25602 89
* 648 777
s 25604
= 7 25605
imp 25606 89
all 25607
imp 25608 89
* 1 25605
+ 25610 5
= 810 25611
imp 25612 89
all 25613
imp 25614 89
imp 25615 89
imp 25609 25616
imp 25617 89
* 648 599
s 25619
= 184 25620
imp 25621 89
all 25622
imp 25623 89
* 1 25620
+ 25625 17
= 606 25626
imp 25627 89
all 25628
imp 25629 89
imp 25630 89
imp 25624 25631
imp 25632 89
= 7 25620
imp 25634 89
all 25635
imp 25636 89
+ 25625 5
= 606 25638
imp 25639 89
all 25640
imp 25641 89
imp 25642 89
imp 25637 25643
imp 25644 89
imp 25645 119
imp 25633 25646
* 650 606
s 25648
= 184 25649
imp 25650 89
all 25651
imp 25652 89
* 1 25649
+ 25654 17
= 777 25655
imp 25656 89
all 25657
imp 25658 89
imp 25659 89
imp 25653 25660
imp 25661 89
= 7 25649
imp 25663 89
all 25664
imp 25665 89
+ 25654 5
= 777 25667
imp 25668 89
all 25669
imp 25670 89
imp 25671 89
imp 25666 25672
imp 25673 89
imp 25674 119
imp 25662 25675
all 25676
* 386 777
s 25678
= 184 25679
imp 25680 89
all 25681
imp 25682 89
* 1 25679
+ 25684 17
= 810 25685
imp 25686 89
all 25687
imp 25688 89
imp 25689 89
imp 25683 25690
imp 25691 89
= 7 25679
imp 25693 89
all 25694
imp 25695 89
+ 25684 5
= 810 25697
imp 25698 89
all 25699
imp 25700 89
imp 25701 89
imp 25696 25702
imp 25703 89
imp 25704 119
imp 25692 25705
all 25706
all 25707
= 1249 549
imp 25709 89
all 25710
imp 25711 89
imp 25712 89
imp 547 25713
imp 25714 89
= 1249 704
imp 25716 89
all 25717
imp 25718 89
imp 25719 89
imp 703 25720
imp 25721 89
imp 25722 119
imp 25715 25723
all 25724
all 25725
all 25726
spec 717 282 4447
spec 25727 142 25728
spec 25708 17 25729
spec 25677 1 25730
spec 25647 5 25731
= 752 142
imp 25733 89
all 25734
imp 25735 89
= 649 282
imp 25737 89
all 25738
imp 25739 89
imp 25618 25645
imp 25740 25741
imp 770 20511
all 25743
spec 25744 17 4447
spec 25742 1 25745
mp 25736 25746 4447
mp 25572 25747 4447
mp 21725 25732 25748
mp 21888 25749 4447
subst 25618 1 5 25750 4447
mp 25603 4447 25751
intro 25752
gen 25753
mp 25574 25591 25754
intro 25755
dne 25756
intro 25757
intro 25758
intro 25759
gen 25760
gen 25761
gen 25762
gen 25763
gen 25764
gen 25765
gen 25766
mp 844 25558 25767
intro 25768
imp 451 371
imp 332 25770
all 25771
+ 282 17
+ 25773 1
= 25774 5
imp 25775 89
all 25776
imp 25777 89
imp 25778 89
imp 25772 25779
imp 25780 89
imp 25781 89
imp 332 25782
imp 25783 89
imp 25784 89
all 25785
+ 599 127
+ 25787 1
= 25788 5
imp 25789 89
all 25790
imp 25791 89
imp 25792 89
imp 374 25793
imp 25794 89
imp 25795 89
imp 332 25796
imp 25797 89
imp 25798 89
all 25799
imp 25800 89
spec 384 128 4447
spec 25801 5 25802
imp 819 281
imp 1011 25804
all 25805
all 25806
imp 25807 89
imp 1081 25808
imp 25809 89
imp 25810 89
all 25811
imp 25812 89
imp 25813 89
all 25814
imp 25815 89
imp 786 737
imp 770 25817
all 25818
all 25819
imp 25820 89
all 25821
imp 22416 371
imp 332 25823
all 25824
imp 819 737
imp 1011 25826
all 25827
all 25828
imp 25829 89
all 25830
imp 25831 89
imp 16427 25832
imp 25825 25833
imp 332 25834
imp 20510 737
imp 598 25836
all 25837
all 25838
imp 25839 89
all 25840
imp 25841 89
imp 22503 25842
imp 374 25843
imp 332 25844
all 25845
= 1511 608
imp 25847 89
all 25848
imp 25849 89
imp 25850 89
imp 605 25851
imp 25852 89
imp 25853 737
imp 598 25854
all 25855
all 25856
imp 25857 89
all 25858
imp 25859 89
imp 9719 25860
imp 374 25861
imp 332 25862
all 25863
all 25864
spec 750 142 4447
spec 25865 127 25866
spec 25846 17 25867
spec 25835 1 25868
mp 332 25869 4447
mp 25772 25870 4447
= 1344 25773
imp 25872 89
all 25873
imp 25874 89
= 1503 25787
imp 25876 89
all 25877
imp 25878 89
imp 25792 16427
imp 25879 25880
imp 123 22503
imp 22467 25882
all 25883
spec 140 142 4447
spec 25884 8387 25885
spec 25881 1 25886
= 8387 8387
spec 25873 5 4447
refl 8387
law 25890
mp 25888 25889 25891
intro 25892
mp 25875 25887 25893
mp 25778 25894 4447
mp 11705 25871 25895
imp 20510 281
imp 1180 25897
all 25898
all 25899
imp 25900 89
imp 3342 25901
imp 25902 89
imp 25903 89
all 25904
imp 25905 89
imp 25906 89
all 25907
imp 25908 89
= 649 20044
imp 25910 89
all 25911
imp 25912 89
* 1 20044
+ 25914 142
= 5 25915
imp 25916 89
all 25917
imp 25918 89
imp 25919 89
imp 25913 25920
imp 25921 89
= 142 20146
imp 25923 89
all 25924
imp 25925 89
imp 25926 89
imp 20144 25927
imp 25928 89
= 127 20146
imp 25930 89
all 25931
imp 25932 89
imp 25933 89
imp 20144 25934
imp 25935 89
imp 25929 25936
imp 1011 25937
all 25938
all 25939
imp 25940 89
imp 25922 25941
imp 25942 89
imp 25943 89
all 25944
imp 22416 503
imp 332 25946
all 25947
imp 16431 584
imp 332 25949
all 25950
* 876 142
s 25952
= 184 25953
imp 25954 89
all 25955
imp 25956 89
* 1 25953
+ 25958 17
= 5 25959
imp 25960 89
all 25961
imp 25962 89
imp 25963 89
imp 25957 25964
imp 25965 89
= 282 608
imp 25967 89
all 25968
imp 25969 89
imp 25970 89
imp 605 25971
imp 25972 89
imp 25973 622
imp 1180 25974
all 25975
all 25976
imp 25977 89
imp 25966 25978
imp 25979 89
imp 25980 89
all 25981
imp 25982 89
imp 367 25983
imp 25951 25984
imp 580 25985
imp 367 455
imp 332 25987
all 25988
= 5 21881
imp 25990 89
all 25991
imp 25992 89
imp 25993 89
imp 21880 25994
imp 25995 89
= 599 779
imp 25997 89
all 25998
imp 25999 89
imp 26000 89
imp 776 26001
imp 26002 89
= 127 779
imp 26004 89
all 26005
imp 26006 89
imp 26007 89
imp 776 26008
imp 26009 89
imp 26003 26010
imp 598 26011
all 26012
all 26013
imp 26014 89
imp 25996 26015
imp 26016 89
imp 26017 89
all 26018
imp 26019 89
imp 451 26020
imp 25989 26021
imp 447 26022
all 26023
spec 638 1 4447
spec 637 5 26025
spec 26024 127 26026
spec 25986 17 26027
mp 328 26028 4447
mp 25948 26029 4447
= 25788 17
imp 26031 89
all 26032
imp 26033 89
= 128 25787
imp 26035 89
all 26036
imp 26037 89
+ 606 142
= 143 26039
imp 26040 89
all 26041
imp 26042 89
+ 26039 1
= 26044 5
imp 26045 89
all 26046
imp 26047 89
imp 26048 722
imp 26043 26049
spec 11708 25773 11709
spec 26050 5 26051
= 8986 25773
spec 26036 282 4447
spec 8298 282 8299
mp 26053 26054 26055
intro 26056
mp 26038 26052 26057
mp 26034 26058 4447
mp 132 26030 26059
imp 20533 281
imp 1292 26061
all 26062
all 26063
imp 26064 89
imp 9209 26065
imp 26066 89
imp 26067 89
all 26068
imp 26069 89
imp 26070 89
all 26071
imp 26072 89
spec 26071 1 4447
imp 819 25936
imp 1011 26075
all 26076
all 26077
imp 26078 89
imp 25922 26079
imp 26080 89
spec 25904 17 4447
mp 25922 4447 4447
= 282 20440
imp 26084 89
all 26085
imp 26086 89
imp 26087 89
imp 20438 26088
imp 26089 89
= 142 20440
imp 26091 89
all 26092
imp 26093 89
imp 26094 89
imp 20438 26095
imp 26096 89
imp 26090 26097
imp 6997 26098
= 282 779
imp 26100 89
all 26101
imp 26102 89
imp 26103 89
imp 776 26104
imp 26105 89
imp 26003 26106
imp 1292 26107
all 26108
spec 26109 5 4447
spec 26099 1 26110
mp 1011 26111 4447
* 386 810
s 26113
= 7 26114
imp 26115 89
all 26116
imp 26117 89
* 1 26114
+ 26119 5
= 1249 26120
imp 26121 89
all 26122
imp 26123 89
imp 26124 89
imp 26118 26125
imp 26126 89
imp 26127 26090
imp 6997 26128
imp 20533 26003
imp 1292 26130
all 26131
spec 26132 5 4447
spec 26129 1 26133
mp 1011 26134 4447
mp 819 26135 4447
mp 25929 26112 26136
intro 26137
intro 26138
gen 26139
gen 26140
mp 26078 26083 26141
intro 26142
mp 26081 26082 26143
intro 26144
mp 25906 26074 26145
intro 26146
intro 26147
mp 25940 4447 4447
intro 26149
intro 26150
mp 25942 4447 26151
intro 26152
dne 26153
mp 25940 26148 26154
intro 26155
intro 26083
intro 26157
mp 25942 4447 26158
intro 26159
dne 26160
mp 25922 26156 26161
intro 26162
mp 25943 26163 4447
mp 26073 4447 26164
intro 26165
gen 26166
mp 25945 26060 26167
intro 26168
dne 26169
mp 25909 4447 26170
intro 26171
gen 26172
mp 25822 25896 26173
intro 26174
dne 26175
intro 26176
mp 25778 4447 4447
intro 26178
intro 26179
mp 25780 4447 26180
intro 26181
dne 26182
mp 25778 26177 26183
intro 26184
mp 25772 4447 4447
intro 26186
intro 26187
mp 25780 4447 26188
intro 26189
dne 26190
mp 25772 26185 26191
intro 26192
mp 25781 4447 4447
intro 26194
intro 26195
mp 25783 4447 26196
intro 26197
dne 26198
mp 25781 26193 26199
intro 26200
mp 332 4447 4447
intro 26202
intro 26203
mp 25783 4447 26204
intro 26205
dne 26206
mp 332 26201 26207
intro 26208
mp 25784 26209 4447
mp 25816 4447 26210
intro 26211
gen 26212
mp 25786 25803 26213
intro 26214
dne 26215
gen 26216
gen 26217
gen 26218
gen 26219
mp 803 25769 26220
intro 26221
imp 786 25936
imp 2393 26223
all 26224
all 26225
imp 26226 89
all 26227
imp 26228 89
imp 367 26229
all 26230
spec 26230 5 4447
mp 15443 26232 15468
intro 26233
= 184 648
imp 26235 89
all 26236
imp 26237 89
imp 26238 26223
all 26239
all 26240
imp 26241 89
all 26242
imp 26243 89
imp 510 26244
imp 26230 26245
all 26246
imp 266 738
all 26248
all 26249
imp 26250 89
all 26251
imp 26252 89
imp 21148 26253
ind 26230
= 0 274
imp 26256 89
all 26257
imp 26258 89
imp 26259 89
imp 272 26260
imp 26261 89
imp 20153 26262
imp 266 26263
all 26264
all 26265
spec 26251 0 4447
mp 26266 26267 21174
intro 26268
intro 26269
mp 26254 26255 26270
mp 367 4447 4447
= 184 650
imp 26273 89
all 26274
imp 26275 89
imp 819 622
imp 26276 26277
all 26278
all 26279
imp 26280 89
all 26281
imp 26282 89
imp 20447 89
all 26284
imp 786 89
all 26286
imp 26287 89
= 810 274
imp 26289 89
all 26290
imp 26291 89
imp 26292 89
imp 272 26293
imp 26294 89
imp 26295 89
all 26296
imp 26297 89
all 26298
spec 423 282 4447
spec 26299 142 26300
spec 26288 5 26301
imp 20510 26010
imp 880 26303
all 26304
all 26305
imp 26306 89
all 26307
imp 26308 89
* 648 282
s 26310
= 184 26311
imp 26312 89
all 26313
imp 26314 89
* 1 26311
+ 26316 17
= 5 26317
imp 26318 89
all 26319
imp 26320 89
imp 26321 89
imp 26315 26322
imp 26323 89
imp 26106 26010
imp 770 26325
all 26326
all 26327
imp 26328 89
imp 26324 26329
imp 26330 89
imp 26331 89
all 26332
imp 22416 2444
imp 332 26334
all 26335
* 650 599
s 26337
= 184 26338
imp 26339 89
all 26340
imp 26341 89
* 1 26338
+ 26343 17
= 5 26344
imp 26345 89
all 26346
imp 26347 89
imp 26348 89
imp 26342 26349
imp 26350 89
= 599 812
imp 26352 89
all 26353
imp 26354 89
imp 26355 89
imp 809 26356
imp 26357 89
= 127 812
imp 26359 89
all 26360
imp 26361 89
imp 26362 89
imp 809 26363
imp 26364 89
imp 26358 26365
imp 1011 26366
all 26367
all 26368
imp 26369 89
imp 26351 26370
imp 26371 89
imp 26372 89
all 26373
imp 26374 89
imp 22416 26375
imp 26336 26376
imp 6624 26377
imp 367 2826
imp 332 26379
all 26380
= 5 25596
imp 26382 89
all 26383
imp 26384 89
imp 26385 89
imp 25595 26386
imp 26387 89
= 606 20503
imp 26389 89
all 26390
imp 26391 89
imp 26392 89
imp 20501 26393
imp 26394 89
= 127 20503
imp 26396 89
all 26397
imp 26398 89
imp 26399 89
imp 20501 26400
imp 26401 89
imp 26395 26402
imp 598 26403
all 26404
all 26405
imp 26406 89
imp 26388 26407
imp 26408 89
imp 26409 89
all 26410
imp 26411 89
imp 16431 26412
imp 26381 26413
imp 9744 26414
all 26415
= 777 608
imp 26417 89
all 26418
imp 26419 89
imp 26420 89
imp 605 26421
imp 26422 89
imp 26423 622
imp 598 26424
all 26425
all 26426
imp 26427 89
imp 594 26428
imp 26429 89
imp 26430 89
all 26431
imp 26432 89
imp 367 26433
imp 587 26434
imp 580 26435
all 26436
all 26437
spec 638 5 4447
spec 26438 127 26439
spec 26416 17 26440
spec 26378 1 26441
mp 447 26442 4447
= 8 606
imp 26444 89
all 26445
imp 26446 89
imp 26447 2444
imp 332 26448
spec 26449 1 4447
mp 332 26450 4447
= 143 599
imp 26452 89
all 26453
imp 26454 89
imp 11705 123
imp 15548 26456
spec 140 1 4447
spec 139 127 26458
spec 26457 282 26459
mp 451 26460 4447
mp 26455 26461 4447
mp 16431 26451 26462
intro 26463
intro 26464
gen 26465
mp 458 26443 26466
= 2556 142
imp 26468 89
all 26469
imp 26470 89
imp 9719 123
imp 20650 26472
spec 139 599 26458
spec 26473 127 26474
* 648 606
s 26476
= 7 26477
imp 26478 89
all 26479
imp 26480 89
* 1 26477
+ 26482 5
= 777 26483
imp 26484 89
all 26485
imp 26486 89
imp 26487 89
imp 26481 26488
imp 26489 89
= 8 777
imp 26491 89
all 26492
imp 26493 89
imp 26490 26494
= 8 810
imp 26496 89
all 26497
imp 26498 89
imp 819 26499
all 26500
= 8 1249
imp 26502 89
all 26503
imp 26504 89
imp 25584 26505
all 26506
all 26507
spec 643 599 4447
spec 26508 282 26509
spec 26501 17 26510
spec 26495 1 26511
mp 20447 26512 4447
mp 26447 26475 26513
mp 26471 26514 4447
mp 451 26467 26515
imp 20533 26365
imp 10212 26517
all 26518
all 26519
imp 26520 89
all 26521
imp 26522 89
spec 26521 1 4447
= 5 282
imp 26525 89
= 752 606
imp 26527 89
all 26528
imp 26529 89
= 599 25697
imp 26531 89
all 26532
imp 26533 89
imp 26534 89
imp 25696 26535
imp 26536 89
= 142 25697
imp 26538 89
all 26539
imp 26540 89
imp 26541 89
imp 25696 26542
imp 26543 89
imp 26537 26544
imp 26530 26545
= 282 20503
imp 26547 89
all 26548
imp 26549 89
imp 26550 89
imp 20501 26551
imp 26552 89
imp 26395 26553
imp 1180 26554
all 26555
spec 26556 5 4447
spec 26546 1 26557
mp 770 26558 4447
* 386 1249
s 26560
= 7 26561
imp 26562 89
all 26563
imp 26564 89
* 1 26561
+ 26566 5
= 1511 26567
imp 26568 89
all 26569
imp 26570 89
imp 26571 89
imp 26565 26572
imp 26573 89
imp 26574 26537
imp 26530 26575
imp 20557 26395
imp 1180 26577
all 26578
spec 26579 5 4447
spec 26576 1 26580
mp 770 26581 4447
mp 20510 26582 4447
mp 26106 26559 26583
intro 26584
spec 20652 282 20653
spec 19679 282 19680
mp 880 26587 4447
mp 15553 26586 26588
mp 26526 26589 4447
mp 770 26585 26590
mp 26010 4447 26591
intro 26592
* 6 777
s 26594
= 184 26595
imp 26596 89
all 26597
imp 26598 89
* 1 26595
+ 26600 17
= 142 26601
imp 26602 89
all 26603
imp 26604 89
imp 26605 89
imp 26599 26606
imp 26607 89
subst 2003 5 282 4447 7360
* 876 810
s 26610
= 7 26611
imp 26612 89
all 26613
imp 26614 89
* 1 26611
+ 26616 5
= 1249 26617
imp 26618 89
all 26619
imp 26620 89
imp 26621 89
imp 26615 26622
imp 26623 89
* 1296 777
s 26625
= 7 26626
imp 26627 89
all 26628
imp 26629 89
* 1 26626
+ 26631 5
= 142 26632
imp 26633 89
all 26634
imp 26635 89
imp 26636 89
imp 26630 26637
imp 26638 89
= 649 26611
imp 26640 89
all 26641
imp 26642 89
+ 26616 142
= 1249 26644
imp 26645 89
all 26646
imp 26647 89
imp 26648 89
imp 26643 26649
imp 26650 89
* 1296 1249
s 26652
= 3330 26653
imp 26654 89
all 26655
imp 26656 89
* 1 26653
+ 26658 282
= 1511 26659
imp 26660 89
all 26661
imp 26662 89
imp 26663 89
imp 26657 26664
imp 26665 89
= 7 26653
imp 26667 89
all 26668
imp 26669 89
+ 26658 5
= 1511 26671
imp 26672 89
all 26673
imp 26674 89
imp 26675 89
imp 26670 26676
imp 26677 89
imp 26678 10671
imp 26666 26679
* 2871 1511
s 26681
= 184 26682
imp 26683 89
all 26684
imp 26685 89
* 1 26682
+ 26687 17
= 2563 26688
imp 26689 89
all 26690
imp 26691 89
imp 26692 89
imp 26686 26693
imp 26694 89
= 7 26682
imp 26696 89
all 26697
imp 26698 89
+ 26687 5
= 2563 26700
imp 26701 89
all 26702
imp 26703 89
imp 26704 89
imp 26699 26705
imp 26706 89
imp 26707 119
imp 26695 26708
all 26709
* 386 2563
s 26711
= 184 26712
imp 26713 89
all 26714
imp 26715 89
* 1 26712
+ 26717 17
= 3713 26718
imp 26719 89
all 26720
imp 26721 89
imp 26722 89
imp 26716 26723
imp 26724 89
= 7 26712
imp 26726 89
all 26727
imp 26728 89
+ 26717 5
= 3713 26730
imp 26731 89
all 26732
imp 26733 89
imp 26734 89
imp 26729 26735
imp 26736 89
imp 26737 119
imp 26725 26738
all 26739
all 26740
= 3921 549
imp 26742 89
all 26743
imp 26744 89
imp 26745 89
imp 547 26746
imp 26747 89
= 3921 704
imp 26749 89
all 26750
imp 26751 89
imp 26752 89
imp 703 26753
imp 26754 89
imp 26755 119
imp 26748 26756
all 26757
all 26758
all 26759
spec 717 810 4447
spec 26760 777 26761
spec 26741 282 26762
spec 26710 127 26763
spec 26680 1 26764
mp 26651 26765 4447
mp 26624 26766 4447
subst 26639 127 1 26767 4447
intro 26768
* 6 1249
s 26770
= 184 26771
imp 26772 89
all 26773
imp 26774 89
* 1 26771
+ 26776 17
= 1511 26777
imp 26778 89
all 26779
imp 26780 89
imp 26781 89
imp 26775 26782
imp 26783 89
refl 282
law 26785
subst 2827 282 5 26609 26786
subst 26784 5 282 26787 4447
mp 26624 26769 26788
subst 26608 282 5 26609 26789
mp 26010 4447 26790
intro 26791
mp 26526 26593 26792
intro 26793
dne 26794
intro 26795
intro 26796
gen 26797
gen 26798
mp 26306 26524 26799
intro 26800
intro 26801
mp 26328 4447 4447
intro 26803
intro 26804
mp 26330 4447 26805
intro 26806
dne 26807
mp 26328 26802 26808
intro 26809
mp 26324 4447 4447
intro 26811
intro 26812
mp 26330 4447 26813
intro 26814
dne 26815
mp 26324 26810 26816
intro 26817
mp 26331 26818 4447
mp 26523 4447 26819
intro 26820
gen 26821
mp 26333 26516 26822
intro 26823
dne 26824
mp 26309 4447 26825
intro 26826
gen 26827
mp 26285 26302 26828
intro 26829
dne 26830
mp 26283 4447 26831
intro 26832
gen 26833
mp 26228 26272 26834
intro 26835
dne 26836
intro 26837
= 25 183
imp 26839 89
all 26840
imp 26841 89
imp 201 123
imp 26842 26843
spec 139 208 26458
spec 26844 17 26845
spec 117 1 4447
mp 117 26846 26847
mp 510 26848 4447
mp 367 26838 26849
intro 26850
intro 26851
gen 26852
mp 26247 26271 26853
mp 26231 26234 26854
intro 26855
intro 26856
intro 26857
gen 26858
gen 26859
gen 26860
gen 26861
mp 751 26222 26862
intro 26863
+ 557 5
= 26865 282
imp 26866 89
all 26867
imp 26868 89
imp 26869 89
imp 703 26870
imp 26871 89
+ 557 17
= 26873 282
imp 26874 89
all 26875
imp 26876 89
imp 26877 89
imp 547 26878
imp 26879 89
= 752 26311
imp 26881 89
all 26882
imp 26883 89
* 26311 1
+ 26885 127
= 26886 599
imp 26887 89
all 26888
imp 26889 89
imp 26890 89
imp 26884 26891
imp 26892 89
= 7 26311
imp 26894 89
all 26895
imp 26896 89
+ 26885 5
= 26898 599
imp 26899 89
all 26900
imp 26901 89
imp 26902 89
imp 26897 26903
imp 26904 89
imp 26905 2351
imp 26893 26906
* 26338 1
+ 26908 17
= 26909 606
imp 26910 89
all 26911
imp 26912 89
imp 26913 89
imp 26342 26914
imp 26915 89
= 7 26338
imp 26917 89
all 26918
imp 26919 89
+ 26908 5
= 26921 606
imp 26922 89
all 26923
imp 26924 89
imp 26925 89
imp 26920 26926
imp 26927 89
imp 26928 119
imp 26916 26929
all 26930
= 674 777
imp 26932 89
all 26933
imp 26934 89
imp 26935 89
imp 673 26936
imp 26937 89
= 392 777
imp 26939 89
all 26940
imp 26941 89
imp 26942 89
imp 390 26943
imp 26944 89
imp 26945 119
imp 26938 26946
all 26947
all 26948
spec 693 142 4447
spec 26949 267 26950
spec 26931 5 26951
spec 26907 1 26952
+ 26316 5
= 599 26954
imp 26955 89
all 26956
imp 26957 89
imp 26958 89
imp 26897 26959
imp 26960 89
imp 26961 26905
* 601 1
+ 26963 5
= 26964 606
imp 26965 89
all 26966
imp 26967 89
imp 26968 89
imp 605 26969
imp 26970 89
imp 615 26971
all 26972
= 777 274
imp 26974 89
all 26975
imp 26976 89
imp 26977 89
imp 272 26978
imp 26979 89
= 406 777
imp 26981 89
all 26982
imp 26983 89
imp 26984 89
imp 272 26985
imp 26986 89
imp 26980 26987
all 26988
all 26989
spec 698 142 4447
spec 26990 127 26991
spec 26973 17 26992
spec 26962 5 26993
mp 556 26994 4447
mp 26880 26953 26995
spec 26962 1 26993
mp 711 26997 4447
mp 26872 26996 26998
intro 26999
intro 27000
gen 27001
gen 27002
gen 27003
gen 27004
gen 27005
mp 718 26864 27006
intro 27007
mp 272 4447 4447
intro 27009
intro 27010
mp 280 4447 27011
intro 27012
dne 27013
mp 272 4447 27014
mp 278 4447 4447
intro 27016
intro 27017
mp 280 4447 27018
intro 27019
dne 27020
spec 26875 1 4447
* 515 5
+ 27023 17
= 27024 1
subst 2899 142 274 4447 16557
= 27024 42
= 557 548
spec 66 268 4447
spec 27028 1 27029
refl 406
law 27031
subst 27027 405 273 27030 27032
subst 27025 274 142 27026 27033
mp 407 27022 27034
intro 27035
mp 26877 4447 27036
intro 27037
gen 27038
mp 277 27021 27039
intro 27040
dne 27041
mp 410 27015 27042
intro 27043
intro 27044
gen 27045
gen 27046
gen 27047
gen 27048
mp 699 27008 27049
intro 27050
imp 660 89
all 27052
+ 655 17
= 656 27054
= 7603 3397
imp 27056 22339
spec 16549 17 16550
spec 27057 655 27058
+ 21499 142
= 27060 1
+ 21487 127
+ 21499 127
= 27062 27063
imp 367 2351
imp 136 27065
spec 229 5 4447
spec 27066 1 27067
= 752 650
imp 27069 89
all 27070
imp 27071 89
= 649 876
imp 27073 89
all 27074
imp 27075 89
+ 1031 127
= 27077 599
+ 21487 142
= 27079 599
imp 27080 219
imp 27078 27081
imp 27076 27082
= 3330 1296
imp 27084 89
all 27085
imp 27086 89
+ 1184 142
= 27088 606
* 876 1
+ 27090 282
= 27091 606
imp 27092 219
imp 27089 27093
imp 27087 27094
all 27095
= 4453 2871
imp 27097 89
all 27098
imp 27099 89
+ 1297 282
= 27101 777
* 1296 1
+ 27103 17
= 27104 777
imp 27105 219
imp 27102 27106
imp 27100 27107
all 27108
all 27109
= 649 3479
imp 27111 89
all 27112
imp 27113 89
+ 2872 127
= 27115 810
* 2871 1
+ 27117 17
= 27118 810
imp 27119 219
imp 27116 27120
imp 27114 27121
all 27122
all 27123
all 27124
all 16480
spec 668 282 4447
spec 27126 142 27127
spec 27125 17 27128
spec 27110 127 27129
spec 27096 1 27130
spec 27083 5 27131
mp 27072 27132 4447
mp 660 27133 4447
mp 657 27134 4447
mp 123 27068 27135
= 3330 876
imp 27137 89
all 27138
imp 27139 89
= 27060 599
= 27062 599
imp 27142 367
imp 27141 27143
imp 27140 27144
= 4453 1296
imp 27146 89
all 27147
imp 27148 89
+ 1184 282
= 27150 606
+ 27090 142
= 27152 606
imp 27153 219
imp 27151 27154
imp 27149 27155
all 27156
= 8536 2871
imp 27158 89
all 27159
imp 27160 89
+ 1297 599
= 27162 777
imp 27163 27106
imp 27161 27164
all 27165
all 27166
spec 27125 127 27128
spec 27167 17 27168
spec 27157 5 27169
spec 27145 1 27170
mp 654 27171 4447
mp 657 27172 4447
mp 660 27173 4447
mp 219 27136 27174
subst 2003 5 1 27175 7360
subst 3608 1 5 27176 7530
refl 27054
law 27178
subst 27064 5 1 27177 27179
= 1 27077
refl 659
law 27182
subst 27181 659 282 4447 27183
subst 6809 659 27054 27180 27184
subst 27061 282 27054 27185 4447
mp 27055 27059 27186
mp 10670 4447 27187
intro 27188
gen 27189
mp 27053 4447 27190
intro 27191
dne 27192
mp 37 4447 27193
intro 27194
gen 27195
mp 677 4447 27196
intro 27197
dne 27198
intro 27199
mp 685 4447 4447
intro 27201
intro 27202
mp 687 4447 27203
intro 27204
dne 27205
mp 685 27200 27206
intro 27207
mp 390 4447 4447
intro 27209
intro 27210
mp 687 4447 27211
intro 27212
dne 27213
mp 390 27208 27214
intro 27215
mp 688 27216 4447
intro 27217
mp 678 4447 4447
intro 27219
intro 27220
mp 680 4447 27221
intro 27222
dne 27223
mp 678 27218 27224
intro 27225
intro 18577
intro 27227
mp 680 4447 27228
intro 27229
dne 27230
mp 673 27226 27231
intro 27232
mp 681 27233 4447
intro 27234
intro 27235
gen 27236
gen 27237
gen 27238
gen 27239
mp 694 27051 27240
intro 27241
s 27060
+ 27243 1
= 27244 27060
imp 27245 89
all 27246
imp 27247 89
spec 196 656 4447
+ 27077 1
= 27250 27060
imp 27251 89
all 27252
imp 27253 89
= 27244 27077
imp 27255 89
all 27256
imp 27257 89
+ 21918 282
s 27259
+ 27260 1
+ 19989 142
= 27261 27262
imp 27263 89
all 27264
imp 27265 89
+ 27262 1
= 27267 5
imp 27268 89
all 27269
imp 27270 89
= 27261 5
imp 27272 89
all 27273
imp 27274 89
imp 27271 27275
imp 27266 27276
* 1296 142
+ 27278 599
s 27279
+ 27280 1
= 27281 17
imp 27282 89
all 27283
imp 27284 89
= 27281 5
imp 27286 89
all 27287
imp 27288 89
imp 123 27289
imp 27285 27290
all 27291
s 656
spec 140 27293 4447
spec 27292 659 27294
spec 27277 656 27295
+ 21499 650
+ 27297 1
= 27298 27077
imp 27299 89
all 27300
imp 27301 89
= 27244 27297
imp 27303 89
all 27304
imp 27305 89
+ 21918 876
= 27261 27307
imp 27308 89
all 27309
imp 27310 89
+ 27307 1
= 27312 5
imp 27313 89
all 27314
imp 27315 89
imp 27316 27275
imp 27311 27317
+ 655 648
spec 27292 27319 27294
spec 27318 659 27320
+ 21499 648
+ 27322 1
= 27323 27297
imp 27324 89
all 27325
imp 27326 89
= 27244 27322
imp 27328 89
all 27329
imp 27330 89
+ 21918 650
= 27261 27332
imp 27333 89
all 27334
imp 27335 89
+ 27332 1
= 27337 5
imp 27338 89
all 27339
imp 27340 89
imp 27341 27275
imp 27336 27342
+ 655 386
spec 27292 27344 27294
spec 27343 27319 27345
= 27293 27344
= 27243 1
imp 27348 27275
spec 125 27293 4447
spec 27349 27344 27350
= 1 27322
addS 655 127
law 27353
refl 27344
law 27355
subst 27352 27344 27293 27354 27356
mp 27347 27351 27357
mp 27331 27346 27358
+ 21499 1
= 27360 21499
imp 27361 89
all 27362
imp 27363 89
+ 21918 1
= 27365 21918
imp 27366 89
all 27367
imp 27368 89
+ 21918 5
= 27337 27370
imp 27371 89
all 27372
imp 27373 89
imp 16613 27374
imp 27369 27375
+ 27278 1
= 27377 27278
imp 27378 89
all 27379
imp 27380 89
+ 27278 17
+ 27382 1
+ 27278 5
= 27383 27384
imp 27385 89
all 27386
imp 27387 89
imp 123 27388
imp 27381 27389
all 27390
+ 20819 1
= 27392 127
imp 27393 89
all 27394
imp 27395 89
+ 20819 17
+ 27397 1
= 27398 150
imp 27399 89
all 27400
imp 27401 89
imp 123 27402
imp 27396 27403
all 27404
all 27405
spec 159 655 4447
spec 27406 655 27407
spec 27391 386 27408
spec 27376 648 27409
spec 107 655 4447
mp 27364 27410 27411
mp 654 27412 4447
mp 27327 27359 27413
mp 27306 27321 27414
+ 1031 1
= 27416 27077
imp 27417 89
all 27418
imp 27419 89
= 27298 1031
imp 27421 89
all 27422
imp 27423 89
= 27312 19989
imp 27425 89
all 27426
imp 27427 89
= 19990 5
imp 27429 89
all 27430
imp 27431 89
imp 27432 27316
imp 27428 27433
+ 27278 1296
+ 27435 1
= 27436 17
imp 27437 89
all 27438
imp 27439 89
= 27436 5
imp 27441 89
all 27442
imp 27443 89
imp 123 27444
imp 27440 27445
all 27446
spec 140 27319 4447
spec 27447 658 27448
spec 27434 659 27449
* 650 183
+ 27451 1
= 27452 1031
imp 27453 89
all 27454
imp 27455 89
= 27298 27451
imp 27457 89
all 27458
imp 27459 89
* 876 386
= 27312 27461
imp 27462 89
all 27463
imp 27464 89
+ 27461 1
= 27466 5
imp 27467 89
all 27468
imp 27469 89
imp 27470 27316
imp 27465 27471
* 648 6
spec 27447 27473 27448
spec 27472 658 27474
= 27319 27473
= 27297 1
imp 27477 27316
spec 125 27319 4447
spec 27478 27473 27479
= 1 27451
mulS 648 5
law 27482
refl 27473
law 27484
subst 27481 27473 27319 27483 27485
mp 27476 27480 27486
mp 27460 27475 27487
= 27466 1184
imp 27489 89
all 27490
imp 27491 89
imp 11616 27492
imp 10781 27493
= 8536 1296
imp 27495 89
all 27496
imp 27497 89
= 20002 1297
imp 27499 89
all 27500
imp 27501 89
imp 123 27502
imp 27498 27503
all 27504
= 8587 127
imp 27506 89
all 27507
imp 27508 89
* 2871 17
+ 27510 1
= 27511 163
imp 27512 89
all 27513
imp 27514 89
imp 123 27515
imp 27509 27516
all 27517
all 27518
spec 172 648 4447
spec 27519 648 27520
spec 27505 6 27521
spec 27494 1 27522
mp 10777 27523 10802
mp 201 27524 4447
mp 27456 27488 27525
mp 27424 27450 27526
= 659 659
spec 27418 17 4447
mp 27528 27529 27183
intro 27530
mp 27420 27527 27531
mp 27302 27415 27532
mp 27258 27296 27533
= 659 656
= 27077 1
imp 27536 27271
spec 125 659 4447
spec 27537 656 27538
= 1 27060
refl 656
law 27541
subst 27540 656 282 4447 27542
subst 27536 282 656 27543 4447
mp 27535 27539 27544
mp 27254 27534 27545
mp 27248 27249 27546
intro 27547
imp 219 89
spec 646 1 4447
spec 645 5 27550
mp 27549 27551 4447
mp 201 27548 27552
intro 27553
dne 27554
intro 27555
intro 27556
intro 27557
gen 27558
gen 27559
gen 27560
gen 27561
gen 27562
gen 27563
mp 669 27242 27564
intro 27565
imp 3608 89
spec 225 1 4447
spec 224 5 27568
mp 219 27569 18286
imp 2351 136
spec 125 5 4447
spec 27571 1 27572
subst 3608 1 5 4447 7530
mp 119 27573 27574
mp 123 4447 27575
intro 27576
mp 27567 27570 27577
intro 27578
gen 27579
gen 27580
mp 647 27566 27581
intro 27582
+ 5 273
= 27584 142
spec 15546 273 4447
* 5 515
+ 17 27587
= 27588 1
spec 5922 273 5923
subst 27589 274 142 27026 27590
mp 27585 27586 27591
intro 27592
mp 15548 4447 27593
intro 27594
gen 27595
mp 277 27021 27596
intro 27597
dne 27598
intro 27599
gen 27600
gen 27601
gen 27602
gen 27603
mp 644 27583 27604
intro 27605
s 16504
* 27607 1
* 26311 17
s 27609
= 27608 27610
imp 27611 89
all 27612
imp 27613 89
imp 2304 27614
all 27615
imp 27616 89
all 27617
imp 219 455
imp 332 27619
all 27620
* 6 599
s 27622
* 27623 1
* 20434 17
s 27625
= 27624 27626
imp 27627 89
all 27628
imp 27629 89
imp 510 27630
all 27631
imp 27632 89
all 27633
imp 27634 89
imp 27621 27635
imp 447 27636
spec 529 17 4447
spec 27637 5 27638
mp 580 27639 4447
mp 587 27640 4447
+ 26316 127
= 5 27642
imp 27643 89
all 27644
imp 27645 89
imp 27646 89
imp 26884 27647
imp 27648 89
imp 786 26010
imp 770 27650
all 27651
all 27652
imp 27653 89
imp 27649 27654
imp 27655 89
imp 27656 89
all 27657
imp 27658 89
s 27023
* 514 282
+ 27661 17
* 27660 27662
+ 282 27663
= 27664 549
imp 27665 89
all 27666
imp 27667 89
imp 27668 89
imp 547 27669
imp 27670 89
* 26338 127
s 27672
* 26337 606
+ 27674 142
* 27673 27675
+ 606 27676
= 27677 608
imp 27678 89
all 27679
imp 27680 89
imp 27681 89
imp 605 27682
imp 27683 89
imp 615 27684
imp 598 27685
all 27686
all 27687
imp 27688 89
imp 27671 27689
imp 27690 89
s 405
* 267 142
+ 27693 5
* 27692 27694
+ 142 27695
spec 27657 27696 4447
= 25 514
imp 27698 89
all 27699
imp 27700 89
imp 136 19678
spec 190 5 4447
spec 27702 267 27703
= 143 514
imp 27705 89
all 27706
imp 27707 89
imp 11705 136
imp 16419 27709
imp 123 722
imp 1329 27711
all 27712
spec 140 5 4447
spec 27713 127 27714
spec 27710 267 27715
mp 15462 27716 4447
+ 20323 1
= 27718 514
imp 27719 89
all 27720
imp 27721 89
= 143 20323
imp 27723 89
all 27724
imp 27725 89
* 51 282
= 1344 27727
imp 27728 89
all 27729
imp 27730 89
+ 27727 1
= 27732 5
imp 27733 89
all 27734
imp 27735 89
imp 27736 11705
imp 27731 27737
imp 123 16427
imp 22449 27739
all 27740
spec 140 127 4447
spec 27741 19170 27742
spec 27738 267 27743
= 127 19170
spec 18157 19170 18158
= 1 20323
spec 56 127 4447
refl 19170
law 27749
subst 27747 19170 127 27748 27750
mp 27745 27746 27751
mp 27726 27744 27752
= 143 142
imp 27754 89
all 27755
imp 27756 89
= 27732 655
imp 27758 89
all 27759
imp 27760 89
imp 11705 27761
imp 12770 27762
+ 12004 1
= 27764 1031
imp 27765 89
all 27766
imp 27767 89
imp 123 27768
imp 10863 27769
all 27770
= 27764 163
imp 27772 89
all 27773
imp 27774 89
imp 123 27775
imp 580 27776
all 27777
all 27778
spec 172 51 4447
spec 27779 183 27780
spec 27771 127 27781
spec 27763 127 27782
mp 12766 27783 12779
spec 107 127 4447
mp 27757 27784 27785
mp 27722 27753 27786
mp 27708 27717 27787
mp 27701 27704 27788
mp 547 4447 27789
* 1 27694
+ 27791 142
* 27792 268
+ 27793 5
= 27696 27794
spec 27666 27792 4447
s 557
* 27797 27662
+ 282 27798
* 1 27662
+ 27800 282
* 27801 515
+ 27802 17
= 27799 27803
s 26885
* 26310 599
+ 27806 5
* 27805 27807
+ 599 27808
* 1 27807
+ 27810 599
* 27811 26311
+ 27812 5
= 27809 27813
all 27814
s 26908
* 26337 17
+ 27817 5
* 27816 27818
+ 17 27819
* 1 27818
+ 27821 17
* 27822 26338
+ 27823 5
= 27820 27824
all 27825
all 27826
spec 542 267 4447
spec 27827 142 27828
spec 27815 5 27829
spec 27804 1 27830
mp 27795 27796 27831
intro 27832
mp 27668 27790 27833
intro 27834
mp 27671 4447 27835
= 26963 27676
imp 27837 89
all 27838
imp 27839 89
* 25559 1
= 27841 5
imp 27842 89
all 27843
imp 27844 89
+ 777 5
= 27846 25596
imp 27847 89
all 27848
imp 27849 89
imp 27850 89
imp 25595 27851
imp 27852 89
imp 27845 27853
imp 25603 27854
+ 27806 127
* 27610 27856
= 184 25605
imp 27858 89
all 27859
imp 27860 89
+ 25610 17
= 810 27862
imp 27863 89
all 27864
imp 27865 89
imp 27866 89
imp 27861 27867
imp 27868 89
* 25605 1
= 27870 5
imp 27871 89
all 27872
imp 27873 89
+ 810 5
= 27875 27862
imp 27876 89
all 27877
imp 27878 89
imp 27879 89
imp 27861 27880
imp 27881 89
imp 27874 27882
imp 27869 27883
all 27884
= 184 26114
imp 27886 89
all 27887
imp 27888 89
+ 26119 17
= 1249 27890
imp 27891 89
all 27892
imp 27893 89
imp 27894 89
imp 27889 27895
imp 27896 89
* 26114 1
= 27898 5
imp 27899 89
all 27900
imp 27901 89
+ 1249 5
= 27903 27890
imp 27904 89
all 27905
imp 27906 89
imp 27907 89
imp 27889 27908
imp 27909 89
imp 27902 27910
imp 27897 27911
all 27912
all 27913
= 1511 549
imp 27915 89
all 27916
imp 27917 89
imp 27918 89
imp 547 27919
imp 27920 89
+ 1511 5
= 27922 549
imp 27923 89
all 27924
imp 27925 89
imp 27926 89
imp 547 27927
imp 27928 89
imp 561 27929
imp 27921 27930
all 27931
all 27932
all 27933
spec 575 599 4447
spec 27934 282 27935
spec 27914 5 27936
spec 27885 1 27937
spec 27855 27857 27938
mp 615 27939 4447
= 26963 27673
imp 27941 89
all 27942
imp 27943 89
* 876 606
s 27945
* 27946 142
s 27947
= 27841 27948
imp 27949 89
all 27950
imp 27951 89
* 27948 5
= 27841 27953
imp 27954 89
all 27955
imp 27956 89
imp 27952 27957
= 27870 17
imp 27959 89
all 27960
imp 27961 89
= 27870 69
imp 27963 89
all 27964
imp 27965 89
imp 27962 27966
all 27967
spec 352 27607 4447
spec 27968 27610 27969
spec 27958 27856 27970
* 6 606
s 27972
* 27973 1
= 27974 27948
imp 27975 89
all 27976
imp 27977 89
imp 15998 27978
spec 27979 5 4447
mp 598 27980 4447
mp 27944 27971 27981
mp 27840 27940 27982
intro 27983
intro 27984
gen 27985
gen 27986
mp 27688 27836 27987
intro 27988
mp 27691 27697 27989
intro 27990
mp 27659 4447 27991
intro 27992
gen 27993
mp 27618 27641 27994
intro 27995
dne 27996
intro 27997
intro 27998
intro 27999
gen 28000
gen 28001
gen 28002
gen 28003
mp 639 27606 28004
intro 28005
mp 547 4447 4447
intro 28007
intro 28008
mp 555 4447 28009
intro 28010
dne 28011
mp 547 4447 28012
mp 553 4447 4447
intro 28014
intro 28015
mp 555 4447 28016
intro 28017
dne 28018
= 8426 27642
imp 28020 89
all 28021
imp 28022 89
= 26885 17
imp 28024 89
all 28025
+ 26343 142
= 8428 28027
imp 28028 89
all 28029
imp 28030 89
* 8 26311
+ 28032 127
= 8426 28033
spec 28029 8 4447
* 18 26338
+ 28036 142
= 3397 28037
* 5 26311
+ 28039 127
refl 599
law 28041
subst 2547 599 28040 4447 28042
* 17 26338
+ 28044 142
+ 28045 1
= 28046 28037
* 26338 5
= 1 28048
refl 26885
law 28050
subst 28049 26885 17 4447 28051
subst 1665 17 26885 28052 5126
+ 28045 28048
= 28054 1
* 1 15166
* 5 15166
+ 283 127
+ 28057 28058
+ 5 28059
+ 10266 28060
+ 28056 28061
+ 1 28062
= 1 28037
= 28037 1
+ 28057 283
+ 5 28066
+ 10266 28067
+ 28056 28068
+ 1 28069
+ 28070 127
* 5 11407
* 17 11407
+ 28073 8123
+ 17 28074
+ 937 28075
+ 28072 28076
+ 5 28077
+ 28078 142
= 28079 1
+ 28069 127
+ 1 28081
+ 28077 142
+ 5 28083
= 28084 8
= 28083 1
+ 28068 127
+ 28056 28087
+ 28076 142
+ 28072 28089
+ 28072 1
= 28090 28091
= 28089 1
+ 28067 127
+ 10266 28094
+ 28075 142
+ 937 28096
+ 937 1
= 28097 28098
= 28096 1
+ 28066 127
+ 5 28101
+ 28074 142
+ 17 28103
= 28104 25
+ 28074 1
+ 8123 1
+ 28073 28107
= 28106 28108
* 127 11413
+ 28110 5
+ 28111 1
+ 28110 8
= 28112 28113
all 28114
spec 23 28057 4447
spec 28115 283 28116
spec 28109 127 28117
refl 28102
law 28119
subst 28105 28101 28059 28118 28120
+ 28075 1
+ 17 28106
= 28122 28123
spec 5951 28066 5952
spec 28124 127 28125
subst 28100 28102 28060 28121 28126
refl 28095
law 28128
subst 28099 28094 28060 28127 28129
+ 28076 1
+ 937 28122
= 28131 28132
+ 17333 5
+ 28134 1
+ 17333 8
= 28135 28136
all 28137
spec 23 10266 4447
spec 28138 28067 28139
spec 28133 127 28140
subst 28093 28095 28061 28130 28141
refl 28088
law 28143
subst 28092 28087 28061 28142 28144
+ 28077 1
+ 28072 28131
= 28146 28147
* 17 11413
+ 28149 5
+ 28150 1
+ 28149 8
= 28151 28152
all 28153
spec 23 28056 4447
spec 28154 28068 28155
spec 28148 127 28156
subst 28086 28088 28062 28145 28157
refl 28082
law 28159
subst 28085 28081 28062 28158 28160
+ 28078 1
+ 5 28146
= 28162 28163
spec 22 28069 5885
spec 28164 127 28165
subst 28080 28082 28063 28161 28166
= 28037 7603
= 28036 1
+ 15166 282
+ 51 28170
* 13 28171
+ 11407 599
+ 51 28173
* 5853 28174
= 28175 1
+ 28056 10266
+ 1 28177
+ 28178 28067
+ 28072 937
+ 5 28180
+ 28181 28075
= 28182 1
+ 28177 28067
+ 1 28184
+ 28180 28075
+ 5 28186
= 28187 8
+ 28180 1
+ 28072 28098
= 28189 28190
spec 28154 10266 28155
spec 28191 28067 28192
refl 28185
law 28194
subst 28188 28184 28069 28193 28195
+ 28181 1
+ 5 28189
= 28197 28198
spec 22 28177 5885
spec 28199 28067 28200
subst 28183 28185 28070 28196 28201
* 1 28171
* 5 28171
+ 28203 28204
* 5 28174
* 17 28174
+ 28206 28207
= 28208 1
+ 28178 28204
+ 28181 28207
= 28211 28197
= 28207 1
* 5 51
* 5 28170
+ 28214 28215
* 17 28173
+ 8195 28217
= 28218 1
+ 5 28215
+ 17 28217
= 28221 25
+ 11407 1
* 17 28223
+ 28073 70
= 28224 28225
* 127 8
+ 163 341
= 28227 28228
all 28229
spec 74 5 4447
spec 28230 15166 28231
spec 28226 282 28232
refl 28220
law 28234
subst 28222 28215 28066 28233 28235
+ 1 28217
= 28218 28237
refl 28216
law 28239
subst 28238 28214 5 24170 28240
subst 28219 28220 28067 28236 28241
* 17 319
+ 8195 70
= 28243 28244
spec 28230 51 28231
spec 28245 28170 28246
subst 28213 28216 28067 28242 28247
refl 28210
law 28249
subst 28212 28204 28067 28248 28250
+ 1 28207
= 28208 28252
= 28206 1
* 1 28170
+ 52 28255
* 5 28173
+ 28214 28257
= 28258 1
+ 1 28255
+ 5 28257
= 28261 8
* 5 28223
+ 28072 59
= 28263 28264
spec 74 1 4447
spec 73 15166 28266
spec 28265 282 28267
refl 28260
law 28269
subst 28262 28255 28177 28268 28270
+ 1 28257
= 28258 28272
spec 53 1 4447
refl 28256
law 28275
subst 28273 52 1 28274 28276
subst 28259 28260 28178 28271 28277
* 5 319
+ 28214 59
= 28279 28280
spec 73 51 28266
spec 28281 28170 28282
subst 28254 28256 28178 28278 28283
refl 28205
law 28285
subst 28253 28203 28178 28284 28286
subst 28209 28210 28179 28251 28287
* 5853 1
+ 59 70
= 28289 28290
spec 80 1 4447
spec 79 5 28292
spec 28291 28171 28293
subst 28176 28205 28179 28288 28294
subst 28176 28179 28070 28202 28295
* 13 26311
* 5853 26338
= 28298 28289
= 26338 1
+ 28170 51
+ 28173 51
= 28302 1
+ 15166 5851
+ 11407 319
+ 51 28223
= 28305 28306
+ 11413 8
+ 5 11425
= 28308 28309
all 28310
spec 34 15166 4447
spec 28311 51 28312
spec 28307 282 28313
+ 15166 5894
+ 11407 5898
= 28316 28223
refl 28315
law 28318
subst 28317 5894 5851 5897 28319
+ 28173 1
+ 11407 1503
= 28321 28322
+ 11413 5
+ 28324 1
= 28325 28308
all 28326
spec 23 15166 4447
spec 28327 282 28328
spec 28323 51 28329
subst 28303 28315 28304 28320 28330
subst 28303 28304 28171 28314 28331
s 28170
= 1 28302
+ 28170 0
s 28335
+ 28173 0
s 28337
= 28338 208
add0 28170
law 28340
refl 28336
law 28342
subst 28339 28335 28170 28341 28343
addS 28170 0
law 28345
subst 28303 28336 28333 28344 28346
refl 28301
law 28348
subst 28334 28301 28333 28347 28349
= 26338 208
= 26337 1
* 7543 282
* 5851 599
= 28354 1
+ 282 15166
spec 5895 15166 5896
+ 27727 15166
+ 8223 11407
+ 1 11407
= 28359 28360
spec 56 282 4447
refl 28358
law 28363
subst 28361 27727 282 28362 28364
* 5851 1
+ 55 1283
= 28366 28367
spec 8263 142 8264
spec 28368 282 28369
subst 28355 28358 28356 28365 28370
subst 28355 28356 28170 28357 28371
= 26337 9246
refl 26310
law 28374
subst 28373 648 7543 11523 28375
subst 28352 28353 28170 28372 28376
refl 26311
law 28378
subst 28351 26310 28170 28377 28379
subst 28300 28333 28301 28350 28380
subst 28300 28301 28171 28332 28381
refl 28297
law 28383
subst 28299 26311 28171 28382 28384
= 28036 26343
refl 28032
law 28387
subst 28386 8 13 5924 28388
subst 28169 28297 28172 28385 28389
subst 28169 28172 28070 28296 28390
refl 28033
law 28392
subst 28168 28032 28070 28391 28393
subst 28065 28071 28063 28167 28394
subst 28064 28033 28063 28395 28393
+ 28060 28178
+ 8123 142
+ 28073 28398
+ 17 28399
+ 28400 28181
= 28401 1
+ 10266 28059
+ 28056 28403
+ 1 28404
+ 5 28405
+ 937 28399
+ 28072 28407
+ 5 28408
+ 17 28409
= 28410 1
+ 5 28404
+ 1 28412
+ 17 28408
+ 5 28414
= 28415 8
= 28414 1
+ 5 28403
+ 28056 28418
+ 17 28407
+ 28072 28420
= 28421 28091
+ 17 28098
+ 937 25
= 28423 28424
spec 5876 10266 5877
spec 28425 28059 28426
refl 28419
law 28428
subst 28422 28418 28061 28427 28429
+ 17 28091
+ 28072 25
= 28431 28432
spec 5876 28056 5877
spec 28433 28403 28434
subst 28417 28419 28062 28430 28435
refl 28413
law 28437
subst 28416 28412 28062 28436 28438
spec 32 28404 5971
subst 28411 28413 28063 28439 28440
+ 28059 28178
+ 5 28442
+ 28399 28181
+ 17 28444
= 28445 25
= 28444 1
+ 10266 28058
+ 28056 28448
+ 1 28449
+ 28057 28450
+ 937 28398
+ 28072 28452
+ 5 28453
+ 28073 28454
= 28455 1
+ 28057 28449
+ 1 28457
+ 28073 28453
+ 5 28459
= 28460 8
= 28459 1
+ 28057 28448
+ 28056 28463
+ 28073 28452
+ 28072 28465
= 28466 28091
+ 28073 28098
+ 28073 1
+ 937 28469
= 28468 28470
+ 28110 1
+ 5 28472
= 28113 28473
all 28474
spec 34 28057 4447
spec 28475 10266 28476
spec 28471 28058 28477
refl 28464
law 28479
subst 28467 28463 28403 28478 28480
+ 28073 28091
+ 28072 28469
= 28482 28483
spec 28475 28056 28476
spec 28484 28448 28485
subst 28462 28464 28404 28481 28486
refl 28458
law 28488
subst 28461 28457 28404 28487 28489
+ 28073 8
+ 5 28469
= 28491 28492
spec 28475 1 28476
spec 28493 28449 28494
subst 28456 28458 28405 28490 28495
+ 28058 28178
+ 28057 28497
+ 28398 28181
+ 28073 28499
= 28500 28469
= 28499 1
+ 10266 127
+ 28056 28503
+ 1 28504
+ 283 28505
+ 937 142
+ 28072 28507
+ 5 28508
+ 8123 28509
= 28510 1
+ 283 28504
+ 1 28512
+ 8123 28508
+ 5 28514
= 28515 8
= 28514 1
+ 283 28503
+ 28056 28518
+ 8123 28507
+ 28072 28520
= 28521 28091
+ 8123 28098
+ 937 28107
= 28523 28524
+ 8138 8
+ 5 8351
= 28526 28527
all 28528
spec 34 283 4447
spec 28529 10266 28530
spec 28525 127 28531
refl 28519
law 28533
subst 28522 28518 28448 28532 28534
+ 8123 28091
+ 28072 28107
= 28536 28537
spec 28529 28056 28530
spec 28538 28503 28539
subst 28517 28519 28449 28535 28540
refl 28513
law 28542
subst 28516 28512 28449 28541 28543
+ 8123 8
+ 5 28107
= 28545 28546
spec 28529 1 28530
spec 28547 28504 28548
subst 28511 28513 28450 28544 28549
+ 127 28178
+ 283 28551
+ 142 28181
+ 8123 28553
= 28554 28107
= 28553 1
+ 127 28177
+ 1 28557
+ 142 28180
+ 5 28559
= 28560 8
= 28559 1
+ 127 10266
+ 28056 28563
+ 142 937
+ 28072 28565
= 28566 28091
spec 7604 10266 7605
refl 28564
law 28569
subst 28567 28563 28503 28568 28570
+ 142 28091
+ 28072 143
= 28572 28573
spec 7550 28056 7551
spec 28574 10266 28575
subst 28562 28564 28504 28571 28576
refl 28558
law 28578
subst 28561 28557 28504 28577 28579
spec 7550 1 7551
spec 8338 28177 28581
subst 28556 28558 28505 28580 28582
refl 28552
law 28584
subst 28555 28551 28505 28583 28585
+ 28398 1
+ 8123 143
= 28587 28588
+ 8138 5
+ 28590 1
= 28591 28526
all 28592
spec 23 283 4447
spec 28593 127 28594
spec 28589 28178 28595
subst 28502 28552 28506 28586 28596
subst 28502 28506 28450 28550 28597
refl 28498
law 28599
subst 28501 28497 28450 28598 28600
+ 28399 1
+ 28073 28587
= 28602 28603
spec 28115 28058 28116
spec 28604 28178 28605
subst 28447 28498 28451 28601 28606
subst 28447 28451 28405 28496 28607
refl 28443
law 28609
subst 28446 28442 28405 28608 28610
+ 28400 1
+ 17 28602
= 28612 28613
spec 5951 28059 5952
spec 28614 28178 28615
subst 28402 28443 28406 28611 28616
subst 28402 28406 28063 28441 28617
+ 28060 26885
+ 28400 28048
= 28620 28612
= 28048 1
* 28171 1
* 28174 5
= 28624 1
* 28170 1
+ 55 28626
* 28173 5
+ 248 28628
= 28629 1
+ 1 28626
+ 5 28628
= 28632 8
= 28628 1
+ 23722 1283
* 11407 5
+ 28636 15240
= 28637 1
+ 28056 1283
+ 28072 15240
= 28640 28091
= 1554 9246
spec 66 282 4447
spec 28642 1 28643
refl 28639
law 28645
subst 28641 1283 10266 28644 28646
= 28637 18306
= 28636 1
* 142 10266
* 282 937
= 28651 1
* 3261 282
* 283 1
* 5 1283
= 28654 28655
spec 85 142 9992
spec 28656 282 28657
* 1428 282
* 2210 599
= 28660 9246
spec 23693 1 23694
refl 28659
law 28663
subst 28661 1428 3261 28662 28664
= 1 28660
spec 25126 1 25127
spec 14463 282 28667
subst 28666 28659 28650 28668 28664
subst 28652 28659 28653 28665 28669
subst 28652 28653 28056 28658 28670
* 282 15240
= 28672 1283
refl 23723
law 28674
subst 28673 1283 10266 28644 28675
* 11407 1
* 282 1554
= 28677 28678
spec 25126 282 25127
spec 28679 1 28680
subst 28649 23723 28650 28676 28681
subst 28649 28650 28056 28671 28682
refl 28635
law 28684
subst 28648 23722 28056 28683 28685
subst 28638 28639 28177 28647 28686
* 28173 1
+ 28677 1554
= 28688 28689
* 28324 1
* 11413 1
+ 28692 59
= 28691 28693
all 28694
spec 80 15166 4447
spec 28695 282 28696
spec 28690 1 28697
subst 28634 28635 28177 28687 28698
refl 28631
law 28700
subst 28633 28626 28177 28699 28701
+ 1 28628
= 28629 28703
refl 28627
law 28705
subst 28704 55 1 8881 28706
subst 28630 28631 28178 28702 28707
* 28174 1
+ 55 28688
= 28709 28710
spec 8263 28170 8264
spec 28711 1 28712
subst 28625 28627 28178 28708 28713
= 28048 64
subst 28715 26311 28171 28382 28051
subst 28622 28623 28178 28714 28716
refl 28619
law 28718
subst 28621 26885 28178 28717 28719
+ 1 28048
= 28054 28721
= 28045 1
= 28045 7603
= 28044 1
= 28044 70
refl 28039
law 28727
subst 28726 26311 28171 28382 28728
subst 28725 28204 28067 28248 28729
refl 28040
law 28731
subst 28724 28039 28067 28730 28732
subst 28723 28094 28060 28127 28733
+ 28040 26885
refl 28735
law 28736
subst 28722 28040 28060 28734 28737
subst 28055 28619 28397 28720 28738
subst 28055 28397 28063 28618 28739
subst 28055 28063 28033 28396 28740
subst 28047 26885 17 28053 28741
subst 28038 28040 599 28043 28742
mp 28034 28035 28743
intro 28744
mp 28031 4447 28745
intro 28746
gen 28747
mp 28026 4447 28748
intro 28749
dne 28750
mp 28023 4447 28751
intro 28752
gen 28753
mp 552 28019 28754
intro 28755
dne 28756
mp 566 28013 28757
intro 28758
intro 28759
intro 28760
gen 28761
gen 28762
gen 28763
gen 28764
gen 28765
mp 576 28006 28766
intro 28767
* 753 2337
+ 127 28769
= 28770 1
* 127 127
* 17 28772
* 1 28773
+ 17 2464
+ 5 28775
+ 28774 28776
+ 14414 28777
+ 9986 28778
+ 64 28779
* 5 2337
+ 28781 127
* 28782 648
+ 28783 17
= 1 28784
= 28784 1
+ 28774 28775
+ 14414 28787
+ 9986 28788
+ 64 28789
+ 28790 5
* 5 2459
* 142 142
* 127 28793
* 5 28794
+ 127 8882
+ 28795 28796
+ 14416 28797
+ 28792 28798
+ 9975 28799
+ 28800 17
= 28801 1
+ 28789 5
+ 64 28803
+ 28799 17
+ 9975 28805
+ 9975 1
= 28806 28807
= 28805 1
+ 28788 5
+ 9986 28810
+ 28798 17
+ 28792 28812
+ 28792 1
= 28813 28814
= 28812 1
+ 28787 5
+ 14414 28817
+ 28797 17
+ 14416 28819
+ 14416 1
= 28820 28821
= 28819 1
+ 28775 5
+ 28774 28824
+ 28796 17
+ 28795 28826
+ 28795 1
= 28827 28828
= 28826 1
+ 5 2464
+ 17 28831
+ 127 25
+ 17 128
= 28833 28834
spec 8339 5 8340
spec 28835 2464 28836
+ 2464 5
+ 17 28838
+ 8882 17
+ 127 28840
= 28841 128
+ 8882 1
+ 1 8882
= 28843 28844
spec 15 2464 4447
spec 28845 5 28846
refl 28839
law 28848
subst 28842 28838 28831 28847 28849
+ 28796 1
+ 127 28843
= 28851 28852
spec 8390 2464 8391
spec 28853 5 28854
subst 28830 28839 28832 28850 28855
subst 28830 28832 28776 28837 28856
refl 28825
law 28858
subst 28829 28824 28776 28857 28859
+ 28797 1
+ 28795 28851
= 28861 28862
* 282 282
* 142 28864
* 17 28865
+ 28866 5
+ 28867 1
+ 28866 8
= 28868 28869
all 28870
spec 23 28774 4447
spec 28871 28775 28872
spec 28863 5 28873
subst 28823 28825 28777 28860 28874
refl 28818
law 28876
subst 28822 28817 28777 28875 28877
+ 28798 1
+ 14416 28861
= 28879 28880
* 17 15166
+ 28882 5
+ 28883 1
+ 28882 8
= 28884 28885
all 28886
spec 23 14414 4447
spec 28887 28787 28888
spec 28881 5 28889
subst 28816 28818 28778 28878 28890
refl 28811
law 28892
subst 28815 28810 28778 28891 28893
+ 28799 1
+ 28792 28879
= 28895 28896
* 17 884
+ 28898 5
+ 28899 1
+ 28898 8
= 28900 28901
all 28902
spec 23 9986 4447
spec 28903 28788 28904
spec 28897 5 28905
subst 28809 28811 28779 28894 28906
refl 28804
law 28908
subst 28808 28803 28779 28907 28909
+ 28800 1
+ 9975 28895
= 28911 28912
+ 28838 1
+ 2464 8
= 28914 28915
all 28916
spec 23 64 4447
spec 28917 28789 28918
spec 28913 5 28919
subst 28802 28804 28780 28910 28920
= 28784 42
= 28783 1
+ 14414 17
+ 64 28924
* 28925 7581
+ 14416 127
+ 9975 28927
* 28928 7543
= 28929 1
+ 64 9986
+ 28931 28788
+ 9975 28792
+ 28933 1
+ 9975 28814
= 28934 28935
spec 28917 9986 28918
spec 28936 28788 28937
* 64 7581
* 28924 7581
+ 28939 28940
* 9975 7543
* 28927 7543
+ 28942 28943
= 28944 1
+ 28931 28940
+ 28933 28943
= 28947 28934
= 28943 1
+ 14414 28774
+ 28950 28775
+ 14416 28795
+ 28952 1
+ 14416 28828
= 28953 28954
spec 28887 28774 28888
spec 28955 28775 28956
* 14414 7581
* 17 7581
+ 28958 28959
* 14416 7543
* 127 7543
+ 28961 28962
= 28963 1
+ 28950 28959
+ 28952 28962
= 28966 28953
= 28962 1
+ 8195 2464
+ 8197 8882
= 28970 28844
refl 28969
law 28972
subst 28971 8195 17 8201 28973
spec 8207 127 8213
subst 28968 28969 28775 28974 28975
refl 28965
law 28977
subst 28967 28959 28775 28976 28978
+ 1 28962
= 28963 28980
= 28961 1
* 14414 51
* 14414 127
+ 28983 28984
* 14416 51
* 14416 142
+ 28986 28987
= 28988 1
+ 14414 28984
+ 14416 28987
= 28991 28821
= 28987 1
* 2464 127
* 1 28994
* 8882 142
* 5 28996
= 28997 59
spec 15414 127 15415
refl 28995
law 29000
subst 28998 28994 28773 28999 29001
* 14416 1
* 5 15412
= 29003 29004
spec 85 2464 9992
spec 29005 127 29006
subst 28993 28995 28774 29002 29007
refl 28990
law 29009
subst 28992 28984 28774 29008 29010
+ 1 28987
= 28988 29012
spec 53 14414 4447
refl 28985
law 29015
subst 29013 28983 14414 29014 29016
subst 28989 28990 28950 29011 29017
* 14416 319
+ 28986 29003
= 29019 29020
* 28882 8
* 28882 5
* 28882 1
+ 29023 29024
= 29022 29025
all 29026
spec 74 14414 4447
spec 29027 51 29028
spec 29021 127 29029
subst 28982 28985 28950 29018 29030
refl 28960
law 29032
subst 28981 28958 28950 29031 29033
subst 28964 28965 28951 28979 29034
* 28927 1
+ 29003 341
= 29036 29037
* 28883 1
+ 29024 59
= 29039 29040
all 29041
spec 80 14414 4447
spec 29042 17 29043
spec 29038 7581 29044
subst 28949 28960 28951 29035 29045
subst 28949 28951 28788 28957 29046
refl 28946
law 29048
subst 28948 28940 28788 29047 29049
+ 1 28943
= 28944 29051
= 28942 1
* 64 51
+ 29054 9835
* 9975 51
+ 29056 9976
= 29057 1
+ 64 9835
+ 9975 9976
= 29060 28807
refl 29059
law 29062
subst 29061 9835 9986 9994 29063
+ 1 9976
= 29057 29065
spec 53 64 4447
refl 29055
law 29068
subst 29066 29054 64 29067 29069
subst 29058 29059 28931 29064 29070
* 9975 319
+ 29056 9989
= 29072 29073
* 2464 8
* 2464 5
+ 29076 15380
= 29075 29077
all 29078
spec 74 64 4447
spec 29079 51 29080
spec 29074 127 29081
subst 29053 29055 28931 29071 29082
refl 28941
law 29084
subst 29052 28939 28931 29083 29085
subst 28945 28946 28932 29050 29086
* 28928 1
+ 9989 29036
= 29088 29089
* 28838 1
+ 15380 59
= 29091 29092
all 29093
spec 80 64 4447
spec 29094 28924 29095
spec 29090 7581 29096
subst 28930 28941 28932 29087 29097
subst 28930 28932 28790 28938 29098
* 28925 386
* 28928 648
= 29101 29088
refl 29100
law 29103
subst 29102 386 7581 19957 29104
* 1 648
= 28783 29106
= 28782 1
+ 64 14414
+ 29109 17
+ 9975 14416
+ 29111 1
+ 9975 28821
= 29112 29113
spec 28917 14414 28918
spec 29114 17 29115
= 28782 3397
= 28781 1
* 1 28831
* 5 25
+ 9975 59
= 29120 29121
spec 73 5 28266
spec 29122 2464 29123
= 28781 59
= 2337 1
= 2337 42
refl 532
law 29128
subst 29127 436 2464 10494 29129
subst 29126 28838 28831 28847 29130
refl 535
law 29132
subst 29125 532 28831 29131 29133
subst 29118 29119 29109 29124 29134
refl 536
law 29136
subst 29117 535 29109 29135 29137
subst 29108 29110 28925 29116 29138
refl 537
law 29140
subst 29107 536 28925 29139 29141
subst 28923 29100 28926 29105 29142
subst 28923 28926 28790 29099 29143
refl 538
law 29145
subst 28922 537 28790 29144 29146
subst 28786 28791 28780 28921 29147
subst 28785 538 28780 29148 29146
+ 28774 28831
+ 14414 29150
+ 9986 29151
+ 64 29152
+ 17 29153
+ 17 8882
+ 28795 29155
+ 14416 29156
+ 28792 29157
+ 9975 29158
+ 127 29159
= 29160 1
+ 17 29152
+ 64 29162
+ 127 29158
+ 9975 29164
= 29165 28807
= 29164 1
+ 17 29151
+ 9986 29168
+ 127 29157
+ 28792 29170
= 29171 28814
= 29170 1
+ 17 29150
+ 14414 29174
+ 127 29156
+ 14416 29176
= 29177 28821
= 29176 1
+ 28774 28832
+ 127 29155
+ 28795 29181
= 29182 28828
refl 29180
law 29184
subst 29183 28832 28776 28837 29185
+ 127 28828
+ 28795 128
= 29187 29188
spec 8339 28774 8340
spec 29189 28831 29190
subst 29179 29180 28777 29186 29191
refl 29175
law 29193
subst 29178 29174 28777 29192 29194
+ 127 28821
+ 14416 128
= 29196 29197
spec 8339 14414 8340
spec 29198 29150 29199
subst 29173 29175 28778 29195 29200
refl 29169
law 29202
subst 29172 29168 28778 29201 29203
+ 127 28814
+ 28792 128
= 29205 29206
spec 8339 9986 8340
spec 29207 29151 29208
subst 29167 29169 28779 29204 29209
refl 29163
law 29211
subst 29166 29162 28779 29210 29212
+ 127 28807
+ 9975 128
= 29214 29215
spec 8339 64 8340
spec 29216 29152 29217
subst 29161 29163 28780 29213 29218
= 28770 128
= 28769 1
+ 1 1058
+ 51 29222
* 29223 28831
+ 5 9979
+ 51 29225
* 29226 29155
= 29227 1
+ 9986 28950
+ 64 29229
+ 28831 29230
+ 28792 28952
+ 9975 29232
+ 29155 29233
= 29234 1
+ 28774 2464
+ 14414 29236
+ 9986 29237
+ 64 29238
+ 5 29239
+ 28795 8882
+ 14416 29241
+ 28792 29242
+ 9975 29243
+ 17 29244
= 29245 1
+ 5 29238
+ 64 29247
+ 17 29243
+ 9975 29249
= 29250 28807
= 29249 1
+ 5 29237
+ 9986 29253
+ 17 29242
+ 28792 29255
= 29256 28814
= 29255 1
+ 5 29236
+ 14414 29259
+ 17 29241
+ 14416 29261
= 29262 28821
+ 17 28828
+ 28795 25
= 29264 29265
spec 5876 28774 5877
spec 29266 2464 29267
refl 29260
law 29269
subst 29263 29259 29150 29268 29270
+ 17 28821
+ 14416 25
= 29272 29273
spec 5876 14414 5877
spec 29274 29236 29275
subst 29258 29260 29151 29271 29276
refl 29254
law 29278
subst 29257 29253 29151 29277 29279
+ 17 28814
+ 28792 25
= 29281 29282
spec 5876 9986 5877
spec 29283 29237 29284
subst 29252 29254 29152 29280 29285
refl 29248
law 29287
subst 29251 29247 29152 29286 29288
+ 17 28807
+ 9975 25
= 29290 29291
spec 5876 64 5877
spec 29292 29238 29293
subst 29246 29248 29153 29289 29294
+ 2464 29230
+ 5 29296
+ 8882 29233
+ 17 29298
= 29299 25
= 29298 1
+ 2464 29229
+ 64 29302
+ 8882 29232
+ 9975 29304
= 29305 28807
= 29304 1
+ 2464 28950
+ 9986 29308
+ 8882 28952
+ 28792 29310
= 29311 28814
= 29310 1
+ 2464 28774
+ 14414 29314
+ 8882 28795
+ 14416 29316
= 29317 28821
spec 28845 28774 28846
refl 29315
law 29320
subst 29318 29314 29236 29319 29321
+ 8882 28821
+ 14416 28843
= 29323 29324
+ 15166 8
+ 15166 1
+ 5 29327
= 29326 29328
all 29329
spec 34 2464 4447
spec 29330 14414 29331
spec 29325 28774 29332
subst 29313 29315 29237 29322 29333
refl 29309
law 29335
subst 29312 29308 29237 29334 29336
+ 8882 28814
+ 28792 28843
= 29338 29339
spec 29330 9986 29331
spec 29340 28950 29341
subst 29307 29309 29238 29337 29342
refl 29303
law 29344
subst 29306 29302 29238 29343 29345
+ 8882 28807
+ 9975 28843
= 29347 29348
spec 29330 64 29331
spec 29349 29229 29350
subst 29301 29303 29239 29346 29351
refl 29297
law 29353
subst 29300 29296 29239 29352 29354
+ 29155 1
+ 17 28843
= 29356 29357
spec 5951 2464 5952
spec 29358 29230 29359
subst 29235 29297 29240 29355 29360
subst 29235 29240 29153 29295 29361
* 51 28831
* 29222 28831
+ 29363 29364
* 51 29155
* 29225 29155
+ 29366 29367
= 29368 1
+ 28831 29364
+ 29155 29367
= 29371 29356
= 29367 1
+ 9986 28774
+ 29109 29374
+ 28792 28795
+ 29111 29376
= 29377 1
+ 14414 29374
+ 64 29379
+ 14416 29376
+ 9975 29381
= 29382 28807
+ 14416 28814
+ 28792 28821
= 29384 29385
+ 28882 1
+ 5 29387
= 28885 29388
all 29389
spec 34 14414 4447
spec 29390 9986 29391
spec 29386 28774 29392
refl 29380
law 29394
subst 29383 29379 29229 29393 29395
spec 29114 29374 29115
subst 29378 29380 29230 29396 29397
* 1058 28831
+ 29119 29399
* 5 29155
* 9979 29155
+ 29401 29402
= 29403 1
+ 29109 29399
+ 29111 29402
= 29406 29112
= 29402 1
* 1058 5
* 1058 2464
+ 29409 29410
* 9979 17
* 9979 8882
+ 29412 29413
= 29414 1
+ 9986 29410
+ 28792 29413
= 29417 28814
= 29413 1
* 127 2464
* 1 29420
* 142 8882
* 5 29422
= 29423 59
= 29422 1
* 436 127
* 2336 142
= 29427 3261
refl 29426
law 29429
subst 29428 436 2464 10494 29430
= 1 29427
* 142 341
= 15361 29433
spec 14464 17 14465
spec 29434 127 29435
subst 29432 29426 29420 29436 29430
subst 29425 29426 28994 29431 29437
subst 29425 28994 28773 28999 29438
refl 29421
law 29440
subst 29424 29420 28773 29439 29441
spec 14447 2464 14448
subst 29419 29421 28774 29442 29443
refl 29416
law 29445
subst 29418 29410 28774 29444 29446
+ 1 29413
= 29414 29448
= 29412 1
* 5 161
= 29451 59
refl 13449
law 29453
subst 29452 163 9985 19781 29454
spec 14447 5 14448
subst 29450 13449 9986 29455 29456
refl 29411
law 29458
subst 29449 29409 9986 29457 29459
subst 29415 29416 29374 29447 29460
* 9979 25
+ 29412 14445
= 29462 29463
* 2454 8
* 2454 5
* 2454 1
+ 29466 29467
= 29465 29468
all 29469
spec 74 1058 4447
spec 29470 5 29471
spec 29464 2464 29472
subst 29408 29411 29374 29461 29473
refl 29405
law 29475
subst 29407 29399 29374 29474 29476
+ 1 29402
= 29403 29478
refl 29400
law 29480
subst 29479 29119 29109 29124 29481
subst 29404 29405 29375 29477 29482
* 29225 1
+ 59 14445
= 29484 29485
spec 79 1058 28292
spec 29486 28831 29487
subst 29373 29400 29375 29483 29488
subst 29373 29375 29230 29398 29489
refl 29370
law 29491
subst 29372 29364 29230 29490 29492
+ 1 29367
= 29368 29494
= 29366 1
* 51 2464
+ 248 29497
* 51 8882
+ 12004 29499
= 29500 1
+ 5 29497
+ 17 29499
= 29503 25
spec 56 2464 4447
refl 29502
law 29506
subst 29504 29497 2464 29505 29507
+ 1 29499
= 29500 29509
refl 29498
law 29511
subst 29510 248 5 19932 29512
subst 29501 29502 28831 29508 29513
* 51 25
+ 12004 55
= 29515 29516
spec 8248 5 8249
spec 29517 2464 29518
subst 29496 29498 28831 29514 29519
refl 29365
law 29521
subst 29495 29363 28831 29520 29522
subst 29369 29370 29231 29493 29523
* 29226 1
+ 55 29484
= 29525 29526
spec 8263 29222 8264
spec 29527 28831 29528
subst 29228 29365 29231 29524 29529
subst 29228 29231 29153 29362 29530
* 29223 532
* 29226 2337
= 29533 29525
refl 29532
law 29535
subst 29534 532 28831 29131 29536
* 1 2337
= 28769 29538
= 753 1
+ 29222 51
+ 29225 51
= 29542 1
+ 51 1058
+ 1 29544
spec 5861 1058 5863
+ 1058 51
+ 1 29547
+ 9979 51
+ 5 29549
= 29550 8
+ 9979 1
+ 1 9979
= 29552 29553
spec 15 1058 4447
spec 29554 51 29555
refl 29548
law 29557
subst 29551 29547 29544 29556 29558
+ 29225 1
+ 5 29552
= 29560 29561
spec 22 1058 5885
spec 29562 51 29563
subst 29543 29548 29545 29559 29564
subst 29543 29545 29223 29546 29565
s 29222
= 1 29542
+ 29222 0
s 29569
+ 29225 0
s 29571
= 29572 208
add0 29222
law 29574
refl 29570
law 29576
subst 29573 29569 29222 29575 29577
addS 29222 0
law 29579
subst 29543 29570 29567 29578 29580
refl 29541
law 29582
subst 29568 29541 29567 29581 29583
= 753 208
= 655 1
* 7543 5
= 29587 1
+ 248 2242
= 29589 1
+ 1 341
+ 5 2242
= 29592 8
refl 29591
law 29594
subst 29593 341 1058 14453 29595
+ 1 2242
= 29589 29597
refl 8258
law 29599
subst 29598 55 1 8881 29600
subst 29590 29591 29222 29596 29601
spec 19939 1 19940
subst 29588 8258 29222 29602 29603
= 655 64
refl 391
law 29606
subst 29605 386 7581 19957 29607
subst 29586 8257 29222 29604 29608
refl 531
law 29610
subst 29585 391 29222 29609 29611
subst 29540 29567 29541 29584 29612
subst 29540 29541 29223 29566 29613
refl 533
law 29615
subst 29539 531 29223 29614 29616
subst 29221 29532 29224 29537 29617
subst 29221 29224 29153 29531 29618
refl 534
law 29620
subst 29220 533 29153 29619 29621
subst 28771 29154 28780 29219 29622
subst 28771 28780 538 29149 29623
gen 29624
gen 29625
gen 29626
gen 29627
mp 543 28768 29628
intro 29629
imp 510 27614
all 29631
imp 29632 89
all 29633
imp 29634 89
imp 219 29635
all 29636
spec 29636 1 4447
mp 107 29638 19233
intro 29639
imp 390 27614
all 29641
imp 29642 89
all 29643
imp 29644 89
imp 466 29645
imp 29636 29646
all 29647
imp 18965 521
all 29649
imp 29650 89
all 29651
imp 29652 89
imp 112 29653
ind 29636
s 16440
* 29656 1
* 268 0
s 29658
= 29657 29659
imp 29660 89
all 29661
imp 29662 89
imp 18965 29663
all 29664
spec 29651 0 4447
mp 29665 29666 18979
intro 29667
intro 29668
mp 29654 29655 29669
spec 26844 5 26845
mp 117 29671 26847
mp 466 29672 4447
mp 219 4447 29673
* 26338 17
s 29675
= 27624 29676
imp 29677 89
all 29678
imp 29679 89
imp 15561 29680
all 29681
imp 29682 89
all 29683
imp 29684 89
* 471 5
= 29686 27805
imp 29687 89
all 29688
imp 29689 89
imp 29690 89
all 29691
* 601 5
= 29693 27816
imp 29694 89
all 29695
imp 29696 89
imp 29697 89
all 29698
imp 29699 89
imp 2304 29700
imp 27757 29701
imp 26336 29702
imp 6624 29703
imp 16431 2826
imp 332 29705
all 29706
* 772 5
s 27841
= 29708 29709
imp 29710 89
all 29711
imp 29712 89
imp 29713 89
all 29714
imp 29715 89
imp 466 29716
imp 15548 29717
imp 29707 29718
imp 9744 29719
all 29720
imp 451 2546
imp 332 29722
all 29723
* 805 5
* 25679 1
s 29726
= 29725 29727
imp 29728 89
all 29729
imp 29730 89
imp 29731 89
all 29732
imp 29733 89
imp 466 29734
imp 462 29735
imp 29724 29736
imp 9770 29737
all 29738
all 29739
spec 487 127 4447
spec 29740 17 29741
spec 29721 17 29742
spec 29704 5 29743
mp 447 29744 4447
mp 458 29745 4447
spec 107 17 4447
mp 15446 29746 29747
mp 827 29748 4447
* 27946 17
s 29750
= 27974 29751
imp 29752 89
all 29753
imp 29754 89
imp 18561 29755
all 29756
imp 29757 89
all 29758
imp 29759 89
= 7 876
imp 29761 89
all 29762
imp 29763 89
* 26595 1
* 26626 17
s 29766
= 29765 29767
imp 29768 89
all 29769
imp 29770 89
imp 29764 29771
all 29772
imp 29773 89
all 29774
imp 29775 89
* 142 29751
+ 29777 17
* 27946 29778
s 29779
= 27974 29780
imp 29781 89
all 29782
imp 29783 89
imp 18561 29784
all 29785
* 17 27805
+ 29787 1
spec 29774 29788 4447
* 805 1
= 29790 5
imp 29791 89
all 29792
imp 29793 89
s 28048
* 27673 29795
* 127 29795
+ 29797 5
* 26338 29798
s 29799
= 1 29780
* 27946 1
s 29802
* 142 29803
+ 29804 1
* 27946 29805
s 29806
* 27948 29803
= 29807 29808
* 26626 1
s 29810
* 5 29811
+ 29812 1
* 26626 29813
s 29814
* 26626 5
s 29816
* 29817 29811
= 29815 29818
all 29819
spec 498 26338 4447
spec 29820 127 29821
spec 29809 5 29822
refl 29800
law 29824
subst 29801 29800 29796 29823 29825
imp 1838 89
* 27948 29751
= 27974 29828
imp 29829 89
all 29830
imp 29831 89
* 26626 282
s 29833
= 29790 29834
imp 29835 89
all 29836
imp 29837 89
* 29834 5
= 29790 29839
imp 29840 89
all 29841
imp 29842 89
imp 29838 29843
= 27898 17
imp 29845 89
all 29846
imp 29847 89
= 27898 69
imp 29849 89
all 29850
imp 29851 89
imp 29848 29852
all 29853
* 208 599
s 29855
spec 352 29856 4447
spec 29854 27673 29857
spec 29844 29795 29858
= 29765 29834
imp 29860 89
all 29861
imp 29862 89
imp 15998 29863
spec 29864 1 4447
spec 224 142 27568
spec 354 142 15562
mp 18561 29867 4447
mp 22416 29866 29868
mp 29827 29869 4447
mp 2345 29865 29870
mp 27978 29859 29871
mp 29832 4447 29872
intro 29873
* 26626 127
s 29875
* 29834 29876
= 29765 29877
imp 29878 89
all 29879
imp 29880 89
subst 3608 1 142 4447 7530
* 876 777
s 29883
* 29884 1
= 29885 5
imp 29886 89
all 29887
imp 29888 89
* 29795 27673
= 1 29828
* 27948 1
* 1 27948
= 29892 29893
spec 66 27673 4447
spec 29894 29795 29895
refl 29796
law 29897
subst 29891 29796 29890 29896 29898
* 25649 1
= 29900 29751
imp 29901 89
all 29902
imp 29903 89
= 29885 29876
imp 29905 89
all 29906
imp 29907 89
* 29876 5
= 29885 29909
imp 29910 89
all 29911
imp 29912 89
imp 29908 29913
* 1296 810
s 29915
* 29916 1
= 29917 17
imp 29918 89
all 29919
imp 29920 89
= 29917 69
imp 29922 89
all 29923
imp 29924 89
imp 29921 29925
all 29926
spec 352 25620 4447
spec 29927 29795 29928
spec 29914 27673 29929
* 25620 17
= 29931 29795
spec 29902 17 4447
mp 29932 29933 4447
intro 29934
mp 29904 29930 29935
subst 29889 29890 29796 29899 29936
subst 29881 142 1 29882 29937
mp 29832 4447 29938
intro 29939
mp 29827 29874 29940
intro 29941
dne 29942
subst 29794 29796 29800 29826 29943
intro 29944
gen 29945
mp 29786 29789 29946
intro 29947
mp 29776 4447 29948
intro 29949
gen 29950
mp 29689 4447 29951
intro 29952
dne 29953
mp 29760 4447 29954
intro 29955
gen 29956
mp 29692 29749 29957
intro 29958
dne 29959
mp 29685 4447 29960
intro 29961
gen 29962
mp 29634 29674 29963
intro 29964
dne 29965
intro 29966
intro 29967
gen 29968
mp 29648 29670 29969
mp 29637 29640 29970
intro 29971
intro 29972
gen 29973
gen 29974
mp 530 29630 29975
intro 29976
* 17 19737
+ 29978 5
* 127 29979
s 29980
= 29981 1
* 17 17
* 5 29983
* 1 29984
+ 1379 9975
+ 29985 29986
+ 51 29987
s 436
* 29989 19737
= 1 29990
= 29990 1
+ 51 9975
+ 51 1379
* 29993 29994
+ 51 2464
* 29996 19771
= 29997 1
+ 29985 9975
+ 29994 29999
* 5 28773
+ 30001 2464
+ 19771 30002
= 30003 1
+ 1379 29999
+ 51 30005
+ 9985 30002
+ 51 30007
= 30008 319
+ 30001 1
+ 9985 30010
+ 9985 1
+ 30001 30012
= 30011 30013
+ 2459 8
+ 5 19775
= 30015 30016
all 30017
spec 34 1379 4447
spec 30018 29985 30019
spec 30014 9975 30020
refl 30006
law 30022
subst 30009 30005 29987 30021 30023
+ 19771 1
+ 51 30012
= 30025 30026
spec 8179 1379 8180
spec 30027 29999 30028
subst 30004 30006 29988 30024 30029
* 51 29994
* 9975 29994
+ 30031 30032
* 51 19771
* 2464 19771
+ 30034 30035
= 30036 1
+ 29994 30032
+ 19771 30035
= 30039 30025
= 30035 1
+ 9975 29985
+ 2464 1
+ 1 2464
= 30043 30044
spec 15 9975 4447
spec 30045 29985 30046
* 9975 1379
+ 29056 30048
* 2464 51
* 2464 9985
+ 30050 30051
= 30052 1
+ 9975 30048
+ 2464 30051
= 30055 30043
= 30051 1
* 1 29983
* 5 30058
* 5 28772
* 17 30060
= 30061 1
* 64 29983
spec 9991 29983 9993
* 59 29983
* 69 28772
* 1 28772
= 30066 30067
refl 30065
law 30069
subst 30068 59 64 10000 30070
= 1 30066
spec 84 29983 10010
subst 30072 30065 30059 30073 30070
subst 30062 30065 30063 30071 30074
subst 30062 30063 29985 30064 30075
* 17 1379
* 5 30077
* 127 9985
* 17 30079
= 30080 70
= 30079 1
* 1379 17
spec 15389 17 15390
* 70 17
* 163 127
= 30086 1058
refl 30085
law 30088
subst 30087 70 1379 15023 30089
= 1 30086
spec 10007 17 15401
subst 30091 30085 30077 30092 30089
subst 30082 30085 30083 30090 30093
subst 30082 30083 30058 30084 30094
refl 30078
law 30096
subst 30081 30077 30058 30095 30097
spec 17337 1379 17338
subst 30057 30078 30059 30098 30099
subst 30057 30059 29985 30076 30100
refl 30054
law 30102
subst 30056 30048 29985 30101 30103
+ 1 30051
= 30052 30105
spec 53 9975 4447
refl 30049
law 30108
subst 30106 29056 9975 30107 30109
subst 30053 30054 30042 30104 30110
* 2464 319
+ 30050 15380
= 30112 30113
* 8882 8
+ 15381 15412
= 30115 30116
all 30117
spec 74 9975 4447
spec 30118 51 30119
spec 30114 1379 30120
subst 30041 30049 30042 30111 30121
subst 30041 30042 29999 30047 30122
refl 30038
law 30124
subst 30040 30032 29999 30123 30125
+ 1 30035
= 30036 30127
= 30034 1
* 51 1379
+ 8222 30130
* 51 9985
+ 8222 30132
= 30133 1
+ 51 30130
+ 51 30132
= 30136 319
spec 56 1379 4447
refl 30135
law 30139
subst 30137 30130 1379 30138 30140
+ 1 30132
= 30133 30142
refl 30131
law 30144
subst 30143 8222 51 8237 30145
subst 30134 30135 29994 30141 30146
spec 8244 1379 8250
subst 30129 30131 29994 30147 30148
refl 30033
law 30150
subst 30128 30031 29994 30149 30151
subst 30037 30038 30000 30126 30152
* 29996 1
+ 55 15380
= 30154 30155
spec 8263 9975 8264
spec 30156 29994 30157
subst 29998 30033 30000 30153 30158
subst 29998 30000 29988 30030 30159
* 29993 489
* 29996 19737
= 30162 30154
= 19737 1
+ 1379 51
+ 1 9985
= 30012 30166
spec 15 1379 4447
spec 30167 51 30168
s 1379
= 1 19774
= 19774 1
+ 1379 0
s 30173
= 19792 208
add0 1379
law 30176
refl 30174
law 30178
subst 30175 30173 1379 30177 30179
addS 1379 0
law 30181
subst 30172 30174 30170 30180 30182
refl 30165
law 30184
subst 30171 30165 30170 30183 30185
= 19737 208
refl 489
law 30188
subst 30187 70 1379 15023 30189
subst 30164 30170 30165 30186 30190
subst 30164 30165 29994 30169 30191
refl 30161
law 30193
subst 30163 489 29994 30192 30194
* 1 19737
= 29990 30196
= 29989 1
+ 9975 51
spec 30045 51 30046
s 9975
+ 2464 51
= 1 30202
= 30202 1
+ 9975 0
s 30205
s 10498
= 30207 208
add0 9975
law 30209
refl 30206
law 30211
subst 30208 30205 9975 30210 30212
addS 9975 0
law 30214
subst 30204 30206 30201 30213 30215
refl 30199
law 30217
subst 30203 30199 30201 30216 30218
= 29989 208
refl 494
law 30221
subst 30220 69 9975 14913 30222
subst 30198 30201 30199 30219 30223
subst 30198 30199 29993 30200 30224
refl 495
law 30226
subst 30197 494 29993 30225 30227
subst 29992 30161 29995 30195 30228
subst 29992 29995 29988 30160 30229
subst 29991 495 29988 30230 30227
+ 29987 51
+ 9985 2464
+ 30001 30233
+ 30234 51
= 30235 1
+ 51 29986
+ 29985 30237
+ 30001 319
+ 51 30010
= 30239 30240
* 17 28794
+ 30242 8
+ 30242 1
+ 5 30244
= 30243 30245
all 30246
spec 34 29985 4447
spec 30247 51 30248
spec 30241 29986 30249
+ 29986 51
+ 29985 30251
+ 30233 51
+ 30001 30253
= 30254 30010
= 30253 1
+ 1379 29993
+ 9985 319
= 30258 30026
spec 30018 51 30019
spec 30259 9975 30260
+ 1379 30199
+ 9985 30202
= 30263 30012
refl 30262
law 30265
subst 30264 30199 29993 30200 30266
+ 30233 1
+ 9985 30043
= 30268 30269
+ 2459 5
+ 30271 1
= 30272 30015
all 30273
spec 23 1379 4447
spec 30274 9975 30275
spec 30270 51 30276
subst 30256 30262 30257 30267 30277
subst 30256 30257 30237 30261 30278
refl 30252
law 30280
subst 30255 30251 30237 30279 30281
+ 30234 1
+ 30001 30268
= 30283 30284
+ 30242 5
+ 30286 1
= 30287 30243
all 30288
spec 23 29985 4447
spec 30289 29986 30290
spec 30285 51 30291
subst 30236 30252 30238 30282 30292
subst 30236 30238 29988 30250 30293
s 29987
= 1 30235
+ 29987 0
s 30297
+ 30234 0
s 30299
= 30300 208
add0 29987
law 30302
refl 30298
law 30304
subst 30301 30297 29987 30303 30305
addS 29987 0
law 30307
subst 30236 30298 30295 30306 30308
refl 30232
law 30310
subst 30296 30232 30295 30309 30311
= 29981 208
= 29980 1
* 1 9975
+ 30315 5
+ 1 30316
* 17 30317
+ 14411 17
+ 5 30319
* 127 30320
= 30321 1
* 17 30316
+ 70 30323
* 127 30319
+ 163 30325
= 30326 1
+ 1379 30323
+ 9985 30325
= 30329 30012
= 30325 1
* 17 30315
+ 30332 69
* 127 14411
+ 30334 436
= 30335 1
+ 29985 69
+ 30001 436
= 30338 30010
refl 30337
law 30340
subst 30339 69 9975 14913 30341
+ 1 436
= 30335 30343
= 30334 1
* 17 9975
* 1 30346
* 5 29420
= 30348 59
= 29420 1
* 9975 17
spec 17337 17 17338
* 69 17
= 29426 1058
refl 30353
law 30355
subst 30354 69 9975 14913 30356
= 1 29426
spec 17347 17 17348
subst 30358 30353 30346 30359 30356
subst 30350 30353 30351 30357 30360
subst 30350 30351 29984 30352 30361
refl 30347
law 30363
subst 30349 30346 29984 30362 30364
* 1379 9975
spec 15389 9975 15390
* 70 9975
* 163 2464
= 30369 14414
refl 30368
law 30371
subst 30370 70 1379 15023 30372
= 1 30369
spec 10007 9975 15401
subst 30374 30368 30332 30375 30372
subst 30345 30368 30366 30373 30376
subst 30345 30366 30347 30367 30377
subst 30345 30347 29985 30365 30378
refl 30333
law 30380
subst 30344 30332 29985 30379 30381
subst 30336 30337 29999 30342 30382
+ 14411 1
* 127 30384
+ 30334 341
= 30385 30386
spec 8211 30315 8212
spec 30387 5 30388
subst 30331 30333 29999 30383 30389
refl 30328
law 30391
subst 30330 30323 29999 30390 30392
+ 1 30325
= 30326 30394
refl 30324
law 30396
subst 30395 70 1379 15023 30397
subst 30327 30328 30005 30393 30398
spec 8211 1 8212
spec 28229 30316 30400
subst 30322 30324 30005 30399 30401
subst 30322 30005 29987 30021 30402
= 29980 341
= 29979 1
+ 30316 1
+ 30319 5
= 30407 1
+ 30315 13
+ 14411 8
+ 5 30384
= 30410 30411
* 17 8882
+ 30413 8
+ 30413 1
+ 5 30415
= 30414 30416
all 30417
spec 34 30315 4447
spec 30418 1 30419
spec 30412 5 30420
+ 30315 8
+ 14411 18
= 30423 30384
refl 30422
law 30425
subst 30424 8 13 5924 30426
+ 30319 1
+ 14411 25
= 30428 30429
+ 30413 5
+ 30431 1
= 30432 30414
all 30433
spec 23 30315 4447
spec 30434 5 30435
spec 30430 1 30436
subst 30408 30422 30409 30427 30437
subst 30408 30409 30317 30421 30438
= 29979 13
= 29978 1
* 5 29994
* 17 19771
= 30443 1
+ 5 30315
spec 5922 30315 5923
* 5 1379
+ 28214 30447
* 17 9985
+ 8195 30449
= 30450 1
+ 5 30447
+ 17 30449
= 30453 25
= 30449 1
* 64 17
spec 9991 17 9993
* 59 17
* 69 127
= 30459 1058
refl 30458
law 30461
subst 30460 59 64 10000 30462
= 1 30459
spec 84 17 10010
subst 30464 30458 30447 30465 30462
subst 30455 30458 30456 30463 30466
subst 30455 30456 30315 30457 30467
refl 30452
law 30469
subst 30454 30447 30315 30468 30470
+ 1 30449
= 30450 30472
refl 30448
law 30474
subst 30473 28214 5 24170 30475
subst 30451 30452 30445 30471 30476
spec 28245 1379 28246
subst 30444 30448 30445 30477 30478
subst 30444 30445 30316 30446 30479
= 29978 70
refl 490
law 30482
subst 30481 489 29994 30192 30483
subst 30441 30442 30316 30480 30484
refl 491
law 30486
subst 30440 490 30316 30485 30487
subst 30405 30406 30317 30439 30488
refl 492
law 30490
subst 30404 491 30317 30489 30491
subst 30314 30318 29987 30403 30492
refl 493
law 30494
subst 30313 492 29987 30493 30495
subst 29982 30295 30232 30312 30496
subst 29982 30232 29988 30294 30497
subst 29982 29988 495 30231 30498
gen 30499
gen 30500
gen 30501
mp 499 29977 30502
intro 30503
* 20434 5
* 25620 1
s 30506
= 30505 30507
imp 30508 89
all 30509
imp 30510 89
imp 30511 89
all 30512
imp 30513 89
= 58 282
imp 30515 89
all 30516
spec 26335 208 4447
spec 323 1 4447
mp 323 30518 30519
= 128 142
imp 30521 89
all 30522
imp 30523 89
spec 11608 127 11621
+ 208 5
= 30526 17
spec 508 5 4447
+ 6 17
= 30529 1
+ 51 13
+ 183 5
= 1 30532
= 30532 1
+ 8131 5
= 30535 1
+ 51 18
= 30537 319
refl 5860
law 30539
subst 30538 8 13 5924 30540
+ 8131 1
= 30542 5871
spec 8179 5 8180
spec 30543 1 30544
subst 30536 5860 30531 30541 30545
= 30532 13
= 183 1
spec 5922 51 5923
= 1 8297
= 8297 1
= 8304 208
refl 19130
law 30553
subst 30552 4730 5 17129 30554
addS 5 0
law 30556
subst 30551 19130 6 30555 30557
refl 19126
law 30559
subst 30550 19126 6 30558 30560
subst 30548 19126 8176 30549 30561
refl 7
law 30563
subst 30547 6 8176 30562 30564
subst 30534 8177 30531 30546 30565
subst 30533 7 30531 30566 30564
+ 319 5
spec 8179 1 8180
spec 8178 5 30569
= 30529 42
refl 30526
law 30572
subst 30571 208 319 19148 30573
subst 30530 30568 30531 30570 30574
subst 30530 30531 7 30567 30575
subst 30530 7 17 4447 30576
mp 30527 30528 30577
intro 30578
mp 510 30525 30579
mp 30524 30580 4447
mp 2304 30520 30581
* 26477 5
s 29900
= 30583 30584
imp 30585 89
all 30586
imp 30587 89
imp 30588 89
all 30589
imp 30590 89
* 20434 1
* 20433 20433
* 20433 30593
s 30594
= 30592 30595
imp 30596 89
all 30597
= 319 20433
imp 30599 89
all 30600
imp 30601 89
spec 434 467 4447
spec 12776 282 12777
mp 12766 30604 12779
mp 9744 30605 4447
mp 30602 30603 30606
* 650 777
s 30608
* 30609 5
s 29885
= 30610 30611
imp 30612 89
all 30613
imp 30614 89
imp 30615 89
all 30616
imp 30617 89
* 648 26476
* 19697 30619
+ 30620 5
* 26477 30621
= 30622 30584
imp 30623 89
all 30624
imp 30625 89
* 386 20433
* 16464 30627
+ 30628 1
spec 30616 30629 4447
* 20434 30629
* 25620 30628
s 30632
= 30631 30633
spec 30624 30628 4447
= 30622 1
* 20434 30628
+ 30637 30592
* 26477 30620
+ 30639 30583
= 30640 1
+ 30637 30595
* 26476 26476
* 26476 30643
s 30644
+ 30639 30645
= 30646 1
* 600 30628
s 30648
+ 30637 30649
* 8119 30620
s 30651
+ 30639 30652
= 30653 1
+ 20434 600
* 30655 30628
s 30656
+ 26477 8119
* 30658 30620
s 30659
* 1 30620
s 30661
= 30660 30662
= 1 25649
= 25649 1
+ 386 183
* 30666 599
s 30667
+ 648 386
* 30669 606
s 30670
= 30671 1
+ 20433 600
s 30673
= 1 30658
+ 26477 1
+ 26476 1
s 30677
= 30676 30678
spec 11 20433 4447
spec 30679 600 30680
refl 30655
law 30682
subst 30675 30655 30674 30681 30683
= 30671 208
* 30669 1
+ 658 391
= 30686 30687
+ 650 5
* 30689 1
+ 21487 59
= 30690 30691
all 30692
spec 80 386 4447
spec 30693 183 30694
spec 30688 599 30695
refl 30668
law 30697
subst 30685 30667 30673 30696 30698
subst 30672 30674 30655 30684 30699
s 8114
= 25649 30701
+ 386 17
s 30703
= 1 30669
addS 386 17
law 30706
refl 30666
law 30708
subst 30705 30666 30704 30707 30709
= 650 208
+ 648 127
= 1 30712
refl 30703
law 30714
subst 30713 30703 142 4447 30715
refl 648
law 30717
subst 30711 142 30703 30716 30718
subst 11506 30704 30666 30710 30719
refl 25620
law 30721
subst 30702 648 30666 30720 30722
subst 30665 30668 30655 30700 30723
subst 30664 25620 30655 30724 30722
refl 30657
law 30726
subst 30663 30655 25620 30725 30727
+ 30637 30648
s 30729
+ 30639 30651
s 30731
= 30732 208
= 1 30659
* 30658 1
* 26477 1
* 8119 1
+ 30736 30737
= 30735 30738
+ 30609 5
* 30740 1
* 30609 1
+ 30742 59
= 30741 30743
all 30744
spec 80 20434 4447
spec 30745 600 30746
spec 30739 30628 30747
refl 30656
law 30749
subst 30734 30656 30729 30748 30750
refl 30730
law 30752
subst 30733 30729 30656 30751 30753
addS 30637 30648
law 30755
subst 30654 30730 30657 30754 30756
subst 30654 30657 30633 30728 30757
+ 30639 208
= 30646 30759
= 1 30651
= 30651 1
* 183 16464
* 599 30627
* 30763 30764
* 606 30619
* 1 30766
= 30767 30644
* 386 19697
= 1 30769
= 30769 1
* 386 1737
* 648 20179
= 30773 658
refl 30772
law 30775
subst 30774 1737 599 4447 30776
+ 14411 9985
+ 9975 30778
+ 5 30779
= 1 30773
= 30773 1
+ 5 9975
* 7581 30783
* 7543 28775
= 30785 1
+ 30783 30778
+ 28775 1
+ 17 30043
= 30788 30789
spec 5951 9975 5952
spec 30790 30778 30791
* 51 30783
* 127 30783
+ 30793 30794
* 51 28775
* 142 28775
+ 30796 30797
= 30798 1
+ 30783 30794
+ 28775 30797
= 30801 30788
= 30797 1
+ 9985 14411
spec 19777 14411 19778
* 127 9975
+ 163 30806
* 142 2464
+ 161 30808
= 30809 1
+ 9985 30806
+ 2459 30808
= 30812 19775
= 30808 1
* 5 436
* 17 2336
= 30816 70
refl 30815
law 30818
subst 30817 436 2464 10494 30819
* 9985 17
spec 14477 17 14478
* 163 17
* 161 127
= 30824 1058
refl 30823
law 30826
subst 30825 163 9985 19781 30827
= 1 30824
spec 23710 17 23711
subst 30829 30823 30806 30830 30827
subst 30814 30823 30821 30828 30831
subst 30814 30821 30815 30822 30832
subst 30814 30815 14411 30820 30833
refl 30811
law 30835
subst 30813 30806 14411 30834 30836
+ 1 30808
= 30809 30838
refl 30807
law 30840
subst 30839 163 9985 19781 30841
subst 30810 30811 30804 30837 30842
* 142 25
+ 161 1428
= 30844 30845
* 282 8
+ 2210 1283
= 30847 30848
all 30849
spec 74 127 4447
spec 30850 5 30851
spec 30846 9975 30852
subst 30803 30807 30804 30843 30853
subst 30803 30804 30778 30805 30854
refl 30800
law 30856
subst 30802 30794 30778 30855 30857
+ 1 30797
= 30798 30859
= 30796 1
* 51 9975
+ 248 30862
+ 12004 29497
= 30864 1
+ 5 30862
+ 17 29497
= 30867 25
spec 56 9975 4447
refl 30866
law 30870
subst 30868 30862 9975 30869 30871
+ 1 29497
= 30864 30873
refl 30863
law 30875
subst 30874 248 5 19932 30876
subst 30865 30866 30783 30872 30877
spec 29517 9975 29518
subst 30861 30863 30783 30878 30879
refl 30795
law 30881
subst 30860 30793 30783 30880 30882
subst 30799 30800 30787 30858 30883
spec 19939 30783 19940
subst 30786 30795 30787 30884 30885
subst 30786 30787 30780 30792 30886
* 7581 1737
* 7543 20179
= 30889 19937
= 20179 1
* 8131 5
* 7581 17
= 30893 1
+ 248 69
+ 12004 436
= 30896 1
+ 5 69
+ 17 436
= 30899 25
refl 30898
law 30901
subst 30900 69 9975 14913 30902
= 30896 30343
refl 30895
law 30905
subst 30904 248 5 19932 30906
subst 30897 30898 30783 30903 30907
spec 8259 5 8265
subst 30894 30895 30783 30908 30909
= 20179 1379
refl 1737
law 30912
subst 30911 183 8131 8319 30913
subst 30891 30892 30783 30910 30914
refl 30888
law 30916
subst 30890 1737 30783 30915 30917
* 1 20179
= 30773 30919
subst 30920 386 7581 19957 30776
subst 30782 30888 30784 30918 30921
subst 30782 30784 30780 30887 30922
subst 30781 30772 30780 30923 30776
* 8131 19915
+ 17 2459
* 7581 30926
= 30927 1
+ 9975 14411
+ 19915 30929
+ 2464 30413
+ 30926 30931
= 30932 1
+ 9985 30929
+ 5 30934
+ 2459 30931
+ 17 30936
= 30937 25
= 30936 1
+ 9975 30804
+ 2459 30413
+ 2464 30941
= 30942 30043
refl 30940
law 30944
subst 30943 30804 30778 30805 30945
+ 2459 30043
+ 2464 19775
= 30947 30948
+ 884 8
+ 884 1
+ 5 30951
= 30950 30952
all 30953
spec 34 9985 4447
spec 30954 9975 30955
spec 30949 14411 30956
subst 30939 30940 30779 30946 30957
refl 30935
law 30959
subst 30938 30934 30779 30958 30960
+ 30926 1
+ 17 19775
= 30962 30963
spec 5951 9985 5952
spec 30964 30929 30965
subst 30933 30935 30780 30961 30966
* 51 19915
* 17 19915
+ 30968 30969
* 51 30926
* 127 30926
+ 30971 30972
= 30973 1
+ 19915 30969
+ 30926 30972
= 30976 30962
= 30972 1
+ 69 30449
* 127 2459
+ 436 30980
= 30981 1
+ 9975 30449
+ 2464 30980
= 30984 30043
= 30980 1
* 9975 127
spec 17337 127 17338
* 436 142
= 30989 3261
refl 30459
law 30991
subst 30990 69 9975 14913 30992
= 1 30989
spec 17347 127 17348
subst 30994 30459 30449 30995 30992
subst 30986 30459 30987 30993 30996
subst 30986 30987 14411 30988 30997
refl 30983
law 30999
subst 30985 30449 14411 30998 31000
+ 1 30980
= 30981 31002
refl 30979
law 31004
subst 31003 69 9975 14913 31005
subst 30982 30983 30929 31001 31006
* 127 25
+ 436 341
= 31008 31009
spec 8211 5 8212
spec 31010 9985 31011
subst 30978 30979 30929 31007 31012
refl 30975
law 31014
subst 30977 30969 30929 31013 31015
+ 1 30972
= 30973 31017
= 30971 1
+ 248 30132
* 51 2459
+ 12004 31021
= 31022 1
+ 5 30132
+ 17 31021
= 31025 25
spec 56 9985 4447
refl 31024
law 31028
subst 31026 30132 9985 31027 31029
+ 1 31021
= 31022 31031
refl 31020
law 31033
subst 31032 248 5 19932 31034
subst 31023 31024 19915 31030 31035
spec 29517 9985 29518
subst 31019 31020 19915 31036 31037
refl 30970
law 31039
subst 31018 30968 19915 31038 31040
subst 30974 30975 30930 31016 31041
spec 8259 19915 8265
subst 30928 30970 30930 31042 31043
subst 30928 30930 30780 30967 31044
* 8131 16464
* 7581 19697
= 31047 8257
refl 31046
law 31049
subst 31048 16464 19915 19961 31050
* 1 19697
= 30769 31052
refl 30763
law 31054
subst 31053 183 8131 8319 31055
subst 30771 31046 30925 31051 31056
subst 30771 30925 30780 31045 31057
subst 30771 30780 30772 30924 31058
subst 30771 30772 20433 30777 31059
subst 30770 30763 20433 31060 31055
* 26476 1
= 31062 30644
= 1 30766
= 30766 1
* 599 386
* 31066 20433
* 606 648
* 31068 26476
* 1 26476
= 31069 31070
spec 11467 386 11468
refl 31067
law 31073
subst 31071 31066 20433 31072 31074
= 1 31069
* 31068 1
* 606 658
= 31077 31078
spec 17243 386 17244
spec 31079 20433 31080
subst 31076 31067 30764 31081 31074
subst 31065 31067 30593 31075 31082
refl 30764
law 31084
subst 31064 30764 30593 31083 31085
refl 30594
law 31087
subst 31063 30593 30764 31086 31088
subst 30768 20433 30763 31061 31089
* 19697 1
* 8119 31091
* 30769 2601
= 31092 31093
* 25604 59
* 655 3753
= 31095 31096
all 31097
* 21499 59
* 1031 70
= 31099 31100
all 31101
all 31102
spec 442 183 4447
spec 31103 599 31104
spec 31098 16464 31105
spec 31094 30627 31106
subst 30762 30765 30594 31090 31107
refl 30648
law 31109
subst 30761 30648 30594 31108 31110
refl 30642
law 31112
subst 30760 30594 30648 31111 31113
subst 30647 30650 30633 30758 31114
+ 30639 1
= 30640 31116
refl 30638
law 31118
subst 31117 30592 30595 4447 31119
subst 30641 30642 30633 31115 31120
+ 30620 1
* 26477 31122
+ 30639 30736
= 31123 31124
* 30609 8
+ 30610 30742
= 31126 31127
all 31128
spec 74 20434 4447
spec 31129 30628 31130
spec 31125 1 31131
subst 30636 30638 30633 31121 31132
mp 30634 30635 31133
intro 31134
mp 30626 30630 31135
intro 31136
mp 30618 4447 31137
intro 31138
gen 31139
mp 30598 30607 31140
intro 31141
dne 31142
mp 30591 4447 31143
intro 31144
gen 31145
mp 30517 30582 31146
intro 31147
dne 31148
mp 30514 4447 31149
intro 31150
gen 31151
mp 465 4447 31152
intro 31153
dne 31154
intro 31155
intro 31156
intro 31157
intro 31158
gen 31159
gen 31160
gen 31161
gen 31162
mp 488 30504 31163
intro 31164
* 2336 69
= 31166 1
* 127 83
* 127 69
* 142 31169
= 31170 1
* 127 9990
* 161 163
= 1 31173
spec 23710 70 23711
refl 438
law 31176
subst 31174 438 31172 31175 31177
= 31170 1428
= 31169 1
* 17 163
= 1 31181
= 31181 1
= 31181 70
refl 9990
law 31185
subst 31184 70 1379 15023 31186
subst 31183 30447 30315 30468 31187
subst 31182 9990 30315 31188 31186
* 17 64
= 30806 1
= 30815 59
refl 2697
law 31193
subst 31192 69 9975 14913 31194
* 1379 5
spec 15389 5 15390
* 70 5
= 30823 1379
refl 31198
law 31200
subst 31199 70 1379 15023 31201
= 1 30823
spec 10007 5 15401
subst 31203 31198 31190 31204 31201
subst 31191 31198 31196 31202 31205
subst 31191 31196 2697 31197 31206
subst 31191 2697 30315 31195 31207
= 31169 341
refl 83
law 31210
subst 31209 59 64 10000 31211
subst 31180 31190 30315 31208 31212
subst 31180 30315 9990 31189 31213
refl 31168
law 31215
subst 31179 83 9990 31214 31216
subst 31171 31172 438 31178 31217
spec 29434 59 29435
subst 31167 31168 438 31218 31219
gen 31220
gen 31221
gen 31222
gen 31223
mp 443 31165 31224
intro 31225
* 17 29983
s 31227
= 1797 31228
imp 31229 89
all 31230
imp 31231 89
s 59
* 6 31233
= 31234 429
spec 31230 31233 4447
s 64
* 208 31237
* 1 1
* 1 31239
s 31240
= 31238 31241
* 6 5
s 31243
* 10316 31244
= 31245 1
+ 31239 31240
+ 31239 31247
+ 31239 31248
+ 1 31249
+ 1 31250
+ 1 31251
+ 51 31252
+ 51 31253
* 208 208
* 208 31255
s 31256
* 6 6
* 6 31258
s 31259
= 1 31260
= 31260 1
+ 31253 51
+ 427 428
+ 427 31264
+ 427 31265
+ 5 31266
+ 5 31267
+ 5 31268
+ 51 31269
+ 31270 51
= 31271 1
+ 31252 51
+ 51 31273
+ 31269 51
+ 51 31275
= 31276 319
= 31275 1
+ 51 31251
+ 1 31279
spec 5861 31251 5863
+ 31251 51
+ 1 31282
+ 31268 51
+ 5 31284
= 31285 8
= 31284 1
+ 51 31250
+ 1 31288
spec 5861 31250 5863
+ 31250 51
+ 1 31291
+ 31267 51
+ 5 31293
= 31294 8
= 31293 1
+ 51 31249
+ 1 31297
spec 5861 31249 5863
+ 31249 51
+ 1 31300
+ 31266 51
+ 5 31302
= 31303 8
= 31302 1
+ 51 31248
+ 31239 31306
+ 427 319
+ 427 1
+ 51 31309
= 31308 31310
+ 29983 8
+ 29983 1
+ 5 31313
= 31312 31314
all 31315
spec 34 31239 4447
spec 31316 51 31317
spec 31311 31248 31318
+ 31248 51
+ 31239 31320
+ 31265 51
+ 427 31322
= 31323 31309
= 31322 1
+ 51 31247
+ 31239 31326
spec 31311 31247 31318
+ 31247 51
+ 31239 31329
+ 31264 51
+ 427 31331
= 31332 31309
= 31331 1
+ 51 31240
+ 31239 31335
spec 31311 31240 31318
+ 31240 51
+ 31239 31338
+ 428 51
+ 427 31340
= 31341 31309
+ 428 1
+ 1 428
= 31343 31344
spec 15 31240 4447
spec 31345 51 31346
refl 31339
law 31348
subst 31342 31338 31335 31347 31349
+ 31264 1
+ 427 31343
= 31351 31352
+ 29983 5
+ 31354 1
= 31355 31312
all 31356
spec 23 31239 4447
spec 31357 31240 31358
spec 31353 51 31359
subst 31334 31339 31336 31350 31360
subst 31334 31336 31326 31337 31361
refl 31330
law 31363
subst 31333 31329 31326 31362 31364
+ 31265 1
+ 427 31351
= 31366 31367
spec 31357 31247 31358
spec 31368 51 31369
subst 31325 31330 31327 31365 31370
subst 31325 31327 31306 31328 31371
refl 31321
law 31373
subst 31324 31320 31306 31372 31374
+ 31266 1
+ 427 31366
= 31376 31377
spec 31357 31248 31358
spec 31378 51 31379
subst 31305 31321 31307 31375 31380
subst 31305 31307 31297 31319 31381
refl 31301
law 31383
subst 31304 31300 31297 31382 31384
+ 31267 1
+ 5 31376
= 31386 31387
spec 22 31249 5885
spec 31388 51 31389
subst 31296 31301 31298 31385 31390
subst 31296 31298 31288 31299 31391
refl 31292
law 31393
subst 31295 31291 31288 31392 31394
+ 31268 1
+ 5 31386
= 31396 31397
spec 22 31250 5885
spec 31398 51 31399
subst 31287 31292 31289 31395 31400
subst 31287 31289 31279 31290 31401
refl 31283
law 31403
subst 31286 31282 31279 31402 31404
+ 31269 1
+ 5 31396
= 31406 31407
spec 22 31251 5885
spec 31408 51 31409
subst 31278 31283 31280 31405 31410
subst 31278 31280 31253 31281 31411
refl 31274
law 31413
subst 31277 31273 31253 31412 31414
+ 31270 1
+ 51 31406
= 31416 31417
spec 8179 31252 8180
spec 31418 51 31419
subst 31272 31274 31254 31415 31420
s 31253
= 1 31271
+ 31253 0
s 31424
+ 31270 0
s 31426
= 31427 208
add0 31253
law 31429
refl 31425
law 31431
subst 31428 31424 31253 31430 31432
addS 31253 0
law 31434
subst 31272 31425 31422 31433 31435
refl 31263
law 31437
subst 31423 31263 31422 31436 31438
= 31260 208
= 31259 1
+ 1 31239
+ 1 31442
+ 51 31443
* 319 31444
+ 5 427
+ 5 31446
+ 51 31447
* 8176 31448
= 31449 1
+ 1 31248
+ 31444 31451
+ 5 31265
+ 31448 31453
= 31454 1
+ 31443 31451
+ 51 31456
+ 31447 31453
+ 51 31458
= 31459 319
= 31458 1
+ 31442 31451
+ 1 31462
+ 31446 31453
+ 5 31464
= 31465 8
= 31464 1
+ 31239 31451
+ 1 31468
+ 427 31453
+ 5 31470
= 31471 8
+ 427 8
+ 5 31309
= 31473 31474
spec 31316 1 31317
spec 31475 31248 31476
refl 31469
law 31478
subst 31472 31468 31250 31477 31479
+ 31446 1
= 31481 31474
spec 22 31239 5885
spec 31482 31451 31483
subst 31467 31469 31251 31480 31484
refl 31463
law 31486
subst 31466 31462 31251 31485 31487
+ 31447 1
+ 5 31481
= 31489 31490
spec 22 31442 5885
spec 31491 31451 31492
subst 31461 31463 31252 31488 31493
refl 31457
law 31495
subst 31460 31456 31252 31494 31496
+ 31448 1
+ 51 31489
= 31498 31499
spec 8179 31443 8180
spec 31500 31451 31501
subst 31455 31457 31253 31497 31502
* 51 31444
* 1 31444
+ 31504 31505
* 51 31448
* 5 31448
+ 31507 31508
= 31509 1
+ 31444 31505
+ 31448 31508
= 31512 31498
= 31508 1
* 1 31443
+ 52 31515
* 5 31447
+ 28214 31517
= 31518 1
+ 1 31515
+ 5 31517
= 31521 8
= 31517 1
* 1 31442
+ 31239 31524
* 5 31446
+ 427 31526
= 31527 31309
* 5 8
+ 427 59
= 31529 31530
spec 73 1 28266
spec 31531 31239 31532
refl 31525
law 31534
subst 31528 31524 31247 31533 31535
spec 31531 31442 31532
subst 31523 31525 31248 31536 31537
refl 31520
law 31539
subst 31522 31515 31248 31538 31540
+ 1 31517
= 31518 31542
refl 31516
law 31544
subst 31543 52 1 28274 31545
subst 31519 31520 31451 31541 31546
spec 28281 31443 28282
subst 31514 31516 31451 31547 31548
refl 31511
law 31550
subst 31513 31505 31451 31549 31551
+ 1 31508
= 31509 31553
= 31507 1
* 51 31443
+ 8222 31556
* 51 31447
+ 8222 31558
= 31559 1
+ 51 31556
+ 51 31558
= 31562 319
= 31558 1
* 51 31442
+ 55 31565
* 51 31446
+ 248 31567
= 31568 1
+ 1 31565
+ 5 31567
= 31571 8
= 31567 1
* 51 31239
+ 55 31574
* 51 427
+ 248 31576
= 31577 1
+ 1 31574
+ 5 31576
= 31580 8
spec 56 31239 4447
refl 31579
law 31583
subst 31581 31574 31239 31582 31584
+ 1 31576
= 31577 31586
refl 31575
law 31588
subst 31587 55 1 8881 31589
subst 31578 31579 31442 31585 31590
spec 8248 1 8249
spec 8247 31239 31592
subst 31573 31575 31442 31591 31593
refl 31570
law 31595
subst 31572 31565 31442 31594 31596
+ 1 31567
= 31568 31598
refl 31566
law 31600
subst 31599 55 1 8881 31601
subst 31569 31570 31443 31597 31602
spec 8247 31442 31592
subst 31564 31566 31443 31603 31604
refl 31561
law 31606
subst 31563 31556 31443 31605 31607
+ 1 31558
= 31559 31609
refl 31557
law 31611
subst 31610 8222 51 8237 31612
subst 31560 31561 31444 31608 31613
spec 8244 31443 8250
subst 31555 31557 31444 31614 31615
refl 31506
law 31617
subst 31554 31504 31444 31616 31618
subst 31510 31511 31452 31552 31619
spec 8263 1 8264
spec 8262 31444 31621
subst 31450 31506 31452 31620 31622
subst 31450 31452 31253 31503 31623
* 319 31255
* 8176 31258
= 31626 8260
= 31258 1
* 319 319
* 8176 8176
= 31630 1
+ 319 31442
spec 8178 31442 30569
* 1 319
+ 8242 31634
* 51 8176
* 5 8176
+ 31636 31637
= 31638 1
+ 319 31634
+ 8176 31637
= 31641 8177
= 31637 1
+ 52 31239
+ 28214 427
+ 1 427
= 31645 31646
refl 31644
law 31648
subst 31647 52 1 28274 31649
spec 28281 1 28282
subst 31643 31644 31442 31650 31651
refl 31640
law 31653
subst 31642 31634 31442 31652 31654
+ 1 31637
= 31638 31656
= 31636 1
+ 8222 248
= 31659 1
+ 51 55
+ 51 248
= 31662 319
refl 31661
law 31664
subst 31663 55 1 8881 31665
+ 1 248
= 31659 31667
refl 8243
law 31669
subst 31668 8222 51 8237 31670
subst 31660 31661 319 31666 31671
spec 8244 1 8250
subst 31658 8243 319 31672 31673
refl 31635
law 31675
subst 31657 8242 319 31674 31676
subst 31639 31640 31632 31655 31677
spec 8262 319 31621
subst 31631 31635 31632 31678 31679
subst 31631 31632 31444 31633 31680
* 319 208
* 8176 6
= 31683 8260
refl 31682
law 31685
subst 31684 208 319 19148 31686
* 1 6
= 31258 31688
refl 31255
law 31690
subst 31689 208 319 19148 31691
subst 31628 31682 31629 31687 31692
subst 31628 31629 31444 31681 31693
refl 31625
law 31695
subst 31627 31255 31444 31694 31696
* 1 31258
= 31259 31698
refl 31256
law 31700
subst 31699 208 319 19148 31701
subst 31441 31625 31445 31697 31702
subst 31441 31445 31253 31624 31703
refl 31257
law 31705
subst 31440 31256 31253 31704 31706
subst 31262 31422 31263 31439 31707
subst 31262 31263 31254 31421 31708
subst 31261 31257 31254 31709 31706
+ 51 319
+ 51 31442
* 31711 31712
+ 51 8176
+ 51 31446
* 31714 31715
= 31716 1
+ 1 31451
+ 51 31718
+ 31712 31719
+ 5 31453
+ 51 31721
+ 31715 31722
= 31723 1
+ 31442 31719
+ 51 31725
+ 31446 31722
+ 51 31727
= 31728 319
= 31727 1
+ 31239 31719
+ 1 31731
+ 427 31722
+ 5 31733
= 31734 8
= 31733 1
+ 31239 31718
+ 51 31737
+ 427 31721
+ 51 31739
= 31740 319
= 31739 1
spec 31475 31451 31476
subst 31742 31469 31251 31480 31743
refl 31738
law 31745
subst 31741 31737 31251 31744 31746
spec 31311 31718 31318
subst 31736 31738 31279 31747 31748
refl 31732
law 31750
subst 31735 31731 31279 31749 31751
spec 31482 31719 31483
subst 31730 31732 31280 31752 31753
subst 31730 31280 31253 31281 31754
refl 31726
law 31756
subst 31729 31725 31253 31755 31757
+ 31715 1
+ 51 31481
= 31759 31760
spec 8179 31442 8180
spec 31761 31719 31762
subst 31724 31726 31254 31758 31763
* 51 31712
* 319 31712
+ 31765 31766
* 51 31715
* 8176 31715
+ 31768 31769
= 31770 1
+ 31712 31766
+ 31715 31769
= 31773 31759
= 31769 1
+ 1 31247
+ 31712 31776
+ 5 31264
+ 31715 31778
= 31779 1
+ 31442 31776
+ 51 31781
+ 31446 31778
+ 51 31783
= 31784 319
= 31783 1
+ 31239 31776
+ 1 31787
+ 427 31778
+ 5 31789
= 31790 8
spec 31475 31247 31476
refl 31788
law 31793
subst 31791 31787 31451 31792 31794
spec 31482 31776 31483
subst 31786 31788 31718 31795 31796
refl 31782
law 31798
subst 31785 31781 31718 31797 31799
spec 31761 31776 31762
subst 31780 31782 31719 31800 31801
* 1 31712
+ 31765 31803
* 5 31715
+ 31768 31805
= 31806 1
+ 31712 31803
+ 31715 31805
= 31809 31759
= 31805 1
+ 52 31524
+ 28214 31526
= 31813 1
+ 1 31524
+ 5 31526
= 31816 8
refl 31815
law 31818
subst 31817 31524 31247 31533 31819
+ 1 31526
= 31813 31821
refl 31812
law 31823
subst 31822 52 1 28274 31824
subst 31814 31815 31776 31820 31825
spec 28281 31442 28282
subst 31811 31812 31776 31826 31827
refl 31808
law 31829
subst 31810 31803 31776 31828 31830
+ 1 31805
= 31806 31832
= 31768 1
+ 8222 31565
+ 8222 31567
= 31836 1
+ 51 31565
+ 51 31567
= 31839 319
refl 31838
law 31841
subst 31840 31565 31442 31594 31842
= 31836 31598
refl 31835
law 31845
subst 31844 8222 51 8237 31846
subst 31837 31838 31712 31843 31847
spec 8244 31442 8250
subst 31834 31835 31712 31848 31849
refl 31804
law 31851
subst 31833 31765 31712 31850 31852
subst 31807 31808 31777 31831 31853
spec 8262 31712 31621
subst 31775 31804 31777 31854 31855
subst 31775 31777 31719 31802 31856
refl 31772
law 31858
subst 31774 31766 31719 31857 31859
+ 1 31769
= 31770 31861
refl 31767
law 31863
subst 31862 31765 31712 31850 31864
subst 31771 31772 31720 31860 31865
* 31714 1
+ 55 8260
= 31867 31868
spec 8263 319 8264
spec 31869 31712 31870
subst 31717 31767 31720 31866 31871
subst 31717 31720 31254 31764 31872
* 208 1
s 31874
* 31711 31875
* 31714 31244
= 31877 31867
= 31244 1
+ 31442 51
+ 31446 51
= 31881 1
+ 51 31239
+ 1 31883
spec 5861 31239 5863
+ 31239 51
+ 1 31886
+ 427 51
+ 5 31888
= 31889 8
= 31309 31646
spec 15 31239 4447
spec 31891 51 31892
refl 31887
law 31894
subst 31890 31886 31883 31893 31895
spec 31482 51 31483
subst 31882 31887 31884 31896 31897
subst 31882 31884 31712 31885 31898
s 31442
= 1 31881
+ 31442 0
s 31902
+ 31446 0
s 31904
= 31905 208
add0 31442
law 31907
refl 31903
law 31909
subst 31906 31902 31442 31908 31910
addS 31442 0
law 31912
subst 31882 31903 31900 31911 31913
refl 31880
law 31915
subst 31901 31880 31900 31914 31916
= 31244 208
= 31243 1
* 319 1
* 8176 5
= 31921 1
+ 55 31239
+ 248 427
= 31924 31646
refl 31923
law 31926
subst 31925 55 1 8881 31927
spec 8262 1 31621
subst 31922 31923 31442 31928 31929
= 31243 64
refl 31874
law 31932
subst 31931 208 319 19148 31933
subst 31919 31920 31442 31930 31934
refl 31875
law 31936
subst 31918 31874 31442 31935 31937
subst 31879 31900 31880 31917 31938
subst 31879 31880 31712 31899 31939
refl 31876
law 31941
subst 31878 31875 31712 31940 31942
* 1 31244
= 31245 31944
s 208
= 10316 1
+ 319 51
+ 8176 51
= 31949 1
+ 51 3469
+ 51 19126
= 31952 319
refl 31951
law 31954
subst 31953 3469 319 19125 31955
spec 8178 51 30569
subst 31950 31951 31711 31956 31957
s 319
= 1 31949
+ 319 0
s 31961
+ 8176 0
s 31963
= 31964 208
add0 319
law 31966
refl 31962
law 31968
subst 31965 31961 319 31967 31969
addS 319 0
law 31971
subst 31950 31962 31959 31970 31972
refl 31948
law 31974
subst 31960 31948 31959 31973 31975
= 10316 208
refl 31946
law 31978
subst 31977 208 319 19148 31979
subst 31947 31959 31948 31976 31980
subst 31947 31948 31711 31958 31981
* 31946 31875
refl 31983
law 31984
subst 31945 31946 31711 31982 31985
subst 31246 31876 31713 31943 31986
subst 31246 31713 31254 31873 31987
subst 31246 31254 31257 31710 31988
subst 31242 208 5 18530 31989
mp 31235 31236 31990
intro 31991
mp 31232 4447 31992
intro 31993
gen 31994
mp 211 18523 31995
intro 31996
dne 31997
intro 31998
gen 31999
mp 435 31226 32000
intro 32001
spec 213 1 4447
mp 207 32003 11666
intro 32004
gen 32005
mp 426 32002 32006
intro 32007
imp 413 89
all 32009
= 26865 17
imp 32011 89
all 32012
imp 32013 89
imp 32014 89
imp 703 32015
imp 32016 89
imp 32017 89
all 32018
imp 32019 89
* 208 5
spec 403 32021 4447
spec 32020 17 32022
imp 711 89
all 32024
imp 32025 89
spec 32024 1 4447
imp 26872 711
* 468 1
+ 32029 5
= 32030 599
imp 32031 89
all 32032
imp 32033 89
imp 32034 89
imp 20144 32035
imp 32036 89
imp 32037 20153
all 32038
= 406 606
imp 32040 89
all 32041
imp 32042 89
imp 32043 89
imp 272 32044
imp 32045 89
= 606 274
imp 32047 89
all 32048
imp 32049 89
imp 32050 89
imp 272 32051
imp 32052 89
imp 32046 32053
all 32054
all 32055
spec 417 127 4447
spec 32056 17 32057
spec 32039 5 32058
spec 32028 1 32059
mp 413 32060 4447
mp 281 32027 32061
intro 32062
mp 32026 4447 32063
intro 32064
gen 32065
mp 32010 32023 32066
intro 32067
dne 32068
gen 32069
gen 32070
gen 32071
mp 424 32008 32072
intro 32073
mp 412 4447 27011
intro 32075
dne 32076
mp 272 4447 32077
mp 410 4447 4447
intro 32079
intro 32080
mp 412 4447 32081
intro 32082
dne 32083
spec 551 1 4447
= 1 27024
subst 32086 406 142 4447 27032
subst 4900 406 274 27033 32087
mp 275 32085 32088
intro 32089
mp 553 4447 32090
intro 32091
gen 32092
mp 409 32084 32093
intro 32094
dne 32095
mp 278 32078 32096
intro 32097
intro 32098
gen 32099
gen 32100
gen 32101
gen 32102
mp 418 32074 32103
intro 32104
= 392 183
imp 32106 89
all 32107
imp 32108 89
imp 32109 89
imp 390 32110
imp 32111 89
imp 32112 89
all 32113
imp 32114 89
imp 402 32115
all 32116
= 18535 0
imp 32118 89
all 32119
imp 32120 89
imp 32121 89
imp 18534 32122
imp 32123 89
imp 32124 89
all 32125
imp 32126 89
ind 402
+ 58 0
= 32129 0
imp 32130 89
all 32131
imp 32132 89
imp 32133 89
imp 323 32134
imp 32135 89
spec 32125 0 4447
mp 323 4447 30519
* 208 0
+ 32139 0
= 32140 0
spec 32131 0 4447
* 6 0
+ 32143 0
= 32144 1
mul0 208
law 32146
add0 32139
law 32148
subst 32145 32139 0 32147 32149
mp 32141 32142 32150
intro 32151
mp 32133 32138 32152
intro 32153
mp 32136 32137 32154
intro 32155
mp 32127 32128 32156
+ 658 5
= 32158 386
imp 32159 89
all 32160
imp 32161 89
imp 32162 89
imp 15561 32163
imp 32164 89
imp 32165 89
all 32166
imp 32167 89
mp 396 4447 4447
intro 32169
intro 32170
mp 398 4447 32171
intro 32172
dne 32173
+ 21487 5
= 32175 648
imp 32176 89
all 32177
imp 32178 89
imp 32179 89
imp 18561 32180
imp 32181 89
imp 32182 89
all 32183
imp 32184 89
= 6 386
imp 32186 89
= 20376 648
imp 32188 89
all 32189
imp 32190 89
+ 658 183
= 32192 386
imp 32193 89
all 32194
imp 32195 89
imp 32196 89
imp 32191 32197
imp 32198 89
spec 32183 6 4447
imp 30548 89
= 20382 5
imp 32202 89
all 32203
imp 32204 89
imp 32201 32205
imp 11616 32206
spec 225 6 4447
spec 32207 386 32208
mp 26238 32209 4447
mp 32187 32210 4447
mp 32191 4447 32211
+ 391 6
= 32213 183
spec 32194 1 4447
+ 655 183
= 32216 1
s 392
s 27054
= 32219 208
refl 32218
law 32221
subst 32220 392 17 4447 32222
addS 391 5
law 32224
subst 32217 32218 183 32223 32225
mp 32214 32215 32226
intro 32227
mp 32196 32212 32228
intro 32229
mp 32199 32200 32230
intro 32231
mp 32185 4447 32232
intro 32233
+ 658 0
= 32235 386
imp 32236 89
all 32237
imp 32238 89
imp 32239 89
imp 12770 32240
imp 32241 89
spec 32183 0 4447
spec 323 127 4447
mp 12770 4447 32244
* 386 208
+ 32246 0
= 32247 183
spec 32237 208 4447
+ 27473 0
= 32250 1
+ 391 386
= 27319 1
+ 64 1
+ 64 183
= 32254 32255
= 1 648
= 1 183
refl 6
law 32259
subst 32258 6 386 4447 32260
refl 386
law 32262
subst 32257 386 6 32261 32263
+ 58 6
refl 32265
law 32266
subst 32256 6 386 32264 32267
subst 32253 32213 183 32226 32268
mulS 386 1
law 32270
add0 32246
law 32272
subst 32251 32246 32252 32271 32273
subst 32251 32252 183 32269 32274
mp 32248 32249 32275
intro 32276
mp 32239 32245 32277
intro 32278
mp 32242 32243 32279
intro 32280
mp 32185 4447 32281
intro 32282
mp 32187 32234 32283
intro 32284
dne 32285
mp 32185 4447 32286
intro 32287
gen 32288
mp 395 32174 32289
intro 32290
dne 32291
intro 32292
mp 398 4447 27211
intro 32294
dne 32295
mp 390 32293 32296
mp 32168 4447 32297
intro 32298
gen 32299
mp 401 4447 32300
intro 32301
dne 32302
intro 32303
gen 32304
mp 32117 32157 32305
gen 32306
mp 404 32105 32307
intro 32308
= 8 386
imp 32310 89
all 32311
imp 32312 89
imp 32313 371
imp 332 32314
all 32315
imp 32316 375
imp 32317 89
imp 32318 89
imp 332 32319
imp 32320 89
imp 32321 89
all 32322
imp 32323 89
imp 383 32324
all 32325
imp 2099 371
imp 332 32327
all 32328
imp 32329 215
imp 32330 89
imp 32331 89
imp 332 32332
imp 32333 89
imp 32334 89
all 32335
imp 32336 89
ind 383
= 59 183
imp 32339 89
all 32340
imp 32341 89
imp 2099 32342
imp 332 32343
all 32344
imp 117 89
imp 32345 32346
imp 32347 89
imp 32348 89
imp 323 32349
imp 32350 89
spec 32335 208 4447
= 319 0
imp 32353 89
all 32354
imp 32355 89
spec 196 0 4447
spec 6634 1 6635
spec 6633 0 32358
mp 332 32359 4447
mp 2099 32360 4447
mp 32356 32357 32361
intro 32362
dne 32363
intro 32364
intro 32365
gen 32366
mp 32345 4447 32367
mp 117 32368 26847
intro 32369
mp 32348 32138 32370
intro 32371
mp 32351 32352 32372
intro 32373
mp 32337 32338 32374
= 8 648
imp 32376 89
all 32377
imp 32378 89
imp 32379 371
imp 332 32380
all 32381
imp 722 89
imp 32382 32383
imp 32384 89
imp 32385 89
imp 332 32386
imp 32387 89
imp 32388 89
all 32389
imp 32390 89
* 5 183
= 319 32392
imp 32393 89
all 32394
imp 32395 89
* 17 386
= 59 32397
imp 32398 89
all 32399
imp 32400 89
imp 32313 32401
imp 332 32402
all 32403
= 128 32392
imp 32405 89
all 32406
imp 32407 89
imp 32408 89
imp 32404 32409
imp 32410 89
imp 32411 89
imp 32396 32412
imp 32413 89
spec 32389 31688 4447
spec 338 6 10287
mp 332 32416 4447
spec 323 5 4447
mp 16726 32417 32418
mp 32396 4447 32419
imp 32258 89
spec 14924 183 14926
imp 451 503
imp 332 32423
spec 32424 1 4447
mp 332 32425 4447
spec 354 17 15562
spec 224 183 27568
mp 32313 32428 4447
mp 32421 32429 4447
mp 390 32427 32430
mp 367 32426 32431
mp 371 32422 32432
mp 32401 4447 32433
intro 32434
= 64 32392
spec 32399 5 4447
= 1379 32397
subst 3608 1 183 4447 7530
* 1 386
= 391 32440
spec 66 183 4447
spec 32441 5 32442
subst 32438 183 1 32439 32443
mp 32436 32437 32444
intro 32445
mp 32401 4447 32446
intro 32447
mp 32421 32435 32448
intro 32449
dne 32450
intro 32451
intro 32452
gen 32453
mp 32404 4447 32454
= 8 32392
imp 32456 89
all 32457
imp 32458 89
spec 11708 1 11709
spec 27712 31688 32460
mp 136 32461 4447
spec 362 1 4447
spec 361 6 32463
mp 16726 32464 32418
mp 32459 32462 32465
mp 32408 32455 32466
intro 32467
mp 32411 32420 32468
intro 32469
mp 32414 32415 32470
intro 32471
intro 32472
mp 136 4447 4447
intro 32474
intro 32475
mp 376 4447 32476
intro 32477
dne 32478
mp 136 32473 32479
intro 32480
mp 374 4447 4447
intro 32482
intro 32483
mp 376 4447 32484
intro 32485
dne 32486
mp 374 32481 32487
intro 32488
mp 377 4447 4447
intro 32490
intro 32491
mp 379 4447 32492
intro 32493
dne 32494
mp 377 32489 32495
intro 32496
mp 379 4447 26204
intro 32498
dne 32499
mp 332 32497 32500
intro 32501
mp 380 32502 4447
mp 32391 4447 32503
intro 32504
gen 32505
mp 382 4447 32506
intro 32507
dne 32508
intro 32509
gen 32510
mp 32326 32375 32511
gen 32512
mp 385 32309 32513
intro 32514
+ 8195 1
= 32516 69
imp 32517 89
all 32518
imp 32519 89
= 25 8195
imp 32521 89
all 32522
imp 32523 89
= 128 8197
imp 32525 89
all 32526
imp 32527 89
+ 8197 1
= 32529 5
imp 32530 89
all 32531
imp 32532 89
imp 32533 136
imp 32528 32534
spec 27713 28214 27714
spec 32535 59 32536
= 5 28214
spec 27571 28214 27572
= 1 8195
refl 28214
law 32541
subst 32540 28214 5 24170 32542
mp 32538 32539 32543
mp 32524 32537 32544
= 32529 163
imp 32546 89
all 32547
imp 32548 89
imp 332 32549
imp 15446 32550
= 162 2242
imp 32552 89
all 32553
imp 32554 89
imp 123 32555
imp 27757 32556
all 32557
= 15999 163
imp 32559 89
all 32560
imp 32561 89
imp 123 32562
imp 16423 32563
all 32564
all 32565
spec 172 5 4447
spec 32566 5 32567
spec 32558 51 32568
spec 32551 1 32569
mp 15443 32570 15468
mp 332 32571 4447
mp 32520 32545 32572
intro 32573
gen 32574
gen 32575
mp 363 32515 32576
intro 32577
+ 8297 1
= 32579 19126
imp 32580 89
all 32581
imp 32582 89
= 8388 18
imp 32584 89
all 32585
imp 32586 89
imp 32587 1329
all 32588
spec 181 5 4447
spec 32589 1 32590
spec 179 51 32591
= 184 19126
imp 32593 89
all 32594
imp 32595 89
= 32579 183
imp 32597 89
all 32598
imp 32599 89
+ 7363 1
= 32601 386
imp 32602 89
all 32603
imp 32604 89
= 32601 5
imp 32606 89
all 32607
imp 32608 89
imp 11616 32609
imp 32605 32610
+ 7532 1
= 32612 17
imp 32613 89
all 32614
imp 32615 89
= 32612 5
imp 32617 89
all 32618
imp 32619 89
imp 123 32620
imp 32616 32621
all 32622
spec 140 19126 4447
spec 32623 6 32624
spec 32611 3469 32625
= 19126 6
imp 30551 32609
spec 125 19126 4447
spec 32628 6 32629
subst 32258 6 8176 30562 32260
subst 30551 8176 6 32631 30549
mp 32627 32630 32632
mp 32600 32626 32633
= 7 19126
imp 32635 89
all 32636
imp 32637 89
imp 201 11616
imp 16439 32639
spec 21161 208 21162
spec 32640 3469 32641
mp 188 32642 4447
= 208 3469
spec 19119 3469 19120
subst 19127 3469 319 19125 19139
subst 19118 319 3469 32646 19148
mp 32644 32645 32647
mp 32638 32643 32648
mp 32596 32634 32649
mp 32583 32592 32650
intro 32651
gen 32652
gen 32653
mp 356 32578 32654
intro 32655
= 1428 436
imp 32657 89
all 32658
imp 32659 89
* 127 64
= 32661 69
spec 32658 64 4447
* 142 9975
= 32664 1
* 341 5
* 2242 17
= 32667 1379
refl 32666
law 32669
subst 32668 341 17 4447 32670
= 1 32667
spec 14460 5 14466
subst 32672 32666 32661 32673 32670
subst 32665 32666 69 32671 32674
mp 32662 32663 32675
intro 32676
mp 32660 4447 32677
intro 32678
gen 32679
mp 344 4447 32680
intro 32681
dne 32682
intro 32683
gen 32684
gen 32685
gen 32686
mp 353 32656 32687
intro 32688
+ 8222 1
= 32690 69
imp 32691 89
all 32692
imp 32693 89
= 319 8222
imp 32695 89
all 32696
imp 32697 89
= 32690 5
imp 32699 89
all 32700
imp 32701 89
imp 32702 332
imp 32698 32703
spec 6634 8222 6635
spec 32704 59 32705
= 51 8222
= 51 1
imp 32708 332
spec 125 51 4447
spec 32709 8222 32710
= 1 8222
refl 8222
law 32713
subst 32712 8222 51 8237 32714
mp 32707 32711 32715
mp 32698 32706 32716
= 32690 163
imp 32718 89
all 32719
imp 32720 89
imp 332 32721
imp 580 32722
= 27764 2242
imp 32724 89
all 32725
imp 32726 89
imp 123 32727
imp 447 32728
all 32729
spec 27779 5 27780
spec 32730 51 32731
spec 32723 1 32732
mp 328 32733 4447
mp 332 32734 4447
mp 32694 32717 32735
intro 32736
intro 32737
gen 32738
gen 32739
mp 340 32689 32740
intro 32741
gen 16732
mp 324 32742 32743
intro 32744
s 9979
+ 32746 1
= 32747 288
imp 32748 89
all 32749
imp 32750 89
+ 293 9979
= 51 32752
imp 32753 89
all 32754
imp 32755 89
imp 32756 89
imp 32751 32757
imp 32758 89
imp 20995 32759
imp 266 32760
all 32761
all 32762
imp 32763 21007
imp 32764 89
imp 32765 89
imp 20988 32766
imp 32767 89
imp 32768 89
all 32769
imp 32770 89
spec 315 51 4447
+ 19787 1
= 32773 21047
imp 32774 89
all 32775
imp 32776 89
+ 21052 9985
= 51 32778
imp 32779 89
all 32780
imp 32781 89
imp 32782 89
imp 32777 32783
imp 32784 89
imp 21045 32785
imp 266 32786
all 32787
all 32788
imp 32789 21065
imp 32790 89
imp 32791 89
imp 21030 32792
imp 32793 89
spec 32769 51 4447
mp 32789 4447 21174
mp 21030 32796 21138
intro 32797
mp 32791 21139 32798
intro 32799
mp 32794 32795 32800
intro 32801
mp 32771 32772 32802
intro 32803
gen 32804
mp 318 32745 32805
intro 32806
imp 132 89
= 236 235
= 235 23676
imp 32810 15611
imp 30524 32811
= 23676 236
imp 32813 1610
imp 1329 32814
all 32815
spec 241 5 4447
spec 32816 17 32817
spec 32812 1 32818
imp 32383 451
spec 221 17 4447
spec 32820 5 32821
mp 32808 32822 4447
mp 462 32819 32823
* 127 6
= 1 32825
refl 235
law 32827
subst 32826 235 236 4447 32828
mp 32809 32824 32829
subst 2003 5 17 32830 7360
mp 37 4447 32831
intro 32832
= 23676 235
imp 32834 10670
imp 147 32835
* 142 208
= 32837 236
imp 32838 11908
imp 11701 32839
all 32840
spec 241 17 4447
spec 32841 5 32842
spec 32836 1 32843
mp 132 32844 4447
mp 237 32845 4447
mp 37 4447 32846
intro 32847
mp 32808 32833 32848
intro 32849
dne 32850
intro 32851
gen 32852
gen 32853
gen 32854
mp 245 32807 32855
intro 32856
= 31688 0
= 142 143
= 1 11509
refl 8305
law 32861
subst 32860 8305 127 15948 32862
subst 32859 0 1 11664 32863
subst 10671 128 17 4447 32864
intro 32865
= 32254 0
= 28807 0
imp 32868 206
spec 233 64 4447
spec 32869 1 32870
+ 9975 5
= 32872 1
= 1 32392
mulS 1 5
law 32875
refl 31688
law 32877
subst 32874 31688 32254 32876 32878
subst 32873 31688 0 4447 32879
mp 32867 32871 32880
mp 206 32866 32881
intro 32882
+ 32825 31688
+ 32825 0
= 32884 32885
+ 1 32392
= 32887 4723
= 32392 0
imp 32888 32889
+ 1 32397
= 32891 13
= 32397 5
imp 32892 32893
all 32894
spec 46 31688 4447
spec 32895 0 32896
spec 32890 32825 32897
* 142 183
+ 32899 32392
= 32900 1
* 128 6
* 8387 183
= 32903 1
* 17 6
* 127 183
= 32906 1
+ 32899 0
= 1 32908
add0 32825
law 32910
refl 32885
law 32912
subst 32909 32885 32825 32911 32913
= 1 32899
refl 32825
law 32916
subst 32915 32825 32905 4447 32917
subst 32907 32825 32885 32914 32918
* 1 183
= 32903 32920
refl 32902
law 32922
subst 32921 128 17 4447 32923
subst 32904 32905 32885 32919 32924
+ 9985 127
+ 64 32926
+ 1 32927
= 1 32903
* 3397 8176
* 8919 8131
= 32931 1
+ 1 64
+ 32933 32926
+ 30783 1
+ 5 28807
= 32935 32936
spec 22 64 5885
spec 32937 32926 32938
* 1 8176
* 127 8176
+ 32940 32941
* 5 8131
* 142 8131
+ 32943 32944
= 32945 1
+ 32933 32941
+ 30783 32944
= 32948 32935
= 32944 1
+ 127 9985
spec 7604 9985 7605
+ 8197 163
+ 14969 161
= 32954 1
+ 127 163
+ 142 161
= 32957 143
refl 32956
law 32959
subst 32958 163 9985 19781 32960
= 32954 19930
spec 53 127 4447
refl 32953
law 32964
subst 32962 8197 127 32963 32965
subst 32955 32956 32951 32961 32966
* 142 319
+ 14969 1428
= 32968 32969
spec 30850 51 30851
spec 32970 5 32971
subst 32950 32953 32951 32967 32972
subst 32950 32951 32926 32952 32973
refl 32947
law 32975
subst 32949 32941 32926 32974 32976
+ 1 32944
= 32945 32978
= 32943 1
+ 52 64
+ 28214 9975
+ 1 9975
= 32982 32983
refl 32981
law 32985
subst 32984 52 1 28274 32986
spec 28281 5 28282
subst 32980 32981 32933 32987 32988
refl 32942
law 32990
subst 32979 32940 32933 32989 32991
subst 32946 32947 32934 32977 32992
* 8919 1
+ 59 1428
= 32994 32995
spec 79 127 28292
spec 32996 8176 32997
subst 32932 32942 32934 32993 32998
subst 32932 32934 32928 32939 32999
* 3397 6
* 8919 183
= 33002 32994
refl 33001
law 33004
subst 33003 6 8176 30562 33005
spec 7604 1 7605
subst 32921 128 3397 33007 32923
subst 32904 33001 32930 33006 33008
subst 32904 32930 32928 33000 33009
subst 32929 32902 32928 33010 32923
+ 32926 32933
+ 2459 142
+ 33013 30783
= 33014 1
+ 64 127
+ 1 33016
+ 9985 33017
+ 9975 142
+ 5 33019
+ 2459 33020
= 33021 1
+ 9985 33016
+ 1 33023
+ 2459 33019
+ 5 33025
= 33026 8
+ 2459 28807
+ 9975 19775
= 33028 33029
spec 30954 64 30955
spec 33030 127 33031
refl 33024
law 33033
subst 33027 33023 32927 33032 33034
spec 30954 1 30955
spec 30017 33016 33036
subst 33022 33024 32928 33035 33037
+ 127 32933
+ 9985 33039
+ 142 30783
+ 2459 33041
= 33042 19775
= 33041 1
+ 127 64
+ 1 33045
+ 142 9975
+ 5 33047
= 33048 8
spec 7604 64 7605
refl 33046
law 33051
subst 33049 33045 33016 33050 33052
spec 8338 64 28581
subst 33044 33046 33017 33053 33054
refl 33040
law 33056
subst 33043 33039 33017 33055 33057
+ 33013 1
+ 2459 143
= 33059 33060
+ 884 5
+ 33062 1
= 33063 30950
all 33064
spec 23 9985 4447
spec 33065 127 33066
spec 33061 32933 33067
subst 33015 33040 33018 33058 33068
subst 33015 33018 32928 33038 33069
+ 32926 31688
+ 33013 32392
= 33072 33059
= 32392 1
= 32392 59
subst 33075 6 8176 30562 32878
subst 33074 32940 32933 32989 33076
refl 33071
law 33078
subst 33073 31688 32933 33077 33079
= 32900 32887
= 32899 1
= 32899 1428
subst 33083 6 8176 30562 32917
subst 33082 32941 32926 32974 33084
refl 32884
law 33086
subst 33081 32825 32926 33085 33087
subst 32901 33071 33012 33080 33088
subst 32901 33012 32928 33070 33089
subst 32901 32928 32902 33011 33090
subst 32901 32902 32885 32925 33091
mp 32886 32898 33092
mp 32858 32883 33093
mp 10670 4447 33094
intro 33095
gen 33096
mp 131 4447 33097
intro 33098
dne 33099
intro 33100
intro 33101
gen 33102
gen 33103
gen 33104
mp 242 32857 33105
intro 33106
+ 5 208
= 33108 0
= 208 0
imp 33109 33110
imp 232 33111
all 33112
= 4723 0
imp 33114 1468
ind 232
mp 33115 33116 11987
= 9 0
nz 8
law 33119
s 18
= 33121 1
+ 17 6
= 1 33123
addS 5 1
law 33125
refl 33108
law 33127
subst 33124 33108 9 33126 33128
subst 33122 33108 0 4447 33129
mp 33118 33120 33130
intro 33131
dne 33132
intro 33133
intro 33134
gen 33135
mp 33113 33117 33136
gen 33137
mp 234 33107 33138
intro 33139
spec 21161 1 21162
spec 11618 5 33141
spec 20652 1 20653
mp 123 33143 4447
mp 202 33144 4447
mp 201 33142 33145
mp 219 33146 4447
mp 21143 21144 33147
intro 33148
dne 33149
intro 33150
intro 33151
gen 33152
gen 33153
mp 230 33140 33154
intro 33155
mp 207 32003 4447
spec 1975 1 4447
+ 648 5
= 33159 1
= 1 148
refl 150
law 33162
subst 33161 150 17 4447 33163
subst 1665 17 150 33164 5126
= 33159 143
+ 51 3397
+ 127 208
+ 142 6
= 1 33169
= 33169 1
+ 142 8176
= 33172 1
+ 51 8387
= 33174 319
refl 8334
law 33176
subst 33175 128 3397 33007 33177
spec 7547 1 7552
subst 33173 8334 33167 33178 33179
= 33169 143
refl 33168
law 33182
subst 33181 208 319 19148 33183
subst 33171 8333 33167 33180 33184
subst 33170 33168 33167 33185 33183
+ 7581 1
+ 7543 5
= 33188 1
+ 7543 1
= 33190 7546
spec 8179 127 8180
spec 33191 1 33192
subst 33189 8334 33167 33178 33193
= 33159 13
refl 752
law 33196
subst 33195 386 7581 19957 33197
subst 33160 33187 33167 33194 33198
subst 33160 33167 33168 33186 33199
subst 33166 208 5 18530 33200
subst 33160 150 17 33165 33201
mp 11609 33158 33202
intro 33203
mp 1977 4447 33204
intro 33205
gen 33206
mp 211 33157 33207
intro 33208
dne 33209
mp 11612 4447 33210
intro 33211
= 127 128
subst 33213 0 1 11664 24205
subst 12817 25 5 4447 33214
mp 37 4447 33215
intro 33216
dne 33217
mp 11612 4447 33218
intro 33219
mp 207 33212 33220
intro 33221
dne 33222
mp 11612 4447 33223
intro 33224
gen 33225
mp 122 4447 33226
intro 33227
dne 33228
intro 33229
intro 33230
gen 33231
gen 33232
mp 226 33156 33233
intro 33234
imp 201 89
= 8 183
imp 33237 89
all 33238
imp 33239 89
imp 33236 33240
all 33241
imp 221 33242
all 33243
imp 112 89
imp 33245 2099
all 33246
ind 221
mp 112 4447 11720
intro 33249
dne 33250
intro 33251
gen 33252
mp 33247 33248 33253
spec 190 1 4447
spec 189 17 33255
spec 32820 1 4447
imp 722 16403
spec 190 17 4447
spec 33258 1 33259
mp 136 33260 4447
subst 7348 208 5 18530 33261
mp 11612 4447 33262
intro 33263
mp 375 33257 33264
mp 367 33256 33265
subst 32379 208 5 18530 33266
mp 15477 4447 33267
intro 33268
gen 33269
mp 211 33157 33270
intro 33271
dne 33272
mp 33240 4447 33273
intro 33274
spec 112 6 4447
subst 32313 0 1 11664 33276
mp 33240 4447 33277
intro 33278
mp 207 33275 33279
intro 33280
dne 33281
intro 33282
gen 33283
intro 33284
gen 33285
mp 33244 33254 33286
mp 222 33235 33287
intro 33288
imp 33110 89
= 6 208
imp 33291 89
all 33292
imp 33293 89
imp 33290 33294
imp 213 33295
all 33296
= 0 208
imp 33298 89
all 33299
imp 33300 89
imp 1481 33301
ind 213
dne 22886
intro 33304
mp 33302 33303 33305
= 208 208
spec 33292 1 4447
refl 208
law 33309
mp 33307 33308 33310
intro 33311
intro 33312
intro 33313
gen 33314
mp 33297 33306 33315
mp 214 33289 33316
intro 33317
mp 201 33142 4447
spec 125 1 4447
spec 124 5 33320
subst 2003 5 1 4447 7360
mp 3608 33321 33322
mp 219 33319 33323
mp 21143 21144 33324
intro 33325
intro 33326
gen 33327
gen 33328
mp 205 33318 33329
intro 33330
nz 1
law 33332
= 33108 4730
+ 1 6
= 33335 4723
= 6 0
imp 33336 33337
= 4668 13
= 183 5
imp 33339 33340
all 33341
spec 46 208 4447
spec 33342 0 33343
spec 33338 5 33344
= 33123 1
= 1 8303
refl 4730
law 33348
subst 33347 4730 5 17129 33349
subst 30534 5 4730 33350 4447
+ 17 8176
= 33352 1
spec 5872 1 5878
subst 33353 5860 30531 30541 33354
= 33123 25
subst 33356 208 319 19148 33128
subst 33346 5859 30531 33355 33357
subst 33346 30531 7 30567 33358
subst 33346 7 4730 33351 33359
mp 33334 33345 33360
mp 33110 33333 33361
mp 89 4447 33362
intro 33363
gen 33364
mp 194 4447 33365
intro 33366
dne 33367
intro 33368
gen 33369
mp 197 33331 33370
intro 33371
spec 16437 1 4447
+ 386 5
= 33374 208
= 1 150
refl 25
law 33377
subst 33376 25 5 4447 33378
subst 2003 5 25 33379 7360
= 33374 1
+ 51 42
s 25
s 150
= 1 33384
= 33384 1
+ 42 51
+ 17572 51
= 33388 1
+ 1 8131
spec 5861 17 5863
+ 1 8297
+ 5 7363
= 33393 8
refl 33392
law 33395
subst 33394 8297 8131 8300 33396
+ 17572 1
= 33398 5874
spec 22 17 5885
spec 33399 51 33400
subst 33389 33392 33390 33397 33401
subst 33389 33390 33382 33391 33402
s 42
= 1 33388
+ 42 0
s 33406
+ 17572 0
s 33408
= 33409 208
add0 42
law 33411
refl 33407
law 33413
subst 33410 33406 42 33412 33414
addS 42 0
law 33416
subst 33389 33407 33404 33415 33417
refl 33387
law 33419
subst 33405 33387 33404 33418 33420
= 33384 208
refl 33383
law 33423
subst 33422 25 42 17606 33424
subst 33386 33404 33387 33421 33425
subst 33386 33387 33382 33403 33426
subst 33385 33383 33382 33427 33424
+ 7581 5
= 33429 1
+ 51 150
= 33431 319
refl 5871
law 33433
subst 33432 25 42 17606 33434
= 33187 8334
spec 8179 17 8180
spec 33436 1 33437
subst 33430 5871 33382 33435 33438
= 33374 13
refl 184
law 33441
subst 33440 183 8131 8319 33442
subst 33381 30542 33382 33439 33443
subst 33381 33382 33383 33428 33444
subst 33375 25 5 33380 33445
mp 185 33373 33446
intro 33447
mp 16439 4447 33448
intro 33449
gen 33450
mp 122 4447 33451
intro 33452
dne 33453
intro 33454
gen 33455
gen 33456
mp 191 33372 33457
intro 33458
spec 145 1 4447
+ 128 5
= 33461 18
= 8388 128
= 8387 127
imp 33463 33464
= 25774 8
= 25773 5
imp 33466 33467
all 33468
spec 40 128 4447
spec 33469 17 33470
spec 33465 5 33471
+ 8387 17
= 33473 1
+ 1 17572
+ 148 5
= 1 33476
= 33476 1
+ 12045 5
= 33479 1
+ 5 3397
spec 32 127 5971
+ 17 8387
= 33483 25
refl 5874
law 33485
subst 33484 128 3397 33007 33486
+ 12045 1
+ 17 143
= 33488 33489
spec 5951 127 5952
spec 33490 1 33491
subst 33480 5874 33481 33487 33492
subst 33480 33481 33475 33482 33493
= 33476 13
refl 174
law 33496
subst 33495 150 17572 17879 33497
subst 33478 33398 33475 33494 33498
subst 33477 174 33475 33499 33497
+ 3397 5
+ 8919 17
= 33502 1
+ 1 150
+ 5 148
= 33505 8
refl 33504
law 33507
subst 33506 150 17572 17879 33508
+ 8919 1
= 33510 8337
spec 22 127 5885
spec 33511 5 33512
subst 33503 33504 33475 33509 33513
= 33473 42
refl 33461
law 33516
subst 33515 128 3397 33007 33517
subst 33474 33501 33475 33514 33518
subst 33474 33475 174 33500 33519
subst 33474 174 18 4447 33520
mp 33462 33472 33521
mp 129 33460 33522
intro 33523
mp 147 4447 33524
intro 33525
gen 33526
mp 177 4447 33527
intro 33528
dne 33529
intro 33530
gen 33531
gen 33532
gen 33533
mp 182 33459 33534
intro 33535
= 19859 161
imp 33537 89
all 33538
imp 33539 89
= 19871 1138
imp 33541 89
all 33542
imp 33543 89
+ 9985 1428
+ 1138 33545
= 33546 161
spec 33542 33545 4447
+ 2459 64
+ 19723 33549
= 33550 1058
= 1 8426
refl 562
law 33553
subst 33552 562 142 4447 33554
subst 2899 142 562 33555 16557
* 8426 5
+ 2459 33557
+ 19723 33558
* 8426 1
= 33559 33560
= 1 8387
refl 128
law 33563
subst 33562 128 17 4447 33564
subst 1665 17 128 33565 5126
= 33559 1
+ 9985 884
+ 10266 33568
+ 64 33569
* 562 128
* 8426 8387
= 1 33572
= 33572 1
* 4905 3397
* 5128 8919
= 33576 1
+ 64 9985
+ 10266 884
+ 33578 33579
+ 9975 2459
+ 937 3357
+ 33581 33582
= 33583 1
+ 9985 33579
+ 64 33585
+ 2459 33582
+ 9975 33587
= 33588 28807
+ 2459 28098
+ 937 19775
= 33590 33591
spec 30954 10266 30955
spec 33592 884 33593
refl 33586
law 33595
subst 33589 33585 33569 33594 33596
+ 33581 1
= 33598 33029
spec 28917 9985 28918
spec 33599 33579 33600
subst 33584 33586 33570 33597 33601
* 5 3397
* 282 3397
+ 33603 33604
* 17 8919
* 599 8919
+ 33606 33607
= 33608 1
+ 33578 33604
+ 33581 33607
= 33611 33598
= 33607 1
+ 1283 1138
+ 15240 19723
= 33615 1
+ 10266 1138
+ 937 19723
= 33618 28098
spec 28642 127 28643
refl 33617
law 33621
subst 33619 1138 884 33620 33622
+ 1 19723
= 33615 33624
refl 33614
law 33626
subst 33625 1283 10266 28644 33627
subst 33616 33617 33579 33623 33628
* 599 8
+ 15240 1554
= 33630 33631
spec 18337 1 18338
spec 33632 127 33633
subst 33613 33614 33579 33629 33634
refl 33610
law 33636
subst 33612 33604 33579 33635 33637
+ 1 33607
= 33608 33639
= 33606 1
+ 59 9985
+ 69 2459
= 33643 19776
refl 33642
law 33645
subst 33644 59 64 10000 33646
spec 28230 1 28231
spec 72 127 33648
subst 33641 33642 33578 33647 33649
refl 33605
law 33651
subst 33640 33603 33578 33650 33652
subst 33609 33610 33580 33638 33653
* 5128 1
+ 70 1554
= 33655 33656
* 150 1
+ 341 59
= 33658 33659
all 33660
spec 80 5 4447
spec 33661 282 33662
spec 33657 3397 33663
subst 33577 33605 33580 33654 33664
subst 33577 33580 33570 33602 33665
* 4905 128
* 5128 8387
= 33668 33655
refl 33667
law 33670
subst 33669 128 3397 33007 33671
* 1 8387
= 33572 33673
spec 5895 5 5896
refl 33571
law 33676
subst 33674 562 4905 33675 33677
subst 33574 33667 33575 33672 33678
subst 33574 33575 33570 33666 33679
subst 33573 33571 33570 33680 33677
+ 10266 9985
+ 64 33682
+ 884 33683
+ 937 2459
+ 9975 33685
+ 3357 33686
= 33687 1
+ 884 33682
+ 64 33689
+ 3357 33685
+ 9975 33691
= 33692 28807
= 33691 1
+ 884 9985
+ 10266 33695
+ 3357 2459
+ 937 33697
= 33698 28098
+ 3357 1
+ 1 3357
= 33700 33701
spec 15 884 4447
spec 33702 9985 33703
refl 33696
law 33705
subst 33699 33695 33568 33704 33706
+ 3357 28098
+ 937 33700
= 33708 33709
+ 8938 8
+ 8938 1
+ 5 33712
= 33711 33713
all 33714
spec 34 884 4447
spec 33715 10266 33716
spec 33710 9985 33717
subst 33694 33696 33569 33707 33718
refl 33690
law 33720
subst 33693 33689 33569 33719 33721
+ 3357 28807
+ 9975 33700
= 33723 33724
spec 33715 64 33716
spec 33725 33682 33726
subst 33688 33690 33570 33722 33727
* 562 1
+ 9985 33729
+ 884 33730
+ 3357 33558
= 33732 33700
= 33558 1
+ 64 10266
+ 9985 33735
+ 9975 937
+ 2459 33737
= 33738 1
+ 9985 10266
+ 64 33740
+ 2459 937
+ 9975 33742
= 33743 28807
spec 19777 10266 19778
refl 33741
law 33746
subst 33744 33740 33682 33745 33747
spec 33030 10266 33031
subst 33739 33741 33683 33748 33749
= 33558 19775
= 33557 1
* 4905 1
* 5128 5
= 33754 1
+ 59 1283
+ 69 15240
= 33757 1
+ 64 1283
+ 9975 15240
= 33760 28807
refl 33759
law 33762
subst 33761 1283 10266 28644 33763
= 33757 18306
refl 33756
law 33766
subst 33765 59 64 10000 33767
subst 33758 33759 33735 33764 33768
spec 33657 1 33663
subst 33755 33756 33735 33769 33770
= 33557 64
refl 33729
law 33773
subst 33772 562 4905 33675 33774
subst 33752 33753 33735 33771 33775
refl 33730
law 33777
subst 33751 33729 33735 33776 33778
subst 33734 33736 33683 33750 33779
refl 33731
law 33781
subst 33733 33730 33683 33780 33782
+ 1 33558
= 33559 33784
+ 1138 33730
refl 33786
law 33787
subst 33785 1138 884 33620 33788
subst 33567 33731 33684 33783 33789
subst 33567 33684 33570 33728 33790
subst 33567 33570 33571 33681 33791
subst 33561 128 17 33566 33792
subst 33551 562 142 33556 33793
mp 33547 33548 33794
intro 33795
mp 33544 4447 33796
intro 33797
gen 33798
mp 131 4447 33799
intro 33800
dne 33801
mp 33540 4447 33802
intro 33803
gen 33804
mp 146 4447 33805
intro 33806
dne 33807
intro 33808
intro 33809
gen 33810
gen 33811
gen 33812
gen 33813
mp 173 33536 33814
intro 33815
+ 12046 1
= 33817 148
imp 33818 89
all 33819
imp 33820 89
+ 1141 1
= 33822 12046
imp 33823 89
all 33824
imp 33825 89
+ 12046 8
= 33827 148
spec 33824 8 4447
+ 1141 18
= 33830 3397
+ 8426 1
= 33830 33832
= 33830 1
+ 5 24417
+ 1 33835
+ 562 128
+ 8426 8387
= 1 33838
= 33838 1
+ 4905 3397
+ 5128 8919
= 33842 1
+ 1 24417
+ 5 33844
spec 32 24417 5971
+ 282 3397
+ 5 33847
+ 599 8919
+ 17 33849
= 33850 25
= 33849 1
+ 1 12046
+ 5 1141
= 33854 8
spec 5895 127 5896
refl 33853
law 33857
subst 33855 12046 24417 33856 33858
+ 606 8
+ 5 2556
= 33860 33861
all 33862
spec 34 282 4447
spec 33863 1 33864
spec 7596 127 33865
subst 33852 33853 33844 33859 33866
refl 33848
law 33868
subst 33851 33847 33844 33867 33869
spec 5949 3397 5953
subst 33843 33848 33845 33870 33871
subst 33843 33845 33836 33846 33872
+ 4905 128
+ 5128 8387
= 33875 5947
refl 33874
law 33877
subst 33876 128 3397 33007 33878
+ 1 8387
= 33838 33880
refl 33837
law 33882
subst 33881 562 4905 33675 33883
subst 33840 33874 33841 33879 33884
subst 33840 33841 33836 33873 33885
subst 33839 33837 33836 33886 33883
+ 24417 13
+ 142 599
+ 33889 5853
= 33890 1
+ 127 5845
+ 142 5932
= 33893 1
+ 127 4905
+ 1 33895
+ 142 5128
+ 5 33897
= 33898 8
+ 142 25
= 33900 33489
spec 7550 5 7551
spec 33901 282 33902
refl 33896
law 33904
subst 33899 33895 33835 33903 33905
spec 8338 4905 28581
subst 33894 33896 33836 33906 33907
+ 282 13
+ 127 33909
+ 599 5853
+ 142 33911
= 33912 143
= 33911 1
+ 1 562
+ 5 8426
= 33916 8
refl 33915
law 33918
subst 33917 562 4905 33675 33919
spec 7596 5 33865
subst 33914 33915 5845 33920 33921
refl 33910
law 33923
subst 33913 33909 5845 33922 33924
+ 33889 1
+ 142 1503
= 33926 33927
spec 7568 282 7569
spec 33928 13 33929
subst 33891 33910 33892 33925 33930
subst 33891 33892 33836 33908 33931
+ 24417 8
+ 33889 18
= 33934 33926
refl 33933
law 33936
subst 33935 8 13 5924 33937
+ 1 18
= 33830 33939
refl 33827
law 33941
subst 33940 12046 24417 33856 33942
subst 33834 33933 33888 33938 33943
subst 33834 33888 33836 33932 33944
subst 33834 33836 33837 33887 33945
subst 33833 128 17 33566 33946
subst 33831 562 142 33556 33947
mp 33828 33829 33948
intro 33949
mp 33826 4447 33950
intro 33951
gen 33952
mp 131 4447 33953
intro 33954
dne 33955
mp 33821 4447 33956
intro 33957
gen 33958
mp 146 4447 33959
intro 33960
dne 33961
intro 33962
intro 33963
gen 33964
gen 33965
gen 33966
gen 33967
mp 160 33816 33968
intro 33969
= 8336 17
spec 16421 8 4447
+ 282 18
= 33973 1
= 33973 13
= 1 25773
subst 33976 8387 127 4447 25891
subst 1838 127 8387 33977 5842
+ 1 8919
+ 25773 5
= 1 33980
= 33980 1
+ 8986 5
= 33983 1
+ 5 7603
spec 32 142 5971
+ 17 562
= 33987 25
spec 7557 1 7558
refl 8337
law 33990
subst 33988 143 7603 33989 33991
+ 8986 1
+ 17 1344
= 33993 33994
spec 5951 142 5952
spec 33995 1 33996
subst 33984 8337 33985 33992 33997
subst 33984 33985 33979 33986 33998
= 33980 13
spec 7557 5 7558
refl 8388
law 34002
subst 34000 8387 8919 34001 34003
subst 33982 33510 33979 33999 34004
subst 33981 8388 33979 34005 34003
+ 142 13
+ 282 5853
= 34008 1
+ 5 25773
= 34010 8
refl 33880
law 34012
subst 34011 8387 8919 34001 34013
spec 7597 1 7598
spec 7549 5 34015
subst 34009 33880 33979 34014 34016
= 33973 1344
refl 8336
law 34019
subst 34018 8 13 5924 34020
subst 33974 34007 33979 34017 34021
subst 33974 33979 8388 34006 34022
subst 33975 8387 127 33978 34023
subst 33974 128 17 33566 34024
mp 33971 33972 34025
intro 34026
mp 16423 4447 34027
intro 34028
gen 34029
mp 131 4447 34030
intro 34031
dne 34032
mp 1329 4447 34033
intro 34034
gen 34035
mp 131 4447 34036
intro 34037
dne 34038
intro 34039
intro 34040
gen 34041
gen 34042
gen 34043
mp 141 33970 34044
intro 34045
= 4730 1
spec 121 0 4447
= 8303 1
subst 34049 5 1 4447 17129
mp 34047 34048 34050
intro 34051
intro 34052
gen 34053
gen 34054
mp 126 34046 34055
intro 34056
= 3469 208
spec 115 51 4447
= 1 6
subst 34060 208 319 19148 33310
subst 19128 319 208 34061 19125
mp 34058 34059 34062
intro 34063
gen 34064
mp 118 34057 34065
intro 34066
spec 110 1 4447
mp 3 34068 16143
intro 34069
gen 34070
mp 113 34067 34071
intro 34072
= 4723 1
spec 105 0 4447
mp 34074 34075 4733
intro 34076
gen 34077
mp 108 34073 34078
intro 34079
* 1 0
= 34081 0
spec 100 0 4447
mul0 1
law 34084
mp 34082 34083 34085
intro 34086
gen 34087
mp 103 34080 34088
intro 34089
spec 95 1 4447
mp 56 34091 8881
intro 34092
gen 34093
mp 98 34090 34094
intro 34095
spec 90 51 4447
mp 53 34097 28274
intro 34098
gen 34099
mp 93 34096 34100
intro 34101
* 69 208
* 17 236
= 34103 34104
imp 84 34105
all 34106
* 59 0
* 5 34081
= 34108 34109
ind 84
* 69 0
= 34112 1
= 4780 70
= 1 16692
refl 34081
law 34116
subst 34115 34081 0 34085 34117
refl 16692
law 34119
subst 34114 0 34081 34118 34120
= 1 4780
mul0 5
law 34123
subst 34122 16692 0 34124 34120
subst 7495 16692 34109 34121 34125
mul0 59
law 34127
subst 34113 0 34109 34126 34128
mp 34110 34111 34129
* 436 6
= 34131 1
+ 82 69
* 436 5
+ 34134 436
= 34135 1
+ 83 69
+ 31169 436
= 34138 1
+ 59 5
* 17 34140
+ 69 17
* 127 34142
= 34143 341
= 1 32905
mulS 5 1
law 34146
refl 236
law 34148
subst 34145 236 34140 34147 34149
refl 34141
law 34151
subst 34144 34140 236 34150 34152
= 1 34143
* 127 2112
+ 31169 341
= 34155 34156
spec 8211 59 8212
spec 34157 5 34158
subst 34154 34141 34137 34159 34152
subst 34139 34141 34104 34153 34160
= 34135 30343
refl 34133
law 34163
subst 34162 82 83 4447 34164
subst 34136 34137 34104 34161 34165
mulS 69 1
law 34167
subst 34132 34133 34104 34166 34168
intro 34169
gen 34170
mp 34107 34130 34171
gen 34172
gen 34173
mp 87 34102 34174
intro 34175
* 2654 5
= 34177 1
* 1 18
* 5 2654
= 34180 1
+ 1379 64
+ 9985 9975
= 34183 1
+ 70 64
+ 163 9975
= 34186 11679
spec 66 1 4447
spec 65 5 34188
refl 34185
law 34190
subst 34187 64 59 34189 34191
= 34183 32983
spec 65 17 34188
refl 34182
law 34195
subst 34193 1379 70 34194 34196
subst 34184 34185 77 34192 34197
* 5 128
+ 9985 59
= 34199 34200
spec 73 17 28266
spec 34201 5 34202
subst 34181 34182 77 34198 34203
* 2654 1
* 1 2654
= 34205 34206
spec 66 18 4447
spec 34207 1 34208
subst 34178 34179 77 34204 34209
gen 34210
gen 34211
gen 34212
mp 81 34176 34213
intro 34214
* 17 33108
+ 69 235
= 34216 34217
imp 72 34218
all 34219
* 5 4723
+ 59 16692
= 34221 34222
ind 72
* 17 4730
= 34225 1
= 69 1
+ 59 0
+ 69 0
= 34229 2112
refl 34228
law 34231
subst 34230 0 16692 34125 34232
= 1 34229
add0 59
law 34235
subst 34234 34228 59 34236 34232
subst 34227 34228 34222 34233 34237
= 34225 70
refl 34221
law 34240
subst 34239 4723 1 4733 34241
subst 34226 59 34222 34238 34242
mp 34223 34224 34243
* 127 33123
= 34245 1
* 17 9
* 127 33121
= 34248 1
+ 68 17
* 127 18
+ 34251 127
= 34252 1
+ 71 17
+ 436 163
+ 34255 127
= 34256 1
+ 70 17
+ 69 34258
+ 163 127
+ 436 34260
= 34261 2305
mulS 17 1
law 34263
subst 32826 235 34258 34264 32828
refl 34259
law 34266
subst 34262 34258 235 34265 34267
+ 34255 1
+ 436 11679
= 34269 34270
+ 11636 1
+ 2336 8
= 34272 34273
all 34274
spec 23 69 4447
spec 34275 70 34276
spec 34271 17 34277
subst 34257 34259 34217 34268 34278
= 34252 3397
refl 34250
law 34281
subst 34280 68 71 4447 34282
subst 34253 34254 34217 34279 34283
mulS 17 8
law 34285
subst 34249 34250 34217 34284 34286
= 34245 341
refl 34216
law 34289
subst 34288 33108 9 33126 34290
subst 34246 34247 34217 34287 34291
intro 34292
gen 34293
mp 34220 34244 34294
gen 34295
gen 34296
mp 75 34215 34297
intro 34298
= 236 32021
imp 65 34300
all 34301
= 34081 48
ind 65
= 16692 1
= 1 16146
spec 49 1 4447
refl 48
law 34308
subst 34306 48 0 34307 34309
subst 34305 0 48 34310 34085
mp 34303 34304 34311
= 32905 1
= 34142 1
+ 64 5
= 1 20662
spec 62 1 4447
spec 61 5 34317
refl 32021
law 34319
subst 34316 32021 34315 34318 34320
= 34142 42
refl 34140
law 34323
subst 34322 59 64 4447 34324
subst 34314 34315 32021 34321 34325
subst 34313 34140 32021 34326 34147
intro 34327
gen 34328
mp 34302 34312 34329
gen 34330
mp 67 34299 34331
intro 34332
* 6 208
+ 236 208
= 34334 34335
imp 61 34336
all 34337
+ 34081 0
= 32139 34339
ind 61
= 32143 1
+ 16692 0
= 1 34343
add0 34081
law 34345
refl 34339
law 34347
subst 34344 34339 34081 34346 34348
subst 7495 34081 34339 34349 34118
subst 34342 0 34339 34350 32147
mp 34340 34341 34351
* 183 6
= 34353 1
+ 1737 183
= 34355 1
+ 60 6
+ 69 5
+ 34358 183
= 34359 1
+ 60 5
s 34361
+ 34358 17
s 34363
= 34364 1
+ 34140 1
s 34366
+ 34142 5
s 34368
= 34369 1
+ 34140 208
+ 34142 6
= 34372 33335
refl 34371
law 34374
subst 34373 34140 236 34150 34375
= 1 34372
addS 34140 1
law 34378
subst 34377 34371 34367 34379 34375
subst 34370 34371 34335 34376 34380
= 34364 208
+ 34358 1
+ 2112 5
= 34383 34384
+ 532 1
+ 2305 5
= 34386 34387
all 34388
spec 29 59 4447
spec 34389 1 34390
spec 34385 5 34391
refl 34362
law 34393
subst 34382 34361 34366 34392 34394
subst 34365 34367 34335 34381 34395
addS 60 5
law 34397
subst 34360 34362 34335 34396 34398
= 34355 4668
subst 34400 58 60 4447 32267
subst 34356 34357 34335 34399 34401
mulS 6 1
law 34403
subst 34354 32265 34335 34402 34404
intro 34405
gen 34406
mp 34338 34352 34407
gen 34408
mp 63 34333 34409
intro 34410
* 51 208
= 34412 208
imp 56 34413
all 34414
* 51 0
= 34416 0
ind 56
mul0 51
law 34419
mp 34417 34418 34420
* 51 6
= 34422 1
+ 55 51
+ 248 51
= 34425 1
+ 55 0
s 34427
+ 248 0
s 34429
= 34430 1
subst 19141 55 1 4447 19143
= 34430 208
add0 55
law 34434
refl 34428
law 34436
subst 34433 34427 55 34435 34437
subst 34431 19114 208 34432 34438
addS 55 0
law 34440
subst 34426 34428 208 34439 34441
mulS 51 1
law 34443
subst 34423 34424 208 34442 34444
intro 34445
gen 34446
mp 34415 34421 34447
mp 57 34411 34448
intro 34449
= 28214 1
+ 34081 1
+ 16692 5
= 34453 1
= 34453 13
refl 34452
law 34456
subst 34455 34081 0 34085 34457
subst 34454 2 1 16143 34458
mulS 1 0
law 34460
subst 34451 34452 1 34459 34461
gen 34462
mp 54 34450 34463
intro 34464
* 0 208
= 34466 0
imp 49 34467
all 34468
* 0 0
= 34470 0
ind 49
mul0 0
law 34473
mp 34471 34472 34474
* 0 6
= 34476 1
+ 48 0
+ 16146 0
= 34479 1
add0 48
law 34481
subst 34480 48 0 4447 34482
mulS 0 1
law 34484
subst 34477 34478 0 34483 34485
intro 34486
gen 34487
mp 34469 34475 34488
mp 50 34465 34489
intro 34490
= 128 25
imp 34492 10670
= 143 8
imp 34494 11908
all 34495
spec 40 17 4447
spec 34496 5 34497
spec 34493 1 34498
= 150 1
= 17572 1
spec 14 5 19124
subst 34501 13 8 34502 4447
subst 34500 42 8 34503 17606
mp 36 34499 34504
intro 34505
gen 34506
gen 34507
gen 34508
mp 47 34491 34509
intro 34510
+ 17 208
= 34512 33108
imp 34513 37
imp 38 34514
all 34515
= 4730 4723
imp 34517 119
ind 38
subst 34049 4723 1 4733 4447
subst 2351 4730 1 34520 33350
intro 34521
mp 34518 34519 34522
= 33383 9
inj 25 8
law 34525
+ 127 6
= 34527 1
subst 34528 33108 9 33126 4447
= 1 34527
addS 17 1
law 34531
refl 34512
law 34533
subst 34530 34512 33383 34532 34534
subst 33386 34512 9 34529 34535
mp 34524 34526 34536
mp 36 4447 34537
intro 34538
intro 34539
gen 34540
mp 34516 34523 34541
gen 34542
gen 34543
mp 41 34511 34544
intro 34545
+ 127 18
= 34547 1
+ 2654 5
= 34549 1
+ 18114 1
= 34551 28834
spec 5951 17 5952
spec 34552 1 34553
= 34549 13
spec 8298 5 8299
refl 19
law 34557
subst 34555 18 5853 34556 34558
subst 34550 5883 31 34554 34559
= 1 34549
+ 2654 1
= 34562 28833
spec 8390 5 8391
spec 34563 1 34564
subst 34561 19 20 34565 34558
subst 34548 19 31 34560 34566
gen 34567
gen 34568
gen 34569
mp 35 34546 34570
intro 34571
+ 17 13
+ 150 17
= 1 34574
spec 8390 1 8391
spec 5950 5 34576
refl 26
law 34578
subst 34575 26 34573 34577 34579
= 34547 128
refl 20
law 34582
subst 34581 8 13 5924 34583
subst 34548 34573 26 34580 34584
subst 34550 20 26 34585 34565
gen 34586
gen 34587
gen 34588
mp 30 34572 34589
intro 34590
+ 18 208
+ 17 33108
= 34592 34593
imp 21 34594
all 34595
+ 8 0
+ 5 4723
= 34597 34598
ind 21
+ 18 0
= 34601 1
= 18 25
subst 34603 1 4723 4736 12842
add0 8
law 34605
subst 34602 8 34598 34604 34606
mp 34599 34600 34607
+ 2654 6
= 34609 1
s 19
s 34549
= 34612 1
s 20
s 34547
= 34615 1
+ 17 9
+ 127 33121
= 34618 128
refl 34617
law 34620
subst 34619 9 33108 33129 34621
= 1 34618
addS 17 8
law 34624
subst 34623 34617 34614 34625 34621
subst 34616 34617 34593 34622 34626
= 34612 208
refl 34611
law 34629
subst 34628 19 20 4447 34630
subst 34613 34614 34593 34627 34631
addS 18 1
law 34633
subst 34610 34611 34593 34632 34634
intro 34635
gen 34636
mp 34596 34608 34637
gen 34638
gen 34639
mp 24 34591 34640
intro 34641
= 33108 30526
imp 14 34643
all 34644
= 4723 2
ind 14
= 1 18058
refl 2
law 34649
subst 34648 2 1 16143 34650
subst 34047 1 2 34651 4733
mp 34646 34647 34652
s 13
= 1 30529
spec 11 1 4447
spec 10 5 34656
subst 34655 30526 34654 34657 30573
= 33121 208
refl 9
law 34660
subst 34659 8 13 4447 34661
subst 33122 34654 30526 34658 34662
subst 33346 9 30526 34663 33126
intro 34664
gen 34665
mp 34645 34653 34666
gen 34667
mp 16 34642 34668
intro 34669
+ 6 208
s 33108
= 34671 34672
imp 10 34673
all 34674
+ 208 0
= 34676 19129
ind 10
+ 6 0
= 34679 1
subst 33291 1 4723 4736 33310
add0 208
law 34682
subst 34680 208 19129 34681 34683
mp 34677 34678 34684
+ 183 6
= 34686 1
s 7
s 30532
= 34689 1
s 9
s 33121
= 34692 208
refl 34691
law 34694
subst 34693 9 33108 33129 34695
= 34689 208
refl 34688
law 34698
subst 34697 7 9 4447 34699
subst 34690 34691 34672 34696 34700
addS 6 1
law 34702
subst 34687 34688 34672 34701 34703
intro 34704
gen 34705
mp 34675 34685 34706
gen 34707
mp 12 34670 34708
intro 34709
+ 0 208
= 34711 208
imp 3 34712
all 34713
+ 0 0
= 34715 0
ind 3
mp 34716 34717 12838
+ 0 6
= 34719 1
s 2
s 18058
= 34722 208
refl 34721
law 34724
subst 34723 2 1 4447 34725
addS 0 1
law 34727
subst 34720 34721 208 34726 34728
intro 34729
gen 34730
mp 34714 34718 34731
mp 4 34710 34732"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n0 * n1)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (n0 * n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n0 * n1)) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n2) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n4 = 0) → (n5 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n4) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n4 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = (n5 + n1))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n0 * n1))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ (n0 * n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n0 * n1)) * n7))) + n2)))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))))))) ∧ ((n7 * n6) = n2))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n2 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) → ((∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n4 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) ∧ ((n7 * n6) = n4))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n4 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False))))))) → (n3 = (n5 + n1))))))))))))) :=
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
